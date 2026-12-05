module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nikita Gurin, "Integer Powers Expressed as Nested Sums of Lower Powers modulo 2, 3",
arXiv:2407.17121 (dated 2025-06-30), https://arxiv.org/abs/2407.17121. Original paper copyright
(c) 2025 Nikita Gurin, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2407_17121.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Representation Modulo 3 and Unconditional Proof of Conjecture 3.1

Formalization of Section 3 (*"Representation modulo 3"*, lines 265–286) of Nikita Gurin,
*"Integer Powers Expressed as Nested Sums of Lower Powers modulo 2, 3"* (`arXiv:2407.17121`,
dated `2025-06-30`).

Crucially, Conjecture 3.1 of `arXiv:2407.17121` is unconditionally true for all positive integers
`x` and `n`, and is proved unconditionally here under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) via 3-residue binomial sums and third-order forward differences.

## Main declarations

- `Papers.arxiv_2407_17121.modThreeUpperBound`, `Papers.arxiv_2407_17121.modThreeUpperBound_def`,
  `modThreeUpperBound_eq_div_three`: piecewise upper summation bound $m$ for the
  modulo-3 representation and its equivalence to `n / 3`.
- `Papers.arxiv_2407_17121.modThreeTailPoly`, `Papers.arxiv_2407_17121.modThreeTailPoly_def`,
  `Papers.arxiv_2407_17121.modThreeTailPoly_mod_six_eq_one`,
  `Papers.arxiv_2407_17121.modThreeTailPoly_mod_six_eq_two`,
  `Papers.arxiv_2407_17121.modThreeTailPoly_mod_six_eq_three`,
  `Papers.arxiv_2407_17121.modThreeTailPoly_mod_six_eq_four`,
  `Papers.arxiv_2407_17121.modThreeTailPoly_mod_six_eq_five`,
  `Papers.arxiv_2407_17121.modThreeTailPoly_mod_six_eq_zero`,
  `modThreeTailPoly_eq_of_modeq`: rational modulo-6 tail polynomials $q_n(x)$ and
  their residue and congruence laws.
- `Papers.arxiv_2407_17121.modThreeTailInt`, `Papers.arxiv_2407_17121.modThreeTailInt_def`,
  `Papers.arxiv_2407_17121.modThreeTailInt_mod_six_eq_one`,
  `Papers.arxiv_2407_17121.modThreeTailInt_mod_six_eq_two`,
  `Papers.arxiv_2407_17121.modThreeTailInt_mod_six_eq_three`,
  `Papers.arxiv_2407_17121.modThreeTailInt_mod_six_eq_four`,
  `Papers.arxiv_2407_17121.modThreeTailInt_mod_six_eq_five`,
  `Papers.arxiv_2407_17121.modThreeTailInt_mod_six_eq_zero`,
  `modThreeTailInt_cast`: exact integer tail polynomials and their cast to `ℚ`.
- `naive_mod_three_ansatz_ne_at_four`: counterexample showing the exploratory
  single-triple-sum ansatz `(*)` fails at `x = 2`, `n = 4`.
- `Papers.arxiv_2407_17121.pow_five_eq_add_nested_triple_sum_rat`,
  `Papers.arxiv_2407_17121.pow_five_eq_add_nested_triple_sum`,
  `Papers.arxiv_2407_17121.pow_four_eq_add_nested_triple_sum_rat`,
  `Papers.arxiv_2407_17121.pow_four_eq_add_nested_triple_sum`: explicit `n = 5` and `n = 4`
  representations over `ℚ` and `ℤ`.
- `Papers.arxiv_2407_17121.pow_eq_add_nested_triple_sum_mod_three_rat`,
  `pow_eq_add_nested_triple_sum_mod_three`: unconditional proof of Conjecture 3.1
  of `arXiv:2407.17121` for all positive integers `x` and `n`, over `ℚ` and `ℤ`.

## Source correspondence

- Source file (in `arXiv:2407.17121`, `arXiv:2407.17121` dated `2025-06-30`):
  `Integer_Powers_Expressed_as_Nested_Sums_of_Lower_Powers_modulo_2,_3.tex`:
  - `L267` (exploratory ansatz `(*)`): `Papers.arxiv_2407_17121.naive_mod_three_ansatz_ne_at_four`.
  - `L269` (explicit `n = 5` identity): `pow_five_eq_add_nested_triple_sum_rat`,
    `Papers.arxiv_2407_17121.pow_five_eq_add_nested_triple_sum`.
  - `L271` (explicit `n = 4` identity): `pow_four_eq_add_nested_triple_sum_rat`,
    `Papers.arxiv_2407_17121.pow_four_eq_add_nested_triple_sum`.
  - `L273–286` (Conjecture 3.1, unconditionally proved): `modThreeUpperBound`,
    `Papers.arxiv_2407_17121.modThreeTailPoly`, `Papers.arxiv_2407_17121.modThreeTailInt`,
    `Papers.arxiv_2407_17121.pow_eq_add_nested_triple_sum_mod_three_rat`,
    `Papers.arxiv_2407_17121.pow_eq_add_nested_triple_sum_mod_three`.
-/

namespace Papers.arxiv_2407_17121

/-! ### Private Binomial-Sum and Iterated-Sum Machinery -/

private def weightedBinomModThreeSum (c a : ℤ) (n : ℕ) (r : Fin 3) : ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    if k % 3 = r.val then c ^ k * (n.choose k : ℤ) * a ^ (n - k) else 0

private def binomModThreeSum (a : ℤ) (n : ℕ) (r : Fin 3) : ℤ :=
  weightedBinomModThreeSum 1 a n r

private def altBinomModThreeSum (a : ℤ) (n : ℕ) (r : Fin 3) : ℤ :=
  weightedBinomModThreeSum (-1) a n r

private theorem altBinomModThreeSum_eq (a : ℤ) (n : ℕ) (r : Fin 3) :
    altBinomModThreeSum a n r =
      ∑ k ∈ Finset.range (n + 1),
        if k % 3 = r.val then (-1 : ℤ) ^ k * (n.choose k : ℤ) * a ^ (n - k) else 0 :=
  rfl

private theorem weightedBinomModThreeSum_zero (c a : ℤ) (r : Fin 3) :
    weightedBinomModThreeSum c a 0 r = if r = 0 then 1 else 0 := by
  rw [weightedBinomModThreeSum]
  fin_cases r <;> simp

private theorem weightedBinomModThreeSum_succ (c a : ℤ) (n : ℕ) (r : Fin 3) :
    weightedBinomModThreeSum c a (n + 1) r =
      a * weightedBinomModThreeSum c a n r + c * weightedBinomModThreeSum c a n (r - 1) := by
  rw [weightedBinomModThreeSum, Finset.sum_range_succ']
  have hshift :
      (∑ k ∈ Finset.range (n + 1),
        if (k + 1) % 3 = r.val then
          c ^ (k + 1) * ((n + 1).choose (k + 1) : ℤ) * a ^ (n + 1 - (k + 1))
        else 0) =
      (∑ k ∈ Finset.range (n + 1),
        if (k + 1) % 3 = r.val then
          c ^ (k + 1) * (n.choose (k + 1) : ℤ) * a ^ (n - k)
        else 0) +
      (∑ k ∈ Finset.range (n + 1),
        if (k + 1) % 3 = r.val then
          c ^ (k + 1) * (n.choose k : ℤ) * a ^ (n - k)
        else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.choose_succ_succ, Nat.cast_add]
    have hsub : n + 1 - (k + 1) = n - k := by omega
    rw [hsub]
    split_ifs <;> ring
  have hterm1 :
      (∑ k ∈ Finset.range (n + 1),
        if (k + 1) % 3 = r.val then
          c ^ (k + 1) * (n.choose (k + 1) : ℤ) * a ^ (n - k)
        else 0) +
      (if 0 % 3 = r.val then c ^ 0 * ((n + 1).choose 0 : ℤ) * a ^ (n + 1 - 0) else 0) =
      a * weightedBinomModThreeSum c a n r := by
    have hlhs1 :
        (∑ k ∈ Finset.range (n + 1),
          if (k + 1) % 3 = r.val then
            c ^ (k + 1) * (n.choose (k + 1) : ℤ) * a ^ (n - k)
          else 0) =
        ∑ k ∈ Finset.range n,
          if (k + 1) % 3 = r.val then
            c ^ (k + 1) * (n.choose (k + 1) : ℤ) * a ^ (n - k)
          else 0 := by
      rw [Finset.sum_range_succ]
      simp
    have hrhs1 :
        a * weightedBinomModThreeSum c a n r =
          (∑ k ∈ Finset.range n,
            a * (if (k + 1) % 3 = r.val then
              c ^ (k + 1) * (n.choose (k + 1) : ℤ) * a ^ (n - (k + 1))
            else 0)) +
          a * (if 0 % 3 = r.val then c ^ 0 * (n.choose 0 : ℤ) * a ^ (n - 0) else 0) := by
      rw [weightedBinomModThreeSum, Finset.sum_range_succ', mul_add, Finset.mul_sum]
    rw [hlhs1, hrhs1]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hexp : n - k = (n - (k + 1)) + 1 := by omega
      split_ifs
      · rw [hexp, pow_succ']
        ring
      · ring
    · simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
      split_ifs
      · rw [pow_succ']
      · ring
  have hterm2 :
      (∑ k ∈ Finset.range (n + 1),
        if (k + 1) % 3 = r.val then
          c ^ (k + 1) * (n.choose k : ℤ) * a ^ (n - k)
        else 0) =
      c * weightedBinomModThreeSum c a n (r - 1) := by
    rw [weightedBinomModThreeSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmod : (k + 1) % 3 = r.val ↔ k % 3 = (r - 1).val := by
      fin_cases r <;> omega
    simp only [hmod]
    split_ifs
    · rw [pow_succ]
      ring
    · ring
  rw [hshift]
  linarith

private theorem weightedBinomModThreeSum_univ (c a : ℤ) (n : ℕ) :
    weightedBinomModThreeSum c a n 0 + weightedBinomModThreeSum c a n 1 +
      weightedBinomModThreeSum c a n 2 = (a + c) ^ n := by
  have hsum :
      weightedBinomModThreeSum c a n 0 + weightedBinomModThreeSum c a n 1 +
        weightedBinomModThreeSum c a n 2 =
      ∑ r : Fin 3, weightedBinomModThreeSum c a n r := by
    rw [Fin.sum_univ_three]
  rw [hsum]
  simp only [weightedBinomModThreeSum]
  rw [Finset.sum_comm]
  have hinner :
      (∑ k ∈ Finset.range (n + 1), ∑ r : Fin 3,
        if k % 3 = r.val then c ^ k * (n.choose k : ℤ) * a ^ (n - k) else 0) =
      ∑ k ∈ Finset.range (n + 1), c ^ k * a ^ (n - k) * (n.choose k : ℤ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fin.sum_univ_three]
    have hm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hm with h0 | h1 | h2
    · simp [h0]; ring
    · simp [h1]; ring
    · simp [h2]; ring
  rw [hinner, add_comm a c, add_pow]

private theorem binomModThreeSum_recurrence (a : ℤ) (n : ℕ) (r : Fin 3) :
    binomModThreeSum a (n + 1) r =
      a * binomModThreeSum a n r + binomModThreeSum a n (r - 1) := by
  simp only [binomModThreeSum, weightedBinomModThreeSum_succ, one_mul]

private theorem altBinomModThreeSum_recurrence (a : ℤ) (n : ℕ) (r : Fin 3) :
    altBinomModThreeSum a (n + 1) r =
      a * altBinomModThreeSum a n r - altBinomModThreeSum a n (r - 1) := by
  simp only [altBinomModThreeSum, weightedBinomModThreeSum_succ]
  ring

private theorem binomModThreeSum_total (a : ℤ) (n : ℕ) :
    binomModThreeSum a n 0 + binomModThreeSum a n 1 + binomModThreeSum a n 2 = (a + 1) ^ n :=
  weightedBinomModThreeSum_univ 1 a n

private theorem altBinomModThreeSum_total (a : ℤ) (n : ℕ) :
    altBinomModThreeSum a n 0 + altBinomModThreeSum a n 1 + altBinomModThreeSum a n 2 =
      (a - 1) ^ n := by
  simp only [altBinomModThreeSum, sub_eq_add_neg]
  exact weightedBinomModThreeSum_univ (-1) a n

private theorem binomModThreeSum_diff_eq_alt (a : ℤ) (n : ℕ) :
    (binomModThreeSum (a + 1) n 0 - binomModThreeSum (a + 1) n 1 =
      altBinomModThreeSum a n 0 - altBinomModThreeSum a n 2) ∧
    (binomModThreeSum (a + 1) n 0 - binomModThreeSum (a + 1) n 2 =
      altBinomModThreeSum a n 0 - altBinomModThreeSum a n 1) := by
  induction n with
  | zero =>
    simp [binomModThreeSum, altBinomModThreeSum, weightedBinomModThreeSum_zero]
  | succ n ih =>
    have hb0 := binomModThreeSum_recurrence (a + 1) n 0
    have hb1 := binomModThreeSum_recurrence (a + 1) n 1
    have hb2 := binomModThreeSum_recurrence (a + 1) n 2
    have hc0 := altBinomModThreeSum_recurrence a n 0
    have hc1 := altBinomModThreeSum_recurrence a n 1
    have hc2 := altBinomModThreeSum_recurrence a n 2
    have hm0 : ((0 : Fin 3) - 1) = 2 := by decide
    have hm1 : ((1 : Fin 3) - 1) = 0 := by decide
    have hm2 : ((2 : Fin 3) - 1) = 1 := by decide
    rw [hm0] at hb0 hc0
    rw [hm1] at hb1 hc1
    rw [hm2] at hb2 hc2
    obtain ⟨ih1, ih2⟩ := ih
    have hmul1 :
        a * (binomModThreeSum (a + 1) n 0 - binomModThreeSum (a + 1) n 1) =
          a * (altBinomModThreeSum a n 0 - altBinomModThreeSum a n 2) :=
      congrArg (a * ·) ih1
    have hmul2 :
        a * (binomModThreeSum (a + 1) n 0 - binomModThreeSum (a + 1) n 2) =
          a * (altBinomModThreeSum a n 0 - altBinomModThreeSum a n 1) :=
      congrArg (a * ·) ih2
    simp only [mul_sub] at hmul1 hmul2
    constructor
    · rw [hb0, hb1, hc0, hc2, add_mul, one_mul, add_mul, one_mul]
      linarith
    · rw [hb0, hb2, hc0, hc1, add_mul, one_mul, add_mul, one_mul]
      linarith

private theorem three_mul_binomModThreeSum_sub_alt (a : ℤ) (n : ℕ) :
    3 * binomModThreeSum (a + 1) n 0 - 3 * altBinomModThreeSum a n 0 =
      (a + 2) ^ n - (a - 1) ^ n := by
  obtain ⟨h1, h2⟩ := binomModThreeSum_diff_eq_alt a n
  have hbtot := binomModThreeSum_total (a + 1) n
  have hctot := altBinomModThreeSum_total a n
  have hadd : a + 1 + 1 = a + 2 := by ring
  rw [hadd] at hbtot
  linarith

private theorem altBinomModThreeSum_zero_eq (n : ℕ) :
    altBinomModThreeSum 0 n 0 = if n % 3 = 0 then (-1 : ℤ) ^ n else 0 := by
  rw [altBinomModThreeSum_eq, Finset.sum_range_succ]
  have hzero :
      (∑ k ∈ Finset.range n,
        if k % 3 = (0 : Fin 3).val then (-1 : ℤ) ^ k * (n.choose k : ℤ) * 0 ^ (n - k) else 0) =
      0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hpow : (0 : ℤ) ^ (n - k) = 0 := zero_pow (by omega)
    split_ifs <;> simp [hpow]
  rw [hzero, zero_add]
  simp

private theorem binomModThreeSum_eq_add_Icc (c a : ℤ) (n : ℕ) :
    weightedBinomModThreeSum c a n 0 =
      a ^ n +
        ∑ s ∈ Finset.Icc 1 (n / 3),
          c ^ (3 * s) * (n.choose (3 * s) : ℤ) * a ^ (n - 3 * s) := by
  rw [weightedBinomModThreeSum]
  have hfilt :
      (∑ k ∈ Finset.range (n + 1),
        if k % 3 = (0 : Fin 3).val then c ^ k * (n.choose k : ℤ) * a ^ (n - k) else 0) =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ k % 3 = 0),
        c ^ k * (n.choose k : ℤ) * a ^ (n - k) := by
    rw [Finset.sum_filter]
    rfl
  have hbij :
      (∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ k % 3 = 0),
        c ^ k * (n.choose k : ℤ) * a ^ (n - k)) =
      ∑ s ∈ Finset.Icc 0 (n / 3),
        c ^ (3 * s) * (n.choose (3 * s) : ℤ) * a ^ (n - 3 * s) := by
    refine Finset.sum_nbij' (fun k ↦ k / 3) (fun s ↦ 3 * s) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      rw [Finset.mem_Icc]
      omega
    · intro s hs
      rw [Finset.mem_Icc] at hs
      rw [Finset.mem_filter, Finset.mem_range]
      omega
    · intro k hk
      rw [Finset.mem_filter] at hk
      omega
    · intro s _
      omega
    · intro k hk
      rw [Finset.mem_filter] at hk
      have hk3 : 3 * (k / 3) = k := by omega
      rw [hk3]
  have hsplit :
      (∑ s ∈ Finset.Icc 0 (n / 3),
        c ^ (3 * s) * (n.choose (3 * s) : ℤ) * a ^ (n - 3 * s)) =
      a ^ n +
        ∑ s ∈ Finset.Icc 1 (n / 3),
          c ^ (3 * s) * (n.choose (3 * s) : ℤ) * a ^ (n - 3 * s) := by
    have hmem : (0 : ℕ) ∉ Finset.Icc 1 (n / 3) := by simp
    have h01 : (0 : ℕ) + 1 = 1 := rfl
    rw [← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le (n / 3)), h01,
      Finset.sum_insert hmem]
    simp
  rw [hfilt, hbij, hsplit]

private def iterSumOne (d : ℕ) (k : ℤ) : ℤ :=
  ∑ i ∈ Finset.Icc (1 : ℤ) k, i ^ d

private def iterSumTwo (d : ℕ) (k : ℤ) : ℤ :=
  ∑ j ∈ Finset.Icc (1 : ℤ) k, iterSumOne d j

private def iterSumThree (d : ℕ) (k : ℤ) : ℤ :=
  ∑ m ∈ Finset.Icc (1 : ℤ) k, iterSumTwo d m

private theorem iterSumOne_of_nonpos (d : ℕ) {k : ℤ} (hk : k ≤ 0) : iterSumOne d k = 0 := by
  simp [iterSumOne, Finset.Icc_eq_empty_of_lt (by omega : k < 1)]

private theorem iterSumTwo_of_nonpos (d : ℕ) {k : ℤ} (hk : k ≤ 0) : iterSumTwo d k = 0 := by
  simp [iterSumTwo, Finset.Icc_eq_empty_of_lt (by omega : k < 1)]

private theorem iterSumThree_of_nonpos (d : ℕ) {k : ℤ} (hk : k ≤ 0) : iterSumThree d k = 0 := by
  simp [iterSumThree, Finset.Icc_eq_empty_of_lt (by omega : k < 1)]

private theorem iterSumOne_one (d : ℕ) : iterSumOne d 1 = 1 := by
  simp [iterSumOne]

private theorem iterSumTwo_one (d : ℕ) : iterSumTwo d 1 = 1 := by
  simp [iterSumTwo, iterSumOne_one]

private theorem iterSumThree_one (d : ℕ) : iterSumThree d 1 = 1 := by
  simp [iterSumThree, iterSumTwo_one]

private theorem iterSumOne_succ (d : ℕ) {m : ℤ} (hm : 0 ≤ m) :
    iterSumOne d (m + 1) - iterSumOne d m = (m + 1) ^ d := by
  rw [iterSumOne, iterSumOne, sum_int_Icc_one_succ m hm]
  ring

private theorem iterSumTwo_succ (d : ℕ) {m : ℤ} (hm : 0 ≤ m) :
    iterSumTwo d (m + 1) - iterSumTwo d m = iterSumOne d (m + 1) := by
  rw [iterSumTwo, iterSumTwo, sum_int_Icc_one_succ m hm]
  ring

private theorem iterSumThree_succ (d : ℕ) {m : ℤ} (hm : 0 ≤ m) :
    iterSumThree d (m + 1) - iterSumThree d m = iterSumTwo d (m + 1) := by
  rw [iterSumThree, iterSumThree, sum_int_Icc_one_succ m hm]
  ring

private theorem iterSumThree_two (d : ℕ) : iterSumThree d 2 = 3 + 2 ^ d := by
  have h12 : (1 : ℤ) + 1 = 2 := by norm_num
  have h1 : iterSumOne d 2 = 1 + 2 ^ d := by
    have hs := iterSumOne_succ d (by norm_num : (0 : ℤ) ≤ 1)
    rw [h12, iterSumOne_one] at hs
    linarith
  have h2 : iterSumTwo d 2 = 2 + 2 ^ d := by
    have hs := iterSumTwo_succ d (by norm_num : (0 : ℤ) ≤ 1)
    rw [h12, iterSumTwo_one] at hs
    linarith
  have h3 := iterSumThree_succ d (by norm_num : (0 : ℤ) ≤ 1)
  rw [h12, iterSumThree_one] at h3
  linarith

private theorem iterSumThree_pred_diff3 (d : ℕ) {x : ℤ} (hx : 1 ≤ x) :
    iterSumThree d (x + 2) - 3 * iterSumThree d (x + 1) + 3 * iterSumThree d x -
        iterSumThree d (x - 1) =
      (x + 2) ^ d := by
  have hd3 := iterSumThree_succ d (by omega : 0 ≤ x + 1)
  have hd2 := iterSumThree_succ d (by omega : 0 ≤ x)
  have hd1 := iterSumThree_succ d (by omega : 0 ≤ x - 1)
  have hx1 : x - 1 + 1 = x := by omega
  have hx2 : x + 1 + 1 = x + 2 := by omega
  rw [hx1] at hd1
  rw [hx2] at hd3
  have he2 := iterSumTwo_succ d (by omega : 0 ≤ x + 1)
  have he1 := iterSumTwo_succ d (by omega : 0 ≤ x)
  rw [hx2] at he2
  have hf1 := iterSumOne_succ d (by omega : 0 ≤ x + 1)
  rw [hx2] at hf1
  linarith

private theorem iterSumThree_sub_two_diff3 (d : ℕ) {x : ℤ} (hx : 1 ≤ x) :
    iterSumThree d (x + 1) - 3 * iterSumThree d x + 3 * iterSumThree d (x - 1) -
        iterSumThree d (x - 2) =
      (x + 1) ^ d := by
  have hd3 := iterSumThree_succ d (by omega : 0 ≤ x)
  have hd2 := iterSumThree_succ d (by omega : 0 ≤ x - 1)
  have hd1 : iterSumThree d (x - 1) - iterSumThree d (x - 2) = iterSumTwo d (x - 1) := by
    rcases eq_or_lt_of_le hx with rfl | hx2
    · rw [iterSumThree_of_nonpos d (by norm_num), iterSumThree_of_nonpos d (by norm_num),
        iterSumTwo_of_nonpos d (by norm_num)]
      ring
    · have hs := iterSumThree_succ d (by omega : 0 ≤ x - 2)
      have hxs : x - 2 + 1 = x - 1 := by omega
      rw [hxs] at hs
      exact hs
  have hx1 : x - 1 + 1 = x := by omega
  rw [hx1] at hd2
  have he2 := iterSumTwo_succ d (by omega : 0 ≤ x)
  have he1 := iterSumTwo_succ d (by omega : 0 ≤ x - 1)
  rw [hx1] at he1
  have hf1 := iterSumOne_succ d (by omega : 0 ≤ x)
  linarith

private theorem tri_diff3 (x : ℤ) :
    (x + 3 - 1) * (x + 3) / 2 - 3 * ((x + 2 - 1) * (x + 2) / 2) +
      3 * ((x + 1 - 1) * (x + 1) / 2) - (x - 1) * x / 2 = 0 := by
  obtain ⟨a0, ha0⟩ := two_dvd_pred_mul x
  obtain ⟨a1, ha1⟩ := two_dvd_pred_mul (x + 1)
  obtain ⟨a2, ha2⟩ := two_dvd_pred_mul (x + 2)
  obtain ⟨a3, ha3⟩ := two_dvd_pred_mul (x + 3)
  have h0 : (x - 1) * x / 2 = a0 := by rw [ha0, Int.mul_ediv_cancel_left _ (by norm_num)]
  have h1 : (x + 1 - 1) * (x + 1) / 2 = a1 := by
    rw [ha1, Int.mul_ediv_cancel_left _ (by norm_num)]
  have h2 : (x + 2 - 1) * (x + 2) / 2 = a2 := by
    rw [ha2, Int.mul_ediv_cancel_left _ (by norm_num)]
  have h3 : (x + 3 - 1) * (x + 3) / 2 = a3 := by
    rw [ha3, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hzero : 2 * (a3 - 3 * a2 + 3 * a1 - a0) = 0 := by
    calc 2 * (a3 - 3 * a2 + 3 * a1 - a0)
        = (x + 3 - 1) * (x + 3) - 3 * ((x + 2 - 1) * (x + 2)) +
            3 * ((x + 1 - 1) * (x + 1)) - (x - 1) * x := by
          rw [ha0, ha1, ha2, ha3]
          ring
      _ = 0 := by ring
  rw [h0, h1, h2, h3]
  omega

private theorem discrete_antiderivative_three_eq {f g : ℤ → ℤ}
    (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3)
    (hdiff : ∀ x : ℤ, 1 ≤ x →
      f (x + 3) - 3 * f (x + 2) + 3 * f (x + 1) - f x =
        g (x + 3) - 3 * g (x + 2) + 3 * g (x + 1) - g x)
    {x : ℤ} (hx : 1 ≤ x) : f x = g x := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, 1 + (m : ℤ) = x := ⟨(x - 1).toNat, by omega⟩
  have htriple :
      ∀ n : ℕ,
        f (1 + (n : ℤ)) = g (1 + (n : ℤ)) ∧
        f (1 + (n : ℤ) + 1) = g (1 + (n : ℤ) + 1) ∧
        f (1 + (n : ℤ) + 2) = g (1 + (n : ℤ) + 2) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · simpa using h1
      · simpa using h2
      · simpa using h3
    | succ n ih =>
      obtain ⟨ih0, ih1, ih2⟩ := ih
      have hd := hdiff (1 + (n : ℤ)) (by omega)
      have hs : 1 + ((n + 1 : ℕ) : ℤ) = 1 + (n : ℤ) + 1 := by push_cast; ring
      have hadd1 : 1 + (n : ℤ) + 1 + 1 = 1 + (n : ℤ) + 2 := by ring
      have hadd2 : 1 + (n : ℤ) + 1 + 2 = 1 + (n : ℤ) + 3 := by ring
      rw [hs, hadd1, hadd2]
      refine ⟨ih1, ih2, by linarith⟩
  exact (htriple m).1

end Papers.arxiv_2407_17121

public section

open scoped Nat

namespace Papers.arxiv_2407_17121

/-! ### 1. Upper Summation Bound and Modulo-6 Tail Polynomials -/

/-- Upper summation bound $m$ for the modulo-3 power-sum identity: $n/3$ if $n \equiv 0 \pmod 3$,
$(n-1)/3$ if $n \equiv 1 \pmod 3$, and $(n-2)/3$ if $n \equiv 2 \pmod 3$. -/
@[expose] def modThreeUpperBound (n : ℕ) : ℕ :=
  if n % 3 = 0 then n / 3 else if n % 3 = 1 then (n - 1) / 3 else (n - 2) / 3

/-- Definitional unfolding of `modThreeUpperBound`. -/
theorem modThreeUpperBound_def (n : ℕ) :
    modThreeUpperBound n =
      if n % 3 = 0 then n / 3 else if n % 3 = 1 then (n - 1) / 3 else (n - 2) / 3 :=
  rfl

/-- For every natural number `n`, `modThreeUpperBound n = n / 3`. -/
@[simp, grind =]
theorem modThreeUpperBound_eq_div_three (n : ℕ) : modThreeUpperBound n = n / 3 := by
  rw [modThreeUpperBound_def]
  split_ifs <;> omega

/-- Rational modulo-6 tail polynomial $q_n(x)$ from the modulo-3 power-sum identity:
`0` for `n % 6 ∈ {1, 5}`, `(x - 1) * x` for `n % 6 ∈ {2, 4}`, `(3 / 2) * ((x - 1) * x)` for
`n % 6 = 3`, and `-(1 / 2) * ((x - 1) * x)` for `n % 6 = 0`. -/
@[expose] def modThreeTailPoly (n : ℕ) (x : ℚ) : ℚ :=
  if n % 6 = 1 then 0
  else if n % 6 = 2 then (x - 1) * x
  else if n % 6 = 3 then (3 / 2 : ℚ) * ((x - 1) * x)
  else if n % 6 = 4 then (x - 1) * x
  else if n % 6 = 5 then 0
  else -(1 / 2 : ℚ) * ((x - 1) * x)

/-- Definitional unfolding of `modThreeTailPoly`. -/
theorem modThreeTailPoly_def (n : ℕ) (x : ℚ) :
    modThreeTailPoly n x =
      if n % 6 = 1 then 0
      else if n % 6 = 2 then (x - 1) * x
      else if n % 6 = 3 then (3 / 2 : ℚ) * ((x - 1) * x)
      else if n % 6 = 4 then (x - 1) * x
      else if n % 6 = 5 then 0
      else -(1 / 2 : ℚ) * ((x - 1) * x) :=
  rfl

/-- Value of `modThreeTailPoly` when `n % 6 = 1`. -/
@[simp, grind =]
theorem modThreeTailPoly_mod_six_eq_one {n : ℕ} (hn : n % 6 = 1) (x : ℚ) :
    modThreeTailPoly n x = 0 := by
  rw [modThreeTailPoly_def, hn]
  simp

/-- Value of `modThreeTailPoly` when `n % 6 = 2`. -/
@[simp, grind =]
theorem modThreeTailPoly_mod_six_eq_two {n : ℕ} (hn : n % 6 = 2) (x : ℚ) :
    modThreeTailPoly n x = (x - 1) * x := by
  rw [modThreeTailPoly_def, hn]
  simp

/-- Value of `modThreeTailPoly` when `n % 6 = 3`. -/
@[simp, grind =]
theorem modThreeTailPoly_mod_six_eq_three {n : ℕ} (hn : n % 6 = 3) (x : ℚ) :
    modThreeTailPoly n x = (3 / 2 : ℚ) * ((x - 1) * x) := by
  rw [modThreeTailPoly_def, hn]
  simp

/-- Value of `modThreeTailPoly` when `n % 6 = 4`. -/
@[simp, grind =]
theorem modThreeTailPoly_mod_six_eq_four {n : ℕ} (hn : n % 6 = 4) (x : ℚ) :
    modThreeTailPoly n x = (x - 1) * x := by
  rw [modThreeTailPoly_def, hn]
  simp

/-- Value of `modThreeTailPoly` when `n % 6 = 5`. -/
@[simp, grind =]
theorem modThreeTailPoly_mod_six_eq_five {n : ℕ} (hn : n % 6 = 5) (x : ℚ) :
    modThreeTailPoly n x = 0 := by
  rw [modThreeTailPoly_def, hn]
  simp

/-- Value of `modThreeTailPoly` when `n % 6 = 0`. -/
@[simp, grind =]
theorem modThreeTailPoly_mod_six_eq_zero {n : ℕ} (hn : n % 6 = 0) (x : ℚ) :
    modThreeTailPoly n x = -(1 / 2 : ℚ) * ((x - 1) * x) := by
  rw [modThreeTailPoly_def, hn]
  simp

/-- Modulo-6 invariance of `modThreeTailPoly`: if `n ≡ r [MOD 6]`, then
`modThreeTailPoly n x = modThreeTailPoly r x` (in particular for `0 < n` and `1 ≤ r ≤ 6`). -/
theorem modThreeTailPoly_eq_of_modeq {n r : ℕ} (hmod : n ≡ r [MOD 6]) (x : ℚ) :
    modThreeTailPoly n x = modThreeTailPoly r x := by
  rw [modThreeTailPoly_def, modThreeTailPoly_def, Nat.ModEq] at *
  simp [hmod]

/-- Exact integer modulo-6 tail polynomial for `n : ℕ` and `x : ℤ`, using `(x - 1) * x / 2`:
`0` for `n % 6 ∈ {1, 5}`, `(x - 1) * x` for `n % 6 ∈ {2, 4}`, `3 * ((x - 1) * x / 2)` for
`n % 6 = 3`, and `-((x - 1) * x / 2)` for `n % 6 = 0`. -/
@[expose] def modThreeTailInt (n : ℕ) (x : ℤ) : ℤ :=
  if n % 6 = 1 then 0
  else if n % 6 = 2 then (x - 1) * x
  else if n % 6 = 3 then 3 * ((x - 1) * x / 2)
  else if n % 6 = 4 then (x - 1) * x
  else if n % 6 = 5 then 0
  else -((x - 1) * x / 2)

/-- Definitional unfolding of `modThreeTailInt`. -/
theorem modThreeTailInt_def (n : ℕ) (x : ℤ) :
    modThreeTailInt n x =
      if n % 6 = 1 then 0
      else if n % 6 = 2 then (x - 1) * x
      else if n % 6 = 3 then 3 * ((x - 1) * x / 2)
      else if n % 6 = 4 then (x - 1) * x
      else if n % 6 = 5 then 0
      else -((x - 1) * x / 2) :=
  rfl

/-- Value of `modThreeTailInt` when `n % 6 = 1`. -/
@[simp, grind =]
theorem modThreeTailInt_mod_six_eq_one {n : ℕ} (hn : n % 6 = 1) (x : ℤ) :
    modThreeTailInt n x = 0 := by
  rw [modThreeTailInt_def, hn]
  simp

/-- Value of `modThreeTailInt` when `n % 6 = 2`. -/
@[simp, grind =]
theorem modThreeTailInt_mod_six_eq_two {n : ℕ} (hn : n % 6 = 2) (x : ℤ) :
    modThreeTailInt n x = (x - 1) * x := by
  rw [modThreeTailInt_def, hn]
  simp

/-- Value of `modThreeTailInt` when `n % 6 = 3`. -/
@[simp, grind =]
theorem modThreeTailInt_mod_six_eq_three {n : ℕ} (hn : n % 6 = 3) (x : ℤ) :
    modThreeTailInt n x = 3 * ((x - 1) * x / 2) := by
  rw [modThreeTailInt_def, hn]
  simp

/-- Value of `modThreeTailInt` when `n % 6 = 4`. -/
@[simp, grind =]
theorem modThreeTailInt_mod_six_eq_four {n : ℕ} (hn : n % 6 = 4) (x : ℤ) :
    modThreeTailInt n x = (x - 1) * x := by
  rw [modThreeTailInt_def, hn]
  simp

/-- Value of `modThreeTailInt` when `n % 6 = 5`. -/
@[simp, grind =]
theorem modThreeTailInt_mod_six_eq_five {n : ℕ} (hn : n % 6 = 5) (x : ℤ) :
    modThreeTailInt n x = 0 := by
  rw [modThreeTailInt_def, hn]
  simp

/-- Value of `modThreeTailInt` when `n % 6 = 0`. -/
@[simp, grind =]
theorem modThreeTailInt_mod_six_eq_zero {n : ℕ} (hn : n % 6 = 0) (x : ℤ) :
    modThreeTailInt n x = -((x - 1) * x / 2) := by
  rw [modThreeTailInt_def, hn]
  simp

/-- Casting `modThreeTailInt n x` from `ℤ` to `ℚ` equals `modThreeTailPoly n (x : ℚ)` by the
evenness of `(x - 1) * x`. -/
theorem modThreeTailInt_cast (n : ℕ) (x : ℤ) :
    (modThreeTailInt n x : ℚ) = modThreeTailPoly n (x : ℚ) := by
  obtain ⟨t, ht⟩ := two_dvd_pred_mul x
  have hdiv : (x - 1) * x / 2 = t := by
    rw [ht, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hq : (((x : ℚ) - 1) * (x : ℚ)) = 2 * (t : ℚ) := by
    have htq := congrArg (Int.cast (R := ℚ)) ht
    push_cast at htq
    exact htq
  rw [modThreeTailInt_def, modThreeTailPoly_def]
  have hmod : n % 6 < 6 := Nat.mod_lt n (by norm_num)
  interval_cases hm : n % 6 <;> simp [hdiv, hq]
  ring

end Papers.arxiv_2407_17121

end

namespace Papers.arxiv_2407_17121

/-! ### Private Proof Steps for the Main Modulo-3 Identity -/

private def modThreeRhsInt (n : ℕ) (x : ℤ) : ℤ :=
  x +
    ∑ s ∈ Finset.Icc 1 (modThreeUpperBound n),
      3 * (n.choose (3 * s) : ℤ) *
        (iterSumThree (n - 3 * s) (x - 1) + (-1 : ℤ) ^ (s + 1) * iterSumThree (n - 3 * s) (x - 2)) +
    modThreeTailInt n x

private theorem modThreeTailInt_at_one (n : ℕ) : modThreeTailInt n 1 = 0 := by
  rw [modThreeTailInt_def]
  split_ifs <;> norm_num

private theorem modThreeTailInt_at_three_eq_three_mul (n : ℕ) :
    modThreeTailInt n 3 = 3 * modThreeTailInt n 2 := by
  rw [modThreeTailInt_def, modThreeTailInt_def]
  split_ifs <;> norm_num

private theorem modThreeTailInt_diff3 (n : ℕ) (x : ℤ) :
    modThreeTailInt n (x + 3) - 3 * modThreeTailInt n (x + 2) +
      3 * modThreeTailInt n (x + 1) - modThreeTailInt n x = 0 := by
  have htri := tri_diff3 x
  have hmod : n % 6 < 6 := Nat.mod_lt n (by norm_num)
  interval_cases hm : n % 6
  · simp only [modThreeTailInt_mod_six_eq_zero hm]; linarith
  · simp only [modThreeTailInt_mod_six_eq_one hm]; norm_num
  · simp only [modThreeTailInt_mod_six_eq_two hm]; ring
  · simp only [modThreeTailInt_mod_six_eq_three hm]; linarith
  · simp only [modThreeTailInt_mod_six_eq_four hm]; ring
  · simp only [modThreeTailInt_mod_six_eq_five hm]; norm_num

private theorem neg_one_pow_mod_six (n : ℕ) : (-1 : ℤ) ^ n = (-1 : ℤ) ^ (n % 6) := by
  have hdiv : n = 6 * (n / 6) + n % 6 := (Nat.div_add_mod n 6).symm
  conv_lhs => rw [hdiv]
  rw [pow_add, pow_mul]
  norm_num

private theorem modThree_sum_at_two (n : ℕ) :
    (∑ s ∈ Finset.Icc 1 (modThreeUpperBound n),
      3 * (n.choose (3 * s) : ℤ) *
        (iterSumThree (n - 3 * s) ((2 : ℤ) - 1) +
          (-1 : ℤ) ^ (s + 1) * iterSumThree (n - 3 * s) ((2 : ℤ) - 2))) =
      3 * (binomModThreeSum 1 n 0 - 1) := by
  have hb := binomModThreeSum_eq_add_Icc 1 1 n
  simp only [binomModThreeSum, one_pow, one_mul, mul_one] at hb ⊢
  rw [modThreeUpperBound_eq_div_three, hb]
  have hcongr :
      (∑ s ∈ Finset.Icc 1 (n / 3),
        3 * (n.choose (3 * s) : ℤ) *
          (iterSumThree (n - 3 * s) ((2 : ℤ) - 1) +
            (-1 : ℤ) ^ (s + 1) * iterSumThree (n - 3 * s) ((2 : ℤ) - 2))) =
      ∑ s ∈ Finset.Icc 1 (n / 3), 3 * (n.choose (3 * s) : ℤ) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have h21 : (2 : ℤ) - 1 = 1 := by norm_num
    have h22 : (2 : ℤ) - 2 = 0 := by norm_num
    rw [h21, h22, iterSumThree_one, iterSumThree_of_nonpos _ le_rfl]
    ring
  rw [hcongr, ← Finset.mul_sum]
  ring

private theorem modThree_at_two_tail_balance (n : ℕ) :
    3 * (if n % 3 = 0 then (-1 : ℤ) ^ n else 0) - (-1 : ℤ) ^ n - 1 + modThreeTailInt n 2 = 0 := by
  have hm3 : n % 3 = (n % 6) % 3 := (Nat.mod_mod_of_dvd n (by norm_num : 3 ∣ 6)).symm
  have hpow := neg_one_pow_mod_six n
  have hmod : n % 6 < 6 := Nat.mod_lt n (by norm_num)
  rw [hm3, hpow, modThreeTailInt_def]
  interval_cases hm : n % 6 <;> norm_num

private theorem modThreeRhsInt_at_one (n : ℕ) : modThreeRhsInt n 1 = 1 := by
  rw [modThreeRhsInt, modThreeTailInt_at_one]
  have hsum :
      (∑ s ∈ Finset.Icc 1 (modThreeUpperBound n),
        3 * (n.choose (3 * s) : ℤ) *
          (iterSumThree (n - 3 * s) ((1 : ℤ) - 1) +
            (-1 : ℤ) ^ (s + 1) * iterSumThree (n - 3 * s) ((1 : ℤ) - 2))) = 0 := by
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [iterSumThree_of_nonpos _ (by norm_num), iterSumThree_of_nonpos _ (by norm_num)]
    ring
  rw [hsum]
  ring

private theorem modThreeRhsInt_at_two (n : ℕ) : modThreeRhsInt n 2 = 2 ^ n := by
  rw [modThreeRhsInt, modThree_sum_at_two]
  have hrel := three_mul_binomModThreeSum_sub_alt 0 n
  have h02 : (0 : ℤ) + 2 = 2 := by norm_num
  have h01 : (0 : ℤ) - 1 = -1 := by norm_num
  have h0a : (0 : ℤ) + 1 = 1 := by norm_num
  rw [h02, h01, h0a, altBinomModThreeSum_zero_eq] at hrel
  linarith [modThree_at_two_tail_balance n]

private theorem modThreeRhsInt_at_three (n : ℕ) (hn : 0 < n) : modThreeRhsInt n 3 = 3 ^ n := by
  have h2 := modThreeRhsInt_at_two n
  rw [modThreeRhsInt, modThree_sum_at_two] at h2
  rw [modThreeRhsInt, modThreeUpperBound_eq_div_three]
  have hb1 := binomModThreeSum_eq_add_Icc 1 1 n
  have hb2 := binomModThreeSum_eq_add_Icc 1 2 n
  have hc1 := binomModThreeSum_eq_add_Icc (-1) 1 n
  simp only [one_pow, one_mul] at hb1 hb2 hc1
  have hsum3 :
      (∑ s ∈ Finset.Icc 1 (n / 3),
        3 * (n.choose (3 * s) : ℤ) *
          (iterSumThree (n - 3 * s) ((3 : ℤ) - 1) +
            (-1 : ℤ) ^ (s + 1) * iterSumThree (n - 3 * s) ((3 : ℤ) - 2))) =
      3 * (binomModThreeSum 2 n 0 - 2 ^ n) + 9 * (binomModThreeSum 1 n 0 - 1) -
        3 * (altBinomModThreeSum 1 n 0 - 1) := by
    rw [binomModThreeSum, binomModThreeSum, altBinomModThreeSum, hb1, hb2, hc1]
    have hcongr :
        (∑ s ∈ Finset.Icc 1 (n / 3),
          3 * (n.choose (3 * s) : ℤ) *
            (iterSumThree (n - 3 * s) ((3 : ℤ) - 1) +
              (-1 : ℤ) ^ (s + 1) * iterSumThree (n - 3 * s) ((3 : ℤ) - 2))) =
        ∑ s ∈ Finset.Icc 1 (n / 3),
          (3 * (1 ^ (3 * s) * (n.choose (3 * s) : ℤ) * 2 ^ (n - 3 * s)) +
            9 * (1 ^ (3 * s) * (n.choose (3 * s) : ℤ) * 1 ^ (n - 3 * s)) -
            3 * ((-1 : ℤ) ^ (3 * s) * (n.choose (3 * s) : ℤ) * 1 ^ (n - 3 * s))) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have h31 : (3 : ℤ) - 1 = 2 := by norm_num
      have h32 : (3 : ℤ) - 2 = 1 := by norm_num
      rw [h31, h32, iterSumThree_two, iterSumThree_one]
      have hsign : (-1 : ℤ) ^ (s + 1) = -(-1 : ℤ) ^ (3 * s) := by
        rw [pow_succ', pow_mul]
        norm_num
      rw [hsign]
      simp only [one_pow, one_mul]
      ring
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [one_pow, one_mul]
    ring
  have hrel := three_mul_binomModThreeSum_sub_alt 1 n
  have h11 : (1 : ℤ) + 1 = 2 := by norm_num
  have h12 : (1 : ℤ) + 2 = 3 := by norm_num
  have h10 : (1 : ℤ) - 1 = 0 := by norm_num
  rw [h11, h12, h10, zero_pow hn.ne'] at hrel
  rw [hsum3, modThreeTailInt_at_three_eq_three_mul]
  linarith

private theorem modThreeRhsInt_diff3 (n : ℕ) {x : ℤ} (hx : 1 ≤ x) :
    modThreeRhsInt n (x + 3) - 3 * modThreeRhsInt n (x + 2) +
      3 * modThreeRhsInt n (x + 1) - modThreeRhsInt n x =
      (x + 3) ^ n - 3 * (x + 2) ^ n + 3 * (x + 1) ^ n - x ^ n := by
  simp only [modThreeRhsInt, modThreeUpperBound_eq_div_three]
  have htail := modThreeTailInt_diff3 n x
  have hsum_diff :
      (∑ s ∈ Finset.Icc 1 (n / 3),
        3 * (n.choose (3 * s) : ℤ) *
          (iterSumThree (n - 3 * s) (x + 3 - 1) +
            (-1 : ℤ) ^ (s + 1) * iterSumThree (n - 3 * s) (x + 3 - 2))) -
      3 * (∑ s ∈ Finset.Icc 1 (n / 3),
        3 * (n.choose (3 * s) : ℤ) *
          (iterSumThree (n - 3 * s) (x + 2 - 1) +
            (-1 : ℤ) ^ (s + 1) * iterSumThree (n - 3 * s) (x + 2 - 2))) +
      3 * (∑ s ∈ Finset.Icc 1 (n / 3),
        3 * (n.choose (3 * s) : ℤ) *
          (iterSumThree (n - 3 * s) (x + 1 - 1) +
            (-1 : ℤ) ^ (s + 1) * iterSumThree (n - 3 * s) (x + 1 - 2))) -
      (∑ s ∈ Finset.Icc 1 (n / 3),
        3 * (n.choose (3 * s) : ℤ) *
          (iterSumThree (n - 3 * s) (x - 1) +
            (-1 : ℤ) ^ (s + 1) * iterSumThree (n - 3 * s) (x - 2))) =
      3 * (binomModThreeSum (x + 2) n 0 - (x + 2) ^ n) -
        3 * (altBinomModThreeSum (x + 1) n 0 - (x + 1) ^ n) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    have hcongr :
        (∑ s ∈ Finset.Icc 1 (n / 3),
          (3 * (n.choose (3 * s) : ℤ) *
              (iterSumThree (n - 3 * s) (x + 3 - 1) +
                (-1 : ℤ) ^ (s + 1) * iterSumThree (n - 3 * s) (x + 3 - 2)) -
            3 * (3 * (n.choose (3 * s) : ℤ) *
              (iterSumThree (n - 3 * s) (x + 2 - 1) +
                (-1 : ℤ) ^ (s + 1) * iterSumThree (n - 3 * s) (x + 2 - 2))) +
            3 * (3 * (n.choose (3 * s) : ℤ) *
              (iterSumThree (n - 3 * s) (x + 1 - 1) +
                (-1 : ℤ) ^ (s + 1) * iterSumThree (n - 3 * s) (x + 1 - 2))) -
            3 * (n.choose (3 * s) : ℤ) *
              (iterSumThree (n - 3 * s) (x - 1) +
                (-1 : ℤ) ^ (s + 1) * iterSumThree (n - 3 * s) (x - 2)))) =
        ∑ s ∈ Finset.Icc 1 (n / 3),
          (3 * (1 ^ (3 * s) * (n.choose (3 * s) : ℤ) * (x + 2) ^ (n - 3 * s)) -
            3 * ((-1 : ℤ) ^ (3 * s) * (n.choose (3 * s) : ℤ) * (x + 1) ^ (n - 3 * s))) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hx31 : x + 3 - 1 = x + 2 := by omega
      have hx21 : x + 2 - 1 = x + 1 := by omega
      have hx11 : x + 1 - 1 = x := by omega
      have hx32 : x + 3 - 2 = x + 1 := by omega
      have hx22 : x + 2 - 2 = x := by omega
      have hx12 : x + 1 - 2 = x - 1 := by omega
      rw [hx31, hx21, hx11, hx32, hx22, hx12]
      have hd1 := iterSumThree_pred_diff3 (n - 3 * s) hx
      have hd2 := iterSumThree_sub_two_diff3 (n - 3 * s) hx
      have hsign : (-1 : ℤ) ^ (s + 1) = -(-1 : ℤ) ^ (3 * s) := by
        rw [pow_succ', pow_mul]
        norm_num
      have hfactor :
          3 * (n.choose (3 * s) : ℤ) * (iterSumThree (n - 3 * s) (x + 2) +
            (-1 : ℤ) ^ (s + 1) * iterSumThree (n - 3 * s) (x + 1)) -
          3 * (3 * (n.choose (3 * s) : ℤ) * (iterSumThree (n - 3 * s) (x + 1) +
            (-1 : ℤ) ^ (s + 1) * iterSumThree (n - 3 * s) x)) +
          3 * (3 * (n.choose (3 * s) : ℤ) * (iterSumThree (n - 3 * s) x +
            (-1 : ℤ) ^ (s + 1) * iterSumThree (n - 3 * s) (x - 1))) -
          3 * (n.choose (3 * s) : ℤ) * (iterSumThree (n - 3 * s) (x - 1) +
            (-1 : ℤ) ^ (s + 1) * iterSumThree (n - 3 * s) (x - 2)) =
          3 * (n.choose (3 * s) : ℤ) *
            ((iterSumThree (n - 3 * s) (x + 2) - 3 * iterSumThree (n - 3 * s) (x + 1) +
              3 * iterSumThree (n - 3 * s) x - iterSumThree (n - 3 * s) (x - 1)) +
            (-1 : ℤ) ^ (s + 1) *
              (iterSumThree (n - 3 * s) (x + 1) - 3 * iterSumThree (n - 3 * s) x +
                3 * iterSumThree (n - 3 * s) (x - 1) - iterSumThree (n - 3 * s) (x - 2))) := by ring
      rw [hfactor, hd1, hd2, hsign, one_pow, one_mul]
      ring
    rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hb := binomModThreeSum_eq_add_Icc 1 (x + 2) n
    have hc := binomModThreeSum_eq_add_Icc (-1) (x + 1) n
    rw [binomModThreeSum, hb, altBinomModThreeSum, hc]
    ring
  have hrel := three_mul_binomModThreeSum_sub_alt (x + 1) n
  have ha1 : x + 1 + 1 = x + 2 := by ring
  have ha2 : x + 1 + 2 = x + 3 := by ring
  have ha3 : x + 1 - 1 = x := by ring
  rw [ha1, ha2, ha3] at hrel
  linarith

end Papers.arxiv_2407_17121

public section

open scoped Nat

namespace Papers.arxiv_2407_17121

/-! ### 2. Exploratory Ansatz Counterexample and Main Modulo-3 Theorems -/

/-- Counterexample showing that the exploratory single-triple-sum ansatz without the second
triple sum and tail polynomial fails at `x = 2`, `n = 4`: the left-hand side equals `16`, whereas
the ansatz right-hand side equals `14`. -/
theorem naive_mod_three_ansatz_ne_at_four :
    (2 : ℚ) ^ 4 ≠
      (2 : ℚ) +
        ∑ s ∈ Finset.Icc 1 (modThreeUpperBound 4),
          (3 * (4 ! : ℚ) / (((3 * s)! : ℚ) * ((4 - 3 * s)! : ℚ))) *
            ∑ k ∈ Finset.Icc (1 : ℤ) ((2 : ℤ) - 1),
              ∑ j ∈ Finset.Icc (1 : ℤ) k,
                ∑ i ∈ Finset.Icc (1 : ℤ) j, (i : ℚ) ^ (4 - 3 * s) := by
  rw [modThreeUpperBound_eq_div_three]
  have h21 : (2 : ℤ) - 1 = 1 := by norm_num
  have h43 : 4 / 3 = 1 := by norm_num
  rw [h21, h43]
  simp only [Finset.Icc_self, Finset.sum_singleton]
  norm_num [Nat.factorial]

/-- Modulo-3 paired nested triple power-sum representation over `ℤ`: for every positive integer
`x` and every positive natural exponent `n`, `x ^ n` equals `x` plus the binomial-weighted sum of
paired nested triple sums up to `modThreeUpperBound n`, plus `modThreeTailInt n x`. -/
theorem pow_eq_add_nested_triple_sum_mod_three (x : ℤ) (hx : 0 < x) (n : ℕ) (hn : 0 < n) :
    x ^ n =
      x +
        ∑ s ∈ Finset.Icc 1 (modThreeUpperBound n),
          3 * (n.choose (3 * s) : ℤ) *
            (∑ k ∈ Finset.Icc (1 : ℤ) (x - 1),
                ∑ j ∈ Finset.Icc (1 : ℤ) k,
                  ∑ i ∈ Finset.Icc (1 : ℤ) j, i ^ (n - 3 * s) +
              ∑ k ∈ Finset.Icc (1 : ℤ) (x - 2),
                ∑ j ∈ Finset.Icc (1 : ℤ) k,
                  ∑ i ∈ Finset.Icc (1 : ℤ) j,
                    (-1 : ℤ) ^ (s + 1) * i ^ (n - 3 * s)) +
          modThreeTailInt n x := by
  have heq : modThreeRhsInt n x = x ^ n :=
    discrete_antiderivative_three_eq (f := modThreeRhsInt n) (g := fun y : ℤ ↦ y ^ n)
      ((modThreeRhsInt_at_one n).trans (one_pow n).symm)
      (modThreeRhsInt_at_two n) (modThreeRhsInt_at_three n hn)
      (fun y hy ↦ modThreeRhsInt_diff3 n hy) (by omega)
  have hrew :
      modThreeRhsInt n x =
        x +
          ∑ s ∈ Finset.Icc 1 (modThreeUpperBound n),
            3 * (n.choose (3 * s) : ℤ) *
              (∑ k ∈ Finset.Icc (1 : ℤ) (x - 1),
                  ∑ j ∈ Finset.Icc (1 : ℤ) k,
                    ∑ i ∈ Finset.Icc (1 : ℤ) j, i ^ (n - 3 * s) +
                ∑ k ∈ Finset.Icc (1 : ℤ) (x - 2),
                  ∑ j ∈ Finset.Icc (1 : ℤ) k,
                    ∑ i ∈ Finset.Icc (1 : ℤ) j,
                      (-1 : ℤ) ^ (s + 1) * i ^ (n - 3 * s)) +
            modThreeTailInt n x := by
    rw [modThreeRhsInt]
    congr 2
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    simp only [iterSumThree, iterSumTwo, iterSumOne, Finset.mul_sum]
  rw [← hrew, heq]

/-- Modulo-3 paired nested triple power-sum representation over `ℚ`: for every positive integer
`x` and every positive natural exponent `n`, `(x : ℚ) ^ n` equals `(x : ℚ)` plus the
factorial-weighted sum of paired nested triple sums up to `modThreeUpperBound n`, plus the tail
polynomial `modThreeTailPoly n (x : ℚ)`. -/
theorem pow_eq_add_nested_triple_sum_mod_three_rat (x : ℤ) (hx : 0 < x) (n : ℕ) (hn : 0 < n) :
    (x : ℚ) ^ n =
      (x : ℚ) +
        ∑ s ∈ Finset.Icc 1 (modThreeUpperBound n),
          (3 * (n ! : ℚ) / (((3 * s)! : ℚ) * ((n - 3 * s)! : ℚ))) *
            (∑ k ∈ Finset.Icc (1 : ℤ) (x - 1),
                ∑ j ∈ Finset.Icc (1 : ℤ) k,
                  ∑ i ∈ Finset.Icc (1 : ℤ) j, (i : ℚ) ^ (n - 3 * s) +
              ∑ k ∈ Finset.Icc (1 : ℤ) (x - 2),
                ∑ j ∈ Finset.Icc (1 : ℤ) k,
                  ∑ i ∈ Finset.Icc (1 : ℤ) j,
                    (-1 : ℚ) ^ (s + 1) * (i : ℚ) ^ (n - 3 * s)) +
          modThreeTailPoly n (x : ℚ) := by
  have hz := congrArg (Int.cast (R := ℚ)) (pow_eq_add_nested_triple_sum_mod_three x hx n hn)
  push_cast at hz
  rw [modThreeTailInt_cast] at hz
  rw [hz]
  congr 2
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_Icc, modThreeUpperBound_eq_div_three] at hs
  have hle : 3 * s ≤ n := by omega
  have hfact := Nat.choose_mul_factorial_mul_factorial hle
  have hcast :
      3 * ((n.choose (3 * s) : ℕ) : ℚ) =
        3 * (n ! : ℚ) / (((3 * s)! : ℚ) * ((n - 3 * s)! : ℚ)) := by
    have hq := congrArg (Nat.cast (R := ℚ)) hfact
    push_cast at hq
    have hpos1 : ((3 * s)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpos2 : ((n - 3 * s)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
    rw [← hq]
  rw [hcast]

/-! ### 3. Explicit Small-Exponent Identities (`n = 5` and `n = 4`) -/

/-- Explicit modulo-3 power-sum identity for `n = 5` over `ℤ`: for every positive integer `x`,
`x ^ 5` equals `x` plus the paired nested triple sum with `s` running up to `(5 - 2) / 3 = 1`
and zero tail polynomial. -/
theorem pow_five_eq_add_nested_triple_sum (x : ℤ) (hx : 0 < x) :
    x ^ 5 =
      x +
        ∑ s ∈ Finset.Icc 1 ((5 - 2) / 3),
          3 * (Nat.choose 5 (3 * s) : ℤ) *
            (∑ k ∈ Finset.Icc (1 : ℤ) (x - 1),
                ∑ j ∈ Finset.Icc (1 : ℤ) k,
                  ∑ i ∈ Finset.Icc (1 : ℤ) j, i ^ (5 - 3 * s) +
              ∑ k ∈ Finset.Icc (1 : ℤ) (x - 2),
                ∑ j ∈ Finset.Icc (1 : ℤ) k,
                  ∑ i ∈ Finset.Icc (1 : ℤ) j, i ^ (5 - 3 * s)) := by
  have h := pow_eq_add_nested_triple_sum_mod_three x hx 5 (by norm_num)
  have htail : modThreeTailInt 5 x = 0 := modThreeTailInt_mod_six_eq_five (by norm_num) x
  have hup : modThreeUpperBound 5 = (5 - 2) / 3 := by
    rw [modThreeUpperBound_eq_div_three]
  rw [htail, add_zero, hup] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_Icc] at hs
  have hs1 : s = 1 := by omega
  subst hs1
  simp

/-- Explicit modulo-3 power-sum identity for `n = 5` over `ℚ`: for every positive integer `x`,
`(x : ℚ) ^ 5` equals `(x : ℚ)` plus the factorial-weighted paired nested triple sum up to
`(5 - 2) / 3 = 1`. -/
theorem pow_five_eq_add_nested_triple_sum_rat (x : ℤ) (hx : 0 < x) :
    (x : ℚ) ^ 5 =
      (x : ℚ) +
        ∑ s ∈ Finset.Icc 1 ((5 - 2) / 3),
          (3 * (5 ! : ℚ) / (((3 * s)! : ℚ) * ((5 - 3 * s)! : ℚ))) *
            (∑ k ∈ Finset.Icc (1 : ℤ) (x - 1),
                ∑ j ∈ Finset.Icc (1 : ℤ) k,
                  ∑ i ∈ Finset.Icc (1 : ℤ) j, (i : ℚ) ^ (5 - 3 * s) +
              ∑ k ∈ Finset.Icc (1 : ℤ) (x - 2),
                ∑ j ∈ Finset.Icc (1 : ℤ) k,
                  ∑ i ∈ Finset.Icc (1 : ℤ) j, (i : ℚ) ^ (5 - 3 * s)) := by
  have h := congrArg (Int.cast (R := ℚ)) (pow_five_eq_add_nested_triple_sum x hx)
  push_cast at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_Icc] at hs
  have hs1 : s = 1 := by omega
  subst hs1
  norm_num [Nat.choose, Nat.factorial]

/-- Explicit modulo-3 power-sum identity for `n = 4` over `ℤ`: for every positive integer `x`,
`x ^ 4` equals `x` plus the paired nested triple sum with `s` running up to `(4 - 1) / 3 = 1`,
plus the tail polynomial `(x - 1) * x`. -/
theorem pow_four_eq_add_nested_triple_sum (x : ℤ) (hx : 0 < x) :
    x ^ 4 =
      x +
        ∑ s ∈ Finset.Icc 1 ((4 - 1) / 3),
          3 * (Nat.choose 4 (3 * s) : ℤ) *
            (∑ k ∈ Finset.Icc (1 : ℤ) (x - 1),
                ∑ j ∈ Finset.Icc (1 : ℤ) k,
                  ∑ i ∈ Finset.Icc (1 : ℤ) j, i ^ (4 - 3 * s) +
              ∑ k ∈ Finset.Icc (1 : ℤ) (x - 2),
                ∑ j ∈ Finset.Icc (1 : ℤ) k,
                  ∑ i ∈ Finset.Icc (1 : ℤ) j, i ^ (4 - 3 * s)) +
          (x - 1) * x := by
  have h := pow_eq_add_nested_triple_sum_mod_three x hx 4 (by norm_num)
  have htail : modThreeTailInt 4 x = (x - 1) * x := modThreeTailInt_mod_six_eq_four (by norm_num) x
  have hup : modThreeUpperBound 4 = (4 - 1) / 3 := by
    rw [modThreeUpperBound_eq_div_three]
  rw [htail, hup] at h
  rw [h]
  congr 2
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_Icc] at hs
  have hs1 : s = 1 := by omega
  subst hs1
  simp

/-- Explicit modulo-3 power-sum identity for `n = 4` over `ℚ`: for every positive integer `x`,
`(x : ℚ) ^ 4` equals `(x : ℚ)` plus the factorial-weighted paired nested triple sum up to
`(4 - 1) / 3 = 1`, plus `((x : ℚ) - 1) * (x : ℚ)`. -/
theorem pow_four_eq_add_nested_triple_sum_rat (x : ℤ) (hx : 0 < x) :
    (x : ℚ) ^ 4 =
      (x : ℚ) +
        ∑ s ∈ Finset.Icc 1 ((4 - 1) / 3),
          (3 * (4 ! : ℚ) / (((3 * s)! : ℚ) * ((4 - 3 * s)! : ℚ))) *
            (∑ k ∈ Finset.Icc (1 : ℤ) (x - 1),
                ∑ j ∈ Finset.Icc (1 : ℤ) k,
                  ∑ i ∈ Finset.Icc (1 : ℤ) j, (i : ℚ) ^ (4 - 3 * s) +
              ∑ k ∈ Finset.Icc (1 : ℤ) (x - 2),
                ∑ j ∈ Finset.Icc (1 : ℤ) k,
                  ∑ i ∈ Finset.Icc (1 : ℤ) j, (i : ℚ) ^ (4 - 3 * s)) +
          ((x : ℚ) - 1) * (x : ℚ) := by
  have h := congrArg (Int.cast (R := ℚ)) (pow_four_eq_add_nested_triple_sum x hx)
  push_cast at h
  rw [h]
  congr 2
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_Icc] at hs
  have hs1 : s = 1 := by omega
  subst hs1
  norm_num [Nat.choose, Nat.factorial]

end Papers.arxiv_2407_17121

end
