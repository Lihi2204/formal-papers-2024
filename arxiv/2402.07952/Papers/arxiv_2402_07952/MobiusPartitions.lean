module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Romulo L. Cruz-Simbron (Romulo Leoncio Cruz
Simbron), "On the inverse Möbius transformation and unrestricted partitions", arXiv:2402.07952v1,
https://arxiv.org/abs/2402.07952v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import Mathlib.Basic.Complex.Basic

import Papers.arxiv_2402_07952.GeneratingSeries
import Papers.arxiv_2402_07952.QSeriesLambert

/-!
# Inverse Möbius Transformation via Weighted Unrestricted Partitions

This module establishes the main weighted unrestricted partition identities relating extremal part
statistics (`smallestPart`, `largestPart`, `parts.card`, and `numDistinctParts`) to divisor sums
(the inverse Möbius transformation of an arbitrary complex sequence `a : ℕ → ℂ`), together with
specializations at `t = -1` and concrete intended-domain witnesses at `n = 6`:

1. **Weighted extremal-interval divisor identity**:
   Combining the formal generating-series coefficient extraction
   `Papers.arxiv_2402_07952.coeff_tsum_largestPart_sub_smallestPart` with the formal Heine--Lambert
   transformation `Papers.arxiv_2402_07952.tsum_qPochhammer_shift_eq_tsum_geom` and Lambert
   divisor-sum extraction `Papers.arxiv_2402_07952.coeff_tsum_lambert_eq_sum_divisors` at
   `u = (t - 1) / t` (`t ≠ 0`, `t ≠ 1`, `0 < n`) yields
   `Papers.arxiv_2402_07952.sum_partition_largestPart_sub_smallestPart_eq_sum_divisors`.
2. **Rescaled and inverse-Möbius corollaries**:
   Substituting `m ↦ t ^ m * a m` gives `sum_partition_pow_mul_eq_sum_divisors`,
   and telescoping `m ↦ a m / t ^ m - a (m - 1) / t ^ (m - 1)` under `a 0 = 0` yields the
   parameter-free divisor-sum identity `Papers.arxiv_2402_07952.sum_partition_diff_eq_sum_divisors`,
   its zero-appended form `Papers.arxiv_2402_07952.sum_partition_diff_zero_append_eq_sum_divisors`,
   and the sharpness counterexample
   `Papers.arxiv_2402_07952.exists_sum_partition_diff_ne_sum_divisors_of_a_zero_ne_zero` when
   `a 0 ≠ 0`.
3. **Alternating partition-sum specializations at `t = -1` and `n = 6` witnesses**:
   Evaluating at `t = -1` for linear, quadratic, and parity sequences produces closed forms in
   terms of `ArithmeticFunction.sigma 1`, `ArithmeticFunction.sigma 2`, and the odd-divisor count
   `#(n.divisors.filter Odd)` over `ℂ` and `ℤ`, instantiated at `n = 6` in
   `Papers.arxiv_2402_07952.mobius_partition_witnesses_six`.

## Main declarations

* `Papers.arxiv_2402_07952.sum_partition_largestPart_sub_smallestPart_eq_sum_divisors`: weighted
  partition sum of `∑ j ∈ Finset.Icc 1 π.smallestPart, a (π.largestPart - π.smallestPart + j)`
  equals `∑ d ∈ n.divisors, t ^ d * ∑ m ∈ Finset.Icc 1 d, a m / t ^ m` for `t ≠ 0`, `t ≠ 1`,
  `0 < n`.
* `Papers.arxiv_2402_07952.sum_partition_pow_mul_eq_sum_divisors`: weighted partition sum of
  `∑ j ∈ Finset.Icc 1 π.smallestPart, t ^ (π.largestPart - π.smallestPart + j) * a (...)` equals
  `∑ d ∈ n.divisors, t ^ d * ∑ m ∈ Finset.Icc 1 d, a m`.
* `Papers.arxiv_2402_07952.sum_partition_diff_eq_sum_divisors`: inverse Möbius transformation
  `∑ d ∣ n, a d` as a `t`-weighted partition sum for any `a : ℕ → ℂ` with `a 0 = 0` and `t ≠ 0`,
  `t ≠ 1`, `0 < n`.
* `Papers.arxiv_2402_07952.sum_partition_diff_zero_append_eq_sum_divisors`: zero-appended
  (`Function.update a 0 0`) inverse Möbius partition representation for an arbitrary `a : ℕ → ℂ`.
* `Papers.arxiv_2402_07952.exists_sum_partition_diff_ne_sum_divisors_of_a_zero_ne_zero`: sharpness
  witness showing the hypothesis `a 0 = 0` in `sum_partition_diff_eq_sum_divisors` cannot be
  omitted.
* `Papers.arxiv_2402_07952.sum_partition_linear_eq_sigma_add_oddDivisors`,
  `Papers.arxiv_2402_07952.two_mul_sum_partition_linear_int`: linear extremal-interval partition
  identity evaluating to `(σ₁(n) + τ_odd(n)) / 2` over `ℂ` and `ℤ`.
* `Papers.arxiv_2402_07952.sum_partition_sq_eq_sigma_two_add_sigma_one`,
  `Papers.arxiv_2402_07952.two_mul_sum_partition_sq_int`: quadratic extremal-interval partition
  identity evaluating to `(σ₂(n) + σ₁(n)) / 2` over `ℂ` and `ℤ`.
* `Papers.arxiv_2402_07952.sum_partition_parity_eq_sum_divisors`,
  `Papers.arxiv_2402_07952.sum_partition_smallestPart_eq_card_oddDivisors_complex`,
  `Papers.arxiv_2402_07952.sum_partition_smallestPart_eq_card_oddDivisors`: parity specialization
  and exact signed smallest-part partition identity for the number of odd divisors of `n`.
* `Papers.arxiv_2402_07952.mobius_partition_witnesses_six`: concrete intended-domain evaluations at
  `n = 6` (`11` partitions) for `t = 2` and `t = -1`.

## Source correspondence

Source preprint: `arXiv:2402.07952v1` (`p_mobius_paper.tex`):

* Section 2, Theorem 4 (Equation (2.4), lines 138–144) and Section 3, Proof of Theorem 4
  (lines 458–487):
  `Papers.arxiv_2402_07952.sum_partition_largestPart_sub_smallestPart_eq_sum_divisors`.
* Section 2, Corollary 1 (Equation (2.5), lines 147–156) and Section 3, Proof of Corollary 1
  (lines 489–500):
  `Papers.arxiv_2402_07952.sum_partition_pow_mul_eq_sum_divisors`.
* Section 2, Corollary 2 (Equation (2.6), lines 158–167) and Section 3, Proof of Corollary 2
  (lines 501–539):
  `Papers.arxiv_2402_07952.sum_partition_diff_eq_sum_divisors`,
  `Papers.arxiv_2402_07952.sum_partition_diff_zero_append_eq_sum_divisors`,
  `Papers.arxiv_2402_07952.exists_sum_partition_diff_ne_sum_divisors_of_a_zero_ne_zero`.
* Section 2, Example 1 (lines 169–180):
  `Papers.arxiv_2402_07952.sum_partition_linear_eq_sigma_add_oddDivisors`,
  `Papers.arxiv_2402_07952.two_mul_sum_partition_linear_int`.
* Section 2, Example 2 (lines 183–194):
  `Papers.arxiv_2402_07952.sum_partition_sq_eq_sigma_two_add_sigma_one`,
  `Papers.arxiv_2402_07952.two_mul_sum_partition_sq_int`.
* Section 2, Example 3 (lines 197–206):
  `Papers.arxiv_2402_07952.sum_partition_parity_eq_sum_divisors`,
  `Papers.arxiv_2402_07952.sum_partition_smallestPart_eq_card_oddDivisors_complex`,
  `Papers.arxiv_2402_07952.sum_partition_smallestPart_eq_card_oddDivisors`.
-/

@[expose] public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2402_07952

open Nat.Partition

/-! ### Section 1: Main Weighted Partition Divisor Identity and Inverse Möbius Corollaries -/

private theorem inner_qPochhammer_eq_lambert_mul (t u : ℂ) (h1u : (1 - u) * t = 1) (m : ℕ+) :
    (∑' i : ℕ,
        PowerSeries.C (t * u) *
          TauCeti.qPochhammer
            (PowerSeries.C ((1 - u) * t) * PowerSeries.X ^ (i + 1))
            PowerSeries.X ((m : ℕ) - 1) *
          (TauCeti.qPochhammer
            (PowerSeries.C t * PowerSeries.X ^ (i + 1)) PowerSeries.X (m : ℕ))⁻¹ *
          (PowerSeries.X : ℂ⟦X⟧) ^ ((m : ℕ) + i)) =
      PowerSeries.C (t * u) *
        ∑' j : ℕ,
          PowerSeries.C (t ^ j) * (PowerSeries.X : ℂ⟦X⟧) ^ ((m : ℕ) + j) *
            (1 - (PowerSeries.X : ℂ⟦X⟧) ^ ((m : ℕ) + j))⁻¹ := by
  have hterm : ∀ i : ℕ,
      PowerSeries.C (t * u) *
          TauCeti.qPochhammer
            (PowerSeries.C ((1 - u) * t) * PowerSeries.X ^ (i + 1))
            PowerSeries.X ((m : ℕ) - 1) *
          (TauCeti.qPochhammer
            (PowerSeries.C t * PowerSeries.X ^ (i + 1)) PowerSeries.X (m : ℕ))⁻¹ *
          (PowerSeries.X : ℂ⟦X⟧) ^ ((m : ℕ) + i) =
        PowerSeries.C (t * u) *
          (TauCeti.qPochhammer ((PowerSeries.X : ℂ⟦X⟧) ^ (i + 1)) PowerSeries.X ((m : ℕ) - 1) *
            (TauCeti.qPochhammer
              (PowerSeries.C t * (PowerSeries.X : ℂ⟦X⟧) ^ (i + 1)) PowerSeries.X (m : ℕ))⁻¹ *
            (PowerSeries.X : ℂ⟦X⟧) ^ ((m : ℕ) + i)) := by
    intro i
    rw [h1u, map_one, one_mul]
    ring
  simp_rw [hterm]
  rw [((summable_qPochhammer_shift t (m : ℕ)).hasSum.mul_left
    (PowerSeries.C (t * u))).tsum_eq,
    tsum_qPochhammer_shift_eq_tsum_geom t (Nat.succ_le_of_lt m.pos)]

/-- For any complex sequence `a : ℕ → ℂ`, parameter `t : ℂ` with `t ≠ 0` and `t ≠ 1`, and positive
integer `n`, weighting unrestricted partitions `π` of `n` by
`t ^ (π.parts.card - 1) * ((t - 1) / t) ^ (π.numDistinctParts - 1)` against the extremal-interval
sum `∑ j ∈ Finset.Icc 1 π.smallestPart, a (π.largestPart - π.smallestPart + j)` yields the divisor
sum `∑ d ∈ n.divisors, t ^ d * ∑ m ∈ Finset.Icc 1 d, a m / t ^ m`. -/
theorem sum_partition_largestPart_sub_smallestPart_eq_sum_divisors (a : ℕ → ℂ)
    {t : ℂ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) {n : ℕ} (hn : 0 < n) :
    (∑ π : n.Partition,
        t ^ (π.parts.card - 1) * ((t - 1) / t) ^ (π.numDistinctParts - 1) *
          ∑ j ∈ Finset.Icc 1 π.smallestPart, a (π.largestPart - π.smallestPart + j)) =
      ∑ d ∈ n.divisors, t ^ d * ∑ m ∈ Finset.Icc 1 d, a m / t ^ m := by
  set u : ℂ := (t - 1) / t
  have htu : t * u = t - 1 := mul_div_cancel₀ (t - 1) ht0
  have htu0 : t * u ≠ 0 := by
    rw [htu]
    exact sub_ne_zero.mpr ht1
  have h1u : (1 - u) * t = 1 := by
    rw [sub_mul, one_mul, div_mul_cancel₀ (t - 1) ht0]
    ring
  apply mul_left_cancel₀ htu0
  have hrhs_part :
      (t * u) *
          (∑ π : n.Partition,
            t ^ (π.parts.card - 1) * u ^ (π.numDistinctParts - 1) *
              ∑ j ∈ Finset.Icc 1 π.smallestPart, a (π.largestPart - π.smallestPart + j)) =
        ∑ π : n.Partition,
          t ^ π.parts.card * u ^ π.numDistinctParts *
            ∑ j ∈ Finset.Icc 1 π.smallestPart, a (π.largestPart - π.smallestPart + j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    have hq_pos : 0 < π.numDistinctParts := numDistinctParts_pos hn π
    have hk_pos : 0 < π.parts.card := hq_pos.trans_le (numDistinctParts_le_card_parts π)
    have hk_eq : (π.parts.card - 1) + 1 = π.parts.card := Nat.sub_add_cancel hk_pos
    have hq_eq : (π.numDistinctParts - 1) + 1 = π.numDistinctParts := Nat.sub_add_cancel hq_pos
    calc
      (t * u) *
          (t ^ (π.parts.card - 1) * u ^ (π.numDistinctParts - 1) *
            ∑ j ∈ Finset.Icc 1 π.smallestPart, a (π.largestPart - π.smallestPart + j))
        = (t ^ (π.parts.card - 1) * t) * (u ^ (π.numDistinctParts - 1) * u) *
            ∑ j ∈ Finset.Icc 1 π.smallestPart, a (π.largestPart - π.smallestPart + j) := by ring
      _ = t ^ π.parts.card * u ^ π.numDistinctParts *
            ∑ j ∈ Finset.Icc 1 π.smallestPart, a (π.largestPart - π.smallestPart + j) := by
          rw [← pow_succ, ← pow_succ, hk_eq, hq_eq]
  rw [hrhs_part, ← coeff_tsum_largestPart_sub_smallestPart a t u hn]
  simp_rw [inner_qPochhammer_eq_lambert_mul t u h1u]
  have houter : ∀ m : ℕ+,
      PowerSeries.C (a m) *
          (PowerSeries.C (t * u) *
            ∑' j : ℕ,
              PowerSeries.C (t ^ j) * (PowerSeries.X : ℂ⟦X⟧) ^ ((m : ℕ) + j) *
                (1 - (PowerSeries.X : ℂ⟦X⟧) ^ ((m : ℕ) + j))⁻¹) =
        PowerSeries.C (t * u) *
          (PowerSeries.C (a m) *
            ∑' j : ℕ,
              PowerSeries.C (t ^ j) * (PowerSeries.X : ℂ⟦X⟧) ^ ((m : ℕ) + j) *
                (1 - (PowerSeries.X : ℂ⟦X⟧) ^ ((m : ℕ) + j))⁻¹) := fun _ ↦ by ring
  simp_rw [houter]
  rw [((summable_lambert a t).hasSum.mul_left (PowerSeries.C (t * u))).tsum_eq,
    PowerSeries.coeff_C_mul, coeff_tsum_lambert_eq_sum_divisors a ht0 hn]

/-- Rescaled extremal-interval partition identity: for any `a : ℕ → ℂ`, `t ≠ 0`, `t ≠ 1`, and
`0 < n`, weighting `a (π.largestPart - π.smallestPart + j)` by
`t ^ (π.largestPart - π.smallestPart + j)` eliminates the negative powers of `t` inside the inner
divisor sum. -/
theorem sum_partition_pow_mul_eq_sum_divisors (a : ℕ → ℂ)
    {t : ℂ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) {n : ℕ} (hn : 0 < n) :
    (∑ π : n.Partition,
        t ^ (π.parts.card - 1) * ((t - 1) / t) ^ (π.numDistinctParts - 1) *
          ∑ j ∈ Finset.Icc 1 π.smallestPart,
            t ^ (π.largestPart - π.smallestPart + j) *
              a (π.largestPart - π.smallestPart + j)) =
      ∑ d ∈ n.divisors, t ^ d * ∑ m ∈ Finset.Icc 1 d, a m := by
  rw [sum_partition_largestPart_sub_smallestPart_eq_sum_divisors
    (fun m ↦ t ^ m * a m) ht0 ht1 hn]
  refine Finset.sum_congr rfl fun d _ ↦ congrArg (t ^ d * ·) ?_
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  exact mul_div_cancel_left₀ (a m) (pow_ne_zero m ht0)

private theorem sum_Icc_one_sub_pred (b : ℕ → ℂ) (d : ℕ) :
    (∑ m ∈ Finset.Icc 1 d, (b m - b (m - 1))) = b d - b 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos d), ih, Nat.add_sub_cancel]
    ring

/-- **Inverse Möbius transformation via weighted unrestricted partitions**: for any complex sequence
`a : ℕ → ℂ` satisfying `a 0 = 0`, any parameter `t : ℂ` with `t ≠ 0` and `t ≠ 1`, and any `0 < n`,
the `t`-weighted unrestricted partition sum of `a (l(π) - s(π) + j) - t * a (l(π) - s(π) + j - 1)`
equals the parameter-independent divisor sum `∑ d ∈ n.divisors, a d`. -/
theorem sum_partition_diff_eq_sum_divisors {a : ℕ → ℂ} (ha0 : a 0 = 0)
    {t : ℂ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) {n : ℕ} (hn : 0 < n) :
    (∑ π : n.Partition,
        t ^ (π.parts.card - 1) * ((t - 1) / t) ^ (π.numDistinctParts - 1) *
          ∑ j ∈ Finset.Icc 1 π.smallestPart,
            (a (π.largestPart - π.smallestPart + j) -
              t * a (π.largestPart - π.smallestPart + j - 1))) =
      ∑ d ∈ n.divisors, a d := by
  let b : ℕ → ℂ := fun m ↦ a m / t ^ m
  have hb0 : b 0 = 0 := by simp [b, ha0]
  have hstep : ∀ {k : ℕ}, 1 ≤ k →
      t ^ k * (b k - b (k - 1)) = a k - t * a (k - 1) := by
    rintro (_ | k) hk
    · omega
    · have htk : t ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) ht0
      have htk1 : t ^ k ≠ 0 := pow_ne_zero k ht0
      have hpow : t ^ (k + 1) = t * t ^ k := by
        rw [pow_succ]
        ring
      dsimp only [b]
      rw [Nat.add_sub_cancel, mul_sub, mul_div_cancel₀ (a (k + 1)) htk, hpow, mul_assoc,
        mul_div_cancel₀ (a k) htk1]
  have hlhs :
      (∑ π : n.Partition,
          t ^ (π.parts.card - 1) * ((t - 1) / t) ^ (π.numDistinctParts - 1) *
            ∑ j ∈ Finset.Icc 1 π.smallestPart,
              (a (π.largestPart - π.smallestPart + j) -
                t * a (π.largestPart - π.smallestPart + j - 1))) =
        ∑ π : n.Partition,
          t ^ (π.parts.card - 1) * ((t - 1) / t) ^ (π.numDistinctParts - 1) *
            ∑ j ∈ Finset.Icc 1 π.smallestPart,
              t ^ (π.largestPart - π.smallestPart + j) *
                (b (π.largestPart - π.smallestPart + j) -
                  b (π.largestPart - π.smallestPart + j - 1)) := by
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    exact (hstep (Nat.le_add_left_of_le hj1)).symm
  rw [hlhs, sum_partition_pow_mul_eq_sum_divisors (fun m ↦ b m - b (m - 1)) ht0 ht1 hn]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [sum_Icc_one_sub_pred b d, hb0, sub_zero]
  exact mul_div_cancel₀ (a d) (pow_ne_zero d ht0)

/-- Zero-appended form of `sum_partition_diff_eq_sum_divisors`: for an arbitrary
sequence `a : ℕ → ℂ` (without assuming `a 0 = 0`), replacing `a` by `Function.update a 0 0` on the
partition side recovers `∑ d ∈ n.divisors, a d` for every `t ≠ 0`, `t ≠ 1`, and `0 < n`. -/
theorem sum_partition_diff_zero_append_eq_sum_divisors (a : ℕ → ℂ)
    {t : ℂ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) {n : ℕ} (hn : 0 < n) :
    (∑ π : n.Partition,
        t ^ (π.parts.card - 1) * ((t - 1) / t) ^ (π.numDistinctParts - 1) *
          ∑ j ∈ Finset.Icc 1 π.smallestPart,
            (Function.update a 0 0 (π.largestPart - π.smallestPart + j) -
              t * Function.update a 0 0 (π.largestPart - π.smallestPart + j - 1))) =
      ∑ d ∈ n.divisors, a d := by
  rw [sum_partition_diff_eq_sum_divisors (Function.update_self 0 0 a) ht0 ht1 hn]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  exact Function.update_of_ne hd0 0 a

private theorem univ_partition_one :
    (Finset.univ : Finset (1 : ℕ).Partition) = {indiscrete 1} := by
  ext π
  simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
  exact Subsingleton.elim π (indiscrete 1)

/-- Sharpness of the hypothesis `a 0 = 0` in `sum_partition_diff_eq_sum_divisors`:
there exist `a : ℕ → ℂ` with `a 0 ≠ 0`, `t : ℂ` with `t ≠ 0` and `t ≠ 1`, and `n > 0` for which
the weighted partition difference sum does not equal `∑ d ∈ n.divisors, a d`. -/
theorem exists_sum_partition_diff_ne_sum_divisors_of_a_zero_ne_zero :
    ∃ (a : ℕ → ℂ) (t : ℂ) (n : ℕ),
      a 0 ≠ 0 ∧ t ≠ 0 ∧ t ≠ 1 ∧ 0 < n ∧
        (∑ π : n.Partition,
            t ^ (π.parts.card - 1) * ((t - 1) / t) ^ (π.numDistinctParts - 1) *
              ∑ j ∈ Finset.Icc 1 π.smallestPart,
                (a (π.largestPart - π.smallestPart + j) -
                  t * a (π.largestPart - π.smallestPart + j - 1))) ≠
          ∑ d ∈ n.divisors, a d := by
  refine ⟨fun m ↦ if m = 0 then 1 else 0, -1, 1, by simp, by norm_num, by norm_num,
    Nat.one_pos, ?_⟩
  rw [univ_partition_one, Finset.sum_singleton, numDistinctParts_indiscrete Nat.one_pos,
    smallestPart_indiscrete 1, largestPart_indiscrete 1]
  have hcard : (indiscrete 1).parts.card = 1 := by
    rw [indiscrete_parts one_ne_zero]
    rfl
  rw [hcard, Finset.Icc_self, Finset.sum_singleton, Nat.divisors_one, Finset.sum_singleton]
  norm_num

/-! ### Section 2: Alternating Partition Identities at `t = -1` -/

/-- Specializing the main weighted partition identity to `a m = m` and `t = -1` expresses
`(σ₁(n) + τ_odd(n)) / 2` as an alternating sum over unrestricted partitions of `n > 0`. -/
theorem sum_partition_linear_eq_sigma_add_oddDivisors {n : ℕ} (hn : 0 < n) :
    (∑ π : n.Partition,
        (-1 : ℂ) ^ (π.parts.card - 1) * (2 : ℂ) ^ (π.numDistinctParts - 1) *
          ∑ j ∈ Finset.Icc 1 π.smallestPart,
            ((π.largestPart - π.smallestPart + j : ℕ) : ℂ)) =
      ((ArithmeticFunction.sigma 1 n : ℂ) + (#(n.divisors.filter Odd) : ℂ)) / 2 := by
  have htwo : ((-1 : ℂ) - 1) / (-1 : ℂ) = 2 := by norm_num
  conv_lhs => rw [← htwo]
  rw [sum_partition_largestPart_sub_smallestPart_eq_sum_divisors
    (fun m : ℕ ↦ (m : ℂ)) (by norm_num) (by norm_num) hn]
  exact sum_divisors_linear_alternating hn

/-- Integer form of `sum_partition_linear_eq_sigma_add_oddDivisors` for `0 < n`. -/
theorem two_mul_sum_partition_linear_int {n : ℕ} (hn : 0 < n) :
    2 *
        (∑ π : n.Partition,
          (-1 : ℤ) ^ (π.parts.card - 1) * (2 : ℤ) ^ (π.numDistinctParts - 1) *
            ∑ j ∈ Finset.Icc 1 π.smallestPart,
              ((π.largestPart - π.smallestPart + j : ℕ) : ℤ)) =
      (ArithmeticFunction.sigma 1 n : ℤ) + (#(n.divisors.filter Odd) : ℤ) := by
  apply Int.cast_injective (α := ℂ)
  simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_sum, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_add, Int.cast_natCast]
  rw [sum_partition_linear_eq_sigma_add_oddDivisors hn]
  ring

/-- Specializing the main weighted partition identity to `a m = m ^ 2` and `t = -1` expresses
`(σ₂(n) + σ₁(n)) / 2` as an alternating sum over unrestricted partitions of `n > 0`. -/
theorem sum_partition_sq_eq_sigma_two_add_sigma_one {n : ℕ} (hn : 0 < n) :
    (∑ π : n.Partition,
        (-1 : ℂ) ^ (π.parts.card - 1) * (2 : ℂ) ^ (π.numDistinctParts - 1) *
          ∑ j ∈ Finset.Icc 1 π.smallestPart,
            ((π.largestPart - π.smallestPart + j : ℕ) : ℂ) ^ 2) =
      ((ArithmeticFunction.sigma 2 n : ℂ) + (ArithmeticFunction.sigma 1 n : ℂ)) / 2 := by
  have htwo : ((-1 : ℂ) - 1) / (-1 : ℂ) = 2 := by norm_num
  conv_lhs => rw [← htwo]
  rw [sum_partition_largestPart_sub_smallestPart_eq_sum_divisors
    (fun m : ℕ ↦ (m : ℂ) ^ 2) (by norm_num) (by norm_num) hn]
  exact sum_divisors_sq_alternating hn

/-- Integer form of `sum_partition_sq_eq_sigma_two_add_sigma_one` for `0 < n`. -/
theorem two_mul_sum_partition_sq_int {n : ℕ} (hn : 0 < n) :
    2 *
        (∑ π : n.Partition,
          (-1 : ℤ) ^ (π.parts.card - 1) * (2 : ℤ) ^ (π.numDistinctParts - 1) *
            ∑ j ∈ Finset.Icc 1 π.smallestPart,
              ((π.largestPart - π.smallestPart + j : ℕ) : ℤ) ^ 2) =
      (ArithmeticFunction.sigma 2 n : ℤ) + (ArithmeticFunction.sigma 1 n : ℤ) := by
  apply Int.cast_injective (α := ℂ)
  simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_sum, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_add, Int.cast_natCast]
  rw [sum_partition_sq_eq_sigma_two_add_sigma_one hn]
  ring

/-- Specializing `sum_partition_diff_eq_sum_divisors` to the parity indicator
`a m = (1 - (-1) ^ m) / 2` (`a_{2k} = 0`, `a_{2k+1} = 1`) and `t = -1` equates the constant-inner
partition sum with `∑ d ∈ n.divisors, (1 - (-1) ^ d) / 2` for `0 < n`. -/
theorem sum_partition_parity_eq_sum_divisors {n : ℕ} (hn : 0 < n) :
    (∑ π : n.Partition,
        (-1 : ℂ) ^ (π.parts.card - 1) * (2 : ℂ) ^ (π.numDistinctParts - 1) *
          ∑ _j ∈ Finset.Icc 1 π.smallestPart, (1 : ℂ)) =
      ∑ d ∈ n.divisors, (1 - (-1 : ℂ) ^ d) / 2 := by
  let a : ℕ → ℂ := fun m ↦ (1 - (-1 : ℂ) ^ m) / 2
  have ha0 : a 0 = 0 := by simp [a]
  have htwo : ((-1 : ℂ) - 1) / (-1 : ℂ) = 2 := by norm_num
  have hstep : ∀ {k : ℕ}, 1 ≤ k → a k - (-1 : ℂ) * a (k - 1) = 1 := by
    rintro (_ | k) hk
    · omega
    · dsimp only [a]
      rw [Nat.add_sub_cancel, pow_succ]
      ring
  have hlhs :
      (∑ π : n.Partition,
          (-1 : ℂ) ^ (π.parts.card - 1) * (2 : ℂ) ^ (π.numDistinctParts - 1) *
            ∑ _j ∈ Finset.Icc 1 π.smallestPart, (1 : ℂ)) =
        ∑ π : n.Partition,
          (-1 : ℂ) ^ (π.parts.card - 1) * (((-1 : ℂ) - 1) / (-1 : ℂ)) ^ (π.numDistinctParts - 1) *
            ∑ j ∈ Finset.Icc 1 π.smallestPart,
              (a (π.largestPart - π.smallestPart + j) -
                (-1 : ℂ) * a (π.largestPart - π.smallestPart + j - 1)) := by
    rw [htwo]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    exact (hstep (Nat.le_add_left_of_le hj1)).symm
  rw [hlhs, sum_partition_diff_eq_sum_divisors ha0 (by norm_num) (by norm_num) hn]

/-- Complex-valued smallest-part partition identity: for `0 < n`, weighting unrestricted partitions
`π` of `n` by `(-1) ^ (π.parts.card - 1) * 2 ^ (π.numDistinctParts - 1) * π.smallestPart` counts
the odd divisors of `n`. -/
theorem sum_partition_smallestPart_eq_card_oddDivisors_complex {n : ℕ} (hn : 0 < n) :
    (∑ π : n.Partition,
        (-1 : ℂ) ^ (π.parts.card - 1) * (2 : ℂ) ^ (π.numDistinctParts - 1) *
          (π.smallestPart : ℂ)) =
      (#(n.divisors.filter Odd) : ℂ) := by
  rw [← sum_divisors_one_sub_neg_one_pow_div_two hn,
    ← sum_partition_parity_eq_sum_divisors hn]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  congr 1
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]

/-- Integer-valued smallest-part partition identity: for `0 < n`, weighting unrestricted partitions
`π` of `n` by `(-1) ^ (π.parts.card - 1) * 2 ^ (π.numDistinctParts - 1) * π.smallestPart` equals
the number of odd divisors of `n`. -/
theorem sum_partition_smallestPart_eq_card_oddDivisors {n : ℕ} (hn : 0 < n) :
    (∑ π : n.Partition,
        (-1 : ℤ) ^ (π.parts.card - 1) * (2 : ℤ) ^ (π.numDistinctParts - 1) *
          (π.smallestPart : ℤ)) =
      (#(n.divisors.filter Odd) : ℤ) := by
  apply Int.cast_injective (α := ℂ)
  push_cast
  exact sum_partition_smallestPart_eq_card_oddDivisors_complex hn

/-! ### Section 3: Non-Degenerate Intended-Domain Witnesses at `n = 6` -/

private def partitionSixPartsFinset : Finset (Multiset ℕ) :=
  ({[6], [5, 1], [4, 2], [4, 1, 1], [3, 3], [3, 2, 1], [3, 1, 1, 1],
    [2, 2, 2], [2, 2, 1, 1], [2, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1]} : Finset (List ℕ)).image
    (fun l : List ℕ ↦ (l : Multiset ℕ))

private theorem mem_partitionSixLists_of_partition (μ : (6 : ℕ).Partition) :
    μ.parts.sort (· ≥ ·) ∈
      ({[6], [5, 1], [4, 2], [4, 1, 1], [3, 3], [3, 2, 1], [3, 1, 1, 1],
        [2, 2, 2], [2, 2, 1, 1], [2, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1]} : Finset (List ℕ)) := by
  have hs := Multiset.pairwise_sort μ.parts (· ≥ ·)
  have hp : ∀ x ∈ μ.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦ μ.parts_pos (by simpa using hx)
  have hsum : (μ.parts.sort (· ≥ ·)).sum = 6 := sum_sort_parts μ
  generalize μ.parts.sort (· ≥ ·) = w at hs hp hsum ⊢
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, t⟩⟩⟩⟩⟩⟩⟩
  all_goals simp_all
  all_goals omega

private theorem card_partition_six : Fintype.card (6 : ℕ).Partition = 11 := by
  have himg : (Finset.univ : Finset (6 : ℕ).Partition).image Nat.Partition.parts =
      partitionSixPartsFinset := by
    ext m
    simp only [Finset.mem_image, Finset.mem_univ, true_and, partitionSixPartsFinset]
    constructor
    · rintro ⟨μ, rfl⟩
      exact ⟨μ.parts.sort (· ≥ ·), mem_partitionSixLists_of_partition μ, Multiset.sort_eq _ _⟩
    · rintro ⟨l, hl, rfl⟩
      have hpos : ∀ x ∈ l, x ≠ 0 := by
        revert l
        decide
      have hsum : (l : Multiset ℕ).sum = 6 := by
        revert l
        decide
      refine ⟨ofSums 6 (l : Multiset ℕ) hsum, ?_⟩
      simp only [ofSums_parts]
      exact Multiset.filter_eq_self.mpr fun x hx ↦ hpos x (Multiset.mem_coe.mp hx)
  have hinj : Function.Injective (Nat.Partition.parts (n := 6)) := fun _ _ ↦ Nat.Partition.ext
  calc
    Fintype.card (6 : ℕ).Partition = (Finset.univ : Finset (6 : ℕ).Partition).card := rfl
    _ = ((Finset.univ : Finset (6 : ℕ).Partition).image Nat.Partition.parts).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ = partitionSixPartsFinset.card := by rw [himg]
    _ = 11 := by decide

/-- Concrete intended-domain evaluations at `n = 6` (`11` unrestricted partitions and `2` odd
divisors): verifies the inverse Möbius partition identity at `t = 2` with
`a m = if m = 0 then 0 else m` (value `12`), together with the linear (value `7`), quadratic
(value `31`), and smallest-part odd-divisor (value `2`) identities at `t = -1`. -/
theorem mobius_partition_witnesses_six :
    Fintype.card (6 : ℕ).Partition = 11 ∧
      #((6 : ℕ).divisors.filter Odd) = 2 ∧
      (∑ π : (6 : ℕ).Partition,
          (2 : ℂ) ^ (π.parts.card - 1) * (((2 : ℂ) - 1) / (2 : ℂ)) ^ (π.numDistinctParts - 1) *
            ∑ j ∈ Finset.Icc 1 π.smallestPart,
              ((if π.largestPart - π.smallestPart + j = 0 then (0 : ℂ)
                else ((π.largestPart - π.smallestPart + j : ℕ) : ℂ)) -
                (2 : ℂ) *
                  (if π.largestPart - π.smallestPart + j - 1 = 0 then (0 : ℂ)
                    else ((π.largestPart - π.smallestPart + j - 1 : ℕ) : ℂ)))) = 12 ∧
      (∑ π : (6 : ℕ).Partition,
          (-1 : ℂ) ^ (π.parts.card - 1) * (2 : ℂ) ^ (π.numDistinctParts - 1) *
            ∑ j ∈ Finset.Icc 1 π.smallestPart,
              ((π.largestPart - π.smallestPart + j : ℕ) : ℂ)) = 7 ∧
      (∑ π : (6 : ℕ).Partition,
          (-1 : ℂ) ^ (π.parts.card - 1) * (2 : ℂ) ^ (π.numDistinctParts - 1) *
            ∑ j ∈ Finset.Icc 1 π.smallestPart,
              ((π.largestPart - π.smallestPart + j : ℕ) : ℂ) ^ 2) = 31 ∧
      (∑ π : (6 : ℕ).Partition,
          (-1 : ℤ) ^ (π.parts.card - 1) * (2 : ℤ) ^ (π.numDistinctParts - 1) *
            (π.smallestPart : ℤ)) = 2 := by
  have h6 : 0 < 6 := by decide
  have hodd : #((6 : ℕ).divisors.filter Odd) = 2 := by decide
  have hs1 : ArithmeticFunction.sigma 1 6 = 12 := by
    rw [ArithmeticFunction.sigma_one_apply]
    decide
  have hs2 : ArithmeticFunction.sigma 2 6 = 50 := by
    rw [ArithmeticFunction.sigma_apply]
    decide
  refine ⟨card_partition_six, hodd, ?_, ?_, ?_, ?_⟩
  · rw [sum_partition_diff_eq_sum_divisors
      (a := fun m : ℕ ↦ if m = 0 then (0 : ℂ) else (m : ℂ))
      (by simp) (by norm_num) (by norm_num) h6]
    have hcongr : ∀ d ∈ (6 : ℕ).divisors,
        (if d = 0 then (0 : ℂ) else (d : ℂ)) = (d : ℂ) := by
      intro d _
      rcases d with _ | d <;> simp
    rw [Finset.sum_congr rfl hcongr, ← Nat.cast_sum, ← ArithmeticFunction.sigma_one_apply, hs1]
    norm_num
  · rw [sum_partition_linear_eq_sigma_add_oddDivisors h6, hs1, hodd]
    norm_num
  · rw [sum_partition_sq_eq_sigma_two_add_sigma_one h6, hs2, hs1]
    norm_num
  · rw [sum_partition_smallestPart_eq_card_oddDivisors h6, hodd]
    rfl

end Papers.arxiv_2402_07952
