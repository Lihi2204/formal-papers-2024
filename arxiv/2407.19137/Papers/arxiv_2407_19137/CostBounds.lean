module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew J. Young, "Completely greedy coin
   sets", arXiv:2407.19137, https://arxiv.org/abs/2407.19137v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
public import Papers.arxiv_2407_19137.CompleteGreediness
public import Papers.arxiv_2407_19137.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Cumulative Cost, Binary Coin Set Asymptotics, and Quadratic Decomposition

This module formalizes the cumulative cost function, the exact dyadic recurrence and asymptotic
uniform average cost `1/2` of the infinite binary coin set, and the quadratic decomposition of
cumulative cost for greedy coin sets from Section 4 of Andrew J. Young, *"Completely greedy coin
sets"* (`arXiv:2407.19137`).

## Main declarations

* `Papers.arxiv_2407_19137.totalCost`, `Papers.arxiv_2407_19137.intTotalCost`: cumulative
  optimal cost `cost(N ; C) = ∑ k ∈ Icc 1 N, optCost C k` and its integer-indexed extension
  vanishing at `-1`.
* `Papers.arxiv_2407_19137.totalCost_binaryCoinSet_eq`,
  `Papers.arxiv_2407_19137.totalCost_binaryCoinSet_pow_sub_one`,
  `Papers.arxiv_2407_19137.totalCost_binaryCoinSet_bounds`,
  `Papers.arxiv_2407_19137.tendsto_totalCost_binaryCoinSet_div`: exact recurrence, dyadic
  closed form, non-asymptotic logarithmic bounds, and limit `1/2` for
  `cost(N ; B) / (n(N) N)`.
* `Papers.arxiv_2407_19137.eq_greedy_quadratic_add`,
  `Papers.arxiv_2407_19137.eq_greedy_quadratic_add_real`,
  `Papers.arxiv_2407_19137.eq_greedy_quadratic_mul_sub_one`,
  `Papers.arxiv_2407_19137.eq_greedy_quadratic`,
  `Papers.arxiv_2407_19137.eq_greedy_quadratic_real`: quadratic decomposition of cumulative cost
  for a greedy coin set with maximum coin `c_n`.

## Source correspondence

* Section 4, cumulative cost & binary asymptotic: `totalCost`, `intTotalCost`,
  `totalCost_binaryCoinSet_eq`, `totalCost_binaryCoinSet_pow_sub_one`,
  `totalCost_binaryCoinSet_bounds`, `tendsto_totalCost_binaryCoinSet_div`.
* Section 4, quadratic decomposition (Eq. (2)): `eq_greedy_quadratic_add`,
  `eq_greedy_quadratic_add_real`, `eq_greedy_quadratic_mul_sub_one`, `eq_greedy_quadratic`,
  `eq_greedy_quadratic_real`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2407_19137

open Finset Filter

/-! ### Cumulative cost -/

/-- Cumulative optimal cost `cost(N ; C) = ∑ k ∈ Icc 1 N, optCost C k`. -/
noncomputable def totalCost (C : Set ℕ) (N : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 N, optCost C k

/-- Definitional unfolding lemma for `totalCost`. -/
theorem totalCost_def (C : Set ℕ) (N : ℕ) :
    totalCost C N = ∑ k ∈ Finset.Icc 1 N, optCost C k :=
  rfl

/-- Cumulative cost up to `0` is `0`. -/
@[simp]
theorem totalCost_zero (C : Set ℕ) : totalCost C 0 = 0 := by
  simp [totalCost_def]

/-- One-step recurrence for `totalCost`. -/
theorem totalCost_succ (C : Set ℕ) (N : ℕ) :
    totalCost C (N + 1) = totalCost C N + optCost C (N + 1) := by
  rw [totalCost_def, Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), ← totalCost_def]

/-- `totalCost C` is monotone in `N`. -/
theorem totalCost_mono (C : Set ℕ) {M N : ℕ} (hMN : M ≤ N) :
    totalCost C M ≤ totalCost C N := by
  rw [totalCost_def, totalCost_def]
  exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hMN)

/-- `totalCost C N` depends only on elements of `C` that are at most `N`. -/
theorem totalCost_eq_of_le {C D : Set ℕ} (N : ℕ) (hCD : ∀ x ≤ N, x ∈ C ↔ x ∈ D) :
    totalCost C N = totalCost D N := by
  rw [totalCost_def, totalCost_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
  exact optCost_eq_of_le k fun x hx ↦ hCD x (hx.trans hkN)

/-- For a greedy coin set, `totalCost C N` equals the sum of greedy costs over `1, …, N`. -/
theorem totalCost_eq_sum_grdCost {C : Set ℕ} (hg : IsGreedy C) (N : ℕ) :
    totalCost C N = ∑ k ∈ Finset.Icc 1 N, grdCost C k := by
  rw [totalCost_def]
  exact Finset.sum_congr rfl fun k _ ↦ (hg.grdCost_eq_optCost k).symm

/-- Integer-indexed cumulative cost, defined to be `0` for negative integers. -/
noncomputable def intTotalCost (C : Set ℕ) (n : ℤ) : ℕ :=
  if 0 ≤ n then totalCost C n.toNat else 0

/-- Definitional unfolding lemma for `intTotalCost`. -/
theorem intTotalCost_def (C : Set ℕ) (n : ℤ) :
    intTotalCost C n = if 0 ≤ n then totalCost C n.toNat else 0 :=
  rfl

/-- `intTotalCost C (-1) = 0`. -/
@[simp]
theorem intTotalCost_neg_one (C : Set ℕ) : intTotalCost C (-1) = 0 := by
  rw [intTotalCost_def]
  exact ite_eq_right (by omega)

/-- On nonnegative integers `n : ℕ`, `intTotalCost C n` equals `totalCost C n`. -/
@[simp]
theorem intTotalCost_ofNat (C : Set ℕ) (n : ℕ) : intTotalCost C n = totalCost C n := by
  rw [intTotalCost_def]
  simp

/-! ### Binary coin set asymptotic -/

private theorem greatestCoin_binaryCoinSet_eq {k m : ℕ} (hk : 2 ^ k ≤ m) (hm : m < 2 ^ (k + 1)) :
    greatestCoin binaryCoinSet m = 2 ^ k := by
  have hC : IsCoinSet binaryCoinSet :=
    ⟨⟨0, pow_zero 2⟩, fun _ ⟨j, hj⟩ ↦ hj ▸ pow_pos (by decide) j⟩
  refine (greatestCoin_eq_iff hC (lt_of_lt_of_le (pow_pos (by decide) k) hk)).mpr ⟨⟨k, rfl⟩, hk, ?_⟩
  rintro x ⟨j, rfl⟩ hxm
  have hlt : 2 ^ j < 2 ^ (k + 1) := lt_of_le_of_lt hxm hm
  have hjk : j ≤ k := by
    by_contra hnot
    have hle : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact Nat.pow_le_pow_right (by decide) hjk

/-- Dyadic recurrence for the cumulative cost of `binaryCoinSet`: for `2 ^ k ≤ N < 2 ^ (k + 1)`,
`totalCost binaryCoinSet N = totalCost binaryCoinSet (2 ^ k - 1) + (N - 2 ^ k + 1) +
totalCost binaryCoinSet (N - 2 ^ k)`. -/
theorem totalCost_binaryCoinSet_eq {k N : ℕ} (hk : 2 ^ k ≤ N) (hN : N < 2 ^ (k + 1)) :
    totalCost binaryCoinSet N =
      totalCost binaryCoinSet (2 ^ k - 1) + (N - 2 ^ k + 1) +
        totalCost binaryCoinSet (N - 2 ^ k) := by
  have hg : IsGreedy binaryCoinSet :=
    binaryCoinSet_completelyGreedy_completelyUnique.1.isGreedy
      ⟨⟨0, pow_zero 2⟩, fun _ ⟨j, hj⟩ ↦ hj ▸ pow_pos (by decide) j⟩
  have h1B : (1 : ℕ) ∈ binaryCoinSet := ⟨0, pow_zero 2⟩
  have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [totalCost_eq_sum_grdCost hg N, totalCost_eq_sum_grdCost hg (2 ^ k - 1),
    totalCost_eq_sum_grdCost hg (N - 2 ^ k)]
  have hsplit : Finset.Icc 1 N = Finset.Icc 1 (2 ^ k - 1) ∪ Finset.Icc (2 ^ k) N := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (2 ^ k - 1)) (Finset.Icc (2 ^ k) N) := by
    rw [Finset.disjoint_left]; intro m h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
  have himg : Finset.Icc (2 ^ k) N = (Finset.Icc 0 (N - 2 ^ k)).image (· + 2 ^ k) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_image]
    exact ⟨fun hm ↦ ⟨m - 2 ^ k, ⟨by omega, by omega⟩, Nat.sub_add_cancel hm.1⟩,
      fun ⟨j, hj, hjm⟩ ↦ by subst hjm; omega⟩
  have hinj : Set.InjOn (· + 2 ^ k) (Finset.Icc 0 (N - 2 ^ k) : Set ℕ) :=
    fun _ _ _ _ h ↦ Nat.add_right_cancel h
  have hcongr :
      ∑ j ∈ Finset.Icc 0 (N - 2 ^ k), grdCost binaryCoinSet (j + 2 ^ k) =
        ∑ j ∈ Finset.Icc 0 (N - 2 ^ k), (1 + grdCost binaryCoinSet j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [grdCost_of_pos h1B (by omega), greatestCoin_binaryCoinSet_eq (k := k) (by omega) (by omega),
      Nat.add_sub_cancel]
  have hzero_split : Finset.Icc 0 (N - 2 ^ k) = insert 0 (Finset.Icc 1 (N - 2 ^ k)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hzero_not : (0 : ℕ) ∉ Finset.Icc 1 (N - 2 ^ k) := by simp
  rw [hsplit, Finset.sum_union hdisj, himg, Finset.sum_image (fun a ha b hb h ↦ hinj ha hb h),
    hcongr, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one,
    hzero_split, Finset.sum_insert hzero_not, grdCost_zero, zero_add]
  omega

/-- Exact formula `totalCost binaryCoinSet (2 ^ k - 1) = k * 2 ^ (k - 1)`. -/
theorem totalCost_binaryCoinSet_pow_sub_one (k : ℕ) :
    totalCost binaryCoinSet (2 ^ k - 1) = k * 2 ^ (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    have heq := totalCost_binaryCoinSet_eq (k := k) (N := 2 ^ (k + 1) - 1) (by omega) (by omega)
    rw [show 2 ^ (k + 1) - 1 - 2 ^ k = 2 ^ k - 1 by omega, ih] at heq
    rcases eq_or_ne k 0 with rfl | hk
    · simp at heq ⊢; omega
    · have hpow' : 2 * 2 ^ (k - 1) = 2 ^ k := by
        rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)]
      have hadd1 : 2 ^ k - 1 + 1 = 2 ^ k := Nat.sub_add_cancel h2k_pos
      calc totalCost binaryCoinSet (2 ^ (k + 1) - 1)
          = k * 2 ^ (k - 1) + (2 ^ k - 1 + 1) + k * 2 ^ (k - 1) := heq
        _ = k * (2 * 2 ^ (k - 1)) + 2 ^ k := by rw [hadd1]; ring
        _ = (k + 1) * 2 ^ ((k + 1) - 1) := by rw [hpow']; simp [Nat.add_mul]

private theorem log_ineq_upper {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 + t) * Real.log (1 + t) - t * Real.log t ≤ 2 * Real.log 2 := by
  have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < (1 + t) / 2)
  rw [Real.log_div (by positivity) (by positivity)] at h1
  have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / t)
  rw [Real.log_div one_ne_zero ht0.ne', Real.log_one, zero_sub] at h2
  have hmul1 : (1 + t) * ((1 - t) / 2) ≤ (1 + t) * (Real.log 2 - Real.log (1 + t)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hmul2 : -(1 - t) ≤ t * Real.log t := by
    have hmul' := mul_le_mul_of_nonneg_left h2 ht0.le
    have hsimp : t * (1 / t - 1) = 1 - t := by field_simp [ht0.ne']
    linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hprod : 0 ≤ (1 - t) * (Real.log 2 - 1 / 2 + t / 2) := mul_nonneg (by linarith) (by linarith)
  nlinarith

private theorem log_ineq_lower {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    2 * t * Real.log 2 ≤ (1 + t) * Real.log (1 + t) - t * Real.log t := by
  rcases le_total t (1 / 3) with ht3 | ht3
  · have hlog2 : 0 ≤ Real.log ((1 + t) / (4 * t)) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith))
    have hdiv : Real.log ((1 + t) / (4 * t)) =
        Real.log (1 + t) - Real.log t - 2 * Real.log 2 := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) ht0.ne',
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast; ring
    have hmul := mul_nonneg ht0.le hlog2
    rw [hdiv] at hmul
    have hlog1t : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
    nlinarith
  · have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 / (1 + t))
    rw [Real.log_div (by positivity) (by positivity)] at h1
    have hmul1 : -(1 - t) ≤ (1 + t) * (Real.log (1 + t) - Real.log 2) := by
      have hmul' := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 + t)
      have hsimp : (1 + t) * (2 / (1 + t) - 1) = 1 - t := by
        field_simp [show (1 : ℝ) + t ≠ 0 by positivity]; ring
      linarith
    have hmul2 : t * (1 - t) ≤ -(t * Real.log t) := by
      linarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ht0) ht0.le]
    have hlog2 : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hprod : 0 ≤ (1 - t) * (Real.log 2 - 1 + t) := mul_nonneg (by linarith) (by linarith)
    nlinarith

/-- Non-asymptotic logarithmic lower and upper bounds for `totalCost binaryCoinSet N`:
`(1 / 2) * (N + 1) * log₂(N + 1) - N ≤ totalCost binaryCoinSet N ≤ (1 / 2) * (N + 1) * log₂(N + 1)`.
-/
theorem totalCost_binaryCoinSet_bounds (N : ℕ) :
    (1 / 2 : ℝ) * (N + 1) * (Real.log (N + 1) / Real.log 2) - N ≤ totalCost binaryCoinSet N ∧
      (totalCost binaryCoinSet N : ℝ) ≤
        (1 / 2 : ℝ) * (N + 1) * (Real.log (N + 1) / Real.log 2) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · set k := Nat.log 2 N
      have hk_le : 2 ^ k ≤ N := Nat.pow_log_le_self 2 hN.ne'
      have hk_lt : N < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) N
      have heq := totalCost_binaryCoinSet_eq hk_le hk_lt
      rw [totalCost_binaryCoinSet_pow_sub_one k] at heq
      set m := N - 2 ^ k + 1
      have hm1 : 1 ≤ m := by omega
      have hm_le : m ≤ 2 ^ k := by omega
      obtain ⟨ih_lb, ih_ub⟩ := ih (m - 1) (by omega)
      have hm_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast (by omega : m - 1 + 1 = m)
      have hm_sub_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        exact_mod_cast (by omega : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1)
      rw [hm_cast] at ih_lb ih_ub
      rw [hm_sub_cast] at ih_lb
      have heqR : (totalCost binaryCoinSet N : ℝ) =
          (k : ℝ) * ((2 ^ (k - 1) : ℕ) : ℝ) + (m : ℝ) +
            (totalCost binaryCoinSet (m - 1) : ℝ) := by exact_mod_cast heq
      have hk_powR : (k : ℝ) * ((2 ^ (k - 1) : ℕ) : ℝ) = (k : ℝ) * ((2 : ℝ) ^ k / 2) := by
        rcases eq_or_ne k 0 with hk0 | hk0
        · simp [hk0]
        · have hpow2 : (2 : ℝ) * ((2 ^ (k - 1) : ℕ) : ℝ) = (2 : ℝ) ^ k := by
            exact_mod_cast (show 2 * 2 ^ (k - 1) = 2 ^ k by
              rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)])
          rw [← hpow2]; ring
      rw [hk_powR] at heqR
      set P : ℝ := (2 : ℝ) ^ k
      have hP_pos : 0 < P := by positivity
      set t : ℝ := (m : ℝ) / P
      have ht0 : 0 < t := div_pos (Nat.cast_pos.mpr hm1) hP_pos
      have ht1 : t ≤ 1 := (div_le_one hP_pos).mpr (by dsimp [P]; exact_mod_cast hm_le)
      have hm_eq : (m : ℝ) = P * t := by dsimp [t]; field_simp [hP_pos.ne']
      have hNp1 : (N : ℝ) + 1 = P * (1 + t) := by
        have hN_real : (N : ℝ) + 1 = P + (m : ℝ) := by
          dsimp [P]; exact_mod_cast (by omega : N + 1 = 2 ^ k + m)
        rw [hN_real, hm_eq]; ring
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog_P : Real.log P = (k : ℝ) * Real.log 2 := by simp [P, Real.log_pow]
      have hlog_m : Real.log (m : ℝ) = (k : ℝ) * Real.log 2 + Real.log t := by
        rw [hm_eq, Real.log_mul hP_pos.ne' ht0.ne', hlog_P]
      have hlog_Np1 : Real.log ((N : ℝ) + 1) = (k : ℝ) * Real.log 2 + Real.log (1 + t) := by
        rw [hNp1, Real.log_mul hP_pos.ne' (by linarith), hlog_P]
      have h_ub_ineq := log_ineq_upper ht0 ht1
      have h_lb_ineq := log_ineq_lower ht0 ht1
      constructor
      · have hP_le_N : P ≤ (N : ℝ) := by dsimp [P]; exact_mod_cast hk_le
        have hrew : (k : ℝ) * (P / 2) + (m : ℝ) +
              ((1 / 2 : ℝ) * (m : ℝ) * (Real.log (m : ℝ) / Real.log 2) - ((m : ℝ) - 1)) =
            P / (2 * Real.log 2) * ((k : ℝ) * (1 + t) * Real.log 2 + t * Real.log t) + 1 := by
          rw [hlog_m, hm_eq]; field_simp [hlog2_pos.ne']; ring
        have hrhs : P / (2 * Real.log 2) *
              ((k : ℝ) * (1 + t) * Real.log 2 + (1 + t) * Real.log (1 + t) - 2 * Real.log 2) + 1 =
            (1 / 2 : ℝ) * ((N : ℝ) + 1) * (Real.log ((N : ℝ) + 1) / Real.log 2) - P + 1 := by
          rw [hlog_Np1, hNp1]; field_simp [hlog2_pos.ne']
        have hcmp := mul_le_mul_of_nonneg_left (by linarith :
          (k : ℝ) * (1 + t) * Real.log 2 + (1 + t) * Real.log (1 + t) - 2 * Real.log 2 ≤
            (k : ℝ) * (1 + t) * Real.log 2 + t * Real.log t)
          (by positivity : 0 ≤ P / (2 * Real.log 2))
        linarith
      · have hrew : (k : ℝ) * (P / 2) + (m : ℝ) +
              (1 / 2 : ℝ) * (m : ℝ) * (Real.log (m : ℝ) / Real.log 2) =
            P / (2 * Real.log 2) *
              ((k : ℝ) * (1 + t) * Real.log 2 + 2 * t * Real.log 2 + t * Real.log t) := by
          rw [hlog_m, hm_eq]; field_simp [hlog2_pos.ne']; ring
        have hrhs : P / (2 * Real.log 2) *
              ((k : ℝ) * (1 + t) * Real.log 2 + (1 + t) * Real.log (1 + t)) =
            (1 / 2 : ℝ) * ((N : ℝ) + 1) * (Real.log ((N : ℝ) + 1) / Real.log 2) := by
          rw [hlog_Np1, hNp1]; field_simp [hlog2_pos.ne']
        have hcmp := mul_le_mul_of_nonneg_left (by linarith :
          (k : ℝ) * (1 + t) * Real.log 2 + 2 * t * Real.log 2 + t * Real.log t ≤
            (k : ℝ) * (1 + t) * Real.log 2 + (1 + t) * Real.log (1 + t))
          (by positivity : 0 ≤ P / (2 * Real.log 2))
        linarith

private theorem tendsto_natCast_add_one_div :
    Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) / (N : ℝ)) Filter.atTop (nhds 1) := by
  have heq : (fun N : ℕ ↦ ((N : ℝ) + 1) / (N : ℝ)) =ᶠ[Filter.atTop]
      (fun N : ℕ ↦ 1 + 1 / (N : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0)]
  rw [Filter.tendsto_congr' heq]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat

/-- Asymptotic uniform average cost of the binary coin set:
`lim_{N → ∞} totalCost binaryCoinSet N / (coinCount binaryCoinSet N * N) = 1 / 2`. -/
theorem tendsto_totalCost_binaryCoinSet_div :
    Filter.Tendsto
      (fun N : ℕ ↦ (totalCost binaryCoinSet N : ℝ) / ((coinCount binaryCoinSet N : ℝ) * N))
      Filter.atTop (nhds (1 / 2)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc_atTop : Filter.Tendsto (fun N : ℕ ↦ (coinCount binaryCoinSet N : ℝ))
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨M, hM⟩ := exists_nat_gt b
    refine ⟨2 ^ M, fun N hN ↦ ?_⟩
    rw [coinCount_binaryCoinSet N]
    exact le_trans hM.le (Nat.cast_le.mpr ((Nat.lt_clog_iff_pow_lt (by decide)).mpr (by omega)).le)
  have hinv_c : Filter.Tendsto (fun N : ℕ ↦ 1 / (coinCount binaryCoinSet N : ℝ))
      Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop hc_atTop
  have hlog_div_c : Filter.Tendsto
      (fun N : ℕ ↦ (Real.log ((N : ℝ) + 1) / Real.log 2) / (coinCount binaryCoinSet N : ℝ))
      Filter.atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv_c)
      tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2] with N hN
      rw [coinCount_binaryCoinSet N]
      set c := Nat.clog 2 (N + 1)
      have hc_pos : 1 ≤ c := Nat.clog_pos (by decide) (by omega)
      have hcR_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc_pos
      have hltR : ((2 : ℝ) ^ (c - 1)) < (N : ℝ) + 1 := by
        exact_mod_cast (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega : c - 1 < c)
      have hlog_lt : ((c - 1 : ℕ) : ℝ) * Real.log 2 < Real.log ((N : ℝ) + 1) := by
        rw [← Real.log_pow]; exact Real.log_lt_log (by positivity) hltR
      have hsubR : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
        exact_mod_cast (by omega : ((c - 1 : ℕ) : ℤ) = (c : ℤ) - 1)
      rw [hsubR] at hlog_lt
      have h1 : (c : ℝ) - 1 < Real.log ((N : ℝ) + 1) / Real.log 2 :=
        (lt_div_iff₀ hlog2_pos).mpr hlog_lt
      rw [le_div_iff₀ hcR_pos]
      have hsimp : (1 - (c : ℝ)⁻¹) * (c : ℝ) = (c : ℝ) - 1 := by field_simp [hcR_pos.ne']
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 2] with N hN
      rw [coinCount_binaryCoinSet N]
      set c := Nat.clog 2 (N + 1)
      have hc_pos : 1 ≤ c := Nat.clog_pos (by decide) (by omega)
      have hcR_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc_pos
      have hleR : (N : ℝ) + 1 ≤ (2 : ℝ) ^ c := by
        exact_mod_cast (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl
      rw [div_le_one hcR_pos, div_le_iff₀ hlog2_pos, ← Real.log_pow]
      exact Real.log_le_log (by positivity) hleR
  have hlow : Filter.Tendsto
      (fun N : ℕ ↦ (1 / 2 : ℝ) * (((N : ℝ) + 1) / N) *
        ((Real.log ((N : ℝ) + 1) / Real.log 2) / (coinCount binaryCoinSet N : ℝ)) -
        1 / (coinCount binaryCoinSet N : ℝ))
      Filter.atTop (nhds (1 / 2)) := by
    simpa using
      (((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul tendsto_natCast_add_one_div).mul
        hlog_div_c).sub hinv_c
  have hhigh : Filter.Tendsto
      (fun N : ℕ ↦ (1 / 2 : ℝ) * (((N : ℝ) + 1) / N)) Filter.atTop (nhds (1 / 2)) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul tendsto_natCast_add_one_div
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    obtain ⟨hlb, _⟩ := totalCost_binaryCoinSet_bounds N
    have hNR_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hcR_pos : (0 : ℝ) < coinCount binaryCoinSet N := by
      rw [coinCount_binaryCoinSet]; exact Nat.cast_pos.mpr (Nat.clog_pos (by decide) (by omega))
    have hdiv := div_le_div_of_nonneg_right hlb (mul_pos hcR_pos hNR_pos).le
    have hrew : ((1 / 2 : ℝ) * (N + 1) * (Real.log (N + 1) / Real.log 2) - N) /
          ((coinCount binaryCoinSet N : ℝ) * N) =
        (1 / 2 : ℝ) * (((N : ℝ) + 1) / N) *
          ((Real.log ((N : ℝ) + 1) / Real.log 2) / (coinCount binaryCoinSet N : ℝ)) -
          1 / (coinCount binaryCoinSet N : ℝ) := by field_simp [hcR_pos.ne', hNR_pos.ne']
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    obtain ⟨_, hub⟩ := totalCost_binaryCoinSet_bounds N
    have hNR_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hcR_pos : (0 : ℝ) < coinCount binaryCoinSet N := by
      rw [coinCount_binaryCoinSet]; exact Nat.cast_pos.mpr (Nat.clog_pos (by decide) (by omega))
    have hleR : (N : ℝ) + 1 ≤ (2 : ℝ) ^ coinCount binaryCoinSet N := by
      rw [coinCount_binaryCoinSet]; exact_mod_cast (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl
    have hlog_le : Real.log ((N : ℝ) + 1) / Real.log 2 ≤ (coinCount binaryCoinSet N : ℝ) := by
      rw [div_le_iff₀ hlog2_pos, ← Real.log_pow]; exact Real.log_le_log (by positivity) hleR
    have hub2 : (totalCost binaryCoinSet N : ℝ) ≤
        (1 / 2 : ℝ) * ((N : ℝ) + 1) * (coinCount binaryCoinSet N : ℝ) :=
      hub.trans (mul_le_mul_of_nonneg_left hlog_le (by positivity))
    have hdiv := div_le_div_of_nonneg_right hub2 (mul_pos hcR_pos hNR_pos).le
    have hrew : ((1 / 2 : ℝ) * ((N : ℝ) + 1) * (coinCount binaryCoinSet N : ℝ)) /
          ((coinCount binaryCoinSet N : ℝ) * N) =
        (1 / 2 : ℝ) * (((N : ℝ) + 1) / N) := by field_simp [hcR_pos.ne', hNR_pos.ne']
    linarith

/-! ### Quadratic decomposition of cumulative cost -/

private theorem totalCost_sdiff_eq_of_lt {C : Set ℕ} {c_n k : ℕ} (hk : k < c_n) :
    totalCost (C \ {c_n}) k = totalCost C k := by
  refine totalCost_eq_of_le k fun x hx ↦ ?_
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, and_iff_left_iff_imp]
  rintro _ rfl; omega

/-- Quadratic decomposition of cumulative cost `totalCost C (q * c_n + r)` for a greedy coin
set `C` with maximum coin `c_n` and `r < c_n`. -/
theorem eq_greedy_quadratic_add {C : Set ℕ} (hC : IsCoinSet C) (hg : IsGreedy C)
    {c_n : ℕ} (hm : c_n ∈ C) (hmax : ∀ c ∈ C, c ≤ c_n) (q : ℕ) {r : ℕ} (hr : r < c_n) :
    2 * totalCost C (q * c_n + r) =
      q * (q - 1) * c_n + 2 * q * totalCost (C \ {c_n}) (c_n - 1) + 2 * q * (r + 1) +
        2 * totalCost (C \ {c_n}) r := by
  have hcn_pos : 1 ≤ c_n := hC.one_le_of_mem hm
  have hsplit_aux : ∀ m : ℕ, Finset.Icc 1 (m + c_n) =
      Finset.Icc 1 (c_n - 1) ∪ Finset.Icc c_n (m + c_n) := by
    intro m; ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj_aux : ∀ m : ℕ, Disjoint (Finset.Icc 1 (c_n - 1)) (Finset.Icc c_n (m + c_n)) := by
    intro m; rw [Finset.disjoint_left]; intro k h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
  have himg_aux : ∀ m : ℕ, Finset.Icc c_n (m + c_n) = (Finset.Icc 0 m).image (· + c_n) := by
    intro m; ext k; simp only [Finset.mem_Icc, Finset.mem_image]
    exact ⟨fun hk ↦ ⟨k - c_n, ⟨by omega, by omega⟩, Nat.sub_add_cancel hk.1⟩,
      fun ⟨j, hj, hjk⟩ ↦ by subst hjk; omega⟩
  induction q with
  | zero => simp [totalCost_sdiff_eq_of_lt hr]
  | succ q ih =>
    have hinj : Set.InjOn (· + c_n) (Finset.Icc 0 (q * c_n + r) : Set ℕ) :=
      fun _ _ _ _ h ↦ Nat.add_right_cancel h
    have hstep :
        totalCost C ((q + 1) * c_n + r) =
          totalCost C (c_n - 1) + (q * c_n + r + 1) + totalCost C (q * c_n + r) := by
      rw [show (q + 1) * c_n + r = (q * c_n + r) + c_n by ring, totalCost_def,
        hsplit_aux (q * c_n + r), Finset.sum_union (hdisj_aux (q * c_n + r)), ← totalCost_def,
        himg_aux (q * c_n + r), Finset.sum_image (fun a ha b hb h ↦ hinj ha hb h)]
      have hcongr :
          ∑ j ∈ Finset.Icc 0 (q * c_n + r), optCost C (j + c_n) =
            ∑ j ∈ Finset.Icc 0 (q * c_n + r), (1 + optCost C j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← hg.grdCost_eq_optCost (j + c_n), ← hg.grdCost_eq_optCost j, add_comm j c_n]
        simpa using grdCost_add_max hC hm hmax 1 j
      have hzero_split : Finset.Icc 0 (q * c_n + r) =
          insert 0 (Finset.Icc 1 (q * c_n + r)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hzero_not : (0 : ℕ) ∉ Finset.Icc 1 (q * c_n + r) := by simp
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one,
        hzero_split, Finset.sum_insert hzero_not, optCost_zero, zero_add, ← totalCost_def]
      clear ih; omega
    have hsdiff_cn : totalCost C (c_n - 1) = totalCost (C \ {c_n}) (c_n - 1) :=
      (totalCost_sdiff_eq_of_lt (by omega : c_n - 1 < c_n)).symm
    have hq_ident : (q + 1) * ((q + 1) - 1) = q * (q - 1) + 2 * q := by
      rcases q with _ | m
      · simp
      · simp only [Nat.add_sub_cancel]; ring
    have h2 :
        2 * totalCost C ((q + 1) * c_n + r) =
          2 * totalCost (C \ {c_n}) (c_n - 1) + 2 * (q * c_n + r + 1) +
            2 * totalCost C (q * c_n + r) := by rw [hstep, hsdiff_cn]; ring
    rw [h2, ih, hq_ident]; ring

private theorem natCast_mul_sub_one (q : ℕ) :
    (q : ℝ) * ((q - 1 : ℕ) : ℝ) = (q : ℝ) * ((q : ℝ) - 1) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  · rw [Nat.cast_sub (Nat.pos_of_ne_zero hq0), Nat.cast_one]

/-- Real-valued quadratic decomposition for `totalCost C (q * c_n + r)`. -/
theorem eq_greedy_quadratic_add_real {C : Set ℕ} (hC : IsCoinSet C) (hg : IsGreedy C)
    {c_n : ℕ} (hm : c_n ∈ C) (hmax : ∀ c ∈ C, c ≤ c_n) (q : ℕ) {r : ℕ} (hr : r < c_n) :
    (totalCost C (q * c_n + r) : ℝ) =
      (q * (q - 1) : ℝ) / 2 * c_n + q * totalCost (C \ {c_n}) (c_n - 1) + q * (r + 1) +
        totalCost (C \ {c_n}) r := by
  have hnat : (2 * totalCost C (q * c_n + r) : ℝ) =
      ((q * (q - 1) * c_n + 2 * q * totalCost (C \ {c_n}) (c_n - 1) + 2 * q * (r + 1) +
        2 * totalCost (C \ {c_n}) r : ℕ) : ℝ) := by
    exact_mod_cast eq_greedy_quadratic_add hC hg hm hmax q hr
  push_cast at hnat
  rw [natCast_mul_sub_one q] at hnat
  linarith

/-- Quadratic decomposition of cumulative cost at `q * c_n - 1` for `q ≥ 1`. -/
theorem eq_greedy_quadratic_mul_sub_one {C : Set ℕ} (hC : IsCoinSet C) (hg : IsGreedy C)
    {c_n : ℕ} (hm : c_n ∈ C) (hmax : ∀ c ∈ C, c ≤ c_n) {q : ℕ} (hq : 1 ≤ q) :
    2 * totalCost C (q * c_n - 1) =
      q * (q - 1) * c_n + 2 * q * totalCost (C \ {c_n}) (c_n - 1) := by
  have hcn_pos : 1 ≤ c_n := hC.one_le_of_mem hm
  rcases q with _ | m
  · omega
  · have hdecomp : (m + 1) * c_n - 1 = m * c_n + (c_n - 1) := by rw [Nat.add_one_mul]; omega
    simp only [Nat.add_sub_cancel]
    rw [hdecomp, eq_greedy_quadratic_add hC hg hm hmax m (by omega), Nat.sub_add_cancel hcn_pos]
    rcases m with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]; ring

/-- Quadratic decomposition of integer-indexed cumulative cost `intTotalCost C (q * c_n + r - 1)`
for all `q : ℕ` and `0 ≤ r < c_n`. -/
theorem eq_greedy_quadratic {C : Set ℕ} (hC : IsCoinSet C) (hg : IsGreedy C)
    {c_n : ℕ} (hm : c_n ∈ C) (hmax : ∀ c ∈ C, c ≤ c_n) (q : ℕ) {r : ℕ} (hr : r < c_n) :
    (intTotalCost C (q * c_n + r - 1) : ℝ) =
      (q * (q - 1) : ℝ) / 2 * c_n + q * totalCost (C \ {c_n}) (c_n - 1) + q * r +
        intTotalCost (C \ {c_n}) (r - 1) := by
  have hcn_pos : 1 ≤ c_n := hC.one_le_of_mem hm
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · rw [show intTotalCost (C \ {c_n}) ((0 : ℕ) - 1) = 0 by simp]
    rcases Nat.eq_zero_or_pos q with rfl | hq_pos
    · simp
    · have hint : ((q : ℤ) * c_n + (0 : ℕ) - 1) = ((q * c_n - 1 : ℕ) : ℤ) := by
        have := Nat.mul_pos hq_pos hcn_pos; omega
      rw [hint, intTotalCost_ofNat]
      have hnat : (2 * totalCost C (q * c_n - 1) : ℝ) =
          ((q * (q - 1) * c_n + 2 * q * totalCost (C \ {c_n}) (c_n - 1) : ℕ) : ℝ) := by
        exact_mod_cast eq_greedy_quadratic_mul_sub_one hC hg hm hmax hq_pos
      push_cast at hnat
      rw [natCast_mul_sub_one q] at hnat
      simp only [Nat.cast_zero, mul_zero, add_zero]
      linarith
  · rw [show ((r : ℤ) - 1) = ((r - 1 : ℕ) : ℤ) by omega,
      show ((q : ℤ) * c_n + r - 1) = ((q * c_n + (r - 1) : ℕ) : ℤ) by omega,
      intTotalCost_ofNat, intTotalCost_ofNat]
    have heq := eq_greedy_quadratic_add_real hC hg hm hmax q (by omega : r - 1 < c_n)
    have hrcast : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by exact_mod_cast (by omega : r - 1 + 1 = r)
    rwa [hrcast] at heq

/-- Real-valued quadratic decomposition of `intTotalCost C (q * c_n + r - 1)` for `r < c_n`. -/
theorem eq_greedy_quadratic_real {C : Set ℕ} (hC : IsCoinSet C) (hg : IsGreedy C)
    {c_n : ℕ} (hm : c_n ∈ C) (hmax : ∀ c ∈ C, c ≤ c_n) (q : ℕ) {r : ℕ} (hr : r < c_n) :
    (intTotalCost C (q * c_n + r - 1) : ℝ) =
      (q * (q - 1) : ℝ) / 2 * c_n + q * totalCost (C \ {c_n}) (c_n - 1) + q * r +
        intTotalCost (C \ {c_n}) (r - 1) :=
  eq_greedy_quadratic hC hg hm hmax q hr

end Papers.arxiv_2407_19137
