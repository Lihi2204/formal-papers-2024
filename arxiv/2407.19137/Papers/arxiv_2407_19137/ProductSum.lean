module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew J. Young, "Completely greedy coin
   sets", arXiv:2407.19137, https://arxiv.org/abs/2407.19137v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
public import Papers.arxiv_2407_19137.CoinPurse
public import Papers.arxiv_2407_19137.CompleteGreediness
public import Papers.arxiv_2407_19137.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Greedy Cost Little-o Bound and Product-Sum Lower Bound

This module formalizes the `o(N)` upper bound on individual greedy costs and the product-sum
lower bound `c_n ≥ n * u_{n-1}` for infinite completely greedy coin sets from Section 4 of Andrew J.
Young, *"Completely greedy coin sets"* (`arXiv:2407.19137`).

## Main declarations

* `Papers.arxiv_2407_19137.two_pow_mul_grdCost_le`,
  `Papers.arxiv_2407_19137.tendsto_grdCost_div_atTop`,
  `Papers.arxiv_2407_19137.lemma_greedy_oN`: exponential-decay bound and `o(N)` asymptotic for
  greedy cost in an infinite completely greedy coin set.
* `Papers.arxiv_2407_19137.ceilRatio`, `Papers.arxiv_2407_19137.ceilSum`,
  `Papers.arxiv_2407_19137.lemma_prod_sum_lb`: coordinatewise monotonicity bound showing
  `n * ceilSum C (n - 1) ≤ coin C n` for all sufficiently large `n`.

## Source correspondence

* Section 4, greedy cost bound (Lemma 8): `two_pow_mul_grdCost_le`, `tendsto_grdCost_div_atTop`,
  `lemma_greedy_oN`.
* Section 4, product-sum lower bound (Lemma 10): `ceilRatio`, `ceilSum`, `lemma_prod_sum_lb`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2407_19137

open Finset Filter

/-! ### Greedy cost little-o bound -/

/-- Ceiling ratio `⌈coin C (k + 1) / coin C k⌉` in `ℕ`. -/
noncomputable def ceilRatio (C : Set ℕ) (k : ℕ) : ℕ :=
  (coin C (k + 1) + coin C k - 1) / coin C k

/-- Definitional unfolding lemma for `ceilRatio`. -/
theorem ceilRatio_def (C : Set ℕ) (k : ℕ) :
    ceilRatio C k = (coin C (k + 1) + coin C k - 1) / coin C k :=
  rfl

/-- Prefix sum `u_n = ∑ k ∈ Icc 1 n, (ceilRatio C k - 1)`. -/
noncomputable def ceilSum (C : Set ℕ) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, (ceilRatio C k - 1)

/-- Definitional unfolding lemma for `ceilSum`. -/
theorem ceilSum_def (C : Set ℕ) (n : ℕ) :
    ceilSum C n = ∑ k ∈ Finset.Icc 1 n, (ceilRatio C k - 1) :=
  rfl

/-- For an infinite coin set and `k ≥ 1`, `ceilRatio C k ≥ 2`. -/
theorem two_le_ceilRatio {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite)
    {k : ℕ} (hk : 1 ≤ k) : 2 ≤ ceilRatio C k := by
  have hck_pos : 0 < coin C k := coin_pos hC hk (fun hf ↦ absurd hf hinf)
  have hlt : coin C k < coin C (k + 1) := coin_lt_coin_of_infinite hinf hk (Nat.lt_succ_self k)
  rw [ceilRatio_def, Nat.le_div_iff_mul_le hck_pos]
  omega

/-- For an infinite completely greedy coin set and `m ≥ 2`,
`ceilRatio C m * (coin C m - 1) + 1 ≤ coin C (m + 1)`. -/
theorem coin_succ_ge_ceilRatio_mul {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite)
    (hcg : IsCompletelyGreedy C) {m : ℕ} (hm : 2 ≤ m) :
    ceilRatio C m * (coin C m - 1) + 1 ≤ coin C (m + 1) := by
  have hm_gt1 : 1 < coin C m := by
    have h := coin_lt_coin_of_infinite hinf (by decide : 1 ≤ 1) (by omega : 1 < m)
    rwa [coin_one hC] at h
  have hlt : coin C m < coin C (m + 1) :=
    coin_lt_coin_of_infinite hinf (by omega) (Nat.lt_succ_self m)
  have hsub : IsSubCoinSet ({1, coin C m, coin C (m + 1)} : Set ℕ) C := by
    refine ⟨?_, by simp⟩
    rintro x (rfl | rfl | rfl)
    · exact hC.1
    · exact coin_mem_of_infinite hinf (by omega)
    · exact coin_mem_of_infinite hinf (by omega)
  exact (cor_3pt hm_gt1 hlt).mp (hcg _ hsub)

/-- For an infinite completely greedy coin set and `k ≥ 1`,
`2 * (coin C k - 1) ≤ coin C (k + 1) - 1`. -/
theorem two_mul_coin_sub_one_le_coin_succ {C : Set ℕ} (hC : IsCoinSet C)
    (hinf : C.Infinite) (hcg : IsCompletelyGreedy C) {k : ℕ} (hk : 1 ≤ k) :
    2 * (coin C k - 1) ≤ coin C (k + 1) - 1 := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [coin_one hC]; have := coin_pos hC (by decide : 1 ≤ 2) (fun hf ↦ absurd hf hinf); omega
  · have hck_pos : 0 < coin C k := coin_pos hC hk (fun hf ↦ absurd hf hinf)
    have hlt : coin C k < coin C (k + 1) := coin_lt_coin_of_infinite hinf hk (Nat.lt_succ_self k)
    have hcor := coin_succ_ge_ceilRatio_mul hC hinf hcg hk2
    have hdiv2 : 2 ≤ ceilRatio C k := two_le_ceilRatio hC hinf hk
    have hmul := Nat.mul_le_mul_right (coin C k - 1) hdiv2
    omega

private theorem two_pow_mul_coin_sub_one_le {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite)
    (hcg : IsCompletelyGreedy C) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    2 ^ (n - k) * (coin C k - 1) ≤ coin C n - 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hkn with rfl | hkn'
    · simp
    · have ih' := ih (by omega)
      have hstep := two_mul_coin_sub_one_le_coin_succ hC hinf hcg (by omega : 1 ≤ n)
      rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ']
      calc 2 * 2 ^ (n - k) * (coin C k - 1) = 2 * (2 ^ (n - k) * (coin C k - 1)) := by ring
        _ ≤ 2 * (coin C n - 1) := Nat.mul_le_mul_left 2 ih'
        _ ≤ coin C (n + 1) - 1 := hstep

/-- Exponentially weighted greedy cost bound for an infinite completely greedy coin set:
for every `N ≥ 1`, `2 ^ coinCount C N * grdCost C N ≤ 8 * coinCount C N * N`. -/
theorem two_pow_mul_grdCost_le {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite)
    (hcg : IsCompletelyGreedy C) {N : ℕ} (hN : 1 ≤ N) :
    2 ^ coinCount C N * grdCost C N ≤ 8 * coinCount C N * N := by
  set n := coinCount C N
  have hn1 : 1 ≤ n := one_le_coinCount_of_pos hC hN
  have hcn_le : coin C n ≤ N := coin_coinCount_le hC hinf hN
  have hgrd := grdCost_le_sum_div hC hN
  change grdCost C N ≤
    N / coin C n + ∑ k ∈ Finset.Icc 1 (n - 1), (coin C (k + 1) - 1) / coin C k at hgrd
  have hhead : 2 ^ n * (N / coin C n) ≤ 8 * N := by
    rcases eq_or_lt_of_le hn1 with hn_eq | hn2
    · rw [← hn_eq, coin_one hC]; omega
    · have hpow_coin := two_pow_sub_two_le_coin_of_infinite hC hinf hcg hn1
      have hpow_eq : 2 ^ n = 4 * 2 ^ (n - 2) := by
        have hexp : (n - 2) + 2 = n := by omega
        conv_lhs => rw [← hexp]
        rw [pow_add]; ring
      calc 2 ^ n * (N / coin C n)
          = 4 * (2 ^ (n - 2) * (N / coin C n)) := by rw [hpow_eq]; ring
        _ ≤ 4 * (coin C n * (N / coin C n)) :=
            Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ hpow_coin)
        _ ≤ 4 * N := Nat.mul_le_mul_left 4 (Nat.mul_div_le N (coin C n))
        _ ≤ 8 * N := by omega
  have hterm : ∀ k ∈ Finset.Icc 1 (n - 1),
      2 ^ n * ((coin C (k + 1) - 1) / coin C k) ≤ 8 * N := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hback :=
      two_pow_mul_coin_sub_one_le hC hinf hcg (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ n)
    rcases eq_or_lt_of_le hk.1 with rfl | hk2
    · simp only [coin_one hC, Nat.div_one]
      have hpow_eq : 2 ^ n = 4 * 2 ^ (n - (1 + 1)) := by
        have hexp : (n - (1 + 1)) + 2 = n := by omega
        conv_lhs => rw [← hexp]
        rw [pow_add]; ring
      calc 2 ^ n * (coin C (1 + 1) - 1)
          = 4 * (2 ^ (n - (1 + 1)) * (coin C (1 + 1) - 1)) := by rw [hpow_eq]; ring
        _ ≤ 4 * (coin C n - 1) := Nat.mul_le_mul_left 4 hback
        _ ≤ 8 * N := by omega
    · have hpow_coin := two_pow_sub_two_le_coin_of_infinite hC hinf hcg hk.1
      have hpow_eq : 2 ^ n = 8 * 2 ^ (n - (k + 1)) * 2 ^ (k - 2) := by
        have hexp : (n - (k + 1)) + (k - 2) + 3 = n := by omega
        conv_lhs => rw [← hexp]
        rw [pow_add, pow_add]; ring
      calc 2 ^ n * ((coin C (k + 1) - 1) / coin C k)
          = 8 * 2 ^ (n - (k + 1)) * (2 ^ (k - 2) * ((coin C (k + 1) - 1) / coin C k)) := by
              rw [hpow_eq]; ring
        _ ≤ 8 * 2 ^ (n - (k + 1)) * (coin C k * ((coin C (k + 1) - 1) / coin C k)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow_coin)
        _ ≤ 8 * 2 ^ (n - (k + 1)) * (coin C (k + 1) - 1) :=
            Nat.mul_le_mul_left _ (Nat.mul_div_le (coin C (k + 1) - 1) (coin C k))
        _ = 8 * (2 ^ (n - (k + 1)) * (coin C (k + 1) - 1)) := by ring
        _ ≤ 8 * (coin C n - 1) := Nat.mul_le_mul_left 8 hback
        _ ≤ 8 * N := by omega
  have hsum_le : ∑ k ∈ Finset.Icc 1 (n - 1), 2 ^ n * ((coin C (k + 1) - 1) / coin C k) ≤
      (n - 1) * (8 * N) :=
    (Finset.sum_le_sum hterm).trans (by simp)
  calc 2 ^ n * grdCost C N
      ≤ 2 ^ n * (N / coin C n + ∑ k ∈ Finset.Icc 1 (n - 1), (coin C (k + 1) - 1) / coin C k) :=
        Nat.mul_le_mul_left _ hgrd
    _ = 2 ^ n * (N / coin C n) +
          ∑ k ∈ Finset.Icc 1 (n - 1), 2 ^ n * ((coin C (k + 1) - 1) / coin C k) := by
        rw [mul_add, Finset.mul_sum]
    _ ≤ 8 * N + (n - 1) * (8 * N) := add_le_add hhead hsum_le
    _ = 8 * n * N := by
        have hmul : (n - 1) * (8 * N) + 8 * N = n * (8 * N) := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel hn1]
        linarith

/-- Polynomial-exponential bound `n ^ 2 ≤ 4 * 2 ^ n` for all `n : ℕ`. -/
theorem sq_le_four_mul_two_pow (n : ℕ) : n ^ 2 ≤ 4 * 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rcases lt_or_ge n 3 with hn3 | hn3
    · interval_cases n <;> decide
    · have h2n1 : 2 * n + 1 ≤ n ^ 2 := by nlinarith
      calc (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
        _ ≤ n ^ 2 + n ^ 2 := Nat.add_le_add_left h2n1 _
        _ ≤ 4 * 2 ^ n + 4 * 2 ^ n := add_le_add ih ih
        _ = 4 * 2 ^ (n + 1) := by rw [pow_succ']; ring

private theorem tendsto_eight_mul_div_two_pow :
    Filter.Tendsto (fun n : ℕ ↦ 8 * (n : ℝ) / (2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (32 : ℝ) * (1 / (n : ℝ))) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (32 : ℝ))).mul tendsto_one_div_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (by filter_upwards with n; positivity) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq : ((n ^ 2 : ℕ) : ℝ) ≤ ((4 * 2 ^ n : ℕ) : ℝ) :=
    Nat.cast_le.mpr (sq_le_four_mul_two_pow n)
  push_cast at hsq
  rw [mul_one_div, div_le_div_iff₀ (by positivity) hnR]
  calc 8 * (n : ℝ) * (n : ℝ) = 8 * (n : ℝ) ^ 2 := by ring
    _ ≤ 8 * (4 * (2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 32 * (2 : ℝ) ^ n := by ring

/-- For an infinite completely greedy coin set, `grdCost C N / N → 0` as `N → ∞`. -/
theorem tendsto_grdCost_div_atTop {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite)
    (hcg : IsCompletelyGreedy C) :
    Filter.Tendsto (fun N : ℕ ↦ (grdCost C N : ℝ) / N) Filter.atTop (nhds 0) := by
  have hcomp := tendsto_eight_mul_div_two_pow.comp (tendsto_coinCount_atTop_of_infinite hC hinf)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomp
    (by filter_upwards with N; positivity) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpowR : (0 : ℝ) < (2 : ℝ) ^ coinCount C N := by positivity
  have hnat : ((2 ^ coinCount C N * grdCost C N : ℕ) : ℝ) ≤
      ((8 * coinCount C N * N : ℕ) : ℝ) :=
    Nat.cast_le.mpr (two_pow_mul_grdCost_le hC hinf hcg hN)
  push_cast at hnat
  dsimp only [Function.comp_def]
  rw [div_le_div_iff₀ hNR hpowR]
  linarith

/-- Greedy cost is `o(N)` for any infinite completely greedy coin set. -/
theorem lemma_greedy_oN {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite)
    (hcg : IsCompletelyGreedy C) :
    Asymptotics.IsLittleO Filter.atTop
      (fun N : ℕ ↦ (grdCost C N : ℝ)) (fun N : ℕ ↦ (N : ℝ)) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · exact tendsto_grdCost_div_atTop hC hinf hcg
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN h0
    exact absurd h0 (Nat.cast_ne_zero.mpr (by omega))

/-! ### Product-sum lower bound -/

private theorem prod_ceilRatio_le_coin {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite)
    (hcg : IsCompletelyGreedy C) {n : ℕ} (hn : 2 ≤ n) :
    (∏ k ∈ Finset.Icc 2 (n - 1), ceilRatio C k) * (ceilRatio C 1 - 1) + 1 ≤ coin C n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hn with h2 | hn2
    · obtain rfl : n = 1 := by omega
      simp only [ceilRatio, coin_one hC, Nat.add_sub_cancel, Nat.div_one,
        Finset.Icc_eq_empty_of_lt (by decide : 1 < 2), Finset.prod_empty, one_mul]
      have hc2_pos : 1 ≤ coin C (1 + 1) := coin_pos hC (by decide) (fun hf ↦ absurd hf hinf)
      omega
    · have hn_ge2 : 2 ≤ n := by omega
      have ih' := ih hn_ge2
      have hcor := coin_succ_ge_ceilRatio_mul hC hinf hcg hn_ge2
      have hsplit : Finset.Icc 2 n = insert n (Finset.Icc 2 (n - 1)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        constructor
        · intro hk
          rcases eq_or_lt_of_le hk.2 with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hk.1, by omega⟩
        · rintro (rfl | hk) <;> omega
      have hn_not : n ∉ Finset.Icc 2 (n - 1) := by simp only [Finset.mem_Icc]; omega
      rw [Nat.add_sub_cancel, hsplit, Finset.prod_insert hn_not, mul_assoc]
      calc ceilRatio C n * ((∏ k ∈ Finset.Icc 2 (n - 1), ceilRatio C k) * (ceilRatio C 1 - 1)) + 1
          ≤ ceilRatio C n * (coin C n - 1) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1
        _ ≤ coin C (n + 1) := hcor

private def prodSumObj (n : ℕ) (x : ℕ → ℕ) : ℤ :=
  (∏ k ∈ Finset.Icc 2 (n - 1), (x k : ℤ)) * ((x 1 : ℤ) - 1) + 1 -
    (n : ℤ) * ∑ k ∈ Finset.Icc 1 (n - 1), ((x k : ℤ) - 1)

private theorem two_pow_sub_three_ge {n : ℕ} (hn : 6 ≤ n) : (n : ℤ) ≤ 2 ^ (n - 3) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hn with h6 | hn6
    · obtain rfl : n = 5 := by omega
      norm_num
    · have ih' := ih (by omega)
      rw [show n + 1 - 3 = (n - 3) + 1 by omega, pow_succ']
      push_cast; linarith

private theorem prodSumObj_update_mono {n : ℕ} (hn : 6 ≤ n) (z : ℕ → ℕ)
    (hz : ∀ k ∈ Finset.Icc 1 (n - 1), 2 ≤ z k)
    {i a b : ℕ} (hi : i ∈ Finset.Icc 1 (n - 1)) (_ : 2 ≤ a) (hab : a ≤ b) :
    prodSumObj n (Function.update z i a) ≤ prodSumObj n (Function.update z i b) := by
  rw [Finset.mem_Icc] at hi
  have hsum_split (v : ℕ) :
      ∑ k ∈ Finset.Icc 1 (n - 1), ((Function.update z i v k : ℤ) - 1) =
        ((v : ℤ) - 1) + ∑ k ∈ (Finset.Icc 1 (n - 1)).erase i, ((z k : ℤ) - 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr hi), Function.update_self]
    exact congrArg _ (Finset.sum_congr rfl fun k hk ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)])
  have hba : (0 : ℤ) ≤ (b : ℤ) - a := sub_nonneg.mpr (Nat.cast_le.mpr hab)
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  rcases eq_or_lt_of_le hi.1 with rfl | hi2
  · have hprod_eq (v : ℕ) :
        ∏ k ∈ Finset.Icc 2 (n - 1), (Function.update z 1 v k : ℤ) =
          ∏ k ∈ Finset.Icc 2 (n - 1), (z k : ℤ) :=
      Finset.prod_congr rfl fun k hk ↦ by
        rw [Finset.mem_Icc] at hk; rw [Function.update_of_ne (by omega)]
    have hdiff : prodSumObj n (Function.update z 1 b) - prodSumObj n (Function.update z 1 a) =
        ((b : ℤ) - a) * ((∏ k ∈ Finset.Icc 2 (n - 1), (z k : ℤ)) - n) := by
      simp only [prodSumObj, hprod_eq, hsum_split, Function.update_self]; ring
    have hnat : 2 ^ (n - 2) ≤ ∏ k ∈ Finset.Icc 2 (n - 1), z k := by
      calc 2 ^ (n - 2) = ∏ _k ∈ Finset.Icc 2 (n - 1), 2 := by
            rw [Finset.prod_const, Nat.card_Icc, hn1]
        _ ≤ ∏ k ∈ Finset.Icc 2 (n - 1), z k := Finset.prod_le_prod fun k hk ↦ by
            rw [Finset.mem_Icc] at hk; exact hz k (Finset.mem_Icc.mpr ⟨by omega, hk.2⟩)
    have hprod_ge : (2 : ℤ) ^ (n - 2) ≤ ∏ k ∈ Finset.Icc 2 (n - 1), (z k : ℤ) := by
      exact_mod_cast hnat
    have hpow_ge : (n : ℤ) ≤ 2 ^ (n - 2) :=
      (two_pow_sub_three_ge hn).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    linarith [mul_nonneg hba (by linarith : (0 : ℤ) ≤ (∏ k ∈ Finset.Icc 2 (n - 1), (z k : ℤ)) - n)]
  · have hi_mem2 : i ∈ Finset.Icc 2 (n - 1) := Finset.mem_Icc.mpr ⟨hi2, hi.2⟩
    have hprod_split (v : ℕ) :
        ∏ k ∈ Finset.Icc 2 (n - 1), (Function.update z i v k : ℤ) =
          (v : ℤ) * ∏ k ∈ (Finset.Icc 2 (n - 1)).erase i, (z k : ℤ) := by
      rw [← Finset.mul_prod_erase _ _ hi_mem2, Function.update_self]
      exact congrArg _ (Finset.prod_congr rfl fun k hk ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)])
    have hz1_eq (v : ℕ) : Function.update z i v 1 = z 1 :=
      Function.update_of_ne (show (1 : ℕ) ≠ i by omega) v z
    have hdiff : prodSumObj n (Function.update z i b) - prodSumObj n (Function.update z i a) =
        ((b : ℤ) - a) *
          ((∏ k ∈ (Finset.Icc 2 (n - 1)).erase i, (z k : ℤ)) * ((z 1 : ℤ) - 1) - n) := by
      simp only [prodSumObj, hprod_split, hz1_eq, hsum_split]; ring
    have hnat : 2 ^ (n - 3) ≤ ∏ k ∈ (Finset.Icc 2 (n - 1)).erase i, z k := by
      calc 2 ^ (n - 3) = ∏ _k ∈ (Finset.Icc 2 (n - 1)).erase i, 2 := by
            rw [Finset.prod_const, Finset.card_erase_of_mem hi_mem2, Nat.card_Icc, hn1,
              show n - 2 - 1 = n - 3 by omega]
        _ ≤ ∏ k ∈ (Finset.Icc 2 (n - 1)).erase i, z k := Finset.prod_le_prod fun k hk ↦ by
            have hkIcc := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hk)
            exact hz k (Finset.mem_Icc.mpr ⟨by omega, hkIcc.2⟩)
    have hprod_ge : (2 : ℤ) ^ (n - 3) ≤ ∏ k ∈ (Finset.Icc 2 (n - 1)).erase i, (z k : ℤ) := by
      exact_mod_cast hnat
    have hz1_ge : (1 : ℤ) ≤ (z 1 : ℤ) - 1 := by
      have := hz 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩); omega
    have hprod2 : (2 : ℤ) ^ (n - 3) ≤
        (∏ k ∈ (Finset.Icc 2 (n - 1)).erase i, (z k : ℤ)) * ((z 1 : ℤ) - 1) := by
      simpa using mul_le_mul hprod_ge hz1_ge (by norm_num) (by positivity)
    linarith [mul_nonneg hba (by linarith [two_pow_sub_three_ge hn] :
      (0 : ℤ) ≤ (∏ k ∈ (Finset.Icc 2 (n - 1)).erase i, (z k : ℤ)) * ((z 1 : ℤ) - 1) - n)]

private theorem prodSumObj_mono {n : ℕ} (hn : 6 ≤ n) (x y : ℕ → ℕ)
    (hxy : ∀ k ∈ Finset.Icc 1 (n - 1), 2 ≤ x k ∧ x k ≤ y k) :
    prodSumObj n x ≤ prodSumObj n y := by
  have hcongr : ∀ u v : ℕ → ℕ, (∀ k ∈ Finset.Icc 1 (n - 1), u k = v k) →
      prodSumObj n u = prodSumObj n v := by
    intro u v huv; simp only [prodSumObj]
    have hp : ∏ k ∈ Finset.Icc 2 (n - 1), (u k : ℤ) = ∏ k ∈ Finset.Icc 2 (n - 1), (v k : ℤ) :=
      Finset.prod_congr rfl fun k hk ↦ by
        rw [Finset.mem_Icc] at hk; rw [huv k (Finset.mem_Icc.mpr ⟨by omega, hk.2⟩)]
    have h1 : u 1 = v 1 := huv 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    have hs : ∑ k ∈ Finset.Icc 1 (n - 1), ((u k : ℤ) - 1) =
        ∑ k ∈ Finset.Icc 1 (n - 1), ((v k : ℤ) - 1) :=
      Finset.sum_congr rfl fun k hk ↦ by rw [huv k hk]
    rw [hp, h1, hs]
  let z : ℕ → ℕ → ℕ := fun m k ↦ if k ≤ m then y k else x k
  have hz_step : ∀ m ≤ n - 1, prodSumObj n x ≤ prodSumObj n (z m) := by
    intro m hm
    induction m with
    | zero =>
      exact le_of_eq (hcongr x (z 0) fun k hk ↦ by
        rw [Finset.mem_Icc] at hk; simp [z, show ¬ k ≤ 0 by omega])
    | succ m ih =>
      have ih' := ih (by omega)
      have hi : m + 1 ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, hm⟩
      have hzm : ∀ k ∈ Finset.Icc 1 (n - 1), 2 ≤ z m k := fun k hk ↦ by
        dsimp [z]; split_ifs
        · exact (hxy k hk).1.trans (hxy k hk).2
        · exact (hxy k hk).1
      have hupd1 : prodSumObj n (z m) = prodSumObj n (Function.update (z m) (m + 1) (x (m + 1))) :=
        hcongr _ _ fun k _ ↦ by
          by_cases hk : k = m + 1
          · subst hk; simp [z, show ¬ m + 1 ≤ m by omega]
          · rw [Function.update_of_ne hk]
      have hupd2 :
          prodSumObj n (Function.update (z m) (m + 1) (y (m + 1))) = prodSumObj n (z (m + 1)) :=
        hcongr _ _ fun k _ ↦ by
          by_cases hk : k = m + 1
          · subst hk; simp [z]
          · rw [Function.update_of_ne hk]; dsimp [z]; simp [show k ≤ m ↔ k ≤ m + 1 by omega]
      linarith [prodSumObj_update_mono hn (z m) hzm hi (hxy (m + 1) hi).1 (hxy (m + 1) hi).2]
  have hzn : prodSumObj n (z (n - 1)) = prodSumObj n y :=
    hcongr (z (n - 1)) y fun k hk ↦ by rw [Finset.mem_Icc] at hk; simp [z, hk.2]
  linarith [hz_step (n - 1) le_rfl]

private theorem mul_sub_one_le_two_pow_add_one {n : ℕ} (hn : 8 ≤ n) :
    n * (n - 1) ≤ 2 ^ (n - 2) + 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hn with h8 | hn8
    · obtain rfl : n = 7 := by omega
      decide
    · have ih' := ih (by omega)
      rw [show n + 1 - 2 = (n - 2) + 1 by omega, pow_succ', show n + 1 - 1 = n by omega]
      have hpos : 1 ≤ 2 * (n * (n - 1)) :=
        Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))
      have hquad : (n + 1) * n ≤ 2 * (n * (n - 1)) - 1 := by
        zify [(by omega : 1 ≤ n), hpos]; nlinarith
      omega

/-- Product-sum lower bound for infinite completely greedy coin sets:
for all sufficiently large `n`, `n * ceilSum C (n - 1) ≤ coin C n`. -/
theorem lemma_prod_sum_lb {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite)
    (hcg : IsCompletelyGreedy C) :
    ∃ n₀, ∀ n ≥ n₀, n * ceilSum C (n - 1) ≤ coin C n := by
  refine ⟨8, fun n hn ↦ ?_⟩
  have hmono := prodSumObj_mono (by omega : 6 ≤ n) (fun _ ↦ 2) (ceilRatio C) fun k hk ↦
    ⟨le_rfl, two_le_ceilRatio hC hinf (Finset.mem_Icc.mp hk).1⟩
  have hbase : 0 ≤ prodSumObj n (fun _ ↦ 2) := by
    simp only [prodSumObj, Nat.cast_ofNat, Finset.prod_const, Nat.card_Icc,
      Finset.sum_const, nsmul_eq_mul]
    rw [show n - 1 + 1 - 2 = n - 2 by omega, show n - 1 + 1 - 1 = n - 1 by omega]
    have hle : (n : ℤ) * ((n - 1 : ℕ) : ℤ) ≤ (2 : ℤ) ^ (n - 2) + 1 := by
      exact_mod_cast mul_sub_one_le_two_pow_add_one hn
    linarith
  have hobj_nonneg : 0 ≤ prodSumObj n (ceilRatio C) := hbase.trans hmono
  have hsum_cast :
      (ceilSum C (n - 1) : ℤ) = ∑ k ∈ Finset.Icc 1 (n - 1), ((ceilRatio C k : ℤ) - 1) := by
    rw [ceilSum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact Nat.cast_sub (by have := two_le_ceilRatio hC hinf (Finset.mem_Icc.mp hk).1; omega)
  have hprod_cast :
      (((∏ k ∈ Finset.Icc 2 (n - 1), ceilRatio C k) * (ceilRatio C 1 - 1) + 1 : ℕ) : ℤ) =
        (∏ k ∈ Finset.Icc 2 (n - 1), (ceilRatio C k : ℤ)) * ((ceilRatio C 1 : ℤ) - 1) + 1 := by
    have h1 := two_le_ceilRatio hC hinf le_rfl
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ ceilRatio C 1), Nat.cast_one]
  have hcoin_cast :
      (((∏ k ∈ Finset.Icc 2 (n - 1), ceilRatio C k) * (ceilRatio C 1 - 1) + 1 : ℕ) : ℤ) ≤
        (coin C n : ℤ) :=
    Int.ofNat_le.mpr (prod_ceilRatio_le_coin hC hinf hcg (by omega : 2 ≤ n))
  have hfinal : (n : ℤ) * (ceilSum C (n - 1) : ℤ) ≤ (coin C n : ℤ) := by
    dsimp [prodSumObj] at hobj_nonneg
    rw [← hsum_cast, ← hprod_cast] at hobj_nonneg
    linarith
  exact_mod_cast hfinal

end Papers.arxiv_2407_19137
