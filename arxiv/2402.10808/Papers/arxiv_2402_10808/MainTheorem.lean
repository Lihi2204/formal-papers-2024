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

public import Papers.arxiv_2402_10808.PrefixDecomposition

import Papers.arxiv_2402_10808.DigitSwap

/-!
# Main Theorem: Most Integers Are Not a Sum of Two Base-`g` Palindromes

This module completes the formalization of Dmitrii Zakharov's paper *Most integers are not a sum of
two palindromes* (`arXiv:2402.10808`), combining the fixed-length prefix decomposition and
small-length tail estimate from `Papers.arxiv_2402_10808.PrefixDecomposition` with the
unconditional exponential sumset compression bound from `Papers.arxiv_2402_10808.DigitSwap`.

We first establish the large-length sumset estimates across `1 ≤ m ≤ n ≤ k` with
`k - γ * Real.log k < m`, proving both the pointwise summand bound for general `γ` and the
asymptotic `< g ^ k / k` bound on the double sum for every `γ = u / Real.log g` with
`u ∈ (0, 1 / 2)` (in particular at the paper's specialization `γ = 1 / (4 * Real.log g)`). Combining
the small-length and large-length regimes yields `#(sumsOfTwoBasePalindromesBelow g (g ^ k)) ≤
g ^ k / (Real.log (g ^ k)) ^ c` eventually as `k → ∞` for every `c < 1 / 4`, which extends from
radix powers `g ^ k` to arbitrary thresholds `X` (`c < 1 / 4`, and concretely `c = 1 / 10`). From
this we deduce all formulations of the main theorem (`# {n < X : n is a sum of two base-g
palindromes} ≤ X / (Real.log X) ^ c`), its real-threshold, inclusive-interval, and `0`-inclusive
digit-palindrome variants, natural density zero, and joint intended-domain witnesses in decimal and
binary radices.

## Main declarations

* `Papers.arxiv_2402_10808.card_add_basePalindromesOfLength_le_of_sub_log_le`: pointwise upper bound
  `#(P_n + P_m) ≤ 2 * exp(-n / k ^ (3 * γ * Real.log g)) * g ^ (k + 1)` when
  `30 * (γ * Real.log k + 2) * g ^ 4 ≤ k ^ (γ * Real.log g)` and `k - γ * Real.log k ≤ m`.
* `Papers.arxiv_2402_10808.sum_large_length_eventually_lt_of_lt_half`,
  `Papers.arxiv_2402_10808.sum_large_length_card_add_basePalindromesOfLength_eventually_lt`:
  asymptotic `< g ^ k / k` bound on the large-`m` double sum for any `u ∈ (0, 1 / 2)` with
  `γ = u / Real.log g`, and at `γ = 1 / (4 * Real.log g)`.
* `Papers.arxiv_2402_10808.eventually_card_sumsOfTwoBasePalindromesBelow_pow_le`,
  `Papers.arxiv_2402_10808.eventually_card_sumsOfTwoBasePalindromesBelow_le_of_lt_quarter`,
  `Papers.arxiv_2402_10808.eventually_card_sumsOfTwoBasePalindromesBelow_le_one_tenth`: asymptotic
  `X / (log X) ^ c` bounds on `#(sumsOfTwoBasePalindromesBelow g X)` along powers `X = g ^ k` and
  along all `X : ℕ` for every `c < 1 / 4` (including `c = 1 / 10`).
* `Papers.arxiv_2402_10808.exists_pos_eventually_card_sumsOfTwoBasePalindromes_lt_le`,
  `Papers.arxiv_2402_10808.exists_pos_forall_ge_card_sumsOfTwoBasePalindromes_lt_le`,
  `Papers.arxiv_2402_10808.exists_pos_eventually_real_card_sumsOfTwoBasePalindromes_lt_le`,
  `Papers.arxiv_2402_10808.exists_pos_eventually_card_sumsOfTwoBasePalindromes_le_le`: filter,
  explicit-quantifier, real-threshold, and inclusive-interval formulations of the main theorem.
* `Papers.arxiv_2402_10808.exists_pos_eventually_card_sumsOfTwoPalindromeDigits_lt_le`,
  `Papers.arxiv_2402_10808.tendsto_density_sumsOfTwoBasePalindromes_zero`: `0`-inclusive
  digit-palindrome upper bound and natural density zero of sums of two base-`g` palindromes.
* `Papers.arxiv_2402_10808.decimal_sumsOfTwoBasePalindromes_witness`,
  `Papers.arxiv_2402_10808.binary_sumsOfTwoBasePalindromes_witness`: intended-domain joint witnesses
  at `g = 10` and `g = 2`.

## Source correspondence

* `main.tex`, lines 227–234:
  `card_add_basePalindromesOfLength_le_of_sub_log_le`,
  `sum_large_length_eventually_lt_of_lt_half`,
  `sum_large_length_card_add_basePalindromesOfLength_eventually_lt`,
  `eventually_card_sumsOfTwoBasePalindromesBelow_pow_le`,
  `eventually_card_sumsOfTwoBasePalindromesBelow_le_of_lt_quarter`,
  `eventually_card_sumsOfTwoBasePalindromesBelow_le_one_tenth`.
* `main.tex`, lines 121–154 (`\label{main}`):
  `exists_pos_eventually_card_sumsOfTwoBasePalindromes_lt_le`,
  `exists_pos_forall_ge_card_sumsOfTwoBasePalindromes_lt_le`,
  `exists_pos_eventually_real_card_sumsOfTwoBasePalindromes_lt_le`,
  `exists_pos_eventually_card_sumsOfTwoBasePalindromes_le_le`,
  `exists_pos_eventually_card_sumsOfTwoPalindromeDigits_lt_le`,
  `tendsto_density_sumsOfTwoBasePalindromes_zero`,
  `decimal_sumsOfTwoBasePalindromes_witness`,
  `binary_sumsOfTwoBasePalindromes_witness`.
-/

public section

namespace Papers.arxiv_2402_10808

open Nat Finset Filter
open scoped Pointwise Topology

/-! ### Elementary Real Growth Lemmas -/

private lemma le_rpow_of_rpow_inv_le {C y α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hy : C ^ (1 / α) ≤ y) : C ≤ y ^ α := by
  calc
    C = C ^ (1 : ℝ) := (Real.rpow_one C).symm
    _ = C ^ (1 / α * α) := by rw [one_div_mul_cancel hα.ne']
    _ = (C ^ (1 / α)) ^ α := Real.rpow_mul hC (1 / α) α
    _ ≤ y ^ α := Real.rpow_le_rpow (Real.rpow_nonneg hC _) hy hα.le

private lemma log_le_rpow_div {y ε : ℝ} (hy : 1 ≤ y) (hε : 0 < ε) :
    Real.log y ≤ y ^ ε / ε := by
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy
  rw [le_div_iff₀ hε, Real.rpow_def_of_pos hy_pos]
  linarith [Real.add_one_le_exp (Real.log y * ε)]

private lemma linear_log_le_rpow_of_ge {A B α y : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hα : 0 < α)
    (hy1 : 1 ≤ y) (hyA : (4 * A / α) ^ (1 / (α / 2)) ≤ y) (hyB : (2 * B) ^ (1 / α) ≤ y) :
    A * Real.log y + B ≤ y ^ α := by
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  have hα2 : 0 < α / 2 := half_pos hα
  have hlog : Real.log y ≤ y ^ (α / 2) / (α / 2) := log_le_rpow_div hy1 hα2
  have hA_rpow : 4 * A / α ≤ y ^ (α / 2) :=
    le_rpow_of_rpow_inv_le (by positivity) hα2 hyA
  have hB_rpow : 2 * B ≤ y ^ α :=
    le_rpow_of_rpow_inv_le (by positivity) hα hyB
  have hsq : y ^ (α / 2) * y ^ (α / 2) = y ^ α := by
    rw [← Real.rpow_add hy_pos, add_halves]
  have hrpow_nonneg : 0 ≤ y ^ (α / 2) := Real.rpow_nonneg hy_pos.le _
  have hterm1 : A * Real.log y ≤ (1 / 2) * y ^ α := by
    calc
      A * Real.log y ≤ A * (y ^ (α / 2) / (α / 2)) :=
        mul_le_mul_of_nonneg_left hlog hA
      _ = (1 / 2) * ((4 * A / α) * y ^ (α / 2)) := by ring
      _ ≤ (1 / 2) * (y ^ (α / 2) * y ^ (α / 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hA_rpow hrpow_nonneg) (by norm_num)
      _ = (1 / 2) * y ^ α := by rw [hsq]
  linarith

private lemma exp_neg_half_rpow_mul_pow_four_le {k N : ℕ} {δ : ℝ} (hk : 1 ≤ k)
    (hN : 4 ≤ (N : ℝ) * δ) :
    Real.exp (-(1 / 2) * (k : ℝ) ^ δ) * (k : ℝ) ^ 4 ≤ (2 : ℝ) ^ N * (N.factorial : ℝ) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : 0 < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk1
  set x : ℝ := (1 / 2) * (k : ℝ) ^ δ
  have hx_nonneg : 0 ≤ x := by positivity
  have hpow_fac : x ^ N ≤ (N.factorial : ℝ) * Real.exp x := by
    have hdiv := Real.pow_div_factorial_le_exp x hx_nonneg N
    have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
    have hmul := (div_le_iff₀ hfac_pos).mp hdiv
    linarith
  have h2x : (2 : ℝ) ^ N * x ^ N = (k : ℝ) ^ (δ * (N : ℝ)) := by
    calc
      (2 : ℝ) ^ N * x ^ N = (2 * x) ^ N := (mul_pow 2 x N).symm
      _ = ((k : ℝ) ^ δ) ^ N := by
        congr 1
        dsimp only [x]
        ring
      _ = ((k : ℝ) ^ δ) ^ (N : ℝ) := (Real.rpow_natCast _ N).symm
      _ = (k : ℝ) ^ (δ * (N : ℝ)) := (Real.rpow_mul hk0.le δ (N : ℝ)).symm
  have hk4_le : (k : ℝ) ^ 4 ≤ (2 : ℝ) ^ N * x ^ N := by
    rw [h2x, show (k : ℝ) ^ 4 = (k : ℝ) ^ (4 : ℝ) from (Real.rpow_ofNat (k : ℝ) 4).symm]
    exact Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
  have hexp_cancel : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [show -(1 / 2) * (k : ℝ) ^ δ = -x by dsimp only [x]; ring]
  calc
    Real.exp (-x) * (k : ℝ) ^ 4 ≤ Real.exp (-x) * ((2 : ℝ) ^ N * x ^ N) :=
      mul_le_mul_of_nonneg_left hk4_le (Real.exp_nonneg _)
    _ = (2 : ℝ) ^ N * (Real.exp (-x) * x ^ N) := by ring
    _ ≤ (2 : ℝ) ^ N * (Real.exp (-x) * ((N.factorial : ℝ) * Real.exp x)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hpow_fac (Real.exp_nonneg _)) (by positivity)
    _ = (2 : ℝ) ^ N * ((N.factorial : ℝ) * (Real.exp (-x) * Real.exp x)) := by ring
    _ = (2 : ℝ) ^ N * (N.factorial : ℝ) := by rw [hexp_cancel, mul_one]

private lemma card_basePalindromesOfLength_mul_le_pow_succ {g k n m : ℕ} (hg : 2 ≤ g)
    (hmn : m ≤ n) (hnk : n ≤ k) :
    #(basePalindromesOfLength g n) * #(basePalindromesOfLength g m) ≤ g ^ (k + 1) := by
  calc
    #(basePalindromesOfLength g n) * #(basePalindromesOfLength g m)
        ≤ g ^ ((n + 1) / 2) * g ^ ((m + 1) / 2) :=
      Nat.mul_le_mul (card_basePalindromesOfLength_le hg) (card_basePalindromesOfLength_le hg)
    _ = g ^ ((n + 1) / 2 + (m + 1) / 2) := (pow_add g _ _).symm
    _ ≤ g ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)

/-! ### Large-`m` Sumset Bounds -/

/-- For `2 ≤ g` and `1 ≤ k`, if `30 * (γ * Real.log k + 2) * g ^ 4 ≤ k ^ (γ * Real.log g)`, then
every ordered length pair `1 ≤ m ≤ n ≤ k` with `k - γ * Real.log k ≤ m` satisfies
`#(basePalindromesOfLength g n + basePalindromesOfLength g m) ≤
2 * exp(-n / k ^ (3 * γ * Real.log g)) * g ^ (k + 1)`. -/
theorem card_add_basePalindromesOfLength_le_of_sub_log_le {g k n m : ℕ} {γ : ℝ}
    (hg : 2 ≤ g) (hk : 1 ≤ k)
    (hγk : 30 * (γ * Real.log (k : ℝ) + 2) * (g : ℝ) ^ 4 ≤ (k : ℝ) ^ (γ * Real.log (g : ℝ)))
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (hnk : n ≤ k)
    (hm : (k : ℝ) - γ * Real.log (k : ℝ) ≤ (m : ℝ)) :
    (#(basePalindromesOfLength g n + basePalindromesOfLength g m) : ℝ) ≤
      2 * Real.exp (-(n : ℝ) / (k : ℝ) ^ (3 * γ * Real.log (g : ℝ))) *
        ((g ^ (k + 1) : ℕ) : ℝ) := by
  set d := n - m
  have hd : d < n := by omega
  have hsub : n - d = m := by omega
  have hcomp := card_add_basePalindromesOfLength_le (g := g) hg hd
  rw [hsub] at hcomp
  have hg_pos : 0 < (g : ℝ) := by positivity
  have hk_pos : 0 < (k : ℝ) := by positivity
  have hlog_g_nonneg : 0 ≤ Real.log (g : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ g))
  have hnk_r : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnk
  have hd_cast : (d : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hmn
  have hd_le : (d : ℝ) ≤ γ * Real.log (k : ℝ) := by linarith
  have hfac1 : 30 * ((d : ℝ) + 2) * (g : ℝ) ^ 4 ≤ (k : ℝ) ^ (γ * Real.log (g : ℝ)) := by
    refine le_trans ?_ hγk
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hg2d_le : (g : ℝ) ^ (2 * d) ≤ (k : ℝ) ^ (2 * γ * Real.log (g : ℝ)) := by
    rw [show (g : ℝ) ^ (2 * d) = Real.exp (((2 * d : ℕ) : ℝ) * Real.log (g : ℝ)) by
      rw [Real.exp_nat_mul, Real.exp_log hg_pos], Real.rpow_def_of_pos hk_pos]
    refine Real.exp_le_exp.mpr ?_
    push_cast
    nlinarith
  set D₁ : ℝ := 30 * ((d : ℝ) + 2) * (g : ℝ) ^ (2 * d + 4)
  set D₂ : ℝ := (k : ℝ) ^ (3 * γ * Real.log (g : ℝ))
  have hD₁_pos : 0 < D₁ := by positivity
  have hD_le : D₁ ≤ D₂ := by
    calc
      D₁ = (30 * ((d : ℝ) + 2) * (g : ℝ) ^ 4) * (g : ℝ) ^ (2 * d) := by
        dsimp only [D₁]
        rw [pow_add]
        ring
      _ ≤ (k : ℝ) ^ (γ * Real.log (g : ℝ)) * (k : ℝ) ^ (2 * γ * Real.log (g : ℝ)) :=
        mul_le_mul hfac1 hg2d_le (by positivity) (Real.rpow_nonneg hk_pos.le _)
      _ = D₂ := by
        dsimp only [D₂]
        rw [← Real.rpow_add hk_pos]
        congr 1
        ring
  have hexp_le : Real.exp (-(n : ℝ) / D₁) ≤ Real.exp (-(n : ℝ) / D₂) := by
    rw [neg_div, neg_div]
    exact Real.exp_le_exp.mpr
      (neg_le_neg (div_le_div_of_nonneg_left (Nat.cast_nonneg n) hD₁_pos hD_le))
  have hprod_le :
      (#(basePalindromesOfLength g n) : ℝ) * (#(basePalindromesOfLength g m) : ℝ) ≤
        ((g ^ (k + 1) : ℕ) : ℝ) := by
    rw [← Nat.cast_mul]
    exact_mod_cast card_basePalindromesOfLength_mul_le_pow_succ hg hmn hnk
  calc
    (#(basePalindromesOfLength g n + basePalindromesOfLength g m) : ℝ)
        ≤ (2 * Real.exp (-(n : ℝ) / D₁)) *
            ((#(basePalindromesOfLength g n) : ℝ) * (#(basePalindromesOfLength g m) : ℝ)) := by
      linarith [hcomp]
    _ ≤ (2 * Real.exp (-(n : ℝ) / D₂)) * ((g ^ (k + 1) : ℕ) : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hexp_le zero_le_two) hprod_le (by positivity)
        (by positivity)

/-- For `2 ≤ g` and any `u ∈ (0, 1 / 2)`, summing `#(P_n + P_m)` over ordered digit lengths
`1 ≤ m ≤ n ≤ k` with `k - (u / Real.log g) * Real.log k < m` is eventually strictly below
`g ^ k / k` as `k → ∞`. -/
theorem sum_large_length_eventually_lt_of_lt_half {g : ℕ} (hg : 2 ≤ g) {u : ℝ} (hu0 : 0 < u)
    (hu : u < 1 / 2) :
    ∀ᶠ k : ℕ in atTop,
      (∑ n ∈ Icc 1 k,
        ∑ m ∈ (Icc 1 n).filter
            (fun m : ℕ ↦ (k : ℝ) - u / Real.log (g : ℝ) * Real.log (k : ℝ) < (m : ℝ)),
          (#(basePalindromesOfLength g n + basePalindromesOfLength g m) : ℝ)) <
        ((g ^ k : ℕ) : ℝ) / (k : ℝ) := by
  have hg1 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hg_pos : 0 < (g : ℝ) := by positivity
  have hlog_g : 0 < Real.log (g : ℝ) := Real.log_pos hg1
  set γ : ℝ := u / Real.log (g : ℝ)
  have hγ_pos : 0 < γ := _root_.div_pos hu0 hlog_g
  set δ : ℝ := 1 / 2 - u
  have hδ_pos : 0 < δ := sub_pos.mpr hu
  set N : ℕ := ⌈4 / δ⌉₊
  have hN_mul : 4 ≤ (N : ℝ) * δ :=
    (div_le_iff₀ hδ_pos).mp (Nat.le_ceil (4 / δ))
  set A₁ : ℝ := 2 * γ
  set A₂ : ℝ := 30 * (g : ℝ) ^ 4 * γ
  set B₂ : ℝ := 60 * (g : ℝ) ^ 4
  set Y₀ : ℝ := max 1 (max ((4 * A₁ / 1) ^ (1 / ((1 : ℝ) / 2)))
    (max ((4 * A₂ / δ) ^ (1 / (δ / 2)))
      (max ((2 * B₂) ^ (1 / δ)) (2 * (g : ℝ) * (2 : ℝ) ^ N * (N.factorial : ℝ) + 1))))
  rw [eventually_atTop]
  refine ⟨⌈Y₀⌉₊ + 1, fun k hk_ge ↦ ?_⟩
  have hk1_nat : 1 ≤ k := by omega
  have hkY₀ : Y₀ ≤ (k : ℝ) :=
    (Nat.le_ceil Y₀).trans (by exact_mod_cast (Nat.le_of_succ_le hk_ge))
  have hk1 : 1 ≤ (k : ℝ) := (le_max_left _ _).trans hkY₀
  have hk_pos : 0 < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk1
  have hY_A₁ : (4 * A₁ / 1) ^ (1 / ((1 : ℝ) / 2)) ≤ (k : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hkY₀
  have hY_A₂ : (4 * A₂ / δ) ^ (1 / (δ / 2)) ≤ (k : ℝ) :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hkY₀
  have hY_B₂ : (2 * B₂) ^ (1 / δ) ≤ (k : ℝ) :=
    ((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hkY₀
  have hY_fac : 2 * (g : ℝ) * (2 : ℝ) ^ N * (N.factorial : ℝ) + 1 ≤ (k : ℝ) :=
    ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hkY₀
  have hlog_half : γ * Real.log (k : ℝ) ≤ (k : ℝ) / 2 := by
    have hlin := linear_log_le_rpow_of_ge (A := A₁) (B := 0) (α := 1) (y := (k : ℝ))
      (by positivity) le_rfl zero_lt_one hk1 hY_A₁
      (by simp only [mul_zero, div_one, Real.rpow_one]; positivity)
    rw [Real.rpow_one, add_zero] at hlin
    dsimp only [A₁] at hlin
    linarith
  have hpoly_δ : 30 * (γ * Real.log (k : ℝ) + 2) * (g : ℝ) ^ 4 ≤ (k : ℝ) ^ δ := by
    have hlin := linear_log_le_rpow_of_ge (A := A₂) (B := B₂) (α := δ) (y := (k : ℝ))
      (by positivity) (by positivity) hδ_pos hk1 hY_A₂ hY_B₂
    calc
      30 * (γ * Real.log (k : ℝ) + 2) * (g : ℝ) ^ 4 = A₂ * Real.log (k : ℝ) + B₂ := by
        dsimp only [A₂, B₂]
        ring
      _ ≤ (k : ℝ) ^ δ := hlin
  set termBound : ℝ := 2 * Real.exp (-(1 / 2) * (k : ℝ) ^ δ) * ((g ^ (k + 1) : ℕ) : ℝ)
  have hterm_nonneg : 0 ≤ termBound := by positivity
  have hpointwise : ∀ n ∈ Icc 1 k, ∀ m ∈ (Icc 1 n).filter
      (fun m : ℕ ↦ (k : ℝ) - γ * Real.log (k : ℝ) < (m : ℝ)),
      (#(basePalindromesOfLength g n + basePalindromesOfLength g m) : ℝ) ≤ termBound := by
    intro n hn m hm_filt
    obtain ⟨_, hnk⟩ := mem_Icc.mp hn
    obtain ⟨hm_Icc, hm_gt⟩ := mem_filter.mp hm_filt
    obtain ⟨hm1, hmn⟩ := mem_Icc.mp hm_Icc
    set d := n - m
    have hd : d < n := by omega
    have hsub : n - d = m := by omega
    have hcomp := card_add_basePalindromesOfLength_le (g := g) hg hd
    rw [hsub] at hcomp
    have hnk_r : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnk
    have hmn_r : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    have hn_half : (k : ℝ) / 2 ≤ (n : ℝ) := by linarith
    have hd_cast : (d : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hmn
    have hd_le : (d : ℝ) ≤ γ * Real.log (k : ℝ) := by linarith
    have hfac1 : 30 * ((d : ℝ) + 2) * (g : ℝ) ^ 4 ≤ (k : ℝ) ^ δ :=
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans hpoly_δ
    have hg2d_le : (g : ℝ) ^ (2 * d) ≤ (k : ℝ) ^ (2 * u) := by
      rw [show (g : ℝ) ^ (2 * d) = Real.exp (((2 * d : ℕ) : ℝ) * Real.log (g : ℝ)) by
        rw [Real.exp_nat_mul, Real.exp_log hg_pos], Real.rpow_def_of_pos hk_pos]
      refine Real.exp_le_exp.mpr ?_
      have hγ_eq : γ * Real.log (g : ℝ) = u := div_mul_cancel₀ u hlog_g.ne'
      push_cast
      have hmul : (d : ℝ) * Real.log (g : ℝ) ≤ (γ * Real.log (k : ℝ)) * Real.log (g : ℝ) :=
        mul_le_mul_of_nonneg_right hd_le hlog_g.le
      calc
        2 * (d : ℝ) * Real.log (g : ℝ) ≤ 2 * ((γ * Real.log (k : ℝ)) * Real.log (g : ℝ)) := by
          linarith
        _ = Real.log (k : ℝ) * (2 * (γ * Real.log (g : ℝ))) := by ring
        _ = Real.log (k : ℝ) * (2 * u) := by rw [hγ_eq]
    set D : ℝ := 30 * ((d : ℝ) + 2) * (g : ℝ) ^ (2 * d + 4)
    have hD_pos : 0 < D := by positivity
    have hD_le : D ≤ (k : ℝ) ^ (1 / 2 + u) := by
      calc
        D = (30 * ((d : ℝ) + 2) * (g : ℝ) ^ 4) * (g : ℝ) ^ (2 * d) := by
          dsimp only [D]
          rw [pow_add]
          ring
        _ ≤ (k : ℝ) ^ δ * (k : ℝ) ^ (2 * u) :=
          mul_le_mul hfac1 hg2d_le (by positivity) (Real.rpow_nonneg hk_pos.le _)
        _ = (k : ℝ) ^ (1 / 2 + u) := by
          rw [← Real.rpow_add hk_pos]
          congr 1
          dsimp only [δ]
          ring
    have hquot_ge : (1 / 2) * (k : ℝ) ^ δ ≤ (n : ℝ) / D := by
      have hrpow_pos : 0 < (k : ℝ) ^ (1 / 2 + u) := Real.rpow_pos_of_pos hk_pos _
      calc
        (1 / 2) * (k : ℝ) ^ δ
            = (1 / 2) * ((k : ℝ) ^ (1 : ℝ) / (k : ℝ) ^ (1 / 2 + u)) := by
              rw [← Real.rpow_sub hk_pos]
              congr 2
              dsimp only [δ]
              ring
        _ = ((k : ℝ) / 2) / (k : ℝ) ^ (1 / 2 + u) := by
              rw [Real.rpow_one]
              ring
        _ ≤ (n : ℝ) / (k : ℝ) ^ (1 / 2 + u) :=
              div_le_div_of_nonneg_right hn_half hrpow_pos.le
        _ ≤ (n : ℝ) / D := div_le_div_of_nonneg_left (by positivity) hD_pos hD_le
    have hexp_le : Real.exp (-(n : ℝ) / D) ≤ Real.exp (-(1 / 2) * (k : ℝ) ^ δ) := by
      rw [neg_div]
      exact Real.exp_le_exp.mpr (by linarith)
    have hprod_le :
        (#(basePalindromesOfLength g n) : ℝ) * (#(basePalindromesOfLength g m) : ℝ) ≤
          ((g ^ (k + 1) : ℕ) : ℝ) := by
      rw [← Nat.cast_mul]
      exact_mod_cast card_basePalindromesOfLength_mul_le_pow_succ hg hmn hnk
    calc
      (#(basePalindromesOfLength g n + basePalindromesOfLength g m) : ℝ)
          ≤ (2 * Real.exp (-(n : ℝ) / D)) *
              ((#(basePalindromesOfLength g n) : ℝ) * (#(basePalindromesOfLength g m) : ℝ)) := by
        linarith [hcomp]
      _ ≤ termBound :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp_le zero_le_two) hprod_le (by positivity)
          (by positivity)
  have hsum_le :
      (∑ n ∈ Icc 1 k,
        ∑ m ∈ (Icc 1 n).filter (fun m : ℕ ↦ (k : ℝ) - γ * Real.log (k : ℝ) < (m : ℝ)),
          (#(basePalindromesOfLength g n + basePalindromesOfLength g m) : ℝ)) ≤
        (k : ℝ) ^ 2 * termBound := by
    have hinner : ∀ n ∈ Icc 1 k,
        (∑ m ∈ (Icc 1 n).filter (fun m : ℕ ↦ (k : ℝ) - γ * Real.log (k : ℝ) < (m : ℝ)),
            (#(basePalindromesOfLength g n + basePalindromesOfLength g m) : ℝ)) ≤
          (k : ℝ) * termBound := by
      intro n hn
      have hcard_filt :
          (#((Icc 1 n).filter (fun m : ℕ ↦ (k : ℝ) - γ * Real.log (k : ℝ) < (m : ℝ))) : ℝ) ≤
            (k : ℝ) := by
        have hsub_Icc :
            (Icc 1 n).filter (fun m : ℕ ↦ (k : ℝ) - γ * Real.log (k : ℝ) < (m : ℝ)) ⊆ Icc 1 k :=
          fun m hm ↦ mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hm).1).1,
            (mem_Icc.mp (mem_filter.mp hm).1).2.trans (mem_Icc.mp hn).2⟩
        have hnat : #((Icc 1 n).filter
            (fun m : ℕ ↦ (k : ℝ) - γ * Real.log (k : ℝ) < (m : ℝ))) ≤ k := by
          calc
            #((Icc 1 n).filter (fun m : ℕ ↦ (k : ℝ) - γ * Real.log (k : ℝ) < (m : ℝ)))
                ≤ #(Icc 1 k) := card_le_card hsub_Icc
            _ = k := by simp
        exact_mod_cast hnat
      calc
        (∑ m ∈ (Icc 1 n).filter (fun m : ℕ ↦ (k : ℝ) - γ * Real.log (k : ℝ) < (m : ℝ)),
            (#(basePalindromesOfLength g n + basePalindromesOfLength g m) : ℝ))
            ≤ ∑ _m ∈ (Icc 1 n).filter (fun m : ℕ ↦ (k : ℝ) - γ * Real.log (k : ℝ) < (m : ℝ)),
                termBound := sum_le_sum (hpointwise n hn)
        _ = (#((Icc 1 n).filter (fun m : ℕ ↦ (k : ℝ) - γ * Real.log (k : ℝ) < (m : ℝ))) : ℝ) *
              termBound := by simp
        _ ≤ (k : ℝ) * termBound := mul_le_mul_of_nonneg_right hcard_filt hterm_nonneg
    calc
      (∑ n ∈ Icc 1 k,
          ∑ m ∈ (Icc 1 n).filter (fun m : ℕ ↦ (k : ℝ) - γ * Real.log (k : ℝ) < (m : ℝ)),
            (#(basePalindromesOfLength g n + basePalindromesOfLength g m) : ℝ))
          ≤ ∑ _n ∈ Icc 1 k, (k : ℝ) * termBound := sum_le_sum hinner
      _ = (#(Icc 1 k) : ℝ) * ((k : ℝ) * termBound) := by simp
      _ = (k : ℝ) ^ 2 * termBound := by
            rw [Nat.card_Icc, Nat.add_sub_cancel]
            ring
  have hfac_bound := exp_neg_half_rpow_mul_pow_four_le hk1_nat hN_mul
  have hgk_pos : 0 < ((g ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (by omega : 0 < g) k
  have hgk_succ : ((g ^ (k + 1) : ℕ) : ℝ) = (g : ℝ) * ((g ^ k : ℕ) : ℝ) := by
    rw [pow_succ', Nat.cast_mul]
  have hcoeff_lt :
      2 * (g : ℝ) * (k : ℝ) ^ 3 * Real.exp (-(1 / 2) * (k : ℝ) ^ δ) < 1 := by
    have hmul_k :
        (2 * (g : ℝ) * (k : ℝ) ^ 3 * Real.exp (-(1 / 2) * (k : ℝ) ^ δ)) * (k : ℝ) < (k : ℝ) := by
      calc
        (2 * (g : ℝ) * (k : ℝ) ^ 3 * Real.exp (-(1 / 2) * (k : ℝ) ^ δ)) * (k : ℝ)
            = 2 * (g : ℝ) * (Real.exp (-(1 / 2) * (k : ℝ) ^ δ) * (k : ℝ) ^ 4) := by ring
        _ ≤ 2 * (g : ℝ) * ((2 : ℝ) ^ N * (N.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left hfac_bound (by positivity)
        _ < (k : ℝ) := by linarith
    exact lt_of_mul_lt_mul_right (hmul_k.trans_eq (one_mul (k : ℝ)).symm) hk_pos.le
  have hstrict : (k : ℝ) ^ 2 * termBound < ((g ^ k : ℕ) : ℝ) / (k : ℝ) := by
    rw [lt_div_iff₀ hk_pos]
    calc
      (k : ℝ) ^ 2 * termBound * (k : ℝ)
          = (2 * (g : ℝ) * (k : ℝ) ^ 3 * Real.exp (-(1 / 2) * (k : ℝ) ^ δ)) *
              ((g ^ k : ℕ) : ℝ) := by
            dsimp only [termBound]
            rw [hgk_succ]
            ring
      _ < 1 * ((g ^ k : ℕ) : ℝ) := mul_lt_mul_of_pos_right hcoeff_lt hgk_pos
      _ = ((g ^ k : ℕ) : ℝ) := one_mul _
  exact hsum_le.trans_lt hstrict

/-- At `γ = 1 / (4 * Real.log g)` (`2 ≤ g`), summing `#(P_n + P_m)` over ordered digit lengths
`1 ≤ m ≤ n ≤ k` with `k - 1 / (4 * Real.log g) * Real.log k < m` is eventually strictly below
`g ^ k / k` as `k → ∞`. -/
theorem sum_large_length_card_add_basePalindromesOfLength_eventually_lt {g : ℕ} (hg : 2 ≤ g) :
    ∀ᶠ k : ℕ in atTop,
      (∑ n ∈ Icc 1 k,
        ∑ m ∈ (Icc 1 n).filter
            (fun m : ℕ ↦ (k : ℝ) - 1 / (4 * Real.log (g : ℝ)) * Real.log (k : ℝ) < (m : ℝ)),
          (#(basePalindromesOfLength g n + basePalindromesOfLength g m) : ℝ)) <
        ((g ^ k : ℕ) : ℝ) / (k : ℝ) := by
  have hrw : (1 : ℝ) / (4 * Real.log (g : ℝ)) = (1 / 4 : ℝ) / Real.log (g : ℝ) := by ring
  simp_rw [hrw]
  exact sum_large_length_eventually_lt_of_lt_half hg (by norm_num) (by norm_num)

/-! ### Power-of-`g` Bound and Reduction to Arbitrary Thresholds -/

/-- For every radix `2 ≤ g` and every exponent `c < 1 / 4`, the count of sums of two base-`g`
palindromes strictly below `g ^ k` is eventually bounded above by `g ^ k / (Real.log (g ^ k)) ^ c`
as `k → ∞`. -/
theorem eventually_card_sumsOfTwoBasePalindromesBelow_pow_le {g : ℕ} (hg : 2 ≤ g)
    {c : ℝ} (hc : c < 1 / 4) :
    ∀ᶠ k : ℕ in atTop,
      (#(sumsOfTwoBasePalindromesBelow g (g ^ k)) : ℝ) ≤
        ((g ^ k : ℕ) : ℝ) / (Real.log ((g ^ k : ℕ) : ℝ)) ^ c := by
  have hg1 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hlog_g : 0 < Real.log (g : ℝ) := Real.log_pos hg1
  set c' : ℝ := (max c 0 + 1 / 4) / 2
  have hc'_pos : 0 < c' := by
    have h0 : (0 : ℝ) ≤ max c 0 := le_max_right c 0
    dsimp only [c']
    linarith
  have hc'_lt : c' < 1 / 4 := by
    have hm : max c 0 < 1 / 4 := max_lt hc (by norm_num)
    dsimp only [c']
    linarith
  have hcc' : 0 < c' - c := by
    have hm : c ≤ max c 0 := le_max_left c 0
    dsimp only [c']
    linarith
  set u : ℝ := 2 * c'
  have hu0 : 0 < u := by positivity
  have hu : u < 1 / 2 := by dsimp only [u]; linarith
  set γ : ℝ := u / Real.log (g : ℝ)
  have hγ_exp : γ * Real.log (g : ℝ) / 2 = c' := by
    dsimp only [γ, u]
    field_simp [hlog_g.ne']
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (sum_large_length_eventually_lt_of_lt_half hg hu0 hu)
  set C : ℝ := (4 * (g : ℝ) + 1) * (Real.log (g : ℝ)) ^ c
  have hC_pos : 0 < C := mul_pos (by positivity) (Real.rpow_pos_of_pos hlog_g c)
  set K₀ : ℕ := max (max K₁ 1) ⌈C ^ (1 / (c' - c))⌉₊
  rw [eventually_atTop]
  refine ⟨K₀, fun k hk ↦ ?_⟩
  have hk_K₁ : K₁ ≤ k := ((le_max_left _ _).trans (le_max_left _ _)).trans hk
  have hk1 : 1 ≤ k := ((le_max_right _ _).trans (le_max_left _ _)).trans hk
  have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hk_pos : 0 < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk1_r
  have hk_C : C ^ (1 / (c' - c)) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans hk))
  have hC_le : C ≤ (k : ℝ) ^ (c' - c) := le_rpow_of_rpow_inv_le hC_pos.le hcc' hk_C
  have hsmall := sum_small_length_le_div_rpow_log (g := g) hg hk1 γ
  rw [hγ_exp] at hsmall
  have hlarge := (hK₁ k hk_K₁).le
  have hk_c'_le_k : (k : ℝ) ^ c' ≤ (k : ℝ) := by
    calc
      (k : ℝ) ^ c' ≤ (k : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk1_r (by linarith)
      _ = (k : ℝ) := Real.rpow_one _
  have hlarge' : ((g ^ k : ℕ) : ℝ) / (k : ℝ) ≤ ((g ^ k : ℕ) : ℝ) / (k : ℝ) ^ c' :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hk_pos c') hk_c'_le_k
  have htot_sum :
      (#(sumsOfTwoBasePalindromesBelow g (g ^ k)) : ℝ) ≤
        (4 * (g : ℝ) + 1) * ((g ^ k : ℕ) : ℝ) / (k : ℝ) ^ c' := by
    have hcard_le :
        (#(sumsOfTwoBasePalindromesBelow g (g ^ k)) : ℝ) ≤
          ∑ n ∈ Icc 1 k, ∑ m ∈ Icc 1 n,
            (#(basePalindromesOfLength g n + basePalindromesOfLength g m) : ℝ) := by
      exact_mod_cast card_sumsOfTwoBasePalindromesBelow_pow_le_sum hg k
    rw [sum_card_add_basePalindromesOfLength_eq_add ((k : ℝ) - γ * Real.log (k : ℝ))] at hcard_le
    calc
      (#(sumsOfTwoBasePalindromesBelow g (g ^ k)) : ℝ)
          ≤ 4 * (g : ℝ) * ((g ^ k : ℕ) : ℝ) / (k : ℝ) ^ c' +
              ((g ^ k : ℕ) : ℝ) / (k : ℝ) ^ c' :=
        hcard_le.trans (_root_.add_le_add hsmall (hlarge.trans hlarge'))
      _ = (4 * (g : ℝ) + 1) * ((g ^ k : ℕ) : ℝ) / (k : ℝ) ^ c' := by ring
  have hlog_gk : Real.log ((g ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log (g : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
  have hlog_gk_rpow :
      (Real.log ((g ^ k : ℕ) : ℝ)) ^ c = (k : ℝ) ^ c * (Real.log (g : ℝ)) ^ c := by
    rw [hlog_gk, Real.mul_rpow hk_pos.le hlog_g.le]
  have hden_ineq :
      (4 * (g : ℝ) + 1) * (Real.log ((g ^ k : ℕ) : ℝ)) ^ c ≤ (k : ℝ) ^ c' := by
    calc
      (4 * (g : ℝ) + 1) * (Real.log ((g ^ k : ℕ) : ℝ)) ^ c
          = C * (k : ℝ) ^ c := by
            rw [hlog_gk_rpow]
            dsimp only [C]
            ring
      _ ≤ (k : ℝ) ^ (c' - c) * (k : ℝ) ^ c :=
            mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hk_pos.le c)
      _ = (k : ℝ) ^ c' := by
            rw [← Real.rpow_add hk_pos, sub_add_cancel]
  have hdiv_final :
      (4 * (g : ℝ) + 1) * ((g ^ k : ℕ) : ℝ) / (k : ℝ) ^ c' ≤
        ((g ^ k : ℕ) : ℝ) / (Real.log ((g ^ k : ℕ) : ℝ)) ^ c := by
    have hk_c'_pos : 0 < (k : ℝ) ^ c' := Real.rpow_pos_of_pos hk_pos c'
    have hlog_c_pos : 0 < (Real.log ((g ^ k : ℕ) : ℝ)) ^ c := by
      rw [hlog_gk]
      exact Real.rpow_pos_of_pos (mul_pos hk_pos hlog_g) c
    rw [div_le_div_iff₀ hk_c'_pos hlog_c_pos]
    calc
      (4 * (g : ℝ) + 1) * ((g ^ k : ℕ) : ℝ) * (Real.log ((g ^ k : ℕ) : ℝ)) ^ c
          = ((g ^ k : ℕ) : ℝ) * ((4 * (g : ℝ) + 1) * (Real.log ((g ^ k : ℕ) : ℝ)) ^ c) := by
            ring
      _ ≤ ((g ^ k : ℕ) : ℝ) * (k : ℝ) ^ c' :=
            mul_le_mul_of_nonneg_left hden_ineq (Nat.cast_nonneg _)
  exact htot_sum.trans hdiv_final

/-- For every radix `2 ≤ g` and every exponent `c < 1 / 4`, `#(sumsOfTwoBasePalindromesBelow g X)`
is eventually bounded above by `X / (Real.log X) ^ c` as `X → ∞`. -/
theorem eventually_card_sumsOfTwoBasePalindromesBelow_le_of_lt_quarter {g : ℕ} (hg : 2 ≤ g)
    {c : ℝ} (hc : c < 1 / 4) :
    ∀ᶠ X : ℕ in atTop,
      (#(sumsOfTwoBasePalindromesBelow g X) : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ c := by
  set c' : ℝ := (max c 0 + 1 / 4) / 2
  have hc'_pos : 0 < c' := by
    have h0 : (0 : ℝ) ≤ max c 0 := le_max_right c 0
    dsimp only [c']
    linarith
  have hc'_lt : c' < 1 / 4 := by
    have hm : max c 0 < 1 / 4 := max_lt hc (by norm_num)
    dsimp only [c']
    linarith
  have hcc' : 0 < c' - c := by
    have hm : c ≤ max c 0 := le_max_left c 0
    dsimp only [c']
    linarith
  obtain ⟨K₀, hK₀⟩ :=
    eventually_atTop.mp (eventually_card_sumsOfTwoBasePalindromesBelow_pow_le hg hc'_lt)
  set X₀ : ℕ := max (max (g ^ K₀) 3) ⌈Real.exp ((g : ℝ) ^ (1 / (c' - c)))⌉₊
  rw [eventually_atTop]
  refine ⟨X₀, fun X hX ↦ ?_⟩
  have hX_pow : g ^ K₀ ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hX3 : 3 ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hX_pos : 0 < (X : ℝ) := by positivity
  have hX1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos hX1
  have hX_exp : Real.exp ((g : ℝ) ^ (1 / (c' - c))) ≤ (X : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans hX))
  have hlog_ge : (g : ℝ) ^ (1 / (c' - c)) ≤ Real.log (X : ℝ) := by
    rw [← Real.log_exp ((g : ℝ) ^ (1 / (c' - c)))]
    exact Real.log_le_log (Real.exp_pos _) hX_exp
  have hg_le_rpow : (g : ℝ) ≤ (Real.log (X : ℝ)) ^ (c' - c) :=
    le_rpow_of_rpow_inv_le (by positivity) hcc' hlog_ge
  set k : ℕ := Nat.log g X + 1
  have hK₀_le_k : K₀ ≤ k := (Nat.le_log_of_pow_le hg hX_pow).trans (Nat.le_succ _)
  have hX_lt_gk : X < g ^ k := Nat.lt_pow_succ_log_self hg X
  have hgk_le : g ^ k ≤ g * X := by
    rw [pow_succ, Nat.mul_comm _ g]
    exact Nat.mul_le_mul_left g (Nat.pow_log_le_self g (by omega))
  have hgk_r_ge : (X : ℝ) ≤ ((g ^ k : ℕ) : ℝ) := by exact_mod_cast hX_lt_gk.le
  have hgk_r_le : ((g ^ k : ℕ) : ℝ) ≤ (g : ℝ) * (X : ℝ) := by exact_mod_cast hgk_le
  have hlog_le : Real.log (X : ℝ) ≤ Real.log ((g ^ k : ℕ) : ℝ) :=
    Real.log_le_log hX_pos hgk_r_ge
  have hrpow_le : (Real.log (X : ℝ)) ^ c' ≤ (Real.log ((g ^ k : ℕ) : ℝ)) ^ c' :=
    Real.rpow_le_rpow hlogX_pos.le hlog_le hc'_pos.le
  have hcard_mono :
      (#(sumsOfTwoBasePalindromesBelow g X) : ℝ) ≤
        (#(sumsOfTwoBasePalindromesBelow g (g ^ k)) : ℝ) := by
    exact_mod_cast card_sumsOfTwoBasePalindromesBelow_mono hX_lt_gk.le
  have hpow_bound := hK₀ k hK₀_le_k
  have hlog_c'_pos : 0 < (Real.log (X : ℝ)) ^ c' := Real.rpow_pos_of_pos hlogX_pos c'
  have hlog_c_pos : 0 < (Real.log (X : ℝ)) ^ c := Real.rpow_pos_of_pos hlogX_pos c
  have hden_ineq : (g : ℝ) * (Real.log (X : ℝ)) ^ c ≤ (Real.log (X : ℝ)) ^ c' := by
    calc
      (g : ℝ) * (Real.log (X : ℝ)) ^ c
          ≤ (Real.log (X : ℝ)) ^ (c' - c) * (Real.log (X : ℝ)) ^ c :=
        mul_le_mul_of_nonneg_right hg_le_rpow hlog_c_pos.le
      _ = (Real.log (X : ℝ)) ^ c' := by
        rw [← Real.rpow_add hlogX_pos, sub_add_cancel]
  calc
    (#(sumsOfTwoBasePalindromesBelow g X) : ℝ)
        ≤ ((g ^ k : ℕ) : ℝ) / (Real.log ((g ^ k : ℕ) : ℝ)) ^ c' :=
      hcard_mono.trans hpow_bound
    _ ≤ ((g : ℝ) * (X : ℝ)) / (Real.log ((g ^ k : ℕ) : ℝ)) ^ c' :=
      div_le_div_of_nonneg_right hgk_r_le (Real.rpow_nonneg (hlogX_pos.le.trans hlog_le) c')
    _ ≤ ((g : ℝ) * (X : ℝ)) / (Real.log (X : ℝ)) ^ c' :=
      div_le_div_of_nonneg_left (by positivity) hlog_c'_pos hrpow_le
    _ ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ c := by
      rw [div_le_div_iff₀ hlog_c'_pos hlog_c_pos]
      calc
        (g : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ c
            = (X : ℝ) * ((g : ℝ) * (Real.log (X : ℝ)) ^ c) := by ring
        _ ≤ (X : ℝ) * (Real.log (X : ℝ)) ^ c' :=
              mul_le_mul_of_nonneg_left hden_ineq hX_pos.le

/-- Concrete exponent `c = 1 / 10` (`0.1`) bound: for every radix `2 ≤ g`,
`#(sumsOfTwoBasePalindromesBelow g X) ≤ X / (Real.log X) ^ (1 / 10)` eventually as `X → ∞`. -/
theorem eventually_card_sumsOfTwoBasePalindromesBelow_le_one_tenth {g : ℕ} (hg : 2 ≤ g) :
    ∀ᶠ X : ℕ in atTop,
      (#(sumsOfTwoBasePalindromesBelow g X) : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ (1 / 10 : ℝ) :=
  eventually_card_sumsOfTwoBasePalindromesBelow_le_of_lt_quarter hg (by norm_num)

/-! ### Main Theorem Formulations, Zero-Inclusive Variant, and Natural Density Zero -/

/-- For every radix `2 ≤ g`, there exists a constant `c > 0` such that the number of integers
`n < X` expressible as a sum of two base-`g` palindromes is eventually at most
`X / (Real.log X) ^ c`. -/
theorem exists_pos_eventually_card_sumsOfTwoBasePalindromes_lt_le {g : ℕ} (hg : 2 ≤ g) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      (#((range X).filter (IsSumOfTwoBasePalindromes g)) : ℝ) ≤
        (X : ℝ) / (Real.log (X : ℝ)) ^ c := by
  refine ⟨1 / 10, by norm_num, ?_⟩
  simp_rw [← sumsOfTwoBasePalindromesBelow_def]
  exact eventually_card_sumsOfTwoBasePalindromesBelow_le_one_tenth hg

/-- Explicit threshold formulation: for every radix `2 ≤ g`, there exist `c > 0` and `2 ≤ X₀` such
that `#((range X).filter (IsSumOfTwoBasePalindromes g)) ≤ X / (Real.log X) ^ c` for all
`X ≥ X₀`. -/
theorem exists_pos_forall_ge_card_sumsOfTwoBasePalindromes_lt_le {g : ℕ} (hg : 2 ≤ g) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∀ X ≥ X₀,
      (#((range X).filter (IsSumOfTwoBasePalindromes g)) : ℝ) ≤
        (X : ℝ) / (Real.log (X : ℝ)) ^ c := by
  obtain ⟨X₁, hX₁⟩ :=
    eventually_atTop.mp (eventually_card_sumsOfTwoBasePalindromesBelow_le_one_tenth hg)
  refine ⟨1 / 10, by norm_num, max X₁ 3, by omega, fun X hX ↦ ?_⟩
  rw [← sumsOfTwoBasePalindromesBelow_def]
  exact hX₁ X ((le_max_left X₁ 3).trans hX)

private lemma mul_div_rpow_fifth_le_div_rpow_tenth {M X Y : ℝ} (hM : 0 < M) (hX : 1 ≤ X)
    (hXY_lo : X ≤ Y) (hXY_hi : Y ≤ 2 * X) (hlog : (2 * M) ^ (10 : ℝ) ≤ Real.log X) :
    M * (Y / (Real.log Y) ^ (1 / 5 : ℝ)) ≤ X / (Real.log X) ^ (1 / 10 : ℝ) := by
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) _) hlog
  have hlog_le : Real.log X ≤ Real.log Y := Real.log_le_log hX_pos hXY_lo
  have hrpow_mono : (Real.log X) ^ (1 / 5 : ℝ) ≤ (Real.log Y) ^ (1 / 5 : ℝ) :=
    Real.rpow_le_rpow hlogX_pos.le hlog_le (by norm_num)
  have h2M_le : 2 * M ≤ (Real.log X) ^ (1 / 10 : ℝ) := by
    refine le_rpow_of_rpow_inv_le (by positivity) (by norm_num) ?_
    simpa only [one_div_div, div_one] using hlog
  have hrpow_tenth_pos : 0 < (Real.log X) ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hlogX_pos _
  have hrpow_fifth_pos : 0 < (Real.log X) ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hlogX_pos _
  have hrpow_fifth : 2 * M * (Real.log X) ^ (1 / 10 : ℝ) ≤ (Real.log X) ^ (1 / 5 : ℝ) := by
    calc
      2 * M * (Real.log X) ^ (1 / 10 : ℝ)
          ≤ (Real.log X) ^ (1 / 10 : ℝ) * (Real.log X) ^ (1 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_right h2M_le hrpow_tenth_pos.le
      _ = (Real.log X) ^ (1 / 5 : ℝ) := by
        rw [← Real.rpow_add hlogX_pos]
        norm_num
  have hY_nonneg : 0 ≤ Y := hX_pos.le.trans hXY_lo
  calc
    M * (Y / (Real.log Y) ^ (1 / 5 : ℝ))
        ≤ M * ((2 * X) / (Real.log Y) ^ (1 / 5 : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hXY_hi (Real.rpow_nonneg (hlogX_pos.le.trans hlog_le) _)) hM.le
    _ ≤ M * ((2 * X) / (Real.log X) ^ (1 / 5 : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) hrpow_fifth_pos hrpow_mono) hM.le
    _ ≤ M * ((2 * X) / (2 * M * (Real.log X) ^ (1 / 10 : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hrpow_fifth) hM.le
    _ = X / (Real.log X) ^ (1 / 10 : ℝ) := by
      field_simp [hM.ne', hrpow_tenth_pos.ne']

/-- Real-threshold formulation: for every radix `2 ≤ g`, there exists `c > 0` such that the number
of natural numbers strictly below `X : ℝ` (`range ⌈X⌉₊`) expressible as a sum of two base-`g`
palindromes is eventually at most `X / (Real.log X) ^ c` as `X → ∞` in `ℝ`. -/
theorem exists_pos_eventually_real_card_sumsOfTwoBasePalindromes_lt_le {g : ℕ} (hg : 2 ≤ g) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop,
      (#((range ⌈X⌉₊).filter (IsSumOfTwoBasePalindromes g)) : ℝ) ≤
        X / (Real.log X) ^ c := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (eventually_card_sumsOfTwoBasePalindromesBelow_le_of_lt_quarter (c := 1 / 5) hg (by norm_num))
  set E : ℝ := (2 * (1 : ℝ)) ^ (10 : ℝ)
  refine ⟨1 / 10, by norm_num, eventually_atTop.mpr ⟨max (max (N₀ : ℝ) 1) (Real.exp E), ?_⟩⟩
  intro X hX
  have hX_N₀ : (N₀ : ℝ) ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hX1 : (1 : ℝ) ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hX_exp : Real.exp E ≤ X := (le_max_right _ _).trans hX
  have hlogX_ge : E ≤ Real.log X := by
    rw [← Real.log_exp E]
    exact Real.log_le_log (Real.exp_pos _) hX_exp
  set N : ℕ := ⌈X⌉₊
  have hX_le_N : X ≤ (N : ℝ) := Nat.le_ceil X
  have hN₀_le_N : N₀ ≤ N := by exact_mod_cast (hX_N₀.trans hX_le_N)
  have hN_le_2X : (N : ℝ) ≤ 2 * X := by
    have hlt := Nat.ceil_lt_add_one (zero_le_one.trans hX1)
    linarith
  rw [← sumsOfTwoBasePalindromesBelow_def]
  calc
    (#(sumsOfTwoBasePalindromesBelow g N) : ℝ)
        ≤ 1 * ((N : ℝ) / (Real.log (N : ℝ)) ^ (1 / 5 : ℝ)) := by
          rw [one_mul]
          exact hN₀ N hN₀_le_N
    _ ≤ X / (Real.log X) ^ (1 / 10 : ℝ) :=
          mul_div_rpow_fifth_le_div_rpow_tenth zero_lt_one hX1 hX_le_N hN_le_2X hlogX_ge

/-- Inclusive-interval formulation: for every radix `2 ≤ g`, there exists `c > 0` such that the
number of positive integers `1 ≤ n ≤ X` expressible as a sum of two base-`g` palindromes is
eventually at most `X / (Real.log X) ^ c`. -/
theorem exists_pos_eventually_card_sumsOfTwoBasePalindromes_le_le {g : ℕ} (hg : 2 ≤ g) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      (#((Icc 1 X).filter (IsSumOfTwoBasePalindromes g)) : ℝ) ≤
        (X : ℝ) / (Real.log (X : ℝ)) ^ c := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (eventually_card_sumsOfTwoBasePalindromesBelow_le_of_lt_quarter (c := 1 / 5) hg (by norm_num))
  set E : ℝ := (2 * (1 : ℝ)) ^ (10 : ℝ)
  refine ⟨1 / 10, by norm_num, eventually_atTop.mpr ⟨max (max N₀ 1) ⌈Real.exp E⌉₊, fun X hX ↦ ?_⟩⟩
  have hX_N₀ : N₀ ≤ X + 1 := (((le_max_left _ _).trans (le_max_left _ _)).trans hX).trans
    (Nat.le_succ X)
  have hX1 : 1 ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hX1_r : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hX_exp : Real.exp E ≤ (X : ℝ) :=
    (Nat.le_ceil E.exp).trans (by exact_mod_cast ((le_max_right _ _).trans hX))
  have hlogX_ge : E ≤ Real.log (X : ℝ) := by
    rw [← Real.log_exp E]
    exact Real.log_le_log (Real.exp_pos _) hX_exp
  have hsub : (Icc 1 X).filter (IsSumOfTwoBasePalindromes g) ⊆
      sumsOfTwoBasePalindromesBelow g (X + 1) := by
    intro s hs
    obtain ⟨hsIcc, hsPal⟩ := mem_filter.mp hs
    have hs_le : s ≤ X := (mem_Icc.mp hsIcc).2
    exact mem_sumsOfTwoBasePalindromesBelow.mpr ⟨by omega, hsPal⟩
  have hcard_le :
      (#((Icc 1 X).filter (IsSumOfTwoBasePalindromes g)) : ℝ) ≤
        (#(sumsOfTwoBasePalindromesBelow g (X + 1)) : ℝ) := by
    exact_mod_cast card_le_card hsub
  have hlo : (X : ℝ) ≤ ((X + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ X
  have hhi : ((X + 1 : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by
    push_cast
    linarith
  calc
    (#((Icc 1 X).filter (IsSumOfTwoBasePalindromes g)) : ℝ)
        ≤ 1 * ((#(sumsOfTwoBasePalindromesBelow g (X + 1)) : ℝ)) := by
          rw [one_mul]
          exact hcard_le
    _ ≤ 1 * (((X + 1 : ℕ) : ℝ) / (Real.log ((X + 1 : ℕ) : ℝ)) ^ (1 / 5 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hN₀ (X + 1) hX_N₀) zero_le_one
    _ ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ (1 / 10 : ℝ) :=
          mul_div_rpow_fifth_le_div_rpow_tenth zero_lt_one hX1_r hlo hhi hlogX_ge

/-- Zero-inclusive digit-palindrome corollary: for every radix `2 ≤ g`, there exists `c > 0` such
that `#((range X).filter (IsSumOfTwoPalindromeDigits g)) ≤ X / (Real.log X) ^ c` eventually as
`X → ∞`. -/
theorem exists_pos_eventually_card_sumsOfTwoPalindromeDigits_lt_le {g : ℕ} (hg : 2 ≤ g) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      (#((range X).filter (IsSumOfTwoPalindromeDigits g)) : ℝ) ≤
        (X : ℝ) / (Real.log (X : ℝ)) ^ c := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (eventually_card_sumsOfTwoBasePalindromesBelow_le_of_lt_quarter (c := 1 / 5) hg (by norm_num))
  set E : ℝ := (2 * (3 : ℝ)) ^ (10 : ℝ)
  refine ⟨1 / 10, by norm_num, eventually_atTop.mpr ⟨max (max N₀ 2) ⌈Real.exp E⌉₊, fun X hX ↦ ?_⟩⟩
  have hX_N₀ : N₀ ≤ X + 1 := (((le_max_left _ _).trans (le_max_left _ _)).trans hX).trans
    (Nat.le_succ X)
  have hX2 : 2 ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hX1_r : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX_exp : Real.exp E ≤ (X : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans hX))
  have hlogX_ge : E ≤ Real.log (X : ℝ) := by
    rw [← Real.log_exp E]
    exact Real.log_le_log (Real.exp_pos _) hX_exp
  have hpal_le : #(basePalindromesBelow g X) ≤ #(sumsOfTwoBasePalindromesBelow g (X + 1)) := by
    have h1_pal : IsBasePalindrome g 1 := isBasePalindrome_of_lt hg zero_lt_one (by omega)
    refine Finset.card_le_card_of_injOn (· + 1) (fun p hp ↦ ?_)
      (fun _ _ _ _ h ↦ Nat.add_right_cancel h)
    obtain ⟨hp_lt, hp_pal⟩ := mem_basePalindromesBelow.mp hp
    exact mem_sumsOfTwoBasePalindromesBelow.mpr
      ⟨Nat.succ_lt_succ hp_lt, isSumOfTwoBasePalindromes_iff.mpr ⟨p, 1, hp_pal, h1_pal, rfl⟩⟩
  have hpos_card : 1 ≤ #(sumsOfTwoBasePalindromesBelow g (X + 1)) :=
    Finset.card_pos.mpr ⟨2, mem_sumsOfTwoBasePalindromesBelow.mpr
      ⟨by omega, isSumOfTwoBasePalindromes_two hg⟩⟩
  have hmono_card :
      #(sumsOfTwoBasePalindromesBelow g X) ≤ #(sumsOfTwoBasePalindromesBelow g (X + 1)) :=
    card_sumsOfTwoBasePalindromesBelow_mono (Nat.le_succ X)
  have hdig_le :
      #((range X).filter (IsSumOfTwoPalindromeDigits g)) ≤
        3 * #(sumsOfTwoBasePalindromesBelow g (X + 1)) := by
    have hbase := card_filter_isSumOfTwoPalindromeDigits_le g X
    omega
  have hdig_r :
      (#((range X).filter (IsSumOfTwoPalindromeDigits g)) : ℝ) ≤
        3 * (#(sumsOfTwoBasePalindromesBelow g (X + 1)) : ℝ) := by
    exact_mod_cast hdig_le
  have hlo : (X : ℝ) ≤ ((X + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ X
  have hhi : ((X + 1 : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by
    push_cast
    linarith
  calc
    (#((range X).filter (IsSumOfTwoPalindromeDigits g)) : ℝ)
        ≤ 3 * (#(sumsOfTwoBasePalindromesBelow g (X + 1)) : ℝ) := hdig_r
    _ ≤ 3 * (((X + 1 : ℕ) : ℝ) / (Real.log ((X + 1 : ℕ) : ℝ)) ^ (1 / 5 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hN₀ (X + 1) hX_N₀) (by norm_num)
    _ ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ (1 / 10 : ℝ) :=
          mul_div_rpow_fifth_le_div_rpow_tenth (by norm_num) hX1_r hlo hhi hlogX_ge

/-- Natural density zero: for every radix `2 ≤ g`, the proportion
`#(sumsOfTwoBasePalindromesBelow g X) / X` tends to `0` as `X → ∞`. -/
theorem tendsto_density_sumsOfTwoBasePalindromes_zero {g : ℕ} (hg : 2 ≤ g) :
    Tendsto (fun X : ℕ ↦ (#(sumsOfTwoBasePalindromesBelow g X) : ℝ) / (X : ℝ))
      atTop (nhds 0) := by
  obtain ⟨X₀, hX₀⟩ :=
    eventually_atTop.mp (eventually_card_sumsOfTwoBasePalindromesBelow_le_one_tenth hg)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set E : ℝ := (2 / ε) ^ (10 : ℝ)
  refine ⟨max (max X₀ 3) ⌈Real.exp E⌉₊, fun X hX ↦ ?_⟩
  have hX_X₀ : X₀ ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hX3 : 3 ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hX_pos : 0 < (X : ℝ) := by positivity
  have hX_exp : Real.exp E ≤ (X : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans hX))
  have hlogX_ge : E ≤ Real.log (X : ℝ) := by
    rw [← Real.log_exp E]
    exact Real.log_le_log (Real.exp_pos _) hX_exp
  have hrpow_ge : 2 / ε ≤ (Real.log (X : ℝ)) ^ (1 / 10 : ℝ) := by
    refine le_rpow_of_rpow_inv_le (by positivity) (by norm_num) ?_
    simpa only [one_div_div, div_one] using hlogX_ge
  have hratio_le :
      (#(sumsOfTwoBasePalindromesBelow g X) : ℝ) / (X : ℝ) ≤
        1 / (Real.log (X : ℝ)) ^ (1 / 10 : ℝ) := by
    have hbound := div_le_div_of_nonneg_right (hX₀ X hX_X₀) hX_pos.le
    calc
      (#(sumsOfTwoBasePalindromesBelow g X) : ℝ) / (X : ℝ)
          ≤ ((X : ℝ) / (Real.log (X : ℝ)) ^ (1 / 10 : ℝ)) / (X : ℝ) := hbound
      _ = 1 / (Real.log (X : ℝ)) ^ (1 / 10 : ℝ) := by field_simp [hX_pos.ne']
  have hnonneg : 0 ≤ (#(sumsOfTwoBasePalindromesBelow g X) : ℝ) / (X : ℝ) := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  calc
    (#(sumsOfTwoBasePalindromesBelow g X) : ℝ) / (X : ℝ)
        ≤ 1 / (Real.log (X : ℝ)) ^ (1 / 10 : ℝ) := hratio_le
    _ ≤ 1 / (2 / ε) := div_le_div_of_nonneg_left zero_le_one (by positivity) hrpow_ge
    _ = ε / 2 := by field_simp [hε.ne']
    _ < ε := half_lt_self hε

/-! ### Intended-Domain Joint Witnesses -/

/-- Decimal (`g = 10`) intended-domain witness: `2 ≤ 10`, `143 = 121 + 22` belongs to
`sumsOfTwoBasePalindromesBelow 10 200`, `21` does not belong to
`sumsOfTwoBasePalindromesBelow 10 200`, and there exist `c > 0` and `3 ≤ X₀` such that
`0 < Real.log X` and `#(sumsOfTwoBasePalindromesBelow 10 X) ≤ X / (Real.log X) ^ c` for all
`X ≥ X₀`. -/
theorem decimal_sumsOfTwoBasePalindromes_witness :
    2 ≤ (10 : ℕ) ∧ 143 ∈ sumsOfTwoBasePalindromesBelow 10 200 ∧
      21 ∉ sumsOfTwoBasePalindromesBelow 10 200 ∧
      ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X ≥ X₀,
        0 < Real.log (X : ℝ) ∧
          (#(sumsOfTwoBasePalindromesBelow 10 X) : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ c := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · exact mem_sumsOfTwoBasePalindromesBelow.mpr ⟨by omega,
      isSumOfTwoBasePalindromes_iff.mpr
        ⟨121, 22, isBasePalindrome_iff.mpr ⟨by decide, by omega, by decide⟩,
          isBasePalindrome_iff.mpr ⟨by decide, by omega, by decide⟩, rfl⟩⟩
  · rw [mem_sumsOfTwoBasePalindromesBelow]
    decide
  · obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp
      (eventually_card_sumsOfTwoBasePalindromesBelow_le_one_tenth (g := 10) (by decide))
    refine ⟨1 / 10, by norm_num, max X₁ 3, le_max_right X₁ 3, fun X hX ↦ ?_⟩
    have hX3 : 3 ≤ X := (le_max_right X₁ 3).trans hX
    exact ⟨Real.log_pos (by exact_mod_cast (by omega : 1 < X)),
      hX₁ X ((le_max_left X₁ 3).trans hX)⟩

/-- Binary (`g = 2`) intended-domain witness: `2 ≤ 2`, `26 = 21 + 5` belongs to
`sumsOfTwoBasePalindromesBelow 2 200`, `11` does not belong to
`sumsOfTwoBasePalindromesBelow 2 200`, and there exist `c > 0` and `3 ≤ X₀` such that
`0 < Real.log X` and `#(sumsOfTwoBasePalindromesBelow 2 X) ≤ X / (Real.log X) ^ c` for all
`X ≥ X₀`. -/
theorem binary_sumsOfTwoBasePalindromes_witness :
    2 ≤ (2 : ℕ) ∧ 26 ∈ sumsOfTwoBasePalindromesBelow 2 200 ∧
      11 ∉ sumsOfTwoBasePalindromesBelow 2 200 ∧
      ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X ≥ X₀,
        0 < Real.log (X : ℝ) ∧
          (#(sumsOfTwoBasePalindromesBelow 2 X) : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ c := by
  refine ⟨le_rfl, ?_, ?_, ?_⟩
  · exact mem_sumsOfTwoBasePalindromesBelow.mpr ⟨by omega,
      isSumOfTwoBasePalindromes_iff.mpr
        ⟨21, 5, isBasePalindrome_iff.mpr ⟨by decide, by omega, by decide⟩,
          isBasePalindrome_iff.mpr ⟨by decide, by omega, by decide⟩, rfl⟩⟩
  · rw [mem_sumsOfTwoBasePalindromesBelow]
    decide
  · obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp
      (eventually_card_sumsOfTwoBasePalindromesBelow_le_one_tenth (g := 2) le_rfl)
    refine ⟨1 / 10, by norm_num, max X₁ 3, le_max_right X₁ 3, fun X hX ↦ ?_⟩
    have hX3 : 3 ≤ X := (le_max_right X₁ 3).trans hX
    exact ⟨Real.log_pos (by exact_mod_cast (by omega : 1 < X)),
      hX₁ X ((le_max_left X₁ 3).trans hX)⟩

end Papers.arxiv_2402_10808
end
