module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrzej Dudek, Jarosław Grytczuk, Andrzej Ruciński, "Largest bipartite sub-matchings of a random
ordered matching or a problem with socks", arXiv:2402.02223v1, https://arxiv.org/abs/2402.02223.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2402_02223.Expectation

/-!
# Ratio Bounds and Optimal Prefix Bounds for Expected Sockuence

Upper and lower ratio bounds on the expected `k`-th sockuence entry `E[X_k^{(r)}]`, the
Bernoulli-inequality maximum of `x - x^r / (r * n)^(r - 1)`, the global upper bound on
`E[X_k^{(r)}]`, and the near-optimal prefix `optimalPrefix r n = ⌈r^((r - 2) / (r - 1)) * n⌉`
for Andrzej Dudek, Jarosław Grytczuk, and Andrzej Ruciński, *Largest bipartite sub-matchings of a
random ordered matching or a problem with socks* (`arXiv:2402.02223v1`,
`main.tex`).

## Main declarations

- `Papers.arxiv_2402_02223.OrderedMatching.integral_sockuence_ge`,
  `Papers.arxiv_2402_02223.OrderedMatching.integral_sockuence_le`: lower and upper ratio
  bounds on `E[X_k^{(r)}]`.
- `Papers.arxiv_2402_02223.OrderedMatching.sub_div_pow_le_rpow_max`,
  `Papers.arxiv_2402_02223.OrderedMatching.integral_sockuence_le_max_add`: algebraic maximum
  of `x - x^r / (r * n)^(r - 1)` via Bernoulli's inequality and the global upper bound on
  `E[X_k^{(r)}]`.
- `Papers.arxiv_2402_02223.OrderedMatching.optimalPrefix`,
  `Papers.arxiv_2402_02223.OrderedMatching.optimalPrefix_def`,
  `Papers.arxiv_2402_02223.OrderedMatching.one_le_optimalPrefix`,
  `Papers.arxiv_2402_02223.OrderedMatching.optimalPrefix_le_mul`,
  `Papers.arxiv_2402_02223.OrderedMatching.integral_sockuence_optimalPrefix_ge`: optimal
  prefix `k₀` and its lower bound.

## Source correspondence

- `main.tex`:
  - Section 2 (`\eqref{bounds}`, `\eqref{boundX}`, and the optimal prefix `k_0` lower bound in
    the proof of `thm2:general`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_02223

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Nat

namespace OrderedMatching

/-! ### 1. Ratio Bounds and Optimal Prefix Bounds -/

section PrefixBounds

private lemma choose_ratio_eq_prod {r n k : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) (hk1 : 1 ≤ k) :
    ((k - 1).choose (r - 1) : ℝ) / ((r * n - 1).choose (r - 1) : ℝ) =
      ∏ j ∈ Finset.range (r - 1), (((k : ℝ) - 1 - (j : ℝ)) / ((r * n : ℝ) - 1 - (j : ℝ))) := by
  have hden_pos : ∀ j ∈ Finset.range (r - 1), (0 : ℝ) < (r * n : ℝ) - 1 - (j : ℝ) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hj_le : j + 1 < r * n := by
      have hrn : r ≤ r * n := Nat.le_mul_of_pos_right r hn
      omega
    have hjR : ((j + 1 : ℕ) : ℝ) < ((r * n : ℕ) : ℝ) := by exact_mod_cast hj_le
    push_cast at hjR ⊢
    linarith
  have hden_eq : ∏ j ∈ Finset.range (r - 1), ((r * n : ℝ) - 1 - (j : ℝ)) =
      ((r - 1)! : ℝ) * ((r * n - 1).choose (r - 1) : ℝ) := by
    have hrn_le : r - 1 ≤ r * n - 1 := Nat.sub_le_sub_right (Nat.le_mul_of_pos_right r hn) 1
    have hdesc : ∏ j ∈ Finset.range (r - 1), ((r * n : ℝ) - 1 - (j : ℝ)) =
        (((r * n - 1).descFactorial (r - 1) : ℕ) : ℝ) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hj_le : j ≤ r * n - 1 := hj.le.trans hrn_le
      have hrn1 : 1 ≤ r * n := Nat.mul_pos hr hn
      rw [Nat.cast_sub hj_le, Nat.cast_sub hrn1, Nat.cast_one]
      push_cast
      ring
    rw [hdesc, Nat.descFactorial_eq_factorial_mul_choose (r * n - 1) (r - 1), Nat.cast_mul]
  have hnum_eq : ∏ j ∈ Finset.range (r - 1), ((k : ℝ) - 1 - (j : ℝ)) =
      ((r - 1)! : ℝ) * ((k - 1).choose (r - 1) : ℝ) := by
    rcases lt_or_ge (k - 1) (r - 1) with hlt | hle
    · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
      refine Finset.prod_eq_zero (Finset.mem_range.mpr hlt) ?_
      rw [Nat.cast_sub hk1, Nat.cast_one]
      ring
    · have hdesc : ∏ j ∈ Finset.range (r - 1), ((k : ℝ) - 1 - (j : ℝ)) =
          (((k - 1).descFactorial (r - 1) : ℕ) : ℝ) := by
        rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have hj_le : j ≤ k - 1 := hj.le.trans hle
        rw [Nat.cast_sub hj_le, Nat.cast_sub hk1, Nat.cast_one]
      rw [hdesc, Nat.descFactorial_eq_factorial_mul_choose (k - 1) (r - 1), Nat.cast_mul]
  rw [Finset.prod_div_distrib, hnum_eq, hden_eq]
  have hfac_ne : ((r - 1)! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (r - 1)
  rw [mul_div_mul_left _ _ hfac_ne]

/-- Lower bound on the expected `k`-th sockuence entry (`1 ≤ r`, `1 ≤ n`, `k ≤ r * n`):
`k * (1 - (k / (r * n)) ^ (r - 1)) ≤ E[X_k^{(r)}]`. -/
theorem integral_sockuence_ge {r n k : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) (hk : k ≤ r * n) :
    (k : ℝ) * (1 - ((k : ℝ) / (r * n : ℝ)) ^ (r - 1)) ≤
      ∫ M, (M.sockuence k : ℝ) ∂uniformMeasure r n := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp [sockuence_zero]
  rw [integral_sockuence_eq_mul_one_sub hr hn hk1 hk]
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ 1) (Nat.cast_nonneg k)
  rcases lt_or_ge k r with hkr | hkr
  · have hch0 : (k - 1).choose (r - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hch0, Nat.cast_zero, zero_div]
    exact pow_nonneg (div_nonneg (Nat.cast_nonneg k) (by positivity)) _
  · rw [choose_ratio_eq_prod hr hn hk1]
    have hpow : ((k : ℝ) / (r * n : ℝ)) ^ (r - 1) =
        ∏ _j ∈ Finset.range (r - 1), ((k : ℝ) / (r * n : ℝ)) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpow]
    refine Finset.prod_le_prod₀ (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · rw [Finset.mem_range] at hj
      have h1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ k)
      have h2 : (j : ℝ) + 1 < (r * n : ℝ) := by
        have hrn : r ≤ r * n := Nat.le_mul_of_pos_right r hn
        exact_mod_cast (by omega : j + 1 < r * n)
      exact div_nonneg (by linarith) (by linarith)
    · rw [Finset.mem_range] at hj
      have hrn_pos : (0 : ℝ) < (r * n : ℝ) := by
        exact_mod_cast Nat.mul_pos hr hn
      have hden_pos : (0 : ℝ) < (r * n : ℝ) - 1 - (j : ℝ) := by
        have hrn : r ≤ r * n := Nat.le_mul_of_pos_right r hn
        have hlt : (j : ℝ) + 1 < (r * n : ℝ) := by exact_mod_cast (by omega : j + 1 < r * n)
        linarith
      have hkn : (k : ℝ) ≤ (r * n : ℝ) := by exact_mod_cast hk
      rw [div_le_div_iff₀ hden_pos hrn_pos]
      nlinarith [Nat.cast_nonneg (α := ℝ) j]

/-- Upper bound on the expected `k`-th sockuence entry (`2 ≤ r`, `2 ≤ n`, `r ≤ k ≤ r * n`):
`E[X_k^{(r)}] ≤ k * (1 - ((k - r) / (r * n - r)) ^ (r - 1))`. -/
theorem integral_sockuence_le {r n k : ℕ} (hr : 2 ≤ r) (hn : 2 ≤ n)
    (hkr : r ≤ k) (hk : k ≤ r * n) :
    ∫ M, (M.sockuence k : ℝ) ∂uniformMeasure r n ≤
      (k : ℝ) * (1 - (((k : ℝ) - r) / ((r * n : ℝ) - r)) ^ (r - 1)) := by
  have hk1 : 1 ≤ k := by omega
  rw [integral_sockuence_eq_mul_one_sub (by omega) (by omega) hk1 hk]
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ 1) (Nat.cast_nonneg k)
  rw [choose_ratio_eq_prod (by omega) (by omega) hk1]
  have hpow : (((k : ℝ) - r) / ((r * n : ℝ) - r)) ^ (r - 1) =
      ∏ _j ∈ Finset.range (r - 1), (((k : ℝ) - r) / ((r * n : ℝ) - r)) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hpow]
  have hbr_pos : (0 : ℝ) < (r * n : ℝ) - r := by
    have hrn : r < r * n := by nlinarith
    have hcast : (0 : ℝ) < ((r * n - r : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hrn)
    rwa [Nat.cast_sub hrn.le, Nat.cast_mul] at hcast
  have har_nonneg : (0 : ℝ) ≤ (k : ℝ) - r := by
    have : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkr
    linarith
  refine Finset.prod_le_prod₀ (fun _ _ ↦ div_nonneg har_nonneg hbr_pos.le) (fun j hj ↦ ?_)
  rw [Finset.mem_range] at hj
  have hjr : (j : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ r)
  have hden_pos : (0 : ℝ) < (r * n : ℝ) - 1 - (j : ℝ) := by linarith
  have hkn : (k : ℝ) ≤ (r * n : ℝ) := by exact_mod_cast hk
  rw [div_le_div_iff₀ hbr_pos hden_pos]
  nlinarith

private lemma rpow_inv_sub_one_pow {r : ℕ} (hr : 2 ≤ r) :
    ((r : ℝ) ^ ((1 : ℝ) / ((r : ℝ) - 1))) ^ (r - 1) = (r : ℝ) := by
  have hrR_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hrR_gt : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hrR_pos.le]
  have hm : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hr1_ne : (r : ℝ) - 1 ≠ 0 := by linarith
  rw [hm, one_div_mul_cancel hr1_ne, Real.rpow_one]

/-- Algebraic maximum via Bernoulli's inequality: for `2 ≤ r`, `1 ≤ n`, and `0 ≤ x`,
`x - x ^ r / (r * n) ^ (r - 1) ≤ (r - 1) * n / r ^ (1 / (r - 1))`. -/
theorem sub_div_pow_le_rpow_max {r n : ℕ} {x : ℝ} (hr : 2 ≤ r) (hn : 1 ≤ n) (hx : 0 ≤ x) :
    x - x ^ r / ((r * n : ℝ) ^ (r - 1)) ≤
      ((r - 1 : ℝ) * (n : ℝ)) / (r : ℝ) ^ ((1 : ℝ) / ((r : ℝ) - 1)) := by
  have hrR_gt : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
  have hrR_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let q : ℝ := (r : ℝ) ^ ((1 : ℝ) / ((r : ℝ) - 1))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos hrR_pos _
  have hq_pow : q ^ (r - 1) = (r : ℝ) := rpow_inv_sub_one_pow hr
  let x₀ : ℝ := ((r : ℝ) * (n : ℝ)) / q
  have hx₀_pos : 0 < x₀ := div_pos (mul_pos hrR_pos hnR_pos) hq_pos
  have hx₀_pow : (r * n : ℝ) ^ (r - 1) = (r : ℝ) * x₀ ^ (r - 1) := by
    have hx₀_mul : x₀ ^ (r - 1) = (r * n : ℝ) ^ (r - 1) / q ^ (r - 1) := by
      dsimp [x₀]
      rw [div_pow]
    rw [hx₀_mul, hq_pow]
    field_simp [hrR_pos.ne']
  let t : ℝ := x / x₀
  have hbern : (r : ℝ) * t - t ^ r ≤ (r : ℝ) - 1 := by
    have h := one_add_mul_sub_le_pow (by linarith [div_nonneg hx hx₀_pos.le] : (-1 : ℝ) ≤ t) r
    linarith
  have hx_eq : x = x₀ * t := (mul_div_cancel₀ x hx₀_pos.ne').symm
  have hrpow : x ^ r / ((r * n : ℝ) ^ (r - 1)) = x₀ * t ^ r / (r : ℝ) := by
    have hpow_r : x ^ r = (x₀ * x₀ ^ (r - 1)) * t ^ r := by
      calc x ^ r = (x₀ * t) ^ r := by rw [hx_eq]
        _ = x₀ ^ r * t ^ r := mul_pow x₀ t r
        _ = x₀ ^ (1 + (r - 1)) * t ^ r := by rw [Nat.add_sub_cancel' (by omega : 1 ≤ r)]
        _ = (x₀ * x₀ ^ (r - 1)) * t ^ r := by rw [pow_add, pow_one]
    rw [hpow_r, hx₀_pow]
    have hx₀_pow_ne : x₀ ^ (r - 1) ≠ 0 := (pow_pos hx₀_pos _).ne'
    field_simp [hrR_pos.ne', hx₀_pow_ne]
  have hdiff : x - x ^ r / ((r * n : ℝ) ^ (r - 1)) = (x₀ / (r : ℝ)) * ((r : ℝ) * t - t ^ r) := by
    nth_rw 1 [hx_eq]
    rw [hrpow]
    field_simp [hrR_pos.ne']
  have hmax : (x₀ / (r : ℝ)) * ((r - 1 : ℝ)) =
      ((r - 1 : ℝ) * (n : ℝ)) / q := by
    dsimp [x₀]
    field_simp [hrR_pos.ne', hq_pos.ne']
  calc x - x ^ r / ((r * n : ℝ) ^ (r - 1))
      = (x₀ / (r : ℝ)) * ((r : ℝ) * t - t ^ r) := hdiff
    _ ≤ (x₀ / (r : ℝ)) * ((r : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hbern (div_nonneg hx₀_pos.le hrR_pos.le)
    _ = ((r - 1 : ℝ) * (n : ℝ)) / q := hmax

/-- Global upper bound on `E[X_k^{(r)}]` (`2 ≤ r`, `2 ≤ n`, `k ≤ r * n`):
`E[X_k^{(r)}] ≤ (r - 1) * n / r ^ (1 / (r - 1)) + r`. -/
theorem integral_sockuence_le_max_add {r n k : ℕ} (hr : 2 ≤ r) (hn : 2 ≤ n) (hk : k ≤ r * n) :
    ∫ M, (M.sockuence k : ℝ) ∂uniformMeasure r n ≤
      ((r - 1 : ℝ) * (n : ℝ)) / (r : ℝ) ^ ((1 : ℝ) / ((r : ℝ) - 1)) + (r : ℝ) := by
  have hr_gt1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
  have hmax_nonneg : 0 ≤ ((r - 1 : ℝ) * (n : ℝ)) / (r : ℝ) ^ ((1 : ℝ) / ((r : ℝ) - 1)) :=
    div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg n))
      (Real.rpow_pos_of_pos (by linarith) _).le
  rcases lt_or_ge k r with hkr | hkr
  · have hle_k : ∫ M, (M.sockuence k : ℝ) ∂uniformMeasure r n ≤ (k : ℝ) := by
      rw [integral_uniformMeasure, smul_eq_mul]
      have hcard_pos : (0 : ℝ) < (Fintype.card (OrderedMatching r n) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      have hsum_le : ∑ M : OrderedMatching r n, (M.sockuence k : ℝ) ≤
          ∑ _M : OrderedMatching r n, (k : ℝ) := by
        refine Finset.sum_le_sum fun M _ ↦ ?_
        exact_mod_cast (M.sockuence_le_min (by omega) k).trans (min_le_left _ _)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_le
      calc (Fintype.card (OrderedMatching r n) : ℝ)⁻¹ *
            ∑ M : OrderedMatching r n, (M.sockuence k : ℝ)
          ≤ (Fintype.card (OrderedMatching r n) : ℝ)⁻¹ *
              ((Fintype.card (OrderedMatching r n) : ℝ) * (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_pos.le)
        _ = (k : ℝ) := inv_mul_cancel_left₀ hcard_pos.ne' _
    have hk_le_r : (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast hkr.le
    linarith
  · have hbound := integral_sockuence_le hr hn hkr hk
    let x : ℝ := (k : ℝ) - (r : ℝ)
    have hx : 0 ≤ x := by
      have : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkr
      dsimp [x]; linarith
    have hbr_pos : (0 : ℝ) < (r * n : ℝ) - (r : ℝ) := by
      have : (r : ℝ) < (r * n : ℝ) := by
        exact_mod_cast (by nlinarith : r < r * n)
      linarith
    have hbr_le : (r * n : ℝ) - (r : ℝ) ≤ (r * n : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) r]
    have hpow_le : (x / ((r * n : ℝ) - (r : ℝ))) ^ (r - 1) ≥ 0 :=
      pow_nonneg (div_nonneg hx hbr_pos.le) _
    have hden_pow_le : ((r * n : ℝ) - (r : ℝ)) ^ (r - 1) ≤ (r * n : ℝ) ^ (r - 1) :=
      pow_le_pow_left₀ hbr_pos.le hbr_le (r - 1)
    have hden_pow_pos : 0 < ((r * n : ℝ) - (r : ℝ)) ^ (r - 1) := pow_pos hbr_pos _
    have hdiv_le : x ^ r / ((r * n : ℝ) ^ (r - 1)) ≤
        x ^ r / (((r * n : ℝ) - (r : ℝ)) ^ (r - 1)) :=
      div_le_div_of_nonneg_left (pow_nonneg hx r) hden_pow_pos hden_pow_le
    have hsplit : (k : ℝ) * (1 - (((k : ℝ) - r) / ((r * n : ℝ) - r)) ^ (r - 1)) =
        (x - x ^ r / (((r * n : ℝ) - (r : ℝ)) ^ (r - 1))) +
          (r : ℝ) * (1 - (x / ((r * n : ℝ) - (r : ℝ))) ^ (r - 1)) := by
      have hpow_r : x ^ r = x * x ^ (r - 1) := by
        calc x ^ r = x ^ (1 + (r - 1)) := by rw [Nat.add_sub_cancel' (by omega : 1 ≤ r)]
          _ = x * x ^ (r - 1) := by rw [pow_add, pow_one]
      have hk_eq : (k : ℝ) = x + (r : ℝ) := by dsimp [x]; ring
      rw [hk_eq, hpow_r]
      simp only [div_pow]
      dsimp [x]
      field_simp [hbr_pos.ne']
      ring
    have hpart1 : x - x ^ r / (((r * n : ℝ) - (r : ℝ)) ^ (r - 1)) ≤
        ((r - 1 : ℝ) * (n : ℝ)) / (r : ℝ) ^ ((1 : ℝ) / ((r : ℝ) - 1)) := by
      have h1 : x - x ^ r / (((r * n : ℝ) - (r : ℝ)) ^ (r - 1)) ≤
          x - x ^ r / ((r * n : ℝ) ^ (r - 1)) := sub_le_sub_left hdiv_le x
      exact h1.trans (sub_div_pow_le_rpow_max hr (by omega) hx)
    have hpart2 : (r : ℝ) * (1 - (x / ((r * n : ℝ) - (r : ℝ))) ^ (r - 1)) ≤ (r : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) r]
    linarith

/-- Optimal prefix index `k₀ = ⌈r ^ ((r - 2) / (r - 1)) * n⌉` for the expected sockuence. -/
@[expose] noncomputable def optimalPrefix (r n : ℕ) : ℕ :=
  Nat.ceil ((r : ℝ) ^ (((r : ℝ) - 2) / ((r : ℝ) - 1)) * (n : ℝ))

/-- Definitional unfolding of `optimalPrefix`. -/
lemma optimalPrefix_def (r n : ℕ) :
    optimalPrefix r n = Nat.ceil ((r : ℝ) ^ (((r : ℝ) - 2) / ((r : ℝ) - 1)) * (n : ℝ)) :=
  rfl

/-- For `2 ≤ r` and `1 ≤ n`, `1 ≤ optimalPrefix r n`. -/
theorem one_le_optimalPrefix {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) : 1 ≤ optimalPrefix r n := by
  rw [optimalPrefix_def]
  have hrR_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  exact Nat.ceil_pos.mpr (mul_pos (Real.rpow_pos_of_pos hrR_pos _) hnR_pos)

/-- For `2 ≤ r` and `1 ≤ n`, `optimalPrefix r n ≤ r * n`. -/
theorem optimalPrefix_le_mul {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) :
    optimalPrefix r n ≤ r * n := by
  rw [optimalPrefix_def, Nat.ceil_le]
  have hrR_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hrR_gt1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hexp_le : (((r : ℝ) - 2) / ((r : ℝ) - 1)) ≤ 1 := by
    have hpos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
    rw [div_le_one hpos]
    linarith
  have hrpow_le : (r : ℝ) ^ (((r : ℝ) - 2) / ((r : ℝ) - 1)) ≤ (r : ℝ) := by
    calc (r : ℝ) ^ (((r : ℝ) - 2) / ((r : ℝ) - 1))
        ≤ (r : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hrR_ge1 hexp_le
      _ = (r : ℝ) := Real.rpow_one _
  calc (r : ℝ) ^ (((r : ℝ) - 2) / ((r : ℝ) - 1)) * (n : ℝ)
      ≤ (r : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hrpow_le hnR_pos.le
    _ = ((r * n : ℕ) : ℝ) := by push_cast; rfl

/-- Near-optimality lower bound at `k₀ = optimalPrefix r n` (`2 ≤ r`, `1 ≤ n`):
`(r - 1) * n / r ^ (1 / (r - 1)) - r ≤ E[X_{k₀}^{(r)}]`. -/
theorem integral_sockuence_optimalPrefix_ge {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) :
    ((r - 1 : ℝ) * (n : ℝ)) / (r : ℝ) ^ ((1 : ℝ) / ((r : ℝ) - 1)) - (r : ℝ) ≤
      ∫ M, (M.sockuence (optimalPrefix r n) : ℝ) ∂uniformMeasure r n := by
  let x₀ : ℝ := (r : ℝ) ^ (((r : ℝ) - 2) / ((r : ℝ) - 1)) * (n : ℝ)
  let k₀ : ℕ := optimalPrefix r n
  have hrR_gt : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
  have hrR_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hr1_ne : (r : ℝ) - 1 ≠ 0 := by linarith
  have hx₀_pos : 0 < x₀ := mul_pos (Real.rpow_pos_of_pos hrR_pos _) hnR_pos
  have hk₀_le_mul : k₀ ≤ r * n := optimalPrefix_le_mul hr hn
  have hx₀_le_k₀ : x₀ ≤ (k₀ : ℝ) := by
    dsimp [k₀, x₀]
    rw [optimalPrefix_def]
    exact Nat.le_ceil _
  have hk₀_lt_add : (k₀ : ℝ) < x₀ + 1 := by
    dsimp [k₀, x₀]
    rw [optimalPrefix_def]
    exact Nat.ceil_lt_add_one hx₀_pos.le
  have hk₀_le_rnR : (k₀ : ℝ) ≤ (r * n : ℝ) := by exact_mod_cast hk₀_le_mul
  have hrn_pos : (0 : ℝ) < (r * n : ℝ) := by exact_mod_cast Nat.mul_pos (by omega) hn
  have hden_pos : (0 : ℝ) < (r * n : ℝ) ^ (r - 1) := pow_pos hrn_pos _
  have hpow_diff : (k₀ : ℝ) ^ r - x₀ ^ r ≤ (r : ℝ) * (r * n : ℝ) ^ (r - 1) := by
    have hgeom : ((k₀ : ℝ) - x₀) * ∑ i ∈ Finset.range r, (k₀ : ℝ) ^ i * x₀ ^ (r - 1 - i) =
        (k₀ : ℝ) ^ r - x₀ ^ r := by
      have h := geom_sum₂_mul (k₀ : ℝ) x₀ r
      rw [mul_comm] at h
      convert h using 2
    have hsum_le : ∑ i ∈ Finset.range r, (k₀ : ℝ) ^ i * x₀ ^ (r - 1 - i) ≤
        (r : ℝ) * (r * n : ℝ) ^ (r - 1) := by
      have hterm : ∀ i ∈ Finset.range r,
          (k₀ : ℝ) ^ i * x₀ ^ (r - 1 - i) ≤ (r * n : ℝ) ^ (r - 1) := by
        intro i hi
        rw [Finset.mem_range] at hi
        have h1 : (k₀ : ℝ) ^ i * x₀ ^ (r - 1 - i) ≤ (k₀ : ℝ) ^ i * (k₀ : ℝ) ^ (r - 1 - i) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx₀_pos.le hx₀_le_k₀ _)
            (pow_nonneg (Nat.cast_nonneg k₀) i)
        have h2 : (k₀ : ℝ) ^ i * (k₀ : ℝ) ^ (r - 1 - i) = (k₀ : ℝ) ^ (r - 1) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        have h3 : (k₀ : ℝ) ^ (r - 1) ≤ (r * n : ℝ) ^ (r - 1) :=
          pow_le_pow_left₀ (Nat.cast_nonneg k₀) hk₀_le_rnR (r - 1)
        exact (h1.trans_eq h2).trans h3
      calc ∑ i ∈ Finset.range r, (k₀ : ℝ) ^ i * x₀ ^ (r - 1 - i)
          ≤ ∑ _i ∈ Finset.range r, (r * n : ℝ) ^ (r - 1) := Finset.sum_le_sum hterm
        _ = (r : ℝ) * (r * n : ℝ) ^ (r - 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← hgeom]
    have hdiff_lt : (k₀ : ℝ) - x₀ ≤ 1 := by linarith
    calc ((k₀ : ℝ) - x₀) * ∑ i ∈ Finset.range r, (k₀ : ℝ) ^ i * x₀ ^ (r - 1 - i)
        ≤ 1 * ((r : ℝ) * (r * n : ℝ) ^ (r - 1)) :=
          mul_le_mul hdiff_lt hsum_le (Finset.sum_nonneg fun i _ ↦
            mul_nonneg (pow_nonneg (Nat.cast_nonneg k₀) i) (pow_nonneg hx₀_pos.le _)) zero_le_one
      _ = (r : ℝ) * (r * n : ℝ) ^ (r - 1) := one_mul _
  have hdiv_diff : ((k₀ : ℝ) ^ r - x₀ ^ r) / (r * n : ℝ) ^ (r - 1) ≤ (r : ℝ) := by
    rw [div_le_iff₀ hden_pos]
    exact hpow_diff
  have hx₀_alt : x₀ = ((r : ℝ) * (n : ℝ)) / (r : ℝ) ^ ((1 : ℝ) / ((r : ℝ) - 1)) := by
    dsimp [x₀]
    have hexp : (((r : ℝ) - 2) / ((r : ℝ) - 1)) = 1 - (1 : ℝ) / ((r : ℝ) - 1) := by
      field_simp [hr1_ne]
      ring
    rw [hexp, Real.rpow_sub hrR_pos, Real.rpow_one]
    ring
  have hx₀_val : x₀ - x₀ ^ r / (r * n : ℝ) ^ (r - 1) =
      ((r - 1 : ℝ) * (n : ℝ)) / (r : ℝ) ^ ((1 : ℝ) / ((r : ℝ) - 1)) := by
    let q : ℝ := (r : ℝ) ^ ((1 : ℝ) / ((r : ℝ) - 1))
    have hq_pow : q ^ (r - 1) = (r : ℝ) := rpow_inv_sub_one_pow hr
    have hx₀_pow : x₀ ^ r / (r * n : ℝ) ^ (r - 1) = x₀ / (r : ℝ) := by
      have hpow_r : x₀ ^ r = x₀ * x₀ ^ (r - 1) := by
        calc x₀ ^ r = x₀ ^ (1 + (r - 1)) := by rw [Nat.add_sub_cancel' (by omega : 1 ≤ r)]
          _ = x₀ * x₀ ^ (r - 1) := by rw [pow_add, pow_one]
      have hx₀_q : x₀ = (r * n : ℝ) / q := by rw [hx₀_alt]
      rw [hpow_r, hx₀_q, div_pow, hq_pow]
      have hrn_pow_ne : (r * n : ℝ) ^ (r - 1) ≠ 0 := (pow_pos hrn_pos _).ne'
      field_simp [hrR_pos.ne', hrn_pow_ne]
    rw [hx₀_pow, hx₀_alt]
    field_simp [hrR_pos.ne']
  have hge := integral_sockuence_ge (by omega : 1 ≤ r) hn hk₀_le_mul
  have hge_rewrite : (k₀ : ℝ) * (1 - ((k₀ : ℝ) / (r * n : ℝ)) ^ (r - 1)) =
      (k₀ : ℝ) - (k₀ : ℝ) ^ r / (r * n : ℝ) ^ (r - 1) := by
    have hk₀_pow : (k₀ : ℝ) ^ r = (k₀ : ℝ) * (k₀ : ℝ) ^ (r - 1) := by
      calc (k₀ : ℝ) ^ r = (k₀ : ℝ) ^ (1 + (r - 1)) := by
            rw [Nat.add_sub_cancel' (by omega : 1 ≤ r)]
        _ = (k₀ : ℝ) * (k₀ : ℝ) ^ (r - 1) := by rw [pow_add, pow_one]
    rw [div_pow, mul_sub, mul_one, ← mul_div_assoc, hk₀_pow]
  calc ((r - 1 : ℝ) * (n : ℝ)) / (r : ℝ) ^ ((1 : ℝ) / ((r : ℝ) - 1)) - (r : ℝ)
      = (x₀ - x₀ ^ r / (r * n : ℝ) ^ (r - 1)) - (r : ℝ) := by rw [hx₀_val]
    _ ≤ (k₀ : ℝ) - x₀ ^ r / (r * n : ℝ) ^ (r - 1) -
          ((k₀ : ℝ) ^ r - x₀ ^ r) / (r * n : ℝ) ^ (r - 1) := by linarith
    _ = (k₀ : ℝ) - (k₀ : ℝ) ^ r / (r * n : ℝ) ^ (r - 1) := by ring
    _ = (k₀ : ℝ) * (1 - ((k₀ : ℝ) / (r * n : ℝ)) ^ (r - 1)) := hge_rewrite.symm
    _ ≤ ∫ M, (M.sockuence k₀ : ℝ) ∂uniformMeasure r n := hge

end PrefixBounds

end OrderedMatching

end Papers.arxiv_2402_02223
