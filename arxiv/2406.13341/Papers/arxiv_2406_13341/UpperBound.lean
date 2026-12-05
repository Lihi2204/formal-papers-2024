module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihyun Kang, Michael Missethan, Dominik
   Schmid, "Bootstrap Percolation on the High-Dimensional Hamming Graph", arXiv:2406.13341,
   https://arxiv.org/abs/2406.13341v1, DOI: https://doi.org/10.1137/24m1670937. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_13341.UpperOverlapBound
public import Papers.arxiv_2406_13341.ProcessAndProb

/-!
# The Upper Threshold for Bootstrap Percolation on the Hamming Graph

Formalizes Section 5 and the upper-bound part of Section 6 of Kang, Missethan, and Schmid
(*Bootstrap percolation on the high-dimensional Hamming graph*, `arXiv:2406.13341v1`):

- `expecRatioLower`, `lem_expec_to_inf_uniform`, `tendsto_expecRatioLower`, and `lem_expec_to_inf`
  (`\label{lem:expec_to_inf}`, `eq:expec_to_inf`)
- `prob_seqSpanNum_ge_one_ge` and `cor_Xl_not_0`
- `exists_internallySpanned_proj_of_one_le_seqSpanNum`, `prob_exists_internallySpanned_proj_ge`,
  and `cor_spanningprojection`
- `prob_odd_forall_proj_exists_infected_outside_ge` and `lem_odd_case_distinction`
- `errUpper`, `percolatesProb_ge_of_pUpper`, `thm_main_threshold_upper_uniform`, and
  `thm_main_threshold_upper` (`\label{thm:main:threshold}` (b))
-/

public section

namespace Papers.arxiv_2406_13341

open Finset Filter Function MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped BigOperators Topology

section ExpectationLowerBound

/-- Explicit calculus-free lower bound on
`𝔼[X_i] / (8 ^ (i + 1) * n ^ 4)` uniform over `i ≤ lCrit n`, `2 ≤ k`, and `p ≥ pUpper n k`. -/
noncomputable def expecRatioLower (n : ℕ) : ℝ :=
  min (25 * (n : ℝ) ^ (-6 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 5))
    (min (25 * (n : ℝ) ^ (-6 : ℝ) * (225 / 128 : ℝ) ^ (Real.sqrt n / 2))
      (25 * (n : ℝ) ^ (-(n : ℝ) - 6) * (2 : ℝ) ^ ((n : ℝ) ^ 2 / 100)))

theorem expecRatioLower_def (n : ℕ) :
    expecRatioLower n =
      min (25 * (n : ℝ) ^ (-6 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 5))
        (min (25 * (n : ℝ) ^ (-6 : ℝ) * (225 / 128 : ℝ) ^ (Real.sqrt n / 2))
          (25 * (n : ℝ) ^ (-(n : ℝ) - 6) * (2 : ℝ) ^ ((n : ℝ) ^ 2 / 100))) := by
  unfold expecRatioLower; rfl

theorem expecRatioLower_pos {n : ℕ} (hn : 1 ≤ n) : 0 < expecRatioLower n := by
  rw [expecRatioLower_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  refine lt_min (by positivity) (lt_min ?_ ?_)
  · exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hn_pos _))
      (Real.rpow_pos_of_pos (by norm_num) _)
  · exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hn_pos _))
      (Real.rpow_pos_of_pos (by norm_num) _)

private theorem descFactorial_prod_mul_factorial_sub {n m : ℕ} (hm : m ≤ n) :
    (∏ r ∈ Finset.range m, (n - r)) * Nat.factorial (n - m) = Nat.factorial n := by
  rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose]
  have h := Nat.choose_mul_factorial_mul_factorial hm
  nlinarith only [h]

private theorem factorial_div_factorial_sub_eq_prod {n m : ℕ} (hm : m ≤ n) :
    (Nat.factorial n : ℝ) / (Nat.factorial (n - m) : ℝ) =
      ∏ r ∈ Finset.range m, ((n : ℝ) - (r : ℝ)) := by
  have hnat := congrArg (Nat.cast (R := ℝ)) (descFactorial_prod_mul_factorial_sub hm)
  have hfac_ne : (Nat.factorial (n - m) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hprod_cast : ((∏ r ∈ Finset.range m, (n - r) : ℕ) : ℝ) =
      ∏ r ∈ Finset.range m, ((n : ℝ) - (r : ℝ)) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun r hr ↦ Nat.cast_sub (by rw [Finset.mem_range] at hr; omega)
  rw [Nat.cast_mul, hprod_cast] at hnat
  exact (div_eq_iff hfac_ne).mpr hnat.symm

private theorem prod_sub_ge_three_quarters_pow {n i : ℕ} (hi : i ≤ n / 8) :
    (9 / 16 : ℝ) ^ i * (n : ℝ) ^ (2 * i) ≤
      (Nat.factorial n : ℝ) / (Nat.factorial (n - 2 * i) : ℝ) := by
  rw [factorial_div_factorial_sub_eq_prod (by omega)]
  have hprod : ∏ _r ∈ Finset.range (2 * i), ((3 / 4 : ℝ) * (n : ℝ)) ≤
      ∏ r ∈ Finset.range (2 * i), ((n : ℝ) - (r : ℝ)) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    have hr4 : (4 : ℝ) * (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 * r ≤ n)
    linarith
  rw [Finset.prod_const, Finset.card_range, mul_pow,
    show (3 / 4 : ℝ) ^ (2 * i) = (9 / 16 : ℝ) ^ i by rw [pow_mul]; norm_num] at hprod
  exact hprod

private theorem factorial_div_factorial_sub_ge_one {n m : ℕ} (hm : m ≤ n) :
    (1 : ℝ) ≤ (Nat.factorial n : ℝ) / (Nat.factorial (n - m) : ℝ) := by
  have hfac_pos : (0 : ℝ) < (Nat.factorial (n - m) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (n - m)
  rw [one_le_div hfac_pos]
  exact_mod_cast Nat.factorial_le (by omega : n - m ≤ n)

private theorem expec_seqSpanNum_ratio_ge_core {n k i : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (hi : i ≤ lCrit n) {p : unitInterval} (hp : pUpper n k ≤ (p : ℝ)) :
    25 * (25 / 8 : ℝ) ^ i *
        ((Nat.factorial n : ℝ) / (Nat.factorial (n - 2 * i) : ℝ)) *
        (n : ℝ) ^ (-2 * ((i : ℝ) + 1) - 4) *
        (k : ℝ) ^ (((i : ℝ) - (Real.sqrt n - 1)) ^ 2) ≤
      (∫ ω, (seqSpanNum n k i ω : ℝ) ∂(bernoulliHomMeasure (Fin n → Fin k) p)) /
        ((8 : ℝ) ^ (i + 1) * (n : ℝ) ^ 4) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hpU_nonneg : 0 ≤ pUpper n k := by rw [pUpper_def, pLower_def]; positivity
  have hp_pow : (pUpper n k) ^ (i + 1) ≤ (p : ℝ) ^ (i + 1) :=
    pow_le_pow_left₀ hpU_nonneg hp (i + 1)
  have hden_pos : 0 < (8 : ℝ) ^ (i + 1) * (n : ℝ) ^ 4 := by positivity
  rw [expec_seqSpanNum]
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hp_pow (Nat.cast_nonneg _)) hden_pos.le)
  rw [card_seqSpanSet hk hi, pUpper_def, pLower_def]
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_pow : ((k : ℝ) / 2) ^ (2 * i) ≤ ((k : ℝ) - 1) ^ (2 * i) :=
    pow_le_pow_left₀ (by positivity) (by linarith) (2 * i)
  have hstep1 :
      (200 * ((n : ℝ) ^ (-2 : ℝ) * (k : ℝ) ^ (-2 * Real.sqrt n + 1))) ^ (i + 1) *
          ((Nat.factorial n : ℝ) / (Nat.factorial (n - 2 * i) : ℝ) * ((k : ℝ) / 2) ^ (2 * i) *
            (2 : ℝ) ^ (-(i : ℤ)) * (k : ℝ) ^ (n + i ^ 2 - i)) /
          ((8 : ℝ) ^ (i + 1) * (n : ℝ) ^ 4) ≤
        (200 * ((n : ℝ) ^ (-2 : ℝ) * (k : ℝ) ^ (-2 * Real.sqrt n + 1))) ^ (i + 1) *
          ((Nat.factorial n : ℝ) / (Nat.factorial (n - 2 * i) : ℝ) * ((k : ℝ) - 1) ^ (2 * i) *
            (2 : ℝ) ^ (-(i : ℤ)) * (k : ℝ) ^ (n + i ^ 2 - i)) /
          ((8 : ℝ) ^ (i + 1) * (n : ℝ) ^ 4) := by
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hden_pos.le
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hk1_pow (by positivity)) (by positivity)) (by positivity)
  refine le_trans ?_ hstep1
  have hconst : (200 : ℝ) ^ (i + 1) / ((8 : ℝ) ^ (i + 1) * (2 : ℝ) ^ (2 * i) * (2 : ℝ) ^ i) =
      25 * (25 / 8 : ℝ) ^ i := by
    calc (200 : ℝ) ^ (i + 1) / ((8 : ℝ) ^ (i + 1) * (2 : ℝ) ^ (2 * i) * (2 : ℝ) ^ i)
        = ((200 : ℝ) / (8 * 2 ^ 2 * 2)) ^ i * (200 / 8) := by
          rw [pow_succ 200 i, pow_succ 8 i, pow_mul 2 2 i, div_pow, mul_pow, mul_pow]; ring
      _ = 25 * (25 / 8 : ℝ) ^ i := by norm_num; ring
  have h2z : (2 : ℝ) ^ (-(i : ℤ)) = ((2 : ℝ) ^ i)⁻¹ := by rw [zpow_neg, zpow_natCast]
  have hn_pow : ((n : ℝ) ^ (-2 : ℝ)) ^ (i + 1) / (n : ℝ) ^ 4 =
      (n : ℝ) ^ (-2 * ((i : ℝ) + 1) - 4) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (-2 : ℝ)) (i + 1), ← Real.rpow_mul hn_pos.le,
      ← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_sub hn_pos]
    congr 1; push_cast; ring
  have hi_le_sq : i ≤ n + i ^ 2 := by
    have h1 : i ≤ i ^ 2 := Nat.le_self_pow (by omega) i; omega
  have hk_pow : (k : ℝ) ^ (2 * i) * (k : ℝ) ^ (n + i ^ 2 - i) *
      ((k : ℝ) ^ (-2 * Real.sqrt n + 1)) ^ (i + 1) =
      (k : ℝ) ^ (((i : ℝ) - (Real.sqrt n - 1)) ^ 2) := by
    rw [← Real.rpow_natCast (k : ℝ) (2 * i), ← Real.rpow_natCast (k : ℝ) (n + i ^ 2 - i),
      ← Real.rpow_natCast ((k : ℝ) ^ (-2 * Real.sqrt n + 1)) (i + 1), ← Real.rpow_mul hk_pos.le,
      ← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]
    congr 1; rw [Nat.cast_sub hi_le_sq]; push_cast
    rw [sub_sq, sub_sq, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
  refine le_of_eq ?_
  calc
    25 * (25 / 8 : ℝ) ^ i * ((Nat.factorial n : ℝ) / (Nat.factorial (n - 2 * i) : ℝ)) *
        (n : ℝ) ^ (-2 * ((i : ℝ) + 1) - 4) * (k : ℝ) ^ (((i : ℝ) - (Real.sqrt n - 1)) ^ 2)
      = ((200 : ℝ) ^ (i + 1) / ((8 : ℝ) ^ (i + 1) * (2 : ℝ) ^ (2 * i) * (2 : ℝ) ^ i)) *
          ((Nat.factorial n : ℝ) / (Nat.factorial (n - 2 * i) : ℝ)) *
          (((n : ℝ) ^ (-2 : ℝ)) ^ (i + 1) / (n : ℝ) ^ 4) *
          ((k : ℝ) ^ (2 * i) * (k : ℝ) ^ (n + i ^ 2 - i) *
            ((k : ℝ) ^ (-2 * Real.sqrt n + 1)) ^ (i + 1)) := by rw [hconst, hn_pow, hk_pow]
    _ = (200 * ((n : ℝ) ^ (-2 : ℝ) * (k : ℝ) ^ (-2 * Real.sqrt n + 1))) ^ (i + 1) *
          ((Nat.factorial n : ℝ) / (Nat.factorial (n - 2 * i) : ℝ) *
            ((k : ℝ) / 2) ^ (2 * i) * (2 : ℝ) ^ (-(i : ℤ)) * (k : ℝ) ^ (n + i ^ 2 - i)) /
          ((8 : ℝ) ^ (i + 1) * (n : ℝ) ^ 4) := by rw [h2z, mul_pow, mul_pow, div_pow]; ring

theorem lem_expec_to_inf_uniform {n k i : ℕ} (hn : 100000 ≤ n) (hk : 2 ≤ k)
    (hi : i ≤ lCrit n) {p : unitInterval} (hp : pUpper n k ≤ (p : ℝ)) :
    expecRatioLower n ≤
      (∫ ω, (seqSpanNum n k i ω : ℝ) ∂(bernoulliHomMeasure (Fin n → Fin k) p)) /
        ((8 : ℝ) ^ (i + 1) * (n : ℝ) ^ 4) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hk_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hk_two : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  refine le_trans ?_ (expec_seqSpanNum_ratio_ge_core hn1 hk hi hp)
  have h2i : 2 * i ≤ n := by rw [lCrit_def] at hi; omega
  by_cases hi8 : i ≤ n / 8
  · have hfac := prod_sub_ge_three_quarters_pow hi8
    have hcoeff : (225 / 128 : ℝ) ^ i = (25 / 8 : ℝ) ^ i * (9 / 16 : ℝ) ^ i := by
      rw [← mul_pow]; norm_num
    have hnp : (n : ℝ) ^ (2 * i) * (n : ℝ) ^ (-2 * ((i : ℝ) + 1) - 4) =
        (n : ℝ) ^ (-6 : ℝ) := by
      rw [← Real.rpow_natCast (n : ℝ) (2 * i), ← Real.rpow_add hn_pos]
      congr 1; push_cast; ring
    have hlow : 25 * (225 / 128 : ℝ) ^ i * (n : ℝ) ^ (-6 : ℝ) *
          (k : ℝ) ^ (((i : ℝ) - (Real.sqrt n - 1)) ^ 2) ≤
        25 * (25 / 8 : ℝ) ^ i *
          ((Nat.factorial n : ℝ) / (Nat.factorial (n - 2 * i) : ℝ)) *
          (n : ℝ) ^ (-2 * ((i : ℝ) + 1) - 4) *
          (k : ℝ) ^ (((i : ℝ) - (Real.sqrt n - 1)) ^ 2) := by
      rw [show 25 * (225 / 128 : ℝ) ^ i * (n : ℝ) ^ (-6 : ℝ) =
        25 * (25 / 8 : ℝ) ^ i * ((9 / 16 : ℝ) ^ i * (n : ℝ) ^ (2 * i)) *
          (n : ℝ) ^ (-2 * ((i : ℝ) + 1) - 4) by rw [hcoeff, ← hnp]; ring]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hfac (by positivity)) (Real.rpow_nonneg hn_pos.le _))
        (Real.rpow_nonneg (by positivity) _)
    refine le_trans ?_ hlow
    by_cases hisq : (i : ℝ) ≤ Real.sqrt n / 2
    · have hsq_ge : (20 : ℝ) ≤ Real.sqrt n := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 20)]
        exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : (20 : ℕ) ^ 2 ≤ n))
      have hsqrt_le : Real.sqrt n ≤ (n : ℝ) / 20 := by
        have hsq := mul_le_mul_of_nonneg_right hsq_ge (Real.sqrt_nonneg n)
        rw [Real.mul_self_sqrt (Nat.cast_nonneg n)] at hsq; linarith
      have hexp_sq : (n : ℝ) / 5 ≤ ((i : ℝ) - (Real.sqrt n - 1)) ^ 2 := by
        have hsq1 : (Real.sqrt n / 2 - 1) ^ 2 ≤ ((i : ℝ) - (Real.sqrt n - 1)) ^ 2 := by
          rw [show ((i : ℝ) - (Real.sqrt n - 1)) ^ 2 = (Real.sqrt n - 1 - (i : ℝ)) ^ 2 by ring]
          exact pow_le_pow_left₀ (by linarith) (by linarith) 2
        have hsq2 : (n : ℝ) / 5 ≤ (Real.sqrt n / 2 - 1) ^ 2 := by
          rw [sub_sq, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; linarith
        exact hsq2.trans hsq1
      have hkpow : (2 : ℝ) ^ ((n : ℝ) / 5) ≤ (k : ℝ) ^ (((i : ℝ) - (Real.sqrt n - 1)) ^ 2) :=
        (Real.rpow_le_rpow (by norm_num) hk_two (by positivity)).trans
          (Real.rpow_le_rpow_of_exponent_le hk_one hexp_sq)
      have h225 : (1 : ℝ) ≤ (225 / 128 : ℝ) ^ i := one_le_pow₀ (by norm_num)
      have hbr1 : expecRatioLower n ≤ 25 * (n : ℝ) ^ (-6 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 5) := by
        rw [expecRatioLower_def]; exact min_le_left _ _
      refine hbr1.trans ?_
      calc 25 * (n : ℝ) ^ (-6 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 5)
          = 25 * 1 * (n : ℝ) ^ (-6 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 5) := by ring
        _ ≤ 25 * (225 / 128 : ℝ) ^ i * (n : ℝ) ^ (-6 : ℝ) *
            (k : ℝ) ^ (((i : ℝ) - (Real.sqrt n - 1)) ^ 2) := by gcongr
    · have h225_ge : (225 / 128 : ℝ) ^ (Real.sqrt n / 2) ≤ (225 / 128 : ℝ) ^ i := by
        rw [← Real.rpow_natCast (225 / 128 : ℝ) i]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_not_ge hisq)
      have hk_ge : (1 : ℝ) ≤ (k : ℝ) ^ (((i : ℝ) - (Real.sqrt n - 1)) ^ 2) :=
        Real.one_le_rpow hk_one (sq_nonneg _)
      have hbr2 : expecRatioLower n ≤
          25 * (n : ℝ) ^ (-6 : ℝ) * (225 / 128 : ℝ) ^ (Real.sqrt n / 2) := by
        rw [expecRatioLower_def]; exact (min_le_right _ _).trans (min_le_left _ _)
      refine hbr2.trans ?_
      calc 25 * (n : ℝ) ^ (-6 : ℝ) * (225 / 128 : ℝ) ^ (Real.sqrt n / 2)
          = 25 * (225 / 128 : ℝ) ^ (Real.sqrt n / 2) * (n : ℝ) ^ (-6 : ℝ) * 1 := by ring
        _ ≤ 25 * (225 / 128 : ℝ) ^ i * (n : ℝ) ^ (-6 : ℝ) *
            (k : ℝ) ^ (((i : ℝ) - (Real.sqrt n - 1)) ^ 2) := by gcongr
  · have hni : (n : ℝ) / 8 < (i : ℝ) := by
      have hlt' : (n : ℝ) < 8 * (i : ℝ) := by exact_mod_cast (by omega : n < 8 * i)
      linarith
    have hsq_ge : (40 : ℝ) ≤ Real.sqrt n := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 40)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : (40 : ℕ) ^ 2 ≤ n))
    have hsqrt_le : Real.sqrt n ≤ (n : ℝ) / 40 := by
      have hsq := mul_le_mul_of_nonneg_right hsq_ge (Real.sqrt_nonneg n)
      rw [Real.mul_self_sqrt (Nat.cast_nonneg n)] at hsq; linarith
    have hlin : (n : ℝ) / 10 ≤ (i : ℝ) - (Real.sqrt n - 1) := by linarith
    have hexp_sq : (n : ℝ) ^ 2 / 100 ≤ ((i : ℝ) - (Real.sqrt n - 1)) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hlin 2
      linarith [show ((n : ℝ) / 10) ^ 2 = (n : ℝ) ^ 2 / 100 by ring]
    have h25_ge : (1 : ℝ) ≤ (25 / 8 : ℝ) ^ i := one_le_pow₀ (by norm_num)
    have hfac_ge := factorial_div_factorial_sub_ge_one h2i
    have hn_ge : (n : ℝ) ^ (-(n : ℝ) - 6) ≤ (n : ℝ) ^ (-2 * ((i : ℝ) + 1) - 4) := by
      have h2i_r : 2 * (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2i
      exact Real.rpow_le_rpow_of_exponent_le hn_one (by linarith)
    have hk_ge : (2 : ℝ) ^ ((n : ℝ) ^ 2 / 100) ≤ (k : ℝ) ^ (((i : ℝ) - (Real.sqrt n - 1)) ^ 2) :=
      (Real.rpow_le_rpow (by norm_num) hk_two (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le hk_one hexp_sq)
    have hbr3 : expecRatioLower n ≤
        25 * (n : ℝ) ^ (-(n : ℝ) - 6) * (2 : ℝ) ^ ((n : ℝ) ^ 2 / 100) := by
      rw [expecRatioLower_def]; exact (min_le_right _ _).trans (min_le_right _ _)
    refine hbr3.trans ?_
    calc 25 * (n : ℝ) ^ (-(n : ℝ) - 6) * (2 : ℝ) ^ ((n : ℝ) ^ 2 / 100)
        = 25 * 1 * 1 * (n : ℝ) ^ (-(n : ℝ) - 6) * (2 : ℝ) ^ ((n : ℝ) ^ 2 / 100) := by ring
      _ ≤ 25 * (25 / 8 : ℝ) ^ i * ((Nat.factorial n : ℝ) / (Nat.factorial (n - 2 * i) : ℝ)) *
          (n : ℝ) ^ (-2 * ((i : ℝ) + 1) - 4) *
          (k : ℝ) ^ (((i : ℝ) - (Real.sqrt n - 1)) ^ 2) := by
        have h0_1 : 0 ≤ (n : ℝ) ^ (-(n : ℝ) - 6) := Real.rpow_nonneg hn_pos.le _
        have h0_2 : 0 ≤ (2 : ℝ) ^ ((n : ℝ) ^ 2 / 100) := Real.rpow_nonneg (by norm_num) _
        gcongr

private theorem tendsto_rpow_neg_mul_base_rpow {b c : ℝ} (hb : 1 < b) (hc : 0 < c) (d : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ (-(d : ℝ)) * b ^ (c * x)) atTop atTop := by
  have hbc : 1 < b ^ c := Real.one_lt_rpow hb hc
  let δ : ℝ := b ^ c - 1
  have hδ : 0 < δ := sub_pos.mpr hbc
  let C : ℝ := δ ^ (d + 1) / (2 ^ (d + 1) * (Nat.factorial (d + 1) : ℝ))
  have hC : 0 < C := by positivity
  refine tendsto_atTop_mono' atTop
    (eventually_atTop.mpr ⟨4 * ((d : ℝ) + 1), fun x hx ↦ ?_⟩) (tendsto_id.const_mul_atTop hC)
  have hx_pos : 0 < x := by have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; linarith
  let k : ℕ := Nat.floor x
  have hk_le : (k : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hxk : x - 1 < (k : ℝ) := by linarith [Nat.lt_floor_add_one x]
  have hk_ge_d1 : d + 1 ≤ k := Nat.le_floor (by push_cast; linarith)
  have hpow_le : (1 + δ) ^ k ≤ b ^ (c * x) := by
    rw [show 1 + δ = b ^ c by simp [δ], ← Real.rpow_natCast (b ^ c) k]
    refine (Real.rpow_le_rpow_of_exponent_le hbc.le hk_le).trans_eq ?_
    rw [← Real.rpow_mul (le_trans (by norm_num) hb.le)]
  have hbin : ((k.choose (d + 1) : ℝ) * δ ^ (d + 1)) ≤ (1 + δ) ^ k := by
    have hadd := add_pow δ 1 k
    rw [add_comm δ 1] at hadd
    have hterm : (k.choose (d + 1) : ℝ) * δ ^ (d + 1) =
        (δ ^ (d + 1) * (1 : ℝ) ^ (k - (d + 1)) * (k.choose (d + 1) : ℝ)) := by
      rw [one_pow, mul_one, mul_comm]
    rw [hadd, hterm]
    exact Finset.single_le_sum (f := fun m ↦ δ ^ m * 1 ^ (k - m) * (k.choose m : ℝ))
      (fun m _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk_ge_d1))
  have hchoose_ge : (x / 2) ^ (d + 1) / (Nat.factorial (d + 1) : ℝ) ≤
      (k.choose (d + 1) : ℝ) := by
    have hfac_pos : (0 : ℝ) < (Nat.factorial (d + 1) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (d + 1)
    rw [div_le_iff₀ hfac_pos]
    have hdesc_eq : (k.choose (d + 1) : ℝ) * (Nat.factorial (d + 1) : ℝ) =
        ∏ r ∈ Finset.range (d + 1), ((k : ℝ) - (r : ℝ)) := by
      have hnat := Nat.descFactorial_eq_factorial_mul_choose k (d + 1)
      rw [Nat.descFactorial_eq_prod_range] at hnat
      have hcast := congrArg (Nat.cast (R := ℝ)) hnat
      have hprod : ((∏ i ∈ Finset.range (d + 1), (k - i) : ℕ) : ℝ) =
          ∏ r ∈ Finset.range (d + 1), ((k : ℝ) - (r : ℝ)) := by
        rw [Nat.cast_prod]
        refine Finset.prod_congr rfl fun r hr ↦
          Nat.cast_sub (by rw [Finset.mem_range] at hr; omega)
      rw [hprod, Nat.cast_mul] at hcast; linarith
    rw [hdesc_eq]
    have hprod_le : ∏ _r ∈ Finset.range (d + 1), (x / 2) ≤
        ∏ r ∈ Finset.range (d + 1), ((k : ℝ) - (r : ℝ)) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      have hr_le : (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : r ≤ d)
      linarith
    rw [Finset.prod_const, Finset.card_range] at hprod_le
    exact hprod_le
  have hC_bound : C * x ^ (d + 1) ≤ b ^ (c * x) := by
    rw [show C * x ^ (d + 1) = ((x / 2) ^ (d + 1) / (Nat.factorial (d + 1) : ℝ)) * δ ^ (d + 1)
      by dsimp only [C]; rw [div_pow]; ring]
    exact (mul_le_mul_of_nonneg_right hchoose_ge (by positivity)).trans (hbin.trans hpow_le)
  have hmul := mul_le_mul_of_nonneg_left hC_bound (Real.rpow_nonneg hx_pos.le (-(d : ℝ)))
  refine le_trans ?_ hmul
  have hx_eq : x ^ (-(d : ℝ)) * (C * x ^ (d + 1)) = C * x := by
    rw [mul_left_comm, ← Real.rpow_natCast x (d + 1), ← Real.rpow_add hx_pos]
    have hexp : -(d : ℝ) + ((d + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
    rw [hexp, Real.rpow_one]
  exact le_of_eq hx_eq.symm

private theorem nat_le_two_pow_div_200 {n : ℕ} (hn : 100000 ≤ n) : n ≤ 2 ^ (n / 200) := by
  let m := n / 200
  have hm : 500 ≤ m := by omega
  have hle : m.choose 2 ≤ 2 ^ m := by
    rw [← Nat.sum_range_choose m]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hch : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right, mul_comm 2 _, Nat.div_mul_cancel (Nat.even_mul_pred_self m).two_dvd]
  have hnm : n ≤ 200 * m + 199 := by omega
  zify [show 1 ≤ m by omega] at hch
  have hle_z : (m.choose 2 : ℤ) ≤ (2 ^ m : ℤ) := by exact_mod_cast hle
  have hn_z : (n : ℤ) ≤ 200 * (m : ℤ) + 199 := by exact_mod_cast hnm
  have hm_z : (500 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  zify; nlinarith

private theorem nat_sq_le_two_pow_div_4 {n : ℕ} (hn : 100000 ≤ n) : n ^ 2 ≤ 2 ^ (n / 4) := by
  let q := n / 4
  have hq : 25000 ≤ q := by omega
  have hle : q.choose 3 ≤ 2 ^ q := by
    rw [← Nat.sum_range_choose q]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hch : 6 * q.choose 3 = q * (q - 1) * (q - 2) := by
    have hdesc := Nat.descFactorial_eq_factorial_mul_choose q 3
    rw [Nat.descFactorial_eq_prod_range, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_zero] at hdesc
    norm_num at hdesc ⊢; linarith
  have hnq : n ≤ 4 * q + 3 := by omega
  have h1 : 6 * n ^ 2 ≤ 6 * (4 * q + 3) ^ 2 := by nlinarith
  have h2 : 6 * (4 * q + 3) ^ 2 ≤ q * (q - 1) * (q - 2) := by
    zify [show 1 ≤ q by omega, show 2 ≤ q by omega]; nlinarith
  linarith

theorem tendsto_expecRatioLower : Tendsto expecRatioLower atTop atTop := by
  have hbr1 : Tendsto (fun n : ℕ ↦ 25 * (n : ℝ) ^ (-6 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 5))
      atTop atTop := by
    have h := ((tendsto_rpow_neg_mul_base_rpow (b := 2) (c := 1 / 5)
      (by norm_num) (by norm_num) 6).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by norm_num : (0 : ℝ) < 25)
    refine h.congr fun n ↦ ?_
    dsimp only [Function.comp_def]; ring_nf
  have hbr2 : Tendsto
      (fun n : ℕ ↦ 25 * (n : ℝ) ^ (-6 : ℝ) * (225 / 128 : ℝ) ^ (Real.sqrt n / 2))
      atTop atTop := by
    have h := (((tendsto_rpow_neg_mul_base_rpow (b := 225 / 128) (c := 1 / 2)
      (by norm_num) (by norm_num) 12).comp Real.tendsto_sqrt_atTop).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num : (0 : ℝ) < 25)
    refine h.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    dsimp only [Function.comp_def]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hrpow : (Real.sqrt (n : ℝ)) ^ (-(12 : ℕ) : ℝ) = (n : ℝ) ^ (-6 : ℝ) := by
      rw [Real.sqrt_eq_rpow (n : ℝ), ← Real.rpow_mul hn_pos.le]
      congr 1; norm_num
    rw [hrpow, mul_assoc]; ring_nf
  have hbr3 : Tendsto
      (fun n : ℕ ↦ 25 * (n : ℝ) ^ (-(n : ℝ) - 6) * (2 : ℝ) ^ ((n : ℝ) ^ 2 / 100))
      atTop atTop := by
    have h2n : Tendsto (fun n : ℕ ↦ 25 * (2 : ℝ) ^ (n : ℝ)) atTop atTop := by
      have h := ((tendsto_rpow_neg_mul_base_rpow (b := 2) (c := 1)
        (by norm_num) (by norm_num) 0).comp tendsto_natCast_atTop_atTop).const_mul_atTop
        (by norm_num : (0 : ℝ) < 25)
      refine h.congr fun n ↦ ?_
      dsimp only [Function.comp_def]; simp
    refine tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨100000, fun n hn ↦ ?_⟩) h2n
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hdiv_le : ((n / 200 : ℕ) : ℝ) ≤ (n : ℝ) / 200 := by
      have hnat : ((n / 200 : ℕ) : ℝ) * 200 ≤ (n : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self n 200
      linarith
    have hn_le_rpow : (n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 200) := by
      refine (show (n : ℝ) ≤ (2 : ℝ) ^ (n / 200 : ℕ) by
        exact_mod_cast nat_le_two_pow_div_200 hn).trans ?_
      rw [← Real.rpow_natCast (2 : ℝ) (n / 200)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv_le
    have hn_pow_le : (n : ℝ) ^ ((n : ℝ) + 6) ≤ (2 : ℝ) ^ ((n : ℝ) * ((n : ℝ) + 6) / 200) := by
      have h1 : (n : ℝ) ^ ((n : ℝ) + 6) ≤ ((2 : ℝ) ^ ((n : ℝ) / 200)) ^ ((n : ℝ) + 6) :=
        Real.rpow_le_rpow hn_pos.le hn_le_rpow (by positivity)
      rw [← Real.rpow_mul (by norm_num)] at h1
      exact h1.trans_eq (by congr 1; ring)
    have hinv : (n : ℝ) ^ (-(n : ℝ) - 6) = ((n : ℝ) ^ ((n : ℝ) + 6))⁻¹ := by
      rw [← Real.rpow_neg hn_pos.le]; congr 1; ring
    have h2_le : (2 : ℝ) ^ (n : ℝ) ≤
        (n : ℝ) ^ (-(n : ℝ) - 6) * (2 : ℝ) ^ ((n : ℝ) ^ 2 / 100) := by
      rw [hinv, inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
      have hn_r : (100000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      calc (2 : ℝ) ^ (n : ℝ) * (n : ℝ) ^ ((n : ℝ) + 6)
          ≤ (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) * ((n : ℝ) + 6) / 200) :=
        mul_le_mul_of_nonneg_left hn_pow_le (Real.rpow_nonneg (by norm_num) _)
        _ = (2 : ℝ) ^ ((n : ℝ) + (n : ℝ) * ((n : ℝ) + 6) / 200) :=
          (Real.rpow_add (by norm_num) _ _).symm
        _ ≤ (2 : ℝ) ^ ((n : ℝ) ^ 2 / 100) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    nlinarith
  rw [show expecRatioLower =
      fun n : ℕ ↦ min (25 * (n : ℝ) ^ (-6 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 5))
        (min (25 * (n : ℝ) ^ (-6 : ℝ) * (225 / 128 : ℝ) ^ (Real.sqrt n / 2))
          (25 * (n : ℝ) ^ (-(n : ℝ) - 6) * (2 : ℝ) ^ ((n : ℝ) ^ 2 / 100)))
      from funext expecRatioLower_def, tendsto_atTop]
  intro b
  filter_upwards [tendsto_atTop.mp hbr1 b, tendsto_atTop.mp hbr2 b,
    tendsto_atTop.mp hbr3 b] with n h₁ h₂ h₃
  exact le_min h₁ (le_min h₂ h₃)

/-- **Lemma (`\label{lem:expec_to_inf}`, `eq:expec_to_inf`)**:
`𝔼[X_{i_n}] / (8^{i_n + 1} n^4) → ∞` for sequences satisfying `k_n ≥ 2`, `i_n ≤ ℓ*`, and
`p_n ≥ pUpper n (k n)` eventually in `n`. -/
theorem lem_expec_to_inf {k i : ℕ → ℕ} (hk : ∀ᶠ n in atTop, 2 ≤ k n)
    (hi : ∀ᶠ n in atTop, i n ≤ lCrit n) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n in atTop, pUpper n (k n) ≤ (p n : ℝ)) :
    Tendsto (fun n ↦
      (∫ ω, (seqSpanNum n (k n) (i n) ω : ℝ) ∂(bernoulliHomMeasure (Fin n → Fin (k n)) (p n))) /
        ((8 : ℝ) ^ (i n + 1) * (n : ℝ) ^ 4))
      atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_expecRatioLower
  filter_upwards [Filter.eventually_ge_atTop 100000, hk, hi, hp] with n hn hk_n hi_n hp_n
  exact lem_expec_to_inf_uniform hn hk_n hi_n hp_n

end ExpectationLowerBound

section SecondMomentApplication

/-- Non-asymptotic uniform lower bound for `ℙ[X_{ℓ*} ≥ 1]`. -/
theorem prob_seqSpanNum_ge_one_ge {n k : ℕ} (hn : 100000 ≤ n) (hk : 2 ≤ k)
    {p : unitInterval} (hp : pUpper n k ≤ (p : ℝ)) :
    1 - 2 * (3 : ℝ) ^ 44 / expecRatioLower n ≤
      (bernoulliHomMeasure (Fin n → Fin k) p).real
        {ω | 1 ≤ seqSpanNum n k (lCrit n) ω} := by
  classical
  let l := lCrit n
  let μ := bernoulliHomMeasure (Fin n → Fin k) p
  let s := seqSpanSet n k l
  let E : (Fin (l + 1) → (Fin n → Fin k)) → Set ((Fin n → Fin k) → Bool) :=
    fun v ↦ {ω | seqVertices v ⊆ infectedSet ω}
  let Dep : (Fin (l + 1) → (Fin n → Fin k)) →
      (Fin (l + 1) → (Fin n → Fin k)) → Prop :=
    fun v w ↦ ¬ Disjoint (seqVertices v) (seqVertices w)
  have hE_meas : ∀ v ∈ s, MeasurableSet (E v) := fun v _ ↦ by
    rw [measurableSpace_pi_bool_eq_top]; trivial
  have hev_eq : {ω | 1 ≤ seqSpanNum n k l ω} = {ω | ∃ v ∈ s, ω ∈ E v} := by
    ext ω
    simp only [Set.mem_ofPred_eq, seqSpanNum_def, Nat.succ_le_iff, Finset.card_pos,
      Finset.Nonempty, Finset.mem_filter, s, E]
  have hp_pos : 0 < (p : ℝ) :=
    (show 0 < pUpper n k by rw [pUpper_def, pLower_def]; positivity).trans_le hp
  have hm_eq : ∑ v ∈ s, μ.real (E v) = (p : ℝ) ^ (l + 1) * (s.card : ℝ) := by
    calc ∑ v ∈ s, μ.real (E v)
        = ∑ _v ∈ s, (p : ℝ) ^ (l + 1) := Finset.sum_congr rfl fun v hv ↦ by
            rw [bernoulliHomMeasure_real_subset_infectedSet,
              card_seqVertices_of_isSeqSpanningSeq (mem_seqSpanSet.mp hv)]
      _ = (p : ℝ) ^ (l + 1) * (s.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hex_pos : 0 < expecRatioLower n := expecRatioLower_pos (by omega)
  have hm_low := lem_expec_to_inf_uniform (i := l) hn hk le_rfl hp
  have hm_pos : 0 < ∑ v ∈ s, μ.real (E v) := by
    rw [hm_eq, ← expec_seqSpanNum]
    have hden_pos : (0 : ℝ) < (8 : ℝ) ^ (l + 1) * (n : ℝ) ^ 4 := by positivity
    rw [le_div_iff₀ hden_pos] at hm_low
    exact lt_of_lt_of_le (mul_pos hex_pos hden_pos) hm_low
  have hDep : ∀ v ∈ s, ∀ w ∈ s, ¬ Dep v w → μ.real (E v ∩ E w) ≤ μ.real (E v) * μ.real (E w) :=
    fun v hv w hw hnd ↦ by
      have hinter0 : (seqVertices v ∩ seqVertices w).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp (not_not.mp hnd))
      have hEv : μ.real (E v) = (p : ℝ) ^ (l + 1) := by
        rw [bernoulliHomMeasure_real_subset_infectedSet,
          card_seqVertices_of_isSeqSpanningSeq (mem_seqSpanSet.mp hv)]
      have hEw : μ.real (E w) = (p : ℝ) ^ (l + 1) := by
        rw [bernoulliHomMeasure_real_subset_infectedSet,
          card_seqVertices_of_isSeqSpanningSeq (mem_seqSpanSet.mp hw)]
      have hinter_set : E v ∩ E w =
          {ω | seqVertices v ⊆ infectedSet ω ∧ seqVertices w ⊆ infectedSet ω} := by
        ext ω; simp [E]
      rw [hinter_set, expec_seqSpan_pair_inter p hv hw, hinter0, tsub_zero, hEv, hEw, two_mul,
        pow_add]
  have h2nd := secondMoment_zero_prob_le μ s E hE_meas Dep hDep hm_pos
  rw [← hev_eq] at h2nd
  refine le_trans ?_ h2nd
  refine sub_le_sub_left ((div_le_iff₀ (sq_pos_of_pos hm_pos)).mpr ?_) 1
  let m := ∑ v ∈ s, μ.real (E v)
  let Δ := ∑ v ∈ s, ∑ w ∈ s with Dep v w, μ.real (E v ∩ E w)
  change Δ ≤ 2 * (3 : ℝ) ^ 44 / expecRatioLower n * m ^ 2
  have hΔ_eq : Δ = ∑ i ∈ Finset.Icc 1 (l + 1),
      ∑ q ∈ (s ×ˢ s).filter (fun pw ↦ (seqVertices pw.1 ∩ seqVertices pw.2).card = i),
        μ.real (E q.1 ∩ E q.2) := by
    have hdep_eq : Δ =
        ∑ q ∈ (s ×ˢ s).filter (fun pw ↦ Dep pw.1 pw.2), μ.real (E q.1 ∩ E q.2) := by
      dsimp only [Δ]; symm; rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun v _ ↦ ?_; rw [Finset.sum_filter]
    have hpart : (s ×ˢ s).filter (fun pw ↦ Dep pw.1 pw.2) =
        (Finset.Icc 1 (l + 1)).biUnion fun i ↦
          (s ×ˢ s).filter (fun pw ↦ (seqVertices pw.1 ∩ seqVertices pw.2).card = i) := by
      ext ⟨v, w⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_Icc, Dep]
      constructor
      · rintro ⟨⟨hv, hw⟩, hnd⟩
        have hpos : 1 ≤ (seqVertices v ∩ seqVertices w).card := by
          rw [Finset.not_disjoint_iff_nonempty_inter] at hnd; exact hnd.card_pos
        have hle : (seqVertices v ∩ seqVertices w).card ≤ l + 1 :=
          (Finset.card_le_card Finset.inter_subset_left).trans_eq
            (card_seqVertices_of_isSeqSpanningSeq (mem_seqSpanSet.mp hv))
        exact ⟨(seqVertices v ∩ seqVertices w).card, ⟨hpos, hle⟩, ⟨hv, hw⟩, rfl⟩
      · rintro ⟨i, ⟨hi1, _⟩, ⟨hv, hw⟩, rfl⟩
        exact ⟨⟨hv, hw⟩, Finset.not_disjoint_iff_nonempty_inter.mpr (Finset.card_pos.mp hi1)⟩
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 (l + 1)) fun i ↦
        (s ×ˢ s).filter (fun pw ↦ (seqVertices pw.1 ∩ seqVertices pw.2).card = i) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro q hqi hqj
      rw [Finset.mem_filter] at hqi hqj; exact hij (hqi.2.symm.trans hqj.2)
    rw [hdep_eq, hpart, Finset.sum_biUnion hdisj]
  have hterm_le : ∀ i ∈ Finset.Icc 1 (l + 1),
      (∑ q ∈ (s ×ˢ s).filter (fun pw ↦ (seqVertices pw.1 ∩ seqVertices pw.2).card = i),
        μ.real (E q.1 ∩ E q.2)) ≤
        2 * (3 : ℝ) ^ 44 * ((l : ℝ) + 1) ^ 3 * m ^ 2 /
          ((n : ℝ) ^ 4 * expecRatioLower n) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    let P_i := (s ×ˢ s).filter (fun pw ↦ (seqVertices pw.1 ∩ seqVertices pw.2).card = i)
    have hsum_P : ∑ q ∈ P_i, μ.real (E q.1 ∩ E q.2) =
        (P_i.card : ℝ) * (p : ℝ) ^ (2 * (l + 1) - i) := by
      have hcon : ∑ q ∈ P_i, μ.real (E q.1 ∩ E q.2) =
          ∑ _q ∈ P_i, (p : ℝ) ^ (2 * (l + 1) - i) := by
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        simp only [P_i, Finset.mem_filter, Finset.mem_product] at hq
        have hinter_set : E q.1 ∩ E q.2 =
            {ω | seqVertices q.1 ⊆ infectedSet ω ∧ seqVertices q.2 ⊆ infectedSet ω} := by
          ext ω; simp [E]
        rw [hinter_set, expec_seqSpan_pair_inter p hq.1.1 hq.1.2, hq.2]
      rw [hcon, Finset.sum_const, nsmul_eq_mul]
    have hcard_P : (P_i.card : ℝ) ≤ 2 * ((seqOverlapSet n k l i).card : ℝ) := by
      have hmaps : Set.MapsTo
          (fun pw : (Fin (l + 1) → Fin n → Fin k) × (Fin (l + 1) → Fin n → Fin k) ↦
            s(pw.1, pw.2))
          ↑P_i ↑(seqOverlapSet n k l i) := by
        intro pw hpw
        simp only [Finset.mem_coe, P_i, Finset.mem_filter, Finset.mem_product] at hpw
        exact mem_seqOverlapSet.mpr ⟨hpw.1.1, hpw.1.2, hpw.2⟩
      have hfib2 : P_i.card ≤ ∑ _y ∈ seqOverlapSet n k l i, 2 := by
        rw [Finset.card_eq_sum_card_fiberwise hmaps]
        refine Finset.sum_le_sum fun y _ ↦ ?_
        induction y using Sym2.ind with
        | _ v₀ w₀ =>
          have hsub : {pw ∈ P_i | s(pw.1, pw.2) = s(v₀, w₀)} ⊆ {(v₀, w₀), (w₀, v₀)} := by
            intro pw hpw
            rw [Finset.mem_filter, Sym2.eq_iff] at hpw
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases hpw.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
          exact (Finset.card_le_card hsub).trans Finset.card_le_two
      rw [Finset.sum_const, smul_eq_mul, mul_comm] at hfib2
      exact_mod_cast hfib2
    have hbound := lem_bound_seqoverlap (n := n) (k := k) (l := l) (i := i)
      (by omega) hk le_rfl hi.1 hi.2
    have hlow_prev := lem_expec_to_inf_uniform (i := i - 1) hn hk (by omega) hp
    have hi_sub : i - 1 + 1 = i := by omega
    rw [expec_seqSpanNum, show (p : ℝ) ^ (i - 1 + 1) = (p : ℝ) ^ i by rw [hi_sub],
      show (8 : ℝ) ^ (i - 1 + 1) = (8 : ℝ) ^ i by rw [hi_sub]] at hlow_prev
    have hden_i : 0 < (8 : ℝ) ^ i * (n : ℝ) ^ 4 := by positivity
    rw [le_div_iff₀ hden_i] at hlow_prev
    have hpiSi_pos : 0 < (p : ℝ) ^ i * ((seqSpanSet n k (i - 1)).card : ℝ) :=
      lt_of_lt_of_le (mul_pos hex_pos hden_i) hlow_prev
    have hpow_sub : (p : ℝ) ^ (2 * (l + 1) - i) = (p : ℝ) ^ (2 * (l + 1)) / (p : ℝ) ^ i := by
      rw [eq_div_iff (pow_ne_zero i hp_pos.ne'), ← pow_add, Nat.sub_add_cancel (by omega)]
    have hm_sq : m ^ 2 = (p : ℝ) ^ (2 * (l + 1)) * (s.card : ℝ) ^ 2 := by
      dsimp only [m]; rw [hm_eq, mul_pow, ← pow_mul, mul_comm (l + 1) 2]
    have hratio_le :
        (8 : ℝ) ^ i / ((p : ℝ) ^ i * ((seqSpanSet n k (i - 1)).card : ℝ)) ≤
          1 / ((n : ℝ) ^ 4 * expecRatioLower n) := by
      rw [div_le_div_iff₀ hpiSi_pos (by positivity)]; linarith
    rw [hsum_P]
    calc (P_i.card : ℝ) * (p : ℝ) ^ (2 * (l + 1) - i)
        ≤ (2 * ((seqOverlapSet n k l i).card : ℝ)) * (p : ℝ) ^ (2 * (l + 1) - i) :=
          mul_le_mul_of_nonneg_right hcard_P (by positivity)
      _ ≤ (2 * ((3 : ℝ) ^ 44 * (8 : ℝ) ^ i * ((l : ℝ) + 1) ^ 3 *
            (s.card : ℝ) ^ 2 / ((seqSpanSet n k (i - 1)).card : ℝ))) *
            ((p : ℝ) ^ (2 * (l + 1)) / (p : ℝ) ^ i) := by
          rw [hpow_sub]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num))
            (by positivity)
          simpa only [mul_div_assoc] using hbound
      _ = 2 * (3 : ℝ) ^ 44 * ((l : ℝ) + 1) ^ 3 * m ^ 2 *
            ((8 : ℝ) ^ i / ((p : ℝ) ^ i * ((seqSpanSet n k (i - 1)).card : ℝ))) := by
          rw [hm_sq]; ring
      _ ≤ 2 * (3 : ℝ) ^ 44 * ((l : ℝ) + 1) ^ 3 * m ^ 2 *
            (1 / ((n : ℝ) ^ 4 * expecRatioLower n)) :=
          mul_le_mul_of_nonneg_left hratio_le (by positivity)
      _ = 2 * (3 : ℝ) ^ 44 * ((l : ℝ) + 1) ^ 3 * m ^ 2 / ((n : ℝ) ^ 4 * expecRatioLower n) := by
          ring
  have hl_le_n : ((l : ℝ) + 1) ^ 4 ≤ (n : ℝ) ^ 4 := by
    have hl_nat : l + 1 ≤ n := by dsimp only [l]; rw [lCrit_def]; omega
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hl_nat) 4
  have hsum_le : Δ ≤
      ((l : ℝ) + 1) * (2 * (3 : ℝ) ^ 44 * ((l : ℝ) + 1) ^ 3 * m ^ 2 /
        ((n : ℝ) ^ 4 * expecRatioLower n)) := by
    rw [hΔ_eq]
    refine (Finset.sum_le_sum hterm_le).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, show l + 1 + 1 - 1 = l + 1 by omega]
    push_cast; rfl
  refine hsum_le.trans ?_
  rw [show ((l : ℝ) + 1) * (2 * (3 : ℝ) ^ 44 * ((l : ℝ) + 1) ^ 3 * m ^ 2 /
      ((n : ℝ) ^ 4 * expecRatioLower n)) =
    (2 * (3 : ℝ) ^ 44 / expecRatioLower n * m ^ 2) * (((l : ℝ) + 1) ^ 4 / (n : ℝ) ^ 4) by ring]
  simpa using mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hl_le_n)
    (show 0 ≤ 2 * (3 : ℝ) ^ 44 / expecRatioLower n * m ^ 2 by positivity)

/-- **Corollary**: whp `seqSpanNum n (k n) (lCrit n) ≥ 1`. -/
theorem cor_Xl_not_0 {k : ℕ → ℕ} (hk : ∀ᶠ n in atTop, 2 ≤ k n) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n in atTop, pUpper n (k n) ≤ (p n : ℝ)) :
    Tendsto (fun n ↦ (bernoulliHomMeasure (Fin n → Fin (k n)) (p n)).real
      {ω | 1 ≤ seqSpanNum n (k n) (lCrit n) ω}) atTop (𝓝 1) := by
  have hlow : Tendsto (fun n ↦ 1 - 2 * (3 : ℝ) ^ 44 / expecRatioLower n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_expecRatioLower)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [Filter.eventually_ge_atTop 100000, hk, hp] with n hn hk_n hp_n
  exact prob_seqSpanNum_ge_one_ge hn hk_n hp_n

end SecondMomentApplication

section SpanningProjection

/-- Deterministic implication: `1 ≤ seqSpanNum n k l ω` produces an internally spanned
projection of dimension `2 * l`. -/
theorem exists_internallySpanned_proj_of_one_le_seqSpanNum {n k l : ℕ} (hk : 2 ≤ k)
    {ω : (Fin n → Fin k) → Bool} (h : 1 ≤ seqSpanNum n k l ω) :
    ∃ H : Finset (Fin n → Fin k), IsProjection n k H ∧ projDim H = 2 * l ∧
      IsInternallySpanned (uniformHammingGraph n k) 2 (infectedSet ω) H := by
  rw [seqSpanNum_def, Nat.succ_le_iff, Finset.card_pos] at h
  obtain ⟨v, hv⟩ := h
  rw [Finset.mem_filter, mem_seqSpanSet] at hv
  obtain ⟨H, hH_proj, hH_dim, hH_cl⟩ := hv.1.bpClosure_isProjection hk
  refine ⟨H, hH_proj, hH_dim, ?_⟩
  rw [isInternallySpanned_iff]
  refine Finset.Subset.antisymm ?_
    (bpClosure_subset_of_isBpClosed Finset.inter_subset_right (lem_projclosed hH_proj))
  have hsub : seqVertices v ⊆ infectedSet ω ∩ H :=
    Finset.subset_inter hv.2 (hH_cl ▸ subset_bpClosure (uniformHammingGraph n k) 2 _)
  calc H = bpClosure (uniformHammingGraph n k) 2 (seqVertices v) := hH_cl.symm
    _ ⊆ bpClosure (uniformHammingGraph n k) 2 (infectedSet ω ∩ H) :=
      bpClosure_mono (uniformHammingGraph n k) 2 hsub

/-- Non-asymptotic uniform lower bound for the existence of an internally spanned projection of
dimension `2 * lCrit n`. -/
theorem prob_exists_internallySpanned_proj_ge {n k : ℕ} (hn : 100000 ≤ n) (hk : 2 ≤ k)
    {p : unitInterval} (hp : pUpper n k ≤ (p : ℝ)) :
    1 - 2 * (3 : ℝ) ^ 44 / expecRatioLower n ≤
      (bernoulliHomMeasure (Fin n → Fin k) p).real
        {ω | ∃ H : Finset (Fin n → Fin k), IsProjection n k H ∧ projDim H = 2 * lCrit n ∧
          IsInternallySpanned (uniformHammingGraph n k) 2 (infectedSet ω) H} :=
  (prob_seqSpanNum_ge_one_ge hn hk hp).trans
    (measureReal_mono fun _ hω ↦ exists_internallySpanned_proj_of_one_le_seqSpanNum hk hω)

/-- **Corollary**: whp there exists an internally spanned
projection of dimension `2 * ⌊n / 2⌋` in `uniformHammingGraph n (k n)`. -/
theorem cor_spanningprojection {k : ℕ → ℕ} (hk : ∀ᶠ n in atTop, 2 ≤ k n) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n in atTop, pUpper n (k n) ≤ (p n : ℝ)) :
    Tendsto (fun n ↦ (bernoulliHomMeasure (Fin n → Fin (k n)) (p n)).real
      {ω | ∃ H : Finset (Fin n → Fin (k n)),
        IsProjection n (k n) H ∧ projDim H = 2 * lCrit n ∧
          IsInternallySpanned (uniformHammingGraph n (k n)) 2 (infectedSet ω) H})
      atTop (𝓝 1) := by
  have hlow : Tendsto (fun n ↦ 1 - 2 * (3 : ℝ) ^ 44 / expecRatioLower n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_expecRatioLower)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [Filter.eventually_ge_atTop 100000, hk, hp] with n hn hk_n hp_n
  exact prob_exists_internallySpanned_proj_ge hn hk_n hp_n

end SpanningProjection

section OddCaseDistinction

/-- Probability that no vertex in a fixed set `B` is initially infected is `(1 - p) ^ |B|`. -/
theorem bernoulliHomMeasure_real_disjoint_infectedSet {ι : Type*} [Fintype ι]
    (p : unitInterval) (B : Finset ι) :
    (bernoulliHomMeasure ι p).real {ω | Disjoint (infectedSet ω) B} =
      (1 - (p : ℝ)) ^ B.card := by
  classical
  let S : Set ι := (B : Set ι)
  have hpre : {ω : ι → Bool | Disjoint (infectedSet ω) B} =
      S.domRestrict ⁻¹' ({fun _ : S ↦ false} : Set (S → Bool)) := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
      Finset.disjoint_left]
    simp only [Set.domRestrict_apply, Subtype.forall, Finset.mem_coe, S, mem_infectedSet]
    exact ⟨fun h i hi ↦ Bool.eq_false_iff.mpr fun ht ↦ h ht hi,
      fun h i ht hi ↦ Bool.noConfusion ((h i hi).symm.trans ht)⟩
  have hm_dom : Measurable (S.domRestrict : (ι → Bool) → (S → Bool)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hmeas_sing : MeasurableSet ({fun _ : S ↦ false} : Set (S → Bool)) :=
    MeasurableSet.singleton _
  have hmap_real : (bernoulliHomMeasure ι p).real
      (S.domRestrict ⁻¹' ({fun _ : S ↦ false} : Set (S → Bool))) =
      ((bernoulliHomMeasure ι p).map S.domRestrict).real
        ({fun _ : S ↦ false} : Set (S → Bool)) := by
    rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
      MeasureTheory.Measure.map_apply hm_dom hmeas_sing]
  rw [hpre, hmap_real, bernoulliHomMeasure_def, map_domRestrict_bernoulliProdMeasure,
    bernoulliProdMeasure_real_singleton]
  simp only [Bool.false_eq_true, ↓reduceIte, Finset.prod_const, Finset.card_univ]
  dsimp only [S]; simp

private theorem isProjection_codim_one_eq {n k : ℕ} (hk : 2 ≤ k) (hodd : n % 2 = 1)
    {H : Finset (Fin n → Fin k)} (hH : IsProjection n k H) (hdim : projDim H = 2 * lCrit n) :
    ∃ (i₀ : Fin n) (a : Fin k), H = projSubcube (Finset.univ.erase i₀) (fun _ ↦ a) := by
  obtain ⟨b, hb⟩ := hH.nonempty
  have hH_eq := eq_projSubcube_of_mem hk hH hb
  have hcard_free : (projFreeCoords H).card = n - 1 := by
    rw [← projDim_def, hdim, lCrit_def]; omega
  have hcard_sdiff : (Finset.univ \ projFreeCoords H).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hcard_free]; omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard_sdiff
  have hfree_eq : projFreeCoords H = Finset.univ.erase i₀ := by
    ext j
    have hj_mem : j ∈ ({i₀} : Finset (Fin n)) ↔ j ∈ Finset.univ \ projFreeCoords H :=
      hi₀ ▸ Iff.rfl
    simp only [Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_erase, ne_eq] at hj_mem ⊢
    tauto
  refine ⟨i₀, b i₀, ?_⟩
  rw [hH_eq, hfree_eq]
  ext x
  simp only [mem_projSubcube, Finset.mem_erase, Finset.mem_univ, and_true, not_not]
  exact ⟨fun hx j hj ↦ (hx j hj).trans (congrArg b hj),
    fun hx j hj ↦ (hx j hj).trans (congrArg b hj.symm)⟩

private theorem prob_odd_forall_proj_exists_infected_outside_ge_of_odd {n k : ℕ}
    (hn : 100000 ≤ n) (hk : 2 ≤ k) (hodd : n % 2 = 1) {p : unitInterval}
    (hp : pUpper n k ≤ (p : ℝ)) :
    1 - (n : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 4) ≤
      (bernoulliHomMeasure (Fin n → Fin k) p).real
        {ω | ∀ H : Finset (Fin n → Fin k),
          IsProjection n k H → projDim H = 2 * lCrit n → ∃ v ∈ infectedSet ω, v ∉ H} := by
  let μ := bernoulliHomMeasure (Fin n → Fin k) p
  let bad : Set ((Fin n → Fin k) → Bool) :=
    {ω | ∃ H : Finset (Fin n → Fin k),
      IsProjection n k H ∧ projDim H = 2 * lCrit n ∧ Disjoint (infectedSet ω) (Finset.univ \ H)}
  have hbad_compl : badᶜ =
      {ω | ∀ H : Finset (Fin n → Fin k),
        IsProjection n k H → projDim H = 2 * lCrit n → ∃ v ∈ infectedSet ω, v ∉ H} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, bad, not_exists, not_and,
      Finset.not_disjoint_iff, Finset.mem_sdiff, Finset.mem_univ, true_and]
  have hbad_meas : MeasurableSet bad := by rw [measurableSpace_pi_bool_eq_top]; trivial
  have hbad_sub : bad ⊆ ⋃ q ∈ (Finset.univ : Finset (Fin n × Fin k)),
      {ω | Disjoint (infectedSet ω)
        (Finset.univ \ projSubcube (Finset.univ.erase q.1) (fun _ ↦ q.2))} := by
    intro ω ⟨H, hH, hdim, hdisj⟩
    obtain ⟨i₀, a, rfl⟩ := isProjection_codim_one_eq hk hodd hH hdim
    exact Set.mem_iUnion₂.mpr ⟨(i₀, a), Finset.mem_univ _, hdisj⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hk_two : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn_sq_le : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ ((n : ℝ) / 4) := by
    have hnat : ((n ^ 2 : ℕ) : ℝ) ≤ ((2 ^ (n / 4) : ℕ) : ℝ) := by
      exact_mod_cast nat_sq_le_two_pow_div_4 hn
    push_cast at hnat
    refine hnat.trans ?_
    rw [← Real.rpow_natCast (2 : ℝ) (n / 4)]
    have hdiv : ((n / 4 : ℕ) : ℝ) ≤ (n : ℝ) / 4 := by
      have hr : ((n / 4 : ℕ) : ℝ) * 4 ≤ (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self n 4
      linarith
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv
  have hterm_le : ∀ q : Fin n × Fin k,
      μ.real {ω | Disjoint (infectedSet ω)
        (Finset.univ \ projSubcube (Finset.univ.erase q.1) (fun _ ↦ q.2))} ≤
        (k : ℝ)⁻¹ * (2 : ℝ) ^ (-((n : ℝ) / 4)) := by
    intro q
    let B := Finset.univ \ projSubcube (Finset.univ.erase q.1) (fun _ ↦ q.2)
    have hB_card : k ^ (n - 1) ≤ B.card := by
      have hcard_erase : (Finset.univ.erase q.1).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ q.1), Finset.card_univ, Fintype.card_fin]
      have hcard_B : B.card = k ^ n - k ^ (n - 1) := by
        dsimp only [B]
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, card_projSubcube, hcard_erase]
      rw [hcard_B, show k ^ n = k * k ^ (n - 1) by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
      calc k ^ (n - 1) = 1 * k ^ (n - 1) := (one_mul _).symm
        _ ≤ (k - 1) * k ^ (n - 1) := Nat.mul_le_mul_right _ (by omega)
        _ = k * k ^ (n - 1) - k ^ (n - 1) := by rw [Nat.sub_mul, one_mul]
    have hprob := bernoulliHomMeasure_real_disjoint_infectedSet p B
    have hexp_bound : (1 - (p : ℝ)) ^ B.card ≤ Real.exp (-((p : ℝ) * (k : ℝ) ^ (n - 1))) := by
      have h1p_exp : 1 - (p : ℝ) ≤ Real.exp (-(p : ℝ)) := by
        linarith [Real.add_one_le_exp (-(p : ℝ))]
      have hpow : (1 - (p : ℝ)) ^ B.card ≤ Real.exp (-((B.card : ℝ) * (p : ℝ))) :=
        (pow_le_pow_left₀ (sub_nonneg.mpr p.2.2) h1p_exp B.card).trans_eq
          (by rw [← Real.exp_nat_mul]; ring_nf)
      refine hpow.trans (Real.exp_le_exp.mpr ?_)
      have hB_r : (k : ℝ) ^ (n - 1) ≤ (B.card : ℝ) := by exact_mod_cast hB_card
      have hp0 : 0 ≤ (p : ℝ) := p.2.1
      nlinarith
    have hpk_ge : (k : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 4) ≤ (p : ℝ) * (k : ℝ) ^ (n - 1) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hp (by positivity))
      rw [pUpper_def, pLower_def]
      have hk_prod : (k : ℝ) ^ (-2 * Real.sqrt n + 1) * (k : ℝ) ^ (n - 1) =
          (k : ℝ) ^ ((n : ℝ) - 2 * Real.sqrt n) := by
        rw [← Real.rpow_natCast (k : ℝ) (n - 1), ← Real.rpow_add (by positivity)]
        congr 1; rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
      have hsq_ge : (100 : ℝ) ≤ Real.sqrt n := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100)]
        exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : (100 : ℕ) ^ 2 ≤ n))
      have hsqrt_le : Real.sqrt n ≤ (n : ℝ) / 100 := by
        have hsq := mul_le_mul_of_nonneg_right hsq_ge (Real.sqrt_nonneg n)
        rw [Real.mul_self_sqrt (Nat.cast_nonneg n)] at hsq; linarith
      have hn_r : (100000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hk_exp : (k : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2) ≤
          (k : ℝ) ^ ((n : ℝ) - 2 * Real.sqrt n) := by
        have h1 : (k : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2) ≤ (k : ℝ) ^ (1 + (n : ℝ) / 2) := by
          rw [Real.rpow_add (by positivity), Real.rpow_one]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by norm_num) hk_two (by positivity)) (by positivity)
        exact h1.trans (Real.rpow_le_rpow_of_exponent_le hk_one (by linarith))
      have hn2_pow :
          (2 : ℝ) ^ ((n : ℝ) / 4) ≤ 200 * (n : ℝ) ^ (-2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2) := by
        have h1 : (n : ℝ) ^ (-2 : ℝ) = ((n : ℝ) ^ 2)⁻¹ := by
          rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_neg hn_pos.le]; norm_num
        rw [h1, show (n : ℝ) / 2 = (n : ℝ) / 4 + (n : ℝ) / 4 by ring, Real.rpow_add (by norm_num)]
        have h2pos : 0 ≤ (2 : ℝ) ^ ((n : ℝ) / 4) := by positivity
        have h200 : (n : ℝ) ^ 2 ≤ 200 * (2 : ℝ) ^ ((n : ℝ) / 4) := by linarith
        have hinv_le : (1 : ℝ) ≤ 200 * ((n : ℝ) ^ 2)⁻¹ * (2 : ℝ) ^ ((n : ℝ) / 4) := by
          rw [mul_assoc, mul_comm (((n : ℝ) ^ 2)⁻¹) _, ← mul_assoc, ← div_eq_mul_inv,
            le_div_iff₀ (sq_pos_of_pos hn_pos)]
          linarith
        calc (2 : ℝ) ^ ((n : ℝ) / 4) = 1 * (2 : ℝ) ^ ((n : ℝ) / 4) := (one_mul _).symm
          _ ≤ (200 * ((n : ℝ) ^ 2)⁻¹ * (2 : ℝ) ^ ((n : ℝ) / 4)) * (2 : ℝ) ^ ((n : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right hinv_le h2pos
          _ = 200 * ((n : ℝ) ^ 2)⁻¹ * ((2 : ℝ) ^ ((n : ℝ) / 4) * (2 : ℝ) ^ ((n : ℝ) / 4)) := by
            ring
      calc (k : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 4)
          ≤ (k : ℝ) * (200 * (n : ℝ) ^ (-2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hn2_pow (by positivity)
        _ = 200 * (n : ℝ) ^ (-2 : ℝ) * ((k : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2)) := by ring
        _ ≤ 200 * (n : ℝ) ^ (-2 : ℝ) * (k : ℝ) ^ ((n : ℝ) - 2 * Real.sqrt n) :=
          mul_le_mul_of_nonneg_left hk_exp (by positivity)
        _ = 200 * ((n : ℝ) ^ (-2 : ℝ) * (k : ℝ) ^ (-2 * Real.sqrt n + 1)) *
            (k : ℝ) ^ (n - 1) := by rw [← hk_prod]; ring
    have hexp_inv : Real.exp (-((p : ℝ) * (k : ℝ) ^ (n - 1))) ≤
        (k : ℝ)⁻¹ * (2 : ℝ) ^ (-((n : ℝ) / 4)) := by
      let x := (p : ℝ) * (k : ℝ) ^ (n - 1)
      have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hpk_ge
      rw [Real.exp_neg]
      have hinv1 : (Real.exp x)⁻¹ ≤ x⁻¹ := inv_anti₀ hx_pos (by linarith [Real.add_one_le_exp x])
      have hinv2 : x⁻¹ ≤ ((k : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 4))⁻¹ :=
        inv_anti₀ (by positivity) hpk_ge
      exact (hinv1.trans hinv2).trans_eq (by rw [mul_inv, Real.rpow_neg (by norm_num)])
    exact hprob.trans_le (hexp_bound.trans hexp_inv)
  have hbad_le : μ.real bad ≤ (n : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 4) := by
    have h1 := measureReal_mono hbad_sub (measure_ne_top μ _)
    have h2 : μ.real (⋃ q ∈ (Finset.univ : Finset (Fin n × Fin k)),
          {ω | Disjoint (infectedSet ω)
            (Finset.univ \ projSubcube (Finset.univ.erase q.1) (fun _ ↦ q.2))}) ≤
        ∑ q : Fin n × Fin k, μ.real {ω | Disjoint (infectedSet ω)
          (Finset.univ \ projSubcube (Finset.univ.erase q.1) (fun _ ↦ q.2))} :=
      measureReal_biUnion_finset_le _ _
    have h3 : ∑ q : Fin n × Fin k, μ.real {ω | Disjoint (infectedSet ω)
          (Finset.univ \ projSubcube (Finset.univ.erase q.1) (fun _ ↦ q.2))} ≤
        ∑ _q : Fin n × Fin k, (k : ℝ)⁻¹ * (2 : ℝ) ^ (-((n : ℝ) / 4)) :=
      Finset.sum_le_sum fun q _ ↦ hterm_le q
    refine (h1.trans h2).trans (h3.trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, Real.rpow_neg (by norm_num)]
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    field_simp [hk_ne]
  rw [← hbad_compl, measureReal_compl hbad_meas]
  have huniv : μ.real Set.univ = 1 := by simp [Measure.real]
  rw [huniv]; linarith

/-- Non-asymptotic uniform bound for `\label{lem:odd_case_distinction}` (`n = 2 * m + 1`). -/
theorem prob_odd_forall_proj_exists_infected_outside_ge {m k : ℕ} (hm : 50000 ≤ m) (hk : 2 ≤ k)
    {p : unitInterval} (hp : pUpper (2 * m + 1) k ≤ (p : ℝ)) :
    1 - ((2 * m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 4) ≤
      (bernoulliHomMeasure (Fin (2 * m + 1) → Fin k) p).real
        {ω | ∀ H : Finset (Fin (2 * m + 1) → Fin k),
          IsProjection (2 * m + 1) k H → projDim H = 2 * m → ∃ v ∈ infectedSet ω, v ∉ H} := by
  have hl : 2 * lCrit (2 * m + 1) = 2 * m := by rw [lCrit_def]; omega
  simpa only [hl] using prob_odd_forall_proj_exists_infected_outside_ge_of_odd
    (n := 2 * m + 1) (by omega) hk (by omega) hp

private theorem tendsto_rpow_div_two_pow_div_four :
    Tendsto (fun x : ℝ ↦ x / (2 : ℝ) ^ (x / 4)) atTop (𝓝 0) := by
  have htop : Tendsto (fun x : ℝ ↦ x ^ (-(1 : ℕ) : ℝ) * (2 : ℝ) ^ ((1 / 4 : ℝ) * x))
      atTop atTop :=
    tendsto_rpow_neg_mul_base_rpow (b := 2) (c := 1 / 4) (by norm_num) (by norm_num) 1
  refine (tendsto_inv_atTop_zero.comp htop).congr' (eventually_atTop.mpr ⟨1, fun x hx ↦ ?_⟩)
  dsimp only [Function.comp_def]
  have hx_pos : 0 < x := by linarith
  have hexp : -(1 : ℕ) = (-1 : ℝ) := by norm_num
  rw [mul_inv, hexp, ← Real.rpow_neg hx_pos.le, neg_neg, Real.rpow_one,
    show (1 / 4 : ℝ) * x = x / 4 by ring, ← div_eq_mul_inv]

/-- **Lemma**: for `n = 2 * m + 1`, whp every projection of
dimension `2 * m` has at least one initially infected vertex outside it. -/
theorem lem_odd_case_distinction {k : ℕ → ℕ} (hk : ∀ᶠ m in atTop, 2 ≤ k m)
    {p : ℕ → unitInterval} (hp : ∀ᶠ m in atTop, pUpper (2 * m + 1) (k m) ≤ (p m : ℝ)) :
    Tendsto (fun m ↦ (bernoulliHomMeasure (Fin (2 * m + 1) → Fin (k m)) (p m)).real
      {ω | ∀ H : Finset (Fin (2 * m + 1) → Fin (k m)),
        IsProjection (2 * m + 1) (k m) H → projDim H = 2 * m → ∃ v ∈ infectedSet ω, v ∉ H})
      atTop (𝓝 1) := by
  have hcast : Tendsto (fun m : ℕ ↦ ((2 * m + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun m ↦ show m ≤ 2 * m + 1 by omega) tendsto_id)
  have herr_sub : Tendsto (fun m ↦
      1 - ((2 * m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 4)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_rpow_div_two_pow_div_four.comp hcast)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' herr_sub tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [Filter.eventually_ge_atTop 50000, hk, hp] with m hm hk_m hp_m
  exact prob_odd_forall_proj_exists_infected_outside_ge hm hk_m hp_m

end OddCaseDistinction

section MainUpperThreshold

private theorem isNeighborPercolating_of_even_internallySpanned {n k : ℕ} (hk : 2 ≤ k)
    (heven : n % 2 = 0) {ω : (Fin n → Fin k) → Bool} {H : Finset (Fin n → Fin k)}
    (hH : IsProjection n k H) (hdim : projDim H = 2 * lCrit n)
    (hspan : IsInternallySpanned (uniformHammingGraph n k) 2 (infectedSet ω) H) :
    (uniformHammingGraph n k).IsNeighborPercolating 2 (infectedSet ω) := by
  have hk1 : 1 ≤ k := by omega
  have hdim_univ : projDim (Finset.univ : Finset (Fin n → Fin k)) = n := by
    have huniv : (Finset.univ : Finset (Fin n → Fin k)) =
        projSubcube Finset.univ (fun _ ↦ ⟨0, hk1⟩) := by ext x; simp
    rw [huniv, projDim_projSubcube hk, Finset.card_univ, Fintype.card_fin]
  have hdim_eq : projDim H = projDim (Finset.univ : Finset (Fin n → Fin k)) := by
    rw [hdim, hdim_univ, lCrit_def]; omega
  have hH_univ : H = Finset.univ :=
    hH.eq_of_subset_of_projDim_eq hk (isProjection_univ n hk1) (Finset.subset_univ H) hdim_eq
  rw [isNeighborPercolating_iff_bpClosure_eq_univ]
  rw [isInternallySpanned_iff, hH_univ, Finset.inter_univ] at hspan
  exact hspan.symm

private theorem isNeighborPercolating_of_odd_internallySpanned {n k : ℕ} (hk : 2 ≤ k)
    (hodd : n % 2 = 1) {ω : (Fin n → Fin k) → Bool} {H : Finset (Fin n → Fin k)}
    (hH : IsProjection n k H) (hdim : projDim H = 2 * lCrit n)
    (hspan : IsInternallySpanned (uniformHammingGraph n k) 2 (infectedSet ω) H)
    {v : Fin n → Fin k} (hv_inf : v ∈ infectedSet ω) (hv_out : v ∉ H) :
    (uniformHammingGraph n k).IsNeighborPercolating 2 (infectedSet ω) := by
  obtain ⟨i₀, a, rfl⟩ := isProjection_codim_one_eq hk hodd hH hdim
  let free := Finset.univ.erase i₀
  let base : Fin n → Fin k := fun _ ↦ a
  have hdiff_sub : Finset.univ.filter (fun i ↦ i ∉ free ∧ v i ≠ base i) ⊆ {i₀} := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hi ⊢
    exact by_contra fun hne ↦ hi.1 (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)
  have hdist : vertexSetDist (uniformHammingGraph n k) {v} (projSubcube free base) ≤ 2 := by
    rw [vertexSetDist_singleton_projSubcube]
    exact (Finset.card_le_card hdiff_sub).trans (by simp)
  have hi₀_in : i₀ ∈ Finset.univ.filter (fun i ↦ i ∉ free ∧ v i ≠ base i) := by
    have hdiff_ne : (Finset.univ.filter (fun i ↦ i ∉ free ∧ v i ≠ base i)).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hv_out
      refine mem_projSubcube.mpr fun i hi ↦ by_contra fun hne ↦ ?_
      have hmem : i ∈ Finset.univ.filter (fun j ↦ j ∉ free ∧ v j ≠ base j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi, hne⟩
      rw [hemp] at hmem; simp at hmem
    obtain ⟨j, hj⟩ := hdiff_ne
    exact (Finset.mem_singleton.mp (hdiff_sub hj)) ▸ hj
  have hfree_union : free ∪ Finset.univ.filter (fun i ↦ i ∉ free ∧ v i ≠ base i) =
      Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hi : i = i₀
    · exact Or.inr (hi ▸ hi₀_in)
    · exact Or.inl (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
  have hcl_univ :
      bpClosure (uniformHammingGraph n k) 2 (projSubcube free base ∪ {v}) = Finset.univ := by
    rw [bpClosure_projSubcube_union_singleton_eq v free base hdist, hfree_union]
    ext x; simp
  have hH_sub :
      projSubcube free base ⊆ bpClosure (uniformHammingGraph n k) 2 (infectedSet ω) := by
    rw [isInternallySpanned_iff] at hspan; conv_lhs => rw [hspan]
    exact bpClosure_mono (uniformHammingGraph n k) 2 Finset.inter_subset_left
  have hv_sub : {v} ⊆ bpClosure (uniformHammingGraph n k) 2 (infectedSet ω) :=
    Finset.singleton_subset_iff.mpr (subset_bpClosure (uniformHammingGraph n k) 2 _ hv_inf)
  have hcl_sub := (bpClosure_mono (uniformHammingGraph n k) 2
    (Finset.union_subset hH_sub hv_sub)).trans_eq (bpClosure_idem (uniformHammingGraph n k) 2 _)
  rw [hcl_univ] at hcl_sub
  rw [isNeighborPercolating_iff_bpClosure_eq_univ]
  exact Finset.Subset.antisymm (Finset.subset_univ _) hcl_sub

/-- Explicit uniform upper-threshold failure-probability bound `errUpper n` (`errUpper n → 0`). -/
noncomputable def errUpper (n : ℕ) : ℝ :=
  2 * (3 : ℝ) ^ 44 / expecRatioLower n + (n : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 4)

theorem errUpper_def (n : ℕ) :
    errUpper n =
      2 * (3 : ℝ) ^ 44 / expecRatioLower n + (n : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 4) := by
  unfold errUpper; rfl

theorem tendsto_errUpper : Tendsto errUpper atTop (𝓝 0) := by
  have h1 := tendsto_const_nhds.div_atTop tendsto_expecRatioLower (a := 2 * (3 : ℝ) ^ 44)
  have h2 := tendsto_rpow_div_two_pow_div_four.comp tendsto_natCast_atTop_atTop
  rw [show errUpper =
      fun n : ℕ ↦ 2 * (3 : ℝ) ^ 44 / expecRatioLower n + (n : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 4)
      from funext errUpper_def]
  simpa using h1.add h2

/-- Non-asymptotic uniform upper bound on percolation probability for ALL `k ≥ 2` and
`p ≥ pUpper n k` (no `k ≤ 2 ^ √n` hypothesis required). -/
theorem percolatesProb_ge_of_pUpper {n k : ℕ} (hn : 100000 ≤ n) (hk : 2 ≤ k)
    {p : unitInterval} (hp : pUpper n k ≤ (p : ℝ)) :
    1 - errUpper n ≤ percolatesProb n k p := by
  let μ := bernoulliHomMeasure (Fin n → Fin k) p
  let A : Set ((Fin n → Fin k) → Bool) :=
    {ω | ∃ H : Finset (Fin n → Fin k), IsProjection n k H ∧ projDim H = 2 * lCrit n ∧
      IsInternallySpanned (uniformHammingGraph n k) 2 (infectedSet ω) H}
  have hA := prob_exists_internallySpanned_proj_ge hn hk hp
  rw [percolatesProb_def, errUpper_def]
  rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
  · have hsub : A ⊆ percolatesEvent (uniformHammingGraph n k) 2 :=
      fun _ ⟨_, hH, hdim, hspan⟩ ↦
        mem_percolatesEvent.mpr (isNeighborPercolating_of_even_internallySpanned hk heven hH
          hdim hspan)
    exact (sub_le_sub_left (le_add_of_nonneg_right (by positivity)) 1).trans
      (hA.trans (measureReal_mono hsub))
  · let B : Set ((Fin n → Fin k) → Bool) :=
      {ω | ∀ H : Finset (Fin n → Fin k),
        IsProjection n k H → projDim H = 2 * lCrit n → ∃ v ∈ infectedSet ω, v ∉ H}
    have hB := prob_odd_forall_proj_exists_infected_outside_ge_of_odd hn hk hodd hp
    have hsub : A ∩ B ⊆ percolatesEvent (uniformHammingGraph n k) 2 := by
      intro ω ⟨⟨H, hH, hdim, hspan⟩, hωB⟩
      obtain ⟨v, hv_inf, hv_out⟩ := hωB H hH hdim
      exact mem_percolatesEvent.mpr
        (isNeighborPercolating_of_odd_internallySpanned hk hodd hH hdim hspan hv_inf hv_out)
    have hA_meas : MeasurableSet A := by rw [measurableSpace_pi_bool_eq_top]; trivial
    have hB_meas : MeasurableSet B := by rw [measurableSpace_pi_bool_eq_top]; trivial
    have hcompl_le : μ.real (A ∩ B)ᶜ ≤ μ.real Aᶜ + μ.real Bᶜ := by
      rw [Set.compl_inter A B]; exact measureReal_union_le Aᶜ Bᶜ
    have huniv : μ.real Set.univ = 1 := by simp [Measure.real]
    rw [measureReal_compl (hA_meas.inter hB_meas), measureReal_compl hA_meas,
      measureReal_compl hB_meas, huniv] at hcompl_le
    linarith [measureReal_mono hsub (μ := μ)]

/-- Uniform `ε`-`N` form of **Theorem (`\label{thm:main:threshold}` (b))**. -/
theorem thm_main_threshold_upper_uniform :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, 2 ≤ k → ∀ p : unitInterval,
      pUpper n k ≤ (p : ℝ) → 1 - ε ≤ percolatesProb n k p := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (tendsto_errUpper.eventually (gt_mem_nhds hε))
  refine ⟨max N₀ 100000, fun n hn k hk p hp ↦ ?_⟩
  linarith [percolatesProb_ge_of_pUpper ((le_max_right N₀ 100000).trans hn) hk hp,
    hN₀ n ((le_max_left N₀ 100000).trans hn)]

/-- **Theorem (`\label{thm:main:threshold}` (b))**: for sequences `k n ≥ 2` and
`p n ≥ pUpper n (k n)` eventually in `n`, `percolatesProb n (k n) (p n) → 1` as `n → ∞`. -/
theorem thm_main_threshold_upper {k : ℕ → ℕ} (hk : ∀ᶠ n in atTop, 2 ≤ k n)
    {p : ℕ → unitInterval} (hp : ∀ᶠ n in atTop, pUpper n (k n) ≤ (p n : ℝ)) :
    Tendsto (fun n ↦ percolatesProb n (k n) (p n)) atTop (𝓝 1) := by
  have hlow : Tendsto (fun n ↦ 1 - errUpper n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub tendsto_errUpper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ by rw [percolatesProb_def]; exact measureReal_le_one)
  filter_upwards [Filter.eventually_ge_atTop 100000, hk, hp] with n hn hk_n hp_n
  exact percolatesProb_ge_of_pUpper hn hk_n hp_n

end MainUpperThreshold

end Papers.arxiv_2406_13341
