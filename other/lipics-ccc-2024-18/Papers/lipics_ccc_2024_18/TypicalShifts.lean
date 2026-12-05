module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harm Derksen, Peter Ivanov, Chin Ho Lee,
   Emanuele Viola, "Pseudorandomness, Symmetry, Smoothing: I", lipics-ccc-2024-18, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2024.18. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2024_18.Defs

import Papers.lipics_ccc_2024_18.KrawtchoukBounds
import Papers.lipics_ccc_2024_18.SmallBiasDistance
import Papers.lipics_ccc_2024_18.TypicalShiftsBase
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Typical Shifts Fool Symmetric Functions (Section 5, Theorem 14)

This module formalizes Section 5 (Theorem 14) of Derksen, Ivanov, Lee, and Viola
(LIPIcs CCC 2024, `doi:10.4230/LIPIcs.CCC.2024.18`):

- `typical_shift_fools_symmetric_sq` and `typical_shift_fools_symmetric_sqrt`: Section 5's
  exact threshold `t = (k n^3 / (2e))^(1/4)` (restoring the `√2` factor from Corollary 28 and the
  outer square root when passing from `𝔼[(...)^2]` to `𝔼[|...|]`), giving
  `𝔼 u, (𝔼[f(u + D)] - 𝔼[f(U)])^2 ≤ 12 * (2k / (en))^((k-1)/4)` and
  `𝔼 u, |𝔼[f(u + D)] - 𝔼[f(U)]| ≤ 4 * (2k / (en))^((k-1)/8)`.
- `typical_shift_fools_symmetric`: exact literal Theorem 14 bound using threshold `t = (61/100) n`
  with Corollary 28, Lemma 27, Corollary 16, and Corollary 18:
  `𝔼 u, |𝔼[f(u + D)] - 𝔼[f(U)]| ≤ 6 * (k / n)^((k-1)/4)`.
- `exists_theorem14_nonvacuous_witness`: explicit non-degenerate witness on `n = 4, k = 1`.
-/

public section

namespace Papers.lipics_ccc_2024_18

open Cslib Cslib.BitString Finset PaperLib.BooleanFunction
open scoped BigOperators ENNReal

private lemma expect_eq_sum {n : ℕ} (D : PMF (Fin n → Bool)) (f : (Fin n → Bool) → ℝ) :
    expect D f = ∑ x : Fin n → Bool, (D x).toReal * f x := rfl

private lemma prob_eq_expect {n : ℕ} (D : PMF (Fin n → Bool)) (P : (Fin n → Bool) → Prop)
    [DecidablePred P] : prob D P = expect D (fun x ↦ if P x then 1 else 0) := rfl

private lemma signSum_eq {n : ℕ} (x : Fin n → Bool) :
    signSum x = ∑ i : Fin n, signVal (x i) := rfl

private lemma exp_one_gt_two_point_seven : (2.7 : ℝ) < Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

private lemma exp_one_lt_two_point_seventy_two : Real.exp 1 < (2.72 : ℝ) := by
  linarith [Real.exp_one_lt_d9]

private lemma abs_expect_le_one {n : ℕ} (D : PMF (Fin n → Bool)) {f : (Fin n → Bool) → ℝ}
    (hf1 : ∀ x, |f x| ≤ 1) : |expect D f| ≤ 1 := by
  rw [expect_eq_sum]
  calc |∑ x : Fin n → Bool, (D x).toReal * f x|
      ≤ ∑ x : Fin n → Bool, |(D x).toReal * f x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : Fin n → Bool, (D x).toReal := sum_le_sum fun x _ ↦ by
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hf1 x)
    _ = 1 := sum_pmf_toReal D

private lemma sq_expect_le_expect_sq {n : ℕ} (D : PMF (Fin n → Bool)) (g : (Fin n → Bool) → ℝ) :
    (expect D g) ^ 2 ≤ expect D (fun x ↦ g x ^ 2) := by
  rw [expect_eq_sum, expect_eq_sum]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n → Bool))
    (fun x ↦ Real.sqrt (D x).toReal) (fun x ↦ Real.sqrt (D x).toReal * g x)
  have h1 : ∑ x : Fin n → Bool, Real.sqrt (D x).toReal * (Real.sqrt (D x).toReal * g x) =
      ∑ x : Fin n → Bool, (D x).toReal * g x := sum_congr rfl fun x _ ↦ by
    rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
  have h2 : ∑ x : Fin n → Bool, (Real.sqrt (D x).toReal) ^ 2 = 1 := by
    simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg, sum_pmf_toReal]
  have h3 : ∑ x : Fin n → Bool, (Real.sqrt (D x).toReal * g x) ^ 2 =
      ∑ x : Fin n → Bool, (D x).toReal * g x ^ 2 := sum_congr rfl fun x _ ↦ by
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  rwa [h1, h2, h3, one_mul] at hcs

/-! ### 4. Section 5 Theorem 14 (Squared Form and Square-Root Form at Exact Threshold) -/

private lemma theorem14_entropy_range_bound {n k l : ℕ} (hk2 : 2 ≤ k) (hkn : 2 * k + 1 < n)
    (hkl : k < l) (hl_low : n / 8 < l) (hl_high : l ≤ n / 2) {z : Fin n → Bool}
    (hz : (signSum z) ^ 2 ≤ Real.sqrt ((k : ℝ) * (n : ℝ) ^ 3 / (2 * Real.exp 1))) :
    |normKrawtchoukBar n l z| ≤
      10.5 * (2 * (k : ℝ) / (Real.exp 1 * (n : ℝ))) ^ (((k : ℝ) - 1) / 4) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hln : l ≤ n := by omega
  have hbase_le1 : 2 * (k : ℝ) / (Real.exp 1 * (n : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hkn' : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * k ≤ n)
    nlinarith [exp_one_gt_two_point_seven]
  have hs_le : (signSum z) ^ 2 / (n : ℝ) ^ 2 ≤
      Real.sqrt ((k : ℝ) / (2 * Real.exp 1 * (n : ℝ))) := by
    have h1 : Real.sqrt ((k : ℝ) * (n : ℝ) ^ 3 / (2 * Real.exp 1)) / (n : ℝ) ^ 2 =
        Real.sqrt ((k : ℝ) / (2 * Real.exp 1 * (n : ℝ))) := by
      have hn4 : (n : ℝ) ^ 2 = Real.sqrt ((n : ℝ) ^ 4) := by
        rw [show (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
      rw [hn4, ← Real.sqrt_div (by positivity)]
      congr 1; field_simp [hn_pos.ne']
    rw [← h1]
    exact div_le_div_of_nonneg_right hz (sq_nonneg _)
  have hl_half : (l : ℝ) / (n : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hn_pos]
    have : 2 * (l : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * l ≤ n)
    linarith
  have hk_half : (k : ℝ) / (n : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hn_pos]
    have : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * k ≤ n)
    linarith
  have hk_lt_l : (k : ℝ) / (n : ℝ) ≤ (l : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hkl.le) hn_pos.le
  have hl_ge_eighth : 1 / 8 ≤ (l : ℝ) / (n : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hn_pos]
    have h8l' : (n : ℝ) ≤ 8 * (l : ℝ) := by
      have : n / 8 + 1 ≤ l := hl_low
      exact_mod_cast (by omega : n ≤ 8 * l)
    linarith
  have hlog2_gt : (0.69314 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < (0.69315 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hpow_le : ∀ {a M : ℝ}, (0.0416 : ℝ) ≤ a - M / (4 * (2 / Real.exp 1)) →
      (∀ u : ℝ, 0 < u → u ≤ (2 / Real.exp 1) * (k : ℝ) / (n : ℝ) → -M ≤ u * Real.log u) →
      (2 : ℝ) ^ (-((n : ℝ) / 2) *
        (binEntropy2 ((l : ℝ) / (n : ℝ)) - (signSum z) ^ 2 / (n : ℝ) ^ 2)) ≤
        Real.exp (-a * (n : ℝ)) →
      |normKrawtchoukBar n l z| ≤
        10.5 * (2 * (k : ℝ) / (Real.exp 1 * (n : ℝ))) ^ (((k : ℝ) - 1) / 4) := by
    intro a M hgap hM h2exp
    set b : ℝ := M / (4 * (2 / Real.exp 1))
    have hmain := abs_normKrawtchoukBar_le_succ_mul_two_rpow_entropy (by omega : 0 < n) hln z
    have hgap_exp : ((n : ℝ) + 1) * Real.exp (-(a - b) * (n : ℝ)) ≤ 10.5 :=
      add_one_le_ten_point_five_mul_exp_gap hgap
    have hexp_split : Real.exp (-a * (n : ℝ)) =
        Real.exp (-(a - b) * (n : ℝ)) * Real.exp (-b * (n : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hrpow_ge : Real.exp (-b * (n : ℝ)) ≤
        (2 * (k : ℝ) / (Real.exp 1 * (n : ℝ))) ^ ((k : ℝ) / 4) := by
      have hne := neg_rpow_ge_exp_of_bound (by omega : 1 ≤ k) (by omega : 1 ≤ n)
        (by positivity : 0 < 2 / Real.exp 1) hM
      have h1 : (2 / Real.exp 1) * (k : ℝ) / (n : ℝ) = 2 * (k : ℝ) / (Real.exp 1 * (n : ℝ)) := by
        ring
      have h2 : -((n : ℝ) * M / (4 * (2 / Real.exp 1))) = -b * (n : ℝ) := by
        dsimp only [b]; ring
      rwa [h1, h2] at hne
    have hk_mono : (2 * (k : ℝ) / (Real.exp 1 * (n : ℝ))) ^ ((k : ℝ) / 4) ≤
        (2 * (k : ℝ) / (Real.exp 1 * (n : ℝ))) ^ (((k : ℝ) - 1) / 4) :=
      Real.rpow_le_rpow_of_exponent_ge (by positivity) hbase_le1 (by linarith)
    calc |normKrawtchoukBar n l z|
        ≤ ((n : ℝ) + 1) * (2 : ℝ) ^ (-((n : ℝ) / 2) *
            (binEntropy2 ((l : ℝ) / (n : ℝ)) - (signSum z) ^ 2 / (n : ℝ) ^ 2)) := hmain
      _ ≤ ((n : ℝ) + 1) * Real.exp (-a * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left h2exp (by positivity)
      _ = (((n : ℝ) + 1) * Real.exp (-(a - b) * (n : ℝ))) * Real.exp (-b * (n : ℝ)) := by
          rw [hexp_split]; ring
      _ ≤ 10.5 * (2 * (k : ℝ) / (Real.exp 1 * (n : ℝ))) ^ (((k : ℝ) - 1) / 4) :=
          mul_le_mul hgap_exp (hrpow_ge.trans hk_mono) (Real.exp_pos _).le (by norm_num)
  by_cases h7 : 7 * k ≤ n
  · have hH : (0.54 : ℝ) < binEntropy2 ((l : ℝ) / (n : ℝ)) := lt_of_lt_of_le
      binEntropy2_one_eighth_gt (binEntropy2_monotoneOn ⟨by norm_num, by norm_num⟩
        ⟨div_nonneg (Nat.cast_nonneg l) hn_pos.le, hl_half⟩ hl_ge_eighth)
    have hs : (signSum z) ^ 2 / (n : ℝ) ^ 2 ≤ (0.163 : ℝ) := by
      refine hs_le.trans (Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩)
      have hkn7 : (k : ℝ) / (n : ℝ) ≤ 1 / 7 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num)]
        have : 7 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h7
        linarith
      have he : (2.7 : ℝ) ≤ Real.exp 1 := exp_one_gt_two_point_seven.le
      have hdiv : (k : ℝ) / (2 * Real.exp 1 * (n : ℝ)) ≤ 1 / (14 * 2.7) := by
        calc (k : ℝ) / (2 * Real.exp 1 * (n : ℝ))
            = ((k : ℝ) / (n : ℝ)) / (2 * Real.exp 1) := by ring
          _ ≤ (1 / 7) / (2 * 2.7) := div_le_div₀ (by norm_num) hkn7 (by norm_num) (by linarith)
          _ = 1 / (14 * 2.7) := by ring
      linarith
    have hexp_bd : (2 : ℝ) ^ (-((n : ℝ) / 2) *
        (binEntropy2 ((l : ℝ) / (n : ℝ)) - (signSum z) ^ 2 / (n : ℝ) ^ 2)) ≤
        Real.exp (-(0.1306 : ℝ) * (n : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine Real.exp_le_exp.mpr ?_
      have hdiff :
          (0.377 : ℝ) ≤ binEntropy2 ((l : ℝ) / (n : ℝ)) - (signSum z) ^ 2 / (n : ℝ) ^ 2 := by
        linarith
      have hprod : (0.69314 : ℝ) * 0.377 ≤
          Real.log 2 * (binEntropy2 ((l : ℝ) / (n : ℝ)) - (signSum z) ^ 2 / (n : ℝ) ^ 2) :=
        mul_le_mul hlog2_gt.le hdiff (by norm_num) (by linarith)
      nlinarith
    have hlog72 : Real.log (7 / 2 : ℝ) ≤ (1.45 : ℝ) := by
      have heq : (7 / 2 : ℝ) = 2 * (7 / 4) := by norm_num
      have h1 : Real.log (7 / 4 : ℝ) ≤ 3 / 4 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7 / 4)
        linarith
      rw [heq, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    have hM : ∀ u : ℝ, 0 < u → u ≤ (2 / Real.exp 1) * (k : ℝ) / (n : ℝ) →
        -(2 * (1 + 1.45) / (7 * Real.exp 1)) ≤ u * Real.log u := by
      intro u hu hub
      have hub' : u ≤ 2 / (7 * Real.exp 1) := by
        have hkn7 : (k : ℝ) / (n : ℝ) ≤ 1 / 7 := by
          rw [div_le_div_iff₀ hn_pos (by norm_num)]
          have : 7 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h7
          linarith
        calc u ≤ (2 / Real.exp 1) * ((k : ℝ) / (n : ℝ)) := by rwa [← mul_div_assoc]
          _ ≤ (2 / Real.exp 1) * (1 / 7) := mul_le_mul_of_nonneg_left hkn7 (by positivity)
          _ = 2 / (7 * Real.exp 1) := by ring
      have hb_le : 2 / (7 * Real.exp 1) ≤ 1 / Real.exp 1 := by
        rw [div_le_div_iff₀ (by positivity) (Real.exp_pos 1)]; linarith [Real.exp_pos 1]
      have hge := mul_log_ge_of_le_inv_exp hu hb_le hub'
      have hlog : Real.log (2 / (7 * Real.exp 1)) = - Real.log (7 / 2 : ℝ) - 1 := by
        rw [show 2 / (7 * Real.exp 1) = ((7 / 2 : ℝ) * Real.exp 1)⁻¹ by ring, Real.log_inv,
          Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
        ring
      rw [hlog] at hge
      have h1 : -(2 * (1 + 1.45) / (7 * Real.exp 1)) ≤
          2 / (7 * Real.exp 1) * (-Real.log (7 / 2) - 1) := by
        have : -Real.log (7 / 2) - 1 ≥ -(1 + 1.45) := by linarith
        calc -(2 * (1 + 1.45) / (7 * Real.exp 1))
            = 2 / (7 * Real.exp 1) * -(1 + 1.45) := by ring
          _ ≤ 2 / (7 * Real.exp 1) * (-Real.log (7 / 2) - 1) :=
              mul_le_mul_of_nonneg_left this (by positivity)
      exact h1.trans hge
    have hgap : (0.0416 : ℝ) ≤
        0.1306 - (2 * (1 + 1.45) / (7 * Real.exp 1)) / (4 * (2 / Real.exp 1)) := by
      have hsimp : (2 * (1 + 1.45) / (7 * Real.exp 1)) / (4 * (2 / Real.exp 1)) =
          (2.45 : ℝ) / 28 := by
        field_simp [(Real.exp_pos 1).ne']; ring
      rw [hsimp]; norm_num
    exact hpow_le hgap hM hexp_bd
  · push Not at h7
    by_cases h5 : 5 * k ≤ n
    · have hH : (0.591 : ℝ) < binEntropy2 ((l : ℝ) / (n : ℝ)) := lt_of_lt_of_le
        binEntropy2_one_seventh_gt (binEntropy2_monotoneOn ⟨by norm_num, by norm_num⟩
          ⟨div_nonneg (Nat.cast_nonneg l) hn_pos.le, hl_half⟩ (by
            have h1 : 1 / 7 ≤ (k : ℝ) / (n : ℝ) := by
              rw [div_le_div_iff₀ (by norm_num) hn_pos]
              have : (n : ℝ) ≤ 7 * (k : ℝ) := by exact_mod_cast h7.le
              linarith
            exact h1.trans hk_lt_l))
      have hs : (signSum z) ^ 2 / (n : ℝ) ^ 2 ≤ (0.1925 : ℝ) := by
        refine hs_le.trans (Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩)
        have hkn5 : (k : ℝ) / (n : ℝ) ≤ 1 / 5 := by
          rw [div_le_div_iff₀ hn_pos (by norm_num)]
          have : 5 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h5
          linarith
        have hdiv : (k : ℝ) / (2 * Real.exp 1 * (n : ℝ)) ≤ 1 / (10 * 2.7) := by
          calc (k : ℝ) / (2 * Real.exp 1 * (n : ℝ))
              = ((k : ℝ) / (n : ℝ)) / (2 * Real.exp 1) := by ring
            _ ≤ (1 / 5) / (2 * 2.7) :=
                div_le_div₀ (by norm_num) hkn5 (by norm_num)
                  (by linarith [exp_one_gt_two_point_seven])
            _ = 1 / (10 * 2.7) := by ring
        linarith
      have hexp_bd : (2 : ℝ) ^ (-((n : ℝ) / 2) *
          (binEntropy2 ((l : ℝ) / (n : ℝ)) - (signSum z) ^ 2 / (n : ℝ) ^ 2)) ≤
          Real.exp (-(0.1380 : ℝ) * (n : ℝ)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        refine Real.exp_le_exp.mpr ?_
        have hdiff :
            (0.3985 : ℝ) ≤ binEntropy2 ((l : ℝ) / (n : ℝ)) - (signSum z) ^ 2 / (n : ℝ) ^ 2 := by
          linarith
        have hprod : (0.69314 : ℝ) * 0.3985 ≤
            Real.log 2 * (binEntropy2 ((l : ℝ) / (n : ℝ)) - (signSum z) ^ 2 / (n : ℝ) ^ 2) :=
          mul_le_mul hlog2_gt.le hdiff (by norm_num) (by linarith)
        nlinarith
      have hlog52 : Real.log (5 / 2 : ℝ) ≤ (0.9232 : ℝ) := by
        have h54 : Real.log (5 / 4 : ℝ) ≤ 0.23 := by
          rw [Real.log_le_iff_le_exp (by norm_num)]
          have hsum3 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.23) 3
          norm_num [Finset.sum_range_succ, Nat.factorial] at hsum3 ⊢
          linarith
        have heq : (5 / 2 : ℝ) = 2 * (5 / 4) := by norm_num
        rw [heq, Real.log_mul (by norm_num) (by norm_num)]
        linarith
      have hM : ∀ u : ℝ, 0 < u → u ≤ (2 / Real.exp 1) * (k : ℝ) / (n : ℝ) →
          -(2 * (1 + 0.9232) / (5 * Real.exp 1)) ≤ u * Real.log u := by
        intro u hu hub
        have hub' : u ≤ 2 / (5 * Real.exp 1) := by
          have hkn5 : (k : ℝ) / (n : ℝ) ≤ 1 / 5 := by
            rw [div_le_div_iff₀ hn_pos (by norm_num)]
            have : 5 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h5
            linarith
          calc u ≤ (2 / Real.exp 1) * ((k : ℝ) / (n : ℝ)) := by rwa [← mul_div_assoc]
            _ ≤ (2 / Real.exp 1) * (1 / 5) := mul_le_mul_of_nonneg_left hkn5 (by positivity)
            _ = 2 / (5 * Real.exp 1) := by ring
        have hb_le : 2 / (5 * Real.exp 1) ≤ 1 / Real.exp 1 := by
          rw [div_le_div_iff₀ (by positivity) (Real.exp_pos 1)]; linarith [Real.exp_pos 1]
        have hge := mul_log_ge_of_le_inv_exp hu hb_le hub'
        have hlog : Real.log (2 / (5 * Real.exp 1)) = - Real.log (5 / 2 : ℝ) - 1 := by
          rw [show 2 / (5 * Real.exp 1) = ((5 / 2 : ℝ) * Real.exp 1)⁻¹ by ring, Real.log_inv,
            Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
          ring
        rw [hlog] at hge
        have h1 : -(2 * (1 + 0.9232) / (5 * Real.exp 1)) ≤
            2 / (5 * Real.exp 1) * (-Real.log (5 / 2) - 1) := by
          have : -Real.log (5 / 2) - 1 ≥ -(1 + 0.9232) := by linarith
          calc -(2 * (1 + 0.9232) / (5 * Real.exp 1))
              = 2 / (5 * Real.exp 1) * -(1 + 0.9232) := by ring
            _ ≤ 2 / (5 * Real.exp 1) * (-Real.log (5 / 2) - 1) :=
                mul_le_mul_of_nonneg_left this (by positivity)
        exact h1.trans hge
      have hgap : (0.0416 : ℝ) ≤
          0.1380 - (2 * (1 + 0.9232) / (5 * Real.exp 1)) / (4 * (2 / Real.exp 1)) := by
        have hsimp : (2 * (1 + 0.9232) / (5 * Real.exp 1)) / (4 * (2 / Real.exp 1)) =
            (1.9232 : ℝ) / 20 := by
          field_simp [(Real.exp_pos 1).ne']; ring
        rw [hsimp]; norm_num
      exact hpow_le hgap hM hexp_bd
    · push Not at h5
      by_cases h4 : 4 * k ≤ n
      · have hH : (0.72 : ℝ) < binEntropy2 ((l : ℝ) / (n : ℝ)) := lt_of_lt_of_le
          binEntropy2_one_fifth_gt (binEntropy2_monotoneOn ⟨by norm_num, by norm_num⟩
            ⟨div_nonneg (Nat.cast_nonneg l) hn_pos.le, hl_half⟩ (by
              have h1 : 1 / 5 ≤ (k : ℝ) / (n : ℝ) := by
                rw [div_le_div_iff₀ (by norm_num) hn_pos]
                have : (n : ℝ) ≤ 5 * (k : ℝ) := by exact_mod_cast h5.le
                linarith
              exact h1.trans hk_lt_l))
        have hs : (signSum z) ^ 2 / (n : ℝ) ^ 2 ≤ (0.216 : ℝ) := by
          refine hs_le.trans (Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩)
          have hkn4 : (k : ℝ) / (n : ℝ) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ hn_pos (by norm_num)]
            have : 4 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4
            linarith
          have hdiv : (k : ℝ) / (2 * Real.exp 1 * (n : ℝ)) ≤ 1 / (8 * 2.7) := by
            calc (k : ℝ) / (2 * Real.exp 1 * (n : ℝ))
                = ((k : ℝ) / (n : ℝ)) / (2 * Real.exp 1) := by ring
              _ ≤ (1 / 4) / (2 * 2.7) :=
                  div_le_div₀ (by norm_num) hkn4 (by norm_num)
                    (by linarith [exp_one_gt_two_point_seven])
              _ = 1 / (8 * 2.7) := by ring
          linarith
        have hexp_bd : (2 : ℝ) ^ (-((n : ℝ) / 2) *
            (binEntropy2 ((l : ℝ) / (n : ℝ)) - (signSum z) ^ 2 / (n : ℝ) ^ 2)) ≤
            Real.exp (-(0.1746 : ℝ) * (n : ℝ)) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          refine Real.exp_le_exp.mpr ?_
          have hdiff :
              (0.504 : ℝ) ≤ binEntropy2 ((l : ℝ) / (n : ℝ)) - (signSum z) ^ 2 / (n : ℝ) ^ 2 := by
            linarith
          have hprod : (0.69314 : ℝ) * 0.504 ≤
              Real.log 2 * (binEntropy2 ((l : ℝ) / (n : ℝ)) - (signSum z) ^ 2 / (n : ℝ) ^ 2) :=
            mul_le_mul hlog2_gt.le hdiff (by norm_num) (by linarith)
          nlinarith
        have hM : ∀ u : ℝ, 0 < u → u ≤ (2 / Real.exp 1) * (k : ℝ) / (n : ℝ) →
            -((1 + 0.6932) / (2 * Real.exp 1)) ≤ u * Real.log u := by
          intro u hu hub
          have hub' : u ≤ 1 / (2 * Real.exp 1) := by
            have hkn4 : (k : ℝ) / (n : ℝ) ≤ 1 / 4 := by
              rw [div_le_div_iff₀ hn_pos (by norm_num)]
              have : 4 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4
              linarith
            calc u ≤ (2 / Real.exp 1) * ((k : ℝ) / (n : ℝ)) := by rwa [← mul_div_assoc]
              _ ≤ (2 / Real.exp 1) * (1 / 4) := mul_le_mul_of_nonneg_left hkn4 (by positivity)
              _ = 1 / (2 * Real.exp 1) := by ring
          have hb_le : 1 / (2 * Real.exp 1) ≤ 1 / Real.exp 1 := by
            rw [div_le_div_iff₀ (by positivity) (Real.exp_pos 1)]; linarith [Real.exp_pos 1]
          have hge := mul_log_ge_of_le_inv_exp hu hb_le hub'
          have hlog : Real.log (1 / (2 * Real.exp 1)) = - Real.log 2 - 1 := by
            rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (Real.exp_pos 1).ne',
              Real.log_exp]
            ring
          rw [hlog] at hge
          have h1 : -((1 + 0.6932) / (2 * Real.exp 1)) ≤
              1 / (2 * Real.exp 1) * (-Real.log 2 - 1) := by
            have : -Real.log 2 - 1 ≥ -(1 + 0.6932) := by linarith
            calc -((1 + 0.6932) / (2 * Real.exp 1))
                = 1 / (2 * Real.exp 1) * -(1 + 0.6932) := by ring
              _ ≤ 1 / (2 * Real.exp 1) * (-Real.log 2 - 1) :=
                  mul_le_mul_of_nonneg_left this (by positivity)
          exact h1.trans hge
        have hgap : (0.0416 : ℝ) ≤
            0.1746 - ((1 + 0.6932) / (2 * Real.exp 1)) / (4 * (2 / Real.exp 1)) := by
          have hsimp : ((1 + 0.6932) / (2 * Real.exp 1)) / (4 * (2 / Real.exp 1)) =
              (1.6932 : ℝ) / 16 := by
            field_simp [(Real.exp_pos 1).ne']; ring
          rw [hsimp]; norm_num
        exact hpow_le hgap hM hexp_bd
      · push Not at h4
        have hH : (0.80 : ℝ) < binEntropy2 ((l : ℝ) / (n : ℝ)) := lt_of_lt_of_le
          binEntropy2_one_fourth_gt (binEntropy2_monotoneOn ⟨by norm_num, by norm_num⟩
            ⟨div_nonneg (Nat.cast_nonneg l) hn_pos.le, hl_half⟩ (by
              have h1 : 1 / 4 ≤ (k : ℝ) / (n : ℝ) := by
                rw [div_le_div_iff₀ (by norm_num) hn_pos]
                have : (n : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast h4.le
                linarith
              exact h1.trans hk_lt_l))
        have hs : (signSum z) ^ 2 / (n : ℝ) ^ 2 ≤ (0.305 : ℝ) := by
          refine hs_le.trans (Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩)
          have hdiv : (k : ℝ) / (2 * Real.exp 1 * (n : ℝ)) ≤ 1 / (4 * 2.7) := by
            calc (k : ℝ) / (2 * Real.exp 1 * (n : ℝ))
                = ((k : ℝ) / (n : ℝ)) / (2 * Real.exp 1) := by ring
              _ ≤ (1 / 2) / (2 * 2.7) :=
                  div_le_div₀ (by norm_num) hk_half (by norm_num)
                    (by linarith [exp_one_gt_two_point_seven])
              _ = 1 / (4 * 2.7) := by ring
          linarith
        have hexp_bd : (2 : ℝ) ^ (-((n : ℝ) / 2) *
            (binEntropy2 ((l : ℝ) / (n : ℝ)) - (signSum z) ^ 2 / (n : ℝ) ^ 2)) ≤
            Real.exp (-(0.1715 : ℝ) * (n : ℝ)) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          refine Real.exp_le_exp.mpr ?_
          have hdiff :
              (0.495 : ℝ) ≤ binEntropy2 ((l : ℝ) / (n : ℝ)) - (signSum z) ^ 2 / (n : ℝ) ^ 2 := by
            linarith
          have hprod : (0.69314 : ℝ) * 0.495 ≤
              Real.log 2 * (binEntropy2 ((l : ℝ) / (n : ℝ)) - (signSum z) ^ 2 / (n : ℝ) ^ 2) :=
            mul_le_mul hlog2_gt.le hdiff (by norm_num) (by linarith)
          nlinarith
        have hM : ∀ u : ℝ, 0 < u → u ≤ (2 / Real.exp 1) * (k : ℝ) / (n : ℝ) →
            -(Real.exp 1)⁻¹ ≤ u * Real.log u := fun u hu _ ↦ mul_log_ge_neg_inv_exp hu
        have hgap : (0.0416 : ℝ) ≤ 0.1715 - (Real.exp 1)⁻¹ / (4 * (2 / Real.exp 1)) := by
          have hsimp : (Real.exp 1)⁻¹ / (4 * (2 / Real.exp 1)) = (1 / 8 : ℝ) := by
            field_simp [(Real.exp_pos 1).ne']; ring
          rw [hsimp]; norm_num
        exact hpow_le hgap hM hexp_bd

private lemma theorem14_small_l_bound {n k l : ℕ} (hk2 : 2 ≤ k) (hkn : 2 * k + 1 < n)
    (hkl : k < l) (hl_eight : l ≤ n / 8) {z : Fin n → Bool}
    (hz : (signSum z) ^ 2 ≤ Real.sqrt ((k : ℝ) * (n : ℝ) ^ 3 / (2 * Real.exp 1))) :
    |normKrawtchoukBar n l z| ≤
      (2 * (k : ℝ) / (Real.exp 1 * (n : ℝ))) ^ (((k : ℝ) - 1) / 4) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega)
  have hln : l ≤ n := by omega
  have hbase_le1 : 2 * (k : ℝ) / (Real.exp 1 * (n : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hkn' : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * k ≤ n)
    nlinarith [exp_one_gt_two_point_seven]
  have hs_le : (signSum z) ^ 2 / (n : ℝ) ^ 2 ≤
      Real.sqrt ((k : ℝ) / (2 * Real.exp 1 * (n : ℝ))) := by
    have h1 : Real.sqrt ((k : ℝ) * (n : ℝ) ^ 3 / (2 * Real.exp 1)) / (n : ℝ) ^ 2 =
        Real.sqrt ((k : ℝ) / (2 * Real.exp 1 * (n : ℝ))) := by
      have hn4 : (n : ℝ) ^ 2 = Real.sqrt ((n : ℝ) ^ 4) := by
        rw [show (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
      rw [hn4, ← Real.sqrt_div (by positivity)]
      congr 1; field_simp [hn_pos.ne']
    rw [← h1]
    exact div_le_div_of_nonneg_right hz (sq_nonneg _)
  have hkraw := abs_normKrawtchoukBar_le (by omega : 1 ≤ l) hln z
  set s : ℝ := Real.sqrt ((k : ℝ) / (2 * Real.exp 1 * (n : ℝ)))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : 2 * s = Real.sqrt (2 * (k : ℝ) / (Real.exp 1 * (n : ℝ))) := by
    calc 2 * s = Real.sqrt (2 ^ 2) * Real.sqrt ((k : ℝ) / (2 * Real.exp 1 * (n : ℝ))) := by
          rw [Real.sqrt_sq (by norm_num)]
      _ = Real.sqrt (2 ^ 2 * ((k : ℝ) / (2 * Real.exp 1 * (n : ℝ)))) :=
          (Real.sqrt_mul (by norm_num) _).symm
      _ = Real.sqrt (2 * (k : ℝ) / (Real.exp 1 * (n : ℝ))) := by congr 1; ring
  have hkraw' : |normKrawtchoukBar n l z| ≤ ((l : ℝ) / (n : ℝ) + s) ^ ((l : ℝ) / 2) :=
    hkraw.trans (Real.rpow_le_rpow (by positivity) (add_le_add_right hs_le _) (by positivity))
  by_cases hls : (l : ℝ) / (n : ℝ) ≤ s
  · have hbase : (l : ℝ) / (n : ℝ) + s ≤ (2 * (k : ℝ) / (Real.exp 1 * (n : ℝ))) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← hs_sq]; linarith
    have h1 : ((l : ℝ) / (n : ℝ) + s) ^ ((l : ℝ) / 2) ≤
        (2 * (k : ℝ) / (Real.exp 1 * (n : ℝ))) ^ ((l : ℝ) / 4) := by
      calc ((l : ℝ) / (n : ℝ) + s) ^ ((l : ℝ) / 2)
          ≤ ((2 * (k : ℝ) / (Real.exp 1 * (n : ℝ))) ^ (1 / 2 : ℝ)) ^ ((l : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) hbase (by positivity)
        _ = (2 * (k : ℝ) / (Real.exp 1 * (n : ℝ))) ^ ((l : ℝ) / 4) := by
            rw [← Real.rpow_mul (by positivity)]; congr 1; ring
    have hkl_r : (k : ℝ) ≤ (l : ℝ) := by exact_mod_cast hkl.le
    exact hkraw'.trans (h1.trans (Real.rpow_le_rpow_of_exponent_ge (by positivity) hbase_le1
      (by linarith)))
  · push Not at hls
    have h10k : 10 * k ≤ n := by
      by_contra hlt; push Not at hlt
      have h8n : 8 * (l : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 8 * l ≤ n)
      have hn10 : (n : ℝ) < 10 * (k : ℝ) := by exact_mod_cast (by omega : n < 10 * k)
      have hlt_sq : ((l : ℝ) / (n : ℝ)) ^ 2 < (k : ℝ) / (2 * Real.exp 1 * (n : ℝ)) := by
        have h1 : ((l : ℝ) / (n : ℝ)) ^ 2 ≤ 1 / 64 := by
          rw [div_pow, div_le_iff₀ (sq_pos_of_pos hn_pos)]; nlinarith
        have h3 : (1 / 10 : ℝ) / (2 * 2.72) < (k : ℝ) / (2 * Real.exp 1 * (n : ℝ)) := by
          rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
          nlinarith [exp_one_lt_two_point_seventy_two]
        linarith
      have hlt' : (l : ℝ) / (n : ℝ) < s :=
        Real.lt_sqrt_of_sq_lt hlt_sq
      linarith
    have hbase : (l : ℝ) / (n : ℝ) + s ≤ 2 * (l : ℝ) / (n : ℝ) := by
      rw [mul_div_assoc]; linarith
    have hx₀_pos : 0 < 2 * s := by positivity
    have hx_le : 2 * s ≤ 2 * (l : ℝ) / (n : ℝ) := by
      rw [mul_div_assoc]; linarith
    have hx_inv : 2 * (l : ℝ) / (n : ℝ) ≤ 1 / Real.exp 1 := by
      have h8n : 8 * (l : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 8 * l ≤ n)
      have h14 : 2 * (l : ℝ) / (n : ℝ) ≤ 1 / 4 := by
        rw [div_le_iff₀ hn_pos]; linarith
      have h2 : (1 / 4 : ℝ) ≤ 1 / Real.exp 1 := by
        rw [one_div_le_one_div (by norm_num) (Real.exp_pos 1)]
        linarith [exp_one_lt_two_point_seventy_two]
      exact h14.trans h2
    have hant := mul_log_antitoneOn (Set.mem_Ioc.mpr ⟨hx₀_pos, hx_le.trans hx_inv⟩)
      (Set.mem_Ioc.mpr ⟨lt_of_lt_of_le hx₀_pos hx_le, hx_inv⟩) hx_le
    have hexp_eq : ((l : ℝ) / 2) * Real.log (2 * (l : ℝ) / (n : ℝ)) =
        ((n : ℝ) / 4) * ((2 * (l : ℝ) / (n : ℝ)) * Real.log (2 * (l : ℝ) / (n : ℝ))) := by
      field_simp [hn_pos.ne']; ring
    have hlog_neg : Real.log (2 * s) ≤ 0 := by
      apply Real.log_nonpos (by positivity)
      rw [hs_sq, Real.sqrt_le_one]; exact hbase_le1
    have hns_ge : (k : ℝ) ≤ (n : ℝ) * s := by
      have hns_eq : (n : ℝ) * s =
          Real.sqrt ((n : ℝ) ^ 2 * ((k : ℝ) / (2 * Real.exp 1 * (n : ℝ)))) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn_pos.le]
      rw [← Real.sqrt_sq (Nat.cast_nonneg k), hns_eq]
      refine Real.sqrt_le_sqrt ?_
      have h10' : 10 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h10k
      have hsimp : (n : ℝ) ^ 2 * ((k : ℝ) / (2 * Real.exp 1 * (n : ℝ))) =
          (k : ℝ) * (n : ℝ) / (2 * Real.exp 1) := by
        field_simp [hn_pos.ne']
      have he2 : 2 * Real.exp 1 ≤ 10 := by linarith [exp_one_lt_two_point_seventy_two]
      calc (k : ℝ) ^ 2 ≤ (k : ℝ) * (n : ℝ) / 10 := by nlinarith
        _ ≤ (k : ℝ) * (n : ℝ) / (2 * Real.exp 1) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) he2
        _ = (n : ℝ) ^ 2 * ((k : ℝ) / (2 * Real.exp 1 * (n : ℝ))) := hsimp.symm
    have hlog_bd : ((l : ℝ) / 2) * Real.log (2 * (l : ℝ) / (n : ℝ)) ≤
        (((k : ℝ) - 1) / 4) * Real.log (2 * (k : ℝ) / (Real.exp 1 * (n : ℝ))) := by
      have h1 : ((n : ℝ) / 4) * ((2 * (l : ℝ) / (n : ℝ)) * Real.log (2 * (l : ℝ) / (n : ℝ))) ≤
          ((n : ℝ) / 4) * ((2 * s) * Real.log (2 * s)) :=
        mul_le_mul_of_nonneg_left hant (by positivity)
      have h3 : ((n : ℝ) * s / 2) * Real.log (2 * s) ≤ ((k : ℝ) / 2) * Real.log (2 * s) :=
        mul_le_mul_of_nonpos_right (by linarith) hlog_neg
      have h4 : Real.log (2 * s) =
          (1 / 2 : ℝ) * Real.log (2 * (k : ℝ) / (Real.exp 1 * (n : ℝ))) := by
        rw [hs_sq, Real.sqrt_eq_rpow, Real.log_rpow (by positivity)]
      have h5 : ((k : ℝ) / 2) * Real.log (2 * s) =
          ((k : ℝ) / 4) * Real.log (2 * (k : ℝ) / (Real.exp 1 * (n : ℝ))) := by
        rw [h4]; ring
      linarith
    calc |normKrawtchoukBar n l z|
        ≤ ((l : ℝ) / (n : ℝ) + s) ^ ((l : ℝ) / 2) := hkraw'
      _ ≤ (2 * (l : ℝ) / (n : ℝ)) ^ ((l : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) hbase (by positivity)
      _ = Real.exp (((l : ℝ) / 2) * Real.log (2 * (l : ℝ) / (n : ℝ))) := by
          rw [Real.rpow_def_of_pos (by positivity), mul_comm (Real.log _)]
      _ ≤ Real.exp ((((k : ℝ) - 1) / 4) * Real.log (2 * (k : ℝ) / (Real.exp 1 * (n : ℝ)))) :=
          Real.exp_le_exp.mpr hlog_bd
      _ = (2 * (k : ℝ) / (Real.exp 1 * (n : ℝ))) ^ (((k : ℝ) - 1) / 4) := by
          rw [Real.rpow_def_of_pos (by positivity), mul_comm (Real.log _)]

/-- **Theorem 14 (Squared bias at Section 5's exact threshold)**:
If `D` fools all parity tests of size `∈ [1, k] ∪ [n - k, n]` (`1 ≤ k ≤ n`) and
`f : Fin n → Bool → [-1, 1]` is symmetric, then
`𝔼 u, (𝔼[f(u + D)] - 𝔼[f(U)])^2 ≤ 12 * (2k / (e n))^((k - 1)/4)`. -/
theorem typical_shift_fools_symmetric_sq {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {D : PMF (Fin n → Bool)}
    (hD : ∀ S : Finset (Fin n), (1 ≤ S.card ∧ S.card ≤ k) ∨ (n - k ≤ S.card ∧ S.card ≤ n) →
      expect D (chi ℝ S) = 0)
    {f : (Fin n → Bool) → ℝ} (hf : BooleanFunction.IsSymmetric f) (hf1 : ∀ x, |f x| ≤ 1) :
    𝔼 u : Fin n → Bool,
        (expect D (fun x ↦ f (u + x)) - expect (uniformPMF n) f) ^ 2 ≤
      12 * (2 * (k : ℝ) / (Real.exp 1 * (n : ℝ))) ^ (((k : ℝ) - 1) / 4) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hbase_nn : 0 ≤ 2 * (k : ℝ) / (Real.exp 1 * (n : ℝ)) := by positivity
  by_cases htriv : k = 1 ∨ n ≤ 2 * k + 1
  · rcases htriv with rfl | hhalf
    · simp only [Nat.cast_one, sub_self, zero_div, Real.rpow_zero, mul_one]
      have hpt : ∀ u : Fin n → Bool,
          (expect D (fun x ↦ f (u + x)) - expect (uniformPMF n) f) ^ 2 ≤ 4 := fun u ↦ by
        have h1 : |expect D (fun x ↦ f (u + x))| ≤ 1 := abs_expect_le_one D fun x ↦ hf1 (u + x)
        have h2 : |expect (uniformPMF n) f| ≤ 1 := abs_expect_le_one (uniformPMF n) hf1
        have habs : |expect D (fun x ↦ f (u + x)) - expect (uniformPMF n) f| ≤ 2 := by
          calc |expect D (fun x ↦ f (u + x)) - expect (uniformPMF n) f|
              ≤ |expect D (fun x ↦ f (u + x))| + |expect (uniformPMF n) f| := abs_sub _ _
            _ ≤ 1 + 1 := add_le_add h1 h2
            _ = 2 := by norm_num
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
        rw [sq_abs] at hsq; linarith
      exact (expect_le univ_nonempty fun u _ ↦ hpt u).trans (by norm_num)
    · rw [expect_shift_sub_sq_eq_expect_xor hD f]
      have hempty : univ.filter (fun S : Finset (Fin n) ↦ k < S.card ∧ S.card < n - k) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro S hS; have h := (mem_filter.mp hS).2; omega
      rw [hempty]
      simp only [sum_empty, expect_const]
      positivity
  · push Not at htriv
    obtain ⟨hk2', hkn2⟩ := htriv
    have hk2 : 2 ≤ k := by omega
    set D2 := xorPMF D D
    set m : ℕ := k / 2
    have hm1 : 1 ≤ m := by omega
    have h2m : 2 * m ≤ k := by omega
    have hkm_real : ((k : ℝ) - 1) / 2 ≤ (m : ℝ) := by
      have : k - 1 ≤ 2 * m := by omega
      have hcast : ((k - 1 : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub hk, Nat.cast_one] at hcast
      push_cast at hcast; linarith
    set t : ℝ := ((k : ℝ) * (n : ℝ) ^ 3 / (2 * Real.exp 1)) ^ (1 / 4 : ℝ)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos (by positivity) _
    have ht_sq : t ^ 2 = Real.sqrt ((k : ℝ) * (n : ℝ) ^ 3 / (2 * Real.exp 1)) := by
      dsimp only [t]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; norm_num
    have hD2_kw : IsKWiseUniform D2 (2 * m) := fun S hS1 hSk ↦
      isKWiseUniform_xorPMF_self hD S hS1 (hSk.trans h2m)
    have htail : prob D2 (fun z ↦ t ≤ |signSum z|) ≤
        Real.sqrt 2 * (2 * (k : ℝ) / (Real.exp 1 * (n : ℝ))) ^ (((k : ℝ) - 1) / 4) := by
      have hcor := prob_abs_signSum_ge_le hD2_kw ht_pos
      have hbase_le : 2 * (m : ℝ) * (n : ℝ) / (Real.exp 1 * t ^ 2) ≤
          Real.sqrt (2 * (k : ℝ) / (Real.exp 1 * (n : ℝ))) := by
        rw [ht_sq]
        have h2m_r : 2 * (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2m
        have hnum : 2 * (m : ℝ) * (n : ℝ) ≤ (k : ℝ) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right h2m_r hn_pos.le
        have hden_pos : 0 < Real.exp 1 * Real.sqrt ((k : ℝ) * (n : ℝ) ^ 3 / (2 * Real.exp 1)) := by
          positivity
        have h1 : 2 * (m : ℝ) * (n : ℝ) /
              (Real.exp 1 * Real.sqrt ((k : ℝ) * (n : ℝ) ^ 3 / (2 * Real.exp 1))) ≤
            (k : ℝ) * (n : ℝ) /
              (Real.exp 1 * Real.sqrt ((k : ℝ) * (n : ℝ) ^ 3 / (2 * Real.exp 1))) :=
          div_le_div_of_nonneg_right hnum hden_pos.le
        refine h1.trans_eq ?_
        have hsq_eq : (k : ℝ) * (n : ℝ) /
              (Real.exp 1 * Real.sqrt ((k : ℝ) * (n : ℝ) ^ 3 / (2 * Real.exp 1))) =
            Real.sqrt (((k : ℝ) * (n : ℝ)) ^ 2 /
              (Real.exp 1 ^ 2 * ((k : ℝ) * (n : ℝ) ^ 3 / (2 * Real.exp 1)))) := by
          symm
          rw [Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _),
            Real.sqrt_sq (by positivity), Real.sqrt_sq (Real.exp_pos 1).le]
        rw [hsq_eq]; congr 1
        field_simp [(Real.exp_pos 1).ne', hn_pos.ne']
      have hbase_le1 : 2 * (k : ℝ) / (Real.exp 1 * (n : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hkn' : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * k ≤ n)
        nlinarith [exp_one_gt_two_point_seven]
      have hpow1 : (2 * (m : ℝ) * (n : ℝ) / (Real.exp 1 * t ^ 2)) ^ m ≤
          (2 * (k : ℝ) / (Real.exp 1 * (n : ℝ))) ^ ((m : ℝ) / 2) := by
        calc (2 * (m : ℝ) * (n : ℝ) / (Real.exp 1 * t ^ 2)) ^ m
            ≤ (Real.sqrt (2 * (k : ℝ) / (Real.exp 1 * (n : ℝ)))) ^ m :=
              pow_le_pow_left₀ (by positivity) hbase_le m
          _ = (2 * (k : ℝ) / (Real.exp 1 * (n : ℝ))) ^ ((m : ℝ) / 2) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hbase_nn]
              congr 1; ring
      have hpow2 : (2 * (k : ℝ) / (Real.exp 1 * (n : ℝ))) ^ ((m : ℝ) / 2) ≤
          (2 * (k : ℝ) / (Real.exp 1 * (n : ℝ))) ^ (((k : ℝ) - 1) / 4) :=
        Real.rpow_le_rpow_of_exponent_ge (by positivity) hbase_le1 (by linarith)
      exact hcor.trans (mul_le_mul_of_nonneg_left (hpow1.trans hpow2) (Real.sqrt_nonneg 2))
    let Φ : (Fin n → Bool) → ℝ := fun z ↦
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) ↦ k < S.card ∧ S.card < n - k),
        fourierCoeff f S ^ 2 * chi ℝ S z
    let B : ℝ := 10.5 * (2 * (k : ℝ) / (Real.exp 1 * (n : ℝ))) ^ (((k : ℝ) - 1) / 4)
    have hB_nn : 0 ≤ B := by positivity
    have hgood : ∀ z : Fin n → Bool, |signSum z| < t → |Φ z| ≤ B := fun z hz ↦ by
      have hz_sq : (signSum z) ^ 2 ≤ Real.sqrt ((k : ℝ) * (n : ℝ) ^ 3 / (2 * Real.exp 1)) := by
        rw [← ht_sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hz.le 2
      refine abs_sum_mid_le_sup_normKrawtchoukBar hf hf1 z hB_nn fun l hl ↦ ?_
      obtain ⟨hkl', hl2⟩ := mem_Icc.mp hl
      rcases le_or_gt l (n / 8) with hl8 | hl8
      · refine (theorem14_small_l_bound hk2 hkn2 hkl' hl8 hz_sq).trans ?_
        exact le_mul_of_one_le_left (by positivity) (by norm_num)
      · exact theorem14_entropy_range_bound hk2 hkn2 hkl' hl8 hl2 hz_sq
    have hpt : ∀ z : Fin n → Bool,
        Φ z ≤ (if t ≤ |signSum z| then (1 : ℝ) else 0) + B := fun z ↦ by
      by_cases hz : t ≤ |signSum z|
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hz h]
        exact (le_abs_self (Φ z)).trans ((abs_sum_mid_fourierCoeff_sq_le_one f hf1 z).trans
          (le_add_of_nonneg_right hB_nn))
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz, zero_add]
        exact (le_abs_self (Φ z)).trans (hgood z (lt_of_not_ge hz))
    rw [expect_shift_sub_sq_eq_expect_xor hD f]
    have hsum_exp : expect D2 Φ ≤ prob D2 (fun z ↦ t ≤ |signSum z|) + B := by
      calc expect D2 Φ
          ≤ expect D2 (fun z ↦ (if t ≤ |signSum z| then (1 : ℝ) else 0) + B) :=
            expect_mono D2 hpt
        _ = expect D2 (fun z ↦ if t ≤ |signSum z| then (1 : ℝ) else 0) + expect D2 (fun _ ↦ B) :=
            expect_add D2 _ _
        _ = prob D2 (fun z ↦ t ≤ |signSum z|) + B := by rw [← prob_eq_expect, expect_const]
    have hsqrt2 : Real.sqrt 2 ≤ (1.5 : ℝ) := by
      rw [Real.sqrt_le_iff]; norm_num
    have hconst : Real.sqrt 2 + 10.5 ≤ (12 : ℝ) := by linarith
    calc expect D2 Φ
        ≤ Real.sqrt 2 * (2 * (k : ℝ) / (Real.exp 1 * (n : ℝ))) ^ (((k : ℝ) - 1) / 4) +
            10.5 * (2 * (k : ℝ) / (Real.exp 1 * (n : ℝ))) ^ (((k : ℝ) - 1) / 4) :=
          hsum_exp.trans (add_le_add htail le_rfl)
      _ = (Real.sqrt 2 + 10.5) * (2 * (k : ℝ) / (Real.exp 1 * (n : ℝ))) ^ (((k : ℝ) - 1) / 4) := by
          ring
      _ ≤ 12 * (2 * (k : ℝ) / (Real.exp 1 * (n : ℝ))) ^ (((k : ℝ) - 1) / 4) :=
          mul_le_mul_of_nonneg_right hconst (by positivity)

/-- **Theorem 14 (Square-root form at Section 5's exact threshold)**:
Under the hypotheses of `typical_shift_fools_symmetric_sq`,
`𝔼 u, |𝔼[f(u + D)] - 𝔼[f(U)]| ≤ 4 * (2k / (e n))^((k - 1)/8)`. -/
theorem typical_shift_fools_symmetric_sqrt {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {D : PMF (Fin n → Bool)}
    (hD : ∀ S : Finset (Fin n), (1 ≤ S.card ∧ S.card ≤ k) ∨ (n - k ≤ S.card ∧ S.card ≤ n) →
      expect D (chi ℝ S) = 0)
    {f : (Fin n → Bool) → ℝ} (hf : BooleanFunction.IsSymmetric f) (hf1 : ∀ x, |f x| ≤ 1) :
    𝔼 u : Fin n → Bool,
        |expect D (fun x ↦ f (u + x)) - expect (uniformPMF n) f| ≤
      4 * (2 * (k : ℝ) / (Real.exp 1 * (n : ℝ))) ^ (((k : ℝ) - 1) / 8) := by
  have hsq_le := typical_shift_fools_symmetric_sq hk hkn hD hf hf1
  have hcs : (𝔼 u : Fin n → Bool, |expect D (fun x ↦ f (u + x)) - expect (uniformPMF n) f|) ^ 2 ≤
      𝔼 u : Fin n → Bool, (expect D (fun x ↦ f (u + x)) - expect (uniformPMF n) f) ^ 2 := by
    have h := sq_expect_le_expect_sq (uniformPMF n)
      (fun u ↦ |expect D (fun x ↦ f (u + x)) - expect (uniformPMF n) f|)
    simpa only [expect_uniformPMF, sq_abs] using h
  have h16 : (𝔼 u : Fin n → Bool, |expect D (fun x ↦ f (u + x)) - expect (uniformPMF n) f|) ^ 2 ≤
      16 * (2 * (k : ℝ) / (Real.exp 1 * (n : ℝ))) ^ (((k : ℝ) - 1) / 4) := by
    refine hcs.trans (hsq_le.trans ?_)
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hsqrt := Real.sqrt_le_sqrt h16
  rw [Real.sqrt_sq (expect_nonneg fun _ _ ↦ abs_nonneg _), Real.sqrt_mul (by norm_num),
    show Real.sqrt 16 = (4 : ℝ) by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)] at hsqrt
  refine hsqrt.trans_eq ?_
  congr 2; ring

/-! ### 5. Exact Theorem 14 Bound `6 * (k / n)^((k - 1)/4)` (via `t = (61 / 100) * n`) -/

private lemma binEntropy2_eq (p : ℝ) : binEntropy2 p = Real.binEntropy p / Real.log 2 := rfl

private lemma log_one_sub_le_neg_sub_half_sq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    Real.log (1 - p) ≤ -p - p ^ 2 / 2 := by
  let g : ℝ → ℝ := fun u ↦ Real.log (1 - u) + u + u ^ 2 / 2
  have hg0 : g 0 = 0 := by simp [g]
  have hcont : ContinuousOn g (Set.Icc 0 p) := by
    refine (ContinuousOn.add (ContinuousOn.add ?_ continuousOn_id) ?_)
    · exact ContinuousOn.log (by fun_prop) fun u hu ↦ by linarith [(Set.mem_Icc.mp hu).2]
    · fun_prop
  have hderiv : ∀ u ∈ interior (Set.Icc 0 p), HasDerivAt g (-(1 - u)⁻¹ + 1 + u) u := by
    intro u hu
    rw [interior_Icc] at hu
    have hu1 : 1 - u ≠ 0 := by linarith [hu.2]
    have hd1 : HasDerivAt (fun x ↦ Real.log (1 - x)) (-(1 - u)⁻¹) u := by
      have := ((hasDerivAt_id' u).const_sub 1).log hu1
      convert this using 1; ring
    have hd2 : HasDerivAt (fun x ↦ x ^ 2 / 2) u u := by
      convert ((hasDerivAt_pow 2 u).div_const 2) using 1; ring
    exact (hd1.add (hasDerivAt_id u)).add hd2
  have hanti : AntitoneOn g (Set.Icc 0 p) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 p) hcont
      (fun u hu ↦ (hderiv u hu).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
    rw [(hderiv u hu).deriv]
    rw [interior_Icc] at hu
    have h1u : 0 < 1 - u := by linarith [hu.2]
    have heq : -(1 - u)⁻¹ + 1 + u = -(u ^ 2 / (1 - u)) := by field_simp [h1u.ne']; ring
    rw [heq]
    exact neg_nonpos.mpr (by positivity)
  have hle : g p ≤ g 0 := hanti (Set.mem_Icc.mpr ⟨le_rfl, hp0⟩) (Set.mem_Icc.mpr ⟨hp0, le_rfl⟩) hp0
  rw [hg0] at hle
  dsimp only [g] at hle
  linarith

private lemma binEntropy2_one_third_gt : (0.910 : ℝ) < binEntropy2 (1 / 3 : ℝ) := by
  have hlog2_gt : (0.69314 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < (0.69315 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlog32 : (2 / 5 : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have h5 : (Real.exp (2 / 5 : ℝ)) ^ 5 ≤ (3 / 2 : ℝ) ^ 5 := by
      rw [← Real.exp_nat_mul]
      have h2 : (5 : ℕ) * (2 / 5 : ℝ) = (2 : ℕ) * (1 : ℝ) := by norm_num
      rw [h2, Real.exp_nat_mul]
      have he := exp_one_lt_two_point_seventy_two
      have he0 := Real.exp_pos 1
      nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h5
  have hlog3 : Real.log 2 + 2 / 5 ≤ Real.log 3 := by
    have heq : (3 : ℝ) = 2 * (3 / 2) := by norm_num
    rw [heq, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have hbin : (0.631 : ℝ) < Real.binEntropy (1 / 3 : ℝ) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog]
    have h1 : Real.log (1 / 3 : ℝ) = -Real.log 3 := by rw [one_div, Real.log_inv]
    have h2 : Real.log (1 - 1 / 3 : ℝ) = Real.log 2 - Real.log 3 := by
      rw [show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num, Real.log_div (by norm_num) (by norm_num)]
    rw [h1, h2]
    linarith
  rw [binEntropy2_eq, lt_div_iff₀ (Real.log_pos (by norm_num))]
  nlinarith

private lemma add_one_le_32_mul_exp_gap {n : ℕ} {a : ℝ} (ha : (0.025 : ℝ) ≤ a) :
    ((n : ℝ) + 1) * Real.exp (-a * (n : ℝ)) ≤ 32 := by
  have hx : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsum : 1 + (0.025 : ℝ) * (n : ℝ) + ((0.025 : ℝ) * (n : ℝ)) ^ 2 / 2 ≤
      Real.exp (0.025 * (n : ℝ)) := by
    have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ (0.025 : ℝ) * (n : ℝ)) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.factorial_one,
      Nat.factorial_two, pow_zero, pow_one, Nat.cast_one, Nat.cast_ofNat, div_one, zero_add] at h
    exact h
  have hexp : Real.exp (0.025 * (n : ℝ)) ≤ Real.exp (a * (n : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha hx)
  have hpoly : (n : ℝ) + 1 ≤
      32 * (1 + (0.025 : ℝ) * (n : ℝ) + ((0.025 : ℝ) * (n : ℝ)) ^ 2 / 2) := by
    nlinarith [sq_nonneg ((n : ℝ) - 10)]
  rw [neg_mul, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  exact hpoly.trans (mul_le_mul_of_nonneg_left (hsum.trans hexp) (by norm_num))

private lemma theorem14_small_b_entropy_bound {n k l : ℕ} (hk2 : 2 ≤ k)
    (hkl : k < l) (hln : l ≤ n) (hl_third : (l : ℝ) / (n : ℝ) ≤ 1 / 3) {z : Fin n → Bool}
    (hb : (signSum z) ^ 2 / (n : ℝ) ^ 2 < (3 / 5 : ℝ) * ((l : ℝ) / (n : ℝ))) :
    |normKrawtchoukBar n l z| ≤
      ((n : ℝ) + 1) *
        Real.exp (-((l : ℝ) / 2) *
          (1 - (3 / 5 : ℝ) * Real.log 2 - ((l : ℝ) / (n : ℝ)) / 2 -
            ((l : ℝ) / (n : ℝ)) ^ 2 / 2)) *
        ((k : ℝ) / (n : ℝ)) ^ (((k : ℝ) - 1) / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega)
  set p : ℝ := (l : ℝ) / (n : ℝ)
  set q : ℝ := (k : ℝ) / (n : ℝ)
  have hp_pos : 0 < p := by positivity
  have hq_pos : 0 < q := by positivity
  have hqp : q ≤ p := div_le_div_of_nonneg_right (by exact_mod_cast hkl.le) hn_pos.le
  have hq_le1 : q ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : k ≤ n))
  have hp_inv_e : p ≤ 1 / Real.exp 1 := by
    refine hl_third.trans ?_
    rw [one_div_le_one_div (by norm_num) (Real.exp_pos 1)]
    linarith [exp_one_lt_two_point_seventy_two]
  have hmain := abs_normKrawtchoukBar_le_succ_mul_two_rpow_entropy (by omega : 0 < n) hln z
  have hpow_le : (2 : ℝ) ^ (-((n : ℝ) / 2) * (binEntropy2 p - (signSum z) ^ 2 / (n : ℝ) ^ 2)) ≤
      (2 : ℝ) ^ (-((n : ℝ) / 2) * (binEntropy2 p - (3 / 5 : ℝ) * p)) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    nlinarith
  have hlog_eq : Real.log 2 * (-((n : ℝ) / 2) * (binEntropy2 p - (3 / 5 : ℝ) * p)) =
      ((n : ℝ) / 2) * (p * Real.log p + (1 - p) * Real.log (1 - p) +
        (3 / 5 : ℝ) * Real.log 2 * p) := by
    rw [binEntropy2_eq, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hlog2]; ring
  have hlog1p : Real.log (1 - p) ≤ -p - p ^ 2 / 2 :=
    log_one_sub_le_neg_sub_half_sq hp_pos.le (by linarith)
  have h1p_nn : 0 ≤ 1 - p := by linarith
  have hmul1p : (1 - p) * Real.log (1 - p) ≤ -p * (1 - p / 2 - p ^ 2 / 2) := by
    calc (1 - p) * Real.log (1 - p)
        ≤ (1 - p) * (-p - p ^ 2 / 2) := mul_le_mul_of_nonneg_left hlog1p h1p_nn
      _ = -p * (1 - p / 2 - p ^ 2 / 2) := by ring
  have hplog : p * Real.log p ≤ q * Real.log q := mul_log_ge_of_le_inv_exp hq_pos hp_inv_e hqp
  have hexp_le : Real.log 2 * (-((n : ℝ) / 2) * (binEntropy2 p - (3 / 5 : ℝ) * p)) ≤
      -((l : ℝ) / 2) * (1 - (3 / 5 : ℝ) * Real.log 2 - p / 2 - p ^ 2 / 2) +
        ((k : ℝ) / 2) * Real.log q := by
    rw [hlog_eq]
    have h1 : p * Real.log p + (1 - p) * Real.log (1 - p) + (3 / 5 : ℝ) * Real.log 2 * p ≤
        q * Real.log q - p * (1 - (3 / 5 : ℝ) * Real.log 2 - p / 2 - p ^ 2 / 2) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (n : ℝ) / 2)
    have hnp : ((n : ℝ) / 2) * p = (l : ℝ) / 2 := by dsimp only [p]; field_simp [hn_pos.ne']
    have hnq : ((n : ℝ) / 2) * q = (k : ℝ) / 2 := by dsimp only [q]; field_simp [hn_pos.ne']
    calc ((n : ℝ) / 2) * (p * Real.log p + (1 - p) * Real.log (1 - p) +
            (3 / 5 : ℝ) * Real.log 2 * p)
        ≤ ((n : ℝ) / 2) * (q * Real.log q -
            p * (1 - (3 / 5 : ℝ) * Real.log 2 - p / 2 - p ^ 2 / 2)) := h2
      _ = -(((n : ℝ) / 2) * p) * (1 - (3 / 5 : ℝ) * Real.log 2 - p / 2 - p ^ 2 / 2) +
            (((n : ℝ) / 2) * q) * Real.log q := by ring
      _ = -((l : ℝ) / 2) * (1 - (3 / 5 : ℝ) * Real.log 2 - p / 2 - p ^ 2 / 2) +
            ((k : ℝ) / 2) * Real.log q := by rw [hnp, hnq]
  have h2_le : (2 : ℝ) ^ (-((n : ℝ) / 2) * (binEntropy2 p - (3 / 5 : ℝ) * p)) ≤
      Real.exp (-((l : ℝ) / 2) * (1 - (3 / 5 : ℝ) * Real.log 2 - p / 2 - p ^ 2 / 2)) *
        q ^ (((k : ℝ) - 1) / 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc Real.exp (Real.log 2 * (-((n : ℝ) / 2) * (binEntropy2 p - (3 / 5 : ℝ) * p)))
        ≤ Real.exp (-((l : ℝ) / 2) * (1 - (3 / 5 : ℝ) * Real.log 2 - p / 2 - p ^ 2 / 2) +
            ((k : ℝ) / 2) * Real.log q) := Real.exp_le_exp.mpr hexp_le
      _ = Real.exp (-((l : ℝ) / 2) * (1 - (3 / 5 : ℝ) * Real.log 2 - p / 2 - p ^ 2 / 2)) *
            q ^ ((k : ℝ) / 2) := by
          rw [Real.exp_add, Real.rpow_def_of_pos hq_pos, mul_comm (Real.log q)]
      _ ≤ Real.exp (-((l : ℝ) / 2) * (1 - (3 / 5 : ℝ) * Real.log 2 - p / 2 - p ^ 2 / 2)) *
            q ^ (((k : ℝ) - 1) / 2) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge hq_pos hq_le1 (by linarith))
            (Real.exp_pos _).le
  calc |normKrawtchoukBar n l z|
      ≤ ((n : ℝ) + 1) * (2 : ℝ) ^ (-((n : ℝ) / 2) *
          (binEntropy2 p - (signSum z) ^ 2 / (n : ℝ) ^ 2)) := hmain
    _ ≤ ((n : ℝ) + 1) * (2 : ℝ) ^ (-((n : ℝ) / 2) * (binEntropy2 p - (3 / 5 : ℝ) * p)) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ ≤ ((n : ℝ) + 1) *
          (Real.exp (-((l : ℝ) / 2) * (1 - (3 / 5 : ℝ) * Real.log 2 - p / 2 - p ^ 2 / 2)) *
            q ^ (((k : ℝ) - 1) / 2)) :=
        mul_le_mul_of_nonneg_left h2_le (by positivity)
    _ = ((n : ℝ) + 1) *
          Real.exp (-((l : ℝ) / 2) * (1 - (3 / 5 : ℝ) * Real.log 2 - p / 2 - p ^ 2 / 2)) *
          q ^ (((k : ℝ) - 1) / 2) := by ring

private lemma theorem14_small_b_u1_bound {n k l : ℕ} (hk2 : 2 ≤ k)
    (hkl : k < l) (hln : l ≤ n) (hp15 : (l : ℝ) / (n : ℝ) < 3 / 20)
    (hlogX : (0.497 : ℝ) * ((l : ℝ) / 2) < Real.log (((n : ℝ) + 1) / 32)) {z : Fin n → Bool}
    (hb : (signSum z) ^ 2 / (n : ℝ) ^ 2 < (3 / 5 : ℝ) * ((l : ℝ) / (n : ℝ))) :
    |normKrawtchoukBar n l z| ≤ 32 * ((k : ℝ) / (n : ℝ)) ^ (((k : ℝ) - 1) / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega)
  set p : ℝ := (l : ℝ) / (n : ℝ)
  set q : ℝ := (k : ℝ) / (n : ℝ)
  set X : ℝ := ((n : ℝ) + 1) / 32
  have hq_pos : 0 < q := by positivity
  have hX_pos : 0 < X := by positivity
  have hlogX_pos : 0 < Real.log X := lt_trans (by positivity) hlogX
  have hX_gt1 : 1 < X := (Real.log_pos_iff hX_pos.le).mp hlogX_pos
  have hn32 : (32 : ℝ) ≤ (n : ℝ) := by
    have : (32 : ℝ) < (n : ℝ) + 1 := by dsimp only [X] at hX_gt1; linarith
    have hn_nat : 32 ≤ n := by
      by_contra hlt; push Not at hlt
      have : (n : ℝ) ≤ 31 := by exact_mod_cast (by omega : n ≤ 31)
      linarith
    exact_mod_cast hn_nat
  have hkraw := abs_normKrawtchoukBar_le (by omega : 1 ≤ l) hln z
  have hu1 : |normKrawtchoukBar n l z| ≤ ((8 / 5 : ℝ) * p) ^ ((l : ℝ) / 2) :=
    hkraw.trans (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
  have hkl1 : (k : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ l)
  have h85p_inv : (8 / 5 : ℝ) * p ≤ 1 / Real.exp 1 := by
    have h24 : (8 / 5 : ℝ) * p ≤ 6 / 25 := by linarith
    have h2 : (6 / 25 : ℝ) ≤ 1 / Real.exp 1 := by
      rw [div_le_div_iff₀ (by norm_num) (Real.exp_pos 1)]
      linarith [exp_one_lt_two_point_seventy_two]
    exact h24.trans h2
  have h85_mono : ((8 / 5 : ℝ) * p) ^ ((l : ℝ) / 2) ≤
      ((8 / 5 : ℝ) * (((k : ℝ) + 1) / (n : ℝ))) ^ (((k : ℝ) + 1) / 2) := by
    have hx0 : 0 < (8 / 5 : ℝ) * (((k : ℝ) + 1) / (n : ℝ)) := by positivity
    have hx_le : (8 / 5 : ℝ) * (((k : ℝ) + 1) / (n : ℝ)) ≤ (8 / 5 : ℝ) * p := by
      dsimp only [p]; gcongr
    have hant := mul_log_ge_of_le_inv_exp hx0 h85p_inv hx_le
    have hmul := mul_le_mul_of_nonneg_left hant (by positivity : 0 ≤ (5 / 16 : ℝ) * (n : ℝ))
    have hL : (5 / 16 : ℝ) * (n : ℝ) * (((8 / 5 : ℝ) * p) * Real.log ((8 / 5 : ℝ) * p)) =
        ((l : ℝ) / 2) * Real.log ((8 / 5 : ℝ) * p) := by
      dsimp only [p]; field_simp [hn_pos.ne']; ring
    have hR : (5 / 16 : ℝ) * (n : ℝ) *
          (((8 / 5 : ℝ) * (((k : ℝ) + 1) / (n : ℝ))) *
            Real.log ((8 / 5 : ℝ) * (((k : ℝ) + 1) / (n : ℝ)))) =
        (((k : ℝ) + 1) / 2) * Real.log ((8 / 5 : ℝ) * (((k : ℝ) + 1) / (n : ℝ))) := by
      field_simp [hn_pos.ne']; ring
    rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by positivity),
      mul_comm (Real.log _), mul_comm (Real.log _)]
    exact Real.exp_le_exp.mpr (by linarith)
  have hfact : ((8 / 5 : ℝ) * (((k : ℝ) + 1) / (n : ℝ))) ^ (((k : ℝ) + 1) / 2) =
      ((((k : ℝ) + 1) / (k : ℝ)) ^ (((k : ℝ) - 1) / 2) *
        (8 / 5 : ℝ) ^ (((k : ℝ) + 1) / 2) * (((k : ℝ) + 1) / (n : ℝ))) *
      q ^ (((k : ℝ) - 1) / 2) := by
    rw [Real.mul_rpow (by positivity) (by positivity)]
    have hsplit_exp : (((k : ℝ) + 1) / (n : ℝ)) ^ (((k : ℝ) + 1) / 2) =
        (((k : ℝ) + 1) / (n : ℝ)) ^ (((k : ℝ) - 1) / 2) * (((k : ℝ) + 1) / (n : ℝ)) := by
      rw [show (((k : ℝ) + 1) / 2) = (((k : ℝ) - 1) / 2) + 1 by ring,
        Real.rpow_add (by positivity), Real.rpow_one]
    have hdiv_eq : (((k : ℝ) + 1) / (n : ℝ)) = (((k : ℝ) + 1) / (k : ℝ)) * q := by
      dsimp only [q]; field_simp [hk_pos.ne', hn_pos.ne']
    rw [hsplit_exp, hdiv_eq, Real.mul_rpow (by positivity) hq_pos.le, ← hdiv_eq]
    ring
  have hF1 : (((k : ℝ) + 1) / (k : ℝ)) ^ (((k : ℝ) - 1) / 2) ≤ (1.65 : ℝ) := by
    have h1 : ((k : ℝ) + 1) / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
      rw [show ((k : ℝ) + 1) / (k : ℝ) = 1 / (k : ℝ) + 1 by field_simp [hk_pos.ne']; ring]
      exact Real.add_one_le_exp (1 / (k : ℝ))
    have h2 : (((k : ℝ) + 1) / (k : ℝ)) ^ (((k : ℝ) - 1) / 2) ≤
        Real.exp ((((k : ℝ) - 1) / 2) * (1 / (k : ℝ))) := by
      calc (((k : ℝ) + 1) / (k : ℝ)) ^ (((k : ℝ) - 1) / 2)
          ≤ (Real.exp (1 / (k : ℝ))) ^ (((k : ℝ) - 1) / 2) :=
            Real.rpow_le_rpow (by positivity) h1 (by
              have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
              linarith)
        _ = Real.exp ((((k : ℝ) - 1) / 2) * (1 / (k : ℝ))) := by
            rw [← Real.exp_mul]; congr 1; ring
    have h3 : (((k : ℝ) - 1) / 2) * (1 / (k : ℝ)) ≤ 1 / 2 := by
      rw [show (((k : ℝ) - 1) / 2) * (1 / (k : ℝ)) = ((k : ℝ) - 1) / (2 * (k : ℝ)) by ring,
        div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h4 : Real.exp (1 / 2 : ℝ) ≤ (1.65 : ℝ) := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ (1.65 : ℝ) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
        linarith [exp_one_lt_two_point_seventy_two]
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hsq
    exact h2.trans ((Real.exp_le_exp.mpr h3).trans h4)
  have hF2 : (8 / 5 : ℝ) ^ (((k : ℝ) + 1) / 2) ≤ X ^ (19 / 20 : ℝ) := by
    have hlog85 : Real.log (8 / 5 : ℝ) ≤ (0.472 : ℝ) := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have hsum4 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.472) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at hsum4 ⊢
      linarith
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 8 / 5), Real.rpow_def_of_pos hX_pos]
    refine Real.exp_le_exp.mpr ?_
    have hkl_half : ((k : ℝ) + 1) / 2 ≤ (l : ℝ) / 2 := by linarith
    have h0 : ((k : ℝ) + 1) / 2 * Real.log (8 / 5) ≤ ((l : ℝ) / 2) * 0.472 :=
      mul_le_mul hkl_half hlog85 (Real.log_nonneg (by norm_num)) (by positivity)
    linarith
  have hF3 : ((k : ℝ) + 1) / (n : ℝ) ≤ 81 * X ^ (1 / 20 : ℝ) / (n : ℝ) := by
    have hlog_bd : Real.log X ≤ 20 * X ^ (1 / 20 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos (1 / 20 : ℝ))
      rw [Real.log_rpow hX_pos] at h1
      linarith
    have hk1_le : (k : ℝ) + 1 ≤ 81 * X ^ (1 / 20 : ℝ) := by linarith
    exact div_le_div_of_nonneg_right hk1_le hn_pos.le
  have hprod32 : (((k : ℝ) + 1) / (k : ℝ)) ^ (((k : ℝ) - 1) / 2) *
      (8 / 5 : ℝ) ^ (((k : ℝ) + 1) / 2) * (((k : ℝ) + 1) / (n : ℝ)) ≤ 32 := by
    have h1 : (((k : ℝ) + 1) / (k : ℝ)) ^ (((k : ℝ) - 1) / 2) *
          (8 / 5 : ℝ) ^ (((k : ℝ) + 1) / 2) * (((k : ℝ) + 1) / (n : ℝ)) ≤
        1.65 * X ^ (19 / 20 : ℝ) * (81 * X ^ (1 / 20 : ℝ) / (n : ℝ)) := by
      gcongr
    have hX_mul : X ^ (19 / 20 : ℝ) * X ^ (1 / 20 : ℝ) = X := by
      rw [← Real.rpow_add hX_pos]; norm_num
    have h2 : 1.65 * X ^ (19 / 20 : ℝ) * (81 * X ^ (1 / 20 : ℝ) / (n : ℝ)) =
        (1.65 * 81 / 32) * (((n : ℝ) + 1) / (n : ℝ)) := by
      have : 1.65 * X ^ (19 / 20 : ℝ) * (81 * X ^ (1 / 20 : ℝ) / (n : ℝ)) =
          (1.65 * 81) * (X ^ (19 / 20 : ℝ) * X ^ (1 / 20 : ℝ)) / (n : ℝ) := by ring
      rw [this, hX_mul]; dsimp only [X]; ring
    have hn_ratio : ((n : ℝ) + 1) / (n : ℝ) ≤ 33 / 32 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
    calc (((k : ℝ) + 1) / (k : ℝ)) ^ (((k : ℝ) - 1) / 2) *
          (8 / 5 : ℝ) ^ (((k : ℝ) + 1) / 2) * (((k : ℝ) + 1) / (n : ℝ))
        ≤ (1.65 * 81 / 32) * (((n : ℝ) + 1) / (n : ℝ)) := h1.trans_eq h2
      _ ≤ (1.65 * 81 / 32) * (33 / 32) := by gcongr
      _ ≤ 32 := by norm_num
  calc |normKrawtchoukBar n l z|
      ≤ ((8 / 5 : ℝ) * p) ^ ((l : ℝ) / 2) := hu1
    _ ≤ ((8 / 5 : ℝ) * (((k : ℝ) + 1) / (n : ℝ))) ^ (((k : ℝ) + 1) / 2) := h85_mono
    _ = ((((k : ℝ) + 1) / (k : ℝ)) ^ (((k : ℝ) - 1) / 2) *
          (8 / 5 : ℝ) ^ (((k : ℝ) + 1) / 2) * (((k : ℝ) + 1) / (n : ℝ))) *
        q ^ (((k : ℝ) - 1) / 2) := hfact
    _ ≤ 32 * q ^ (((k : ℝ) - 1) / 2) := by gcongr

private lemma theorem14_small_b_bound {n k l : ℕ} (hk2 : 2 ≤ k) (hkn : 2 * k + 1 < n)
    (hkl : k < l) (hl2 : l ≤ n / 2) {z : Fin n → Bool}
    (hb : (signSum z) ^ 2 / (n : ℝ) ^ 2 < (3 / 5 : ℝ) * ((l : ℝ) / (n : ℝ))) :
    |normKrawtchoukBar n l z| ≤ 32 * ((k : ℝ) / (n : ℝ)) ^ (((k : ℝ) - 1) / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega)
  have hln : l ≤ n := by omega
  set p : ℝ := (l : ℝ) / (n : ℝ)
  set q : ℝ := (k : ℝ) / (n : ℝ)
  have hp_pos : 0 < p := by positivity
  have hq_pos : 0 < q := by positivity
  have hq_le1 : q ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : k ≤ n))
  have hp_half : p ≤ 1 / 2 := by
    rw [div_le_iff₀ hn_pos]
    have : 2 * (l : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * l ≤ n)
    linarith
  have hlog2_gt : (0.69314 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < (0.69315 : ℝ) := by linarith [Real.log_two_lt_d9]
  by_cases hp3 : (1 / 3 : ℝ) ≤ p
  · have hmain := abs_normKrawtchoukBar_le_succ_mul_two_rpow_entropy (by omega : 0 < n) hln z
    have hH : (0.910 : ℝ) < binEntropy2 p := lt_of_lt_of_le binEntropy2_one_third_gt
      (binEntropy2_monotoneOn ⟨by norm_num, by norm_num⟩ ⟨hp_pos.le, hp_half⟩ hp3)
    have h2exp : (2 : ℝ) ^ (-((n : ℝ) / 2) * (binEntropy2 p - (signSum z) ^ 2 / (n : ℝ) ^ 2)) ≤
        Real.exp (-(0.2114 : ℝ) * (n : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine Real.exp_le_exp.mpr ?_
      have hdiff : (0.610 : ℝ) ≤ binEntropy2 p - (signSum z) ^ 2 / (n : ℝ) ^ 2 := by linarith
      have hprod : (0.69314 : ℝ) * 0.610 ≤
          Real.log 2 * (binEntropy2 p - (signSum z) ^ 2 / (n : ℝ) ^ 2) :=
        mul_le_mul hlog2_gt.le hdiff (by norm_num) (by linarith)
      nlinarith
    have hq_ge : Real.exp (-(0.184 : ℝ) * (n : ℝ)) ≤ q ^ (((k : ℝ) - 1) / 2) := by
      have he_gt : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hinv : (Real.exp 1)⁻¹ ≤ (2.718 : ℝ)⁻¹ :=
        (inv_le_inv₀ (Real.exp_pos 1) (by norm_num)).mpr he_gt.le
      have hlog := mul_log_ge_neg_inv_exp hq_pos
      have hexp_ge : -(0.184 : ℝ) * (n : ℝ) ≤ ((k : ℝ) / 2) * Real.log q := by
        have h1 : -(0.184 : ℝ) * (n : ℝ) ≤ ((n : ℝ) / 2) * -(Real.exp 1)⁻¹ := by
          have : (Real.exp 1)⁻¹ ≤ 0.368 := by linarith
          nlinarith
        have h2 : ((n : ℝ) / 2) * -(Real.exp 1)⁻¹ ≤ ((n : ℝ) / 2) * (q * Real.log q) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
        have h3 : ((n : ℝ) / 2) * (q * Real.log q) = ((k : ℝ) / 2) * Real.log q := by
          dsimp only [q]; field_simp [hn_pos.ne']
        linarith
      calc Real.exp (-(0.184 : ℝ) * (n : ℝ))
          ≤ Real.exp (((k : ℝ) / 2) * Real.log q) := Real.exp_le_exp.mpr hexp_ge
        _ = q ^ ((k : ℝ) / 2) := by rw [Real.rpow_def_of_pos hq_pos, mul_comm (Real.log q)]
        _ ≤ q ^ (((k : ℝ) - 1) / 2) :=
            Real.rpow_le_rpow_of_exponent_ge hq_pos hq_le1 (by linarith)
    have hgap : ((n : ℝ) + 1) * Real.exp (-(0.0274 : ℝ) * (n : ℝ)) ≤ 32 :=
      add_one_le_32_mul_exp_gap (by norm_num)
    have hsplit : Real.exp (-(0.2114 : ℝ) * (n : ℝ)) =
        Real.exp (-(0.0274 : ℝ) * (n : ℝ)) * Real.exp (-(0.184 : ℝ) * (n : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc |normKrawtchoukBar n l z|
        ≤ ((n : ℝ) + 1) * (2 : ℝ) ^ (-((n : ℝ) / 2) *
            (binEntropy2 p - (signSum z) ^ 2 / (n : ℝ) ^ 2)) := hmain
      _ ≤ ((n : ℝ) + 1) * Real.exp (-(0.2114 : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left h2exp (by positivity)
      _ = (((n : ℝ) + 1) * Real.exp (-(0.0274 : ℝ) * (n : ℝ))) *
            Real.exp (-(0.184 : ℝ) * (n : ℝ)) := by rw [hsplit]; ring
      _ ≤ 32 * q ^ (((k : ℝ) - 1) / 2) :=
          mul_le_mul hgap hq_ge (Real.exp_pos _).le (by norm_num)
  · push Not at hp3
    have hent := theorem14_small_b_entropy_bound hk2 hkl hln hp3.le hb
    by_cases hp15 : (3 / 20 : ℝ) ≤ p
    · have hcp : (0.361 : ℝ) ≤ 1 - (3 / 5 : ℝ) * Real.log 2 - p / 2 - p ^ 2 / 2 := by
        have hp_sq : p ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by nlinarith
        linarith
      have hl_ge : (3 / 20 : ℝ) * (n : ℝ) ≤ (l : ℝ) := (le_div_iff₀ hn_pos).mp hp15
      have hexp_le : Real.exp (-((l : ℝ) / 2) *
            (1 - (3 / 5 : ℝ) * Real.log 2 - p / 2 - p ^ 2 / 2)) ≤
          Real.exp (-(0.027 : ℝ) * (n : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hgap : ((n : ℝ) + 1) * Real.exp (-(0.027 : ℝ) * (n : ℝ)) ≤ 32 :=
        add_one_le_32_mul_exp_gap (by norm_num)
      calc |normKrawtchoukBar n l z|
          ≤ ((n : ℝ) + 1) * Real.exp (-((l : ℝ) / 2) *
              (1 - (3 / 5 : ℝ) * Real.log 2 - p / 2 - p ^ 2 / 2)) *
              q ^ (((k : ℝ) - 1) / 2) := hent
        _ ≤ (((n : ℝ) + 1) * Real.exp (-(0.027 : ℝ) * (n : ℝ))) *
              q ^ (((k : ℝ) - 1) / 2) := by gcongr
        _ ≤ 32 * q ^ (((k : ℝ) - 1) / 2) := by gcongr
    · push Not at hp15
      set X : ℝ := ((n : ℝ) + 1) / 32
      have hX_pos : 0 < X := by positivity
      by_cases hlogX : Real.log X ≤ (0.497 : ℝ) * ((l : ℝ) / 2)
      · have hcp : (0.497 : ℝ) ≤ 1 - (3 / 5 : ℝ) * Real.log 2 - p / 2 - p ^ 2 / 2 := by
          have hp_sq : p ^ 2 ≤ (3 / 20 : ℝ) ^ 2 := by nlinarith
          linarith
        have hexp_le : Real.exp (-((l : ℝ) / 2) *
              (1 - (3 / 5 : ℝ) * Real.log 2 - p / 2 - p ^ 2 / 2)) ≤ X⁻¹ := by
          rw [← Real.exp_log hX_pos, ← Real.exp_neg]
          exact Real.exp_le_exp.mpr (by nlinarith)
        have hcoef : ((n : ℝ) + 1) * X⁻¹ = 32 := by dsimp only [X]; field_simp
        calc |normKrawtchoukBar n l z|
            ≤ ((n : ℝ) + 1) * Real.exp (-((l : ℝ) / 2) *
                (1 - (3 / 5 : ℝ) * Real.log 2 - p / 2 - p ^ 2 / 2)) *
                q ^ (((k : ℝ) - 1) / 2) := hent
          _ ≤ (((n : ℝ) + 1) * X⁻¹) * q ^ (((k : ℝ) - 1) / 2) := by gcongr
          _ = 32 * q ^ (((k : ℝ) - 1) / 2) := by rw [hcoef]
      · push Not at hlogX
        exact theorem14_small_b_u1_bound hk2 hkl hln hp15 hlogX hb

/-- **Theorem 14 (Typical shifts fool symmetric functions)**:
For all `1 ≤ k ≤ n`, every distribution `D` on `{-1, 1}^n` with `𝔼[D^S] = 0` for all
`|S| ∈ [1, k] ∪ [n - k, n]`, and every bounded symmetric function `f : {-1, 1}^n → [-1, 1]`,
`𝔼 u, |𝔼[f(u + D)] - 𝔼[f(U)]| ≤ 6 * (k / n)^((k - 1)/4)`. -/
theorem typical_shift_fools_symmetric {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {D : PMF (Fin n → Bool)}
    (hD : ∀ S : Finset (Fin n),
      (1 ≤ S.card ∧ S.card ≤ k) ∨ (n - k ≤ S.card ∧ S.card ≤ n) →
      expect D (chi ℝ S) = 0)
    {f : (Fin n → Bool) → ℝ} (hf : BooleanFunction.IsSymmetric f) (hf1 : ∀ x, |f x| ≤ 1) :
    𝔼 u : Fin n → Bool,
        |expect D (fun x ↦ f (u + x)) - expect (uniformPMF n) f| ≤
      6 * ((k : ℝ) / (n : ℝ)) ^ (((k : ℝ) - 1) / 4) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hbase_pos : 0 < (k : ℝ) / (n : ℝ) := by positivity
  have hbase_le1 : (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hkn)
  have hcs : (𝔼 u : Fin n → Bool, |expect D (fun x ↦ f (u + x)) - expect (uniformPMF n) f|) ^ 2 ≤
      𝔼 u : Fin n → Bool, (expect D (fun x ↦ f (u + x)) - expect (uniformPMF n) f) ^ 2 := by
    have h := sq_expect_le_expect_sq (uniformPMF n)
      (fun u ↦ |expect D (fun x ↦ f (u + x)) - expect (uniformPMF n) f|)
    simpa only [expect_uniformPMF, sq_abs] using h
  by_cases htriv : k = 1 ∨ n ≤ 2 * k + 1
  · rcases htriv with rfl | hhalf
    · simp only [Nat.cast_one, sub_self, zero_div, Real.rpow_zero, mul_one]
      have hpt : ∀ u : Fin n → Bool,
          |expect D (fun x ↦ f (u + x)) - expect (uniformPMF n) f| ≤ 2 := fun u ↦ by
        have h1 : |expect D (fun x ↦ f (u + x))| ≤ 1 := abs_expect_le_one D fun x ↦ hf1 (u + x)
        have h2 : |expect (uniformPMF n) f| ≤ 1 := abs_expect_le_one (uniformPMF n) hf1
        calc |expect D (fun x ↦ f (u + x)) - expect (uniformPMF n) f|
            ≤ |expect D (fun x ↦ f (u + x))| + |expect (uniformPMF n) f| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add h1 h2
          _ = 2 := by norm_num
      exact (expect_le univ_nonempty fun u _ ↦ hpt u).trans (by norm_num)
    · have hsq0 : 𝔼 u : Fin n → Bool,
          (expect D (fun x ↦ f (u + x)) - expect (uniformPMF n) f) ^ 2 = 0 := by
        rw [expect_shift_sub_sq_eq_expect_xor hD f]
        have hempty : univ.filter (fun S : Finset (Fin n) ↦ k < S.card ∧ S.card < n - k) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro S hS; have h := (mem_filter.mp hS).2; omega
        rw [hempty]
        simp only [sum_empty, expect_const]
      rw [hsq0] at hcs
      have h0 : 𝔼 u : Fin n → Bool, |expect D (fun x ↦ f (u + x)) - expect (uniformPMF n) f| = 0 :=
        sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
      rw [h0]
      positivity
  · push Not at htriv
    obtain ⟨hk_ne1, hkn2⟩ := htriv
    have hk2 : 2 ≤ k := by omega
    set D2 := xorPMF D D
    set m : ℕ := k / 2
    have hm1 : 1 ≤ m := by omega
    have h2m : 2 * m ≤ k := by omega
    have hkm_real : ((k : ℝ) - 1) / 2 ≤ (m : ℝ) := by
      have : k - 1 ≤ 2 * m := by omega
      have hcast : ((k - 1 : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub hk, Nat.cast_one] at hcast
      push_cast at hcast; linarith
    have hD2_kw : IsKWiseUniform D2 (2 * m) := fun S hS1 hSk ↦
      isKWiseUniform_xorPMF_self hD S hS1 (hSk.trans h2m)
    set t : ℝ := (61 / 100 : ℝ) * (n : ℝ)
    have ht_pos : 0 < t := by positivity
    have htail : prob D2 (fun z ↦ t ≤ |signSum z|) ≤
        Real.sqrt 2 * ((k : ℝ) / (n : ℝ)) ^ (((k : ℝ) - 1) / 2) := by
      have hcor := prob_abs_signSum_ge_le hD2_kw ht_pos
      have hbase : 2 * (m : ℝ) * (n : ℝ) / (Real.exp 1 * t ^ 2) ≤ (k : ℝ) / (n : ℝ) := by
        have h2m_r : 2 * (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2m
        have he27 : (2.7 : ℝ) ≤ Real.exp 1 := exp_one_gt_two_point_seven.le
        have heq : 2 * (m : ℝ) * (n : ℝ) / (Real.exp 1 * t ^ 2) =
            (10000 / (3721 * Real.exp 1)) * (2 * (m : ℝ) / (n : ℝ)) := by
          dsimp only [t]; field_simp [hn_pos.ne', (Real.exp_pos 1).ne']; ring
        have hcoef : (10000 : ℝ) / (3721 * Real.exp 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; nlinarith
        rw [heq]
        calc (10000 / (3721 * Real.exp 1)) * (2 * (m : ℝ) / (n : ℝ))
            ≤ 1 * ((k : ℝ) / (n : ℝ)) := by gcongr
          _ = (k : ℝ) / (n : ℝ) := one_mul _
      have hpow1 : (2 * (m : ℝ) * (n : ℝ) / (Real.exp 1 * t ^ 2)) ^ m ≤
          ((k : ℝ) / (n : ℝ)) ^ (m : ℝ) := by
        rw [← Real.rpow_natCast (_ / _)]
        exact Real.rpow_le_rpow (by positivity) hbase (by positivity)
      have hpow2 : ((k : ℝ) / (n : ℝ)) ^ (m : ℝ) ≤
          ((k : ℝ) / (n : ℝ)) ^ (((k : ℝ) - 1) / 2) :=
        Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le1 hkm_real
      exact hcor.trans (mul_le_mul_of_nonneg_left (hpow1.trans hpow2) (Real.sqrt_nonneg 2))
    have hmom : expect D2 (fun z ↦ ((8 / 3 : ℝ) * ((signSum z) ^ 2 / (n : ℝ) ^ 2)) ^ m) ≤
        Real.sqrt 2 * ((k : ℝ) / (n : ℝ)) ^ (((k : ℝ) - 1) / 2) := by
      have hpt_eq : ∀ z : Fin n → Bool,
          ((8 / 3 : ℝ) * ((signSum z) ^ 2 / (n : ℝ) ^ 2)) ^ m =
            ((8 / 3 : ℝ) ^ m / (n : ℝ) ^ (2 * m)) * signSum z ^ (2 * m) := fun z ↦ by
        rw [mul_pow, div_pow (signSum z ^ 2), ← pow_mul (signSum z) 2 m, ← pow_mul (n : ℝ) 2 m]
        ring
      simp_rw [hpt_eq, expect_const_mul]
      have h27 := expect_signSum_pow_le_of_kWiseUniform hD2_kw
      have hmul := mul_le_mul_of_nonneg_left h27 (by positivity : 0 ≤
        (8 / 3 : ℝ) ^ m / (n : ℝ) ^ (2 * m))
      have hsimp : ((8 / 3 : ℝ) ^ m / (n : ℝ) ^ (2 * m)) *
            (Real.sqrt 2 * (2 * (m : ℝ) * (n : ℝ) / Real.exp 1) ^ m) =
          Real.sqrt 2 * ((8 / (3 * Real.exp 1)) * (2 * (m : ℝ) / (n : ℝ))) ^ m := by
        rw [pow_mul (n : ℝ) 2 m, mul_left_comm ((8 / 3 : ℝ) ^ m / _), ← div_pow, ← mul_pow]
        congr 2
        field_simp [hn_pos.ne', (Real.exp_pos 1).ne']
      rw [hsimp] at hmul
      have hbase : (8 / (3 * Real.exp 1)) * (2 * (m : ℝ) / (n : ℝ)) ≤ (k : ℝ) / (n : ℝ) := by
        have h2m_r : 2 * (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2m
        have he27 : (2.7 : ℝ) ≤ Real.exp 1 := exp_one_gt_two_point_seven.le
        have hcoef : (8 : ℝ) / (3 * Real.exp 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; nlinarith
        calc (8 / (3 * Real.exp 1)) * (2 * (m : ℝ) / (n : ℝ))
            ≤ 1 * ((k : ℝ) / (n : ℝ)) := by gcongr
          _ = (k : ℝ) / (n : ℝ) := one_mul _
      have hpow1 : ((8 / (3 * Real.exp 1)) * (2 * (m : ℝ) / (n : ℝ))) ^ m ≤
          ((k : ℝ) / (n : ℝ)) ^ (m : ℝ) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow (by positivity) hbase (by positivity)
      have hpow2 : ((k : ℝ) / (n : ℝ)) ^ (m : ℝ) ≤
          ((k : ℝ) / (n : ℝ)) ^ (((k : ℝ) - 1) / 2) :=
        Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le1 hkm_real
      exact hmul.trans (mul_le_mul_of_nonneg_left (hpow1.trans hpow2) (Real.sqrt_nonneg 2))
    let Φ : (Fin n → Bool) → ℝ := fun z ↦
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) ↦ k < S.card ∧ S.card < n - k),
        fourierCoeff f S ^ 2 * chi ℝ S z
    let C₀ : ℝ := 32 * ((k : ℝ) / (n : ℝ)) ^ (((k : ℝ) - 1) / 2)
    have hC₀_nn : 0 ≤ C₀ := by positivity
    have hpt : ∀ z : Fin n → Bool,
        Φ z ≤ (if t ≤ |signSum z| then (1 : ℝ) else 0) +
          ((8 / 3 : ℝ) * ((signSum z) ^ 2 / (n : ℝ) ^ 2)) ^ m + C₀ := fun z ↦ by
      by_cases hz : t ≤ |signSum z|
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hz h]
        have h1 : Φ z ≤ 1 := (le_abs_self _).trans (abs_sum_mid_fourierCoeff_sq_le_one f hf1 z)
        have h2 : 0 ≤ ((8 / 3 : ℝ) * ((signSum z) ^ 2 / (n : ℝ) ^ 2)) ^ m := by positivity
        linarith
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz, zero_add]
        have hz_lt : |signSum z| < t := lt_of_not_ge hz
        let Bz : ℝ := ((8 / 3 : ℝ) * ((signSum z) ^ 2 / (n : ℝ) ^ 2)) ^ m + C₀
        have hBz_nn : 0 ≤ Bz := by positivity
        refine (le_abs_self _).trans (abs_sum_mid_le_sup_normKrawtchoukBar hf hf1 z hBz_nn
          fun l hl ↦ ?_)
        obtain ⟨hkl', hl2⟩ := mem_Icc.mp hl
        set b : ℝ := (signSum z) ^ 2 / (n : ℝ) ^ 2
        by_cases hb : (3 / 5 : ℝ) * ((l : ℝ) / (n : ℝ)) ≤ b
        · have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega)
          have hb_pos : 0 < (8 / 3 : ℝ) * b := by
            have : 0 < (3 / 5 : ℝ) * ((l : ℝ) / (n : ℝ)) := by positivity
            linarith
          have hb_le1 : (8 / 3 : ℝ) * b ≤ 1 := by
            have hsq : (signSum z) ^ 2 ≤ t ^ 2 := by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) hz_lt.le 2
            have hb_t : b ≤ (61 / 100 : ℝ) ^ 2 := by
              dsimp only [b]
              rw [div_le_iff₀ (sq_pos_of_pos hn_pos)]
              dsimp only [t] at hsq
              nlinarith
            linarith
          have hkraw := abs_normKrawtchoukBar_le (by omega : 1 ≤ l) (by omega : l ≤ n) z
          have hsum_le : (l : ℝ) / (n : ℝ) + b ≤ (8 / 3 : ℝ) * b := by linarith
          have hml : (m : ℝ) ≤ (l : ℝ) / 2 := by
            have : (2 * m : ℝ) ≤ (l : ℝ) := by exact_mod_cast (by omega : 2 * m ≤ l)
            linarith
          have h1 : |normKrawtchoukBar n l z| ≤ ((8 / 3 : ℝ) * b) ^ m := by
            calc |normKrawtchoukBar n l z|
                ≤ ((l : ℝ) / (n : ℝ) + b) ^ ((l : ℝ) / 2) := hkraw
              _ ≤ ((8 / 3 : ℝ) * b) ^ ((l : ℝ) / 2) :=
                  Real.rpow_le_rpow (by positivity) hsum_le (by positivity)
              _ ≤ ((8 / 3 : ℝ) * b) ^ (m : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_ge hb_pos hb_le1 hml
              _ = ((8 / 3 : ℝ) * b) ^ m := Real.rpow_natCast _ m
          exact h1.trans (le_add_of_nonneg_right hC₀_nn)
        · push Not at hb
          exact (theorem14_small_b_bound hk2 hkn2 hkl' hl2 hb).trans
            (le_add_of_nonneg_left (by positivity))
    have hsq_le : 𝔼 u : Fin n → Bool,
          (expect D (fun x ↦ f (u + x)) - expect (uniformPMF n) f) ^ 2 ≤
        36 * ((k : ℝ) / (n : ℝ)) ^ (((k : ℝ) - 1) / 2) := by
      rw [expect_shift_sub_sq_eq_expect_xor hD f]
      have hsum_exp : expect D2 Φ ≤
          prob D2 (fun z ↦ t ≤ |signSum z|) +
            expect D2 (fun z ↦ ((8 / 3 : ℝ) * ((signSum z) ^ 2 / (n : ℝ) ^ 2)) ^ m) + C₀ := by
        calc expect D2 Φ
            ≤ expect D2 (fun z ↦ (if t ≤ |signSum z| then (1 : ℝ) else 0) +
                ((8 / 3 : ℝ) * ((signSum z) ^ 2 / (n : ℝ) ^ 2)) ^ m + C₀) := expect_mono D2 hpt
          _ = expect D2 (fun z ↦ (if t ≤ |signSum z| then (1 : ℝ) else 0) +
                ((8 / 3 : ℝ) * ((signSum z) ^ 2 / (n : ℝ) ^ 2)) ^ m) + expect D2 (fun _ ↦ C₀) :=
              expect_add D2 _ _
          _ = prob D2 (fun z ↦ t ≤ |signSum z|) +
                expect D2 (fun z ↦ ((8 / 3 : ℝ) * ((signSum z) ^ 2 / (n : ℝ) ^ 2)) ^ m) + C₀ := by
              rw [expect_add, ← prob_eq_expect, expect_const]
      have hsqrt2 : Real.sqrt 2 ≤ (1.5 : ℝ) := by rw [Real.sqrt_le_iff]; norm_num
      have hconst : Real.sqrt 2 + Real.sqrt 2 + 32 ≤ (36 : ℝ) := by linarith
      calc expect D2 Φ
          ≤ Real.sqrt 2 * ((k : ℝ) / (n : ℝ)) ^ (((k : ℝ) - 1) / 2) +
              Real.sqrt 2 * ((k : ℝ) / (n : ℝ)) ^ (((k : ℝ) - 1) / 2) +
              32 * ((k : ℝ) / (n : ℝ)) ^ (((k : ℝ) - 1) / 2) :=
            hsum_exp.trans (add_le_add (add_le_add htail hmom) le_rfl)
        _ = (Real.sqrt 2 + Real.sqrt 2 + 32) * ((k : ℝ) / (n : ℝ)) ^ (((k : ℝ) - 1) / 2) := by
            ring
        _ ≤ 36 * ((k : ℝ) / (n : ℝ)) ^ (((k : ℝ) - 1) / 2) :=
            mul_le_mul_of_nonneg_right hconst (by positivity)
    have hsqrt := Real.sqrt_le_sqrt (hcs.trans hsq_le)
    rw [Real.sqrt_sq (expect_nonneg fun _ _ ↦ abs_nonneg _), Real.sqrt_mul (by norm_num),
      show Real.sqrt 36 = (6 : ℝ) by
        rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      Real.sqrt_eq_rpow, ← Real.rpow_mul hbase_pos.le] at hsqrt
    refine hsqrt.trans_eq ?_
    congr 2; ring

/-! ### 6. Non-Vacuity Witness for Theorem 14 -/

/-- Non-vacuity witness for Theorem 14 (`n = 4, k = 1`): `D` is the uniform distribution on
`{![false,false,false,false], ![true,true,true,true], ![false,false,false,true],
![true,true,true,false]}`, which satisfies `𝔼[D^S] = 0` for all `|S| ∈ {1, 3, 4}`, yet is
non-uniform (`𝔼[D^{0, 1}] = 1 ≠ 0`), paired with the symmetric bounded function
`f x = signSum x / 4`. -/
theorem exists_theorem14_nonvacuous_witness :
    ∃ (n k : ℕ) (_ : 1 ≤ k) (_ : k ≤ n) (D : PMF (Fin n → Bool))
      (f : (Fin n → Bool) → ℝ),
      (∀ S : Finset (Fin n),
        (1 ≤ S.card ∧ S.card ≤ k) ∨ (n - k ≤ S.card ∧ S.card ≤ n) →
        expect D (chi ℝ S) = 0) ∧
      BooleanFunction.IsSymmetric f ∧ (∀ x, |f x| ≤ 1) ∧
      ∃ S : Finset (Fin n), expect D (chi ℝ S) ≠ 0 := by
  let v₀ : Fin 4 → Bool := ![false, false, false, false]
  let v₁ : Fin 4 → Bool := ![true, true, true, true]
  let v₂ : Fin 4 → Bool := ![false, false, false, true]
  let v₃ : Fin 4 → Bool := ![true, true, true, false]
  let supp : Finset (Fin 4 → Bool) := {v₀, v₁, v₂, v₃}
  have hcard : supp.card = 4 := by decide
  let D : PMF (Fin 4 → Bool) := ⟨fun x ↦ if x ∈ supp then (1 / 4 : ℝ≥0∞) else 0, by
    convert hasSum_fintype (fun x ↦ if x ∈ supp then (1 / 4 : ℝ≥0∞) else 0)
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hcard,
      Nat.cast_ofNat]
    rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩
  have hD_exp : ∀ S : Finset (Fin 4),
      expect D (chi ℝ S) = (∑ x ∈ supp, chi ℝ S x) / 4 := fun S ↦ by
    have hval : ∀ x, (D x).toReal = if x ∈ supp then (1 / 4 : ℝ) else 0 := fun x ↦ by
      change (if x ∈ supp then (1 / 4 : ℝ≥0∞) else 0).toReal = _
      split_ifs <;> norm_num
    rw [expect_eq_sum]
    simp_rw [hval, ite_mul, zero_mul, ← Finset.sum_filter]
    have hfilt : univ.filter (· ∈ supp) = supp := by ext x; simp
    rw [hfilt, ← Finset.mul_sum, div_eq_inv_mul]; ring
  let f : (Fin 4 → Bool) → ℝ := fun x ↦ signSum x / 4
  have hf_sym : BooleanFunction.IsSymmetric f := fun σ x ↦ by
    dsimp only [f]
    rw [signSum_eq, signSum_eq]
    congr 1
    exact Fintype.sum_equiv σ (fun i ↦ signVal ((x ∘ σ) i)) (fun i ↦ signVal (x i)) fun _ ↦ rfl
  have hf1 : ∀ x, |f x| ≤ 1 := fun x ↦ by
    dsimp only [f]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_le_one (by norm_num)]
    exact_mod_cast abs_signSum_le x
  refine ⟨4, 1, le_rfl, by norm_num, D, f, ?_, hf_sym, hf1, ?_⟩
  · intro S hS
    rw [hD_exp]
    have hsum0 : ∑ x ∈ supp, chi ℝ S x = 0 := by
      have hcard : (1 ≤ S.card ∧ S.card ≤ 1) ∨ (3 ≤ S.card ∧ S.card ≤ 4) := hS
      have hsum_int : (∑ x ∈ supp, (∏ i ∈ S, if x i then (-1 : ℤ) else 1)) = 0 := by
        revert S hcard; decide
      have hchi_int : ∀ x : Fin 4 → Bool,
          chi ℝ S x = ((∏ i ∈ S, if x i then (-1 : ℤ) else 1 : ℤ) : ℝ) := fun x ↦ by
        rw [chi_eq_prod_signVal]
        push_cast
        refine prod_congr rfl fun i _ ↦ ?_
        cases x i <;> simp [signVal]
      simp_rw [hchi_int]
      exact_mod_cast hsum_int
    rw [hsum0, zero_div]
  · refine ⟨{0, 1}, ?_⟩
    rw [hD_exp]
    have hchi_int : ∀ x : Fin 4 → Bool,
        chi ℝ ({0, 1} : Finset (Fin 4)) x =
          ((∏ i ∈ ({0, 1} : Finset (Fin 4)), if x i then (-1 : ℤ) else 1 : ℤ) : ℝ) := fun x ↦ by
      rw [chi_eq_prod_signVal]
      push_cast
      refine prod_congr rfl fun i _ ↦ ?_
      cases x i <;> simp [signVal]
    simp_rw [hchi_int]
    have hsum4 : (∑ x ∈ supp, ∏ i ∈ ({0, 1} : Finset (Fin 4)),
        if x i then (-1 : ℤ) else 1) = 4 := by decide
    have hsumR : (∑ x ∈ supp, ((∏ i ∈ ({0, 1} : Finset (Fin 4)),
        if x i then (-1 : ℤ) else 1 : ℤ) : ℝ)) = 4 := by exact_mod_cast hsum4
    rw [hsumR]
    norm_num

end Papers.lipics_ccc_2024_18
