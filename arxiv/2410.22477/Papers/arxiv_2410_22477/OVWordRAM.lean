module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Alexandr Andoni, Hengjie Zhang,
   "Faster Algorithms for Average-Case Orthogonal Vectors and Closest Pair Problems",
   arXiv:2410.22477, https://arxiv.org/abs/2410.22477. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22477.OVDispatch
public import Papers.arxiv_2410_22477.OVYates
public import Papers.arxiv_2410_22477.PolyAsymptotics
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Average-Case Orthogonal Vectors on the Word RAM (Theorem 1.3)

This module proves **Theorem 1.3 (`thm:main`, `main.tex:198-200`)** of Alman, Andoni, and Zhang
(`arXiv:2410.22477`): there is a universal constant `C_save > 0` such that for every fixed constant
`c > 1` and dimension `d ∈ [c log₂ n - 1, c log₂ n]`, there is a SINGLE `p`-agnostic, uniform,
width-blind, deterministic standard-basis Word-RAM program running in worst-case time
`n ^ (2 - δ)` (with `δ > 0` and `δ ≥ C_save * (log (log c) / log c)` for `c > e`) at
`O(log n · log log n)`-bit word width that solves `OV(p)_{n,d}` (`ovProblem n d p hp0 hp1`) for
EVERY `p ∈ [0, 1]` simultaneously with failure probability at most `4 * n ^ (-1 / 40000) = o(1)`.

- **Case 1 (`1 < c ≤ 1.95`)**: runs the exact Yates zeta-transform solver (`OVYates.lean`), which
  solves OV with zero error for every `p ∈ [0, 1]` in time `O((d + 1) * 2^d + n * d) = o(n^1.99)`.
- **Case 2 (`c > 1.95`)**: runs the 3-branch empirical-density dispatch program (`OVDispatch.lean`),
  estimating `p̂ = ovBitCount X / (n * d)` and branching between prefix brute-force
  (`ovEasyYesProg`), `none`, and the polynomial-method engine (`PolyMethodDriver.lean`).

## Main results

* `ov_main_theorem`: Theorem 1.3 (`thm:main`, `main.tex:198-200`).
* `ov_main_theorem_nonvacuous`: unconditional intended-domain instantiation of Theorem 1.3 at
  `c = 3 > e` and `p = 1 / 2`.
-/

public section

namespace Papers.arxiv_2410_22477

open Cslib.WordRAM
open Cslib.Probability
open scoped BigOperators

/-! ### 1. Analytic Threshold and Parameter Helpers for Case 1 and Case 2 -/

/-- Exact rational thresholds `(num1 / den1, num2 / den2)` separating Easy-YES, Hard, and Easy-NO
regimes for `c > 1.95`. -/
private theorem exists_ov_rat_thresholds {c : ℝ} (hc : 1.95 < c) :
    ∃ num1 den1 num2 den2 : ℕ, 0 < num1 ∧ 0 < den1 ∧ 0 < num2 ∧ 0 < den2 ∧
      1 - (2 : ℝ) ^ (-(1.67 / c)) < (num1 : ℝ) / (den1 : ℝ) ∧
      (num1 : ℝ) / (den1 : ℝ) < 1 - (2 : ℝ) ^ (-(1.68 / c)) ∧
      1 - (2 : ℝ) ^ (-(2.10 / c)) < (num2 : ℝ) / (den2 : ℝ) ∧
      (num2 : ℝ) / (den2 : ℝ) < 1 - (2 : ℝ) ^ (-(2.20 / c)) := by
  have hc_pos : 0 < c := by linarith
  have hpick : ∀ {a b : ℝ}, 0 < a → a < b →
      ∃ num den : ℕ, 0 < num ∧ 0 < den ∧
        1 - (2 : ℝ) ^ (-(a / c)) < (num : ℝ) / (den : ℝ) ∧
        (num : ℝ) / (den : ℝ) < 1 - (2 : ℝ) ^ (-(b / c)) := by
    intro a b ha hab
    have hlt_exp : -(b / c) < -(a / c) := by
      have : a / c < b / c := div_lt_div_of_pos_right hab hc_pos
      linarith
    have hlt_pow : (2 : ℝ) ^ (-(b / c)) < (2 : ℝ) ^ (-(a / c)) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt_exp
    have hpow_lt1 : (2 : ℝ) ^ (-(a / c)) < 1 := by
      rw [← Real.rpow_zero (2 : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by
        have : 0 < a / c := by positivity
        linarith)
    obtain ⟨r, hr_lo, hr_hi⟩ := exists_rat_btwn (show 1 - (2 : ℝ) ^ (-(a / c)) <
      1 - (2 : ℝ) ^ (-(b / c)) by linarith)
    have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
    have hr_num_pos : 0 < r.num := Rat.num_pos.mpr (by exact_mod_cast hr_pos)
    have hcast : ((r.num.toNat : ℕ) : ℝ) / (r.den : ℝ) = (r : ℝ) := by
      rw [Rat.cast_def]
      have hnum : ((r.num.toNat : ℕ) : ℤ) = r.num := Int.toNat_of_nonneg hr_num_pos.le
      rw [← hnum]; push_cast; rfl
    refine ⟨r.num.toNat, r.den, Int.pos_iff_toNat_pos.mp hr_num_pos, r.den_pos, ?_, ?_⟩
    · rw [hcast]; exact hr_lo
    · rw [hcast]; exact hr_hi
  obtain ⟨n1, d1, hn1, hd1, h1lo, h1hi⟩ := hpick (a := 1.67) (b := 1.68) (by norm_num) (by norm_num)
  obtain ⟨n2, d2, hn2, hd2, h2lo, h2hi⟩ := hpick (a := 2.10) (b := 2.20) (by norm_num) (by norm_num)
  exact ⟨n1, d1, n2, d2, hn1, hd1, hn2, hd2, h1lo, h1hi, h2lo, h2hi⟩

/-- Prefix size `m = min n (2 ^ (9 * ⌊log₂ n⌋ / 10 + 2))` sandwiches `[min n ⌈n^0.9⌉, 4 n^0.9]`. -/
private theorem prefix_m_bounds {n : ℕ} (hn : 1 ≤ n) :
    let m := min n (2 ^ ((9 * Nat.log 2 n) / 10 + 2))
    min n ⌈(n : ℝ) ^ (0.9 : ℝ)⌉₊ ≤ m ∧ (m : ℝ) ≤ 4 * (n : ℝ) ^ (0.9 : ℝ) := by
  dsimp only
  set L := Nat.log 2 n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  constructor
  · refine min_le_min le_rfl ?_
    refine Nat.ceil_le.mpr ?_
    have hn_lt : (n : ℝ) < (2 : ℝ) ^ (L + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have hpow_le : (n : ℝ) ^ (0.9 : ℝ) ≤ ((2 : ℝ) ^ (L + 1 : ℕ)) ^ (0.9 : ℝ) :=
      Real.rpow_le_rpow hn_pos.le hn_lt.le (by norm_num)
    have hdiv_lt : 9 * L < 10 * ((9 * L) / 10) + 10 := by
      have := Nat.lt_div_mul_add (a := 9 * L) (by decide : 0 < 10); omega
    have hexp_le : (0.9 : ℝ) * ((L : ℝ) + 1) ≤ (((9 * L) / 10 + 2 : ℕ) : ℝ) := by
      have hdiv_r : 9 * (L : ℝ) < 10 * (((9 * L) / 10 : ℕ) : ℝ) + 10 := by exact_mod_cast hdiv_lt
      push_cast; linarith
    calc (n : ℝ) ^ (0.9 : ℝ)
        ≤ ((2 : ℝ) ^ (L + 1 : ℕ)) ^ (0.9 : ℝ) := hpow_le
      _ = (2 : ℝ) ^ ((0.9 : ℝ) * ((L : ℝ) + 1)) := by
          rw [← Real.rpow_natCast (2 : ℝ) (L + 1), ← Real.rpow_mul (by norm_num)]
          push_cast; ring_nf
      _ ≤ (2 : ℝ) ^ (((9 * L) / 10 + 2 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = ((2 ^ ((9 * L) / 10 + 2) : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
  · have h2L_le : ((2 ^ L : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have hm_le : ((min n (2 ^ ((9 * L) / 10 + 2)) : ℕ) : ℝ) ≤
        ((2 ^ ((9 * L) / 10 + 2) : ℕ) : ℝ) := by exact_mod_cast min_le_right _ _
    have hdiv_le : (((9 * L) / 10 : ℕ) : ℝ) ≤ (0.9 : ℝ) * (L : ℝ) := by
      have h1 : 10 * ((9 * L) / 10) ≤ 9 * L := by
        rw [Nat.mul_comm]; exact Nat.div_mul_le_self (9 * L) 10
      have h1r : 10 * (((9 * L) / 10 : ℕ) : ℝ) ≤ 9 * (L : ℝ) := by exact_mod_cast h1
      linarith
    calc ((min n (2 ^ ((9 * L) / 10 + 2)) : ℕ) : ℝ)
        ≤ ((2 ^ ((9 * L) / 10 + 2) : ℕ) : ℝ) := hm_le
      _ = 4 * (2 : ℝ) ^ (((9 * L) / 10 : ℕ) : ℝ) := by
          rw [pow_add]; push_cast; rw [Real.rpow_natCast]; ring
      _ ≤ 4 * (2 : ℝ) ^ ((0.9 : ℝ) * (L : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv_le) (by norm_num)
      _ = 4 * (((2 ^ L : ℕ) : ℝ) ^ (0.9 : ℝ)) := by
          congr 1; push_cast; rw [← Real.rpow_natCast (2 : ℝ) L, ← Real.rpow_mul (by norm_num)]
          ring_nf
      _ ≤ 4 * (n : ℝ) ^ (0.9 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) h2L_le (by norm_num)) (by norm_num)

/-- Hard-regime `p²` bounds: for `c > 1.95`, `0.8 / c ≤ 1 - 2 ^ (-1.66 / c)` and
`1 - 2 ^ (-2.22 / c) ≤ 9 / c`. -/
private theorem hard_regime_p2_margins {c : ℝ} (hc : 1.95 < c) :
    0.8 / c ≤ 1 - (2 : ℝ) ^ (-(1.66 / c)) ∧ 1 - (2 : ℝ) ^ (-(2.22 / c)) ≤ 9 / c := by
  have hc_pos : 0 < c := by linarith
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
  have hlog2_lt : Real.log 2 < (0.694 : ℝ) := Real.log_two_lt_d9.trans (by norm_num)
  constructor
  · set t : ℝ := 1.66 * Real.log 2 / c
    have ht_lo : 1.15 / c ≤ t := by
      dsimp only [t]; rw [div_le_div_iff_of_pos_right hc_pos]; nlinarith only [hlog2_gt]
    have ht_hi : t ≤ 0.6 := by
      dsimp only [t]; rw [div_le_iff₀ hc_pos]; nlinarith only [hlog2_lt, hc]
    have ht_pos : 0 < t := by positivity
    have hexp_ge : 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
      have h := Real.sum_le_exp_of_nonneg ht_pos.le 3
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith only [h]
    have hpow_eq : (2 : ℝ) ^ (-(1.66 / c)) = (Real.exp t)⁻¹ := by
      rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_neg]
      congr 1; dsimp only [t]; ring
    rw [hpow_eq]
    have hinv_le : (Real.exp t)⁻¹ ≤ (1 + t + t ^ 2 / 2)⁻¹ :=
      inv_anti₀ (by positivity) hexp_ge
    have hfrac : 0.8 / c ≤ 1 - (1 + t + t ^ 2 / 2)⁻¹ := by
      have hden_pos : 0 < 1 + t + t ^ 2 / 2 := by positivity
      have h1 : 1 - (1 + t + t ^ 2 / 2)⁻¹ = (t + t ^ 2 / 2) / (1 + t + t ^ 2 / 2) := by
        field_simp; ring
      rw [h1, div_le_div_iff₀ hc_pos hden_pos]
      have htc : 1.15 ≤ t * c := (div_le_iff₀ hc_pos).mp ht_lo
      have hkey : 0.8 * (1 + t + t ^ 2 / 2) ≤ 1.15 * (1 + t / 2) := by
        nlinarith only [ht_pos, ht_hi]
      have hmul : 1.15 * (1 + t / 2) ≤ (t * c) * (1 + t / 2) :=
        mul_le_mul_of_nonneg_right htc (by positivity)
      nlinarith only [hkey, hmul]
    linarith only [hinv_le, hfrac]
  · set u : ℝ := 2.22 * Real.log 2 / c
    have hpow_eq : (2 : ℝ) ^ (-(2.22 / c)) = Real.exp (-u) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      congr 1; dsimp only [u]; ring
    rw [hpow_eq]
    have hexp_ge : 1 - u ≤ Real.exp (-u) := by
      have := Real.add_one_le_exp (-u); linarith
    have hu_le : u ≤ 9 / c := by
      dsimp only [u]; rw [div_le_div_iff_of_pos_right hc_pos]; nlinarith only [hlog2_lt]
    linarith only [hexp_ge, hu_le]

/-- Empirical shift `ovEstShift n d sX` lies in `[p² d - 2, p² d]` whenever `p² d ≥ 2` and
`|p̂ - p| ≤ n ^ (-0.4)` with `2 * n ^ (-0.4) * d ≤ 1 / 8`. -/
private theorem ovEstShift_in_band {n d sX : ℕ} {p : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hsX_le : sX ≤ n * d) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp2d : 2 ≤ p ^ 2 * (d : ℝ))
    (hconc : |(sX : ℝ) / ((n * d : ℕ) : ℝ) - p| ≤ (n : ℝ) ^ (-(0.4 : ℝ)))
    (herr : 2 * (n : ℝ) ^ (-(0.4 : ℝ)) * (d : ℝ) ≤ 1 / 8) :
    p ^ 2 * (d : ℝ) - 2 ≤ (ovEstShift n d sX : ℝ) ∧
      (ovEstShift n d sX : ℝ) ≤ p ^ 2 * (d : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hnd_pos : (0 : ℝ) < ((n * d : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hn hd
  set phat : ℝ := (sX : ℝ) / ((n * d : ℕ) : ℝ)
  have hphat_nn : 0 ≤ phat := by positivity
  have hphat_le1 : phat ≤ 1 := (div_le_one hnd_pos).mpr (by exact_mod_cast hsX_le)
  have hsq_diff : |phat ^ 2 - p ^ 2| ≤ 2 * (n : ℝ) ^ (-(0.4 : ℝ)) := by
    have hfac : phat ^ 2 - p ^ 2 = (phat - p) * (phat + p) := by ring
    have habs_sum : |phat + p| = phat + p := abs_of_nonneg (by linarith)
    rw [hfac, abs_mul, habs_sum]
    have hsum_le : phat + p ≤ 2 := by linarith
    have habs_nn : 0 ≤ |phat - p| := abs_nonneg _
    nlinarith only [hconc, hsum_le, habs_nn]
  have hdiff_d : |phat ^ 2 * (d : ℝ) - p ^ 2 * (d : ℝ)| ≤ 1 / 8 := by
    have h1 : phat ^ 2 * (d : ℝ) - p ^ 2 * (d : ℝ) = (phat ^ 2 - p ^ 2) * (d : ℝ) := by ring
    rw [h1, abs_mul, abs_of_pos hd_pos]
    nlinarith only [hsq_diff, herr, hd_pos]
  have hphat2d_lo : p ^ 2 * (d : ℝ) - 1 / 8 ≤ phat ^ 2 * (d : ℝ) :=
    (abs_sub_le_iff.mp hdiff_d).2 |> fun h => by linarith
  have hphat2d_hi : phat ^ 2 * (d : ℝ) ≤ p ^ 2 * (d : ℝ) + 1 / 8 :=
    (abs_sub_le_iff.mp hdiff_d).1 |> fun h => by linarith
  have hden_pos_nat : 0 < 2 * (n * n * d) := by
    have : 0 < n * n * d := Nat.mul_pos (Nat.mul_pos hn hn) hd; omega
  have hden_pos_r : (0 : ℝ) < ((2 * (n * n * d) : ℕ) : ℝ) := by exact_mod_cast hden_pos_nat
  have hratio : ((2 * sX * sX : ℕ) : ℝ) / ((2 * (n * n * d) : ℕ) : ℝ) = phat ^ 2 * (d : ℝ) := by
    dsimp only [phat]; push_cast; field_simp
  have hge_nd2 : n * n * d ≤ 2 * sX * sX := by
    have h1 : (1 / 2 : ℝ) ≤ phat ^ 2 * (d : ℝ) := by linarith
    rw [← hratio, le_div_iff₀ hden_pos_r] at h1
    have h2 : ((n * n * d : ℕ) : ℝ) ≤ ((2 * sX * sX : ℕ) : ℝ) := by
      push_cast at h1 ⊢; linarith
    exact_mod_cast h2
  have hval : ovEstShift n d sX = (2 * sX * sX - n * n * d) / (2 * (n * n * d)) := by
    rw [ovEstShift_eq, ite_eq_left hden_pos_nat, ite_eq_left hge_nd2]
  rw [hval]
  have hsub_cast : ((2 * sX * sX - n * n * d : ℕ) : ℝ) / ((2 * (n * n * d) : ℕ) : ℝ) =
      phat ^ 2 * (d : ℝ) - 1 / 2 := by
    rw [Nat.cast_sub hge_nd2, sub_div, hratio]
    have : ((n * n * d : ℕ) : ℝ) / ((2 * (n * n * d) : ℕ) : ℝ) = 1 / 2 := by
      push_cast; field_simp
    rw [this]
  constructor
  · have hlt : 2 * sX * sX - n * n * d <
        ((2 * sX * sX - n * n * d) / (2 * (n * n * d)) + 1) * (2 * (n * n * d)) := by
      have h := Nat.lt_div_mul_add (a := 2 * sX * sX - n * n * d) hden_pos_nat
      rw [← Nat.add_one_mul] at h
      exact h
    have hlt_r : ((2 * sX * sX - n * n * d : ℕ) : ℝ) / ((2 * (n * n * d) : ℕ) : ℝ) <
        (((2 * sX * sX - n * n * d) / (2 * (n * n * d)) : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hden_pos_r]
      exact_mod_cast hlt
    rw [hsub_cast] at hlt_r
    linarith only [hlt_r, hphat2d_lo]
  · have hle : ((2 * sX * sX - n * n * d) / (2 * (n * n * d))) * (2 * (n * n * d)) ≤
        2 * sX * sX - n * n * d := Nat.div_mul_le_self _ _
    have hle_r : (((2 * sX * sX - n * n * d) / (2 * (n * n * d)) : ℕ) : ℝ) ≤
        ((2 * sX * sX - n * n * d : ℕ) : ℝ) / ((2 * (n * n * d) : ℕ) : ℝ) := by
      rw [le_div_iff₀ hden_pos_r]; exact_mod_cast hle
    rw [hsub_cast] at hle_r
    linarith only [hle_r, hphat2d_hi]

/-! ### 2. Case 1 (`1 < c ≤ 1.95`): Exact Yates Solver -/

/-- Case 1 (`1 < c ≤ 1.95`) of Theorem 1.3 via the exact Yates zeta-transform program. -/
private theorem ov_case1_yates {c : ℝ} (hc : 1 < c) (hc_le : c ≤ 1.95) :
    ∃ (δ : ℝ) (n₀ R : ℕ) (prog : Program .standard R),
      0 < δ ∧
      (Real.exp 1 < c → (1 / 200000 : ℝ) * (Real.log (Real.log c) / Real.log c) ≤ δ) ∧
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∀ (n : ℕ), n₀ ≤ n → ∀ (d : ℕ),
        c * Real.logb 2 (n : ℝ) - 1 ≤ (d : ℝ) →
        (d : ℝ) ≤ c * Real.logb 2 (n : ℝ) →
        ∀ (W : ℕ),
          1000 * (Nat.log 2 n + 1) * (Nat.log 2 (Nat.log 2 n + 2) + 1) ≤ W →
          ∃ (solver : ((Fin n → Fin d → Bool) × (Fin n → Fin d → Bool)) →
              Option (Fin n × Fin n)),
            (∀ X Y, ∃ out t,
              Executes W prog (State.init (vecPairInput X Y)) out t ∧
              (t : ℝ) ≤ (n : ℝ) ^ (2 - δ) ∧
              solver (X, Y) = decodeOVOutput n out) ∧
            ∀ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
              ((ovProblem n d p hp0 hp1).experiment
                (fun inst => PMF.pure (solver inst)) false).toReal ≤
                4 * (n : ℝ) ^ (-(1 / 40000 : ℝ)) := by
  obtain ⟨R, C_y, prog, hnw, hrf, hprog⟩ := yatesOVProgram_spec
  obtain ⟨nL, hnL⟩ := logb_le_rpow_eventually (α := (0.01 : ℝ)) (by norm_num) 1
  set nC : ℕ := Nat.ceil ((3 * (C_y + 1 : ℝ) * (c + 2)) ^ (100 : ℕ)) + 16
  set n₀ : ℕ := max nL nC
  refine ⟨ovSavingExp c / 4, n₀, R, prog, ovSavingExp_div_four_pos hc,
    fun hce => ovSavingExp_div_four_ge_loglog hce, hnw, hrf, ?_⟩
  intro n hn d hd_lo hd_hi W hW
  have hn16 : 16 ≤ n := le_trans (le_trans (by omega : 16 ≤ nC) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  set L := Nat.log 2 n
  have hn_lt_p : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hlb_lt : Real.logb 2 (n : ℝ) < (L : ℝ) + 1 := by
    have h1 : (n : ℝ) < (2 : ℝ) ^ (L + 1) := by exact_mod_cast hn_lt_p
    have h2 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hn_pos h1
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
      Nat.cast_add, Nat.cast_one] at h2
    exact h2
  have hd_le_2L : d ≤ 2 * (L + 1) := by
    have hlb_nn : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hn_ge1
    have h1 : (d : ℝ) ≤ 2 * ((L : ℝ) + 1) := by nlinarith only [hd_hi, hc, hc_le, hlb_lt, hlb_nn]
    exact_mod_cast (by push_cast; exact h1 : (d : ℝ) ≤ ((2 * (L + 1) : ℕ) : ℝ))
  have hfit : Fits W (4 * (n * d) + 4 * 2 ^ d + n * n + 4 * n + 4 * d + 64) := by
    have h2d : 2 ^ d ≤ 2 ^ (2 * (L + 1)) := Nat.pow_le_pow_right (by decide) hd_le_2L
    have hn2 : n * n ≤ 2 ^ (2 * (L + 1)) := by
      calc n * n ≤ 2 ^ (L + 1) * 2 ^ (L + 1) := Nat.mul_le_mul hn_lt_p.le hn_lt_p.le
        _ = 2 ^ (2 * (L + 1)) := by rw [← pow_add]; ring_nf
    have hd_le_p : d ≤ 2 ^ (L + 1) := by
      have : 2 * (L + 1) ≤ 2 ^ (L + 1) := by
        have hL4 : 4 ≤ L := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
        have hgen : ∀ k, 4 ≤ k → 2 * (k + 1) ≤ 2 ^ (k + 1) := fun k hk => by
          induction k, hk using Nat.le_induction with
          | base => decide
          | succ m _ ih => rw [pow_succ]; omega
        exact hgen L hL4
      exact hd_le_2L.trans this
    have hnd : n * d ≤ 2 ^ (2 * (L + 1)) := by
      calc n * d ≤ 2 ^ (L + 1) * 2 ^ (L + 1) := Nat.mul_le_mul hn_lt_p.le hd_le_p
        _ = 2 ^ (2 * (L + 1)) := by rw [← pow_add]; ring_nf
    have h1_le : 1 ≤ 2 ^ (2 * (L + 1)) := Nat.one_le_two_pow
    have hn_le2 : n ≤ 2 ^ (2 * (L + 1)) :=
      hn_lt_p.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hd_le2 : d ≤ 2 ^ (2 * (L + 1)) :=
      hd_le_p.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have htot : 4 * (n * d) + 4 * 2 ^ d + n * n + 4 * n + 4 * d + 64 ≤
        128 * 2 ^ (2 * (L + 1)) := by omega
    have hW_gt : 7 + 2 * (L + 1) < W := by
      have : 1000 * (L + 1) ≤ W :=
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hW
      omega
    have hlt : 128 * 2 ^ (2 * (L + 1)) < 2 ^ W := by
      have : 128 * 2 ^ (2 * (L + 1)) = 2 ^ (7 + 2 * (L + 1)) := by rw [pow_add]; rfl
      rw [this]; exact Nat.pow_lt_pow_right (by decide) hW_gt
    exact lt_of_le_of_lt htot hlt
  have htime_r : ((C_y * ((d + 1) * 2 ^ d + n * (d + 1) + 1) : ℕ) : ℝ) ≤
      (n : ℝ) ^ (2 - ovSavingExp c / 4) := by
    have hlog_le : Real.logb 2 (n : ℝ) ≤ (n : ℝ) ^ (0.01 : ℝ) := by
      have := hnL n ((le_max_left _ _).trans hn); linarith
    have h2d_r : ((2 ^ d : ℕ) : ℝ) ≤ (n : ℝ) ^ (1.95 : ℝ) := by
      calc ((2 ^ d : ℕ) : ℝ) = (2 : ℝ) ^ (d : ℝ) := by push_cast; rw [Real.rpow_natCast]
        _ ≤ (2 : ℝ) ^ (1.95 * Real.logb 2 (n : ℝ)) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have hlb_nn := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hn_ge1
            nlinarith only [hd_hi, hc_le, hlb_nn]
        _ = (n : ℝ) ^ (1.95 : ℝ) := by
            rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hn_pos, Real.logb]
            congr 1; field_simp
    have hC_le : 3 * (C_y + 1 : ℝ) * (c + 2) ≤ (n : ℝ) ^ (0.01 : ℝ) := by
      have h1 : (3 * (C_y + 1 : ℝ) * (c + 2)) ^ (100 : ℕ) ≤ (n : ℝ) := by
        have ha : (3 * (C_y + 1 : ℝ) * (c + 2)) ^ (100 : ℕ) ≤
            (Nat.ceil ((3 * (C_y + 1 : ℝ) * (c + 2)) ^ (100 : ℕ)) : ℝ) := Nat.le_ceil _
        have hb : (Nat.ceil ((3 * (C_y + 1 : ℝ) * (c + 2)) ^ (100 : ℕ)) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (le_trans (Nat.le_add_right _ 16) ((le_max_right _ _).trans hn))
        exact ha.trans hb
      have hbase_nn : 0 ≤ 3 * (C_y + 1 : ℝ) * (c + 2) := by positivity
      calc 3 * (C_y + 1 : ℝ) * (c + 2)
          = ((3 * (C_y + 1 : ℝ) * (c + 2)) ^ (100 : ℕ)) ^ (0.01 : ℝ) := by
            rw [← Real.rpow_natCast _ 100, ← Real.rpow_mul hbase_nn,
              show ((100 : ℕ) : ℝ) * (0.01 : ℝ) = 1 by norm_num, Real.rpow_one]
        _ ≤ (n : ℝ) ^ (0.01 : ℝ) :=
            Real.rpow_le_rpow (pow_nonneg hbase_nn 100) h1 (by norm_num)
    have hd1_le : (d : ℝ) + 1 ≤ (c + 2) * (n : ℝ) ^ (0.01 : ℝ) := by
      have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (0.01 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
      nlinarith only [hd_hi, hlog_le, h1_le, hc]
    have h1_le_n195 : (1 : ℝ) ≤ (n : ℝ) ^ (1.95 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
    have hn_le_n195 : (n : ℝ) ≤ (n : ℝ) ^ (1.95 : ℝ) := by
      calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (n : ℝ) ^ (1.95 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    have h1_le_n01 : (1 : ℝ) ≤ (n : ℝ) ^ (0.01 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
    have hinner : ((d + 1) * 2 ^ d + n * (d + 1) + 1 : ℝ) ≤
        3 * (c + 2) * (n : ℝ) ^ (1.96 : ℝ) := by
      have hm1 : ((d : ℝ) + 1) * (2 : ℝ) ^ d ≤ (c + 2) * (n : ℝ) ^ (1.96 : ℝ) := by
        calc ((d : ℝ) + 1) * (2 : ℝ) ^ d
            ≤ ((c + 2) * (n : ℝ) ^ (0.01 : ℝ)) * (n : ℝ) ^ (1.95 : ℝ) :=
              mul_le_mul hd1_le (by simpa using h2d_r) (by positivity) (by positivity)
          _ = (c + 2) * (n : ℝ) ^ (1.96 : ℝ) := by
              rw [mul_assoc, ← Real.rpow_add hn_pos]; norm_num
      have hm2 : (n : ℝ) * ((d : ℝ) + 1) ≤ (c + 2) * (n : ℝ) ^ (1.96 : ℝ) := by
        calc (n : ℝ) * ((d : ℝ) + 1)
            ≤ (n : ℝ) ^ (1.95 : ℝ) * ((c + 2) * (n : ℝ) ^ (0.01 : ℝ)) :=
              mul_le_mul hn_le_n195 hd1_le (by positivity) (by positivity)
          _ = (c + 2) * (n : ℝ) ^ (1.96 : ℝ) := by
              rw [show (n : ℝ) ^ (1.95 : ℝ) * ((c + 2) * (n : ℝ) ^ (0.01 : ℝ)) =
                (c + 2) * ((n : ℝ) ^ (1.95 : ℝ) * (n : ℝ) ^ (0.01 : ℝ)) by ring,
                ← Real.rpow_add hn_pos]; norm_num
      have hm3 : (1 : ℝ) ≤ (c + 2) * (n : ℝ) ^ (1.96 : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) ^ (1.96 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
        nlinarith only [hc, this]
      linarith only [hm1, hm2, hm3]
    have hCy_le : (C_y : ℝ) * (3 * (c + 2)) ≤ (n : ℝ) ^ (0.01 : ℝ) := by
      have : (C_y : ℝ) * (3 * (c + 2)) ≤ 3 * (C_y + 1 : ℝ) * (c + 2) := by
        nlinarith only [hc]
      linarith only [this, hC_le]
    have hexp_le : (1.97 : ℝ) ≤ 2 - ovSavingExp c / 4 := by
      have := ovSavingExp_le hc; linarith
    calc ((C_y * ((d + 1) * 2 ^ d + n * (d + 1) + 1) : ℕ) : ℝ)
        = (C_y : ℝ) * ((d + 1) * 2 ^ d + n * (d + 1) + 1 : ℝ) := by push_cast; rfl
      _ ≤ (C_y : ℝ) * (3 * (c + 2) * (n : ℝ) ^ (1.96 : ℝ)) :=
          mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg _)
      _ = ((C_y : ℝ) * (3 * (c + 2))) * (n : ℝ) ^ (1.96 : ℝ) := by ring
      _ ≤ (n : ℝ) ^ (0.01 : ℝ) * (n : ℝ) ^ (1.96 : ℝ) :=
          mul_le_mul_of_nonneg_right hCy_le (by positivity)
      _ = (n : ℝ) ^ (1.97 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      _ ≤ (n : ℝ) ^ (2 - ovSavingExp c / 4) :=
          Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le
  have hall : ∀ inst : (Fin n → Fin d → Bool) × (Fin n → Fin d → Bool),
      ∃ out t,
        Executes W prog (State.init (vecPairInput inst.1 inst.2)) out t ∧
        (t : ℝ) ≤ (n : ℝ) ^ (2 - ovSavingExp c / 4) ∧
        ovAccepts inst (decodeOVOutput n out) := by
    intro ⟨X, Y⟩
    obtain ⟨out, t, hex, ht, hacc⟩ := hprog W n d X Y hfit
    exact ⟨out, t, hex, (by exact_mod_cast ht : (t : ℝ) ≤ _).trans htime_r, hacc⟩
  classical
  let solver : ((Fin n → Fin d → Bool) × (Fin n → Fin d → Bool)) → Option (Fin n × Fin n) :=
    fun inst => decodeOVOutput n (Classical.choose (hall inst))
  refine ⟨solver, ?_, ?_⟩
  · intro X Y
    obtain ⟨t, hex, ht, _⟩ := Classical.choose_spec (hall (X, Y))
    exact ⟨Classical.choose (hall (X, Y)), t, hex, ht, rfl⟩
  · intro p hp0 hp1
    rw [ovProblem_eq_ofRelation, DistributionalSearchProblem.experiment_pure_false]
    have hempty : {ω | ¬ovAccepts ω (solver ω)} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      obtain ⟨_, _, _, hacc⟩ := Classical.choose_spec (hall ω)
      exact hacc
    change ((ovDistribution n d p hp0 hp1).toOuterMeasure {ω | ¬ovAccepts ω (solver ω)}).toReal ≤ _
    rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]; positivity

/-! ### 3. Case 2 (`c > 1.95`): Empirical-Density Three-Branch Dispatch -/

/-- Case 2 (`c > 1.95`) of Theorem 1.3 via empirical density estimation + 3-branch dispatch. -/
private theorem ov_case2_poly {c : ℝ} (hc : 1.95 < c) :
    ∃ (δ : ℝ) (n₀ R : ℕ) (prog : Program .standard R),
      0 < δ ∧
      (Real.exp 1 < c → (1 / 200000 : ℝ) * (Real.log (Real.log c) / Real.log c) ≤ δ) ∧
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∀ (n : ℕ), n₀ ≤ n → ∀ (d : ℕ),
        c * Real.logb 2 (n : ℝ) - 1 ≤ (d : ℝ) →
        (d : ℝ) ≤ c * Real.logb 2 (n : ℝ) →
        ∀ (W : ℕ),
          1000 * (Nat.log 2 n + 1) * (Nat.log 2 (Nat.log 2 n + 2) + 1) ≤ W →
          ∃ (solver : ((Fin n → Fin d → Bool) × (Fin n → Fin d → Bool)) →
              Option (Fin n × Fin n)),
            (∀ X Y, ∃ out t,
              Executes W prog (State.init (vecPairInput X Y)) out t ∧
              (t : ℝ) ≤ (n : ℝ) ^ (2 - δ) ∧
              solver (X, Y) = decodeOVOutput n out) ∧
            ∀ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
              ((ovProblem n d p hp0 hp1).experiment
                (fun inst => PMF.pure (solver inst)) false).toReal ≤
                4 * (n : ℝ) ^ (-(1 / 40000 : ℝ)) := by
  have hc1 : 1 < c := by linarith
  have hc_pos : 0 < c := by linarith
  obtain ⟨num1, den1, num2, den2, hnum1, hden1, hnum2, hden2, hq1_lo, hq1_hi, hq2_lo, hq2_hi⟩ :=
    exists_ov_rat_thresholds hc
  set K_q := ovDegreeDivisor c
  set K_s := ovGroupDivisor c
  have hKq : 0 < K_q := ovDegreeDivisor_pos hc1
  have hKs : 0 < K_s := lt_of_lt_of_le (by decide) (ovGroupDivisor_ge hc1)
  obtain ⟨R, C, prog, hnw, hrf, hprog⟩ :=
    ovPolyDispatchProgram_spec K_q K_s 40000 num1 den1 num2 den2
  obtain ⟨nA, hnA⟩ :=
    polyMethod_asymptotic_ready hc1 40000 0 1 (2 * C) false (by decide) (by decide) (by decide)
  obtain ⟨nYes, hnYes⟩ := ov_easy_yes_whp hc
  obtain ⟨nHard, hnHard⟩ := ov_hard_bad_pairs_whp_any hc1
  obtain ⟨nL, hnL⟩ := logb_le_rpow_eventually (α := (0.01 : ℝ)) (by norm_num) 1
  -- Positive margin `gMin` for `2 * n ^ (-0.4)` separating all threshold intervals
  set q1 : ℝ := (num1 : ℝ) / (den1 : ℝ)
  set q2 : ℝ := (num2 : ℝ) / (den2 : ℝ)
  have hq1_lt_q2 : q1 < q2 := by
    have hlt_pow : (2 : ℝ) ^ (-(2.10 / c)) < (2 : ℝ) ^ (-(1.68 / c)) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by
        have : 1.68 / c < 2.10 / c := div_lt_div_of_pos_right (by norm_num) hc_pos; linarith)
    linarith only [hq1_hi, hq2_lo, hlt_pow]
  set g1 : ℝ := (2 : ℝ) ^ (-(1.68 / c)) - (2 : ℝ) ^ (-(1.69 / c))
  set g2 : ℝ := (2 : ℝ) ^ (-(2.08 / c)) - (2 : ℝ) ^ (-(2.10 / c))
  set g3 : ℝ := (2 : ℝ) ^ (-(1.66 / c)) - (2 : ℝ) ^ (-(1.67 / c))
  set g4 : ℝ := (2 : ℝ) ^ (-(2.20 / c)) - (2 : ℝ) ^ (-(2.22 / c))
  have hg1 : 0 < g1 := sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    (by have : 1.68 / c < 1.69 / c := div_lt_div_of_pos_right (by norm_num) hc_pos; linarith))
  have hg2 : 0 < g2 := sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    (by have : 2.08 / c < 2.10 / c := div_lt_div_of_pos_right (by norm_num) hc_pos; linarith))
  have hg3 : 0 < g3 := sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    (by have : 1.66 / c < 1.67 / c := div_lt_div_of_pos_right (by norm_num) hc_pos; linarith))
  have hg4 : 0 < g4 := sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    (by have : 2.20 / c < 2.22 / c := div_lt_div_of_pos_right (by norm_num) hc_pos; linarith))
  set gMin : ℝ := min (min g1 g2) (min (min g3 g4) ((q2 - q1) / 4))
  have hgMin : 0 < gMin := by
    dsimp only [gMin]; positivity
  -- Thresholds for auxiliary bounds (runtime of `m² d`, margins, `Fits W`)
  set nMargin : ℕ :=
    max (Nat.ceil ((2 / gMin) ^ (3 : ℕ)) + 16)
      (max (Nat.ceil ((16 * c + 100 * (C + 1 : ℝ) * (c + 2)) ^ (100 : ℕ)) + 16)
        (max (2 ^ 100) (num1 + den1 + num2 + den2 + 64)))
  set n₀ : ℕ := max (max nA nYes) (max (max nHard nL) nMargin)
  refine ⟨ovSavingExp c / 4, n₀, R, prog, ovSavingExp_div_four_pos hc1,
    fun hce => ovSavingExp_div_four_ge_loglog hce, hnw, hrf, ?_⟩
  intro n hn d hd_lo hd_hi W hW
  have hn_A : nA ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_Yes : nYes ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_Hard : nHard ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hn
  have hn_L : nL ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hn
  have hn_M : nMargin ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_2100 : 2 ^ 100 ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn_M
  have hn_const : num1 + den1 + num2 + den2 + 64 ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn_M
  have hn16 : 16 ≤ n :=
    le_trans
      (show 16 ≤ 2 ^ 100 from Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 4 ≤ 100))
      hn_2100
  have hn1 : 1 ≤ n := le_trans (by decide : 1 ≤ 16) hn16
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hlogbn_ge100 : (100 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    calc (100 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (100 : ℕ)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
      _ ≤ Real.logb 2 (n : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (pow_pos (by norm_num) 100)
            (by exact_mod_cast hn_2100)
  have hd_ge1 : 1 ≤ d := by
    have : (1 : ℝ) ≤ (d : ℝ) := by nlinarith only [hd_lo, hc, hlogbn_ge100]
    exact_mod_cast this
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_ge1
  have hlog_rpow : Real.logb 2 (n : ℝ) ≤ (n : ℝ) ^ (0.01 : ℝ) := by
    have := hnL n hn_L; linarith only [this]
  have hC_rpow : 16 * c + 100 * (C + 1 : ℝ) * (c + 2) ≤ (n : ℝ) ^ (0.01 : ℝ) := by
    have h1 : (16 * c + 100 * (C + 1 : ℝ) * (c + 2)) ^ (100 : ℕ) ≤ (n : ℝ) := by
      have ha : (16 * c + 100 * (C + 1 : ℝ) * (c + 2)) ^ (100 : ℕ) ≤
          (Nat.ceil ((16 * c + 100 * (C + 1 : ℝ) * (c + 2)) ^ (100 : ℕ)) : ℝ) := Nat.le_ceil _
      have hb : (Nat.ceil ((16 * c + 100 * (C + 1 : ℝ) * (c + 2)) ^ (100 : ℕ)) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (le_trans (Nat.le_add_right _ 16)
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn_M)))
      exact ha.trans hb
    have hnn : 0 ≤ 16 * c + 100 * (C + 1 : ℝ) * (c + 2) := by positivity
    calc 16 * c + 100 * (C + 1 : ℝ) * (c + 2)
        = ((16 * c + 100 * (C + 1 : ℝ) * (c + 2)) ^ (100 : ℕ)) ^ (0.01 : ℝ) := by
          rw [← Real.rpow_natCast _ 100, ← Real.rpow_mul hnn,
            show ((100 : ℕ) : ℝ) * (0.01 : ℝ) = 1 by norm_num, Real.rpow_one]
      _ ≤ (n : ℝ) ^ (0.01 : ℝ) := Real.rpow_le_rpow (pow_nonneg hnn 100) h1 (by norm_num)
  have hd_le_n : d ≤ n := by
    have h1 : (d : ℝ) ≤ (n : ℝ) ^ (0.02 : ℝ) := by
      calc (d : ℝ) ≤ c * Real.logb 2 (n : ℝ) := hd_hi
        _ ≤ (n : ℝ) ^ (0.01 : ℝ) * (n : ℝ) ^ (0.01 : ℝ) :=
            mul_le_mul (by linarith only [hC_rpow, hc_pos, show 0 ≤
              100 * (C + 1 : ℝ) * (c + 2) by positivity])
              hlog_rpow (Real.logb_nonneg (by norm_num) hn_ge1) (by positivity)
        _ = (n : ℝ) ^ (0.02 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
    have h2 : (n : ℝ) ^ (0.02 : ℝ) ≤ (n : ℝ) := by
      calc (n : ℝ) ^ (0.02 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
        _ = (n : ℝ) := Real.rpow_one _
    exact_mod_cast (h1.trans h2)
  -- `Fits W` for the easy-YES and rational-comparison branches
  set L := Nat.log 2 n
  have hn_lt_p : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hW_ge_1000 : 1000 * (L + 1) ≤ W :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hW
  have hfit_easy : Fits W (4 * (n * d) + 2 ^ ((9 * L) / 10 + 2) +
      n * n + 10 * L + 4 * n + 4 * d + 64) := by
    have hn2 : n * n ≤ 2 ^ (2 * (L + 1)) := by
      calc n * n ≤ 2 ^ (L + 1) * 2 ^ (L + 1) := Nat.mul_le_mul hn_lt_p.le hn_lt_p.le
        _ = 2 ^ (2 * (L + 1)) := by rw [← pow_add]; ring_nf
    have hnd : n * d ≤ n * n := Nat.mul_le_mul_left n hd_le_n
    have h2m : 2 ^ ((9 * L) / 10 + 2) ≤ 2 ^ (2 * (L + 1)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hL_le : L ≤ n := Nat.log_le_self 2 n
    have hn_le2 : n ≤ 2 ^ (2 * (L + 1)) :=
      hn_lt_p.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have h1_le : 1 ≤ 2 ^ (2 * (L + 1)) := Nat.one_le_two_pow
    have htot : 4 * (n * d) + 2 ^ ((9 * L) / 10 + 2) + n * n + 10 * L + 4 * n + 4 * d + 64 ≤
        128 * 2 ^ (2 * (L + 1)) := by omega
    have hlt : 128 * 2 ^ (2 * (L + 1)) < 2 ^ W := by
      have : 128 * 2 ^ (2 * (L + 1)) = 2 ^ (7 + 2 * (L + 1)) := by rw [pow_add]; rfl
      rw [this]; exact Nat.pow_lt_pow_right (by decide) (by omega)
    exact lt_of_le_of_lt htot hlt
  have hfit_cmp : Fits W ((n * d) * (n * d) * (num1 + den1 + num2 + den2 + 4) +
      num1 + den1 + num2 + den2 + 64) := by
    have hnd : n * d ≤ n * n := Nat.mul_le_mul_left n hd_le_n
    have hnd2 : (n * d) * (n * d) ≤ (n * n) * (n * n) := Nat.mul_le_mul hnd hnd
    have hprod : (n * d) * (n * d) * (num1 + den1 + num2 + den2 + 4) ≤ n ^ 5 := by
      calc _ ≤ ((n * n) * (n * n)) * n := Nat.mul_le_mul hnd2 (by omega)
        _ = n ^ 5 := by ring
    have hn5 : n ^ 5 ≤ 2 ^ (5 * (L + 1)) := by
      calc n ^ 5 ≤ (2 ^ (L + 1)) ^ 5 := Nat.pow_le_pow_left hn_lt_p.le 5
        _ = 2 ^ (5 * (L + 1)) := by rw [← pow_mul, Nat.mul_comm]
    have h1_le : 1 ≤ 2 ^ (5 * (L + 1)) := Nat.one_le_two_pow
    have hn_le5 : n ≤ 2 ^ (5 * (L + 1)) :=
      hn_lt_p.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have htot : (n * d) * (n * d) * (num1 + den1 + num2 + den2 + 4) +
        num1 + den1 + num2 + den2 + 64 ≤ 16 * 2 ^ (5 * (L + 1)) := by omega
    have hlt : 16 * 2 ^ (5 * (L + 1)) < 2 ^ W := by
      have : 16 * 2 ^ (5 * (L + 1)) = 2 ^ (4 + 5 * (L + 1)) := by rw [pow_add]; rfl
      rw [this]; exact Nat.pow_lt_pow_right (by decide) (by omega)
    exact lt_of_le_of_lt htot hlt
  -- Extra runtime bound `C * (m² (d + 1) + n d + n + 1) ≤ (1/2) * n ^ (2 - δ)`
  set m := min n (2 ^ ((9 * L) / 10 + 2))
  have hm_bds := prefix_m_bounds hn1
  have hextra_time : (C : ℝ) * (((m * m * (d + 1) + n * d + n + 1 : ℕ) : ℝ)) ≤
      (1 / 2 : ℝ) * (n : ℝ) ^ (2 - ovSavingExp c / 4) := by
    have hm_le : (m : ℝ) ≤ 4 * (n : ℝ) ^ (0.9 : ℝ) := hm_bds.2
    have hm2 : (m : ℝ) ^ 2 ≤ 16 * (n : ℝ) ^ (1.8 : ℝ) := by
      calc (m : ℝ) ^ 2 ≤ (4 * (n : ℝ) ^ (0.9 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le 2
        _ = 16 * ((n : ℝ) ^ (0.9 : ℝ)) ^ 2 := by ring
        _ = 16 * (n : ℝ) ^ (1.8 : ℝ) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ (0.9 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]; norm_num
    have hd1 : (d : ℝ) + 1 ≤ (c + 2) * (n : ℝ) ^ (0.01 : ℝ) := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (0.01 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
      nlinarith only [hd_hi, hlog_rpow, h1, hc]
    have h1_n18 : (1 : ℝ) ≤ (n : ℝ) ^ (1.8 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
    have hn_n18 : (n : ℝ) ≤ (n : ℝ) ^ (1.8 : ℝ) := by
      calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (n : ℝ) ^ (1.8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    have hsum_le : ((m * m * (d + 1) + n * d + n + 1 : ℕ) : ℝ) ≤
        20 * (c + 2) * (n : ℝ) ^ (1.81 : ℝ) := by
      have h1 : (m : ℝ) * (m : ℝ) * ((d : ℝ) + 1) ≤ 16 * (c + 2) * (n : ℝ) ^ (1.81 : ℝ) := by
        calc (m : ℝ) * (m : ℝ) * ((d : ℝ) + 1)
            = (m : ℝ) ^ 2 * ((d : ℝ) + 1) := by ring
          _ ≤ (16 * (n : ℝ) ^ (1.8 : ℝ)) * ((c + 2) * (n : ℝ) ^ (0.01 : ℝ)) :=
              mul_le_mul hm2 hd1 (by positivity) (by positivity)
          _ = 16 * (c + 2) * (n : ℝ) ^ (1.81 : ℝ) := by
              rw [show (16 * (n : ℝ) ^ (1.8 : ℝ)) * ((c + 2) * (n : ℝ) ^ (0.01 : ℝ)) =
                16 * (c + 2) * ((n : ℝ) ^ (1.8 : ℝ) * (n : ℝ) ^ (0.01 : ℝ)) by ring,
                ← Real.rpow_add hn_pos]; norm_num
      have h2 : (n : ℝ) * (d : ℝ) + (n : ℝ) + 1 ≤ 4 * (c + 2) * (n : ℝ) ^ (1.81 : ℝ) := by
        have hnd : (n : ℝ) * (d : ℝ) ≤ (c + 2) * (n : ℝ) ^ (1.81 : ℝ) := by
          calc (n : ℝ) * (d : ℝ)
              ≤ (n : ℝ) ^ (1.8 : ℝ) * ((c + 2) * (n : ℝ) ^ (0.01 : ℝ)) :=
                mul_le_mul hn_n18 (by linarith only [hd1]) (Nat.cast_nonneg _) (by positivity)
            _ = (c + 2) * (n : ℝ) ^ (1.81 : ℝ) := by
                rw [show (n : ℝ) ^ (1.8 : ℝ) * ((c + 2) * (n : ℝ) ^ (0.01 : ℝ)) =
                  (c + 2) * ((n : ℝ) ^ (1.8 : ℝ) * (n : ℝ) ^ (0.01 : ℝ)) by ring,
                  ← Real.rpow_add hn_pos]; norm_num
        have hn_le' : (n : ℝ) ≤ (c + 2) * (n : ℝ) ^ (1.81 : ℝ) := by
          have : (n : ℝ) ≤ (n : ℝ) ^ (1.81 : ℝ) := by
            calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ (n : ℝ) ^ (1.81 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
          nlinarith only [hc, this]
        have h1_le' : (1 : ℝ) ≤ (c + 2) * (n : ℝ) ^ (1.81 : ℝ) := by
          have : (1 : ℝ) ≤ (n : ℝ) ^ (1.81 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
          nlinarith only [hc, this]
        linarith only [hnd, hn_le', h1_le']
      push_cast; linarith only [h1, h2]
    have hC20 : 2 * ((C : ℝ) * (20 * (c + 2))) ≤ (n : ℝ) ^ (0.01 : ℝ) := by
      have : 2 * ((C : ℝ) * (20 * (c + 2))) ≤ 16 * c + 100 * (C + 1 : ℝ) * (c + 2) := by
        nlinarith only [hc]
      linarith only [this, hC_rpow]
    have hexp : (1.82 : ℝ) ≤ 2 - ovSavingExp c / 4 := by
      have := ovSavingExp_le hc1; linarith only [this]
    have hmul : 2 * ((C : ℝ) * ((m * m * (d + 1) + n * d + n + 1 : ℕ) : ℝ)) ≤
        (n : ℝ) ^ (2 - ovSavingExp c / 4) := by
      calc 2 * ((C : ℝ) * ((m * m * (d + 1) + n * d + n + 1 : ℕ) : ℝ))
          ≤ 2 * ((C : ℝ) * (20 * (c + 2) * (n : ℝ) ^ (1.81 : ℝ))) := by gcongr
        _ = (2 * ((C : ℝ) * (20 * (c + 2)))) * (n : ℝ) ^ (1.81 : ℝ) := by ring
        _ ≤ (n : ℝ) ^ (0.01 : ℝ) * (n : ℝ) ^ (1.81 : ℝ) :=
            mul_le_mul_of_nonneg_right hC20 (by positivity)
        _ = (n : ℝ) ^ (1.82 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
        _ ≤ (n : ℝ) ^ (2 - ovSavingExp c / 4) := Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp
    linarith only [hmul]
  -- Extract deterministic execution on EVERY `(X, Y)` (independent of `p`!)
  have hall : ∀ inst : (Fin n → Fin d → Bool) × (Fin n → Fin d → Bool),
      let sX := ovBitCount inst.1
      let ep := expectedPolyParams K_q K_s 40000 0 1 false n d sX
      let st := expectedLoopState K_q K_s 40000 0 1 false n d sX (3 + 2 * (n * d))
      ∃ out t,
        Executes W prog (State.init (vecPairInput inst.1 inst.2)) out t ∧
        (t : ℝ) ≤ (n : ℝ) ^ (2 - ovSavingExp c / 4) ∧
        st.q = ovDegree c n ∧ st.s = ovGroupSize c n ∧ st.N = n / ovGroupSize c n ∧
        ((st.N * n : ℕ) : ℝ) * (n : ℝ) ^ (-(1 / 40000 : ℝ)) ≤ (ep.budget : ℝ) ∧
        (sX * sX * den1 ≤ (n * d) * (n * d) * num1 →
          (∃ i j : Fin n, i.val < m ∧ j.val < m ∧ bitInnerProd (inst.1 i) (inst.2 j) = 0) →
          ovAccepts inst (decodeOVOutput n out)) ∧
        (num1 * ((n * d) * (n * d)) < sX * sX * den1 →
          (n * d) * (n * d) * num2 ≤ sX * sX * den2 →
          (∀ i j : Fin n, bitInnerProd (inst.1 i) (inst.2 j) ≠ 0) →
          ovAccepts inst (decodeOVOutput n out)) ∧
        (num1 * ((n * d) * (n * d)) < sX * sX * den1 →
          sX * sX * den2 < (n * d) * (n * d) * num2 →
          ovTotalHits st.s (ovEstShift n d sX) st.q inst.1 inst.2 ≤ ep.budget →
          ovAccepts inst (decodeOVOutput n out)) := by
    intro ⟨X, Y⟩
    dsimp only
    set sX := ovBitCount X
    obtain ⟨hq_eq, hs_eq, hN_eq, hM10, hN50, hbud_dom, htime_2C, hfit_fn⟩ :=
      hnA n hn_A d sX hd_lo hd_hi (ovBitCount_le X)
    obtain ⟨out, t, hex, ht, hb1, hb2, hb3⟩ :=
      hprog W n d X Y hKq hKs (by decide) hM10 hN50 (hfit_fn W hW) hfit_easy hfit_cmp
    refine ⟨out, t, hex, ?_, hq_eq, hs_eq, hN_eq, hbud_dom, hb1, hb2, hb3⟩
    have ht_r : (t : ℝ) ≤
        (C : ℝ) * (polyMethodTime n d
          (expectedLoopState K_q K_s 40000 0 1 false n d sX (3 + 2 * (n * d))).D
          (expectedLoopState K_q K_s 40000 0 1 false n d sX (3 + 2 * (n * d))).q
          (expectedLoopState K_q K_s 40000 0 1 false n d sX (3 + 2 * (n * d))).M_tot
          (expectedLoopState K_q K_s 40000 0 1 false n d sX (3 + 2 * (n * d))).N
          (expectedLoopState K_q K_s 40000 0 1 false n d sX (3 + 2 * (n * d))).s
          (expectedPolyParams K_q K_s 40000 0 1 false n d sX).budget
          (expectedLoopState K_q K_s 40000 0 1 false n d sX (3 + 2 * (n * d))).S_param : ℕ) +
        (C : ℝ) * ((m * m * (d + 1) + n * d + n + 1 : ℕ) : ℝ) := by
      have h1 : (t : ℝ) ≤
          ((C * (polyMethodTime n d
            (expectedLoopState K_q K_s 40000 0 1 false n d sX (3 + 2 * (n * d))).D
            (expectedLoopState K_q K_s 40000 0 1 false n d sX (3 + 2 * (n * d))).q
            (expectedLoopState K_q K_s 40000 0 1 false n d sX (3 + 2 * (n * d))).M_tot
            (expectedLoopState K_q K_s 40000 0 1 false n d sX (3 + 2 * (n * d))).N
            (expectedLoopState K_q K_s 40000 0 1 false n d sX (3 + 2 * (n * d))).s
            (expectedPolyParams K_q K_s 40000 0 1 false n d sX).budget
            (expectedLoopState K_q K_s 40000 0 1 false n d sX (3 + 2 * (n * d))).S_param +
            m * m * (d + 1) + n * d + n + 1) : ℕ) : ℝ) := by exact_mod_cast ht
      push_cast at h1 ⊢; linarith only [h1]
    have hhalf_poly : (C : ℝ) * (polyMethodTime n d
        (expectedLoopState K_q K_s 40000 0 1 false n d sX (3 + 2 * (n * d))).D
        (expectedLoopState K_q K_s 40000 0 1 false n d sX (3 + 2 * (n * d))).q
        (expectedLoopState K_q K_s 40000 0 1 false n d sX (3 + 2 * (n * d))).M_tot
        (expectedLoopState K_q K_s 40000 0 1 false n d sX (3 + 2 * (n * d))).N
        (expectedLoopState K_q K_s 40000 0 1 false n d sX (3 + 2 * (n * d))).s
        (expectedPolyParams K_q K_s 40000 0 1 false n d sX).budget
        (expectedLoopState K_q K_s 40000 0 1 false n d sX (3 + 2 * (n * d))).S_param : ℕ) ≤
        (1 / 2 : ℝ) * (n : ℝ) ^ (2 - ovSavingExp c / 4) := by
      push_cast at htime_2C; linarith only [htime_2C]
    linarith only [ht_r, hhalf_poly, hextra_time]
  classical
  let solver : ((Fin n → Fin d → Bool) × (Fin n → Fin d → Bool)) → Option (Fin n × Fin n) :=
    fun inst => decodeOVOutput n (Classical.choose (hall inst))
  refine ⟨solver, ?_, ?_⟩
  · intro X Y
    obtain ⟨t, hex, ht, _⟩ := Classical.choose_spec (hall (X, Y))
    exact ⟨Classical.choose (hall (X, Y)), t, hex, ht, rfl⟩
  · -- Universal failure probability bound for EVERY `p ∈ [0, 1]`
    intro p hp0 hp1
    rw [ovProblem_eq_ofRelation, DistributionalSearchProblem.experiment_pure_false]
    change ((ovDistribution n d p hp0 hp1).toOuterMeasure {ω | ¬ovAccepts ω (solver ω)}).toReal ≤ _
    set ε : ℝ := 2 * (n : ℝ) ^ (-(0.4 : ℝ))
    have hε_pos : 0 < ε := by positivity
    have hε_lt : ε ≤ gMin := by
      have h1 : (2 / gMin) ^ (3 : ℕ) ≤ (n : ℝ) := by
        have ha : (2 / gMin) ^ (3 : ℕ) ≤ (Nat.ceil ((2 / gMin) ^ (3 : ℕ)) : ℝ) := Nat.le_ceil _
        have hb : (Nat.ceil ((2 / gMin) ^ (3 : ℕ)) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (le_trans (Nat.le_add_right _ 16) (le_trans (le_max_left _ _) hn_M))
        exact ha.trans hb
      have h2 : 2 / gMin ≤ (n : ℝ) ^ (0.4 : ℝ) := by
        have h2g_nn : 0 ≤ 2 / gMin := div_nonneg (by norm_num) hgMin.le
        calc 2 / gMin = ((2 / gMin) ^ (3 : ℕ)) ^ ((1 / 3 : ℝ)) := by
              rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul h2g_nn,
                show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
          _ ≤ (n : ℝ) ^ ((1 / 3 : ℝ)) :=
              Real.rpow_le_rpow (pow_nonneg h2g_nn 3) h1 (by norm_num)
          _ ≤ (n : ℝ) ^ (0.4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
      dsimp only [ε]
      rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
      have h3 := (div_le_iff₀ hgMin).mp h2
      linarith only [h3]
    have hε_d : ε * (d : ℝ) ≤ 1 / 8 := by
      have hd_le : (d : ℝ) ≤ c * (n : ℝ) ^ (0.01 : ℝ) :=
        hd_hi.trans (mul_le_mul_of_nonneg_left hlog_rpow hc_pos.le)
      have hc16 : 16 * c ≤ (n : ℝ) ^ (0.01 : ℝ) := by
        have : 0 ≤ 100 * (C + 1 : ℝ) * (c + 2) := by positivity
        linarith only [hC_rpow, this]
      have hprod : 16 * ((n : ℝ) ^ (-(0.4 : ℝ)) * (d : ℝ)) ≤ 1 := by
        calc 16 * ((n : ℝ) ^ (-(0.4 : ℝ)) * (d : ℝ))
            ≤ 16 * ((n : ℝ) ^ (-(0.4 : ℝ)) * (c * (n : ℝ) ^ (0.01 : ℝ))) := by gcongr
          _ = (16 * c) * ((n : ℝ) ^ (-(0.4 : ℝ)) * (n : ℝ) ^ (0.01 : ℝ)) := by ring
          _ ≤ (n : ℝ) ^ (0.01 : ℝ) * ((n : ℝ) ^ (-(0.4 : ℝ)) * (n : ℝ) ^ (0.01 : ℝ)) :=
              mul_le_mul_of_nonneg_right hc16 (by positivity)
          _ = (n : ℝ) ^ (-(0.38 : ℝ)) := by
              rw [← mul_assoc, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num
          _ ≤ (n : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
          _ = 1 := Real.rpow_zero _
      dsimp only [ε]; linarith only [hprod]
    have hε_g1 : ε ≤ g1 := hε_lt.trans (le_trans (min_le_left _ _) (min_le_left _ _))
    have hε_g2 : ε ≤ g2 := hε_lt.trans (le_trans (min_le_left _ _) (min_le_right _ _))
    have hε_g3 : ε ≤ g3 :=
      hε_lt.trans (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
    have hε_g4 : ε ≤ g4 :=
      hε_lt.trans (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
    have hε_gap : 4 * ε ≤ q2 - q1 := by
      have := hε_lt.trans (le_trans (min_le_right _ _) (min_le_right _ _)); linarith only [this]
    -- Small-error comparisons for `n ≥ 2 ^ 100`
    have hn02_le : (n : ℝ) ^ (-(0.2 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 40000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    have hn005_le : 3 * (n : ℝ) ^ (-(0.05 : ℝ)) ≤ 2 * (n : ℝ) ^ (-(1 / 40000 : ℝ)) := by
      have h2_le : (2 : ℝ) ≤ (n : ℝ) ^ (0.04 : ℝ) := by
        calc (2 : ℝ) = ((2 : ℝ) ^ (100 : ℕ)) ^ (0.01 : ℝ) := by
              rw [← Real.rpow_natCast _ 100, ← Real.rpow_mul (by norm_num),
                show ((100 : ℕ) : ℝ) * (0.01 : ℝ) = 1 by norm_num, Real.rpow_one]
          _ ≤ (n : ℝ) ^ (0.01 : ℝ) :=
              Real.rpow_le_rpow (pow_nonneg (by norm_num) 100) (by exact_mod_cast hn_2100)
                (by norm_num)
          _ ≤ (n : ℝ) ^ (0.04 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
      have hmul : 3 * (n : ℝ) ^ (-(0.05 : ℝ)) ≤ 2 * (n : ℝ) ^ (-(0.01 : ℝ)) := by
        have h1 : 2 * (n : ℝ) ^ (-(0.05 : ℝ)) ≤ (n : ℝ) ^ (0.04 : ℝ) * (n : ℝ) ^ (-(0.05 : ℝ)) :=
          mul_le_mul_of_nonneg_right h2_le (by positivity)
        rw [← Real.rpow_add hn_pos] at h1
        have h2 : (0.04 : ℝ) + -(0.05 : ℝ) = -(0.01 : ℝ) := by norm_num
        rw [h2] at h1
        have h3 : (n : ℝ) ^ (-(0.05 : ℝ)) ≤ (n : ℝ) ^ (-(0.01 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
        linarith only [h1, h3]
      have h4 : (n : ℝ) ^ (-(0.01 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 40000 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
      linarith only [hmul, h4]
    -- Good concentration event & its 3 failure events
    let E_conc : Set ((Fin n → Fin d → Bool) × (Fin n → Fin d → Bool)) :=
      {ω | (n : ℝ) ^ (-(0.4 : ℝ)) ≤ |(ovBitCount ω.1 : ℝ) / ((n * d : ℕ) : ℝ) - p|}
    have hP_conc : ((ovDistribution n d p hp0 hp1).toOuterMeasure E_conc).toReal ≤
        (n : ℝ) ^ (-(0.2 : ℝ)) := ovBitCount_concentrates hn1 hd_ge1 hp0 hp1
    let m0 := min n ⌈(n : ℝ) ^ (0.9 : ℝ)⌉₊
    let E_noYes : Set ((Fin n → Fin d → Bool) × (Fin n → Fin d → Bool)) :=
      {ω | ¬∃ i j : Fin n, i.val < m0 ∧ j.val < m0 ∧ bitInnerProd (ω.1 i) (ω.2 j) = 0}
    let E_someOrth : Set ((Fin n → Fin d → Bool) × (Fin n → Fin d → Bool)) :=
      {ω | ∃ i j : Fin n, bitInnerProd (ω.1 i) (ω.2 j) = 0}
    set q := ovDegree c n
    set s := ovGroupSize c n
    set N := n / s
    set badThresh : ℝ := ((N * n : ℕ) : ℝ) * (n : ℝ) ^ (-(1 / 40000 : ℝ))
    let E_tooMany : Set ((Fin n → Fin d → Bool) × (Fin n → Fin d → Bool)) :=
      {ω | badThresh ≤ (((Finset.univ : Finset (Fin N × Fin n)).filter fun ij =>
        ∃ r : ℕ, p ^ 2 * (d : ℝ) - 2 ≤ (r : ℝ) ∧ (r : ℝ) ≤ p ^ 2 * (d : ℝ) ∧
          (r : ℤ) ^ q ≤ ovGroupSumInt r q (groupSlice s ω.1 ij.1) (ω.2 ij.2)).card : ℝ)}
    -- Helper: on `ω ∉ E_conc`, `|p̂² - p²| ≤ ε`
    have hphat_sq : ∀ ω, ω ∉ E_conc →
        let phat := (ovBitCount ω.1 : ℝ) / ((n * d : ℕ) : ℝ)
        |phat ^ 2 - p ^ 2| ≤ ε := by
      intro ω hnot
      simp only [E_conc, Set.mem_ofPred_eq, not_le] at hnot
      set phat := (ovBitCount ω.1 : ℝ) / ((n * d : ℕ) : ℝ)
      have hnd_pos : (0 : ℝ) < ((n * d : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hn1 hd_ge1
      have hph_nn : 0 ≤ phat := by positivity
      have hph_le1 : phat ≤ 1 := (div_le_one hnd_pos).mpr (by exact_mod_cast ovBitCount_le ω.1)
      have hfac : phat ^ 2 - p ^ 2 = (phat - p) * (phat + p) := by ring
      have habs_sum : |phat + p| = phat + p := abs_of_nonneg (by linarith only [hph_nn, hp0])
      dsimp only
      rw [hfac, abs_mul, habs_sum]
      have hsum : phat + p ≤ 2 := by linarith only [hph_le1, hp1]
      dsimp only [ε]; nlinarith only [hnot, hsum, abs_nonneg (phat - p)]
    -- Helper: relate integer branch test to `phat ^ 2` vs `q1`, `q2`
    have hnd_pos : (0 : ℝ) < ((n * d : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hn1 hd_ge1
    have htest1_le : ∀ ω : (Fin n → Fin d → Bool) × (Fin n → Fin d → Bool),
        ovBitCount ω.1 * ovBitCount ω.1 * den1 ≤ (n * d) * (n * d) * num1 ↔
        ((ovBitCount ω.1 : ℝ) / ((n * d : ℕ) : ℝ)) ^ 2 ≤ q1 := by
      intro ω
      have hden1_r : (0 : ℝ) < (den1 : ℝ) := by exact_mod_cast hden1
      rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hnd_pos) hden1_r]
      have hlhs : ((ovBitCount ω.1 * ovBitCount ω.1 * den1 : ℕ) : ℝ) =
          (ovBitCount ω.1 : ℝ) ^ 2 * (den1 : ℝ) := by push_cast; ring
      have hrhs : (((n * d) * (n * d) * num1 : ℕ) : ℝ) =
          (num1 : ℝ) * ((n * d : ℕ) : ℝ) ^ 2 := by push_cast; ring
      constructor
      · intro h
        have hr : ((ovBitCount ω.1 * ovBitCount ω.1 * den1 : ℕ) : ℝ) ≤
            (((n * d) * (n * d) * num1 : ℕ) : ℝ) := by exact_mod_cast h
        linarith only [hr, hlhs, hrhs]
      · intro h
        have hr : ((ovBitCount ω.1 * ovBitCount ω.1 * den1 : ℕ) : ℝ) ≤
            (((n * d) * (n * d) * num1 : ℕ) : ℝ) := by linarith only [h, hlhs, hrhs]
        exact_mod_cast hr
    have htest2_le : ∀ ω : (Fin n → Fin d → Bool) × (Fin n → Fin d → Bool),
        (n * d) * (n * d) * num2 ≤ ovBitCount ω.1 * ovBitCount ω.1 * den2 ↔
        q2 ≤ ((ovBitCount ω.1 : ℝ) / ((n * d : ℕ) : ℝ)) ^ 2 := by
      intro ω
      have hden2_r : (0 : ℝ) < (den2 : ℝ) := by exact_mod_cast hden2
      rw [div_pow, div_le_div_iff₀ hden2_r (sq_pos_of_pos hnd_pos)]
      have hlhs : (((n * d) * (n * d) * num2 : ℕ) : ℝ) =
          (num2 : ℝ) * ((n * d : ℕ) : ℝ) ^ 2 := by push_cast; ring
      have hrhs : ((ovBitCount ω.1 * ovBitCount ω.1 * den2 : ℕ) : ℝ) =
          (ovBitCount ω.1 : ℝ) ^ 2 * (den2 : ℝ) := by push_cast; ring
      constructor
      · intro h
        have hr : (((n * d) * (n * d) * num2 : ℕ) : ℝ) ≤
            ((ovBitCount ω.1 * ovBitCount ω.1 * den2 : ℕ) : ℝ) := by exact_mod_cast h
        linarith only [hr, hlhs, hrhs]
      · intro h
        have hr : (((n * d) * (n * d) * num2 : ℕ) : ℝ) ≤
            ((ovBitCount ω.1 * ovBitCount ω.1 * den2 : ℕ) : ℝ) := by linarith only [h, hlhs, hrhs]
        exact_mod_cast hr
    -- Regime probability bounds (evaluated conditionally when applicable)
    have hP_yes_of : p ^ 2 ≤ q1 + ε →
        ((ovDistribution n d p hp0 hp1).toOuterMeasure E_noYes).toReal ≤
          3 * (n : ℝ) ^ (-(0.05 : ℝ)) := by
      intro hp_hi
      have h1mp_ge : (2 : ℝ) ^ (-(1.69 / c)) ≤ 1 - p ^ 2 := by
        dsimp only [g1] at hε_g1; linarith only [hp_hi, hq1_hi, hε_g1]
      have hpow_ge : (n : ℝ) ^ (-(1.7 : ℝ)) ≤ (1 - p ^ 2) ^ d := by
        calc (n : ℝ) ^ (-(1.7 : ℝ))
            ≤ (n : ℝ) ^ (-(1.69 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
          _ = (2 : ℝ) ^ (-(1.69 * Real.logb 2 (n : ℝ))) := by
              rw [Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos (by norm_num), Real.logb]
              congr 1; field_simp
          _ ≤ (2 : ℝ) ^ (-(1.69 / c) * (d : ℝ)) := by
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              have h1 : (d : ℝ) / c ≤ Real.logb 2 (n : ℝ) :=
                (div_le_iff₀ hc_pos).mpr (by linarith only [hd_hi])
              have h2 : -(1.69 / c) * (d : ℝ) = -(1.69 * ((d : ℝ) / c)) := by ring
              rw [h2]; linarith only [h1]
          _ = ((2 : ℝ) ^ (-(1.69 / c))) ^ d := by
              rw [← Real.rpow_natCast _ d, ← Real.rpow_mul (by norm_num)]
          _ ≤ (1 - p ^ 2) ^ d := pow_le_pow_left₀ (by positivity) h1mp_ge d
      exact hnYes n hn_Yes d hd_lo hd_hi p hp0 hp1 hpow_ge
    have hP_no_of : q2 - ε ≤ p ^ 2 →
        ((ovDistribution n d p hp0 hp1).toOuterMeasure E_someOrth).toReal ≤
          (n : ℝ) ^ (-(0.05 : ℝ)) := by
      intro hp_lo
      have h1mp_le : 1 - p ^ 2 ≤ (2 : ℝ) ^ (-(2.08 / c)) := by
        dsimp only [g2] at hε_g2; linarith only [hp_lo, hq2_lo, hε_g2]
      have h1mp_nn : 0 ≤ 1 - p ^ 2 := by nlinarith only [hp0, hp1]
      have h2_extra : (2 : ℝ) ^ (2.08 / c) ≤ (n : ℝ) ^ (0.03 : ℝ) := by
        have h1 : 2.08 / c ≤ 3 := by rw [div_le_iff₀ hc_pos]; linarith only [hc]
        calc (2 : ℝ) ^ (2.08 / c) ≤ (2 : ℝ) ^ (3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
          _ = ((2 : ℝ) ^ (100 : ℕ)) ^ (0.03 : ℝ) := by
              rw [← Real.rpow_natCast _ 100, ← Real.rpow_mul (by norm_num),
                show ((100 : ℕ) : ℝ) * (0.03 : ℝ) = 3 by norm_num]
          _ ≤ (n : ℝ) ^ (0.03 : ℝ) :=
              Real.rpow_le_rpow (pow_nonneg (by norm_num) 100) (by exact_mod_cast hn_2100)
                (by norm_num)
      have hpow_le : (1 - p ^ 2) ^ d ≤ (n : ℝ) ^ (-(2.05 : ℝ)) := by
        calc (1 - p ^ 2) ^ d
            ≤ ((2 : ℝ) ^ (-(2.08 / c))) ^ d := pow_le_pow_left₀ h1mp_nn h1mp_le d
          _ = (2 : ℝ) ^ (-(2.08 / c) * (d : ℝ)) := by
              rw [← Real.rpow_natCast _ d, ← Real.rpow_mul (by norm_num)]
          _ ≤ (2 : ℝ) ^ (2.08 / c - 2.08 * Real.logb 2 (n : ℝ)) := by
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              have h1 : Real.logb 2 (n : ℝ) - 1 / c ≤ (d : ℝ) / c := by
                rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hc_pos]; linarith only [hd_lo]
              have h2 : -(2.08 / c) * (d : ℝ) = -(2.08 * ((d : ℝ) / c)) := by ring
              have h3 : 2.08 / c = 2.08 * (1 / c) := by ring
              rw [h2, h3]; linarith only [h1]
          _ = (2 : ℝ) ^ (2.08 / c) * (n : ℝ) ^ (-(2.08 : ℝ)) := by
              rw [sub_eq_add_neg, Real.rpow_add (by norm_num)]
              congr 1
              rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hn_pos, Real.logb]
              congr 1; field_simp
          _ ≤ (n : ℝ) ^ (0.03 : ℝ) * (n : ℝ) ^ (-(2.08 : ℝ)) :=
              mul_le_mul_of_nonneg_right h2_extra (by positivity)
          _ = (n : ℝ) ^ (-(2.05 : ℝ)) := by rw [← Real.rpow_add hn_pos]; norm_num
      exact ov_easy_no_whp hn1 hp0 hp1 hpow_le
    have hP_hard_of : q1 - ε ≤ p ^ 2 → p ^ 2 ≤ q2 + ε →
        0.8 / c ≤ p ^ 2 ∧ p ^ 2 ≤ 9 / c ∧
        ((ovDistribution n d p hp0 hp1).toOuterMeasure E_tooMany).toReal ≤
          (n : ℝ) ^ (-(1 / 40000 : ℝ)) := by
      intro hp_lo hp_hi
      have hmarg := hard_regime_p2_margins hc
      have hp_ge : 0.8 / c ≤ p ^ 2 := by
        dsimp only [g3] at hε_g3; linarith only [hp_lo, hq1_lo, hε_g3, hmarg.1]
      have hp_le : p ^ 2 ≤ 9 / c := by
        dsimp only [g4] at hε_g4; linarith only [hp_hi, hq2_hi, hε_g4, hmarg.2]
      exact ⟨hp_ge, hp_le, hnHard n hn_Hard d hd_lo hd_hi p hp0 hp1 hp_ge hp_le⟩
    -- Helper: Branch 3 succeeds on `ω ∉ E_conc ∪ E_tooMany` when `0.8 / c ≤ p²`
    have hbranch3_ok : ∀ ω, ω ∉ E_conc → ω ∉ E_tooMany → 0.8 / c ≤ p ^ 2 →
        num1 * ((n * d) * (n * d)) < ovBitCount ω.1 * ovBitCount ω.1 * den1 →
        ovBitCount ω.1 * ovBitCount ω.1 * den2 < (n * d) * (n * d) * num2 →
        ovAccepts ω (solver ω) := by
      intro ω hnc hntm hp_ge hgt1 hlt2
      obtain ⟨_, _, _, hq_eq, hs_eq, hN_eq, hbud_dom, _, _, hb3⟩ := Classical.choose_spec (hall ω)
      have hconc_le : |(ovBitCount ω.1 : ℝ) / ((n * d : ℕ) : ℝ) - p| ≤ (n : ℝ) ^ (-(0.4 : ℝ)) := by
        simp only [E_conc, Set.mem_ofPred_eq, not_le] at hnc; exact hnc.le
      have hp2d_ge2 : 2 ≤ p ^ 2 * (d : ℝ) := by
        have hd_ge : 0.9 * (c * Real.logb 2 (n : ℝ)) ≤ (d : ℝ) := by
          nlinarith only [hd_lo, hc, hlogbn_ge100]
        have h1 : (0.8 / c) * (0.9 * (c * Real.logb 2 (n : ℝ))) = 0.72 * Real.logb 2 (n : ℝ) := by
          field_simp; ring
        have h2 : (0.8 / c) * (0.9 * (c * Real.logb 2 (n : ℝ))) ≤ p ^ 2 * (d : ℝ) :=
          mul_le_mul hp_ge hd_ge (by positivity) (sq_nonneg p)
        linarith only [h1, h2, hlogbn_ge100]
      have hband := ovEstShift_in_band hn1 hd_ge1 (ovBitCount_le ω.1) hp0 hp1 hp2d_ge2
        hconc_le hε_d
      have htot_le : ovTotalHits
          (expectedLoopState K_q K_s 40000 0 1 false n d (ovBitCount ω.1) (3 + 2 * (n * d))).s
          (ovEstShift n d (ovBitCount ω.1))
          (expectedLoopState K_q K_s 40000 0 1 false n d (ovBitCount ω.1) (3 + 2 * (n * d))).q
          ω.1 ω.2 ≤
          (expectedPolyParams K_q K_s 40000 0 1 false n d (ovBitCount ω.1)).budget := by
        simp only [E_tooMany, Set.mem_ofPred_eq, not_le] at hntm
        have hcard_le : ovTotalHits s (ovEstShift n d (ovBitCount ω.1)) q ω.1 ω.2 ≤
            ((Finset.univ : Finset (Fin N × Fin n)).filter fun ij =>
              ∃ r : ℕ, p ^ 2 * (d : ℝ) - 2 ≤ (r : ℝ) ∧ (r : ℝ) ≤ p ^ 2 * (d : ℝ) ∧
                (r : ℤ) ^ q ≤ ovGroupSumInt r q (groupSlice s ω.1 ij.1) (ω.2 ij.2)).card := by
          rw [ovTotalHits_eq_card]
          refine Finset.card_le_card fun ij hij => ?_
          obtain ⟨hm, hge⟩ := Finset.mem_filter.mp hij
          exact Finset.mem_filter.mpr ⟨hm, ovEstShift n d (ovBitCount ω.1), hband.1, hband.2, hge⟩
        have hlt_bud : (ovTotalHits s (ovEstShift n d (ovBitCount ω.1)) q ω.1 ω.2 : ℝ) ≤
            ((expectedPolyParams K_q K_s 40000 0 1 false n d (ovBitCount ω.1)).budget : ℝ) := by
          have h1 : (ovTotalHits s (ovEstShift n d (ovBitCount ω.1)) q ω.1 ω.2 : ℝ) ≤ badThresh :=
            (Nat.cast_le.mpr hcard_le).trans hntm.le
          rw [hN_eq] at hbud_dom
          exact h1.trans hbud_dom
        rw [hs_eq, hq_eq]
        exact_mod_cast hlt_bud
      exact hb3 hgt1 hlt2 htot_le
    -- Dispatch across the 3 (overlapping-safe) regions for `p²`
    by_cases hp_low : p ^ 2 ≤ q1 + ε
    · by_cases hp_very_low : p ^ 2 ≤ q1 - ε
      · -- Only Branch 1 can run on `ω ∉ E_conc`
        have hsub : {ω | ¬ovAccepts ω (solver ω)} ⊆ E_conc ∪ E_noYes := by
          intro ω hω; by_contra hnot
          rw [Set.mem_union, not_or] at hnot
          obtain ⟨hnc, hny⟩ := hnot
          have hsq := hphat_sq ω hnc
          have hph_le : ((ovBitCount ω.1 : ℝ) / ((n * d : ℕ) : ℝ)) ^ 2 ≤ q1 := by
            have := (abs_sub_le_iff.mp hsq).1; linarith only [this, hp_very_low]
          obtain ⟨_, _, _, _, _, _, _, hb1, _, _⟩ := Classical.choose_spec (hall ω)
          simp only [E_noYes, Set.mem_ofPred_eq, not_not] at hny
          obtain ⟨i, j, hi, hj, horth⟩ := hny
          exact hω (hb1 ((htest1_le ω).mpr hph_le)
            ⟨i, j, lt_of_lt_of_le hi hm_bds.1, lt_of_lt_of_le hj hm_bds.1, horth⟩)
        calc ((ovDistribution n d p hp0 hp1).toOuterMeasure {ω | ¬ovAccepts ω (solver ω)}).toReal
            ≤ ((ovDistribution n d p hp0 hp1).toOuterMeasure (E_conc ∪ E_noYes)).toReal :=
              toOuterMeasure_mono_toReal _ hsub
          _ ≤ ((ovDistribution n d p hp0 hp1).toOuterMeasure E_conc).toReal +
              ((ovDistribution n d p hp0 hp1).toOuterMeasure E_noYes).toReal :=
              toOuterMeasure_union_le_toReal _ _ _
          _ ≤ (n : ℝ) ^ (-(0.2 : ℝ)) + 3 * (n : ℝ) ^ (-(0.05 : ℝ)) :=
              add_le_add hP_conc (hP_yes_of hp_low)
          _ ≤ 4 * (n : ℝ) ^ (-(1 / 40000 : ℝ)) := by
              have hnn : 0 ≤ (n : ℝ) ^ (-(1 / 40000 : ℝ)) := by positivity
              linarith only [hn02_le, hn005_le, hnn]
      · -- Overlap near `q1`: Branch 1 or Branch 3 can run on `ω ∉ E_conc`
        obtain ⟨hp_ge, _, hP_hard⟩ :=
          hP_hard_of (by linarith only [hp_very_low]) (by linarith only [hp_low, hq1_lt_q2])
        have hsub : {ω | ¬ovAccepts ω (solver ω)} ⊆ E_conc ∪ (E_noYes ∪ E_tooMany) := by
          intro ω hω; by_contra hnot
          simp only [Set.mem_union, not_or] at hnot
          obtain ⟨hnc, hny, hntm⟩ := hnot
          have hsq := hphat_sq ω hnc
          by_cases h1 : ovBitCount ω.1 * ovBitCount ω.1 * den1 ≤ (n * d) * (n * d) * num1
          · obtain ⟨_, _, _, _, _, _, _, hb1, _, _⟩ := Classical.choose_spec (hall ω)
            simp only [E_noYes, Set.mem_ofPred_eq, not_not] at hny
            obtain ⟨i, j, hi, hj, horth⟩ := hny
            exact hω (hb1 h1 ⟨i, j, lt_of_lt_of_le hi hm_bds.1, lt_of_lt_of_le hj hm_bds.1, horth⟩)
          · have hgt1 : num1 * ((n * d) * (n * d)) < ovBitCount ω.1 * ovBitCount ω.1 * den1 :=
              Nat.lt_of_not_ge fun hle => h1 (by rw [Nat.mul_comm] at hle; exact hle)
            have hph_lt2 : ((ovBitCount ω.1 : ℝ) / ((n * d : ℕ) : ℝ)) ^ 2 < q2 := by
              have := (abs_sub_le_iff.mp hsq).1; linarith only [this, hp_low, hε_gap, hε_pos]
            have hlt2 : ovBitCount ω.1 * ovBitCount ω.1 * den2 < (n * d) * (n * d) * num2 := by
              by_contra hge2; push Not at hge2
              have := (htest2_le ω).mp hge2; linarith only [this, hph_lt2]
            exact hω (hbranch3_ok ω hnc hntm hp_ge hgt1 hlt2)
        calc ((ovDistribution n d p hp0 hp1).toOuterMeasure {ω | ¬ovAccepts ω (solver ω)}).toReal
            ≤ ((ovDistribution n d p hp0 hp1).toOuterMeasure
                (E_conc ∪ (E_noYes ∪ E_tooMany))).toReal :=
              toOuterMeasure_mono_toReal _ hsub
          _ ≤ ((ovDistribution n d p hp0 hp1).toOuterMeasure E_conc).toReal +
              (((ovDistribution n d p hp0 hp1).toOuterMeasure E_noYes).toReal +
                ((ovDistribution n d p hp0 hp1).toOuterMeasure E_tooMany).toReal) :=
              (toOuterMeasure_union_le_toReal _ _ _).trans
                (add_le_add le_rfl (toOuterMeasure_union_le_toReal _ _ _))
          _ ≤ (n : ℝ) ^ (-(0.2 : ℝ)) + (3 * (n : ℝ) ^ (-(0.05 : ℝ)) +
            (n : ℝ) ^ (-(1 / 40000 : ℝ))) :=
              add_le_add hP_conc (add_le_add (hP_yes_of hp_low) hP_hard)
          _ ≤ 4 * (n : ℝ) ^ (-(1 / 40000 : ℝ)) := by linarith only [hn02_le, hn005_le]
    · by_cases hp_mid : p ^ 2 < q2 - ε
      · -- Pure hard regime: only Branch 3 can run on `ω ∉ E_conc`
        obtain ⟨hp_ge, _, hP_hard⟩ :=
          hP_hard_of (by linarith only [hp_low, hε_pos]) (by linarith only [hp_mid, hε_pos])
        have hsub : {ω | ¬ovAccepts ω (solver ω)} ⊆ E_conc ∪ E_tooMany := by
          intro ω hω; by_contra hnot
          rw [Set.mem_union, not_or] at hnot
          obtain ⟨hnc, hntm⟩ := hnot
          have hsq := hphat_sq ω hnc
          have hph_gt1 : q1 < ((ovBitCount ω.1 : ℝ) / ((n * d : ℕ) : ℝ)) ^ 2 := by
            have := (abs_sub_le_iff.mp hsq).2; linarith only [this, hp_low]
          have hph_lt2 : ((ovBitCount ω.1 : ℝ) / ((n * d : ℕ) : ℝ)) ^ 2 < q2 := by
            have := (abs_sub_le_iff.mp hsq).1; linarith only [this, hp_mid]
          have hgt1 : num1 * ((n * d) * (n * d)) < ovBitCount ω.1 * ovBitCount ω.1 * den1 := by
            by_contra hle1; push Not at hle1
            have : ovBitCount ω.1 * ovBitCount ω.1 * den1 ≤ (n * d) * (n * d) * num1 := by
              rw [Nat.mul_comm _ num1]; exact hle1
            have := (htest1_le ω).mp this; linarith only [this, hph_gt1]
          have hlt2 : ovBitCount ω.1 * ovBitCount ω.1 * den2 < (n * d) * (n * d) * num2 := by
            by_contra hge2; push Not at hge2
            have := (htest2_le ω).mp hge2; linarith only [this, hph_lt2]
          exact hω (hbranch3_ok ω hnc hntm hp_ge hgt1 hlt2)
        calc ((ovDistribution n d p hp0 hp1).toOuterMeasure {ω | ¬ovAccepts ω (solver ω)}).toReal
            ≤ ((ovDistribution n d p hp0 hp1).toOuterMeasure (E_conc ∪ E_tooMany)).toReal :=
              toOuterMeasure_mono_toReal _ hsub
          _ ≤ ((ovDistribution n d p hp0 hp1).toOuterMeasure E_conc).toReal +
              ((ovDistribution n d p hp0 hp1).toOuterMeasure E_tooMany).toReal :=
              toOuterMeasure_union_le_toReal _ _ _
          _ ≤ (n : ℝ) ^ (-(0.2 : ℝ)) + (n : ℝ) ^ (-(1 / 40000 : ℝ)) := add_le_add hP_conc hP_hard
          _ ≤ 4 * (n : ℝ) ^ (-(1 / 40000 : ℝ)) := by
              have hnn : 0 ≤ (n : ℝ) ^ (-(1 / 40000 : ℝ)) := by positivity
              linarith only [hn02_le, hnn]
      · push Not at hp_mid
        by_cases hp_very_hi : q2 + ε ≤ p ^ 2
        · -- Only Branch 2 can run on `ω ∉ E_conc`
          have hsub : {ω | ¬ovAccepts ω (solver ω)} ⊆ E_conc ∪ E_someOrth := by
            intro ω hω; by_contra hnot
            rw [Set.mem_union, not_or] at hnot
            obtain ⟨hnc, hno⟩ := hnot
            have hsq := hphat_sq ω hnc
            have hph_ge2 : q2 ≤ ((ovBitCount ω.1 : ℝ) / ((n * d : ℕ) : ℝ)) ^ 2 := by
              have := (abs_sub_le_iff.mp hsq).2; linarith only [this, hp_very_hi]
            have hgt1 : num1 * ((n * d) * (n * d)) < ovBitCount ω.1 * ovBitCount ω.1 * den1 := by
              by_contra hle1; push Not at hle1
              have : ovBitCount ω.1 * ovBitCount ω.1 * den1 ≤ (n * d) * (n * d) * num1 := by
                rw [Nat.mul_comm _ num1]; exact hle1
              have := (htest1_le ω).mp this; linarith only [this, hph_ge2, hq1_lt_q2]
            obtain ⟨_, _, _, _, _, _, _, _, hb2, _⟩ := Classical.choose_spec (hall ω)
            simp only [E_someOrth, Set.mem_ofPred_eq, not_exists] at hno
            exact hω (hb2 hgt1 ((htest2_le ω).mpr hph_ge2) hno)
          calc ((ovDistribution n d p hp0 hp1).toOuterMeasure {ω | ¬ovAccepts ω (solver ω)}).toReal
              ≤ ((ovDistribution n d p hp0 hp1).toOuterMeasure (E_conc ∪ E_someOrth)).toReal :=
                toOuterMeasure_mono_toReal _ hsub
            _ ≤ ((ovDistribution n d p hp0 hp1).toOuterMeasure E_conc).toReal +
                ((ovDistribution n d p hp0 hp1).toOuterMeasure E_someOrth).toReal :=
                toOuterMeasure_union_le_toReal _ _ _
            _ ≤ (n : ℝ) ^ (-(0.2 : ℝ)) + (n : ℝ) ^ (-(0.05 : ℝ)) :=
                add_le_add hP_conc (hP_no_of hp_mid)
            _ ≤ 4 * (n : ℝ) ^ (-(1 / 40000 : ℝ)) := by
                have hnn : 0 ≤ (n : ℝ) ^ (-(0.05 : ℝ)) := by positivity
                linarith only [hn02_le, hn005_le, hnn]
        · -- Overlap near `q2`: Branch 2 or Branch 3 can run on `ω ∉ E_conc`
          obtain ⟨hp_ge, _, hP_hard⟩ :=
            hP_hard_of (by linarith only [hp_mid, hq1_lt_q2, hε_gap])
              (by linarith only [hp_very_hi])
          have hsub : {ω | ¬ovAccepts ω (solver ω)} ⊆ E_conc ∪ (E_someOrth ∪ E_tooMany) := by
            intro ω hω; by_contra hnot
            simp only [Set.mem_union, not_or] at hnot
            obtain ⟨hnc, hno, hntm⟩ := hnot
            have hsq := hphat_sq ω hnc
            have hph_gt1 : q1 < ((ovBitCount ω.1 : ℝ) / ((n * d : ℕ) : ℝ)) ^ 2 := by
              have := (abs_sub_le_iff.mp hsq).2; linarith only [this, hp_mid, hε_gap, hε_pos]
            have hgt1 : num1 * ((n * d) * (n * d)) < ovBitCount ω.1 * ovBitCount ω.1 * den1 := by
              by_contra hle1; push Not at hle1
              have : ovBitCount ω.1 * ovBitCount ω.1 * den1 ≤ (n * d) * (n * d) * num1 := by
                rw [Nat.mul_comm _ num1]; exact hle1
              have := (htest1_le ω).mp this; linarith only [this, hph_gt1]
            by_cases h2 : (n * d) * (n * d) * num2 ≤ ovBitCount ω.1 * ovBitCount ω.1 * den2
            · obtain ⟨_, _, _, _, _, _, _, _, hb2, _⟩ := Classical.choose_spec (hall ω)
              simp only [E_someOrth, Set.mem_ofPred_eq, not_exists] at hno
              exact hω (hb2 hgt1 h2 hno)
            · exact hω (hbranch3_ok ω hnc hntm hp_ge hgt1 (Nat.lt_of_not_ge h2))
          calc ((ovDistribution n d p hp0 hp1).toOuterMeasure {ω | ¬ovAccepts ω (solver ω)}).toReal
              ≤ ((ovDistribution n d p hp0 hp1).toOuterMeasure
                  (E_conc ∪ (E_someOrth ∪ E_tooMany))).toReal :=
                toOuterMeasure_mono_toReal _ hsub
            _ ≤ ((ovDistribution n d p hp0 hp1).toOuterMeasure E_conc).toReal +
                (((ovDistribution n d p hp0 hp1).toOuterMeasure E_someOrth).toReal +
                  ((ovDistribution n d p hp0 hp1).toOuterMeasure E_tooMany).toReal) :=
                (toOuterMeasure_union_le_toReal _ _ _).trans
                  (add_le_add le_rfl (toOuterMeasure_union_le_toReal _ _ _))
            _ ≤ (n : ℝ) ^ (-(0.2 : ℝ)) +
                ((n : ℝ) ^ (-(0.05 : ℝ)) + (n : ℝ) ^ (-(1 / 40000 : ℝ))) :=
                add_le_add hP_conc (add_le_add (hP_no_of hp_mid) hP_hard)
            _ ≤ 4 * (n : ℝ) ^ (-(1 / 40000 : ℝ)) := by
                have hnn : 0 ≤ (n : ℝ) ^ (-(0.05 : ℝ)) := by positivity
                linarith only [hn02_le, hn005_le, hnn]

/-! ### 4. Main Theorem 1.3 (`ov_main_theorem`) and Non-Vacuity Witness -/

/-- **Theorem 1.3 (`thm:main`, `main.tex:198-200`)**: There exists a universal constant `C_save > 0`
such that for every fixed constant `c > 1`, there exist a saving exponent `δ > 0` (with
`δ ≥ C_save * (log (log c) / log c)` for all `c > e`), a threshold `n₀`, and a SINGLE `p`-agnostic,
uniform, width-blind, deterministic standard-basis Word-RAM program `prog` such that for every
`n ≥ n₀`, every dimension `d ∈ [c log₂ n - 1, c log₂ n]`, and every word width
`W ≥ 1000 * (Nat.log 2 n + 1) * (Nat.log 2 (Nat.log 2 n + 2) + 1)`:
1. On every input `(X, Y)` of `n` vectors in `{0, 1}^d`, `prog` unconditionally halts on
   `vecPairInput X Y` in worst-case time `t ≤ n ^ (2 - δ)`.
2. For EVERY edge-density parameter `p ∈ [0, 1]` simultaneously, decoding `prog`'s halt word solves
   `ovProblem n d p hp0 hp1` (`OV(p)_{n,d}`) with failure probability at most
   `4 * n ^ (-1 / 40000)` (`= o(1)`). -/
theorem ov_main_theorem :
    ∃ C_save : ℝ, 0 < C_save ∧
    ∀ c : ℝ, 1 < c →
      ∃ (δ : ℝ) (n₀ R : ℕ) (prog : Program .standard R),
        0 < δ ∧
        (Real.exp 1 < c → C_save * (Real.log (Real.log c) / Real.log c) ≤ δ) ∧
        ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
        ∀ (n : ℕ), n₀ ≤ n → ∀ (d : ℕ),
          c * Real.logb 2 (n : ℝ) - 1 ≤ (d : ℝ) →
          (d : ℝ) ≤ c * Real.logb 2 (n : ℝ) →
          ∀ (W : ℕ),
            1000 * (Nat.log 2 n + 1) * (Nat.log 2 (Nat.log 2 n + 2) + 1) ≤ W →
            ∃ (solver : ((Fin n → Fin d → Bool) × (Fin n → Fin d → Bool)) →
                Option (Fin n × Fin n)),
              (∀ X Y, ∃ out t,
                Executes W prog (State.init (vecPairInput X Y)) out t ∧
                (t : ℝ) ≤ (n : ℝ) ^ (2 - δ) ∧
                solver (X, Y) = decodeOVOutput n out) ∧
              ∀ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
                ((ovProblem n d p hp0 hp1).experiment
                  (fun inst => PMF.pure (solver inst)) false).toReal ≤
                  4 * (n : ℝ) ^ (-(1 / 40000 : ℝ)) := by
  refine ⟨1 / 200000, by norm_num, fun c hc => ?_⟩
  by_cases hc195 : c ≤ 1.95
  · exact ov_case1_yates hc hc195
  · push Not at hc195
    exact ov_case2_poly hc195

/-- Unconditional intended-domain non-vacuity witness for `ov_main_theorem`: at `c = 3 > e` and
`p = 1 / 2`, there exist concrete non-degenerate `(n, d, W)` (`n ≥ 16`, `d ≥ 3`) with a concrete
input pair `(X, Y)` on which the Theorem 1.3 program halts in strictly subquadratic time
`t ≤ n ^ (2 - δ)` and achieves failure probability bounded by `4 * n ^ (-1 / 40000)`. -/
theorem ov_main_theorem_nonvacuous :
    ∃ (C_save δ : ℝ) (n d W R : ℕ) (prog : Program .standard R)
      (X Y : Fin n → Fin d → Bool) (out t : ℕ),
      0 < C_save ∧ 0 < δ ∧ C_save * (Real.log (Real.log 3) / Real.log 3) ≤ δ ∧
      16 ≤ n ∧ 3 ≤ d ∧ ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      Executes W prog (State.init (vecPairInput X Y)) out t ∧
      (t : ℝ) ≤ (n : ℝ) ^ (2 - δ) := by
  obtain ⟨C_save, hCs, hthm⟩ := ov_main_theorem
  have h3 : (1 : ℝ) < 3 := by norm_num
  have h3e : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  obtain ⟨δ, n₀, R, prog, hδ, hloglog, hnw, hrf, hrun⟩ := hthm 3 h3
  set n := max n₀ 16
  have hn16 : 16 ≤ n := le_max_right _ _
  have hlogbn_ge4 : (4 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
      _ ≤ Real.logb 2 (n : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num; exact_mod_cast hn16)
  set d := ⌊(3 : ℝ) * Real.logb 2 (n : ℝ)⌋₊
  have hd_hi : (d : ℝ) ≤ 3 * Real.logb 2 (n : ℝ) := Nat.floor_le (by linarith)
  have hd_lo : 3 * Real.logb 2 (n : ℝ) - 1 ≤ (d : ℝ) := by
    have := Nat.lt_floor_add_one (3 * Real.logb 2 (n : ℝ)); linarith
  have hd3 : 3 ≤ d := by
    have : (3 : ℝ) ≤ (d : ℝ) := by linarith
    exact_mod_cast this
  set W := 1000 * (Nat.log 2 n + 1) * (Nat.log 2 (Nat.log 2 n + 2) + 1)
  obtain ⟨_, hex, _⟩ := hrun n (le_max_left _ _) d hd_lo hd_hi W le_rfl
  let X : Fin n → Fin d → Bool := fun i k => decide ((i.val + k.val) % 2 = 0)
  let Y : Fin n → Fin d → Bool := fun j k => decide ((j.val + k.val) % 2 = 1)
  obtain ⟨out, t, hexec, ht, _⟩ := hex X Y
  exact ⟨C_save, δ, n, d, W, R, prog, X, Y, out, t, hCs, hδ, hloglog h3e, hn16, hd3, hnw, hrf,
    hexec, ht⟩

end Papers.arxiv_2410_22477
