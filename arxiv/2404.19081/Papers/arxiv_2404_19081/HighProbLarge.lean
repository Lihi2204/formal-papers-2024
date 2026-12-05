module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxime Flin, Parth Mittal, "$(\Delta + 1)$
   Vertex Coloring in $O(n)$ Communication", arXiv:2404.19081, https://arxiv.org/abs/2404.19081.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19081.Defs
public import Papers.arxiv_2404_19081.MainAlg
public import CslibFrontier.Foundations.Data.Nat.LogStar
import Papers.arxiv_2404_19081.HighProbBatch
import Papers.arxiv_2404_19081.Prelims
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# High-Probability Analysis for Large $\Delta$ (Section 4.4, Theorem 4.7)

This module proves **Theorem 4.7 (`thm_high_prob_large_delta`, `main.tex:1319-1375`)** of Flin and
Mittal (2024) by combining the iterated-logarithm batching and conditional hypergeometric
concentration from `HighProbBatch.lean` (`slackLogSqSum_le_of_goodPerm`, `frac_not_goodPerm_le`)
with the adapted martingale Hoeffding tail (`algActual_cond_tail_le`) and Markov's inequality on
Theorem 1 (`thm_main_explicit`) for bounded `n`.
-/

public section

namespace Papers.arxiv_2404_19081

open Cslib Cslib.Communication Cslib.Probability Finset

/-! ### Asymptotic Polylogarithmic Bounds for Large $n$ -/

private theorem log_le_four_mul_quadSqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
  have hs1 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hs2 : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr hs1
  have h1 := Real.log_le_sub_one_of_pos hs2
  rw [Real.log_sqrt hs1.le, Real.log_sqrt hx.le] at h1
  linarith

private theorem log_le_sixteen_mul_root16 {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 16 * Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt x))) := by
  have hs1 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hs2 : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr hs1
  have hs3 : 0 < Real.sqrt (Real.sqrt (Real.sqrt x)) := Real.sqrt_pos.mpr hs2
  have hs4 : 0 < Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt x))) := Real.sqrt_pos.mpr hs3
  have h1 := Real.log_le_sub_one_of_pos hs4
  rw [Real.log_sqrt hs3.le, Real.log_sqrt hs2.le, Real.log_sqrt hs1.le, Real.log_sqrt hx.le] at h1
  linarith

private theorem two_mul_log_sq_le_of_ge_4096 {n : ℕ} (hn : 4096 ≤ n) :
    (2 * Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_le : Real.log (n : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (n : ℝ)) :=
    log_le_four_mul_quadSqrt hn_pos
  have hsq1 : (2 * Real.log (n : ℝ)) ^ 2 ≤ 64 * Real.sqrt (n : ℝ) := by
    have h1 : 2 * Real.log (n : ℝ) ≤ 8 * Real.sqrt (Real.sqrt (n : ℝ)) := by linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    have hsq_rt : (Real.sqrt (Real.sqrt (n : ℝ))) ^ 2 = Real.sqrt (n : ℝ) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    nlinarith
  have h64 : (64 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have h1 : (64 : ℝ) ^ 2 ≤ (n : ℝ) := by
      have : (4096 : ℝ) ≤ n := by exact_mod_cast hn
      norm_num; linarith
    calc (64 : ℝ) = Real.sqrt ((64 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt h1
  have hrt_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt hn_pos.le
  nlinarith

private theorem step_depth_le_hundred_mul_log_sq {n Δ : ℕ} (hn : 3 ≤ n) (hΔ_le : Δ ≤ n) :
    ((2 * Nat.clog 2 (Δ + 1) * (Nat.clog 2 (Δ + 2) + 1) : ℕ) : ℝ) ≤
      100 * (Real.log (n : ℝ)) ^ 2 := by
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have htwo_div : 2 / Real.log 2 ≤ 3 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log 3 := Real.log_le_log (Real.exp_pos 1) he.le
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlog_add : Real.log (((Δ + 1 : ℕ) : ℝ) + 3) ≤ 2 * Real.log (n : ℝ) := by
    have hsq : ((Δ + 1 : ℕ) : ℝ) + 3 ≤ (n : ℝ) ^ 2 := by
      have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have hΔR : (Δ : ℝ) ≤ n := by exact_mod_cast hΔ_le
      push_cast
      nlinarith
    calc Real.log (((Δ + 1 : ℕ) : ℝ) + 3)
        ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by positivity) hsq
      _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
  have hnn : 0 ≤ Real.log (((Δ + 1 : ℕ) : ℝ) + 3) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (Δ + 1)])
  have hc1 : (Nat.clog 2 (Δ + 1) : ℝ) ≤ 6 * Real.log (n : ℝ) := by
    have h1 := clog_two_le_log_add_three (Δ + 1)
    have h2 := h1.trans (mul_le_mul_of_nonneg_right htwo_div hnn)
    linarith
  have hc2 : (Nat.clog 2 (Δ + 2) : ℝ) + 1 ≤ 8 * Real.log (n : ℝ) := by
    have h1 := clog_two_succ_le_log_add_three (Δ + 1)
    have h2 := h1.trans (mul_le_mul_of_nonneg_right htwo_div hnn)
    linarith
  have hmul := mul_le_mul hc1 hc2 (by positivity) (by positivity)
  push_cast at hmul ⊢
  nlinarith

private theorem root16_polylog_bounds {n : ℕ} {K0 : ℝ} (hn : 4096 ≤ n) (hK0_16 : 16 ≤ K0)
    (hK0_pow : K0 ^ 8 ≤ (n : ℝ)) :
    Real.log 2 ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 4 ∧
      K0 * (Real.log (n : ℝ)) ^ 6 ≤ (16 : ℝ) ^ 6 * Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  set s : ℝ := Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ))))
  have hs_pos : 0 < s := by
    dsimp only [s]
    exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos)))
  have hs2 : s ^ 2 = Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ))) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have hs4 : s ^ 4 = Real.sqrt (Real.sqrt (n : ℝ)) := by
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ)))) ^ 2 := by rw [hs2]
      _ = Real.sqrt (Real.sqrt (n : ℝ)) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hs8 : s ^ 8 = Real.sqrt (n : ℝ) := by
    calc s ^ 8 = (s ^ 4) ^ 2 := by ring
      _ = (Real.sqrt (Real.sqrt (n : ℝ))) ^ 2 := by rw [hs4]
      _ = Real.sqrt (n : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hs16 : s ^ 16 = (n : ℝ) := by
    calc s ^ 16 = (s ^ 8) ^ 2 := by ring
      _ = (Real.sqrt (n : ℝ)) ^ 2 := by rw [hs8]
      _ = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hK0_le_s2 : K0 ≤ s ^ 2 := by
    have hpow : K0 ^ 8 ≤ (s ^ 2) ^ 8 := by
      calc K0 ^ 8 ≤ (n : ℝ) := hK0_pow
        _ = s ^ 16 := hs16.symm
        _ = (s ^ 2) ^ 8 := by ring
    by_contra hlt
    push Not at hlt
    have : (s ^ 2) ^ 8 < K0 ^ 8 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    linarith
  have hlogn_le_16s : Real.log (n : ℝ) ≤ 16 * s := log_le_sixteen_mul_root16 hn_pos
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have hlog4 : (Real.log (n : ℝ)) ^ 4 ≤ (16 * s) ^ 4 :=
      pow_le_pow_left₀ hlogn_pos.le hlogn_le_16s 4
    have hs12 : (16 : ℝ) ^ 4 ≤ s ^ 12 := by
      have h1 : (16 : ℝ) ≤ s ^ 2 := hK0_16.trans hK0_le_s2
      have h2 : (16 : ℝ) ^ 4 ≤ (s ^ 2) ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
      have h3 : (1 : ℝ) ≤ s ^ 4 := by
        have : (1 : ℝ) ≤ s ^ 2 := by linarith
        nlinarith
      calc (16 : ℝ) ^ 4 ≤ (s ^ 2) ^ 4 := h2
        _ = s ^ 8 := by ring
        _ ≤ s ^ 8 * s ^ 4 := le_mul_of_one_le_right (by positivity) h3
        _ = s ^ 12 := by ring
    have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    calc Real.log 2 * (Real.log (n : ℝ)) ^ 4
        ≤ 1 * (16 * s) ^ 4 := mul_le_mul hlog2_le hlog4 (by positivity) (by norm_num)
      _ = (16 : ℝ) ^ 4 * s ^ 4 := by ring
      _ ≤ s ^ 12 * s ^ 4 := mul_le_mul_of_nonneg_right hs12 (by positivity)
      _ = s ^ 16 := by ring
      _ = (n : ℝ) := hs16
  · have hlog6 : (Real.log (n : ℝ)) ^ 6 ≤ (16 * s) ^ 6 :=
      pow_le_pow_left₀ hlogn_pos.le hlogn_le_16s 6
    have hK0_nn : 0 ≤ K0 := by linarith
    calc K0 * (Real.log (n : ℝ)) ^ 6
        ≤ K0 * (16 * s) ^ 6 := mul_le_mul_of_nonneg_left hlog6 hK0_nn
      _ = (16 : ℝ) ^ 6 * (K0 * s ^ 6) := by ring
      _ ≤ (16 : ℝ) ^ 6 * (s ^ 2 * s ^ 6) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK0_le_s2 (by positivity))
            (by positivity)
      _ = (16 : ℝ) ^ 6 * s ^ 8 := by ring
      _ = (16 : ℝ) ^ 6 * Real.sqrt (n : ℝ) := by rw [hs8]

private theorem hoeffding_exp_le_half_target {n Δ : ℕ} {α : ℝ}
    (hn : 4096 ≤ n) (hΔ_le : Δ ≤ n) (h3 : 3 ≤ Nat.floorLogStar Δ)
    (hα_1 : α ≤ 1)
    (hlog_four : Real.log 2 ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 4) :
    Real.exp (-2 * (100 * (n : ℝ)) ^ 2 /
        ((n : ℝ) * ((2 * Nat.clog 2 (Δ + 1) * (Nat.clog 2 (Δ + 2) + 1) : ℕ) : ℝ) ^ 2)) ≤
      Real.exp (-α * Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ 5) / 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogn_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log 3 := Real.log_le_log (Real.exp_pos 1) he.le
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n))
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  let B : ℝ := ((2 * Nat.clog 2 (Δ + 1) * (Nat.clog 2 (Δ + 2) + 1) : ℕ) : ℝ)
  have hB_le : B ≤ 100 * (Real.log (n : ℝ)) ^ 2 :=
    step_depth_le_hundred_mul_log_sq (by omega) hΔ_le
  have hB_pos : 0 < B := by
    have hΔ1 : 1 ≤ Δ := by
      have hlt : 2 < Nat.floorLogStar Δ := by omega
      have h2 := Nat.lt_floorLogStar_iff.mp hlt
      have : ¬Δ < Nat.twoTower 3 := fun hc => by
        have := Nat.iterLog_le_one_iff_lt_twoTower.mpr hc; omega
      have ht3 : Nat.twoTower 3 = 16 := by decide
      omega
    have hc1 : 1 ≤ Nat.clog 2 (Δ + 1) :=
      Nat.one_le_iff_ne_zero.mpr (fun h => by
        have := Nat.le_pow_clog one_lt_two (Δ + 1)
        rw [h, pow_zero] at this; omega)
    have hpos : 0 < 2 * Nat.clog 2 (Δ + 1) * (Nat.clog 2 (Δ + 2) + 1) := by positivity
    dsimp only [B]
    exact_mod_cast hpos
  have hB_sq : B ^ 2 ≤ 10000 * (Real.log (n : ℝ)) ^ 4 := by
    have := pow_le_pow_left₀ hB_pos.le hB_le 2
    linarith
  have hexp1 : 2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 4 ≤
      2 * (100 * (n : ℝ)) ^ 2 / ((n : ℝ) * B ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (n : ℝ)]
  have hα_term : α * Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ 5 ≤
      (n : ℝ) / (Real.log (n : ℝ)) ^ 4 := by
    have hrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
      have := Real.mul_self_sqrt hn_pos.le
      nlinarith
    have hpow5 : (Real.log (n : ℝ)) ^ 4 ≤ (Real.log (n : ℝ)) ^ 5 := by
      have : (Real.log (n : ℝ)) ^ 5 = (Real.log (n : ℝ)) ^ 4 * Real.log (n : ℝ) := by ring
      rw [this]
      exact le_mul_of_one_le_right (by positivity) hlogn_ge1
    have h1 : Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ 5 ≤
        (n : ℝ) / (Real.log (n : ℝ)) ^ 4 :=
      div_le_div₀ hn_pos.le hrt_le (by positivity) hpow5
    calc α * Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ 5
        = α * (Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ 5) := by ring
      _ ≤ 1 * ((n : ℝ) / (Real.log (n : ℝ)) ^ 4) :=
          mul_le_mul hα_1 h1 (by positivity) (by norm_num)
      _ = (n : ℝ) / (Real.log (n : ℝ)) ^ 4 := one_mul _
  have hhalf_eq : Real.exp (-α * Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ 5) / 2 =
      Real.exp (-α * Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ 5 - Real.log 2) := by
    rw [Real.exp_sub, Real.exp_log (by norm_num)]
  rw [hhalf_eq]
  refine Real.exp_le_exp.mpr ?_
  change -2 * (100 * (n : ℝ)) ^ 2 / ((n : ℝ) * B ^ 2) ≤
    -α * Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ 5 - Real.log 2
  rw [neg_mul, neg_div, neg_mul, neg_div]
  have h2eq : 2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 4 = 2 * ((n : ℝ) / (Real.log (n : ℝ)) ^ 4) :=
    mul_div_assoc _ _ _
  linarith

private theorem bad_perm_exp_le_half_target {n Δ : ℕ} {c α : ℝ}
    (hn : 4096 ≤ n) (hΔ_le : Δ ≤ n) (h3 : 3 ≤ Nat.floorLogStar Δ)
    (hc : 0 < c) (hα_c : α ≤ 1 / (256 * c))
    (hΔ_ge : Real.sqrt (n : ℝ) / (c * (Real.log (n : ℝ)) ^ 3) ≤ (Δ : ℝ))
    (hpoly : 768 * c * (Real.log (n : ℝ)) ^ 6 ≤ Real.sqrt (n : ℝ)) :
    (n : ℝ) ^ 2 * Real.exp (-(Δ : ℝ) / (32 * ((Nat.iterLog 1 Δ : ℕ) : ℝ) ^ 2)) ≤
      Real.exp (-α * Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ 5) / 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n))
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) hlogn_ge
  have hL1_le : ((Nat.iterLog 1 Δ : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have h1 : Nat.iterLog 1 Δ = Nat.log 2 Δ := by rw [Nat.iterLog_succ, Nat.iterLog_zero]
    rw [h1]
    exact (Nat.cast_le.mpr (Nat.log_mono_right hΔ_le)).trans
      (nat_log_two_le_two_mul_log (by omega))
  have hL1_pos : (0 : ℝ) < (Nat.iterLog 1 Δ : ℕ) := by
    have := iterLog_ge_four h3 (i := 1) (by omega)
    exact_mod_cast (by omega : 0 < Nat.iterLog 1 Δ)
  have hL1_sq : ((Nat.iterLog 1 Δ : ℕ) : ℝ) ^ 2 ≤ 4 * (Real.log (n : ℝ)) ^ 2 := by
    have := pow_le_pow_left₀ hL1_pos.le hL1_le 2
    linarith
  have hexp_ge :
      Real.sqrt (n : ℝ) / (128 * c * (Real.log (n : ℝ)) ^ 5) ≤
        (Δ : ℝ) / (32 * ((Nat.iterLog 1 Δ : ℕ) : ℝ) ^ 2) := by
    calc Real.sqrt (n : ℝ) / (128 * c * (Real.log (n : ℝ)) ^ 5)
        = (Real.sqrt (n : ℝ) / (c * (Real.log (n : ℝ)) ^ 3)) /
            (32 * (4 * (Real.log (n : ℝ)) ^ 2)) := by field_simp; ring
      _ ≤ (Δ : ℝ) / (32 * ((Nat.iterLog 1 Δ : ℕ) : ℝ) ^ 2) :=
          div_le_div₀ (Nat.cast_nonneg Δ) hΔ_ge (by positivity) (by nlinarith)
  have hlog_2n2 : Real.log (2 * (n : ℝ) ^ 2) ≤
      Real.sqrt (n : ℝ) / (256 * c * (Real.log (n : ℝ)) ^ 5) := by
    have h1 : Real.log (2 * (n : ℝ) ^ 2) ≤ 3 * Real.log (n : ℝ) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      norm_num
      linarith
    have h2 : 3 * Real.log (n : ℝ) ≤
        Real.sqrt (n : ℝ) / (256 * c * (Real.log (n : ℝ)) ^ 5) := by
      rw [le_div_iff₀ (by positivity)]
      have heq : 3 * Real.log (n : ℝ) * (256 * c * (Real.log (n : ℝ)) ^ 5) =
          768 * c * (Real.log (n : ℝ)) ^ 6 := by ring
      linarith
    exact h1.trans h2
  have hα_bound : α * Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ 5 ≤
      Real.sqrt (n : ℝ) / (256 * c * (Real.log (n : ℝ)) ^ 5) := by
    calc α * Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ 5
        = α * (Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ 5) := by ring
      _ ≤ (1 / (256 * c)) * (Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ 5) :=
          mul_le_mul_of_nonneg_right hα_c (by positivity)
      _ = Real.sqrt (n : ℝ) / (256 * c * (Real.log (n : ℝ)) ^ 5) := by ring
  have h2_eq : 2 * ((n : ℝ) ^ 2 *
      Real.exp (-(Δ : ℝ) / (32 * ((Nat.iterLog 1 Δ : ℕ) : ℝ) ^ 2))) =
      Real.exp (Real.log (2 * (n : ℝ) ^ 2) +
        (-(Δ : ℝ) / (32 * ((Nat.iterLog 1 Δ : ℕ) : ℝ) ^ 2))) := by
    rw [Real.exp_add, Real.exp_log (by positivity)]
    ring
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm, h2_eq]
  refine Real.exp_le_exp.mpr ?_
  have hhalf_128 :
      Real.sqrt (n : ℝ) / (128 * c * (Real.log (n : ℝ)) ^ 5) =
        2 * (Real.sqrt (n : ℝ) / (256 * c * (Real.log (n : ℝ)) ^ 5)) := by ring
  rw [neg_div, neg_mul, neg_div]
  linarith

/-! ### Theorem 4.7: High-Probability $O(n \log^* \Delta)$ Bound for Large $\Delta$ -/

/-- **Theorem 4.7 (`main.tex:1319-1375`)**: for every `c > 0`, when
$\Delta \ge \sqrt{n} / (c \log^3 n)$ (with $2 \le n$ and $\Delta \le n$), Algorithm 3
(`algActual`) communicates $O(n \log^* \Delta)$ bits with probability at least
$1 - \exp(-\alpha \sqrt{n} / \log^5 n)$ for a constant $\alpha > 0$ depending only on `c`. -/
theorem thm_high_prob_large_delta :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, 0 < c →
      ∃ α : ℝ, 0 < α ∧ ∀ (n Δ : ℕ) (G_A G_B : SimpleGraph (Fin n)),
        2 ≤ n → Δ ≤ n →
        Real.sqrt (n : ℝ) / (c * (Real.log (n : ℝ)) ^ 3) ≤ (Δ : ℝ) →
        ValidGraphPartition Δ G_A G_B →
        ((algActual n Δ).toOuterMeasure
          {p | C * (n : ℝ) * ((max 1 (Nat.logStar Δ) : ℕ) : ℝ) <
            (bitsSent p G_A G_B : ℝ)}).toReal ≤
          Real.exp (-α * Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ 5) := by
  let C : ℝ := max (2 * mainConst + 1) (350 * setIntConst + 100)
  have hC_ge_2m : 2 * mainConst + 1 ≤ C := le_max_left _ _
  have hC_ge_350 : 350 * setIntConst + 100 ≤ C := le_max_right _ _
  have hC_pos : 0 < C := lt_of_lt_of_le (by linarith [setIntConst_pos]) hC_ge_350
  refine ⟨C, hC_pos, fun c hc => ?_⟩
  let K0 : ℝ := max 16 (768 * c * (16 : ℝ) ^ 6)
  have hK0_ge : 16 ≤ K0 := le_max_left _ _
  have hK0_c : 768 * c * (16 : ℝ) ^ 6 ≤ K0 := le_max_right _ _
  let N₀ : ℕ := max 4096 ⌈K0 ^ (8 : ℕ)⌉₊
  have hN₀_ge : 4096 ≤ N₀ := le_max_left _ _
  have hN₀_K0 : K0 ^ 8 ≤ (N₀ : ℝ) := by
    have h1 : K0 ^ 8 ≤ (⌈K0 ^ (8 : ℕ)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈K0 ^ (8 : ℕ)⌉₊ : ℝ) ≤ (N₀ : ℝ) :=
      Nat.cast_le.mpr (le_max_right 4096 ⌈K0 ^ (8 : ℕ)⌉₊)
    exact h1.trans h2
  let M_small : ℝ := Real.sqrt (N₀ : ℝ) / (Real.log 2) ^ 5
  have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hM_pos : 0 < M_small := by
    dsimp only [M_small]
    have : (0 : ℝ) < N₀ := by exact_mod_cast (by omega : 0 < N₀)
    positivity
  let α : ℝ := min (min (1 / (256 * c)) (1 / 16)) (Real.log 2 / M_small)
  have hα_pos : 0 < α :=
    lt_min (lt_min (by positivity) (by norm_num)) (div_pos hlog2_pos hM_pos)
  refine ⟨α, hα_pos, fun n Δ G_A G_B hn2 hΔ_le hΔ_ge hvalid => ?_⟩
  have hα_c : α ≤ 1 / (256 * c) := (min_le_left _ _).trans (min_le_left _ _)
  have hα_1 : α ≤ 1 := ((min_le_left _ _).trans (min_le_right _ _)).trans (by norm_num)
  have hα_small : α ≤ Real.log 2 / M_small := min_le_right _ _
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2_pos hlogn_ge
  -- Case 1: small `n < N₀`, handled via Markov's inequality on Theorem 1 (`thm_main_explicit`).
  by_cases hn_lt : n < N₀
  · have hmax1 : (1 : ℝ) ≤ ((max 1 (Nat.logStar Δ) : ℕ) : ℝ) := by
      exact_mod_cast le_max_left 1 (Nat.logStar Δ)
    let B_nat : ℕ := ⌈2 * mainConst * (n : ℝ)⌉₊
    have hmain_pos := mainConst_pos
    have hB_pos : 0 < B_nat := Nat.ceil_pos.mpr (by positivity)
    have hB_ge : 2 * mainConst * (n : ℝ) ≤ (B_nat : ℝ) := Nat.le_ceil _
    have hB_le_C : (B_nat : ℝ) ≤ C * (n : ℝ) * ((max 1 (Nat.logStar Δ) : ℕ) : ℝ) := by
      have hlt : (B_nat : ℝ) < 2 * mainConst * (n : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have h1 : (B_nat : ℝ) ≤ C * (n : ℝ) := by nlinarith
      exact h1.trans (le_mul_of_one_le_right (by positivity) hmax1)
    have hsub :
        {p : Protocol (SimpleGraph (Fin n)) (SimpleGraph (Fin n)) (Fin n → Fin (Δ + 1)) |
          C * (n : ℝ) * ((max 1 (Nat.logStar Δ) : ℕ) : ℝ) < (bitsSent p G_A G_B : ℝ)} ⊆
        {p : Protocol (SimpleGraph (Fin n)) (SimpleGraph (Fin n)) (Fin n → Fin (Δ + 1)) |
          B_nat < bitsSent p G_A G_B} := by
      intro p hp
      simp only [Set.mem_ofPred_eq] at hp ⊢
      exact_mod_cast (lt_of_le_of_lt hB_le_C hp)
    have hmarkov := markov_bitsSent_gt (algActual n Δ) G_A G_B hB_pos
    have hexp := thm_main_explicit G_A G_B hvalid
    have hprob_half :
        ((algActual n Δ).toOuterMeasure
          {p | C * (n : ℝ) * ((max 1 (Nat.logStar Δ) : ℕ) : ℝ) <
            (bitsSent p G_A G_B : ℝ)}).toReal ≤ 1 / 2 := by
      have h1 : (algActual n Δ).toOuterMeasure
            {p | C * (n : ℝ) * ((max 1 (Nat.logStar Δ) : ℕ) : ℝ) < (bitsSent p G_A G_B : ℝ)} ≤
          ENNReal.ofReal (1 / 2) := by
        calc (algActual n Δ).toOuterMeasure _
            ≤ (algActual n Δ).toOuterMeasure {p | B_nat < bitsSent p G_A G_B} :=
              (algActual n Δ).toOuterMeasure.mono hsub
          _ ≤ expectedBitsSent (algActual n Δ) G_A G_B / (B_nat : ENNReal) := hmarkov
          _ ≤ ENNReal.ofReal (mainConst * (n : ℝ)) / (B_nat : ENNReal) :=
              ENNReal.div_le_div_right hexp _
          _ = ENNReal.ofReal (mainConst * (n : ℝ) / (B_nat : ℝ)) := by
              rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hB_pos)]
          _ ≤ ENNReal.ofReal (1 / 2) := by
              refine ENNReal.ofReal_le_ofReal ?_
              rw [div_le_iff₀ (Nat.cast_pos.mpr hB_pos)]
              linarith
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
        (ENNReal.toReal_ofReal (by norm_num))
    have hratio_le_M : Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ 5 ≤ M_small := by
      dsimp only [M_small]
      exact div_le_div₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by exact_mod_cast hn_lt.le))
        (by positivity) (pow_le_pow_left₀ hlog2_pos.le hlogn_ge 5)
    have hexp_ge : 1 / 2 ≤ Real.exp (-α * Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ 5) := by
      have hhalf : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
      rw [hhalf]
      refine Real.exp_le_exp.mpr ?_
      have hα_prod : α * (Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ 5) ≤ Real.log 2 := by
        calc α * (Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ 5)
            ≤ (Real.log 2 / M_small) * M_small :=
              mul_le_mul hα_small hratio_le_M (by positivity) (by positivity)
          _ = Real.log 2 := div_mul_cancel₀ _ hM_pos.ne'
      have hrew : -α * Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ 5 =
          -(α * (Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ 5)) := by ring
      rw [hrew]
      linarith
    exact hprob_half.trans hexp_ge
  -- Case 2: `n ≥ N₀` and `Nat.floorLogStar Δ < 3` (`Δ ≤ 15`), deterministic depth `≤ 48 * n`.
  have hn_ge_N₀ : N₀ ≤ n := not_lt.mp hn_lt
  by_cases h3 : 3 ≤ Nat.floorLogStar Δ
  swap
  · have hΔ_le15 : Δ ≤ 15 := by
      have h2 : Nat.floorLogStar Δ ≤ 2 := by omega
      have hiter : Nat.iterLog 2 Δ ≤ 1 := Nat.floorLogStar_le_iff.mp h2
      have hlt : Δ < Nat.twoTower 3 := Nat.iterLog_le_one_iff_lt_twoTower.mp hiter
      have ht3 : Nat.twoTower 3 = 16 := by decide
      omega
    have hzero : (algActual n Δ).toOuterMeasure
        {p | C * (n : ℝ) * ((max 1 (Nat.logStar Δ) : ℕ) : ℝ) < (bitsSent p G_A G_B : ℝ)} = 0 := by
      rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
      intro p hp hgt
      have hb := algActual_bitsSent_le_worstCase_of_mem_support hp G_A G_B
      have hc1 : Nat.clog 2 (Δ + 1) ≤ 4 := (Nat.clog_le_iff_le_pow one_lt_two).mpr (by omega)
      have hc2 : Nat.clog 2 (Δ + 2) ≤ 5 := (Nat.clog_le_iff_le_pow one_lt_two).mpr (by omega)
      have hb48 : bitsSent p G_A G_B ≤ 48 * n := by
        have hstep : 2 * Nat.clog 2 (Δ + 1) * (Nat.clog 2 (Δ + 2) + 1) ≤ 48 := by nlinarith
        calc bitsSent p G_A G_B
            ≤ n * (2 * Nat.clog 2 (Δ + 1) * (Nat.clog 2 (Δ + 2) + 1)) := hb
          _ ≤ n * 48 := Nat.mul_le_mul_left n hstep
          _ = 48 * n := Nat.mul_comm n 48
      have hbR : (bitsSent p G_A G_B : ℝ) ≤ 48 * (n : ℝ) := by exact_mod_cast hb48
      have hmax1 : (1 : ℝ) ≤ ((max 1 (Nat.logStar Δ) : ℕ) : ℝ) := by
        exact_mod_cast le_max_left 1 (Nat.logStar Δ)
      have hC_ge48 : (48 : ℝ) ≤ C := by linarith [hC_ge_350, setIntConst_pos]
      rw [Set.mem_ofPred_eq] at hgt
      have hCn : 48 * (n : ℝ) ≤ C * (n : ℝ) * ((max 1 (Nat.logStar Δ) : ℕ) : ℝ) := by
        calc 48 * (n : ℝ) ≤ C * (n : ℝ) := mul_le_mul_of_nonneg_right hC_ge48 hn_pos.le
          _ ≤ C * (n : ℝ) * ((max 1 (Nat.logStar Δ) : ℕ) : ℝ) :=
              le_mul_of_one_le_right (by positivity) hmax1
      linarith
    rw [hzero, ENNReal.toReal_zero]
    positivity
  -- Case 3 (main case): `n ≥ N₀ ≥ 4096` and `3 ≤ Nat.floorLogStar Δ`.
  have hn4096 : 4096 ≤ n := hN₀_ge.trans hn_ge_N₀
  have hn_big : (2 * Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) := two_mul_log_sq_le_of_ge_4096 hn4096
  have hK0_n : K0 ^ 8 ≤ (n : ℝ) := hN₀_K0.trans (by exact_mod_cast hn_ge_N₀)
  obtain ⟨hlog_four, hK0_poly⟩ := root16_polylog_bounds hn4096 hK0_ge hK0_n
  have hpoly : 768 * c * (Real.log (n : ℝ)) ^ 6 ≤ Real.sqrt (n : ℝ) := by
    have h1 : (768 * c * (16 : ℝ) ^ 6) * (Real.log (n : ℝ)) ^ 6 ≤
        (16 : ℝ) ^ 6 * Real.sqrt (n : ℝ) :=
      (mul_le_mul_of_nonneg_right hK0_c (by positivity)).trans hK0_poly
    have h16_pos : (0 : ℝ) < (16 : ℝ) ^ 6 := by positivity
    nlinarith
  set G := G_A ⊔ G_B
  let pTarget : ℝ := Real.exp (-α * Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ 5)
  have hcond_good (π : Equiv.Perm (Fin n)) (hP : goodPerm G Δ π) :
      ((algActualStepCoinPMF n Δ).toOuterMeasure
        {coins | C * (n : ℝ) * ((max 1 (Nat.logStar Δ) : ℕ) : ℝ) <
          (bitsSent (algActualProtocol π coins) G_A G_B : ℝ)}).toReal ≤ pTarget / 2 := by
    have hslack := slackLogSqSum_le_of_goodPerm hvalid.degree_le hn_big hΔ_le h3 hP
    have hr1 : 1 ≤ Nat.floorLogStar Δ - 2 := by omega
    have hr_le_ls : Nat.floorLogStar Δ - 2 ≤ Nat.logStar Δ :=
      (Nat.sub_le _ _).trans (Nat.floorLogStar_le_logStar Δ)
    have hmax_ge : Nat.floorLogStar Δ - 2 ≤ max 1 (Nat.logStar Δ) :=
      hr_le_ls.trans (le_max_right _ _)
    have hr1_le : (((Nat.floorLogStar Δ - 2) + 1 : ℕ) : ℝ) ≤
        2 * ((max 1 (Nat.logStar Δ) : ℕ) : ℝ) := by
      have : (Nat.floorLogStar Δ - 2) + 1 ≤ 2 * max 1 (Nat.logStar Δ) := by omega
      exact_mod_cast this
    have hmax1 : (1 : ℝ) ≤ ((max 1 (Nat.logStar Δ) : ℕ) : ℝ) := by
      exact_mod_cast le_max_left 1 (Nat.logStar Δ)
    have hsub :
        {coins : Fin n → StepCoins Δ |
          C * (n : ℝ) * ((max 1 (Nat.logStar Δ) : ℕ) : ℝ) <
            (bitsSent (algActualProtocol π coins) G_A G_B : ℝ)} ⊆
        {coins : Fin n → StepCoins Δ |
          setIntConst *
              ((∑ v : Fin n,
                (Real.log (((Δ + 1 : ℕ) : ℝ) /
                  ((availSlack (G_A ⊔ G_B) Δ π v : ℕ) : ℝ))) ^ 2) + (n : ℝ)) + 100 * (n : ℝ) ≤
              (bitsSent (algActualProtocol π coins) G_A G_B : ℝ)} := by
      intro coins hgt
      simp only [Set.mem_ofPred_eq] at hgt ⊢
      have hpos := setIntConst_pos
      have hslack' : ∑ v : Fin n,
          (Real.log (((Δ + 1 : ℕ) : ℝ) / ((availSlack (G_A ⊔ G_B) Δ π v : ℕ) : ℝ))) ^ 2 ≤
          320 * (n : ℝ) * ((max 1 (Nat.logStar Δ) : ℕ) : ℝ) := by
        calc _ ≤ 160 * (n : ℝ) * (((Nat.floorLogStar Δ - 2) + 1 : ℕ) : ℝ) := hslack
          _ ≤ 160 * (n : ℝ) * (2 * ((max 1 (Nat.logStar Δ) : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hr1_le (by positivity)
          _ = 320 * (n : ℝ) * ((max 1 (Nat.logStar Δ) : ℕ) : ℝ) := by ring
      have hn_le_nm : (n : ℝ) ≤ (n : ℝ) * ((max 1 (Nat.logStar Δ) : ℕ) : ℝ) :=
        le_mul_of_one_le_right hn_pos.le hmax1
      have hbound : setIntConst *
          ((∑ v : Fin n,
            (Real.log (((Δ + 1 : ℕ) : ℝ) /
              ((availSlack (G_A ⊔ G_B) Δ π v : ℕ) : ℝ))) ^ 2) + (n : ℝ)) + 100 * (n : ℝ) ≤
          C * (n : ℝ) * ((max 1 (Nat.logStar Δ) : ℕ) : ℝ) := by
        have h1 : (∑ v : Fin n,
            (Real.log (((Δ + 1 : ℕ) : ℝ) /
              ((availSlack (G_A ⊔ G_B) Δ π v : ℕ) : ℝ))) ^ 2) + (n : ℝ) ≤
            321 * ((n : ℝ) * ((max 1 (Nat.logStar Δ) : ℕ) : ℝ)) := by linarith
        have h2 : setIntConst *
            ((∑ v : Fin n,
              (Real.log (((Δ + 1 : ℕ) : ℝ) /
                ((availSlack (G_A ⊔ G_B) Δ π v : ℕ) : ℝ))) ^ 2) + (n : ℝ)) ≤
            321 * setIntConst * ((n : ℝ) * ((max 1 (Nat.logStar Δ) : ℕ) : ℝ)) := by
          have := mul_le_mul_of_nonneg_left h1 hpos.le
          linarith
        have h3' : 100 * (n : ℝ) ≤ 100 * ((n : ℝ) * ((max 1 (Nat.logStar Δ) : ℕ) : ℝ)) := by
          linarith
        have h4 : (321 * setIntConst + 100) * ((n : ℝ) * ((max 1 (Nat.logStar Δ) : ℕ) : ℝ)) ≤
            C * ((n : ℝ) * ((max 1 (Nat.logStar Δ) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
      linarith
    have hhoeff := algActual_cond_tail_le π hvalid (t := 100 * (n : ℝ)) (by positivity)
    refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub).trans (hhoeff.trans ?_)
    exact hoeffding_exp_le_half_target hn4096 hΔ_le h3 hα_1 hlog_four
  classical
  have hbad_perm_half :
      ((univ.filter fun π : Equiv.Perm (Fin n) => ¬goodPerm G Δ π).card : ℝ) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ pTarget / 2 := by
    have hncard : (univ.filter fun π : Equiv.Perm (Fin n) => ¬goodPerm G Δ π).card =
        Set.ncard {π : Equiv.Perm (Fin n) | ¬goodPerm G Δ π} := by
      have heq : {π : Equiv.Perm (Fin n) | ¬goodPerm G Δ π} =
          ((univ.filter fun π : Equiv.Perm (Fin n) => ¬goodPerm G Δ π : Finset _) :
            Set (Equiv.Perm (Fin n))) := by
        ext π; simp
      rw [heq, Set.ncard_coe_finset]
    rw [hncard]
    exact (frac_not_goodPerm_le (G := G) hn_big hΔ_le h3).trans
      (bad_perm_exp_le_half_target hn4096 hΔ_le h3 hc hα_c hΔ_ge hpoly)
  have hterm_le (π : Equiv.Perm (Fin n)) :
      ((algActualStepCoinPMF n Δ).toOuterMeasure
        {coins | C * (n : ℝ) * ((max 1 (Nat.logStar Δ) : ℕ) : ℝ) <
          (bitsSent (algActualProtocol π coins) G_A G_B : ℝ)}).toReal ≤
        (if goodPerm G Δ π then (0 : ℝ) else 1) + pTarget / 2 := by
    by_cases hgood : goodPerm G Δ π
    · simp only [hgood, ↓reduceIte, zero_add]
      exact hcond_good π hgood
    · simp only [hgood, ↓reduceIte]
      have hle1 : ((algActualStepCoinPMF n Δ).toOuterMeasure
          {coins | C * (n : ℝ) * ((max 1 (Nat.logStar Δ) : ℕ) : ℝ) <
            (bitsSent (algActualProtocol π coins) G_A G_B : ℝ)}).toReal ≤ 1 :=
        Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _
      have hp_nn : 0 ≤ pTarget / 2 := by dsimp only [pTarget]; positivity
      linarith
  have hperm_pos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [algActual_toOuterMeasure_toReal]
  calc (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
          ∑ π : Equiv.Perm (Fin n),
            ((algActualStepCoinPMF n Δ).toOuterMeasure
              {coins | C * (n : ℝ) * ((max 1 (Nat.logStar Δ) : ℕ) : ℝ) <
                (bitsSent (algActualProtocol π coins) G_A G_B : ℝ)}).toReal
      ≤ (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
          ∑ π : Equiv.Perm (Fin n),
            ((if goodPerm G Δ π then (0 : ℝ) else 1) + pTarget / 2) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun π _ => hterm_le π) (by positivity)
    _ = ((univ.filter fun π : Equiv.Perm (Fin n) => ¬goodPerm G Δ π).card : ℝ) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) + pTarget / 2 := by
        have hboole : ∑ π : Equiv.Perm (Fin n), (if goodPerm G Δ π then (0 : ℝ) else 1) =
            ((univ.filter fun π : Equiv.Perm (Fin n) => ¬goodPerm G Δ π).card : ℝ) := by
          rw [← sum_boole]
          refine sum_congr rfl fun π _ => by by_cases h : goodPerm G Δ π <;> simp [h]
        rw [sum_add_distrib, mul_add, hboole, sum_const, card_univ, nsmul_eq_mul]
        congr 1
        · rw [one_div_mul_eq_div]
        · field_simp
    _ ≤ pTarget := by linarith

end Papers.arxiv_2404_19081
