module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harm Derksen, Peter Ivanov, Chin Ho Lee,
   Emanuele Viola, "Pseudorandomness, symmetry, smoothing: I", arXiv:2405.13143,
   https://arxiv.org/abs/2405.13143. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13143.BlockProduct
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.Boolean.AltFormula
import CslibFrontier.Computability.Circuit.Boolean.ShallowSymmetric
import CslibFrontier.Foundations.Combinatorics.Hoeffding
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.SmallBias
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Applications to Small-Space Computation and Constant-Depth Circuits

This module formalizes `cor:thr-thr-const-advant` (`thr_thr_const_advant`,
`thr_thr_const_advant_literal_half`, `thr_thr_rho_near_one_counterexample`) and
`cor:ac0-const-advant` (`ac0_const_advant`) from Section 1 of `arXiv:2405.13143`.
-/

public section

namespace Papers.arxiv_2405_13143

open Finset Cslib Cslib.BitString Cslib.Probability.PMF
open Cslib.BranchingPrograms Cslib.Circuits Cslib.Circuits.Boolean
open scoped BigOperators Cslib.Probability.PMF

/-! ### Corollary `cor:thr-thr-const-advant` and `ρ → 1⁻` counterexample -/

/-- **Corollary (`cor:thr-thr-const-advant`, universal `ρ ∈ (0, 1]` form)**:
for every `ρ ∈ (0, 1]`, there exists `N₀` such that for all `n ≥ N₀`, there is a
`n ^ (-(1 / 2400) * Real.logb (2 / ρ) n)`-biased distribution `D` on `BitString n` and a
threshold-of-thresholds `T` (implemented by a `ReadOnceProgram` of width at most `n ^ 2`) with
`𝔼[T(U)] - 𝔼[T(D · N_ρ)] ≥ 1 / 3`. -/
theorem thr_thr_const_advant {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ (D : PMF (BitString n)) (m b w_max K : ℕ) (hmb : m * b ≤ n) (hb : 0 < b),
        IsSmallBias ((n : ℝ) ^ (-(1 / 2400 : ℝ) * Real.logb (2 / ρ) n)) D ∧
        Fintype.card (Fin (m + 1) × Fin (b + 1)) ≤ n ^ 2 ∧
        (1 / 3 : ℝ) ≤
          (∑ x, ((uniformOfFintype (BitString n)) x).toReal *
            bitVal ℝ ((thrThrProgram hmb hb w_max K).eval x)) -
          (∑ x, (convolve D (noiseDist (Fin n) ρ (by linarith) hρ1) x).toReal *
            bitVal ℝ ((thrThrProgram hmb hb w_max K).eval x)) := by
  classical
  set L : ℝ := Real.log (16384 / ρ)
  have h16384 : (16384 : ℝ) ≤ 16384 / ρ := by
    rw [le_div_iff₀ hρ0]; linarith
  have hL_ge : (9 : ℝ) ≤ L := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have he : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
    have hexp9 : Real.exp 9 < 16384 := by
      rw [show (9 : ℝ) = (9 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      calc Real.exp 1 ^ 9 < (2.72 : ℝ) ^ 9 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
        _ < 16384 := by norm_num
    linarith
  have hL_pos : 0 < L := by linarith
  refine ⟨max 1000000 (Nat.ceil (Real.exp (40 * L))), fun n hn => ?_⟩
  have hn_big : 1000000 ≤ n := le_trans (le_max_left _ _) hn
  have hn_exp : Real.exp (40 * L) ≤ n :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (le_trans (le_max_right _ _) hn))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hlogn_ge : 40 * L ≤ Real.log n := (Real.le_log_iff_exp_le hn_pos).2 hn_exp
  set m : ℕ := Nat.sqrt n
  set b : ℕ := Nat.sqrt n
  have hmb : m * b ≤ n := by simpa [m, b] using Nat.sqrt_le n
  have hb_ge1000 : 1000 ≤ b := by rw [Nat.le_sqrt]; omega
  have hb_pos : 0 < b := by omega
  have hsqrt_le : Real.sqrt n / 2 ≤ (b : ℝ) := by
    have h1 : Real.sqrt n < (b : ℝ) + 1 := by
      rw [Real.sqrt_lt' (by positivity)]
      have h2 : n < (b + 1) * (b + 1) := Nat.lt_succ_sqrt n
      have h3 : (n : ℝ) < ((b + 1 : ℕ) : ℝ) ^ 2 := by
        rw [sq]; exact_mod_cast h2
      simpa using h3
    have hb1000 : (1000 : ℝ) ≤ b := Nat.cast_le.2 hb_ge1000
    linarith
  set k : ℕ := Nat.floor (Real.log n / (20 * L))
  have hk_ge2 : 2 ≤ k := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ (by positivity)]; push_cast; linarith
  have hk1 : 1 ≤ k := by omega
  have hk_le : (k : ℝ) ≤ Real.log n / (20 * L) := Nat.floor_le (by positivity)
  have hk_ge_half : Real.log n / (40 * L) ≤ (k : ℝ) := by
    have hfl : Real.log n / (20 * L) < (k : ℝ) + 1 := Nat.lt_floor_add_one (Real.log n / (20 * L))
    have hhalf : Real.log n / (40 * L) = (Real.log n / (20 * L)) / 2 := by ring
    have hk2' : (2 : ℝ) ≤ k := Nat.cast_le.2 hk_ge2
    linarith
  -- Show `32 * k ≤ b`
  have hlogn_le_sqrt : Real.log n ≤ 2 * Real.sqrt n := by
    have h1 : Real.log (Real.sqrt n) ≤ Real.sqrt n - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hn_pos)
    rw [Real.log_sqrt hn_pos.le] at h1
    linarith
  have h32kb : 32 * k ≤ b := by
    have h1 : (32 * k : ℝ) ≤ (b : ℝ) := by
      have hk_small : (k : ℝ) ≤ Real.log n / 180 :=
        hk_le.trans (div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith))
      linarith
    exact_mod_cast h1
  -- Obtain block distribution `D_blk` from `sbpn_vs_uniform`
  obtain ⟨D_blk, _, _, hD_blk_sb, hD_blk_adv⟩ := sbpn_vs_uniform (n := b) (k := k) hk1 h32kb
  set T_blk : ℝ := 2 * Real.sqrt (2 * (k : ℝ) * b)
  set w_max : ℕ := Nat.floor (((b : ℝ) - T_blk) / 2)
  have hT_le_b : T_blk ≤ (b : ℝ) := by
    have hsq : T_blk ^ 2 ≤ (b : ℝ) ^ 2 := by
      simp only [T_blk, mul_pow]
      rw [Real.sq_sqrt (by positivity)]
      have h32 : 32 * (k : ℝ) ≤ b := by exact_mod_cast h32kb
      nlinarith only [h32, Nat.cast_nonneg (α := ℝ) b]
    nlinarith only [hsq, show (0 : ℝ) ≤ T_blk by positivity, Nat.cast_nonneg (α := ℝ) b]
  have hevent_iff (y : BitString b) : T_blk ≤ signSum y ↔ weight y ≤ w_max := by
    rw [signSum_fin y]
    constructor
    · intro h
      refine Nat.le_floor ?_
      linarith
    · intro h
      have h1 : (weight y : ℝ) ≤ ((b : ℝ) - T_blk) / 2 :=
        (Nat.cast_le.2 h).trans (Nat.floor_le (by linarith))
      linarith
  let g_blk : BitString b → Bool := fun y => decide (weight y ≤ w_max)
  set D_blk_noisy := convolve D_blk (noiseDist (Fin b) ρ (by linarith) hρ1)
  set B₀ : PMF Bool := (uniformOfFintype (BitString b)).map g_blk
  set B₁ : PMF Bool := D_blk_noisy.map g_blk
  set Δ : ℝ := (ρ / 16384) ^ (2 * k)
  have hΔ_pos : 0 < Δ := by positivity
  have hgap : (B₀ true).toReal + Δ ≤ (B₁ true).toReal := by
    have hprob (P : PMF (BitString b)) :
        ((P.map g_blk) true).toReal =
          (P.toOuterMeasure {y : BitString b | T_blk ≤ signSum y}).toReal := by
      rw [toOuterMeasure_apply_toReal, PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ => by
          split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
      refine sum_congr rfl fun y _ => ?_
      simp only [g_blk, Set.mem_ofPred_eq, hevent_iff y]
      by_cases hy : weight y ≤ w_max <;> simp [hy]
    rw [hprob, hprob]
    exact hD_blk_adv ρ hρ0.le hρ1
  -- Show `3 ≤ m * Δ^2`
  have hmΔ : 3 ≤ (m : ℝ) * Δ ^ 2 := by
    have hinvΔ : Δ ^ 2 = Real.exp (-(4 * (k : ℝ) * L)) := by
      simp only [Δ, L, ← pow_mul]
      have h1 : ρ / 16384 = Real.exp (-Real.log (16384 / ρ)) := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      rw [h1, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    have h4kL : 4 * (k : ℝ) * L ≤ Real.log n / 5 := by
      have := (le_div_iff₀ (show (0 : ℝ) < 20 * L by positivity)).1 hk_le
      linarith
    have hΔ2_ge : (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ Δ ^ 2 := by
      rw [hinvΔ, Real.rpow_def_of_pos hn_pos]
      exact Real.exp_le_exp.2 (by linarith)
    have hn_rpow : (6 : ℝ) ≤ (n : ℝ) ^ (3 / 10 : ℝ) := by
      have h1 : (6 : ℝ) ^ 10 ≤ (n : ℝ) ^ 3 := by
        have h1000 : (1000000 : ℝ) ≤ n := by exact_mod_cast hn_big
        have : (6 : ℝ) ^ 10 = 60466176 := by norm_num
        nlinarith only [h1000, this, sq_nonneg ((n : ℝ) - 1000000)]
      have h2 : ((6 : ℝ) ^ 10) ^ ((1 : ℝ) / 10) ≤ ((n : ℝ) ^ 3) ^ ((1 : ℝ) / 10) :=
        Real.rpow_le_rpow (by positivity) h1 (by positivity)
      rw [← Real.rpow_natCast (6 : ℝ) 10, ← Real.rpow_mul (by norm_num), Nat.cast_ofNat,
        show (10 : ℝ) * (1 / 10) = 1 by norm_num, Real.rpow_one,
        ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul hn_pos.le, Nat.cast_ofNat,
        show (3 : ℝ) * (1 / 10) = 3 / 10 by norm_num] at h2
      exact h2
    have hm_ge : (n : ℝ) ^ (1 / 2 : ℝ) / 2 ≤ (m : ℝ) := by
      rw [← Real.sqrt_eq_rpow]; exact hsqrt_le
    calc (3 : ℝ) = 6 / 2 := by norm_num
      _ ≤ (n : ℝ) ^ (3 / 10 : ℝ) / 2 := by linarith
      _ = ((n : ℝ) ^ (1 / 2 : ℝ) / 2) * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
          rw [div_mul_eq_mul_div, ← Real.rpow_add hn_pos]; norm_num
      _ ≤ (m : ℝ) * Δ ^ 2 := mul_le_mul hm_ge hΔ2_ge (by positivity) (Nat.cast_nonneg m)
  set K : ℕ := Nat.ceil ((m : ℝ) * ((B₀ true).toReal + Δ / 2))
  let D := blockPadDist hmb D_blk
  refine ⟨D, m, b, w_max, K, hmb, hb_pos, ?_, ?_, ?_⟩
  · -- Small-bias bound: `((2 k) / (5 e b))^k ≤ n ^ (-(1 / 2400) * logb (2 / ρ) n)`
    refine (isSmallBias_blockPadDist hmb (by positivity) hD_blk_sb).mono ?_
    have hL_le : L ≤ 15 * Real.log (2 / ρ) := by
      have h2ρ_ge : (2 : ℝ) ≤ 2 / ρ := by rw [le_div_iff₀ hρ0]; linarith
      have hle : 16384 / ρ ≤ (2 / ρ) ^ 15 := by
        have h1 : (16384 : ℝ) = 2 ^ 14 := by norm_num
        calc 16384 / ρ = 2 ^ 14 / ρ := by rw [h1]
          _ ≤ 2 ^ 14 * (2 / ρ) := by
              rw [← mul_div_assoc]
              exact div_le_div_of_nonneg_right (by norm_num) hρ0.le
          _ ≤ (2 / ρ) ^ 14 * (2 / ρ) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two h2ρ_ge 14) (by positivity)
          _ = (2 / ρ) ^ 15 := by rw [← pow_succ]
      calc L ≤ Real.log ((2 / ρ) ^ 15) := Real.log_le_log (by positivity) hle
        _ = 15 * Real.log (2 / ρ) := by rw [Real.log_pow]; norm_num
    have hlog2ρ_pos : 0 < Real.log (2 / ρ) := Real.log_pos (by rw [one_lt_div hρ0]; linarith)
    have hbase : 2 * (k : ℝ) / (5 * Real.exp 1 * b) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have hlog_q : Real.log n ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 : Real.log ((n : ℝ) ^ (1 / 4 : ℝ)) ≤ (n : ℝ) ^ (1 / 4 : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos _)
        rw [Real.log_rpow hn_pos] at h1
        linarith
      have hk_small : (k : ℝ) ≤ Real.log n / 180 :=
        hk_le.trans (div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith))
      have hb_rpow : (n : ℝ) ^ (1 / 2 : ℝ) / 2 ≤ (b : ℝ) := by
        rw [← Real.sqrt_eq_rpow]; exact hsqrt_le
      have hden_ge : (5 * Real.exp 1 / 2) * (n : ℝ) ^ (1 / 2 : ℝ) ≤ 5 * Real.exp 1 * (b : ℝ) := by
        have : 0 < 5 * Real.exp 1 := by positivity
        nlinarith
      have hnum_le : 2 * (k : ℝ) ≤ (4 / 90 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by linarith
      calc 2 * (k : ℝ) / (5 * Real.exp 1 * (b : ℝ))
          ≤ ((4 / 90 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) /
              ((5 * Real.exp 1 / 2) * (n : ℝ) ^ (1 / 2 : ℝ)) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
        _ = (8 / (450 * Real.exp 1)) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
            have hdiv : (n : ℝ) ^ (1 / 4 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ) =
              (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
              rw [← Real.rpow_sub hn_pos]; norm_num
            rw [mul_div_mul_comm, hdiv]; ring
        _ ≤ 1 * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_one (by positivity)]; linarith [Real.exp_one_gt_d9]
        _ = (n : ℝ) ^ (-(1 / 4 : ℝ)) := one_mul _
    have hexp_ge : (1 / 2400 : ℝ) * Real.logb (2 / ρ) n ≤ (k : ℝ) / 4 := by
      rw [Real.logb]
      have h1 : Real.log n / (600 * Real.log (2 / ρ)) ≤ Real.log n / (40 * L) :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
      have h2 := h1.trans hk_ge_half
      have h3 : (1 / 2400 : ℝ) * (Real.log n / Real.log (2 / ρ)) =
          (Real.log n / (600 * Real.log (2 / ρ))) / 4 := by ring
      linarith
    calc (2 * (k : ℝ) / (5 * Real.exp 1 * b)) ^ k
        ≤ ((n : ℝ) ^ (-(1 / 4 : ℝ))) ^ k := pow_le_pow_left₀ (by positivity) hbase k
      _ = (n : ℝ) ^ (-((k : ℝ) / 4)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; ring
      _ ≤ (n : ℝ) ^ (-(1 / 2400 : ℝ) * Real.logb (2 / ρ) n) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
  · -- Width bound `(m + 1) * (b + 1) ≤ n ^ 2`
    rw [Fintype.card_prod, Fintype.card_fin]
    have hm_le : m + 1 ≤ n := by
      have : m * m ≤ n := Nat.sqrt_le n
      nlinarith only [this, hn_big, hb_ge1000]
    nlinarith only [hm_le]
  · -- Distinguishing advantage `≥ 1 / 3`
    simp_rw [thrThrProgram_eval hmb hb_pos w_max K]
    let T_out : (Fin m → Bool) → Bool := fun v => decide (#(univ.filter fun i => v i = true) < K)
    have hcomp (x : BitString n) :
        thrThrFun hmb w_max K x = T_out (fun i => g_blk (sliceBlock hmb x i)) := by
      simp only [thrThrFun_eq, T_out, g_blk, decide_eq_true_eq]
    have hpush (P_blk : PMF (BitString b)) :
        ∑ x : BitString n, (blockPadDist hmb P_blk x).toReal *
            bitVal ℝ (thrThrFun hmb w_max K x) =
        ∑ v : Fin m → Bool, (iid (P_blk.map g_blk) m v).toReal * bitVal ℝ (T_out v) := by
      simp_rw [hcomp]
      rw [iid_map, ← blockPadDist_map_sliceBlock hmb P_blk, PMF.map_comp]
      exact (sum_map_mul (blockPadDist hmb P_blk)
        (fun x i => g_blk (sliceBlock hmb x i)) (fun v => bitVal ℝ (T_out v))).symm
    have hU := hpush (uniformOfFintype (BitString b))
    rw [blockPadDist_uniform hmb] at hU
    have hD := hpush D_blk_noisy
    rw [convolve_blockPadDist_noiseDist hmb D_blk ρ (by linarith) hρ1]
    rw [hU, hD]
    exact iid_bool_threshold_boost B₀ B₁ hΔ_pos hgap hmΔ

/-- **Literal `log_{1/ρ} n` specialization of `cor:thr-thr-const-advant` on `ρ ∈ (0, 1 / 2]`**:
for `ρ ≤ 1 / 2`, `log (2 / ρ) ≤ 2 * log (1 / ρ)`, so the bias simplifies to
`n ^ (-(1 / 4800) * Real.logb (1 / ρ) n)`. -/
theorem thr_thr_const_advant_literal_half {ρ : ℝ} (hρ0 : 0 < ρ) (hρ_half : ρ ≤ 1 / 2) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ (D : PMF (BitString n)) (m b w_max K : ℕ) (hmb : m * b ≤ n) (hb : 0 < b),
        IsSmallBias ((n : ℝ) ^ (-(1 / 4800 : ℝ) * Real.logb (1 / ρ) n)) D ∧
        Fintype.card (Fin (m + 1) × Fin (b + 1)) ≤ n ^ 2 ∧
        (1 / 3 : ℝ) ≤
          (∑ x, ((uniformOfFintype (BitString n)) x).toReal *
            bitVal ℝ ((thrThrProgram hmb hb w_max K).eval x)) -
          (∑ x, (convolve D (noiseDist (Fin n) ρ (by linarith) (by linarith)) x).toReal *
            bitVal ℝ ((thrThrProgram hmb hb w_max K).eval x)) := by
  obtain ⟨N₀, hN₀⟩ := thr_thr_const_advant hρ0 (by linarith : ρ ≤ 1)
  refine ⟨max N₀ 2, fun n hn => ?_⟩
  obtain ⟨D, m, b, w_max, K, hmb, hb, hsb, hwidth, hadv⟩ := hN₀ n (le_trans (le_max_left _ _) hn)
  refine ⟨D, m, b, w_max, K, hmb, hb, hsb.mono ?_, hwidth, hadv⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_right _ _) hn)
  have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have h1ρ_ge2 : (2 : ℝ) ≤ 1 / ρ := by rw [le_div_iff₀ hρ0]; linarith
  have hlog1ρ_pos : 0 < Real.log (1 / ρ) := Real.log_pos (by linarith)
  have hlog2ρ_le : Real.log (2 / ρ) ≤ 2 * Real.log (1 / ρ) := by
    have h1 : 2 / ρ ≤ (1 / ρ) ^ 2 := by
      rw [sq, div_mul_div_comm, one_mul, div_le_div_iff₀ hρ0 (by positivity)]
      nlinarith
    calc Real.log (2 / ρ) ≤ Real.log ((1 / ρ) ^ 2) := Real.log_le_log (by positivity) h1
      _ = 2 * Real.log (1 / ρ) := by rw [Real.log_pow]; norm_num
  have hlogb_ge : Real.logb (1 / ρ) n / 2 ≤ Real.logb (2 / ρ) n := by
    rw [Real.logb, Real.logb, div_div, mul_comm (Real.log (1 / ρ)) 2]
    exact div_le_div_of_nonneg_left hlogn_nn (Real.log_pos (by rw [one_lt_div hρ0]; linarith))
      hlog2ρ_le
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

/-- **Counterexample to the literal `log_{1/ρ} n` exponent of `cor:thr-thr-const-advant` as
`ρ → 1⁻`**: for any `c > 0` and `n ≥ 2`, there exists `ρ ∈ (1 / 2, 1)` such that every
`n ^ (-c * Real.logb (1 / ρ) n)`-biased distribution `D` satisfies `𝔼[T(U)] - 𝔼[T(D · N_ρ)] < 1 / 3`
for EVERY Boolean function `T : BooleanFunction n` (by Vazirani's XOR lemma). -/
theorem thr_thr_rho_near_one_counterexample {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 2 ≤ n) :
    ∃ (ρ : ℝ) (_hρ0 : 0 < ρ) (hρ1 : ρ < 1),
      ∀ (D : PMF (BitString n)),
        IsSmallBias ((n : ℝ) ^ (-c * Real.logb (1 / ρ) n)) D →
        ∀ (T : BooleanFunction n),
          (∑ x, ((uniformOfFintype (BitString n)) x).toReal * bitVal ℝ (T x)) -
          (∑ x, (convolve D (noiseDist (Fin n) ρ (by linarith) hρ1.le) x).toReal *
            bitVal ℝ (T x)) < 1 / 3 := by
  have hn2 : (2 : ℝ) ≤ n := Nat.cast_le.2 hn
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by linarith)
  set M : ℝ := c * (Real.log n) ^ 2 / ((n : ℝ) * Real.log 2 + 1)
  have hM_pos : 0 < M := by positivity
  set ρ : ℝ := Real.exp (-min (1 / 2) (M / 2))
  have hmin_pos : 0 < min (1 / 2) (M / 2) := lt_min (by norm_num) (by positivity)
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.2 (by linarith)
  refine ⟨ρ, hρ0, hρ1, fun D hD T => ?_⟩
  have hlog1ρ : Real.log (1 / ρ) = min (1 / 2) (M / 2) := by
    simp only [ρ, one_div, Real.log_inv, Real.log_exp, neg_neg]
  have hlog1ρ_le : Real.log (1 / ρ) ≤ M / 2 := hlog1ρ ▸ min_le_right _ _
  have hlog1ρ_pos : 0 < Real.log (1 / ρ) := hlog1ρ ▸ hmin_pos
  have hε_lt : (n : ℝ) ^ (-c * Real.logb (1 / ρ) n) < (2 : ℝ) ^ (-(n : ℝ)) * (1 / 3) := by
    rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < n), Real.logb,
      Real.rpow_def_of_pos two_pos]
    have hexp_le : -((n : ℝ) * Real.log 2 + 2) ≥
      Real.log n * (-c * (Real.log n / Real.log (1 / ρ))) := by
      have h1 : (n : ℝ) * Real.log 2 + 1 = c * (Real.log n) ^ 2 / M := by
        simp only [M]; field_simp [hM_pos.ne', (show (n : ℝ) * Real.log 2 + 1 ≠ 0 by positivity)]
      have h2 : c * (Real.log n) ^ 2 / Real.log (1 / ρ) ≥ 2 * ((n : ℝ) * Real.log 2 + 1) := by
        have h3 : 2 * (c * (Real.log n) ^ 2 / M) ≤ c * (Real.log n) ^ 2 / Real.log (1 / ρ) := by
          rw [show 2 * (c * (Real.log n) ^ 2 / M) = c * (Real.log n) ^ 2 / (M / 2) by ring]
          exact div_le_div_of_nonneg_left (by positivity) hlog1ρ_pos hlog1ρ_le
        linarith
      have h4 : Real.log n * (-c * (Real.log n / Real.log (1 / ρ))) =
          -(c * (Real.log n) ^ 2 / Real.log (1 / ρ)) := by ring
      have hnlog2_nn : 0 ≤ (n : ℝ) * Real.log 2 := by positivity
      linarith
    calc Real.exp (Real.log n * (-c * (Real.log n / Real.log (1 / ρ))))
        ≤ Real.exp (-((n : ℝ) * Real.log 2 + 2)) := Real.exp_le_exp.2 hexp_le
      _ = Real.exp (Real.log 2 * -(n : ℝ)) * Real.exp (-2) := by
          rw [← Real.exp_add]; congr 1; ring
      _ < Real.exp (Real.log 2 * -(n : ℝ)) * (1 / 3) := by
          refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
          rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num), one_div, inv_inv]
          have he : 2.7 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have : (3 : ℝ) < Real.exp 1 ^ 2 := by nlinarith only [he]
          rwa [← Real.exp_nat_mul, show (2 : ℕ) * (1 : ℝ) = 2 by norm_num] at this
  have hDn_sb : IsSmallBias ((n : ℝ) ^ (-c * Real.logb (1 / ρ) n))
      (convolve D (noiseDist (Fin n) ρ (by linarith) hρ1.le)) :=
    IsSmallBias.convolve_left hD _
  have htv := hDn_sb.dist_uniform_le
  have hdiff : |(∑ x, ((uniformOfFintype (BitString n)) x).toReal * bitVal ℝ (T x)) -
      (∑ x, (convolve D (noiseDist (Fin n) ρ (by linarith) hρ1.le) x).toReal * bitVal ℝ (T x))| ≤
      dist (convolve D (noiseDist (Fin n) ρ (by linarith) hρ1.le))
        (uniformOfFintype (BitString n)) := by
    rw [dist_comm, dist_eq]
    have hsum : (∑ x, ((uniformOfFintype (BitString n)) x).toReal * bitVal ℝ (T x)) -
        (∑ x, (convolve D (noiseDist (Fin n) ρ (by linarith) hρ1.le) x).toReal * bitVal ℝ (T x)) =
        ∑ x, (((uniformOfFintype (BitString n)) x).toReal -
          (convolve D (noiseDist (Fin n) ρ (by linarith) hρ1.le) x).toReal) * bitVal ℝ (T x) := by
      rw [← sum_sub_distrib]; refine sum_congr rfl fun x _ => by ring
    -- Standard TV bound for `[0, 1]`-valued functions: `|𝔼_P[g] - 𝔼_Q[g]| ≤ dist P Q`
    have h0 : ∑ x, (((uniformOfFintype (BitString n)) x).toReal -
        (convolve D (noiseDist (Fin n) ρ (by linarith) hρ1.le) x).toReal) * (1 / 2 : ℝ) = 0 := by
      rw [← sum_mul, sum_sub_distrib, sum_toReal, sum_toReal, sub_self, zero_mul]
    rw [hsum]
    have hshift : ∑ x, (((uniformOfFintype (BitString n)) x).toReal -
        (convolve D (noiseDist (Fin n) ρ (by linarith) hρ1.le) x).toReal) * bitVal ℝ (T x) =
        ∑ x, (((uniformOfFintype (BitString n)) x).toReal -
          (convolve D (noiseDist (Fin n) ρ (by linarith) hρ1.le) x).toReal) *
          (bitVal ℝ (T x) - 1 / 2) := by
      have : ∑ x, (((uniformOfFintype (BitString n)) x).toReal -
          (convolve D (noiseDist (Fin n) ρ (by linarith) hρ1.le) x).toReal) *
          (bitVal ℝ (T x) - 1 / 2) =
          (∑ x, (((uniformOfFintype (BitString n)) x).toReal -
            (convolve D (noiseDist (Fin n) ρ (by linarith) hρ1.le) x).toReal) * bitVal ℝ (T x)) -
          (∑ x, (((uniformOfFintype (BitString n)) x).toReal -
            (convolve D (noiseDist (Fin n) ρ (by linarith) hρ1.le) x).toReal) * (1 / 2 : ℝ)) := by
        rw [← sum_sub_distrib]; refine sum_congr rfl fun x _ => by ring
      linarith
    rw [hshift]
    calc |∑ x, (((uniformOfFintype (BitString n)) x).toReal -
            (convolve D (noiseDist (Fin n) ρ (by linarith) hρ1.le) x).toReal) *
            (bitVal ℝ (T x) - 1 / 2)|
        ≤ ∑ x, |(((uniformOfFintype (BitString n)) x).toReal -
            (convolve D (noiseDist (Fin n) ρ (by linarith) hρ1.le) x).toReal) *
            (bitVal ℝ (T x) - 1 / 2)| := abs_sum_le_sum_abs _ _
      _ = (∑ x, |((uniformOfFintype (BitString n)) x).toReal -
            (convolve D (noiseDist (Fin n) ρ (by linarith) hρ1.le) x).toReal|) / 2 := by
          rw [sum_div]
          refine sum_congr rfl fun x _ => ?_
          rw [abs_mul]
          have hb : |bitVal ℝ (T x) - 1 / 2| = 1 / 2 := by cases T x <;> norm_num [bitVal]
          rw [hb]; ring
  have hsqrt_le : Real.sqrt ((2 : ℝ) ^ n - 1) ≤ (2 : ℝ) ^ n := by
    have h1 : (2 : ℝ) ^ n - 1 ≤ ((2 : ℝ) ^ n) ^ 2 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ one_le_two
      nlinarith
    exact Real.sqrt_le_iff.2 ⟨by positivity, h1⟩
  have hdist_lt : dist (convolve D (noiseDist (Fin n) ρ (by linarith) hρ1.le))
      (uniformOfFintype (BitString n)) < 1 / 3 := by
    calc _ ≤ Real.sqrt ((2 : ℝ) ^ Fintype.card (Fin n) - 1) *
              (n : ℝ) ^ (-c * Real.logb (1 / ρ) n) / 2 := htv
      _ = Real.sqrt ((2 : ℝ) ^ n - 1) * (n : ℝ) ^ (-c * Real.logb (1 / ρ) n) / 2 := by
          simp [Fintype.card_fin]
      _ ≤ (2 : ℝ) ^ n * (n : ℝ) ^ (-c * Real.logb (1 / ρ) n) / 2 := by
          gcongr
      _ < (2 : ℝ) ^ n * ((2 : ℝ) ^ (-(n : ℝ)) * (1 / 3)) / 2 := by
          gcongr
      _ = 1 / 6 := by
          rw [← Real.rpow_natCast (2 : ℝ) n, ← mul_assoc, ← Real.rpow_add two_pos,
            add_neg_cancel, Real.rpow_zero]; norm_num
      _ < 1 / 3 := by norm_num
  exact (le_abs_self _).trans_lt (hdiff.trans_lt hdist_lt)

/-! ### Corollary `cor:ac0-const-advant` -/

/-- **Corollary (`cor:ac0-const-advant`)**: for every `ρ ∈ (0, 1]`, there exists a constant
`c_ρ > 0` and a universal circuit-size exponent `C_sz : ℕ` (independent of `n` and `ρ`) such that
for all sufficiently large `n`, there is a `n ^ (-c_ρ * Real.logb 2 (Real.logb 2 n))`-biased
distribution `D` on `BitString n` and an unbounded fan-in circuit `C` of AND/OR depth at most `3`
(total depth at most `4`) and size at most `n ^ C_sz` satisfying
`𝔼[C(U)] - 𝔼[C(D · N_ρ)] ≥ 1 / 3`. -/
theorem ac0_const_advant :
    ∃ C_sz : ℕ, ∀ {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1),
      ∃ (c_ρ : ℝ) (_hc : 0 < c_ρ) (N₀ : ℕ), ∀ n : ℕ, N₀ ≤ n →
        ∃ (D : PMF (BitString n)) (C : Circuit Unbounded.signature n 1),
          IsSmallBias ((n : ℝ) ^ (-c_ρ * Real.logb 2 (Real.logb 2 n))) D ∧
          C.depthWith Unbounded.andOrCost ≤ 3 ∧
          C.depth ≤ 4 ∧
          C.size ≤ n ^ C_sz ∧
          (1 / 3 : ℝ) ≤
            (∑ x, ((uniformOfFintype (BitString n)) x).toReal *
              bitVal ℝ (C.eval Unbounded.interpretation x 0)) -
            (∑ x, (convolve D (noiseDist (Fin n) ρ (by linarith) hρ1) x).toReal *
              bitVal ℝ (C.eval Unbounded.interpretation x 0)) := by
  classical
  obtain ⟨C_LR, hC_LR_pos, hLR⟩ := AltFormula.exists_of_isSymmetric_depth_three
  refine ⟨Nat.ceil (2 * C_LR) + 2, fun {ρ} hρ0 hρ1 => ?_⟩
  set α₀ : ℝ := 1 / (5 * Real.exp 1)
  have hα₀_pos : 0 < α₀ := by positivity
  set α : ℝ := α₀ * ρ ^ 2
  have hα_pos : 0 < α := by positivity
  have hα_le5e : α ≤ 1 / (5 * Real.exp 1) :=
    mul_le_of_le_one_right hα₀_pos.le (pow_le_one₀ hρ0.le hρ1)
  have hα_lt1 : α ≤ 1 := hα_le5e.trans (by
    rw [div_le_one (by positivity)]; linarith [Real.exp_one_gt_d9])
  set c_ρ : ℝ := α / 256
  have hc_pos : 0 < c_ρ := by positivity
  set L₀ : ℝ := max 1000 (1024 / α)
  refine ⟨c_ρ, hc_pos, Nat.ceil ((2 : ℝ) ^ L₀), fun n hn => ?_⟩
  have hn_rpow : (2 : ℝ) ^ L₀ ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.2 hn)
  have hL₀_ge : 1000 ≤ L₀ := le_max_left _ _
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn_rpow
  have hlog2n_ge : L₀ ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hn_pos]
    exact hn_rpow
  have hlog2n_ge1000 : 1000 ≤ Real.logb 2 n := hL₀_ge.trans hlog2n_ge
  have hlog2n_ge_α : 1024 / α ≤ Real.logb 2 n := (le_max_right _ _).trans hlog2n_ge
  have hlog2n_pos : 0 < Real.logb 2 n := by linarith
  have hn_ge4 : 4 ≤ n := by
    have h1 : (4 : ℝ) ≤ (2 : ℝ) ^ L₀ := by
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ L₀ := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    exact_mod_cast (h1.trans hn_rpow)
  -- Block length `b = ⌈(log₂ n)^2⌉` and parameter `k = ⌊(α / 128) * log₂ n⌋`
  set b : ℕ := Nat.ceil ((Real.logb 2 n) ^ 2)
  set k : ℕ := Nat.floor ((α / 128) * Real.logb 2 n)
  have hb_ge_sq : (Real.logb 2 n) ^ 2 ≤ (b : ℝ) := Nat.le_ceil _
  have hb_le_sq1 : (b : ℝ) ≤ (Real.logb 2 n) ^ 2 + 1 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ (Real.logb 2 n) ^ 2 by positivity)
    linarith
  have hb_ge16 : 16 ≤ b := by
    have h1 : (16 : ℝ) ≤ (b : ℝ) := by nlinarith only [hb_ge_sq, hlog2n_ge1000]
    exact_mod_cast h1
  have hk_ge8 : 8 ≤ k := by
    refine Nat.le_floor ?_
    rw [Nat.cast_ofNat]
    have h1 : (8 : ℝ) = (α / 128) * (1024 / α) := by field_simp [hα_pos.ne']; ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left hlog2n_ge_α (by positivity)
  have hk1 : 1 ≤ k := by omega
  have hk_le : (k : ℝ) ≤ (α / 128) * Real.logb 2 n := Nat.floor_le (by positivity)
  have hk_ge_half : (α / 256) * Real.logb 2 n ≤ (k : ℝ) := by
    have hfl : (α / 128) * Real.logb 2 n < (k : ℝ) + 1 :=
      Nat.lt_floor_add_one ((α / 128) * Real.logb 2 n)
    have hhalf : (α / 256) * Real.logb 2 n = ((α / 128) * Real.logb 2 n) / 2 := by ring
    have hk8' : (8 : ℝ) ≤ k := Nat.cast_le.2 hk_ge8
    linarith only [hfl, hhalf, hk8']
  have h4kb : 4 * k ≤ b := by
    have h1 : 4 * (k : ℝ) ≤ (b : ℝ) := by
      nlinarith only [hk_le, hb_ge_sq, hlog2n_ge1000, hα_lt1, hα_pos]
    exact_mod_cast h1
  -- Threshold `T = √(16 k b / α)`
  set T : ℝ := Real.sqrt (16 * (k : ℝ) * b / α)
  have hT_sq : T ^ 2 = 16 * (k : ℝ) * b / α := Real.sq_sqrt (by positivity)
  have hT_ge : 2 * Real.sqrt ((2 * k : ℝ) * ((b : ℝ) - 2 * k)) ≤ T := by
    have h1 : (2 * Real.sqrt ((2 * k : ℝ) * ((b : ℝ) - 2 * k))) ^ 2 ≤ T ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by
        have h2k : (2 * k : ℝ) ≤ b := by exact_mod_cast (by omega : 2 * k ≤ b)
        nlinarith only [h2k, Nat.cast_nonneg (α := ℝ) k]), hT_sq]
      have hdiv : 8 * (k : ℝ) * b ≤ 16 * (k : ℝ) * b / α := by
        rw [le_div_iff₀ hα_pos]
        have hkb : 0 ≤ (k : ℝ) * b := by positivity
        nlinarith only [hkb, hα_lt1]
      have hk2_nn : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
      nlinarith only [hdiv, hk2_nn]
    nlinarith only [h1, show 0 ≤ T by positivity,
      show 0 ≤ 2 * Real.sqrt ((2 * k : ℝ) * ((b : ℝ) - 2 * k)) by positivity]
  have hT_le_half : T ≤ (b : ℝ) / 2 := by
    have h1 : T ^ 2 ≤ ((b : ℝ) / 2) ^ 2 := by
      rw [hT_sq]
      have h16k : 16 * (k : ℝ) / α ≤ Real.logb 2 n / 8 := by
        rw [div_le_iff₀ hα_pos]; linarith only [hk_le]
      have hlog_le : Real.logb 2 n ≤ (b : ℝ) / 2 := by
        nlinarith only [hb_ge_sq, hlog2n_ge1000]
      have hmul : 16 * (k : ℝ) * b / α = (16 * (k : ℝ) / α) * b := by ring
      rw [hmul]
      nlinarith only [h16k, hlog_le, Nat.cast_nonneg (α := ℝ) b]
    nlinarith only [h1, show 0 ≤ T by positivity, Nat.cast_nonneg (α := ℝ) b]
  -- Block distribution `D_blk := distAlpha b k`
  let D_blk := distAlpha b k hk1 (by omega) α₀ hα₀_pos.le le_rfl
  let D_blk_noisy := convolve D_blk (noiseDist (Fin b) ρ (by linarith) hρ1)
  have hD_blk_noisy_eq : D_blk_noisy = distAlpha b k hk1 (by omega) α hα_pos.le hα_le5e :=
    convolve_distAlpha_noiseDist hk1 (by omega) hα₀_pos.le le_rfl hρ0.le hρ1
  set E_blk : Set (BitString b) := {y | T ≤ signSum y}
  set p₀ : ℝ := ((uniformOfFintype (BitString b)).toOuterMeasure E_blk).toReal
  set p₁ : ℝ := (D_blk_noisy.toOuterMeasure E_blk).toReal
  -- Upper bound `p₀ ≤ 1 / 6` via Hoeffding
  have hp₀_le : p₀ ≤ 1 / 6 := by
    have hhoeff := card_filter_le_abs_sum_mul_signVal_le (fun _ : Fin b => (1 : ℝ))
      (t := T) (by positivity)
    have hsum1 : ∑ _j : Fin b, (1 : ℝ) ^ 2 = b := by simp
    have hsub : (univ.filter fun y : BitString b => y ∈ E_blk) ⊆
        univ.filter fun y : BitString b => T ≤ |∑ j : Fin b, (1 : ℝ) * signVal (y j)| := by
      intro y hy
      rw [mem_filter] at hy ⊢
      refine ⟨mem_univ _, ?_⟩
      simp only [one_mul]
      exact (hy.2 : T ≤ signSum y).trans (le_abs_self _)
    have hp₀_eq : p₀ = (#(univ.filter fun y : BitString b => y ∈ E_blk) : ℝ) / (2 : ℝ) ^ b := by
      simp only [p₀]
      rw [toOuterMeasure_apply_toReal, ← sum_filter]
      simp only [uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
        Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
        sum_const, nsmul_eq_mul, div_eq_mul_inv]
    have hb_pos_r : (0 : ℝ) < b := Nat.cast_pos.2 (by omega)
    rw [hp₀_eq, div_le_iff₀ (by positivity)]
    have hcard_le : (#(univ.filter fun y : BitString b => y ∈ E_blk) : ℝ) ≤
        2 * (2 : ℝ) ^ b * Real.exp (-(T ^ 2 / (2 * (b : ℝ)))) := by
      calc _ ≤ (#(univ.filter fun y : BitString b =>
                T ≤ |∑ j : Fin b, (1 : ℝ) * signVal (y j)|) : ℝ) :=
              Nat.cast_le.2 (card_le_card hsub)
        _ ≤ 2 * (2 : ℝ) ^ Fintype.card (Fin b) * Real.exp (-(T ^ 2 / (2 * ∑ _j : Fin b,
          (1 : ℝ) ^ 2))) :=
            hhoeff
        _ = 2 * (2 : ℝ) ^ b * Real.exp (-(T ^ 2 / (2 * (b : ℝ)))) := by
            rw [Fintype.card_fin, hsum1]
    refine hcard_le.trans ?_
    have hexp_ge : (12 : ℝ) ≤ Real.exp (T ^ 2 / (2 * (b : ℝ))) := by
      have harg : (12 : ℝ) ≤ T ^ 2 / (2 * (b : ℝ)) := by
        rw [hT_sq, div_div]
        have h1 : 16 * (k : ℝ) * b / (α * (2 * (b : ℝ))) = 8 * (k : ℝ) / α := by
          field_simp [hb_pos_r.ne', hα_pos.ne']; ring
        rw [h1, le_div_iff₀ hα_pos]
        have hk8' : (8 : ℝ) ≤ k := Nat.cast_le.2 hk_ge8
        nlinarith only [hk8', hα_lt1]
      linarith only [harg, Real.add_one_le_exp (T ^ 2 / (2 * (b : ℝ)))]
    have h2exp : 2 * Real.exp (-(T ^ 2 / (2 * (b : ℝ)))) ≤ 1 / 6 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
      linarith only [hexp_ge]
    have h2b : (0 : ℝ) ≤ (2 : ℝ) ^ b := by positivity
    calc 2 * (2 : ℝ) ^ b * Real.exp (-(T ^ 2 / (2 * (b : ℝ))))
        = (2 * Real.exp (-(T ^ 2 / (2 * (b : ℝ))))) * (2 : ℝ) ^ b := by ring
      _ ≤ (1 / 6 : ℝ) * (2 : ℝ) ^ b := mul_le_mul_of_nonneg_right h2exp h2b
  -- Lower bound `p₀ ≥ (1 / 50) * n^(-1 / 4)` via `prob_uniform_signSum_ge_ge`
  have hp₀_ge : (1 / 50 : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ p₀ := by
    have hU_lb := prob_uniform_signSum_ge_ge hb_ge16 (by positivity) hT_le_half
    refine le_trans ?_ hU_lb
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hb_pos_r : (0 : ℝ) < b := Nat.cast_pos.2 (by omega)
    have hexp_eq : -(2 * T ^ 2 / (b : ℝ)) = -(32 * (k : ℝ) / α) := by
      rw [hT_sq]; field_simp [hb_pos_r.ne', hα_pos.ne']; ring
    have h32k : 32 * (k : ℝ) / α ≤ (1 / 4 : ℝ) * Real.logb 2 n := by
      rw [div_le_iff₀ hα_pos]; linarith only [hk_le]
    have hn_eq : (n : ℝ) ^ (-(1 / 4 : ℝ)) = (2 : ℝ) ^ (-(1 / 4 : ℝ) * Real.logb 2 n) := by
      conv_lhs => rw [← Real.rpow_logb two_pos one_lt_two.ne' hn_pos]
      rw [← Real.rpow_mul zero_le_two]; congr 1; ring
    rw [hn_eq, hexp_eq]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [h32k])
  have hp₀_pos : 0 < p₀ := lt_of_lt_of_le (by positivity) hp₀_ge
  -- Multiplicative boost `12 * p₀ ≤ p₁` via `distAlpha_tail_ge`
  have hp₁_ge : 12 * p₀ ≤ p₁ := by
    have htail := distAlpha_tail_ge hk1 h4kb hα_pos.le hα_le5e hT_ge
    rw [← hD_blk_noisy_eq] at htail
    have hb_pos_r : (0 : ℝ) < b := Nat.cast_pos.2 (by omega)
    have hratio : α * T ^ 2 / (8 * (k : ℝ) * b) = 2 := by
      rw [hT_sq]; field_simp [hα_pos.ne', hb_pos_r.ne', (show (k : ℝ) ≠ 0 by positivity)]; ring
    rw [hratio] at htail
    have h2k : (11 : ℝ) ≤ (2 : ℝ) ^ k := by
      calc (11 : ℝ) ≤ (2 : ℝ) ^ 8 := by norm_num
        _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ one_le_two hk_ge8
    have : 12 * p₀ ≤ p₀ * (1 + (2 : ℝ) ^ k) := by nlinarith only [h2k, hp₀_pos]
    exact this.trans htail
  -- Number of blocks `r := ⌊1 / (3 * p₀)⌋`
  set r : ℕ := Nat.floor (1 / (3 * p₀))
  have hr_ge2 : 2 ≤ r := by
    refine Nat.le_floor ?_
    rw [Nat.cast_ofNat, le_div_iff₀ (by positivity)]; linarith only [hp₀_le]
  have hr_le : (r : ℝ) ≤ 1 / (3 * p₀) := Nat.floor_le (by positivity)
  have hr_ge_half : 1 / (6 * p₀) ≤ (r : ℝ) := by
    have hfl : 1 / (3 * p₀) < (r : ℝ) + 1 := Nat.lt_floor_add_one (1 / (3 * p₀))
    have h1 : (2 : ℝ) ≤ 1 / (3 * p₀) := by rw [le_div_iff₀ (by positivity)]; linarith only [hp₀_le]
    have h2 : 1 / (6 * p₀) = (1 / (3 * p₀)) / 2 := by ring
    linarith only [hfl, h1, h2]
  -- Show `r * b ≤ n`
  have hrb : r * b ≤ n := by
    have h1 : (r : ℝ) * (b : ℝ) ≤ n := by
      have hr_ub : (r : ℝ) ≤ 17 * (n : ℝ) ^ (1 / 4 : ℝ) := by
        calc (r : ℝ) ≤ 1 / (3 * p₀) := hr_le
          _ ≤ 1 / (3 * ((1 / 50 : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ)))) :=
              div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hp₀_ge])
          _ = (50 / 3 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
              rw [Real.rpow_neg hn_pos.le]; field_simp [(Real.rpow_pos_of_pos hn_pos _).ne']
          _ ≤ 17 * (n : ℝ) ^ (1 / 4 : ℝ) := by
              have hnn : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
              nlinarith only [hnn]
      -- `log₂ n ≤ 6 * n^(1/4)` so `b ≤ (log₂ n)^2 + 1 ≤ 37 * n^(1/2)`
      have hlog2_le : Real.logb 2 n ≤ 6 * (n : ℝ) ^ (1 / 4 : ℝ) := by
        have h1' : Real.log ((n : ℝ) ^ (1 / 4 : ℝ)) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
          linarith only [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 4))]
        rw [Real.log_rpow hn_pos] at h1'
        rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
        have hlog2_gt : (2 / 3 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
        have hnn : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
        nlinarith only [h1', hlog2_gt, hnn]
      have hb_ub : (b : ℝ) ≤ 37 * (n : ℝ) ^ (1 / 2 : ℝ) := by
        have hsq : (Real.logb 2 n) ^ 2 ≤ 36 * (n : ℝ) ^ (1 / 2 : ℝ) := by
          calc (Real.logb 2 n) ^ 2 ≤ (6 * (n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
                pow_le_pow_left₀ hlog2n_pos.le hlog2_le 2
            _ = 36 * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by ring
            _ = 36 * (n : ℝ) ^ (1 / 2 : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        have h1le : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
          Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
        linarith only [hb_le_sq1, hsq, h1le]
      have hn14_ge : (629 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
        have h1' : (2 : ℝ) ^ (1000 : ℝ) ≤ (n : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le one_le_two hL₀_ge).trans hn_rpow
        have h2' : ((2 : ℝ) ^ (1000 : ℝ)) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h1' (by norm_num)
        rw [← Real.rpow_mul zero_le_two, show (1000 : ℝ) * (1 / 4) = ((250 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast] at h2'
        have h629 : (629 : ℝ) ≤ (2 : ℝ) ^ 250 := by
          calc (629 : ℝ) ≤ (2 : ℝ) ^ 10 := by norm_num
            _ ≤ (2 : ℝ) ^ 250 := pow_le_pow_right₀ one_le_two (by omega)
        linarith only [h629, h2']
      calc (r : ℝ) * (b : ℝ)
          ≤ (17 * (n : ℝ) ^ (1 / 4 : ℝ)) * (37 * (n : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul hr_ub hb_ub (Nat.cast_nonneg b) (by positivity)
        _ = 629 * (n : ℝ) ^ (3 / 4 : ℝ) := by
            rw [show (17 * (n : ℝ) ^ (1 / 4 : ℝ)) * (37 * (n : ℝ) ^ (1 / 2 : ℝ)) =
              629 * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) by ring,
              ← Real.rpow_add hn_pos]; norm_num
        _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right hn14_ge (by positivity)
        _ = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
    exact_mod_cast h1
  -- Construct depth-3 alternating formula for `∀ i : Fin r, signSum (sliceBlock x i) < T`
  let g_blk : BooleanFunction b := fun y => decide (signSum y < T)
  have hg_sym : g_blk.IsSymmetric := by
    intro y₁ y₂ hy
    simp only [g_blk, signSum_fin, hy]
  obtain ⟨φ, hφ_size, hφ_eval⟩ := hLR b (by omega) g_blk hg_sym .and
  let Φ : AltFormula n 3 :=
    AltFormula.merge fun i : Fin r =>
      AltFormula.mapInputs (fun j : Fin b => (blockPos hrb i j, true)) φ
  have hΦ_eval (x : BitString n) :
      AltFormula.eval .and Φ x = decide (∀ i : Fin r, g_blk (sliceBlock hrb x i) = true) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, AltFormula.eval_merge_and]
    refine forall_congr' fun i => ?_
    rw [AltFormula.eval_mapInputs, hφ_eval]
    have hfun : (fun j : Fin b => Logic.PL.Literal.eval x (blockPos hrb i j, true)) =
        sliceBlock hrb x i := by
      funext j; simp [Logic.PL.Literal.eval, sliceBlock_apply]
    rw [hfun]
  obtain ⟨C, hC_comp, hC_dw, hC_d, hC_sz⟩ := AltFormula.exists_circuit .and Φ
  let D := blockPadDist hrb D_blk
  refine ⟨D, C, ?_, hC_dw, hC_d, ?_, ?_⟩
  · -- Small-bias bound: `((2 k) / (5 e b))^k ≤ n ^ (-c_ρ * log₂ (log₂ n))`
    have hD_blk_sb : IsSmallBias ((2 * (k : ℝ) / (5 * Real.exp 1 * b)) ^ k) D_blk := by
      have hsb := distAlpha_isSmallBias_pow (n := b) (k := k) hk1 (by omega) hα₀_pos.le le_rfl
      have heq : 2 * (k : ℝ) * α₀ / b = 2 * (k : ℝ) / (5 * Real.exp 1 * b) := by
        simp only [α₀]; field_simp [(Real.exp_pos 1).ne']
      rwa [heq] at hsb
    refine (isSmallBias_blockPadDist hrb (by positivity) hD_blk_sb).mono ?_
    have hbase : 2 * (k : ℝ) / (5 * Real.exp 1 * b) ≤ (Real.logb 2 n)⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (2 : ℝ) * (k : ℝ) ≤ Real.logb 2 n := by
        nlinarith only [hk_le, hα_lt1, hlog2n_pos]
      have h2 : (Real.logb 2 n)⁻¹ * (5 * Real.exp 1 * (b : ℝ)) ≥
          (5 * Real.exp 1) * Real.logb 2 n := by
        rw [show (Real.logb 2 n)⁻¹ * (5 * Real.exp 1 * (b : ℝ)) =
          (5 * Real.exp 1) * ((b : ℝ) / Real.logb 2 n) by ring]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [le_div_iff₀ hlog2n_pos, ← sq]; exact hb_ge_sq
      have he : 2 < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      nlinarith only [h1, h2, he, hlog2n_pos]
    have hloglog_pos : 0 < Real.logb 2 (Real.logb 2 n) :=
      Real.logb_pos one_lt_two (by linarith only [hlog2n_ge1000])
    calc (2 * (k : ℝ) / (5 * Real.exp 1 * b)) ^ k
        ≤ ((Real.logb 2 n)⁻¹) ^ k := pow_le_pow_left₀ (by positivity) hbase k
      _ = (2 : ℝ) ^ (-((k : ℝ) * Real.logb 2 (Real.logb 2 n))) := by
          conv_lhs =>
            rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity),
              ← Real.rpow_logb two_pos one_lt_two.ne' hlog2n_pos,
              ← Real.rpow_mul zero_le_two]
          congr 1; ring
      _ ≤ (2 : ℝ) ^ (-(c_ρ * Real.logb 2 n * Real.logb 2 (Real.logb 2 n))) := by
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          have hck : c_ρ * Real.logb 2 n ≤ (k : ℝ) := hk_ge_half
          nlinarith only [hck, hloglog_pos]
      _ = (n : ℝ) ^ (-c_ρ * Real.logb 2 (Real.logb 2 n)) := by
          conv_rhs =>
            arg 1
            rw [← Real.rpow_logb two_pos one_lt_two.ne' hn_pos]
          rw [← Real.rpow_mul zero_le_two]; congr 1; ring
  · -- Circuit size `C.size ≤ n ^ (⌈2 C_LR⌉ + 2)`
    have hΦ_sz : Φ.size ≤ 1 + r * φ.size := by
      refine (AltFormula.size_merge_le _).trans ?_
      simp [AltFormula.size_mapInputs]
    have hsqrt_b : Real.sqrt (b : ℝ) ≤ 2 * Real.logb 2 n := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith only [hb_le_sq1, hlog2n_ge1000]
    have hφ_r : (φ.size : ℝ) ≤ (n : ℝ) ^ (2 * C_LR) := by
      refine hφ_size.trans ?_
      conv_rhs => rw [← Real.rpow_logb two_pos one_lt_two.ne' hn_pos]
      rw [← Real.rpow_mul zero_le_two]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith only [hsqrt_b, hC_LR_pos])
    have hφ_nat : (φ.size : ℝ) ≤ (n : ℝ) ^ (Nat.ceil (2 * C_LR)) := by
      refine hφ_r.trans ?_
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (Nat.le_ceil _)
    have hr_le_n : r ≤ n := by
      have : r * 1 ≤ r * b := Nat.mul_le_mul_left r (by omega)
      omega
    have hsz_r : (C.size : ℝ) ≤ (n : ℝ) ^ (Nat.ceil (2 * C_LR) + 2) := by
      rw [hC_sz]
      have h1 : (Φ.size : ℝ) ≤ 1 + (r : ℝ) * (φ.size : ℝ) := by exact_mod_cast hΦ_sz
      have hrn : (r : ℝ) ≤ n := Nat.cast_le.2 hr_le_n
      have hn4 : (4 : ℝ) ≤ n := Nat.cast_le.2 hn_ge4
      have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ (Nat.ceil (2 * C_LR)) :=
        one_le_pow₀ (by linarith only [hn4])
      calc ((Φ.size + n : ℕ) : ℝ)
          = (Φ.size : ℝ) + n := Nat.cast_add _ _
        _ ≤ 1 + (r : ℝ) * (φ.size : ℝ) + n := by linarith only [h1]
        _ ≤ 1 + (n : ℝ) * (n : ℝ) ^ (Nat.ceil (2 * C_LR)) + n := by
            have hmul := mul_le_mul hrn hφ_nat (Nat.cast_nonneg _) (by positivity)
            linarith only [hmul]
        _ ≤ (n : ℝ) ^ (Nat.ceil (2 * C_LR) + 2) := by
            rw [pow_add, pow_two]
            have hnn : 4 * (n : ℝ) ≤ (n : ℝ) * (n : ℝ) := by nlinarith only [hn4]
            have h1' : (n : ℝ) ^ (Nat.ceil (2 * C_LR)) * (4 * (n : ℝ)) ≤
                (n : ℝ) ^ (Nat.ceil (2 * C_LR)) * ((n : ℝ) * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hnn (by linarith only [hpow1])
            nlinarith only [hn4, hpow1, h1']
    exact_mod_cast hsz_r
  · -- Distinguishing advantage `𝔼[C(U)] - 𝔼[C(D · N_ρ)] ≥ 1 / 3`
    have hC_eval (x : BitString n) :
        C.eval Unbounded.interpretation x 0 =
          decide (∀ i : Fin r, g_blk (sliceBlock hrb x i) = true) := by
      have := congrFun (hC_comp x) 0
      simpa [single, hΦ_eval x] using this
    have hall_prob (P_blk : PMF (BitString b)) :
        ∑ x : BitString n, (blockPadDist hrb P_blk x).toReal *
            bitVal ℝ (C.eval Unbounded.interpretation x 0) =
        (1 - (P_blk.toOuterMeasure E_blk).toReal) ^ r := by
      simp_rw [hC_eval]
      have hmap := sum_map_mul (blockPadDist hrb P_blk)
        (fun x i => g_blk (sliceBlock hrb x i))
        (fun v : Fin r → Bool => bitVal ℝ (decide (∀ i : Fin r, v i = true)))
      have hdist_eq : (blockPadDist hrb P_blk).map (fun x i => g_blk (sliceBlock hrb x i)) =
          iid (P_blk.map g_blk) r := by
        rw [iid_map, ← blockPadDist_map_sliceBlock hrb P_blk, PMF.map_comp]; rfl
      rw [hdist_eq] at hmap
      rw [← hmap]
      have hsingle : ∑ v : Fin r → Bool, (iid (P_blk.map g_blk) r v).toReal *
          bitVal ℝ (decide (∀ i : Fin r, v i = true)) =
          (iid (P_blk.map g_blk) r (fun _ => true)).toReal := by
        rw [sum_eq_single (fun _ : Fin r => true)]
        · simp [bitVal]
        · intro v _ hv
          have hnot : ¬(∀ i : Fin r, v i = true) := fun hall =>
            hv (funext fun i => hall i)
          simp [hnot, bitVal]
        · intro h; exact absurd (mem_univ _) h
      rw [hsingle, iid_apply, ENNReal.toReal_prod, prod_const, card_univ, Fintype.card_fin]
      congr 1
      -- `((P_blk.map g_blk) true).toReal = 1 - (P_blk.toOuterMeasure E_blk).toReal`
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ => by
          split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]),
        toOuterMeasure_apply_toReal, ← sum_toReal P_blk, ← sum_sub_distrib]
      refine sum_congr rfl fun y _ => ?_
      simp only [g_blk, E_blk, Set.mem_ofPred_eq]
      by_cases hy : T ≤ signSum y
      · have hnot : ¬signSum y < T := not_lt.2 hy
        simp [hy, hnot]
      · have hlt : signSum y < T := not_le.1 hy
        simp [hy, hlt]
    have hU := hall_prob (uniformOfFintype (BitString b))
    rw [blockPadDist_uniform hrb] at hU
    have hD := hall_prob D_blk_noisy
    rw [convolve_blockPadDist_noiseDist hrb D_blk ρ (by linarith) hρ1, hU, hD]
    change (1 / 3 : ℝ) ≤ (1 - p₀) ^ r - (1 - p₁) ^ r
    -- `(1 - p₀)^r ≥ 1 - r * p₀ ≥ 2 / 3` and `(1 - p₁)^r ≤ exp (-r * p₁) ≤ exp (-2) ≤ 1 / 3`
    have hp₀_nn : 0 ≤ p₀ := ENNReal.toReal_nonneg
    have hp₁_nn : 0 ≤ p₁ := ENNReal.toReal_nonneg
    have hp₁_le1 : p₁ ≤ 1 := by
      simp only [p₁, toOuterMeasure_apply_toReal]
      calc ∑ x : BitString b, (if x ∈ E_blk then (D_blk_noisy x).toReal else 0)
          ≤ ∑ x : BitString b, (D_blk_noisy x).toReal :=
            sum_le_sum fun x _ => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
        _ = 1 := sum_toReal D_blk_noisy
    have hbern : 1 - (r : ℝ) * p₀ ≤ (1 - p₀) ^ r := by
      have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -p₀ by linarith only [hp₀_le]) r
      simpa [sub_eq_add_neg] using h1
    have hrp₀ : (r : ℝ) * p₀ ≤ 1 / 3 := by
      calc (r : ℝ) * p₀ ≤ (1 / (3 * p₀)) * p₀ := mul_le_mul_of_nonneg_right hr_le hp₀_nn
        _ = 1 / 3 := by field_simp [hp₀_pos.ne']
    have hrp₁ : (2 : ℝ) ≤ (r : ℝ) * p₁ := by
      calc (2 : ℝ) = (1 / (6 * p₀)) * (12 * p₀) := by field_simp [hp₀_pos.ne']; ring
        _ ≤ (r : ℝ) * p₁ := mul_le_mul hr_ge_half hp₁_ge (by positivity) (by positivity)
    have h1p₁ : (1 - p₁) ^ r ≤ Real.exp (-2) := by
      calc (1 - p₁) ^ r ≤ (Real.exp (-p₁)) ^ r :=
            pow_le_pow_left₀ (by linarith only [hp₁_le1])
              (by linarith only [Real.add_one_le_exp (-p₁)]) r
        _ = Real.exp (-((r : ℝ) * p₁)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith only [hrp₁])
    have hexp2 : Real.exp (-2) ≤ 1 / 3 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num), one_div, inv_inv]
      have he : 2.7 < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      have : (3 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith only [he]
      rwa [← Real.exp_nat_mul, show (2 : ℕ) * (1 : ℝ) = 2 by norm_num] at this
    linarith only [hbern, hrp₀, h1p₁, hexp2]

end Papers.arxiv_2405_13143
