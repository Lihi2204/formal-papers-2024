module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suman Chakraborty, Remco van der Hofstad,
   Frank den Hollander, "Tame sparse exponential random graphs", arXiv:2406.17390,
   https://arxiv.org/abs/2406.17390, DOI: https://doi.org/10.3150/25-bej1926. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17390.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Stirling Bounds, Simplex Variational Lemmas, and Linear-Tilting Analysis

Provides analytic and variational infrastructure for sparse exponential random graphs:
1. Uniform non-asymptotic Stirling bounds for factorials, falling factorials, and the
   triangle main logarithmic term `triangleMainLog`.
2. Simplex variational bounds and minimizer localization for `qBasicVarObj`.
3. Asymptotic upper bound for two-scale linear combinations of continuous objectives when the
   leading objective has a unique maximizer on `[0, 1]`.
4. Strict concavity, unique maximizer `linearAlphaStar`, and envelope differentiability of
   `lambdaStarMax`.
-/

public section

namespace Papers.arxiv_2406_17390

open Filter Real
open scoped Topology

/-! ### 1. Elementary Log Inequalities and Uniform Stirling Bounds -/

section StirlingBounds

private lemma mul_log_ge_neg_exp_neg_one {t : ℝ} (ht : 0 ≤ t) :
    -Real.exp (-1) ≤ t * Real.log t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [zero_mul, Left.neg_nonpos_iff]
    exact (Real.exp_pos _).le
  · have hpos : 0 < 1 / (Real.exp 1 * t) := by positivity
    have hlog := Real.log_le_sub_one_of_pos hpos
    rw [one_div, Real.log_inv, Real.log_mul (Real.exp_pos 1).ne' ht_pos.ne', Real.log_exp] at hlog
    have hmul : t * (-(1 + Real.log t)) ≤ t * ((Real.exp 1 * t)⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left hlog ht
    have hsimp : t * (Real.exp 1 * t)⁻¹ = Real.exp (-1) := by
      rw [mul_inv, Real.exp_neg]
      field_simp [ht_pos.ne', (Real.exp_pos 1).ne']
    linarith

private lemma mul_log_sub_mul_log_ge {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    -a * Real.exp (-1) ≤ x * Real.log x - x * Real.log a := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · have : 0 ≤ a * Real.exp (-1) := by positivity
    linarith
  · have h := mul_log_ge_neg_exp_neg_one (div_nonneg hx ha.le)
    have hmul := mul_le_mul_of_nonneg_left h ha.le
    have hlog : a * (x / a * Real.log (x / a)) = x * Real.log x - x * Real.log a := by
      rw [Real.log_div hx_pos.ne' ha.ne']
      field_simp [ha.ne']
    linarith

private lemma one_sub_mul_log_one_sub_ge {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    -y ≤ (1 - y) * Real.log (1 - y) := by
  rcases eq_or_lt_of_le hy1 with rfl | hy_lt
  · simp
  · have hpos : 0 < 1 - y := sub_pos.mpr hy_lt
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
    have hsimp : (1 - y) * ((1 - y)⁻¹ - 1) = y := by
      field_simp [hpos.ne']
      ring
    linarith

private lemma nat_mul_log_succ_le (k : ℕ) :
    (k : ℝ) * Real.log ((k : ℝ) + 1) ≤ (k : ℝ) * Real.log (k : ℝ) + 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hdiv_pos : (0 : ℝ) < ((k : ℝ) + 1) / k := by positivity
    have hlog := Real.log_le_sub_one_of_pos hdiv_pos
    rw [Real.log_div (by positivity) hk_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hk_pos.le
    have hsimp : (k : ℝ) * (((k : ℝ) + 1) / k - 1) = 1 := by
      field_simp [hk_pos.ne']
      ring
    linarith

private lemma log_factorial_le_succ_mul_log (k : ℕ) :
    Real.log (k.factorial : ℝ) ≤ ((k : ℝ) + 1) * Real.log ((k : ℝ) + 1) - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    push_cast
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 1 + 1 := by positivity
    have hinv := Real.one_sub_inv_le_log_of_pos (div_pos hk2_pos hk1_pos)
    rw [inv_div, Real.log_div hk2_pos.ne' hk1_pos.ne'] at hinv
    have hmul := mul_le_mul_of_nonneg_left hinv hk2_pos.le
    have hsimp : ((k : ℝ) + 1 + 1) * (1 - ((k : ℝ) + 1) / ((k : ℝ) + 1 + 1)) = 1 := by
      field_simp [hk2_pos.ne']
      ring
    linarith

/-- Uniform non-asymptotic Stirling lower bound for `log (k!)`. -/
theorem log_factorial_lower (k : ℕ) :
    (k : ℝ) * Real.log k - k ≤ Real.log (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    push_cast
    have hstep := nat_mul_log_succ_le k
    linarith

/-- Uniform non-asymptotic Stirling upper bound for `log (k!)`. -/
theorem log_factorial_upper (k : ℕ) :
    Real.log (k.factorial : ℝ) ≤ (k : ℝ) * Real.log k - k + Real.log (k + 1) + 1 := by
  have h1 := log_factorial_le_succ_mul_log k
  have h2 := nat_mul_log_succ_le k
  linarith

/-- Uniform logarithmic approximation for the normalized falling factorial `(n)_q / n^q`. -/
theorem log_descFactorial_sub_pow_approx {n q : ℕ} (hn : 1 ≤ n) (hq : q ≤ n) :
    |(Real.log (n.descFactorial q : ℝ) - (q : ℝ) * Real.log n) -
      (-(n : ℝ) * (1 - (q : ℝ) / n) * Real.log (1 - (q : ℝ) / n) - q)| ≤
      2 * Real.log (n + 1) + 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hfac_eq : ((n - q).factorial : ℝ) * (n.descFactorial q : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hq
  have hdesc_pos : (0 : ℝ) < n.descFactorial q :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hq)
  have hsub_fac_pos : (0 : ℝ) < (n - q).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hlog_desc :
      Real.log (n.descFactorial q : ℝ) =
        Real.log (n.factorial : ℝ) - Real.log ((n - q).factorial : ℝ) := by
    have hmul := congrArg Real.log hfac_eq
    rw [Real.log_mul hsub_fac_pos.ne' hdesc_pos.ne'] at hmul
    linarith
  have hlo_n := log_factorial_lower n
  have hhi_n := log_factorial_upper n
  have hlo_sub := log_factorial_lower (n - q)
  have hhi_sub := log_factorial_upper (n - q)
  have hlog_mono : Real.log (((n - q : ℕ) : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) := by
    apply Real.log_le_log (by positivity)
    have : ((n - q : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n q)
    linarith
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_nonneg (by linarith)
  have hcast_sub : ((n - q : ℕ) : ℝ) = (n : ℝ) - q := Nat.cast_sub hq
  have hmain_eq :
      ((n : ℝ) * Real.log n - n) -
          (((n - q : ℕ) : ℝ) * Real.log ((n - q : ℕ) : ℝ) - ((n - q : ℕ) : ℝ)) -
          (q : ℝ) * Real.log n =
        -(n : ℝ) * (1 - (q : ℝ) / n) * Real.log (1 - (q : ℝ) / n) - q := by
    rw [hcast_sub]
    rcases eq_or_lt_of_le hq with hqn | hq_lt
    · have hqn' : (q : ℝ) = (n : ℝ) := congrArg Nat.cast hqn
      rw [hqn', sub_self, div_self hn_pos.ne', sub_self, Real.log_zero]
      ring
    · have hdiff_pos : (0 : ℝ) < (n : ℝ) - q := sub_pos.mpr (Nat.cast_lt.mpr hq_lt)
      have h1sub : (1 : ℝ) - (q : ℝ) / n = ((n : ℝ) - q) / n := by
        field_simp [hn_pos.ne']
      rw [h1sub, Real.log_div hdiff_pos.ne' hn_pos.ne']
      field_simp [hn_pos.ne']
      ring
  rw [abs_le]
  constructor <;> linarith

/-- Main logarithmic asymptotic term for the triangle vertex-count distribution. -/
noncomputable def triangleMainLog (n q : ℕ) (lam : ℝ) : ℝ :=
  -((n : ℝ) - q) * Real.log (1 - (q : ℝ) / n) -
    (1 / 3 : ℝ) * q * Real.log ((1 / 3 : ℝ) * q) -
    (2 / 3 : ℝ) * q - (1 / 3 : ℝ) * q * Real.log 6 + q * Real.log lam

/-- Definitional expansion of `triangleMainLog`. -/
theorem triangleMainLog_def (n q : ℕ) (lam : ℝ) :
    triangleMainLog n q lam =
      -((n : ℝ) - q) * Real.log (1 - (q : ℝ) / n) -
        (1 / 3 : ℝ) * q * Real.log ((1 / 3 : ℝ) * q) -
        (2 / 3 : ℝ) * q - (1 / 3 : ℝ) * q * Real.log 6 + q * Real.log lam := by
  rfl

/-- Exact algebraic relation between `triangleMainLog` and `linearLambda` at `θ = 0`. -/
theorem triangleMainLog_eq_linearLambda {n q : ℕ} {lam : ℝ} (hn : 1 ≤ n) :
    triangleMainLog n q lam =
      (n : ℝ) * linearLambda ((q : ℝ) / n) 0 lam - (1 / 3 : ℝ) * q * Real.log n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  rw [triangleMainLog_def, linearLambda_def]
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · simp
  · have hq_pos' : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
    have hmul_div : (1 / 3 : ℝ) * ((q : ℝ) / n) = ((1 / 3 : ℝ) * q) / n := by ring
    rw [hmul_div, Real.log_div (by positivity) hn_pos.ne']
    field_simp [hn_pos.ne']
    ring

private lemma abs_sub_stirling_floor_third {n q : ℕ} (hq : q ≤ n) :
    |((1 / 3 : ℝ) * q * Real.log ((1 / 3 : ℝ) * q) - (1 / 3 : ℝ) * q) -
      (((q / 3 : ℕ) : ℝ) * Real.log ((q / 3 : ℕ) : ℝ) - ((q / 3 : ℕ) : ℝ))| ≤
      Real.log ((n : ℝ) + 2) + 2 := by
  set k : ℕ := q / 3
  set x : ℝ := (1 / 3 : ℝ) * q
  have hkx_lo : (k : ℝ) ≤ x := by
    have hmul : 3 * k ≤ q := Nat.mul_div_le q 3
    have hmul' : (3 : ℝ) * k ≤ q := by exact_mod_cast hmul
    linarith [show x = (1 / 3 : ℝ) * q from rfl]
  have hkx_hi : x ≤ (k : ℝ) + 1 := by
    have hlt : q < 3 * (k + 1) := by
      have hdiv := Nat.div_add_mod q 3
      have hmod := Nat.mod_lt q (by norm_num : 0 < 3)
      omega
    have hlt' : (q : ℝ) < 3 * ((k : ℝ) + 1) := by exact_mod_cast hlt
    linarith [show x = (1 / 3 : ℝ) * q from rfl]
  have hx_le_n : x ≤ n := by
    have hq' : (q : ℝ) ≤ n := Nat.cast_le.mpr hq
    linarith [show x = (1 / 3 : ℝ) * q from rfl]
  have hlog_n2_nn : 0 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · simp only [hk0, Nat.cast_zero, Real.log_zero, mul_zero, sub_zero]
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 := by simpa [hk0] using hkx_hi
    have hml_lo : -Real.exp (-1) ≤ x * Real.log x := mul_log_ge_neg_exp_neg_one hx0
    have hml_hi : x * Real.log x ≤ 0 := by
      rcases eq_or_lt_of_le hx0 with hx_eq | hx_lt
      · simp [← hx_eq]
      · exact mul_nonpos_of_nonneg_of_nonpos hx0 (Real.log_nonpos hx0 hx1)
    have hexp_le : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    rw [abs_le]
    constructor <;> linarith
  · have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
    rcases eq_or_lt_of_le hkx_lo with heq | hlt
    · rw [heq, sub_self, abs_zero]
      linarith
    · let g : ℝ → ℝ := fun t ↦ t * Real.log t - t
      have hg_deriv : ∀ t ∈ Set.Ioo (k : ℝ) x, HasDerivAt g (Real.log t) t := by
        intro t ht
        have ht_pos : 0 < t := lt_trans (by linarith) ht.1
        have h1 : HasDerivAt (fun u : ℝ ↦ u * Real.log u) (1 * Real.log t + t * t⁻¹) t :=
          (hasDerivAt_id t).fun_mul (Real.hasDerivAt_log ht_pos.ne')
        have h2 : HasDerivAt g (1 * Real.log t + t * t⁻¹ - 1) t :=
          h1.fun_sub (hasDerivAt_id t)
        have hsimp : 1 * Real.log t + t * t⁻¹ - 1 = Real.log t := by
          rw [mul_inv_cancel₀ ht_pos.ne']
          ring
        rwa [hsimp] at h2
      have hg_cont : ContinuousOn g (Set.Icc (k : ℝ) x) :=
        (Real.continuous_mul_log.sub continuous_id).continuousOn
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t ↦ Real.log t) hlt hg_cont
        hg_deriv
      have hc_ge1 : (1 : ℝ) ≤ c := le_trans hk_ge1 hc.1.le
      have hc_le : c ≤ (n : ℝ) + 2 := by linarith [hc.2]
      have hlogc_nn : 0 ≤ Real.log c := Real.log_nonneg hc_ge1
      have hlogc_le : Real.log c ≤ Real.log ((n : ℝ) + 2) :=
        Real.log_le_log (by linarith) hc_le
      have hdiff : g x - g k = Real.log c * (x - k) := by
        have hne : x - k ≠ 0 := sub_ne_zero.mpr hlt.ne'
        field_simp [hne] at hslope
        linarith
      have hdiff_nn : 0 ≤ g x - g k := by
        rw [hdiff]
        exact mul_nonneg hlogc_nn (sub_nonneg.mpr hkx_lo)
      have hdiff_le : g x - g k ≤ Real.log ((n : ℝ) + 2) := by
        rw [hdiff]
        have hxk : x - k ≤ 1 := by linarith
        calc
          Real.log c * (x - k) ≤ Real.log ((n : ℝ) + 2) * 1 :=
            mul_le_mul hlogc_le hxk (sub_nonneg.mpr hkx_lo) hlog_n2_nn
          _ = Real.log ((n : ℝ) + 2) := mul_one _
      change |g x - g k| ≤ Real.log ((n : ℝ) + 2) + 2
      rw [abs_of_nonneg hdiff_nn]
      linarith

/-- Uniform Stirling approximation for the normalized triangle-configuration weight. -/
theorem abs_log_falling_div_sub_triangleMainLog_le {n q : ℕ} {lam : ℝ}
    (hn : 1 ≤ n) (hq : q ≤ n) (hlam : 0 < lam) :
    |Real.log ((n.descFactorial q : ℝ) /
        ((6 : ℝ) ^ ((q : ℝ) / 3) * ((q / 3).factorial : ℝ)) * (lam / n) ^ q) -
      triangleMainLog n q lam| ≤ 10 * Real.log (n + 2) + 10 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hdesc_pos : (0 : ℝ) < n.descFactorial q :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hq)
  have h6_pos : (0 : ℝ) < (6 : ℝ) ^ ((q : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
  have hkfac_pos : (0 : ℝ) < ((q / 3).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpow_pos : (0 : ℝ) < (lam / n) ^ q := pow_pos (div_pos hlam hn_pos) q
  have hlogM :
      Real.log ((n.descFactorial q : ℝ) /
          ((6 : ℝ) ^ ((q : ℝ) / 3) * ((q / 3).factorial : ℝ)) * (lam / n) ^ q) =
        Real.log (n.descFactorial q : ℝ) - ((q : ℝ) / 3) * Real.log 6 -
          Real.log ((q / 3).factorial : ℝ) + (q : ℝ) * Real.log lam -
          (q : ℝ) * Real.log n := by
    rw [Real.log_mul (div_pos hdesc_pos (mul_pos h6_pos hkfac_pos)).ne' hpow_pos.ne',
      Real.log_div hdesc_pos.ne' (mul_pos h6_pos hkfac_pos).ne',
      Real.log_mul h6_pos.ne' hkfac_pos.ne',
      Real.log_rpow (by norm_num : (0 : ℝ) < 6),
      Real.log_pow, Real.log_div hlam.ne' hn_pos.ne']
    ring
  have h1 := log_descFactorial_sub_pow_approx hn hq
  have h1' : -(n : ℝ) * (1 - (q : ℝ) / n) = -((n : ℝ) - q) := by
    field_simp [hn_pos.ne']
  rw [h1'] at h1
  have h2_lo := log_factorial_lower (q / 3)
  have h2_hi := log_factorial_upper (q / 3)
  have h2_log_le : Real.log (((q / 3 : ℕ) : ℝ) + 1) ≤ Real.log ((n : ℝ) + 2) := by
    apply Real.log_le_log (by positivity)
    have : (q / 3 : ℕ) ≤ n := le_trans (Nat.div_le_self q 3) hq
    have : ((q / 3 : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr this
    linarith
  have h2 : |Real.log ((q / 3).factorial : ℝ) -
      (((q / 3 : ℕ) : ℝ) * Real.log ((q / 3 : ℕ) : ℝ) - ((q / 3 : ℕ) : ℝ))| ≤
      Real.log ((n : ℝ) + 2) + 1 := by
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [abs_le]
    constructor <;> linarith
  have h3 := abs_sub_stirling_floor_third hq
  have hlog_n1_le : Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog_n2_nn : 0 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hsplit :
      Real.log ((n.descFactorial q : ℝ) /
          ((6 : ℝ) ^ ((q : ℝ) / 3) * ((q / 3).factorial : ℝ)) * (lam / n) ^ q) -
        triangleMainLog n q lam =
      ((Real.log (n.descFactorial q : ℝ) - (q : ℝ) * Real.log n) -
        (-((n : ℝ) - q) * Real.log (1 - (q : ℝ) / n) - q)) +
      (((1 / 3 : ℝ) * q * Real.log ((1 / 3 : ℝ) * q) - (1 / 3 : ℝ) * q) -
        (((q / 3 : ℕ) : ℝ) * Real.log ((q / 3 : ℕ) : ℝ) - ((q / 3 : ℕ) : ℝ))) -
      (Real.log ((q / 3).factorial : ℝ) -
        (((q / 3 : ℕ) : ℝ) * Real.log ((q / 3 : ℕ) : ℝ) - ((q / 3 : ℕ) : ℝ))) := by
    rw [hlogM, triangleMainLog_def]
    ring
  rw [hsplit]
  have htri1 := abs_sub
    (((Real.log (n.descFactorial q : ℝ) - (q : ℝ) * Real.log n) -
        (-((n : ℝ) - q) * Real.log (1 - (q : ℝ) / n) - q)) +
      (((1 / 3 : ℝ) * q * Real.log ((1 / 3 : ℝ) * q) - (1 / 3 : ℝ) * q) -
        (((q / 3 : ℕ) : ℝ) * Real.log ((q / 3 : ℕ) : ℝ) - ((q / 3 : ℕ) : ℝ))))
    (Real.log ((q / 3).factorial : ℝ) -
      (((q / 3 : ℕ) : ℝ) * Real.log ((q / 3 : ℕ) : ℝ) - ((q / 3 : ℕ) : ℝ)))
  have htri2 := abs_add_le
    ((Real.log (n.descFactorial q : ℝ) - (q : ℝ) * Real.log n) -
      (-((n : ℝ) - q) * Real.log (1 - (q : ℝ) / n) - q))
    (((1 / 3 : ℝ) * q * Real.log ((1 / 3 : ℝ) * q) - (1 / 3 : ℝ) * q) -
      (((q / 3 : ℕ) : ℝ) * Real.log ((q / 3 : ℕ) : ℝ) - ((q / 3 : ℕ) : ℝ)))
  linarith

end StirlingBounds

/-! ### 2. Simplex Variational Problem -/

section SimplexVariational

/-- Simplex variational objective `f(x₁, x₂, x₃)` for counting `q`-basic graphs. -/
noncomputable def qBasicVarObj (c₁ c₂ c₃ x₁ x₂ x₃ : ℝ) : ℝ :=
  (1 / 3 : ℝ) * x₁ * Real.log x₁ + (1 / 2 : ℝ) * x₂ * Real.log x₂ + x₃ * Real.log x₃ +
    c₁ * x₁ + c₂ * x₂ + c₃ * x₃

/-- Definitional expansion of `qBasicVarObj`. -/
theorem qBasicVarObj_def (c₁ c₂ c₃ x₁ x₂ x₃ : ℝ) :
    qBasicVarObj c₁ c₂ c₃ x₁ x₂ x₃ =
      (1 / 3 : ℝ) * x₁ * Real.log x₁ + (1 / 2 : ℝ) * x₂ * Real.log x₂ + x₃ * Real.log x₃ +
        c₁ * x₁ + c₂ * x₂ + c₃ * x₃ := by
  rfl

private lemma qBasicVarObj_sub_ref_ge {c₁ c₂ c₃ q x₁ x₂ x₃ : ℝ}
    (hq : 0 < q) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃) (hsum : x₁ + x₂ + x₃ = q) :
    let d₂ := c₂ - c₁ - 1 / 3
    let d₃ := c₃ - c₁ - 1 / 3
    let A₂ := q ^ (2 / 3 : ℝ) * Real.exp (-2 * d₂)
    let A₃ := q ^ (1 / 3 : ℝ) * Real.exp (-d₃)
    (1 / 2 : ℝ) * (x₂ * Real.log x₂ - x₂ * Real.log A₂) +
      (x₃ * Real.log x₃ - x₃ * Real.log A₃) ≤
    qBasicVarObj c₁ c₂ c₃ x₁ x₂ x₃ - ((1 / 3 : ℝ) * q * Real.log q + c₁ * q) := by
  intro d₂ d₃ A₂ A₃
  have hlogA₂ : Real.log A₂ = (2 / 3 : ℝ) * Real.log q - 2 * d₂ := by
    dsimp only [A₂]
    rw [Real.log_mul (Real.rpow_pos_of_pos hq _).ne' (Real.exp_pos _).ne',
      Real.log_rpow hq, Real.log_exp]
    ring
  have hlogA₃ : Real.log A₃ = (1 / 3 : ℝ) * Real.log q - d₃ := by
    dsimp only [A₃]
    rw [Real.log_mul (Real.rpow_pos_of_pos hq _).ne' (Real.exp_pos _).ne',
      Real.log_rpow hq, Real.log_exp]
    ring
  have hx1_term : -(x₂ + x₃) ≤ x₁ * Real.log x₁ - x₁ * Real.log q := by
    rcases eq_or_lt_of_le hx₁ with rfl | hx₁_pos
    · linarith
    · have hy0 : 0 ≤ (x₂ + x₃) / q := by positivity
      have hy1 : (x₂ + x₃) / q ≤ 1 := (div_le_one hq).mpr (by linarith)
      have h1y : 1 - (x₂ + x₃) / q = x₁ / q := by
        field_simp [hq.ne']
        linarith
      have hineq := one_sub_mul_log_one_sub_ge hy0 hy1
      rw [h1y, Real.log_div hx₁_pos.ne' hq.ne'] at hineq
      have hmul := mul_le_mul_of_nonneg_left hineq hq.le
      have hL : q * -((x₂ + x₃) / q) = -(x₂ + x₃) := by field_simp [hq.ne']
      have hR : q * (x₁ / q * (Real.log x₁ - Real.log q)) =
          x₁ * Real.log x₁ - x₁ * Real.log q := by
        field_simp [hq.ne']
      linarith
  rw [qBasicVarObj_def, hlogA₂, hlogA₃]
  dsimp only [d₂, d₃]
  have hq_eq : q = x₁ + x₂ + x₃ := hsum.symm
  rw [hq_eq] at hx1_term ⊢
  linarith

/-- Uniform non-asymptotic lower bound for the simplex variational objective `qBasicVarObj`. -/
theorem qBasicVarObj_lower_bound (c₁ c₂ c₃ : ℝ) :
    ∃ C > 0, ∀ q : ℝ, 2 ≤ q → ∀ x₁ x₂ x₃ : ℝ,
      0 ≤ x₁ → 0 ≤ x₂ → 0 ≤ x₃ → x₁ + x₂ + x₃ = q →
      (1 / 3 : ℝ) * q * Real.log q + c₁ * q - C * q ^ (9 / 10 : ℝ) * Real.log q ≤
        qBasicVarObj c₁ c₂ c₃ x₁ x₂ x₃ := by
  let d₂ : ℝ := c₂ - c₁ - 1 / 3
  let d₃ : ℝ := c₃ - c₁ - 1 / 3
  let K : ℝ := (1 / 2 : ℝ) * Real.exp (-2 * d₂) * Real.exp (-1) + Real.exp (-d₃) * Real.exp (-1)
  have hK_nn : 0 ≤ K := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨K / Real.log 2 + 1, by positivity, ?_⟩
  intro q hq x₁ x₂ x₃ hx₁ hx₂ hx₃ hsum
  have hq_pos : 0 < q := by linarith
  have hq_ge1 : 1 ≤ q := by linarith
  have href := qBasicVarObj_sub_ref_ge (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) hq_pos hx₁ hx₂ hx₃ hsum
  have hA2_pos : 0 < q ^ (2 / 3 : ℝ) * Real.exp (-2 * d₂) := by positivity
  have hA3_pos : 0 < q ^ (1 / 3 : ℝ) * Real.exp (-d₃) := by positivity
  have h2 := mul_log_sub_mul_log_ge hx₂ hA2_pos
  have h3 := mul_log_sub_mul_log_ge hx₃ hA3_pos
  have hp2 : q ^ (2 / 3 : ℝ) ≤ q ^ (9 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hq_ge1 (by norm_num)
  have hp3 : q ^ (1 / 3 : ℝ) ≤ q ^ (9 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hq_ge1 (by norm_num)
  have hpow_nn : 0 ≤ q ^ (9 / 10 : ℝ) := Real.rpow_nonneg hq_pos.le _
  have hlog_ge : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) hq
  have h1_le : 1 ≤ Real.log q / Real.log 2 := (one_le_div hlog2_pos).mpr hlog_ge
  have hbound :
      (1 / 2 : ℝ) * (q ^ (2 / 3 : ℝ) * Real.exp (-2 * d₂) * Real.exp (-1)) +
        q ^ (1 / 3 : ℝ) * Real.exp (-d₃) * Real.exp (-1) ≤
      (K / Real.log 2 + 1) * q ^ (9 / 10 : ℝ) * Real.log q := by
    have hstep1 :
        (1 / 2 : ℝ) * (q ^ (2 / 3 : ℝ) * Real.exp (-2 * d₂) * Real.exp (-1)) +
          q ^ (1 / 3 : ℝ) * Real.exp (-d₃) * Real.exp (-1) ≤ K * q ^ (9 / 10 : ℝ) := by
      have ha : (1 / 2 : ℝ) * (q ^ (2 / 3 : ℝ) * Real.exp (-2 * d₂) * Real.exp (-1)) ≤
          (1 / 2 : ℝ) * Real.exp (-2 * d₂) * Real.exp (-1) * q ^ (9 / 10 : ℝ) := by
        have := mul_le_mul_of_nonneg_right hp2 (by positivity :
          0 ≤ (1 / 2 : ℝ) * Real.exp (-2 * d₂) * Real.exp (-1))
        linarith
      have hb : q ^ (1 / 3 : ℝ) * Real.exp (-d₃) * Real.exp (-1) ≤
          Real.exp (-d₃) * Real.exp (-1) * q ^ (9 / 10 : ℝ) := by
        have := mul_le_mul_of_nonneg_right hp3 (by positivity :
          0 ≤ Real.exp (-d₃) * Real.exp (-1))
        linarith
      dsimp only [K]
      linarith
    have hstep2 : K * q ^ (9 / 10 : ℝ) ≤ (K / Real.log 2) * q ^ (9 / 10 : ℝ) * Real.log q := by
      have := mul_le_mul_of_nonneg_left h1_le (mul_nonneg hK_nn hpow_nn)
      calc
        K * q ^ (9 / 10 : ℝ) = K * q ^ (9 / 10 : ℝ) * 1 := (mul_one _).symm
        _ ≤ K * q ^ (9 / 10 : ℝ) * (Real.log q / Real.log 2) := this
        _ = (K / Real.log 2) * q ^ (9 / 10 : ℝ) * Real.log q := by ring
    have hstep3 : 0 ≤ q ^ (9 / 10 : ℝ) * Real.log q :=
      mul_nonneg hpow_nn (le_trans hlog2_pos.le hlog_ge)
    linarith
  linarith

/-- Existence and localization of simplex minimizers of `qBasicVarObj` for sufficiently large
`q`. -/
theorem qBasicVarObj_minimizer_loc (c₁ c₂ c₃ : ℝ) :
    ∃ Q₀ : ℝ, ∀ q ≥ Q₀,
      (∃ x₁ x₂ x₃ : ℝ,
        0 ≤ x₁ ∧ 0 ≤ x₂ ∧ 0 ≤ x₃ ∧ x₁ + x₂ + x₃ = q ∧
        ∀ y₁ y₂ y₃ : ℝ, 0 ≤ y₁ → 0 ≤ y₂ → 0 ≤ y₃ → y₁ + y₂ + y₃ = q →
          qBasicVarObj c₁ c₂ c₃ x₁ x₂ x₃ ≤ qBasicVarObj c₁ c₂ c₃ y₁ y₂ y₃) ∧
      (∀ x₁ x₂ x₃ : ℝ,
        0 ≤ x₁ → 0 ≤ x₂ → 0 ≤ x₃ → x₁ + x₂ + x₃ = q →
        (∀ y₁ y₂ y₃ : ℝ, 0 ≤ y₁ → 0 ≤ y₂ → 0 ≤ y₃ → y₁ + y₂ + y₃ = q →
          qBasicVarObj c₁ c₂ c₃ x₁ x₂ x₃ ≤ qBasicVarObj c₁ c₂ c₃ y₁ y₂ y₃) →
        q - q ^ (9 / 10 : ℝ) ≤ x₁ ∧ x₂ ≤ q ^ (9 / 10 : ℝ) ∧ x₃ ≤ q ^ (9 / 10 : ℝ)) := by
  let d₂ : ℝ := c₂ - c₁ - 1 / 3
  let d₃ : ℝ := c₃ - c₁ - 1 / 3
  let L₁ : ℝ := (30 / 7 : ℝ) * (1 + Real.log 2 - 2 * d₂)
  let L₂ : ℝ := (30 / 17 : ℝ) * (1 + Real.log 2 - d₃)
  let L₃ : ℝ := (30 / 17 : ℝ) * (Real.log 4 - d₃ - 1)
  let L₄ : ℝ := (30 / 7 : ℝ) * (-2 * d₂ - 1)
  let L : ℝ := max (max L₁ L₂) (max L₃ L₄) + 1
  refine ⟨max 2 (Real.exp L), ?_⟩
  intro q hq
  have hq2 : 2 ≤ q := le_trans (le_max_left _ _) hq
  have hq_pos : 0 < q := by linarith
  have hlog_ge : L ≤ Real.log q := by
    rw [← Real.log_exp L]
    exact Real.log_le_log (Real.exp_pos L) (le_trans (le_max_right _ _) hq)
  constructor
  · let S : Set (ℝ × ℝ × ℝ) :=
      {p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1 + p.2.1 + p.2.2 = q}
    let B : Set (ℝ × ℝ × ℝ) :=
      Set.Icc 0 q ×ˢ (Set.Icc 0 q ×ˢ Set.Icc 0 q)
    have hSB : S ⊆ B := by
      rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hsum⟩
      exact ⟨⟨ha, by linarith⟩, ⟨hb, by linarith⟩, ⟨hc, by linarith⟩⟩
    have hS_closed : IsClosed S := by
      have h1 : IsClosed {p : ℝ × ℝ × ℝ | 0 ≤ p.1} := isClosed_le continuous_const continuous_fst
      have h2 : IsClosed {p : ℝ × ℝ × ℝ | 0 ≤ p.2.1} :=
        isClosed_le continuous_const (continuous_fst.comp continuous_snd)
      have h3 : IsClosed {p : ℝ × ℝ × ℝ | 0 ≤ p.2.2} :=
        isClosed_le continuous_const (continuous_snd.comp continuous_snd)
      have h4 : IsClosed {p : ℝ × ℝ × ℝ | p.1 + p.2.1 + p.2.2 = q} :=
        isClosed_eq ((continuous_fst.add (continuous_fst.comp continuous_snd)).add
          (continuous_snd.comp continuous_snd)) continuous_const
      exact h1.inter (h2.inter (h3.inter h4))
    have hS_compact : IsCompact S :=
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset hS_closed hSB
    have hS_ne : S.Nonempty := ⟨(q, 0, 0), hq_pos.le, le_rfl, le_rfl, by ring⟩
    let F : ℝ × ℝ × ℝ → ℝ := fun p ↦ qBasicVarObj c₁ c₂ c₃ p.1 p.2.1 p.2.2
    have hF_cont : Continuous F := by
      have h1 : Continuous (fun p : ℝ × ℝ × ℝ ↦ (1 / 3 : ℝ) * (p.1 * Real.log p.1)) :=
        continuous_const.mul (Real.continuous_mul_log.comp continuous_fst)
      have h2 : Continuous (fun p : ℝ × ℝ × ℝ ↦ (1 / 2 : ℝ) * (p.2.1 * Real.log p.2.1)) :=
        continuous_const.mul
          (Real.continuous_mul_log.comp (continuous_fst.comp continuous_snd))
      have h3 : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.2 * Real.log p.2.2) :=
        Real.continuous_mul_log.comp (continuous_snd.comp continuous_snd)
      have h4 : Continuous (fun p : ℝ × ℝ × ℝ ↦ c₁ * p.1 + c₂ * p.2.1 + c₃ * p.2.2) :=
        ((continuous_const.mul continuous_fst).add
          (continuous_const.mul (continuous_fst.comp continuous_snd))).add
          (continuous_const.mul (continuous_snd.comp continuous_snd))
      have hEq : F = fun p ↦
          (1 / 3 : ℝ) * (p.1 * Real.log p.1) + (1 / 2 : ℝ) * (p.2.1 * Real.log p.2.1) +
            p.2.2 * Real.log p.2.2 + (c₁ * p.1 + c₂ * p.2.1 + c₃ * p.2.2) := by
        ext p; simp only [F, qBasicVarObj_def]; ring
      rw [hEq]
      exact ((h1.add h2).add h3).add h4
    obtain ⟨⟨x₁, x₂, x₃⟩, hxS, hmin⟩ := hS_compact.exists_isMinOn hS_ne hF_cont.continuousOn
    refine ⟨x₁, x₂, x₃, hxS.1, hxS.2.1, hxS.2.2.1, hxS.2.2.2, ?_⟩
    intro y₁ y₂ y₃ hy₁ hy₂ hy₃ hysum
    have hyS : (y₁, y₂, y₃) ∈ S := ⟨hy₁, hy₂, hy₃, hysum⟩
    exact hmin hyS
  · intro x₁ x₂ x₃ hx₁ hx₂ hx₃ hsum hmin
    have hle_ref : qBasicVarObj c₁ c₂ c₃ x₁ x₂ x₃ ≤ (1 / 3 : ℝ) * q * Real.log q + c₁ * q := by
      have h0 := hmin q 0 0 hq_pos.le le_rfl le_rfl (by ring)
      simpa [qBasicVarObj_def] using h0
    have href := qBasicVarObj_sub_ref_ge (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) hq_pos hx₁ hx₂ hx₃ hsum
    have hsum_le : x₂ + x₃ ≤ q ^ (9 / 10 : ℝ) := by
      by_contra hgt
      push Not at hgt
      let A₂ : ℝ := q ^ (2 / 3 : ℝ) * Real.exp (-2 * d₂)
      let A₃ : ℝ := q ^ (1 / 3 : ℝ) * Real.exp (-d₃)
      have hA₂_pos : 0 < A₂ := by positivity
      have hA₃_pos : 0 < A₃ := by positivity
      have hlogA₂ : Real.log A₂ = (2 / 3 : ℝ) * Real.log q - 2 * d₂ := by
        dsimp only [A₂]
        rw [Real.log_mul (Real.rpow_pos_of_pos hq_pos _).ne' (Real.exp_pos _).ne',
          Real.log_rpow hq_pos, Real.log_exp]
        ring
      have hlogA₃ : Real.log A₃ = (1 / 3 : ℝ) * Real.log q - d₃ := by
        dsimp only [A₃]
        rw [Real.log_mul (Real.rpow_pos_of_pos hq_pos _).ne' (Real.exp_pos _).ne',
          Real.log_rpow hq_pos, Real.log_exp]
        ring
      have hbranch : (1 / 2 : ℝ) * q ^ (9 / 10 : ℝ) < x₂ ∨
          (1 / 2 : ℝ) * q ^ (9 / 10 : ℝ) < x₃ := by
        by_contra hboth
        push Not at hboth
        linarith
      rcases hbranch with hx₂_big | hx₃_big
      · have hlog_x2_ge : Real.log x₂ - Real.log A₂ ≥ 1 := by
          have hlog_x2 : Real.log ((1 / 2 : ℝ) * q ^ (9 / 10 : ℝ)) < Real.log x₂ :=
            Real.log_lt_log (by positivity) hx₂_big
          rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hq_pos _).ne',
            Real.log_rpow hq_pos, one_div, Real.log_inv] at hlog_x2
          have hL1 : L₁ < Real.log q := lt_of_le_of_lt
            (le_trans (le_max_left _ _) (le_max_left _ _)) (by linarith)
          dsimp only [L₁] at hL1
          linarith
        have hterm2 : (1 / 4 : ℝ) * q ^ (9 / 10 : ℝ) ≤
            (1 / 2 : ℝ) * (x₂ * Real.log x₂ - x₂ * Real.log A₂) := by
          have : x₂ * 1 ≤ x₂ * (Real.log x₂ - Real.log A₂) :=
            mul_le_mul_of_nonneg_left hlog_x2_ge hx₂
          linarith
        have hterm3 : -A₃ * Real.exp (-1) ≤ x₃ * Real.log x₃ - x₃ * Real.log A₃ :=
          mul_log_sub_mul_log_ge hx₃ hA₃_pos
        have hbeat : A₃ * Real.exp (-1) < (1 / 4 : ℝ) * q ^ (9 / 10 : ℝ) := by
          have hlog14 : Real.log (1 / 4 : ℝ) = -Real.log 4 := by rw [one_div, Real.log_inv]
          rw [← Real.log_lt_log_iff (by positivity) (by positivity)]
          rw [Real.log_mul hA₃_pos.ne' (Real.exp_pos _).ne', hlogA₃, Real.log_exp,
            Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hq_pos _).ne',
            hlog14, Real.log_rpow hq_pos]
          have hL3 : L₃ < Real.log q := lt_of_le_of_lt
            (le_trans (le_max_left _ _) (le_max_right _ _)) (by linarith)
          dsimp only [L₃] at hL3
          linarith
        linarith
      · have hlog_x3_ge : Real.log x₃ - Real.log A₃ ≥ 1 := by
          have hlog_x3 : Real.log ((1 / 2 : ℝ) * q ^ (9 / 10 : ℝ)) < Real.log x₃ :=
            Real.log_lt_log (by positivity) hx₃_big
          rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hq_pos _).ne',
            Real.log_rpow hq_pos, one_div, Real.log_inv] at hlog_x3
          have hL2 : L₂ < Real.log q := lt_of_le_of_lt
            (le_trans (le_max_right _ _) (le_max_left _ _)) (by linarith)
          dsimp only [L₂] at hL2
          linarith
        have hterm3 : (1 / 2 : ℝ) * q ^ (9 / 10 : ℝ) ≤ x₃ * Real.log x₃ - x₃ * Real.log A₃ := by
          have : x₃ * 1 ≤ x₃ * (Real.log x₃ - Real.log A₃) :=
            mul_le_mul_of_nonneg_left hlog_x3_ge hx₃
          linarith
        have hterm2 : -(1 / 2 : ℝ) * A₂ * Real.exp (-1) ≤
            (1 / 2 : ℝ) * (x₂ * Real.log x₂ - x₂ * Real.log A₂) := by
          have := mul_log_sub_mul_log_ge hx₂ hA₂_pos
          linarith
        have hbeat : (1 / 2 : ℝ) * A₂ * Real.exp (-1) < (1 / 2 : ℝ) * q ^ (9 / 10 : ℝ) := by
          have hlt : A₂ * Real.exp (-1) < q ^ (9 / 10 : ℝ) := by
            rw [← Real.log_lt_log_iff (by positivity) (by positivity)]
            rw [Real.log_mul hA₂_pos.ne' (Real.exp_pos _).ne', hlogA₂, Real.log_exp,
              Real.log_rpow hq_pos]
            have hL4 : L₄ < Real.log q := lt_of_le_of_lt
              (le_trans (le_max_right _ _) (le_max_right _ _)) (by linarith)
            dsimp only [L₄] at hL4
            linarith
          linarith
        linarith
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Constrained simplex lower bound when the first coordinate is bounded above by `m`. -/
theorem qBasicVarObj_constrained_lower_bound (c₁ c₂ c₃ : ℝ) :
    ∃ C > 0, ∀ n q m x₁ x₂ x₃ : ℝ,
      1 ≤ n → 0 ≤ q → q ≤ n → 0 ≤ m → m ≤ q →
      0 ≤ x₁ → 0 ≤ x₂ → 0 ≤ x₃ → x₁ + x₂ + x₃ = q → x₁ ≤ m →
      ((1 / 3 : ℝ) * q + (1 / 6 : ℝ) * (q - m)) * Real.log n - C * n ≤
        qBasicVarObj c₁ c₂ c₃ x₁ x₂ x₃ := by
  let C : ℝ := (11 / 6 : ℝ) * Real.exp (-1) + |c₁| + |c₂| + |c₃| + 1
  refine ⟨C, by positivity, ?_⟩
  intro n q m x₁ x₂ x₃ hn hq0 hqn _ _ hx₁ hx₂ hx₃ hsum hxm
  have hn_pos : 0 < n := by linarith
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg hn
  have h1 := mul_log_sub_mul_log_ge hx₁ hn_pos
  have h2 := mul_log_sub_mul_log_ge hx₂ hn_pos
  have h3 := mul_log_sub_mul_log_ge hx₃ hn_pos
  have hx1_le : x₁ ≤ n := by linarith
  have hx2_le : x₂ ≤ n := by linarith
  have hx3_le : x₃ ≤ n := by linarith
  have hc1 : -|c₁| * n ≤ c₁ * x₁ := by
    have ha : -|c₁| ≤ c₁ := neg_abs_le c₁
    have hb : -|c₁| * n ≤ -|c₁| * x₁ := by
      have := mul_le_mul_of_nonneg_left hx1_le (abs_nonneg c₁)
      linarith
    have hc : -|c₁| * x₁ ≤ c₁ * x₁ := mul_le_mul_of_nonneg_right ha hx₁
    linarith
  have hc2 : -|c₂| * n ≤ c₂ * x₂ := by
    have ha : -|c₂| ≤ c₂ := neg_abs_le c₂
    have hb : -|c₂| * n ≤ -|c₂| * x₂ := by
      have := mul_le_mul_of_nonneg_left hx2_le (abs_nonneg c₂)
      linarith
    have hc : -|c₂| * x₂ ≤ c₂ * x₂ := mul_le_mul_of_nonneg_right ha hx₂
    linarith
  have hc3 : -|c₃| * n ≤ c₃ * x₃ := by
    have ha : -|c₃| ≤ c₃ := neg_abs_le c₃
    have hb : -|c₃| * n ≤ -|c₃| * x₃ := by
      have := mul_le_mul_of_nonneg_left hx3_le (abs_nonneg c₃)
      linarith
    have hc : -|c₃| * x₃ ≤ c₃ * x₃ := mul_le_mul_of_nonneg_right ha hx₃
    linarith
  have hcoeff : (1 / 3 : ℝ) * q + (1 / 6 : ℝ) * (q - m) ≤
      (1 / 3 : ℝ) * x₁ + (1 / 2 : ℝ) * x₂ + x₃ := by
    linarith
  have hlog_term :
      ((1 / 3 : ℝ) * q + (1 / 6 : ℝ) * (q - m)) * Real.log n ≤
        ((1 / 3 : ℝ) * x₁ + (1 / 2 : ℝ) * x₂ + x₃) * Real.log n :=
    mul_le_mul_of_nonneg_right hcoeff hlog_nn
  rw [qBasicVarObj_def]
  dsimp only [C]
  linarith

end SimplexVariational

/-! ### 3. Two-Scale Asymptotic Maximization on `[0, 1]` -/

section TwoScaleMax

/-- Asymptotic upper bound for two-scale sums `a_n f₁(a) + b_n f₂(a)` when `f₁` has a unique
maximizer `aStar ∈ [0, 1]` and `b_n / a_n → 0`. -/
theorem sup_add_mul_le_of_unique_max {f₁ f₂ : ℝ → ℝ} {aStar : ℝ}
    (haStar : aStar ∈ Set.Icc (0 : ℝ) 1)
    (hf₁_cont : ContinuousOn f₁ (Set.Icc 0 1))
    (hf₂_cont : ContinuousOn f₂ (Set.Icc 0 1))
    (huniq : ∀ a ∈ Set.Icc (0 : ℝ) 1, a ≠ aStar → f₁ a < f₁ aStar)
    {a_seq b_seq : ℕ → ℝ} (ha_nonneg : ∀ n, 0 ≤ a_seq n) (hb_nonneg : ∀ n, 0 ≤ b_seq n)
    (hratio : Tendsto (fun n ↦ b_seq n / a_seq n) atTop (𝓝 0))
    (ha_pos : ∀ᶠ n in atTop, 0 < a_seq n)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a ∈ Set.Icc (0 : ℝ) 1,
      a_seq n * f₁ a + b_seq n * f₂ a ≤
        a_seq n * f₁ aStar + b_seq n * f₂ aStar + ε * b_seq n := by
  have hf₁_le : ∀ a ∈ Set.Icc (0 : ℝ) 1, f₁ a ≤ f₁ aStar := by
    intro a ha
    by_cases heq : a = aStar
    · rw [heq]
    · exact (huniq a ha heq).le
  have hcont_at : ContinuousWithinAt f₂ (Set.Icc 0 1) aStar := hf₂_cont aStar haStar
  obtain ⟨δ, hδ_pos, hδ_map⟩ := Metric.continuousWithinAt_iff.mp hcont_at ε hε
  let K : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ {a : ℝ | δ ≤ |a - aStar|}
  by_cases hKne : K.Nonempty
  · have hK_closed : IsClosed {a : ℝ | δ ≤ |a - aStar|} :=
      isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
    have hK_compact : IsCompact K := isCompact_Icc.inter_right hK_closed
    have hK_sub : K ⊆ Set.Icc 0 1 := Set.inter_subset_left
    have hdiff_cont : ContinuousOn (fun a ↦ f₁ aStar - f₁ a) K :=
      (continuousOn_const.sub (hf₁_cont.mono hK_sub))
    obtain ⟨a₀, ha₀K, ha₀min⟩ := hK_compact.exists_isMinOn hKne hdiff_cont
    set D : ℝ := f₁ aStar - f₁ a₀
    have hD_pos : 0 < D := by
      have hne : a₀ ≠ aStar := by
        intro heq
        have : δ ≤ |a₀ - aStar| := ha₀K.2
        rw [heq, sub_self, abs_zero] at this
        linarith
      exact sub_pos.mpr (huniq a₀ ha₀K.1 hne)
    obtain ⟨aM, _, haMmax⟩ := isCompact_Icc.exists_isMaxOn
      ⟨aStar, haStar⟩ (hf₂_cont.sub continuousOn_const)
    set B : ℝ := max (f₂ aM - f₂ aStar) 1
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hf₂_bound : ∀ a ∈ Set.Icc (0 : ℝ) 1, f₂ a - f₂ aStar ≤ B := fun a ha ↦
      le_trans (haMmax ha) (le_max_left _ _)
    have hratio_lt : ∀ᶠ n in atTop, b_seq n / a_seq n < D / B := by
      have hmem : Set.Iio (D / B) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (div_pos hD_pos hB_pos)
      exact hratio.eventually hmem
    filter_upwards [ha_pos, hratio_lt] with n hn_pos hn_ratio a ha
    by_cases hnear : |a - aStar| < δ
    · have hf2_close : f₂ a ≤ f₂ aStar + ε := by
        have hd : dist (f₂ a) (f₂ aStar) < ε := hδ_map ha (by simpa [Real.dist_eq] using hnear)
        rw [Real.dist_eq] at hd
        linarith [(abs_lt.mp hd).2]
      have h1 := mul_le_mul_of_nonneg_left (hf₁_le a ha) (ha_nonneg n)
      have h2 := mul_le_mul_of_nonneg_left hf2_close (hb_nonneg n)
      linarith
    · have haK : a ∈ K := ⟨ha, not_lt.mp hnear⟩
      have hgap : D ≤ f₁ aStar - f₁ a := ha₀min haK
      have hbound : f₂ a - f₂ aStar ≤ B := hf₂_bound a ha
      have hba : b_seq n * B ≤ a_seq n * D := by
        have h1 : b_seq n / a_seq n * B ≤ D := by
          have := mul_le_mul_of_nonneg_right hn_ratio.le hB_pos.le
          rwa [div_mul_cancel₀ _ hB_pos.ne'] at this
        have h2 := mul_le_mul_of_nonneg_left h1 hn_pos.le
        have hsimp : a_seq n * (b_seq n / a_seq n * B) = b_seq n * B := by
          field_simp [hn_pos.ne']
        linarith
      have h1 := mul_le_mul_of_nonneg_left hgap hn_pos.le
      have h2 := mul_le_mul_of_nonneg_left hbound (hb_nonneg n)
      have h3 : 0 ≤ ε * b_seq n := mul_nonneg hε.le (hb_nonneg n)
      linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    refine Filter.Eventually.of_forall fun n a ha ↦ ?_
    have hnear : |a - aStar| < δ := by
      by_contra hfar
      have : a ∈ K := ⟨ha, not_lt.mp hfar⟩
      rw [hKne] at this
      exact this
    have hf2_close : f₂ a ≤ f₂ aStar + ε := by
      have hd : dist (f₂ a) (f₂ aStar) < ε := hδ_map ha (by simpa [Real.dist_eq] using hnear)
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).2]
    have h1 := mul_le_mul_of_nonneg_left (hf₁_le a ha) (ha_nonneg n)
    have h2 := mul_le_mul_of_nonneg_left hf2_close (hb_nonneg n)
    linarith

end TwoScaleMax

/-! ### 4. Linear Variational Objective, Unique Maximizer, and Envelope Derivative -/

section LinearVariational

/-- Continuity of `a ↦ linearLambda a θ lam` on `[0, 1]`. -/
theorem continuousOn_linearLambda (θ lam : ℝ) :
    ContinuousOn (fun a ↦ linearLambda a θ lam) (Set.Icc 0 1) := by
  have hcont : Continuous (fun a ↦ linearLambda a θ lam) := by
    have heq : (fun a ↦ linearLambda a θ lam) = fun a ↦
        θ * a - (1 - a) * Real.log (1 - a) - ((1 / 3 : ℝ) * a) * Real.log ((1 / 3 : ℝ) * a) -
          (2 / 3 : ℝ) * a - (1 / 3 : ℝ) * a * Real.log 6 + a * Real.log lam := by
      ext a
      rw [linearLambda_def]
    rw [heq]
    have h1 : Continuous (fun a : ℝ ↦ θ * a) := continuous_const.mul continuous_id
    have h2 : Continuous (fun a : ℝ ↦ (1 - a) * Real.log (1 - a)) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
    have h3 : Continuous (fun a : ℝ ↦ ((1 / 3 : ℝ) * a) * Real.log ((1 / 3 : ℝ) * a)) :=
      Real.continuous_mul_log.comp (continuous_const.mul continuous_id)
    have h4 : Continuous (fun a : ℝ ↦ (2 / 3 : ℝ) * a) := continuous_const.mul continuous_id
    have h5 : Continuous (fun a : ℝ ↦ (1 / 3 : ℝ) * a * Real.log 6) :=
      (continuous_const.mul continuous_id).mul continuous_const
    have h6 : Continuous (fun a : ℝ ↦ a * Real.log lam) := continuous_id.mul continuous_const
    exact ((((h1.sub h2).sub h3).sub h4).sub h5).add h6
  exact hcont.continuousOn

/-- Derivative of `a ↦ linearLambda a θ lam` on `(0, 1)`. -/
theorem hasDerivAt_linearLambda {a θ lam : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    HasDerivAt (fun x ↦ linearLambda x θ lam)
      (θ + Real.log (1 - a) - (1 / 3 : ℝ) * Real.log ((1 / 3 : ℝ) * a) -
        (1 / 3 : ℝ) * Real.log 6 + Real.log lam) a := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have ha3 : 0 < (1 / 3 : ℝ) * a := by positivity
  have d1 : HasDerivAt (fun x : ℝ ↦ θ * x) θ a := by
    simpa using (hasDerivAt_id a).const_mul θ
  have d_sub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) a := by
    simpa using (hasDerivAt_const a (1 : ℝ)).fun_sub (hasDerivAt_id a)
  have d2 : HasDerivAt (fun x : ℝ ↦ (1 - x) * Real.log (1 - x))
      ((-1) * Real.log (1 - a) + (1 - a) * (-1 / (1 - a))) a :=
    d_sub.fun_mul (d_sub.log h1a.ne')
  have d_a3 : HasDerivAt (fun x : ℝ ↦ (1 / 3 : ℝ) * x) (1 / 3 : ℝ) a := by
    simpa using (hasDerivAt_id a).const_mul (1 / 3 : ℝ)
  have d3 : HasDerivAt (fun x : ℝ ↦ ((1 / 3 : ℝ) * x) * Real.log ((1 / 3 : ℝ) * x))
      ((1 / 3 : ℝ) * Real.log ((1 / 3 : ℝ) * a) +
        ((1 / 3 : ℝ) * a) * ((1 / 3 : ℝ) / ((1 / 3 : ℝ) * a))) a :=
    d_a3.fun_mul (d_a3.log ha3.ne')
  have d4 : HasDerivAt (fun x : ℝ ↦ (2 / 3 : ℝ) * x) (2 / 3 : ℝ) a := by
    simpa using (hasDerivAt_id a).const_mul (2 / 3 : ℝ)
  have d5 : HasDerivAt (fun x : ℝ ↦ (1 / 3 : ℝ) * x * Real.log 6)
      ((1 / 3 : ℝ) * Real.log 6) a := by
    simpa using d_a3.mul_const (Real.log 6)
  have d6 : HasDerivAt (fun x : ℝ ↦ x * Real.log lam) (Real.log lam) a := by
    simpa using (hasDerivAt_id a).mul_const (Real.log lam)
  have hall := ((((d1.fun_sub d2).fun_sub d3).fun_sub d4).fun_sub d5).fun_add d6
  have hfun : (fun x : ℝ ↦
      θ * x - (1 - x) * Real.log (1 - x) - ((1 / 3 : ℝ) * x) * Real.log ((1 / 3 : ℝ) * x) -
        (2 / 3 : ℝ) * x - (1 / 3 : ℝ) * x * Real.log 6 + x * Real.log lam) =
      fun x ↦ linearLambda x θ lam := by
    ext x
    rw [linearLambda_def]
  rw [hfun] at hall
  convert hall using 1
  field_simp [h1a.ne', ha3.ne']
  ring

/-- First-order condition map `focMap lam a` whose solution to `focMap lam a = θ` gives the unique
interior maximizer of `linearLambda · θ lam`. -/
noncomputable def focMap (lam : ℝ) (a : ℝ) : ℝ :=
  -Real.log (1 - a) + (1 / 3 : ℝ) * Real.log ((1 / 3 : ℝ) * a) +
    (1 / 3 : ℝ) * Real.log 6 - Real.log lam

/-- Definitional expansion of `focMap`. -/
theorem focMap_def (lam a : ℝ) :
    focMap lam a =
      -Real.log (1 - a) + (1 / 3 : ℝ) * Real.log ((1 / 3 : ℝ) * a) +
        (1 / 3 : ℝ) * Real.log 6 - Real.log lam := by
  rfl

private lemma hasDerivAt_focMap (lam : ℝ) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    HasDerivAt (focMap lam) ((1 + 2 * a) / (3 * a * (1 - a))) a := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have ha3 : 0 < (1 / 3 : ℝ) * a := by positivity
  have d_sub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) a := by
    simpa using (hasDerivAt_const a (1 : ℝ)).fun_sub (hasDerivAt_id a)
  have d1 : HasDerivAt (fun x : ℝ ↦ -Real.log (1 - x)) (-((-1) / (1 - a))) a :=
    (d_sub.log h1a.ne').fun_neg
  have d_a3 : HasDerivAt (fun x : ℝ ↦ (1 / 3 : ℝ) * x) (1 / 3 : ℝ) a := by
    simpa using (hasDerivAt_id a).const_mul (1 / 3 : ℝ)
  have d2 : HasDerivAt (fun x : ℝ ↦ (1 / 3 : ℝ) * Real.log ((1 / 3 : ℝ) * x))
      ((1 / 3 : ℝ) * ((1 / 3 : ℝ) / ((1 / 3 : ℝ) * a))) a :=
    (d_a3.log ha3.ne').const_mul (1 / 3 : ℝ)
  have hall :=
    ((d1.fun_add d2).fun_add (hasDerivAt_const a ((1 / 3 : ℝ) * Real.log 6))).fun_sub
      (hasDerivAt_const a (Real.log lam))
  have hfun : (fun x : ℝ ↦
      -Real.log (1 - x) + (1 / 3 : ℝ) * Real.log ((1 / 3 : ℝ) * x) +
        (1 / 3 : ℝ) * Real.log 6 - Real.log lam) = focMap lam := by
    ext x; rw [focMap_def]
  rw [hfun] at hall
  convert hall using 1
  field_simp [h1a.ne', ha0.ne']
  ring

private lemma strictMonoOn_focMap (lam : ℝ) : StrictMonoOn (focMap lam) (Set.Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ ?_
  · intro x hx
    exact (hasDerivAt_focMap lam hx.1 hx.2).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hasDerivAt_focMap lam hx.1 hx.2).deriv]
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hnum : 0 < 1 + 2 * x := by linarith [hx.1]
    have hden : 0 < 3 * x * (1 - x) := mul_pos (mul_pos (by norm_num) hx.1) h1x
    exact div_pos hnum hden

private lemma exists_focMap_eq (θ lam : ℝ) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, focMap lam a = θ := by
  let c : ℝ := (1 / 3 : ℝ) * Real.log 6 - Real.log lam
  let M : ℝ := max (3 * (c + Real.log 2 - θ) + 1) (max (θ - c + Real.log 6 + 1) 1)
  have hM_pos : 0 < M :=
    lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _))
  let a₁ : ℝ := min (1 / 2) (Real.exp (-M))
  let a₂ : ℝ := max (1 / 2) (1 - Real.exp (-M))
  have hexp_lt1 : Real.exp (-M) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have ha₁_pos : 0 < a₁ := lt_min (by norm_num) (Real.exp_pos _)
  have ha₁_le_half : a₁ ≤ 1 / 2 := min_le_left _ _
  have ha₂_ge_half : 1 / 2 ≤ a₂ := le_max_left _ _
  have ha₂_lt1 : a₂ < 1 := max_lt (by norm_num) (by linarith [Real.exp_pos (-M)])
  have ha₁_le_a₂ : a₁ ≤ a₂ := le_trans ha₁_le_half ha₂_ge_half
  have hfoc_lo : focMap lam a₁ ≤ θ := by
    rw [focMap_def]
    have h1a : 1 / 2 ≤ 1 - a₁ := by linarith
    have hlog1 : -Real.log (1 - a₁) ≤ Real.log 2 := by
      have : Real.log (1 / 2 : ℝ) ≤ Real.log (1 - a₁) := Real.log_le_log (by norm_num) h1a
      rw [one_div, Real.log_inv] at this
      linarith
    have ha1_le_exp : a₁ ≤ Real.exp (-M) := min_le_right _ _
    have hlog2 : Real.log ((1 / 3 : ℝ) * a₁) ≤ -M := by
      have : (1 / 3 : ℝ) * a₁ ≤ Real.exp (-M) := by linarith [ha₁_pos]
      have h := Real.log_le_log (by positivity) this
      rwa [Real.log_exp] at h
    have hM1 : 3 * (c + Real.log 2 - θ) + 1 ≤ M := le_max_left _ _
    dsimp only [c] at hM1
    linarith
  have hfoc_hi : θ ≤ focMap lam a₂ := by
    rw [focMap_def]
    have h1a_le : 1 - a₂ ≤ Real.exp (-M) := by
      have : 1 - Real.exp (-M) ≤ a₂ := le_max_right _ _
      linarith
    have hlog1 : M ≤ -Real.log (1 - a₂) := by
      have h := Real.log_le_log (sub_pos.mpr ha₂_lt1) h1a_le
      rw [Real.log_exp] at h
      linarith
    have hlog2 : -Real.log 6 ≤ Real.log ((1 / 3 : ℝ) * a₂) := by
      have h : (1 / 6 : ℝ) ≤ (1 / 3 : ℝ) * a₂ := by linarith
      have h' := Real.log_le_log (by norm_num) h
      rwa [one_div, Real.log_inv] at h'
    have hM2 : θ - c + Real.log 6 + 1 ≤ M :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    dsimp only [c] at hM2
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 6)]
  have hcont : ContinuousOn (focMap lam) (Set.Icc a₁ a₂) := by
    intro x hx
    exact (hasDerivAt_focMap lam (lt_of_lt_of_le ha₁_pos hx.1)
      (lt_of_le_of_lt hx.2 ha₂_lt1)).continuousAt.continuousWithinAt
  have hmem : θ ∈ Set.Icc (focMap lam a₁) (focMap lam a₂) := ⟨hfoc_lo, hfoc_hi⟩
  obtain ⟨a, haIcc, hfa⟩ := intermediate_value_Icc ha₁_le_a₂ hcont hmem
  exact ⟨a, ⟨lt_of_lt_of_le ha₁_pos haIcc.1, lt_of_le_of_lt haIcc.2 ha₂_lt1⟩, hfa⟩

/-- Unique interior maximizer `a⋆(θ, λ) ∈ (0, 1)` of `linearLambda · θ lam` (for `0 < lam`,
and `0` otherwise). -/
noncomputable def linearAlphaStar (θ lam : ℝ) : ℝ :=
  if 0 < lam then Classical.choose (exists_focMap_eq θ lam) else 0

/-- For `0 < lam`, `linearAlphaStar θ lam` lies strictly in `(0, 1)`. -/
theorem linearAlphaStar_mem_Ioo {θ lam : ℝ} (hlam : 0 < lam) :
    linearAlphaStar θ lam ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [linearAlphaStar, ite_eq_left hlam]
  exact (Classical.choose_spec (exists_focMap_eq θ lam)).1

private lemma focMap_linearAlphaStar {θ lam : ℝ} (hlam : 0 < lam) :
    focMap lam (linearAlphaStar θ lam) = θ := by
  rw [linearAlphaStar, ite_eq_left hlam]
  exact (Classical.choose_spec (exists_focMap_eq θ lam)).2

/-- First-order stationarity equation satisfied by `linearAlphaStar θ lam`. -/
theorem linearAlphaStar_foc {θ lam : ℝ} (hlam : 0 < lam) :
    θ + Real.log (1 - linearAlphaStar θ lam) -
      (1 / 3 : ℝ) * Real.log ((1 / 3 : ℝ) * linearAlphaStar θ lam) -
      (1 / 3 : ℝ) * Real.log 6 + Real.log lam = 0 := by
  have h := focMap_linearAlphaStar (θ := θ) hlam
  rw [focMap_def] at h
  linarith

/-- Uniqueness of the interior solution to the first-order condition. -/
theorem eq_linearAlphaStar_of_foc {a θ lam : ℝ} (hlam : 0 < lam) (ha0 : 0 < a) (ha1 : a < 1)
    (hfoc : θ + Real.log (1 - a) - (1 / 3 : ℝ) * Real.log ((1 / 3 : ℝ) * a) -
      (1 / 3 : ℝ) * Real.log 6 + Real.log lam = 0) :
    a = linearAlphaStar θ lam := by
  have hfa : focMap lam a = θ := by
    rw [focMap_def]
    linarith
  have hfstar : focMap lam (linearAlphaStar θ lam) = θ := focMap_linearAlphaStar hlam
  exact (strictMonoOn_focMap lam).injOn ⟨ha0, ha1⟩ (linearAlphaStar_mem_Ioo hlam)
    (hfa.trans hfstar.symm)

/-- Strict global maximality of `linearAlphaStar θ lam` for `linearLambda · θ lam` on `[0, 1]`. -/
theorem linearLambda_lt_linearAlphaStar {a θ lam : ℝ} (hlam : 0 < lam)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hne : a ≠ linearAlphaStar θ lam) :
    linearLambda a θ lam < linearLambda (linearAlphaStar θ lam) θ lam := by
  set aStar := linearAlphaStar θ lam
  have haStar : aStar ∈ Set.Ioo (0 : ℝ) 1 := linearAlphaStar_mem_Ioo hlam
  have hcont := continuousOn_linearLambda θ lam
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : Set.Icc a aStar ⊆ Set.Icc 0 1 := fun x hx ↦
      ⟨le_trans ha.1 hx.1, le_trans hx.2 haStar.2.le⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x ↦ linearLambda x θ lam)
      (fun x ↦ θ - focMap lam x) hlt (hcont.mono hsub) (fun x hx ↦ by
        have hx0 : 0 < x := lt_of_le_of_lt ha.1 hx.1
        have hx1 : x < 1 := lt_trans hx.2 haStar.2
        convert hasDerivAt_linearLambda (θ := θ) (lam := lam) hx0 hx1 using 1
        rw [focMap_def]; ring)
    have hc_mem : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt ha.1 hc.1, lt_trans hc.2 haStar.2⟩
    have hderiv_pos : 0 < θ - focMap lam c := by
      have hmono := strictMonoOn_focMap lam hc_mem haStar hc.2
      rw [focMap_linearAlphaStar hlam] at hmono
      linarith
    have hdiv_pos : 0 < (linearLambda aStar θ lam - linearLambda a θ lam) / (aStar - a) := by
      rw [← hslope]; exact hderiv_pos
    have hnum_pos : 0 < linearLambda aStar θ lam - linearLambda a θ lam := by
      have hden : 0 < aStar - a := sub_pos.mpr hlt
      exact (div_pos_iff_of_pos_right hden).mp hdiv_pos
    linarith
  · have hsub : Set.Icc aStar a ⊆ Set.Icc 0 1 := fun x hx ↦
      ⟨le_trans haStar.1.le hx.1, le_trans hx.2 ha.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x ↦ linearLambda x θ lam)
      (fun x ↦ θ - focMap lam x) hgt (hcont.mono hsub) (fun x hx ↦ by
        have hx0 : 0 < x := lt_trans haStar.1 hx.1
        have hx1 : x < 1 := lt_of_lt_of_le hx.2 ha.2
        convert hasDerivAt_linearLambda (θ := θ) (lam := lam) hx0 hx1 using 1
        rw [focMap_def]; ring)
    have hc_mem : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans haStar.1 hc.1, lt_of_lt_of_le hc.2 ha.2⟩
    have hderiv_neg : θ - focMap lam c < 0 := by
      have hmono := strictMonoOn_focMap lam haStar hc_mem hc.1
      rw [focMap_linearAlphaStar hlam] at hmono
      linarith
    have hdiv_neg : (linearLambda a θ lam - linearLambda aStar θ lam) / (a - aStar) < 0 := by
      rw [← hslope]; exact hderiv_neg
    have hnum_neg : linearLambda a θ lam - linearLambda aStar θ lam < 0 := by
      have hden : 0 < a - aStar := sub_pos.mpr hgt
      exact (div_neg_iff.mp hdiv_neg).resolve_left (by intro h; linarith) |>.1
    linarith

/-- Non-strict global maximality of `linearAlphaStar θ lam` for `linearLambda · θ lam` on
`[0, 1]`. -/
theorem linearLambda_le_linearAlphaStar {a θ lam : ℝ} (hlam : 0 < lam)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    linearLambda a θ lam ≤ linearLambda (linearAlphaStar θ lam) θ lam := by
  by_cases hne : a = linearAlphaStar θ lam
  · rw [hne]
  · exact (linearLambda_lt_linearAlphaStar hlam ha hne).le

/-- `lambdaStarMax θ lam` is attained at `linearAlphaStar θ lam`. -/
theorem lambdaStarMax_eq_linearLambda_alphaStar {θ lam : ℝ} (hlam : 0 < lam) :
    lambdaStarMax θ lam = linearLambda (linearAlphaStar θ lam) θ lam := by
  rw [lambdaStarMax_def]
  have haStar_Icc : linearAlphaStar θ lam ∈ Set.Icc (0 : ℝ) 1 :=
    Set.Ioo_subset_Icc_self (linearAlphaStar_mem_Ioo hlam)
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨linearLambda (linearAlphaStar θ lam) θ lam,
        linearAlphaStar θ lam, haStar_Icc, rfl⟩ ?_
    rintro y ⟨a, ha, rfl⟩
    exact linearLambda_le_linearAlphaStar hlam ha
  · refine le_csSup ?_ ⟨linearAlphaStar θ lam, haStar_Icc, rfl⟩
    refine ⟨linearLambda (linearAlphaStar θ lam) θ lam, ?_⟩
    rintro y ⟨a, ha, rfl⟩
    exact linearLambda_le_linearAlphaStar hlam ha

/-- Every `a ∈ [0, 1]` satisfies `linearLambda a θ lam ≤ lambdaStarMax θ lam`. -/
theorem linearLambda_le_lambdaStarMax {a θ lam : ℝ} (hlam : 0 < lam)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    linearLambda a θ lam ≤ lambdaStarMax θ lam := by
  rw [lambdaStarMax_eq_linearLambda_alphaStar hlam]
  exact linearLambda_le_linearAlphaStar hlam ha

private lemma continuousAt_linearAlphaStar {θ lam : ℝ} (hlam : 0 < lam) :
    ContinuousAt (fun t ↦ linearAlphaStar t lam) θ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  set a₀ := linearAlphaStar θ lam
  have ha₀ : a₀ ∈ Set.Ioo (0 : ℝ) 1 := linearAlphaStar_mem_Ioo hlam
  let r : ℝ := min (ε / 2) (min (a₀ / 2) ((1 - a₀) / 2))
  have hr_pos : 0 < r :=
    lt_min (half_pos hε) (lt_min (half_pos ha₀.1) (half_pos (sub_pos.mpr ha₀.2)))
  let a₁ : ℝ := a₀ - r
  let a₂ : ℝ := a₀ + r
  have hr_le1 : r ≤ a₀ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr_le2 : r ≤ (1 - a₀) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hr_le_eps : r ≤ ε / 2 := min_le_left _ _
  have ha₁ : a₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ha₀.1], by linarith [ha₀.2]⟩
  have ha₂ : a₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ha₀.1], by linarith [ha₀.2]⟩
  have hlt1 : focMap lam a₁ < θ := by
    rw [← focMap_linearAlphaStar (θ := θ) hlam]
    exact strictMonoOn_focMap lam ha₁ ha₀ (by linarith)
  have hlt2 : θ < focMap lam a₂ := by
    rw [← focMap_linearAlphaStar (θ := θ) hlam]
    exact strictMonoOn_focMap lam ha₀ ha₂ (by linarith)
  let δ : ℝ := min (θ - focMap lam a₁) (focMap lam a₂ - θ)
  have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hlt1) (sub_pos.mpr hlt2)
  refine ⟨δ, hδ_pos, ?_⟩
  intro t ht
  rw [Real.dist_eq] at ht ⊢
  have ht_lo : focMap lam a₁ < t := by
    have : t - θ > -δ := (abs_lt.mp ht).1
    have : δ ≤ θ - focMap lam a₁ := min_le_left _ _
    linarith
  have ht_hi : t < focMap lam a₂ := by
    have : t - θ < δ := (abs_lt.mp ht).2
    have : δ ≤ focMap lam a₂ - θ := min_le_right _ _
    linarith
  have hat := linearAlphaStar_mem_Ioo (θ := t) hlam
  have hfat : focMap lam (linearAlphaStar t lam) = t := focMap_linearAlphaStar hlam
  have hgt_a1 : a₁ < linearAlphaStar t lam := by
    by_contra hle
    have h := (strictMonoOn_focMap lam).monotoneOn hat ha₁ (not_lt.mp hle)
    linarith
  have hlt_a2 : linearAlphaStar t lam < a₂ := by
    by_contra hge
    have h := (strictMonoOn_focMap lam).monotoneOn ha₂ hat (not_lt.mp hge)
    linarith
  rw [abs_lt]
  constructor <;> linarith

private lemma hasDerivAt_linearAlphaStar_at {θ lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    HasDerivAt (fun s ↦ linearAlphaStar (θ + s) lam)
      (3 * linearAlphaStar (θ + t) lam * (1 - linearAlphaStar (θ + t) lam) /
        (1 + 2 * linearAlphaStar (θ + t) lam)) t := by
  set a := linearAlphaStar (θ + t) lam
  have ha : a ∈ Set.Ioo (0 : ℝ) 1 := linearAlphaStar_mem_Ioo hlam
  have hderiv_foc : HasDerivAt (focMap lam) ((1 + 2 * a) / (3 * a * (1 - a))) a :=
    hasDerivAt_focMap lam ha.1 ha.2
  have hf'_pos : 0 < (1 + 2 * a) / (3 * a * (1 - a)) := by
    have h1a : 0 < 1 - a := sub_pos.mpr ha.2
    have hnum : 0 < 1 + 2 * a := by linarith [ha.1]
    have hden : 0 < 3 * a * (1 - a) := mul_pos (mul_pos (by norm_num) ha.1) h1a
    exact div_pos hnum hden
  have hinv_base : HasDerivAt (fun u ↦ linearAlphaStar u lam)
      (((1 + 2 * a) / (3 * a * (1 - a)))⁻¹) (θ + t) := by
    refine HasDerivAt.of_local_left_inverse (continuousAt_linearAlphaStar hlam)
      hderiv_foc hf'_pos.ne' ?_
    exact Filter.Eventually.of_forall fun u ↦ focMap_linearAlphaStar (θ := u) hlam
  have hcomp : HasDerivAt (fun s ↦ linearAlphaStar (θ + s) lam)
      (((1 + 2 * a) / (3 * a * (1 - a)))⁻¹ * 1) t := by
    have hadd : HasDerivAt (fun s : ℝ ↦ θ + s) 1 t := by
      simpa using (hasDerivAt_const t θ).fun_add (hasDerivAt_id t)
    exact hinv_base.comp t hadd
  convert hcomp using 1
  rw [mul_one, inv_div]

/-- Derivative of `t ↦ linearAlphaStar (θ + t) lam` at `t = 0`. -/
theorem hasDerivAt_linearAlphaStar {θ lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (fun t ↦ linearAlphaStar (θ + t) lam)
      (3 * linearAlphaStar θ lam * (1 - linearAlphaStar θ lam) /
        (1 + 2 * linearAlphaStar θ lam)) 0 := by
  simpa using hasDerivAt_linearAlphaStar_at (θ := θ) hlam 0

/-- Envelope derivative of `s ↦ lambdaStarMax (θ + s) lam` at an arbitrary point `t`. -/
theorem hasDerivAt_lambdaStarMax_at {θ lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    HasDerivAt (fun s ↦ lambdaStarMax (θ + s) lam) (linearAlphaStar (θ + t) lam) t := by
  set α : ℝ → ℝ := fun s ↦ linearAlphaStar (θ + s) lam
  set a : ℝ := α t
  set α' : ℝ := 3 * a * (1 - a) / (1 + 2 * a)
  have hα : HasDerivAt α α' t := hasDerivAt_linearAlphaStar_at (θ := θ) hlam t
  have ha : a ∈ Set.Ioo (0 : ℝ) 1 := linearAlphaStar_mem_Ioo hlam
  have h1a : 0 < 1 - a := sub_pos.mpr ha.2
  have ha3 : 0 < (1 / 3 : ℝ) * a := mul_pos (by norm_num) ha.1
  have hadd : HasDerivAt (fun s : ℝ ↦ θ + s) 1 t := by
    simpa using (hasDerivAt_const t θ).fun_add (hasDerivAt_id t)
  have d1 : HasDerivAt (fun s : ℝ ↦ (θ + s) * α s) (1 * a + (θ + t) * α') t :=
    hadd.fun_mul hα
  have d_sub : HasDerivAt (fun s : ℝ ↦ 1 - α s) (-α') t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub hα
  have d2 : HasDerivAt (fun s : ℝ ↦ (1 - α s) * Real.log (1 - α s))
      ((-α') * Real.log (1 - a) + (1 - a) * ((-α') / (1 - a))) t :=
    d_sub.fun_mul (d_sub.log h1a.ne')
  have d_a3 : HasDerivAt (fun s : ℝ ↦ (1 / 3 : ℝ) * α s) ((1 / 3 : ℝ) * α') t :=
    hα.const_mul (1 / 3 : ℝ)
  have d3 : HasDerivAt (fun s : ℝ ↦ ((1 / 3 : ℝ) * α s) * Real.log ((1 / 3 : ℝ) * α s))
      (((1 / 3 : ℝ) * α') * Real.log ((1 / 3 : ℝ) * a) +
        ((1 / 3 : ℝ) * a) * (((1 / 3 : ℝ) * α') / ((1 / 3 : ℝ) * a))) t :=
    d_a3.fun_mul (d_a3.log ha3.ne')
  have d4 : HasDerivAt (fun s : ℝ ↦ (2 / 3 : ℝ) * α s) ((2 / 3 : ℝ) * α') t :=
    hα.const_mul (2 / 3 : ℝ)
  have d5 : HasDerivAt (fun s : ℝ ↦ (1 / 3 : ℝ) * α s * Real.log 6)
      (((1 / 3 : ℝ) * α') * Real.log 6) t :=
    d_a3.mul_const (Real.log 6)
  have d6 : HasDerivAt (fun s : ℝ ↦ α s * Real.log lam) (α' * Real.log lam) t :=
    hα.mul_const (Real.log lam)
  have hall := ((((d1.fun_sub d2).fun_sub d3).fun_sub d4).fun_sub d5).fun_add d6
  have hfun : (fun s : ℝ ↦
      (θ + s) * α s - (1 - α s) * Real.log (1 - α s) -
        ((1 / 3 : ℝ) * α s) * Real.log ((1 / 3 : ℝ) * α s) -
        (2 / 3 : ℝ) * α s - (1 / 3 : ℝ) * α s * Real.log 6 + α s * Real.log lam) =
      fun s ↦ lambdaStarMax (θ + s) lam := by
    ext s
    rw [lambdaStarMax_eq_linearLambda_alphaStar hlam, linearLambda_def]
  rw [hfun] at hall
  have hfoc := linearAlphaStar_foc (θ := θ + t) hlam
  convert hall using 1
  have hcancel1 : (1 - a) * ((-α') / (1 - a)) = -α' := by field_simp [h1a.ne']
  have hcancel2 : ((1 / 3 : ℝ) * a) * (((1 / 3 : ℝ) * α') / ((1 / 3 : ℝ) * a)) =
      (1 / 3 : ℝ) * α' := by field_simp [ha.1.ne']
  rw [hcancel1, hcancel2]
  have hfactor :
      1 * a + (θ + t) * α' - (-α' * Real.log (1 - a) + -α') -
          ((1 / 3 : ℝ) * α' * Real.log ((1 / 3 : ℝ) * a) + (1 / 3 : ℝ) * α') -
          (2 / 3 : ℝ) * α' - (1 / 3 : ℝ) * α' * Real.log 6 + α' * Real.log lam =
        a + α' * ((θ + t) + Real.log (1 - a) - (1 / 3 : ℝ) * Real.log ((1 / 3 : ℝ) * a) -
          (1 / 3 : ℝ) * Real.log 6 + Real.log lam) := by
    ring
  rw [hfactor]
  change a = a + α' * ((θ + t) + Real.log (1 - linearAlphaStar (θ + t) lam) -
    (1 / 3 : ℝ) * Real.log ((1 / 3 : ℝ) * linearAlphaStar (θ + t) lam) -
    (1 / 3 : ℝ) * Real.log 6 + Real.log lam)
  rw [hfoc, mul_zero, add_zero]

/-- Envelope derivative of `t ↦ lambdaStarMax (θ + t) lam` at `t = 0`. -/
theorem hasDerivAt_lambdaStarMax {θ lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (fun t ↦ lambdaStarMax (θ + t) lam) (linearAlphaStar θ lam) 0 := by
  simpa using hasDerivAt_lambdaStarMax_at (θ := θ) hlam 0

/-- Everywhere differentiability of `t ↦ lambdaStarMax (θ + t) lam` for `0 < lam`. -/
theorem differentiable_lambdaStarMax {θ lam : ℝ} (hlam : 0 < lam) :
    Differentiable ℝ (fun t ↦ lambdaStarMax (θ + t) lam) :=
  fun t ↦ (hasDerivAt_lambdaStarMax_at (θ := θ) hlam t).differentiableAt

end LinearVariational

end Papers.arxiv_2406_17390
