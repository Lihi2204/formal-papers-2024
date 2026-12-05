module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tingyu Tao, "Optimization of the Implicit Constant for Upper Bounds for Moments of the Riemann
Zeta Function", arXiv:2407.20023 (v1), https://arxiv.org/abs/2407.20023v1. Original paper
copyright (c) 2024 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2407_20023/README.md. -/

public import Papers.arxiv_2407_20023.Parameters
public import PaperLib.NumberTheory.ZetaMoments.CosineDiagonal
public import PaperLib.NumberTheory.Analytic.HarperSplitting

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Shared Truncated-Exponential, Scale, and Tail Helpers for Harper Splitting

Shared analytic, Mertens, Stirling, truncated-exponential, degree-sum, and Markov-tail lemmas
with minimal per-lemma parameter hypotheses, together with specializations to the rational
parameter triple $(c_1, c_2, c_3) = (5 / 2, 93 / 5, 3 / 4)$ used across the Harper moment bounds
of Tingyu Tao, *Optimization of the Implicit Constant for Upper Bounds for Moments of the Riemann
Zeta Function* (`arXiv:2407.20023v1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2407_20023`:
- **Stirling and truncated exponentials**: `factorial_le_exp_mul_self_mul_div_exp_pow`,
  `exp_two_mul_le_mul_norm_sq_truncExp_of_abs_le`.
- **Scale setup and prime-sum rewrites**: `harper_scale_setup_param`,
  `harperBeta_harperIndex_le_exp_neg_one`, `harper_scale_setup`,
  `harper_log_sq_le_T_rpow_beta_param`, `harper_log_sq_le_T_rpow_beta`,
  `harperG_eq_sum_harperWeight_param`, `harperG_eq_sum_harperWeight`,
  `harperG_re_eq_cosPrimeSum_param`, `harperG_re_eq_cosPrimeSum`.
- **Weighted Mertens diagonal and product truncation**: `harper_diag_mertens_le_param`,
  `harper_diag_mertens_le`, `harperTruncCutoff`, `harperTruncCutoff_def`, `harperTruncCutoff_le`,
  `harper_prod_truncExp_bound_param`, `harper_prod_truncExp_bound`,
  `harper_prod_max_pow_le_param`, `harper_prod_max_pow_le`.
- **Degree-sum and Markov tail estimates**: `harper_lemma1_deg_sum_le_param`,
  `harper_lemma1_deg_sum_le`, `harper_lemma2_deg_sum_le_param`, `harper_lemma2_deg_sum_le`,
  `harper_tail_bound_param`, `harper_tail_bound`, `harper_integrand_integrableOn_param`,
  `harper_integrand_integrableOn`, `harper_ceil_rpow_le`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2407.20023v1`), Section 3
(`\section{Proofs of the Lemmas}`, lines 270–345).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory AnalyticNumberTheory Finset

namespace Papers.arxiv_2407_20023

/-! ### Stirling Upper Bound and Truncated-Exponential Comparison -/

/-- Effective Stirling upper bound $n! \le e \cdot n \cdot (n / e)^n$ for all $n \ge 1$. -/
theorem factorial_le_exp_mul_self_mul_div_exp_pow (n : ℕ) (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤ Real.exp 1 * (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n := by
  let v : ℕ → ℝ := fun k ↦ (k.factorial : ℝ) / ((k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k)
  have hmono : ∀ k : ℕ, 1 ≤ k → v (k + 1) ≤ v k := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have hlog_le : Real.log ((k : ℝ) / ((k : ℝ) + 1)) ≤ -(1 / ((k : ℝ) + 1)) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      have hsub : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by field_simp; ring
      linarith
    have hpow_le : ((k : ℝ) / ((k : ℝ) + 1)) ^ (k + 1) ≤ Real.exp (-1) := by
      rw [← Real.exp_log (pow_pos (div_pos hk_pos hk1_pos) (k + 1)), Real.log_pow]
      refine Real.exp_le_exp.mpr ?_
      have h1 := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ ((k + 1 : ℕ) : ℝ))
      have h2 : ((k + 1 : ℕ) : ℝ) * (-(1 / ((k : ℝ) + 1))) = -1 := by push_cast; field_simp
      linarith
    have hratio : Real.exp 1 * ((k : ℝ) / ((k : ℝ) + 1)) ^ (k + 1) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left hpow_le he_pos.le
      rwa [Real.exp_neg, mul_inv_cancel₀ he_pos.ne'] at h1
    have hv_eq : v (k + 1) = v k * (Real.exp 1 * ((k : ℝ) / ((k : ℝ) + 1)) ^ (k + 1)) := by
      dsimp [v]; rw [Nat.factorial_succ, pow_succ, pow_succ, div_pow, div_pow, div_pow]; push_cast
      field_simp [hk_pos.ne', hk1_pos.ne', he_pos.ne',
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) : (k.factorial : ℝ) ≠ 0)]
    rw [hv_eq]
    exact (mul_le_mul_of_nonneg_left hratio (by dsimp [v]; positivity)).trans_eq (mul_one _)
  have hv_le : v n ≤ v 1 := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (hmono k hk).trans ih
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [show v 1 = Real.exp 1 by dsimp [v]; simp] at hv_le
  exact ((div_le_iff₀ (by positivity)).mp hv_le).trans_eq (by ring)

private lemma real_exp_neg_sub_sum_abs_le (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    |Real.exp (-u) - ∑ m ∈ range k, (-u) ^ m / (m.factorial : ℝ)| ≤
      u ^ k / (k.factorial : ℝ) := by
  let h : ℕ → ℝ → ℝ := fun j v ↦ Real.exp (-v) - ∑ m ∈ range j, (-v) ^ m / (m.factorial : ℝ)
  change |h k u| ≤ u ^ k / (k.factorial : ℝ)
  induction k generalizing u with
  | zero =>
    dsimp [h]; simp only [sub_zero, pow_zero, Nat.cast_one, div_one, abs_of_pos (Real.exp_pos (-u))]
    exact Real.exp_le_one_iff.mpr (by linarith)
  | succ k ih =>
    have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) u, HasDerivAt (h (k + 1)) (-h k v) v := fun v _ ↦ by
      have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-v)) v := by
        simpa using (hasDerivAt_neg v).exp
      have hsum : HasDerivAt (fun x : ℝ ↦ ∑ m ∈ range (k + 1), (-x) ^ m / (m.factorial : ℝ))
          (-∑ m ∈ range k, (-v) ^ m / (m.factorial : ℝ)) v := by
        have hterm : ∀ m ∈ range (k + 1), HasDerivAt (fun x : ℝ ↦ (-x) ^ m / (m.factorial : ℝ))
              (if m = 0 then 0 else -((-v) ^ (m - 1) / ((m - 1).factorial : ℝ))) v :=
          fun m _ ↦ by
            cases m with
            | zero => simp [hasDerivAt_const]
            | succ j =>
              simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
              have hp : HasDerivAt (fun x : ℝ ↦ (-x) ^ (j + 1))
                  (((j + 1 : ℕ) : ℝ) * (-v) ^ j * (-1)) v :=
                (hasDerivAt_pow (j + 1) (-v)).comp v (hasDerivAt_id v).neg
              convert hp.div_const (((j + 1).factorial : ℕ) : ℝ) using 1
              rw [Nat.factorial_succ]; push_cast
              field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)]
        convert HasDerivAt.fun_sum hterm using 1; rw [sum_range_succ']; simp [sum_neg_distrib]
      convert hexp.sub hsum using 1; dsimp [h]; ring
    have hcont : Continuous (fun v : ℝ ↦ -h k v) := by dsimp [h]; fun_prop
    have hftc :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 u)
    rw [show h (k + 1) 0 = 0 by dsimp [h]; rw [sum_range_succ', sum_eq_zero] <;> simp,
      sub_zero] at hftc
    rw [← hftc]
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hu
      (hcont.abs.intervalIntegrable 0 u)
      ((by fun_prop : Continuous fun v : ℝ ↦ v ^ k / (k.factorial : ℝ)).intervalIntegrable 0 u)
      fun v hv ↦ by rw [abs_neg]; exact ih hv.1
    refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume) hu).trans
      (hmono.trans_eq ?_)
    rw [show (fun v : ℝ ↦ v ^ k / (k.factorial : ℝ)) =
        fun v ↦ (k.factorial : ℝ)⁻¹ * v ^ k by ext v; rw [div_eq_inv_mul],
      intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero,
      Nat.factorial_succ]
    push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]

private lemma exp_five_fourth_div_four_lt : Real.exp (5 / 4 : ℝ) / 4 < 7 / 8 := by
  have he1 : Real.exp 1 < 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
  have hpow : (Real.exp (5 / 4 : ℝ)) ^ 4 < (7 / 2 : ℝ) ^ 4 := by
    rw [show (Real.exp (5 / 4 : ℝ)) ^ 4 = Real.exp 5 by rw [← Real.exp_nat_mul]; norm_num,
      show Real.exp (5 : ℝ) = (Real.exp 1) ^ 5 by rw [← Real.exp_nat_mul]; norm_num]
    exact (pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
  linarith [lt_of_pow_lt_pow_left₀ 4 (by norm_num) hpow]

/-- Quantitative truncated-exponential comparison: for $r \ge 11$ and $|x| \le r / 4$,
$\exp(2 x) \le (1 + 4 (7 / 8)^r) \|T_r(x)\|^2$. -/
theorem exp_two_mul_le_mul_norm_sq_truncExp_of_abs_le {r : ℕ} {x : ℝ}
    (hr : 11 ≤ r) (hx : |x| ≤ (r : ℝ) / 4) : Real.exp (2 * x) ≤
      (1 + 4 * (7 / 8 : ℝ) ^ r) * ‖truncExp r (x : ℂ)‖ ^ 2 := by
  let ε : ℝ := (7 / 8 : ℝ) ^ r
  have herr_abs : ‖Complex.exp (x : ℂ) - truncExp r (x : ℂ)‖ ≤ ε * Real.exp x := by
    have hpow_fac : ((r : ℝ) / 4) ^ (r + 1) / ((r + 1).factorial : ℝ) ≤
        (Real.exp 1 / 4) ^ (r + 1) := by
      have hnum : ((r : ℝ) / 4) ^ (r + 1) ≤ (((r + 1 : ℕ) : ℝ) / 4) ^ (r + 1) :=
        pow_le_pow_left₀ (by positivity) (by push_cast; linarith) (r + 1)
      refine ((div_le_div_of_nonneg_right hnum (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (div_exp_pow_le_factorial (r + 1)))).trans_eq ?_
      rw [div_pow, div_pow, div_pow]
      field_simp [(by positivity : ((r + 1 : ℕ) : ℝ) ≠ 0), (Real.exp_pos 1).ne']
    by_cases hx0 : 0 ≤ x
    · have hnorm := norm_exp_sub_truncExp_le r (x : ℂ)
      rw [show ‖(x : ℂ)‖ = x by simp [Real.norm_of_nonneg hx0]] at hnorm
      have hx_le : x ≤ (r : ℝ) / 4 := (le_abs_self x).trans hx
      have hpow_le : (Real.exp 1 / 4) ^ (r + 1) ≤ ε :=
        (pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_lt_d9]) (r + 1)).trans
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ r))
      calc ‖Complex.exp (x : ℂ) - truncExp r (x : ℂ)‖
          ≤ x ^ (r + 1) / ((r + 1).factorial : ℝ) * Real.exp x := hnorm
        _ ≤ ((r : ℝ) / 4) ^ (r + 1) / ((r + 1).factorial : ℝ) * Real.exp x := by gcongr
        _ ≤ (Real.exp 1 / 4) ^ (r + 1) * Real.exp x := by gcongr
        _ ≤ ε * Real.exp x := by gcongr
    · push Not at hx0; set y : ℝ := -x
      have hy0 : 0 ≤ y := by linarith
      have hy_le : y ≤ (r : ℝ) / 4 := by rwa [abs_of_neg hx0] at hx
      have hreal_eq : ‖Complex.exp (x : ℂ) - truncExp r (x : ℂ)‖ =
          |Real.exp (-y) - ∑ m ∈ range (r + 1), (-y) ^ m / (m.factorial : ℝ)| := by
        rw [truncExp_def]; have hcast : Complex.exp (x : ℂ) -
              ∑ m ∈ range (r + 1), (x : ℂ) ^ m / (m.factorial : ℂ) =
            ((Real.exp (-y) - ∑ m ∈ range (r + 1), (-y) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) := by
          push_cast; simp [y, ← Complex.ofReal_exp]
        rw [hcast, Complex.norm_real, Real.norm_eq_abs]
      have h1_eq : (1 : ℝ) = Real.exp y * Real.exp x := by rw [← Real.exp_add]; simp [y]
      have hexp_prod : (Real.exp 1 / 4) ^ (r + 1) * Real.exp ((r : ℝ) / 4) ≤ ε := by
        have hrew : (Real.exp 1 / 4) ^ (r + 1) * Real.exp ((r : ℝ) / 4) =
            (Real.exp 1 / 4) * (Real.exp (5 / 4 : ℝ) / 4) ^ r := by
          rw [show Real.exp ((r : ℝ) / 4) = (Real.exp (1 / 4 : ℝ)) ^ r by
              rw [← Real.exp_nat_mul]; congr 1; ring,
            pow_succ', mul_assoc, ← mul_pow,
            show Real.exp 1 / 4 * Real.exp (1 / 4 : ℝ) = Real.exp (5 / 4 : ℝ) / 4 by
              rw [mul_comm, ← mul_div_assoc, ← Real.exp_add]; norm_num]
        rw [hrew]
        have he4_le1 : Real.exp 1 / 4 ≤ 1 := by linarith [Real.exp_one_lt_d9]
        have h54_le : Real.exp (5 / 4 : ℝ) / 4 ≤ 7 / 8 := exp_five_fourth_div_four_lt.le
        calc (Real.exp 1 / 4) * (Real.exp (5 / 4 : ℝ) / 4) ^ r ≤ 1 * (7 / 8 : ℝ) ^ r := by gcongr
          _ = ε := one_mul _
      calc ‖Complex.exp (x : ℂ) - truncExp r (x : ℂ)‖ ≤ y ^ (r + 1) / ((r + 1).factorial : ℝ) :=
            hreal_eq ▸ real_exp_neg_sub_sum_abs_le (r + 1) hy0
        _ ≤ ((r : ℝ) / 4) ^ (r + 1) / ((r + 1).factorial : ℝ) := by gcongr
        _ ≤ (Real.exp 1 / 4) ^ (r + 1) := hpow_fac
        _ = (Real.exp 1 / 4) ^ (r + 1) * (Real.exp y * Real.exp x) := by rw [← h1_eq, mul_one]
        _ ≤ (Real.exp 1 / 4) ^ (r + 1) * (Real.exp ((r : ℝ) / 4) * Real.exp x) := by gcongr
        _ = ((Real.exp 1 / 4) ^ (r + 1) * Real.exp ((r : ℝ) / 4)) * Real.exp x := by ring
        _ ≤ ε * Real.exp x := by gcongr
  have hε_nn : 0 ≤ ε := by positivity
  have hε_le : ε ≤ 1 / 4 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr).trans (by norm_num)
  have hrev := norm_sub_norm_le (Complex.exp (x : ℂ)) (truncExp r (x : ℂ))
  rw [Complex.norm_exp, Complex.ofReal_re] at hrev
  have hsq : (1 - ε) ^ 2 * Real.exp (2 * x) ≤ ‖truncExp r (x : ℂ)‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (mul_nonneg (by linarith) (Real.exp_pos x).le)
      (by linarith : (1 - ε) * Real.exp x ≤ ‖truncExp r (x : ℂ)‖) 2
    have hexp2 : (Real.exp x) ^ 2 = Real.exp (2 * x) := by rw [← Real.exp_nat_mul]; simp
    simpa [mul_pow, hexp2] using h1
  have hpoly : 1 ≤ (1 + 4 * ε) * (1 - ε) ^ 2 := by nlinarith [sq_nonneg ε]
  calc Real.exp (2 * x) ≤ (1 + 4 * ε) * (1 - ε) ^ 2 * Real.exp (2 * x) := by
        simpa using mul_le_mul_of_nonneg_right hpoly (Real.exp_pos (2 * x)).le
    _ = (1 + 4 * ε) * ((1 - ε) ^ 2 * Real.exp (2 * x)) := by ring
    _ ≤ (1 + 4 * ε) * ‖truncExp r (x : ℂ)‖ ^ 2 := by gcongr

/-! ### Shared Parameter, Scale, Mertens, and Truncation Helpers -/

private lemma sum_range_pow_le_div {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ m ∈ range n, r ^ m ≤ 1 / (1 - r) := by
  have heq : (∑ m ∈ range n, r ^ m) * (1 - r) = 1 - r ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, add_mul, ih]; ring
  rw [le_div_iff₀ (by linarith), heq]; linarith [pow_nonneg hr0 n]

private lemma exp_93_div_20_gt_104 : (104 : ℝ) < Real.exp (93 / 20 : ℝ) := by
  have he1 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he4 : (2718 / 1000 : ℝ) ^ 4 ≤ Real.exp 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) he1 4
  have he_tail := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 13 / 20) 4
  have hsum_gt : (104 : ℝ) < (2718 / 1000 : ℝ) ^ 4 *
      ∑ i ∈ range 4, (13 / 20 : ℝ) ^ i / (i.factorial : ℝ) := by
    norm_num [sum_range_succ]
  calc (104 : ℝ) < (2718 / 1000 : ℝ) ^ 4 *
          ∑ i ∈ range 4, (13 / 20 : ℝ) ^ i / (i.factorial : ℝ) := hsum_gt
    _ ≤ Real.exp 4 * Real.exp (13 / 20 : ℝ) := by gcongr
    _ = Real.exp (93 / 20 : ℝ) := by rw [← Real.exp_add]; norm_num

/-- Upper bound $\log c_1 < 1$ for $c_1 = 5 / 2$. -/
theorem log_taoC1_lt_one : Real.log taoC1 < 1 := by
  rw [taoC1_def, Real.log_lt_iff_lt_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]

/-- Lower bound $1 / 2 < \log c_1$ for $c_1 = 5 / 2$. -/
theorem half_lt_log_taoC1 : 1 / 2 < Real.log taoC1 := by
  have h1 : Real.log 2 < Real.log taoC1 := by
    rw [taoC1_def]; exact Real.log_lt_log (by norm_num) (by norm_num)
  linarith [Real.log_two_gt_d9]

/-- Elementary upper bound $M < 2 / 3$ for the Meissel--Mertens constant. -/
theorem meisselMertensConstant_lt_two_thirds :
    EulerProduct.meisselMertensConstant < 2 / 3 := by
  have htsum : 0 ≤ ∑' p : ℕ, EulerProduct.primeLogDefect p :=
    tsum_nonneg EulerProduct.primeLogDefect_nonneg
  linarith [EulerProduct.meisselMertensConstant_add_tsum_primeLogDefect,
    Real.eulerMascheroniConstant_lt_two_thirds]

private lemma sum_Icc_sub_eq_sum_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ i ∈ Icc 1 n, f (n - i) = ∑ m ∈ range n, f m := by
  refine sum_bij (fun i _ ↦ n - i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i hi; rw [mem_Icc] at hi; rw [mem_range]; omega
  · intro a ha b hb hab; rw [mem_Icc] at ha hb; omega
  · intro m hm; rw [mem_range] at hm; exact ⟨n - m, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩

private lemma prod_range_eq_prod_Icc {α : Type*} [CommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∏ i ∈ range n, f (i + 1) = ∏ i ∈ Icc 1 n, f i := by
  refine prod_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i hi; rw [mem_range] at hi; exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro _ _ _ _ h; omega
  · intro i hi; rw [mem_Icc] at hi; exact ⟨i - 1, mem_range.mpr (by omega), by omega⟩

/-- Master scale inequalities for any $c_1 > 1$, $k \ge 1$, and
$T \ge \exp(\exp((10000 k)^2))$. -/
theorem harper_scale_setup_param {c₁ : ℝ} (hc₁ : 1 < c₁)
    {k T : ℝ} (hk : 1 ≤ k) (hT_ge : Real.exp (Real.exp ((10000 * k) ^ 2)) ≤ T) :
    Real.exp 1 < T ∧ (10000 * k) ^ 2 ≤ Real.log (Real.log T) ∧
      (10 ^ 8 : ℝ) ≤ Real.log (Real.log T) ∧ Real.exp (10 ^ 8 : ℝ) ≤ Real.log T ∧
      (10 ^ 7 : ℝ) ≤ harperBeta c₁ T 1 * Real.log T ∧
      (∀ i : ℕ, 1 ≤ i → 2 ≤ T ^ harperBeta c₁ T i) := by
  have h10_8_le : (10 ^ 8 : ℝ) ≤ (10000 * k) ^ 2 := by nlinarith
  have hT_exp_pos : 0 < Real.exp (Real.exp ((10000 * k) ^ 2)) := Real.exp_pos _
  have hT_pos : 0 < T := hT_exp_pos.trans_le hT_ge
  have hlogT_ge : Real.exp ((10000 * k) ^ 2) ≤ Real.log T :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log hT_exp_pos hT_ge)
  have hlogT_exp8 : Real.exp (10 ^ 8 : ℝ) ≤ Real.log T :=
    (Real.exp_le_exp.mpr h10_8_le).trans hlogT_ge
  have hlogT_pos : 0 < Real.log T := (Real.exp_pos _).trans_le hlogT_exp8
  have hloglog_ge : (10000 * k) ^ 2 ≤ Real.log (Real.log T) :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hlogT_ge)
  have hloglog_10_8 : (10 ^ 8 : ℝ) ≤ Real.log (Real.log T) := h10_8_le.trans hloglog_ge
  have hT_gt_e : Real.exp 1 < T :=
    (Real.exp_lt_exp.mpr (Real.one_lt_exp_iff.mpr (by norm_num))).trans_le
      ((Real.exp_le_exp.mpr (Real.exp_le_exp.mpr h10_8_le)).trans hT_ge)
  set u : ℝ := Real.log (Real.log T)
  have hexp_u_ge : u ^ 3 / 6 ≤ Real.exp u := by
    have hsum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ u) 4
    have hterm : u ^ 3 / ((3 : ℕ).factorial : ℝ) ≤ ∑ i ∈ range 4, u ^ i / (i.factorial : ℝ) :=
      single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg (by linarith : 0 ≤ u) i)
        (Nat.cast_nonneg _)) (mem_range.mpr (by decide))
    norm_num [Nat.factorial] at hterm; exact hterm.trans hsum
  have hbeta1_logT : (10 ^ 7 : ℝ) ≤ harperBeta c₁ T 1 * Real.log T := by
    rw [harperBeta_succ, pow_zero, one_div]
    have hlogT_eq : Real.log T = Real.exp u := by dsimp [u]; rw [Real.exp_log hlogT_pos]
    have hu_pos : (0 : ℝ) < u := by linarith
    calc (10 ^ 7 : ℝ) ≤ u / 6 := by linarith
      _ = u ^ 3 / 6 / u ^ 2 := by field_simp [hu_pos.ne']
      _ ≤ Real.exp u / u ^ 2 := div_le_div_of_nonneg_right hexp_u_ge (by positivity)
      _ = (Real.log (Real.log T) ^ 2)⁻¹ * Real.log T := by rw [← hlogT_eq]; dsimp [u]; ring
  have hT_pow_ge2 : ∀ i : ℕ, 1 ≤ i → 2 ≤ T ^ harperBeta c₁ T i := fun i hi ↦ by
    have hmono := (harperBeta_strictMono hc₁ hT_gt_e).monotone hi
    have hlog_ge : (10 ^ 7 : ℝ) ≤ Real.log (T ^ harperBeta c₁ T i) := by
      rw [Real.log_rpow hT_pos]
      exact hbeta1_logT.trans (mul_le_mul_of_nonneg_right hmono hlogT_pos.le)
    have h2_le : (2 : ℝ) ≤ Real.exp (10 ^ 7 : ℝ) := by linarith [Real.add_one_le_exp (10 ^ 7 : ℝ)]
    exact h2_le.trans (by
      rw [← Real.exp_log (Real.rpow_pos_of_pos hT_pos _)]; exact Real.exp_le_exp.mpr hlog_ge)
  exact ⟨hT_gt_e, hloglog_ge, hloglog_10_8, hlogT_exp8, hbeta1_logT, hT_pow_ge2⟩

/-- Upper bound $\beta_{\mathcal{I}} \le e^{-1}$ whenever $1 < c_1$, $0 < c_2$,
$c_1 e^{-c_2} \le e^{-1}$, $k \ge 1$, and $T \ge \exp(\exp((10000 k)^2))$. -/
theorem harperBeta_harperIndex_le_exp_neg_one {c₁ c₂ k T : ℝ}
    (hc₁ : 1 < c₁) (hc₂ : 0 < c₂) (hc₁₂ : c₁ * Real.exp (-c₂) ≤ Real.exp (-1))
    (hk : 1 ≤ k) (hT_ge : Real.exp (Real.exp ((10000 * k) ^ 2)) ≤ T) :
    harperBeta c₁ T (harperIndex c₁ c₂ k T) ≤ Real.exp (-1) := by
  obtain ⟨hT_gt_e, _, hu_10_8, _, _, _⟩ := harper_scale_setup_param hc₁ hk hT_ge
  set I : ℕ := harperIndex c₁ c₂ k T
  have hI1 := one_le_harperIndex c₁ c₂ k T
  by_cases hI_eq : I = 1
  · rw [hI_eq, harperBeta_succ, pow_zero, one_div]
    have h1 : ((Real.log (Real.log T)) ^ 2)⁻¹ ≤ (10 ^ 16 : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) (by nlinarith : (10 ^ 16 : ℝ) ≤ (Real.log (Real.log T)) ^ 2)
    have h2 : (10 ^ 16 : ℝ)⁻¹ ≤ Real.exp (-1) := by
      rw [Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num))
    exact h1.trans h2
  · have hI2 : 2 ≤ I := by omega
    have hsub := harperBeta_harperIndex_sub_one_le c₁ c₂ k T hc₁ hT_gt_e
    have hratio : harperBeta c₁ T I = c₁ * harperBeta c₁ T (I - 1) := by
      have hr := harperBeta_ratio c₁ T (by omega : 1 ≤ I - 1)
      rwa [Nat.sub_add_cancel (by omega)] at hr
    have hexp_k : Real.exp (-c₂ * k) ≤ Real.exp (-c₂) := Real.exp_le_exp.mpr (by nlinarith)
    calc harperBeta c₁ T I = c₁ * harperBeta c₁ T (I - 1) := hratio
      _ ≤ c₁ * Real.exp (-c₂ * k) := mul_le_mul_of_nonneg_left hsub (by linarith)
      _ ≤ c₁ * Real.exp (-c₂) := mul_le_mul_of_nonneg_left hexp_k (by linarith)
      _ ≤ Real.exp (-1) := hc₁₂

/-- Master scale inequalities at `(taoC1, taoC2, taoC3)`. -/
theorem harper_scale_setup {k T : ℝ} (hk : 1 ≤ k)
    (hT_ge : Real.exp (Real.exp ((10000 * k) ^ 2)) ≤ T) :
    Real.exp 1 < T ∧ (10000 * k) ^ 2 ≤ Real.log (Real.log T) ∧
      (10 ^ 8 : ℝ) ≤ Real.log (Real.log T) ∧ Real.exp (10 ^ 8 : ℝ) ≤ Real.log T ∧
      (10 ^ 7 : ℝ) ≤ harperBeta taoC1 T 1 * Real.log T ∧
      (∀ i : ℕ, 1 ≤ i → 2 ≤ T ^ harperBeta taoC1 T i) ∧
      harperBeta taoC1 T (harperIndex taoC1 taoC2 k T) ≤ (10 : ℝ) ^ (-7 : ℤ) := by
  obtain ⟨hT_gt_e, hloglog_ge, hloglog_10_8, hlogT_exp8, hbeta1_logT, hT_pow_ge2⟩ :=
    harper_scale_setup_param one_lt_taoC1 hk hT_ge
  refine ⟨hT_gt_e, hloglog_ge, hloglog_10_8, hlogT_exp8, hbeta1_logT, hT_pow_ge2, ?_⟩
  set I : ℕ := harperIndex taoC1 taoC2 k T
  have hI1 := one_le_harperIndex taoC1 taoC2 k T
  by_cases hI_eq : I = 1
  · rw [hI_eq, harperBeta_succ, pow_zero, one_div]
    exact (inv_anti₀ (by positivity)
      (by nlinarith : (10 ^ 16 : ℝ) ≤ (Real.log (Real.log T)) ^ 2)).trans (by norm_num)
  · have hI2 : 2 ≤ I := by omega
    have hsub := harperBeta_harperIndex_sub_one_le taoC1 taoC2 k T one_lt_taoC1 hT_gt_e
    have hratio : harperBeta taoC1 T I = taoC1 * harperBeta taoC1 T (I - 1) := by
      have hr := harperBeta_ratio taoC1 T (by omega : 1 ≤ I - 1)
      rwa [Nat.sub_add_cancel (by omega)] at hr
    have h27 : (27 / 10 : ℝ) ^ 18 ≤ Real.exp 18 := by
      rw [show (18 : ℝ) = ((18 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 18
    have hexp18 : Real.exp (-taoC2 * k) ≤ (27 / 10 : ℝ) ^ (-18 : ℤ) := by
      rw [show (27 / 10 : ℝ) ^ (-18 : ℤ) = ((27 / 10 : ℝ) ^ (18 : ℕ))⁻¹ by norm_num]
      have hle : Real.exp (-taoC2 * k) ≤ Real.exp (-18) :=
        Real.exp_le_exp.mpr (by rw [taoC2_def]; nlinarith)
      exact hle.trans (by rw [Real.exp_neg]; exact inv_anti₀ (by positivity) h27)
    calc harperBeta taoC1 T I = taoC1 * harperBeta taoC1 T (I - 1) := hratio
      _ ≤ taoC1 * Real.exp (-taoC2 * k) :=
          mul_le_mul_of_nonneg_left hsub (by linarith [one_lt_taoC1])
      _ ≤ (5 / 2 : ℝ) * (27 / 10 : ℝ) ^ (-18 : ℤ) := by
          rw [taoC1_def]; exact mul_le_mul_of_nonneg_left hexp18 (by norm_num)
      _ ≤ (10 : ℝ) ^ (-7 : ℤ) := by norm_num

/-- Parametric bound $(\log T)^2 \le T^{\beta_n}$ for any $c_1 > 1$. -/
theorem harper_log_sq_le_T_rpow_beta_param {c₁ : ℝ} (hc₁ : 1 < c₁)
    {k T : ℝ} (hk : 1 ≤ k) (hT_ge : Real.exp (Real.exp ((10000 * k) ^ 2)) ≤ T)
    {n : ℕ} (hn : 1 ≤ n) :
    (Real.log T) ^ 2 ≤ T ^ harperBeta c₁ T n ∧
      Real.log T ≤ Real.sqrt (T ^ harperBeta c₁ T n) ∧
      min (Real.sqrt (T ^ harperBeta c₁ T n)) (Real.log T) = Real.log T := by
  obtain ⟨hT_gt_e, _, hu_10_8, hlogT_exp8, _, _⟩ := harper_scale_setup_param hc₁ hk hT_ge
  have hT_pos : 0 < T := (Real.exp_pos 1).trans hT_gt_e
  have hlogT_pos : 0 < Real.log T := (Real.exp_pos _).trans_le hlogT_exp8
  set u : ℝ := Real.log (Real.log T)
  have hu_pos : 0 < u := by linarith
  have hexp_u_ge : u ^ 4 / 24 ≤ Real.exp u := by
    have hsum := Real.sum_le_exp_of_nonneg hu_pos.le 5
    have hterm : u ^ 4 / ((4 : ℕ).factorial : ℝ) ≤ ∑ i ∈ range 5, u ^ i / (i.factorial : ℝ) :=
      single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg hu_pos.le i) (Nat.cast_nonneg _))
        (mem_range.mpr (by decide))
    norm_num [Nat.factorial] at hterm; exact hterm.trans hsum
  have h2u_le : 2 * u ≤ harperBeta c₁ T n * Real.log T := by
    have hmono := (harperBeta_strictMono hc₁ hT_gt_e).monotone hn
    have hlogT_eq : Real.log T = Real.exp u := (Real.exp_log hlogT_pos).symm
    have h1 : 2 * u ≤ harperBeta c₁ T 1 * Real.log T := by
      rw [harperBeta_succ, pow_zero, one_div]
      calc 2 * u ≤ u ^ 2 / 24 := by nlinarith
        _ = (u ^ 4 / 24) / u ^ 2 := by field_simp [hu_pos.ne']
        _ ≤ Real.exp u / u ^ 2 := div_le_div_of_nonneg_right hexp_u_ge (by positivity)
        _ = (u ^ 2)⁻¹ * Real.log T := by rw [← hlogT_eq]; ring
    exact h1.trans (mul_le_mul_of_nonneg_right hmono hlogT_pos.le)
  have hsq : (Real.log T) ^ 2 ≤ T ^ harperBeta c₁ T n := by
    rw [Real.rpow_def_of_pos hT_pos, show (Real.log T) ^ 2 = Real.exp (2 * u) by
      rw [show (2 * u : ℝ) = ((2 : ℕ) : ℝ) * u by norm_num, Real.exp_nat_mul,
        Real.exp_log hlogT_pos]]
    exact Real.exp_le_exp.mpr (by linarith)
  have hsqrt : Real.log T ≤ Real.sqrt (T ^ harperBeta c₁ T n) := by
    rw [← Real.sqrt_sq hlogT_pos.le]; exact Real.sqrt_le_sqrt hsq
  exact ⟨hsq, hsqrt, min_eq_right hsqrt⟩

/-- Specialization of `harper_log_sq_le_T_rpow_beta_param` at `taoC1`. -/
theorem harper_log_sq_le_T_rpow_beta {k T : ℝ} (hk : 1 ≤ k)
    (hT_ge : Real.exp (Real.exp ((10000 * k) ^ 2)) ≤ T) {n : ℕ} (hn : 1 ≤ n) :
    (Real.log T) ^ 2 ≤ T ^ harperBeta taoC1 T n ∧
      Real.log T ≤ Real.sqrt (T ^ harperBeta taoC1 T n) ∧
      min (Real.sqrt (T ^ harperBeta taoC1 T n)) (Real.log T) = Real.log T :=
  harper_log_sq_le_T_rpow_beta_param one_lt_taoC1 hk hT_ge hn

private lemma harperBeta_pow_neg_c3_ge_100_tao {k T : ℝ} (hk : 1 ≤ k) (hT_gt_e : Real.exp 1 < T)
    (hbetaI_le : harperBeta taoC1 T (harperIndex taoC1 taoC2 k T) ≤ (10 : ℝ) ^ (-7 : ℤ))
    {i : ℕ} (hi1 : 1 ≤ i) (hiI : i ≤ harperIndex taoC1 taoC2 k T) :
    100 + (harperIndex taoC1 taoC2 k T - i) ≤
      Nat.ceil (4 * k * (harperBeta taoC1 T i) ^ (-taoC3)) := by
  have hc₁_pos : 0 < taoC1 := zero_lt_one.trans one_lt_taoC1
  set I : ℕ := harperIndex taoC1 taoC2 k T; set β := harperBeta taoC1 T
  have hβI_pos : 0 < β I := harperBeta_pos hc₁_pos hT_gt_e (one_le_harperIndex taoC1 taoC2 k T)
  have hI_ge100 : (100 : ℝ) ≤ 4 * k * (β I) ^ (-taoC3) := by
    have hinv : (10 ^ 7 : ℝ) ≤ 1 / β I := by
      rw [le_div_iff₀ hβI_pos]
      have h1 := mul_le_mul_of_nonneg_left hbetaI_le (by norm_num : (0 : ℝ) ≤ 10 ^ 7)
      norm_num at h1; linarith
    have hrpow : (10 ^ 5 : ℝ) ≤ (1 / β I) ^ taoC3 := by
      rw [taoC3_def]
      refine le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity) ?_
      rw [← Real.rpow_natCast ((1 / β I) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul (by positivity),
        show (3 / 4 : ℝ) * (4 : ℕ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact (by norm_num : ((10 ^ 5 : ℝ) ^ 4) ≤ (10 ^ 7 : ℝ) ^ 3).trans
        (pow_le_pow_left₀ (by norm_num) hinv 3)
    rw [one_div, Real.inv_rpow hβI_pos.le, ← Real.rpow_neg hβI_pos.le] at hrpow; nlinarith
  have hc3_ge : (3 / 2 : ℝ) ≤ taoC1 ^ taoC3 := by
    rw [taoC1_def, taoC3_def]
    refine le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity) ?_
    rw [← Real.rpow_natCast ((5 / 2 : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num),
      show (3 / 4 : ℝ) * (4 : ℕ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have hbern : 1 + ((I - i : ℕ) : ℝ) / 2 ≤ (taoC1 ^ taoC3) ^ (I - i) := by
    have hb := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 2) (I - i)
    have hpow := pow_le_pow_left₀ (by norm_num)
      (by linarith : 1 + (1 / 2 : ℝ) ≤ taoC1 ^ taoC3) (I - i)
    linarith
  have hrpow_rel : (taoC1 ^ taoC3) ^ (I - i) * (β I) ^ (-taoC3) = (β i) ^ (-taoC3) := by
    have hβ_eq : β i = (taoC1 ^ (I - i))⁻¹ * β I := by
      dsimp [β]; rw [harperBeta_eq_pow_mul taoC1 T hi1 hiI, inv_mul_cancel_left₀ (by positivity)]
    rw [hβ_eq, Real.mul_rpow (by positivity) hβI_pos.le, Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity), neg_neg, ← Real.rpow_natCast (taoC1 ^ taoC3),
      ← Real.rpow_natCast taoC1, ← Real.rpow_mul hc₁_pos.le, ← Real.rpow_mul hc₁_pos.le,
      mul_comm taoC3]
  have hi_ge : ((100 + (I - i) : ℕ) : ℝ) ≤ 4 * k * (β i) ^ (-taoC3) := by
    have hmul := mul_le_mul hbern hI_ge100 (by norm_num) (by positivity)
    rw [show (taoC1 ^ taoC3) ^ (I - i) * (4 * k * (β I) ^ (-taoC3)) =
      4 * k * ((taoC1 ^ taoC3) ^ (I - i) * (β I) ^ (-taoC3)) by ring, hrpow_rel] at hmul
    push_cast; linarith
  exact Nat.cast_le.mp (hi_ge.trans (Nat.le_ceil _))

private lemma harper_prod_truncExp_error_le {n I : ℕ} (hnI : n ≤ I) {r : ℕ → ℕ}
    (hr_ge : ∀ i ∈ Icc 1 I, 100 + (I - i) ≤ r i) :
    ∏ i ∈ Icc 1 n, (1 + 4 * (7 / 8 : ℝ) ^ r i) ≤ Real.exp 4 := by
  have hle_I : ∏ i ∈ Icc 1 n, (1 + 4 * (7 / 8 : ℝ) ^ r i) ≤
      ∏ i ∈ Icc 1 I, Real.exp (4 * (7 / 8 : ℝ) ^ r i) :=
    (prod_le_prod_of_subset_of_one_le₀ (Icc_subset_Icc_right hnI) (fun _ _ ↦ by positivity)
      (fun i _ _ ↦ by linarith [show (0 : ℝ) ≤ 4 * (7 / 8 : ℝ) ^ r i by positivity])).trans
      (prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ by
        linarith [Real.add_one_le_exp (4 * (7 / 8 : ℝ) ^ r i)])
  rw [← Real.exp_sum] at hle_I; refine hle_I.trans (Real.exp_le_exp.mpr ?_)
  have hgeom : ∑ i ∈ Icc 1 I, (7 / 8 : ℝ) ^ (I - i) ≤ 8 := by
    rw [sum_Icc_sub_eq_sum_range (fun m ↦ (7 / 8 : ℝ) ^ m) I]
    simpa [show (1 : ℝ) / (1 - 7 / 8) = 8 by norm_num] using
      sum_range_pow_le_div (by norm_num : (0 : ℝ) ≤ 7 / 8) (by norm_num) I
  have hpow22 : (7 / 8 : ℝ) ^ 100 ≤ (7 / 8 : ℝ) ^ 22 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
  calc ∑ i ∈ Icc 1 I, 4 * (7 / 8 : ℝ) ^ r i
      ≤ ∑ i ∈ Icc 1 I, 4 * (7 / 8 : ℝ) ^ 100 * (7 / 8 : ℝ) ^ (I - i) := sum_le_sum fun i hi ↦ by
          have hp := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 7 / 8) (by norm_num) (hr_ge i hi)
          rw [pow_add] at hp; linarith
    _ = (4 * (7 / 8 : ℝ) ^ 100) * ∑ i ∈ Icc 1 I, (7 / 8 : ℝ) ^ (I - i) := by rw [← mul_sum]
    _ ≤ (4 * (7 / 8 : ℝ) ^ 100) * 8 := by gcongr
    _ ≤ 32 * (7 / 8 : ℝ) ^ 22 := by
        linarith [mul_le_mul_of_nonneg_left hpow22 (by norm_num : (0 : ℝ) ≤ 32)]
    _ ≤ 4 := by norm_num

/-- Expresses `harperG c₁ T i n t` as a weighted Dirichlet polynomial using `harperWeight`. -/
theorem harperG_eq_sum_harperWeight_param (c₁ : ℝ) {T : ℝ} (hT_gt1 : 1 < T) {i n : ℕ} (t : ℝ) :
    harperG c₁ T i n t = ∑ p ∈ harperBlockPrimes c₁ T i,
        ((harperWeight (T ^ harperBeta c₁ T n) p /
          Real.sqrt (p : ℝ) : ℝ) : ℂ) / (p : ℂ) ^ ((t : ℂ) * Complex.I) := by
  rw [harperG_def]; have hT_pos : 0 < T := zero_lt_one.trans hT_gt1
  have hlogTn : Real.log (T ^ harperBeta c₁ T n) = harperBeta c₁ T n * Real.log T :=
    Real.log_rpow hT_pos _
  refine sum_congr rfl fun p hp ↦ ?_; have hp_prime := prime_of_mem_harperBlockPrimes hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero; rw [harperWeight_def, hlogTn]
  have hcpow : (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta c₁ T n * Real.log T) : ℝ) : ℂ) +
          (t : ℂ) * Complex.I) =
        ((Real.sqrt (p : ℝ) : ℂ) *
          (((p : ℝ) ^ (1 / (harperBeta c₁ T n * Real.log T)) : ℝ) : ℂ)) *
          (p : ℂ) ^ ((t : ℂ) * Complex.I) := by
    rw [Complex.cpow_add _ _ hp_ne, ← Complex.ofReal_natCast,
      ← Complex.ofReal_cpow hp_pos.le, Real.rpow_add hp_pos, Real.sqrt_eq_rpow]; push_cast; ring
  have hneg_rpow : (p : ℝ) ^ (-(1 / (harperBeta c₁ T n * Real.log T))) =
      ((p : ℝ) ^ (1 / (harperBeta c₁ T n * Real.log T)))⁻¹ := Real.rpow_neg hp_pos.le _
  rw [hcpow, hneg_rpow]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp_pos).ne',
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hp_pos _).ne',
    Complex.cpow_ne_zero_iff.mpr (Or.inl hp_ne)]

/-- Specialization of `harperG_eq_sum_harperWeight_param` at `taoC1`. -/
theorem harperG_eq_sum_harperWeight {T : ℝ} (hT_gt1 : 1 < T) {i n : ℕ} (t : ℝ) :
    harperG taoC1 T i n t = ∑ p ∈ harperBlockPrimes taoC1 T i,
        ((harperWeight (T ^ harperBeta taoC1 T n) p /
          Real.sqrt (p : ℝ) : ℝ) : ℂ) / (p : ℂ) ^ ((t : ℂ) * Complex.I) :=
  harperG_eq_sum_harperWeight_param taoC1 hT_gt1 t

/-- Rewrites $k_w \mathrm{Re}\,G_{(i, n)}(t)$ as a `cosPrimeSum` for any $c_1 > 1$. -/
theorem harperG_re_eq_cosPrimeSum_param {c₁ : ℝ} (hc₁ : 1 < c₁) {T : ℝ} (hT_gt_e : Real.exp 1 < T)
    {k_w : ℝ} {i n : ℕ} (hin : i ≤ n) (t : ℝ) :
    k_w * (harperG c₁ T i n t).re = cosPrimeSum (harperBlockPrimes c₁ T i)
        (fun p ↦ if 1 ≤ p ∧ (p : ℝ) ≤ T ^ harperBeta c₁ T n then
          k_w * harperWeight (T ^ harperBeta c₁ T n) p / Real.sqrt (p : ℝ)
        else 0) t := by
  have hT_gt1 : 1 < T :=
    (by linarith [Real.add_one_lt_exp one_ne_zero] : (1 : ℝ) < Real.exp 1).trans hT_gt_e
  have hT_pos : 0 < T := zero_lt_one.trans hT_gt1
  have hβ_mono : harperBeta c₁ T i ≤ harperBeta c₁ T n :=
    (harperBeta_strictMono hc₁ hT_gt_e).monotone hin
  have hlogTn : Real.log (T ^ harperBeta c₁ T n) = harperBeta c₁ T n * Real.log T :=
    Real.log_rpow hT_pos _
  rw [harperG_re, cosPrimeSum_def, mul_sum]
  refine sum_congr rfl fun p hp ↦ ?_
  have hp_mem := (mem_harperBlockPrimes_iff hT_pos.le).mp hp; have hp1 : 1 ≤ p := hp_mem.1.one_lt.le
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_mem.1.pos
  have hp_le : (p : ℝ) ≤ T ^ harperBeta c₁ T n :=
    hp_mem.2.2.trans (Real.rpow_le_rpow_of_exponent_le hT_gt1.le hβ_mono)
  rw [ite_eq_left ⟨hp1, hp_le⟩, harperWeight_def, hlogTn,
    Real.rpow_add hp_pos, Real.sqrt_eq_rpow, Real.rpow_neg hp_pos.le]
  field_simp [(Real.rpow_pos_of_pos hp_pos (1 / 2 : ℝ)).ne', (Real.rpow_pos_of_pos hp_pos _).ne']

/-- Specialization of `harperG_re_eq_cosPrimeSum_param` at `taoC1`. -/
theorem harperG_re_eq_cosPrimeSum {T : ℝ} (hT_gt_e : Real.exp 1 < T) {k_w : ℝ}
    {i n : ℕ} (hin : i ≤ n) (t : ℝ) :
    k_w * (harperG taoC1 T i n t).re = cosPrimeSum (harperBlockPrimes taoC1 T i)
        (fun p ↦ if 1 ≤ p ∧ (p : ℝ) ≤ T ^ harperBeta taoC1 T n then
          k_w * harperWeight (T ^ harperBeta taoC1 T n) p / Real.sqrt (p : ℝ)
        else 0) t :=
  harperG_re_eq_cosPrimeSum_param one_lt_taoC1 hT_gt_e hin t

/-- Parametric Mertens diagonal bound
$\exp(\sum_{i=1}^n \sum_{p \in B_i} a(p)^2) \le (\log T)^{k_w^2}$ for any $c_1 > 1$ and
$\beta_n \le e^{-1}$. -/
theorem harper_diag_mertens_le_param {c₁ : ℝ} (hc₁ : 1 < c₁)
    {k k_w T : ℝ} (hk : 1 ≤ k) (hT_ge : Real.exp (Real.exp ((10000 * k) ^ 2)) ≤ T)
    {n : ℕ} (hn1 : 1 ≤ n) (hβn : harperBeta c₁ T n ≤ Real.exp (-1)) :
    Real.exp (∑ i ∈ Icc 1 n, ∑ p ∈ harperBlockPrimes c₁ T i,
      (if 1 ≤ p ∧ (p : ℝ) ≤ T ^ harperBeta c₁ T n then
        k_w * harperWeight (T ^ harperBeta c₁ T n) p / Real.sqrt (p : ℝ)
      else 0) ^ 2) ≤ (Real.log T) ^ (k_w ^ 2) := by
  obtain ⟨hT_gt_e, _, _, _, hbeta1_logT, hT_pow_ge2⟩ := harper_scale_setup_param hc₁ hk hT_ge
  have hT_gt1 : 1 < T :=
    (by linarith [Real.add_one_lt_exp one_ne_zero] : (1 : ℝ) < Real.exp 1).trans hT_gt_e
  have hT_pos : 0 < T := zero_lt_one.trans hT_gt1
  have hlogT_pos : 0 < Real.log T := Real.log_pos hT_gt1
  have hTn_ge2 : 2 ≤ T ^ harperBeta c₁ T n := hT_pow_ge2 n hn1
  have hβ_mono : harperBeta c₁ T 1 ≤ harperBeta c₁ T n :=
    (harperBeta_strictMono hc₁ hT_gt_e).monotone hn1
  have hterm_le : ∀ i ∈ Icc 1 n, ∀ p ∈ harperBlockPrimes c₁ T i,
      (if 1 ≤ p ∧ (p : ℝ) ≤ T ^ harperBeta c₁ T n then
        k_w * harperWeight (T ^ harperBeta c₁ T n) p / Real.sqrt (p : ℝ)
      else 0) ^ 2 ≤ k_w ^ 2 * (1 / (p : ℝ)) := fun i hi p hp' ↦ by
    have hp_mem := (mem_harperBlockPrimes_iff hT_pos.le).mp hp'
    have hp1 : 1 ≤ p := hp_mem.1.one_lt.le
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_mem.1.pos
    have hp_le : (p : ℝ) ≤ T ^ harperBeta c₁ T n := hp_mem.2.2.trans
      (Real.rpow_le_rpow_of_exponent_le hT_gt1.le
        ((harperBeta_strictMono hc₁ hT_gt_e).monotone (mem_Icc.mp hi).2))
    rw [ite_eq_left ⟨hp1, hp_le⟩, div_pow, Real.sq_sqrt hp_pos.le, mul_pow]
    have hw_nn := harperWeight_nonneg (by linarith) hp1 hp_le
    have hw_le1 := harperWeight_le_one (by linarith) hp1 hp_le
    have hsq : (harperWeight (T ^ harperBeta c₁ T n) p) ^ 2 ≤ 1 := by nlinarith
    calc k_w ^ 2 * (harperWeight (T ^ harperBeta c₁ T n) p) ^ 2 / (p : ℝ)
        ≤ k_w ^ 2 * 1 / (p : ℝ) := by gcongr
      _ = k_w ^ 2 * (1 / (p : ℝ)) := by ring
  have hsum_prime : (∑ i ∈ Icc 1 n, ∑ p ∈ harperBlockPrimes c₁ T i, (1 : ℝ) / (p : ℝ)) =
        ∑ p ∈ Nat.primesBelow (⌊T ^ harperBeta c₁ T n⌋₊ + 1), (1 : ℝ) / (p : ℝ) := by
    rw [← sum_biUnion fun a _ b _ hab ↦ harperBlockPrimes_disjoint hc₁ hT_gt_e hab,
      biUnion_harperBlockPrimes_eq_primesBelow hc₁ hT_gt_e n]
  have hlogTn : Real.log (T ^ harperBeta c₁ T n) = harperBeta c₁ T n * Real.log T :=
    Real.log_rpow hT_pos _
  have hβn_pos : 0 < harperBeta c₁ T n := harperBeta_pos (zero_lt_one.trans hc₁) hT_gt_e hn1
  have h15_le : 15 / Real.log (T ^ harperBeta c₁ T n) ≤ 1 / 3 := by
    rw [hlogTn]; have h1 : (10 ^ 7 : ℝ) ≤ harperBeta c₁ T n * Real.log T :=
      hbeta1_logT.trans (mul_le_mul_of_nonneg_right hβ_mono hlogT_pos.le)
    rw [div_le_div_iff₀ (mul_pos hβn_pos hlogT_pos) (by norm_num)]; linarith
  have hmert_le : ∑ p ∈ Nat.primesBelow (⌊T ^ harperBeta c₁ T n⌋₊ + 1), (1 : ℝ) / (p : ℝ) ≤
        Real.log (Real.log T) := by
    have hloglog : Real.log (Real.log (T ^ harperBeta c₁ T n)) =
        Real.log (harperBeta c₁ T n) + Real.log (Real.log T) := by
      rw [hlogTn, Real.log_mul hβn_pos.ne' hlogT_pos.ne']
    have hlogβn : Real.log (harperBeta c₁ T n) + 1 ≤ 0 := by
      linarith [Real.log_le_log hβn_pos hβn, Real.log_exp (-1)]
    linarith [sum_inv_primes_le hTn_ge2, meisselMertensConstant_lt_two_thirds, h15_le, hloglog]
  have hdiag_le : (∑ i ∈ Icc 1 n, ∑ p ∈ harperBlockPrimes c₁ T i,
      (if 1 ≤ p ∧ (p : ℝ) ≤ T ^ harperBeta c₁ T n then
        k_w * harperWeight (T ^ harperBeta c₁ T n) p / Real.sqrt (p : ℝ) else 0) ^ 2) ≤
      k_w ^ 2 * Real.log (Real.log T) :=
    ((sum_le_sum fun i hi ↦ sum_le_sum fun p hp' ↦ hterm_le i hi p hp').trans_eq
      (by simp_rw [← mul_sum]; rw [hsum_prime])).trans
      (mul_le_mul_of_nonneg_left hmert_le (sq_nonneg k_w))
  exact (Real.exp_le_exp.mpr hdiag_le).trans_eq (by rw [Real.rpow_def_of_pos hlogT_pos, mul_comm])

/-- Specialization of `harper_diag_mertens_le_param` at `(taoC1, taoC2, taoC3)`. -/
theorem harper_diag_mertens_le {k k_w T : ℝ} (hk : 1 ≤ k)
    (hT_ge : Real.exp (Real.exp ((10000 * k) ^ 2)) ≤ T)
    {n : ℕ} (hn1 : 1 ≤ n) (hnI : n ≤ harperIndex taoC1 taoC2 k T) :
    Real.exp (∑ i ∈ Icc 1 n, ∑ p ∈ harperBlockPrimes taoC1 T i,
      (if 1 ≤ p ∧ (p : ℝ) ≤ T ^ harperBeta taoC1 T n then
        k_w * harperWeight (T ^ harperBeta taoC1 T n) p / Real.sqrt (p : ℝ)
      else 0) ^ 2) ≤ (Real.log T) ^ (k_w ^ 2) := by
  have hT_gt_e := (harper_scale_setup_param one_lt_taoC1 hk hT_ge).1
  have hβI := harperBeta_harperIndex_le_exp_neg_one one_lt_taoC1
    (by rw [taoC2_def]; norm_num) (mul_exp_neg_le_exp_neg_one_of_lemma1 isHarperLemma1Params_tao)
    hk hT_ge
  exact harper_diag_mertens_le_param one_lt_taoC1 hk hT_ge hn1
    (((harperBeta_strictMono one_lt_taoC1 hT_gt_e).monotone hnI).trans hβI)

/-- Number of indices $i \in \{1, \dots, n\}$ whose truncation degree
$r_i = \lceil 4 k \beta_i^{-c_3} \rceil$ is at least $11$. -/
noncomputable def harperTruncCutoff (c₁ c₃ k T : ℝ) (n : ℕ) : ℕ :=
  ((Icc 1 n).filter (fun i ↦ 11 ≤ Nat.ceil (4 * k * (harperBeta c₁ T i) ^ (-c₃)))).card

/-- Definitional unfolding of `harperTruncCutoff`. -/
lemma harperTruncCutoff_def (c₁ c₃ k T : ℝ) (n : ℕ) :
    harperTruncCutoff c₁ c₃ k T n =
      ((Icc 1 n).filter (fun i ↦ 11 ≤ Nat.ceil (4 * k * (harperBeta c₁ T i) ^ (-c₃)))).card := rfl

/-- The truncation cutoff satisfies `harperTruncCutoff c₁ c₃ k T n ≤ n`. -/
theorem harperTruncCutoff_le (c₁ c₃ k T : ℝ) (n : ℕ) :
    harperTruncCutoff c₁ c₃ k T n ≤ n := by
  rw [harperTruncCutoff_def]
  exact (card_filter_le _ _).trans_eq (by simp)

private lemma filter_eq_Icc_card_of_downward {S : Finset ℕ} {n : ℕ} (hsub : S ⊆ Icc 1 n)
    (hdown : ∀ j ∈ S, ∀ i : ℕ, 1 ≤ i → i ≤ j → i ∈ S) : S = Icc 1 S.card := by
  by_cases hne : S.Nonempty
  · set m := S.max' hne
    have hm_mem : m ∈ S := max'_mem S hne
    have hm1 : 1 ≤ m := (mem_Icc.mp (hsub hm_mem)).1
    have hSeq : S = Icc 1 m := by
      ext i; simp only [mem_Icc]
      exact ⟨fun hi ↦ ⟨(mem_Icc.mp (hsub hi)).1, le_max' S i hi⟩,
        fun ⟨hi1, him⟩ ↦ hdown m hm_mem i hi1 him⟩
    rw [hSeq, Nat.card_Icc]; simp
  · rw [not_nonempty_iff_eq_empty.mp hne]; simp

/-- Parametric pointwise truncated-exponential upper bound over blocks $1 \le i \le n$ for any
$c_1 > 1$ and $c_3 > 0$, with cutoff $n' = \mathrm{harperTruncCutoff}(c_1, c_3, k, T, n) \le n$
absorbing the bounded number of blocks with degree $r_i \le 10$ into a constant $C_{\mathrm{trunc}}$
depending only on $(c_1, c_3)$. -/
theorem harper_prod_truncExp_bound_param {c₁ c₃ : ℝ} (hc₁ : 1 < c₁) (hc₃ : 0 < c₃) :
    ∃ C_trunc : ℝ, 0 < C_trunc ∧
      ∀ {k k_w T : ℝ}, 1 ≤ k → 0 ≤ k_w → k_w ≤ k → Real.exp 1 < T →
        ∀ {n : ℕ}, harperBeta c₁ T n ≤ 1 →
          ∀ {t : ℝ}, (∀ i ∈ Icc 1 n,
            |(harperG c₁ T i n t).re| ≤ (harperBeta c₁ T i) ^ (-c₃)) →
            Real.exp (2 * k_w * ∑ i ∈ Icc 1 n, (harperG c₁ T i n t).re) ≤
              C_trunc * ∏ i ∈ range (harperTruncCutoff c₁ c₃ k T n), ‖truncExp
                (Nat.ceil (4 * k * (harperBeta c₁ T (i + 1)) ^ (-c₃)))
                (cosPrimeSum (harperBlockPrimes c₁ T (i + 1))
                  (fun p ↦ if 1 ≤ p ∧ (p : ℝ) ≤ T ^ harperBeta c₁ T n then
                    k_w * harperWeight (T ^ harperBeta c₁ T n) p / Real.sqrt (p : ℝ)
                  else 0) t : ℂ)‖ ^ 2 := by
  have hc₁_pos : 0 < c₁ := zero_lt_one.trans hc₁
  have hc₁_c₃_gt1 : 1 < c₁ ^ c₃ := Real.one_lt_rpow hc₁ hc₃
  set ρ : ℝ := (7 / 8 : ℝ) ^ (10 * (c₁ ^ c₃ - 1))
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos (by norm_num) _
  have hρ_lt1 : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  set M_tail : ℕ := Nat.floor (Real.log (5 / 2) / (c₃ * Real.log c₁)) + 1
  set C_trunc : ℝ := Real.exp (5 * (M_tail : ℝ) + 4 / (1 - ρ))
  refine ⟨C_trunc, Real.exp_pos _, fun {k k_w T} hk hk_w0 hk_w hT_gt_e {n} hβn_le1 {t} ht_cond ↦ ?_⟩
  let r : ℕ → ℕ := fun i ↦ Nat.ceil (4 * k * (harperBeta c₁ T i) ^ (-c₃))
  let a : ℕ → ℝ := fun p ↦ if 1 ≤ p ∧ (p : ℝ) ≤ T ^ harperBeta c₁ T n then
      k_w * harperWeight (T ^ harperBeta c₁ T n) p / Real.sqrt (p : ℝ)
    else 0
  let S : Finset ℕ := (Icc 1 n).filter (fun i ↦ 11 ≤ r i)
  set n' : ℕ := harperTruncCutoff c₁ c₃ k T n
  have hn'_le : n' ≤ n := harperTruncCutoff_le c₁ c₃ k T n
  have hS_eq : S = Icc 1 n' := by
    change S = Icc 1 S.card
    refine filter_eq_Icc_card_of_downward (filter_subset _ _) fun j hj i hi1 hij ↦ ?_
    have hj_m := mem_filter.mp hj
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hi1, hij.trans (mem_Icc.mp hj_m.1).2⟩, hj_m.2.trans ?_⟩
    exact Nat.ceil_mono (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
      (harperBeta_pos hc₁_pos hT_gt_e hi1) ((harperBeta_strictMono hc₁ hT_gt_e).monotone hij)
      (by linarith)) (by linarith))
  have hsum_split : ∑ i ∈ Icc 1 n, (harperG c₁ T i n t).re =
      (∑ i ∈ Icc 1 n', (harperG c₁ T i n t).re) + ∑ i ∈ Ioc n' n, (harperG c₁ T i n t).re := by
    rw [← sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        rw [mem_Icc] at h1; rw [mem_Ioc] at h2; omega),
      show Icc 1 n' ∪ Ioc n' n = Icc 1 n by ext i; simp only [mem_union, mem_Icc, mem_Ioc]; omega]
  have hnotS_le10 : ∀ i ∈ Ioc n' n, 4 * k * (harperBeta c₁ T i) ^ (-c₃) ≤ 10 := fun i hi ↦ by
    have hi_Icc : i ∈ Icc 1 n :=
      mem_Icc.mpr ⟨by have := (mem_Ioc.mp hi).1; omega, (mem_Ioc.mp hi).2⟩
    have hi_notS : i ∉ S := by rw [hS_eq, mem_Icc]; have := (mem_Ioc.mp hi).1; omega
    have hri : r i ≤ 10 := by
      have : ¬ 11 ≤ r i := fun h ↦ hi_notS (mem_filter.mpr ⟨hi_Icc, h⟩); omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast hri)
  have htail_exp : Real.exp (2 * k_w * ∑ i ∈ Ioc n' n, (harperG c₁ T i n t).re) ≤
      Real.exp (5 * (M_tail : ℝ)) := by
    have hcard_le : n - n' ≤ M_tail := by
      by_cases hlt : n' < n
      · set m : ℕ := n' + 1
        have hm1 : 1 ≤ m := by omega
        have hmn : m ≤ n := by omega
        have hm_Ioc : m ∈ Ioc n' n := mem_Ioc.mpr ⟨by omega, hmn⟩
        have hβm_pos : 0 < harperBeta c₁ T m := harperBeta_pos hc₁_pos hT_gt_e hm1
        have hβm_neg : (harperBeta c₁ T m) ^ (-c₃) ≤ 5 / 2 := by
          have hnn := Real.rpow_nonneg hβm_pos.le (-c₃)
          linarith [hnotS_le10 m hm_Ioc, show 4 * (harperBeta c₁ T m) ^ (-c₃) ≤
            4 * k * (harperBeta c₁ T m) ^ (-c₃) by nlinarith]
        have hc1_pow : (c₁ ^ (n - m)) ^ c₃ ≤ 5 / 2 := by
          have hβn_pos : 0 < harperBeta c₁ T n := harperBeta_pos hc₁_pos hT_gt_e (by omega)
          have hβn_c3 : (harperBeta c₁ T n) ^ c₃ ≤ 1 := Real.rpow_le_one hβn_pos.le hβn_le1 hc₃.le
          have hinv : (harperBeta c₁ T m) ^ c₃ * (harperBeta c₁ T m) ^ (-c₃) = 1 := by
            rw [← Real.rpow_add hβm_pos, add_neg_cancel, Real.rpow_zero]
          have hmul : (c₁ ^ (n - m)) ^ c₃ * (harperBeta c₁ T m) ^ c₃ =
              (harperBeta c₁ T n) ^ c₃ := by
            rw [harperBeta_eq_pow_mul c₁ T hm1 hmn, Real.mul_rpow (by positivity) hβm_pos.le]
          calc (c₁ ^ (n - m)) ^ c₃ = (harperBeta c₁ T n) ^ c₃ * (harperBeta c₁ T m) ^ (-c₃) := by
                rw [← hmul, mul_assoc, hinv, mul_one]
            _ ≤ 1 * (5 / 2) := mul_le_mul hβn_c3 hβm_neg (Real.rpow_nonneg hβm_pos.le _) zero_le_one
            _ = 5 / 2 := one_mul _
        have hlog := Real.log_le_log (Real.rpow_pos_of_pos (pow_pos hc₁_pos _) _) hc1_pow
        rw [Real.log_rpow (pow_pos hc₁_pos _), Real.log_pow] at hlog
        have hfl := Nat.le_floor ((le_div_iff₀ (mul_pos hc₃ (Real.log_pos hc₁))).mpr (by linarith) :
          ((n - m : ℕ) : ℝ) ≤ Real.log (5 / 2) / (c₃ * Real.log c₁))
        dsimp [M_tail]; omega
      · omega
    refine Real.exp_le_exp.mpr ?_; rw [mul_sum]
    calc ∑ i ∈ Ioc n' n, 2 * k_w * (harperG c₁ T i n t).re
        ≤ ∑ _i ∈ Ioc n' n, (5 : ℝ) := sum_le_sum fun i hi ↦ by
          have hi_Icc : i ∈ Icc 1 n :=
            mem_Icc.mpr ⟨by have := (mem_Ioc.mp hi).1; omega, (mem_Ioc.mp hi).2⟩
          have hβi_pos := harperBeta_pos hc₁_pos hT_gt_e (mem_Icc.mp hi_Icc).1
          have hkw := (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (ht_cond i hi_Icc))
            hk_w0).trans (mul_le_mul_of_nonneg_right hk_w (Real.rpow_nonneg hβi_pos.le _))
          linarith [hnotS_le10 i hi]
      _ = ((n - n' : ℕ) : ℝ) * 5 := by rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]
      _ ≤ 5 * (M_tail : ℝ) := by rw [mul_comm]; gcongr
  have hmain_exp : Real.exp (2 * k_w * ∑ i ∈ Icc 1 n', (harperG c₁ T i n t).re) ≤
      Real.exp (4 / (1 - ρ)) * ∏ i ∈ range n',
        ‖truncExp (r (i + 1)) (cosPrimeSum (harperBlockPrimes c₁ T (i + 1)) a t : ℂ)‖ ^ 2 := by
    by_cases hn'0 : n' = 0
    · rw [hn'0]; simp only [Icc_eq_empty (by decide : ¬ 1 ≤ 0), sum_empty, mul_zero, Real.exp_zero,
        range_zero, prod_empty, mul_one]
      exact Real.one_le_exp (div_nonneg (by norm_num) (by linarith))
    · have hn'1 : 1 ≤ n' := by omega
      have hprod_Icc : Real.exp (2 * k_w * ∑ i ∈ Icc 1 n', (harperG c₁ T i n t).re) ≤
          (∏ i ∈ Icc 1 n', (1 + 4 * (7 / 8 : ℝ) ^ r i)) *
            ∏ i ∈ range n', ‖truncExp (r (i + 1))
              (cosPrimeSum (harperBlockPrimes c₁ T (i + 1)) a t : ℂ)‖ ^ 2 := by
        rw [mul_sum, show (∑ i ∈ Icc 1 n', 2 * k_w * (harperG c₁ T i n t).re) =
            ∑ i ∈ Icc 1 n', 2 * (k_w * (harperG c₁ T i n t).re) from
          sum_congr rfl fun _ _ ↦ by ring, Real.exp_sum, prod_range_eq_prod_Icc
          (fun i ↦ ‖truncExp (r i) (cosPrimeSum (harperBlockPrimes c₁ T i) a t : ℂ)‖ ^ 2),
          ← prod_mul_distrib]
        refine prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun i hi ↦ ?_
        have hi_m := mem_Icc.mp hi
        have hr11 : 11 ≤ r i := (mem_filter.mp (show i ∈ S from hS_eq ▸ hi)).2
        have hβi_pos := harperBeta_pos hc₁_pos hT_gt_e hi_m.1
        have hceil : |k_w * (harperG c₁ T i n t).re| ≤ (r i : ℝ) / 4 := by
          rw [abs_mul, abs_of_nonneg hk_w0]
          have h1 := (mul_le_mul_of_nonneg_left
            (ht_cond i (mem_Icc.mpr ⟨hi_m.1, hi_m.2.trans hn'_le⟩)) hk_w0).trans
            (mul_le_mul_of_nonneg_right hk_w (Real.rpow_nonneg hβi_pos.le _))
          linarith [Nat.le_ceil (4 * k * (harperBeta c₁ T i) ^ (-c₃))]
        rw [← harperG_re_eq_cosPrimeSum_param hc₁ hT_gt_e (hi_m.2.trans hn'_le) t]
        exact exp_two_mul_le_mul_norm_sq_truncExp_of_abs_le hr11 hceil
      have hn'_gt10 : (10 : ℝ) < 4 * k * (harperBeta c₁ T n') ^ (-c₃) := by
        have hr_n' : 11 ≤ r n' :=
          (mem_filter.mp (show n' ∈ S from hS_eq ▸ mem_Icc.mpr ⟨hn'1, le_rfl⟩)).2
        by_contra hle; push Not at hle
        have : r n' ≤ 10 := Nat.ceil_le.mpr (by norm_num; exact hle); omega
      have hβn'_pos : 0 < harperBeta c₁ T n' := harperBeta_pos hc₁_pos hT_gt_e hn'1
      have herr_le : ∏ i ∈ Icc 1 n', (1 + 4 * (7 / 8 : ℝ) ^ r i) ≤ Real.exp (4 / (1 - ρ)) := by
        refine (prod_le_prod₀ (g := fun i ↦ Real.exp (4 * (7 / 8 : ℝ) ^ r i))
          (fun _ _ ↦ by positivity) fun i _ ↦ by
            linarith [Real.add_one_le_exp (4 * (7 / 8 : ℝ) ^ r i)]).trans ?_
        rw [← Real.exp_sum]; refine Real.exp_le_exp.mpr ?_
        calc ∑ i ∈ Icc 1 n', 4 * (7 / 8 : ℝ) ^ r i
            ≤ ∑ i ∈ Icc 1 n', 4 * ρ ^ (n' - i) := sum_le_sum fun i hi ↦ by
              have hi_m := mem_Icc.mp hi
              have hpow_rel : (harperBeta c₁ T i) ^ (-c₃) =
                  (c₁ ^ c₃) ^ (n' - i) * (harperBeta c₁ T n') ^ (-c₃) := by
                have hβ_eq : harperBeta c₁ T i = (c₁ ^ (n' - i))⁻¹ * harperBeta c₁ T n' := by
                  rw [harperBeta_eq_pow_mul c₁ T hi_m.1 hi_m.2,
                    inv_mul_cancel_left₀ (by positivity)]
                rw [hβ_eq, Real.mul_rpow (by positivity) hβn'_pos.le,
                  Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
                  ← Real.rpow_natCast, ← Real.rpow_mul hc₁_pos.le, mul_comm ((n' - i : ℕ) : ℝ) c₃,
                  Real.rpow_mul hc₁_pos.le, Real.rpow_natCast]
              have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ c₁ ^ c₃ - 1 by linarith) (n' - i)
              rw [add_sub_cancel] at hb
              have hm := mul_le_mul hb hn'_gt10.le (by norm_num) (by positivity)
              have hri_ge : 10 * (c₁ ^ c₃ - 1) * ((n' - i : ℕ) : ℝ) ≤ (r i : ℝ) := by
                have h3 : 4 * k * (harperBeta c₁ T i) ^ (-c₃) ≤ (r i : ℝ) := Nat.le_ceil _
                rw [hpow_rel] at h3; linarith
              have h78 : (7 / 8 : ℝ) ^ r i ≤ ρ ^ (n' - i) := by
                rw [← Real.rpow_natCast (7 / 8 : ℝ), ← Real.rpow_natCast ρ]
                dsimp [ρ]; rw [← Real.rpow_mul (by norm_num)]
                exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hri_ge
              linarith
          _ = 4 * ∑ m ∈ range n', ρ ^ m := by
              rw [← mul_sum, sum_Icc_sub_eq_sum_range (fun m ↦ ρ ^ m) n']
          _ ≤ 4 / (1 - ρ) := by
              have h := mul_le_mul_of_nonneg_left (sum_range_pow_le_div hρ_pos.le hρ_lt1 n')
                (by norm_num : (0 : ℝ) ≤ 4)
              linarith [show 4 * (1 / (1 - ρ)) = 4 / (1 - ρ) by ring]
      exact hprod_Icc.trans (mul_le_mul_of_nonneg_right herr_le (prod_nonneg fun _ _ ↦ sq_nonneg _))
  rw [hsum_split, mul_add, Real.exp_add]
  exact (mul_le_mul hmain_exp htail_exp (Real.exp_pos _).le (by positivity)).trans_eq
    (by dsimp [C_trunc]; rw [Real.exp_add]; ring)

/-- Specialization of the truncated-exponential product bound at `(taoC1, taoC2, taoC3)` with
explicit constant $e^4$ and full block product $1 \le i \le n$. -/
theorem harper_prod_truncExp_bound {k k_w T : ℝ} (hk : 1 ≤ k) (hk_w0 : 0 ≤ k_w) (hk_w : k_w ≤ k)
    (hT_ge : Real.exp (Real.exp ((10000 * k) ^ 2)) ≤ T)
    {n : ℕ} (hnI : n ≤ harperIndex taoC1 taoC2 k T) {t : ℝ} (ht_cond : ∀ i ∈ Icc 1 n,
      |(harperG taoC1 T i n t).re| ≤ (harperBeta taoC1 T i) ^ (-taoC3)) :
    Real.exp (2 * k_w * ∑ i ∈ Icc 1 n, (harperG taoC1 T i n t).re) ≤
      Real.exp 4 * ∏ i ∈ range n, ‖truncExp
          (Nat.ceil (4 * k * (harperBeta taoC1 T (i + 1)) ^ (-(3 / 4 : ℝ))))
          (cosPrimeSum (harperBlockPrimes taoC1 T (i + 1))
            (fun p ↦ if 1 ≤ p ∧ (p : ℝ) ≤ T ^ harperBeta taoC1 T n then
              k_w * harperWeight (T ^ harperBeta taoC1 T n) p / Real.sqrt (p : ℝ)
            else 0) t : ℂ)‖ ^ 2 := by
  obtain ⟨hT_gt_e, _, _, _, _, _, hbetaI_le⟩ := harper_scale_setup hk hT_ge
  let r : ℕ → ℕ := fun i ↦ Nat.ceil (4 * k * (harperBeta taoC1 T i) ^ (-taoC3))
  let a : ℕ → ℝ := fun p ↦ if 1 ≤ p ∧ (p : ℝ) ≤ T ^ harperBeta taoC1 T n then
      k_w * harperWeight (T ^ harperBeta taoC1 T n) p / Real.sqrt (p : ℝ) else 0
  have hr_ge : ∀ i ∈ Icc 1 (harperIndex taoC1 taoC2 k T),
      100 + (harperIndex taoC1 taoC2 k T - i) ≤ r i := fun i hi ↦
    harperBeta_pow_neg_c3_ge_100_tao hk hT_gt_e hbetaI_le (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
  have hprod_Icc : Real.exp (2 * k_w * ∑ i ∈ Icc 1 n, (harperG taoC1 T i n t).re) ≤
        (∏ i ∈ Icc 1 n, (1 + 4 * (7 / 8 : ℝ) ^ r i)) * ∏ i ∈ range n, ‖truncExp (r (i + 1))
              (cosPrimeSum (harperBlockPrimes taoC1 T (i + 1)) a t : ℂ)‖ ^ 2 := by
    rw [mul_sum, show (∑ i ∈ Icc 1 n, 2 * k_w * (harperG taoC1 T i n t).re) =
        ∑ i ∈ Icc 1 n, 2 * (k_w * (harperG taoC1 T i n t).re) from
      sum_congr rfl fun _ _ ↦ by ring, Real.exp_sum,
      prod_range_eq_prod_Icc (fun i ↦ ‖truncExp (r i)
        (cosPrimeSum (harperBlockPrimes taoC1 T i) a t : ℂ)‖ ^ 2), ← prod_mul_distrib]
    refine prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun i hi ↦ ?_
    have hi_m := mem_Icc.mp hi
    have hr11 : 11 ≤ r i := by have := hr_ge i (mem_Icc.mpr ⟨hi_m.1, hi_m.2.trans hnI⟩); omega
    have hβi_pos := harperBeta_pos (zero_lt_one.trans one_lt_taoC1) hT_gt_e hi_m.1
    have hceil : |k_w * (harperG taoC1 T i n t).re| ≤ (r i : ℝ) / 4 := by
      rw [abs_mul, abs_of_nonneg hk_w0]
      have h1 := (mul_le_mul_of_nonneg_left (ht_cond i hi) hk_w0).trans
        (mul_le_mul_of_nonneg_right hk_w (Real.rpow_nonneg hβi_pos.le _))
      linarith [Nat.le_ceil (4 * k * (harperBeta taoC1 T i) ^ (-taoC3))]
    rw [← harperG_re_eq_cosPrimeSum_param one_lt_taoC1 hT_gt_e hi_m.2 t]
    exact exp_two_mul_le_mul_norm_sq_truncExp_of_abs_le hr11 hceil
  simpa only [r, taoC3_def] using hprod_Icc.trans (mul_le_mul_of_nonneg_right
    (harper_prod_truncExp_error_le hnI hr_ge) (prod_nonneg fun _ _ ↦ sq_nonneg _))

/-- Continuity of `t ↦ ‖truncExp r (cosPrimeSum B a t : ℂ)‖ ^ 2`. -/
theorem continuous_truncExp_cosPrimeSum (B : Finset ℕ) (r : ℕ) (a : ℕ → ℝ) :
    Continuous (fun t : ℝ ↦ ‖truncExp r (cosPrimeSum B a t : ℂ)‖ ^ 2) := by
  have hcont : Continuous (fun t : ℝ ↦ truncExp r (cosPrimeSum B a t : ℂ)) := by
    simp_rw [truncExp_def]; have hcos := continuous_cosPrimeSum B a; fun_prop
  exact (hcont.norm).pow 2

/-- Continuity of a finite prime Dirichlet polynomial `t ↦ ∑ p ∈ B, c p / p ^ (t * I)`. -/
theorem continuous_primePowSum (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) (c : ℕ → ℂ) :
    Continuous (fun t : ℝ ↦ ∑ p ∈ B, c p / (p : ℂ) ^ ((t : ℂ) * Complex.I)) := by
  refine continuous_finsetSum _ fun p hp ↦ ?_
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hB p hp).ne_zero
  exact continuous_const.div ((by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) * Complex.I).const_cpow
    (Or.inl hp_ne)) (fun _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hp_ne))

/-- Parametric translation of a real degree-sum bound $\sum_{i=1}^n \beta_i r_i \le \theta$ into
the integer frequency-product cap $\prod_{i=1}^n (\max(1, \sup B_i))^{r_i} \le M$ for any
$c_1 > 1$. -/
theorem harper_prod_max_pow_le_param {c₁ c₃ : ℝ} (hc₁ : 1 < c₁)
    {k T : ℝ} (hk : 1 ≤ k) (hT_ge : Real.exp (Real.exp ((10000 * k) ^ 2)) ≤ T)
    {n : ℕ} {M : ℕ} {θ : ℝ}
    (hsum_bd : ∑ i ∈ Icc 1 n, harperBeta c₁ T i *
        (Nat.ceil (4 * k * (harperBeta c₁ T i) ^ (-c₃)) : ℝ) ≤ θ)
    (hθ_le : T ^ θ ≤ (M : ℝ)) :
    ∏ i ∈ range n, (max 1 ((harperBlockPrimes c₁ T (i + 1)).sup id)) ^
        Nat.ceil (4 * k * (harperBeta c₁ T (i + 1)) ^ (-c₃)) ≤ M := by
  obtain ⟨hT_gt_e, _, _, _, _, _⟩ := harper_scale_setup_param hc₁ hk hT_ge
  have hT_gt1 : 1 < T :=
    (by linarith [Real.add_one_lt_exp one_ne_zero] : (1 : ℝ) < Real.exp 1).trans hT_gt_e
  have hT_pos : 0 < T := zero_lt_one.trans hT_gt1
  let r : ℕ → ℕ := fun i ↦ Nat.ceil (4 * k * (harperBeta c₁ T i) ^ (-c₃))
  rw [prod_range_eq_prod_Icc (fun i ↦ (max 1 ((harperBlockPrimes c₁ T i).sup id)) ^ r i)]
  refine Nat.cast_le (α := ℝ).mp ?_; rw [Nat.cast_prod]; simp_rw [Nat.cast_pow]
  have hterm : ∀ i ∈ Icc 1 n, ((max 1 ((harperBlockPrimes c₁ T i).sup id) : ℕ) : ℝ) ^ r i ≤
        T ^ (harperBeta c₁ T i * (r i : ℝ)) := fun i _ ↦ by
    have hsup_le :
        ((max 1 ((harperBlockPrimes c₁ T i).sup id) : ℕ) : ℝ) ≤ T ^ harperBeta c₁ T i := by
      rw [Nat.cast_max, Nat.cast_one]
      refine max_le (Real.one_le_rpow hT_gt1.le (harperBeta_nonneg (by linarith) T i)) ?_
      by_cases hne : (harperBlockPrimes c₁ T i).Nonempty
      · obtain ⟨p, hp_mem, hp_sup⟩ := exists_mem_eq_sup _ hne id
        rw [hp_sup]; exact ((mem_harperBlockPrimes_iff hT_pos.le).mp hp_mem).2.2
      · rw [not_nonempty_iff_eq_empty.mp hne]
        simp only [sup_empty, bot_eq_zero', Nat.cast_zero]; exact Real.rpow_nonneg hT_pos.le _
    exact (pow_le_pow_left₀ (by positivity) hsup_le _).trans_eq
      (by rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le])
  calc ∏ i ∈ Icc 1 n, ((max 1 ((harperBlockPrimes c₁ T i).sup id) : ℕ) : ℝ) ^ r i
      ≤ ∏ i ∈ Icc 1 n, T ^ (harperBeta c₁ T i * (r i : ℝ)) :=
        prod_le_prod₀ (fun _ _ ↦ by positivity) hterm
    _ = T ^ (∑ i ∈ Icc 1 n, harperBeta c₁ T i * (r i : ℝ)) := by rw [Real.rpow_sum_of_pos hT_pos]
    _ ≤ T ^ θ := Real.rpow_le_rpow_of_exponent_le hT_gt1.le hsum_bd
    _ ≤ (M : ℝ) := hθ_le

/-- Specialization of `harper_prod_max_pow_le_param` at `(taoC1, taoC2, taoC3)`. -/
theorem harper_prod_max_pow_le {k T : ℝ} (hk : 1 ≤ k)
    (hT_ge : Real.exp (Real.exp ((10000 * k) ^ 2)) ≤ T) {n : ℕ} {M : ℕ} {θ : ℝ}
    (hsum_bd : ∑ i ∈ Icc 1 n, harperBeta taoC1 T i *
        (Nat.ceil (4 * k * (harperBeta taoC1 T i) ^ (-(3 / 4 : ℝ))) : ℝ) ≤ θ)
    (hθ_le : T ^ θ ≤ (M : ℝ)) :
    ∏ i ∈ range n, (max 1 ((harperBlockPrimes taoC1 T (i + 1)).sup id)) ^
        Nat.ceil (4 * k * (harperBeta taoC1 T (i + 1)) ^ (-(3 / 4 : ℝ))) ≤ M := by
  have hsum_bd' : ∑ i ∈ Icc 1 n, harperBeta taoC1 T i *
      (Nat.ceil (4 * k * (harperBeta taoC1 T i) ^ (-taoC3)) : ℝ) ≤ θ := by
    simpa only [taoC3_def] using hsum_bd
  simpa only [taoC3_def] using
    harper_prod_max_pow_le_param one_lt_taoC1 hk hT_ge hsum_bd' hθ_le

private lemma harper_sum_beta_geom_le_param {c₁ : ℝ} (hc₁ : 1 < c₁) (T : ℝ) {n : ℕ} :
    ∑ i ∈ Icc 1 n, harperBeta c₁ T i ≤ (c₁ / (c₁ - 1)) * harperBeta c₁ T n := by
  have hc₁_pos : 0 < c₁ := zero_lt_one.trans hc₁
  have hterm : ∀ i ∈ Icc 1 n,
      harperBeta c₁ T i = (c₁⁻¹) ^ (n - i) * harperBeta c₁ T n := fun i hi ↦ by
    have hm := mem_Icc.mp hi
    rw [harperBeta_eq_pow_mul c₁ T hm.1 hm.2, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ hc₁_pos.ne', one_pow, one_mul]
  have hgeom : ∑ i ∈ Icc 1 n, (c₁⁻¹) ^ (n - i) ≤ c₁ / (c₁ - 1) := by
    rw [sum_Icc_sub_eq_sum_range (fun m ↦ (c₁⁻¹) ^ m) n]
    refine (sum_range_pow_le_div (inv_nonneg.mpr hc₁_pos.le)
      (inv_lt_one_of_one_lt₀ hc₁) n).trans_eq ?_
    field_simp [hc₁_pos.ne', show c₁ - 1 ≠ 0 by linarith]
  rw [sum_congr rfl hterm, ← sum_mul]
  exact mul_le_mul_of_nonneg_right hgeom (harperBeta_nonneg hc₁_pos.le T n)

private lemma harper_sum_beta_one_sub_geom_le_param {c₁ c₃ : ℝ} (hc₁ : 1 < c₁)
    (hc₃ : c₃ < 1) (T : ℝ) {n : ℕ} :
    ∑ i ∈ Icc 1 n, (harperBeta c₁ T i) ^ (1 - c₃) ≤
      (harperParamA c₁ c₃ / (harperParamA c₁ c₃ - 1)) *
        (harperBeta c₁ T n) ^ (1 - c₃) := by
  have hc₁_pos : 0 < c₁ := zero_lt_one.trans hc₁
  set a : ℝ := harperParamA c₁ c₃
  have ha_gt1 : 1 < a := by
    dsimp [a]; rw [harperParamA_def]; exact Real.one_lt_rpow hc₁ (by linarith)
  have hterm : ∀ i ∈ Icc 1 n, (harperBeta c₁ T i) ^ (1 - c₃) =
        (a⁻¹) ^ (n - i) * (harperBeta c₁ T n) ^ (1 - c₃) := fun i hi ↦ by
    have hm := mem_Icc.mp hi
    rw [show harperBeta c₁ T i = (c₁ ^ (n - i))⁻¹ * harperBeta c₁ T n by
        rw [harperBeta_eq_pow_mul c₁ T hm.1 hm.2, inv_mul_cancel_left₀ (by positivity)],
      Real.mul_rpow (by positivity) (harperBeta_nonneg hc₁_pos.le T n),
      Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hc₁_pos.le,
      mul_comm ((n - i : ℕ) : ℝ) (1 - c₃), Real.rpow_mul hc₁_pos.le,
      Real.rpow_natCast, ← harperParamA_def, inv_pow]
  have hgeom : ∑ i ∈ Icc 1 n, (a⁻¹) ^ (n - i) ≤ a / (a - 1) := by
    rw [sum_Icc_sub_eq_sum_range (fun m ↦ (a⁻¹) ^ m) n]
    refine (sum_range_pow_le_div (inv_nonneg.mpr (by linarith))
      (inv_lt_one_of_one_lt₀ ha_gt1) n).trans_eq ?_
    field_simp [show a ≠ 0 by linarith, show a - 1 ≠ 0 by linarith]
  rw [sum_congr rfl hterm, ← sum_mul]
  exact mul_le_mul_of_nonneg_right hgeom (Real.rpow_nonneg (harperBeta_nonneg hc₁_pos.le T n) _)

private lemma harper_ceil_deg_sum_split_param {c₁ c₃ : ℝ} (hc₁ : 1 < c₁)
    {k T : ℝ} (hk : 0 ≤ k) (hT_gt_e : Real.exp 1 < T) (n : ℕ) :
    ∑ i ∈ Icc 1 n, harperBeta c₁ T i *
        (Nat.ceil (4 * k * (harperBeta c₁ T i) ^ (-c₃)) : ℝ) ≤
      4 * k * ∑ i ∈ Icc 1 n, (harperBeta c₁ T i) ^ (1 - c₃) +
        ∑ i ∈ Icc 1 n, harperBeta c₁ T i := by
  have hterm_le : ∀ i ∈ Icc 1 n, harperBeta c₁ T i *
          (Nat.ceil (4 * k * (harperBeta c₁ T i) ^ (-c₃)) : ℝ) ≤
        4 * k * (harperBeta c₁ T i) ^ (1 - c₃) + harperBeta c₁ T i := fun i hi ↦ by
    have hβ_pos := harperBeta_pos (zero_lt_one.trans hc₁) hT_gt_e (mem_Icc.mp hi).1
    have hnn : 0 ≤ 4 * k * (harperBeta c₁ T i) ^ (-c₃) :=
      mul_nonneg (mul_nonneg (by norm_num) hk) (Real.rpow_nonneg hβ_pos.le _)
    have hpow_eq : harperBeta c₁ T i * (harperBeta c₁ T i) ^ (-c₃) =
        (harperBeta c₁ T i) ^ (1 - c₃) := by
      conv_lhs => lhs; rw [← Real.rpow_one (harperBeta c₁ T i)]
      rw [← Real.rpow_add hβ_pos, ← sub_eq_add_neg]
    calc harperBeta c₁ T i * (Nat.ceil (4 * k * (harperBeta c₁ T i) ^ (-c₃)) : ℝ)
        ≤ harperBeta c₁ T i * (4 * k * (harperBeta c₁ T i) ^ (-c₃) + 1) :=
          mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one hnn).le hβ_pos.le
      _ = 4 * k * (harperBeta c₁ T i * (harperBeta c₁ T i) ^ (-c₃)) + harperBeta c₁ T i := by ring
      _ = 4 * k * (harperBeta c₁ T i) ^ (1 - c₃) + harperBeta c₁ T i := by rw [hpow_eq]
  exact (sum_le_sum hterm_le).trans_eq (by rw [sum_add_distrib, ← mul_sum])

private lemma harper_lemma1_quarter_sum_le {c₁ c₂ c₃ B : ℝ} (hc₁ : 1 < c₁) (hc₃_le : c₃ ≤ 3 / 4)
    {k T : ℝ} (hk : 1 ≤ k) (hT_ge : Real.exp (Real.exp ((10000 * k) ^ 2)) ≤ T)
    (hB_lo : 1 / 10000 ≤ B)
    (hB : k * (harperParamA c₁ c₃) ^ 2 / (harperParamA c₁ c₃ - 1) *
      Real.exp (-c₂ * k * (1 - c₃)) ≤ B) :
    4 * k * ∑ i ∈ Icc 1 (harperIndex c₁ c₂ k T), (harperBeta c₁ T i) ^ (1 - c₃) ≤ 4 * B := by
  obtain ⟨hT_gt_e, hloglog_ge, _, _, _, _⟩ := harper_scale_setup_param hc₁ hk hT_ge
  have hc₁_pos : 0 < c₁ := zero_lt_one.trans hc₁
  have h1mc₃_pos : 0 < 1 - c₃ := by linarith
  set I : ℕ := harperIndex c₁ c₂ k T; have hI1 : 1 ≤ I := one_le_harperIndex c₁ c₂ k T
  by_cases hI_eq : I = 1
  · rw [hI_eq, show Icc 1 1 = {1} by decide, sum_singleton]
    have hβ1_le : harperBeta c₁ T 1 ≤ (((10000 * k) ^ 2) ^ 2)⁻¹ := by
      rw [harperBeta_succ, pow_zero, one_div]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hloglog_ge 2)
    have hβ1_pos : 0 < harperBeta c₁ T 1 := harperBeta_pos hc₁_pos hT_gt_e le_rfl
    have hk4 : (1 : ℝ) ≤ ((10000 * k) ^ 2) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (10000 * k) ^ 2 := by nlinarith
      nlinarith
    have hpow4 : (harperBeta c₁ T 1) ^ (1 - c₃) ≤ (10000 * k)⁻¹ := by
      refine ((Real.rpow_le_rpow_of_exponent_ge hβ1_pos
        (hβ1_le.trans (inv_le_one_of_one_le₀ hk4)) (by linarith)).trans
        (Real.rpow_le_rpow hβ1_pos.le hβ1_le (by norm_num : (0 : ℝ) ≤ 1 / 4))).trans_eq ?_
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]; norm_num
    have h1 := mul_le_mul_of_nonneg_left hpow4 (by positivity : 0 ≤ 4 * k)
    have h2 : 4 * k * (10000 * k)⁻¹ = 4 / 10000 := by field_simp [show k ≠ 0 by linarith]
    linarith
  · have hI2 : 2 ≤ I := by omega
    have hratio : harperBeta c₁ T I = c₁ * harperBeta c₁ T (I - 1) := by
      have hr := harperBeta_ratio c₁ T (by omega : 1 ≤ I - 1)
      rwa [Nat.sub_add_cancel (by omega)] at hr
    have hβI_exp : harperBeta c₁ T I ≤ c₁ * Real.exp (-c₂ * k) :=
      hratio ▸ mul_le_mul_of_nonneg_left
        (harperBeta_harperIndex_sub_one_le c₁ c₂ k T hc₁ hT_gt_e) hc₁_pos.le
    set a₀ : ℝ := harperParamA c₁ c₃
    have ha₀_gt1 : 1 < a₀ := by
      dsimp [a₀]; rw [harperParamA_def]; exact Real.one_lt_rpow hc₁ h1mc₃_pos
    have hβI_q : (harperBeta c₁ T I) ^ (1 - c₃) ≤ a₀ * Real.exp (-c₂ * k * (1 - c₃)) := by
      refine (Real.rpow_le_rpow (harperBeta_nonneg hc₁_pos.le T I)
        hβI_exp h1mc₃_pos.le).trans_eq ?_
      rw [Real.mul_rpow hc₁_pos.le (Real.exp_pos _).le, ← harperParamA_def, ← Real.exp_mul,
        mul_assoc]
    have hgeom := harper_sum_beta_one_sub_geom_le_param hc₁ (by linarith : c₃ < 1) T (n := I)
    have ha₀_nn : 0 ≤ a₀ / (a₀ - 1) := div_nonneg (by linarith) (by linarith)
    calc 4 * k * ∑ i ∈ Icc 1 I, (harperBeta c₁ T i) ^ (1 - c₃)
        ≤ 4 * k * ((a₀ / (a₀ - 1)) * (harperBeta c₁ T I) ^ (1 - c₃)) := by gcongr
      _ ≤ 4 * k * ((a₀ / (a₀ - 1)) * (a₀ * Real.exp (-c₂ * k * (1 - c₃)))) := by gcongr
      _ = 4 * (k * a₀ ^ 2 / (a₀ - 1) * Real.exp (-c₂ * k * (1 - c₃))) := by ring
      _ ≤ 4 * B := by linarith

/-- Parametric degree-sum bound $\sum_{i=1}^{\mathcal{I}} \beta_i r_i \le 23 / 50$ for Lemmas 1
and 3 under `IsHarperLemma1Params`. -/
theorem harper_lemma1_deg_sum_le_param {c₁ c₂ c₃ : ℝ} (hp : IsHarperLemma1Params c₁ c₂ c₃)
    {k T : ℝ} (hk : 1 ≤ k) (hT_ge : Real.exp (Real.exp ((10000 * k) ^ 2)) ≤ T) :
    ∑ i ∈ Icc 1 (harperIndex c₁ c₂ k T), harperBeta c₁ T i *
        (Nat.ceil (4 * k * (harperBeta c₁ T i) ^ (-c₃)) : ℝ) ≤ 23 / 50 := by
  obtain ⟨hc₁, _, hc₃_pos, hc₃_le, hk_cond⟩ := hp; have hlem1_bd := hk_cond k hk
  obtain ⟨hT_gt_e, hloglog_ge, _, _, _, _⟩ := harper_scale_setup_param hc₁ hk hT_ge
  have hc₁_pos : 0 < c₁ := zero_lt_one.trans hc₁; have h1mc₃_pos : 0 < 1 - c₃ := by linarith
  set I : ℕ := harperIndex c₁ c₂ k T; have hI1 : 1 ≤ I := one_le_harperIndex c₁ c₂ k T
  have hquarter := harper_lemma1_quarter_sum_le hc₁ hc₃_le hk hT_ge (by norm_num) hlem1_bd
  have hβ_sum_le : ∑ i ∈ Icc 1 I, harperBeta c₁ T i ≤ 1 / 11 := by
    by_cases hI_eq : I = 1
    · rw [hI_eq, show Icc 1 1 = {1} by decide, sum_singleton, harperBeta_succ, pow_zero, one_div]
      have hk11 : (11 : ℝ) ≤ ((10000 * k) ^ 2) ^ 2 := by
        nlinarith [show (100 : ℝ) ≤ (10000 * k) ^ 2 by nlinarith]
      rw [one_div]; exact (inv_anti₀ (by positivity)
        (pow_le_pow_left₀ (by positivity) hloglog_ge 2)).trans (inv_anti₀ (by norm_num) hk11)
    · have hI2 : 2 ≤ I := by omega
      have hratio : harperBeta c₁ T I = c₁ * harperBeta c₁ T (I - 1) := by
        have hr := harperBeta_ratio c₁ T (by omega : 1 ≤ I - 1)
        rwa [Nat.sub_add_cancel (by omega)] at hr
      have hβI_exp : harperBeta c₁ T I ≤ c₁ * Real.exp (-c₂ * k) := hratio ▸
        mul_le_mul_of_nonneg_left
          (harperBeta_harperIndex_sub_one_le c₁ c₂ k T hc₁ hT_gt_e) hc₁_pos.le
      set a₀ : ℝ := harperParamA c₁ c₃
      have ha₀_gt1 : 1 < a₀ := by
        dsimp [a₀]; rw [harperParamA_def]; exact Real.one_lt_rpow hc₁ h1mc₃_pos
      have ha₀_lt_c₁ : a₀ < c₁ := by
        dsimp [a₀]; rw [harperParamA_def]; conv_rhs => rw [← Real.rpow_one c₁]
        exact Real.rpow_lt_rpow_of_exponent_lt hc₁ (by linarith)
      have hc₁_div_le : c₁ / (c₁ - 1) ≤ a₀ / (a₀ - 1) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      have ha₀_exp_le : a₀ * Real.exp (-c₂ * k * (1 - c₃)) ≤ 1 / 11 :=
        (mul_le_mul_of_nonneg_right (by rw [le_div_iff₀ (by linarith)]; nlinarith :
          a₀ ≤ k * a₀ ^ 2 / (a₀ - 1)) (Real.exp_pos _).le).trans hlem1_bd
      have hc₁_exp_le : c₁ * Real.exp (-c₂ * k) ≤ a₀ * Real.exp (-c₂ * k * (1 - c₃)) := by
        have hpow_eq : (a₀ * Real.exp (-c₂ * k * (1 - c₃))) ^ (1 - c₃)⁻¹ =
            c₁ * Real.exp (-c₂ * k) := by
          dsimp [a₀]; rw [Real.mul_rpow (by linarith) (Real.exp_pos _).le, harperParamA_def,
            ← Real.rpow_mul hc₁_pos.le, mul_inv_cancel₀ h1mc₃_pos.ne', Real.rpow_one,
            ← Real.exp_mul, mul_assoc, mul_inv_cancel₀ h1mc₃_pos.ne', mul_one]
        rw [← hpow_eq]; exact (Real.rpow_le_rpow_of_exponent_ge (by positivity)
          (ha₀_exp_le.trans (by norm_num)) ((one_le_inv₀ h1mc₃_pos).mpr (by linarith))).trans_eq
            (Real.rpow_one _)
      have ha_ratio_le : a₀ ^ 2 / (a₀ - 1) ≤ k * a₀ ^ 2 / (a₀ - 1) :=
        div_le_div_of_nonneg_right (by nlinarith [sq_nonneg a₀]) (by linarith)
      calc ∑ i ∈ Icc 1 I, harperBeta c₁ T i
          ≤ (c₁ / (c₁ - 1)) * harperBeta c₁ T I := harper_sum_beta_geom_le_param hc₁ T (n := I)
        _ ≤ (c₁ / (c₁ - 1)) * (c₁ * Real.exp (-c₂ * k)) :=
            mul_le_mul_of_nonneg_left hβI_exp (div_nonneg hc₁_pos.le (by linarith))
        _ ≤ (a₀ / (a₀ - 1)) * (a₀ * Real.exp (-c₂ * k * (1 - c₃))) := mul_le_mul hc₁_div_le
            hc₁_exp_le (by positivity) (div_nonneg (by linarith) (by linarith))
        _ = a₀ ^ 2 / (a₀ - 1) * Real.exp (-c₂ * k * (1 - c₃)) := by ring
        _ ≤ k * a₀ ^ 2 / (a₀ - 1) * Real.exp (-c₂ * k * (1 - c₃)) :=
            mul_le_mul_of_nonneg_right ha_ratio_le (Real.exp_pos _).le
        _ ≤ 1 / 11 := hlem1_bd
  have hsplit := harper_ceil_deg_sum_split_param (c₃ := c₃) (k := k) hc₁ (by linarith) hT_gt_e I
  linarith

/-- Specialization of the Lemma 1 degree-sum bound at `(taoC1, taoC2, taoC3)` with bound $1 / 3$. -/
theorem harper_lemma1_deg_sum_le {k T : ℝ} (hk : 1 ≤ k)
    (hT_ge : Real.exp (Real.exp ((10000 * k) ^ 2)) ≤ T) :
    ∑ i ∈ Icc 1 (harperIndex taoC1 taoC2 k T), harperBeta taoC1 T i *
        (Nat.ceil (4 * k * (harperBeta taoC1 T i) ^ (-(3 / 4 : ℝ))) : ℝ) ≤ 1 / 3 := by
  obtain ⟨hT_gt_e, _, _, _, _, _, hbetaI_le⟩ := harper_scale_setup hk hT_ge
  set I : ℕ := harperIndex taoC1 taoC2 k T
  have hsplit := harper_ceil_deg_sum_split_param (c₁ := taoC1) (c₃ := taoC3) (k := k) one_lt_taoC1
    (by linarith) hT_gt_e I
  have hquarter := harper_lemma1_quarter_sum_le one_lt_taoC1 (by rw [taoC3_def]) hk hT_ge
    (by norm_num) (lemma1_constraint_tao_lt_seven_hundredths hk).le
  have hβ_sum_le : ∑ i ∈ Icc 1 I, harperBeta taoC1 T i ≤ 1 / 100 := by
    have h1 := harper_sum_beta_geom_le_param one_lt_taoC1 T (n := I)
    rw [show taoC1 / (taoC1 - 1) = 5 / 3 by rw [taoC1_def]; norm_num] at h1
    exact (h1.trans (mul_le_mul_of_nonneg_left hbetaI_le (by norm_num))).trans (by norm_num)
  rw [taoC3_def] at hsplit hquarter; linarith

/-- Parametric degree-sum bound $\sum_{i=1}^{j} \beta_i r_i \le \delta$ for $1 \le j < \mathcal{I}$
under minimal hypotheses $1 < c_1$, $c_3 < 1$, and the direct exponential degree cap. -/
theorem harper_lemma2_deg_sum_le_param {c₁ c₂ c₃ : ℝ} (hc₁ : 1 < c₁) (hc₃ : c₃ < 1)
    {k T δ : ℝ} (hk : 0 ≤ k) (hT : Real.exp 1 < T)
    {j : ℕ} (hj1 : 1 ≤ j) (hjI : j < harperIndex c₁ c₂ k T)
    (hdeg : 4 * (k * harperParamA c₁ c₃ / (harperParamA c₁ c₃ - 1) *
      Real.exp (-c₂ * k * (1 - c₃))) + (c₁ / (c₁ - 1)) * Real.exp (-c₂ * k) ≤ δ) :
    ∑ i ∈ Icc 1 j, harperBeta c₁ T i *
        (Nat.ceil (4 * k * (harperBeta c₁ T i) ^ (-c₃)) : ℝ) ≤ δ := by
  have hc₁_pos : 0 < c₁ := zero_lt_one.trans hc₁; set βj : ℝ := harperBeta c₁ T j
  have hβj_pos : 0 < βj := harperBeta_pos hc₁_pos hT hj1
  have hβj_exp : βj ≤ Real.exp (-c₂ * k) :=
    ((harperBeta_strictMono hc₁ hT).monotone (by omega : j ≤ harperIndex c₁ c₂ k T - 1)).trans
      (harperBeta_harperIndex_sub_one_le c₁ c₂ k T hc₁ hT)
  have hβ_sum_le : ∑ i ∈ Icc 1 j, harperBeta c₁ T i ≤ (c₁ / (c₁ - 1)) * Real.exp (-c₂ * k) :=
    (harper_sum_beta_geom_le_param hc₁ T (n := j)).trans
      (mul_le_mul_of_nonneg_left hβj_exp (div_nonneg hc₁_pos.le (by linarith)))
  set a₀ : ℝ := harperParamA c₁ c₃
  have ha₀_gt1 : 1 < a₀ := by
    dsimp [a₀]; rw [harperParamA_def]; exact Real.one_lt_rpow hc₁ (by linarith)
  have hβj_q : βj ^ (1 - c₃) ≤ Real.exp (-c₂ * k * (1 - c₃)) :=
    (Real.rpow_le_rpow hβj_pos.le hβj_exp (by linarith : 0 ≤ 1 - c₃)).trans_eq
      (Real.exp_mul _ _).symm
  have ha₀_nn : 0 ≤ a₀ / (a₀ - 1) := div_nonneg (by linarith) (by linarith)
  have hquarter_le : 4 * k * ∑ i ∈ Icc 1 j, (harperBeta c₁ T i) ^ (1 - c₃) ≤
      4 * (k * a₀ / (a₀ - 1) * Real.exp (-c₂ * k * (1 - c₃))) := by
    have hgeom := harper_sum_beta_one_sub_geom_le_param hc₁ hc₃ T (n := j)
    calc 4 * k * ∑ i ∈ Icc 1 j, (harperBeta c₁ T i) ^ (1 - c₃)
        ≤ 4 * k * ((a₀ / (a₀ - 1)) * βj ^ (1 - c₃)) := by gcongr
      _ ≤ 4 * k * ((a₀ / (a₀ - 1)) * Real.exp (-c₂ * k * (1 - c₃))) := by gcongr
      _ = 4 * (k * a₀ / (a₀ - 1) * Real.exp (-c₂ * k * (1 - c₃))) := by ring
  linarith [harper_ceil_deg_sum_split_param (c₃ := c₃) (k := k) hc₁ hk hT j]

/-- Specialization of `harper_lemma2_deg_sum_le_param` at `(taoC1, taoC2, taoC3)` with bound
$1 / 5$. -/
theorem harper_lemma2_deg_sum_le {k T : ℝ} (hk : 1 ≤ k)
    (hT_ge : Real.exp (Real.exp ((10000 * k) ^ 2)) ≤ T)
    {j : ℕ} (hj1 : 1 ≤ j) (hjI : j < harperIndex taoC1 taoC2 k T) :
    ∑ i ∈ Icc 1 j, harperBeta taoC1 T i *
        (Nat.ceil (4 * k * (harperBeta taoC1 T i) ^ (-(3 / 4 : ℝ))) : ℝ) ≤ 1 / 5 := by
  have hT_gt_e := (harper_scale_setup_param one_lt_taoC1 hk hT_ge).1
  set a : ℝ := harperParamA taoC1 taoC3
  have ha_eq : a = (5 / 2 : ℝ) ^ (1 / 4 : ℝ) := by
    dsimp [a]; rw [harperParamA_def, taoC1_def, taoC3_def]; norm_num
  have ha_pow4 : a ^ (4 : ℕ) = 5 / 2 := by
    rw [ha_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have ha_gt : 5 / 4 < a := lt_of_pow_lt_pow_left₀ 4
    (by rw [ha_eq]; exact Real.rpow_nonneg (by norm_num) _) (by rw [ha_pow4]; norm_num)
  have ha_lt : a < 63 / 50 := lt_of_pow_lt_pow_left₀ 4 (by norm_num) (by rw [ha_pow4]; norm_num)
  have ha_ratio : a / (a - 1) < 126 / 25 := by rw [div_lt_iff₀ (by linarith)]; linarith
  have hk_exp104 : k * Real.exp (-taoC2 * k * (1 - taoC3)) < 1 / 104 := by
    have hmul := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (k - 1)] : k ≤ Real.exp (k - 1))
      (Real.exp_pos (-taoC2 * k * (1 - taoC3))).le
    rw [← Real.exp_add, taoC2_def, taoC3_def] at hmul
    have hneg : Real.exp (-(93 / 20 : ℝ)) < 1 / 104 := by
      rw [Real.exp_neg, one_div]
      exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr exp_93_div_20_gt_104
    exact hmul.trans_lt ((Real.exp_le_exp.mpr (by linarith)).trans_lt hneg)
  have h1 : k * a / (a - 1) * Real.exp (-taoC2 * k * (1 - taoC3)) < (126 / 25 : ℝ) * (1 / 104) := by
    rw [show k * a / (a - 1) * Real.exp (-taoC2 * k * (1 - taoC3)) =
      a / (a - 1) * (k * Real.exp (-taoC2 * k * (1 - taoC3))) by ring]
    exact mul_lt_mul ha_ratio hk_exp104.le (mul_pos (by linarith) (Real.exp_pos _)) (by norm_num)
  have h2 : (taoC1 / (taoC1 - 1)) * Real.exp (-taoC2 * k) ≤ 1 / 1000 := by
    have hpow : (2 : ℝ) ^ 18 ≤ Real.exp 18 := by
      rw [show (18 : ℝ) = ((18 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 18
    have hexp18 : Real.exp (-taoC2 * k) ≤ ((2 : ℝ) ^ 18)⁻¹ :=
      (Real.exp_le_exp.mpr (by rw [taoC2_def]; nlinarith : -taoC2 * k ≤ -18)).trans
        (by rw [Real.exp_neg]; exact inv_anti₀ (by positivity) hpow)
    rw [taoC1_def]; exact (mul_le_mul_of_nonneg_left hexp18 (by norm_num)).trans (by norm_num)
  simpa only [taoC3_def] using
    harper_lemma2_deg_sum_le_param one_lt_taoC1 half_lt_taoC3_lt_one.2 (by linarith) hT_gt_e
      hj1 hjI (by linarith : 4 * (k * a / (a - 1) * Real.exp (-taoC2 * k * (1 - taoC3))) +
        (taoC1 / (taoC1 - 1)) * Real.exp (-taoC2 * k) ≤ 1 / 5)

/-- Parametric Markov tail decay bound for any $c_1 > 1$, $1 / 2 < c_3 < 1$, and
$\theta \in (0, 1)$ with $c_4(c_1, c_3)^{-1} < (2 c_3 - 1) \theta$: absorbs the
$1 / \beta_{\mathrm{next}}$ union-bound factor and $(\log c_1 + 1 / 100)^q$ for all
$0 < \beta_{\mathrm{next}} \le e^{-1}$. -/
theorem harper_tail_bound_param {c₁ c₃ θ : ℝ} (hc₁ : 1 < c₁)
    (hc₃_lo : 1 / 2 < c₃) (hc₃_hi : c₃ < 1) (hθ_pos : 0 < θ) (hθ_lt : θ < 1)
    (hgap : (harperC4 c₁ c₃)⁻¹ < (2 * c₃ - 1) * θ) :
    ∃ C_tail : ℝ, 0 < C_tail ∧
      ∀ βnext : ℝ, 0 < βnext → βnext ≤ Real.exp (-1) →
        let q : ℕ := Nat.floor (θ / βnext)
        (1 / βnext) * ((q.factorial : ℝ) * (Real.log c₁ + 1 / 100) ^ q /
          (βnext ^ (-c₃)) ^ (2 * q)) ≤
          C_tail * Real.exp (-βnext⁻¹ * Real.log (1 / βnext) / harperC4 c₁ c₃) := by
  have hc₁_pos : 0 < c₁ := zero_lt_one.trans hc₁; set L : ℝ := Real.log c₁ + 1 / 100
  have hL_pos : 0 < L := by dsimp [L]; linarith [Real.log_pos hc₁]
  have hc4_pos : 0 < harperC4 c₁ c₃ := by
    rw [harperC4_def]; exact add_pos (div_pos hc₁_pos (by linarith)) zero_lt_one
  set C₁ : ℝ := (2 / θ) * max 1 L * Real.exp (4 / (θ ^ 2 * harperC4 c₁ c₃))
  set B : ℝ := θ * Real.log (max 1 (θ * L / Real.exp 1))
  set ε : ℝ := (2 * c₃ - 1) * θ - (harperC4 c₁ c₃)⁻¹; have hε_pos : 0 < ε := by linarith
  set X₀ : ℝ := max 1 (Real.exp ((B + 1) / ε))
  set C₂ : ℝ := Real.exp 1 * max 6 (X₀ ^ 3 * Real.exp (X₀ * B))
  refine ⟨max C₁ C₂, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun βnext hβ_pos hβ_le ↦ ?_⟩
  intro q; set x : ℝ := 1 / βnext; have hx_eq : x = βnext⁻¹ := one_div βnext
  have hx_ge_e : Real.exp 1 ≤ x := by
    rw [hx_eq]; rw [Real.exp_neg] at hβ_le; simpa [inv_inv] using inv_anti₀ hβ_pos hβ_le
  have hx_ge1 : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hx_ge_e
  have hlogx_ge1 : 1 ≤ Real.log x := by
    linarith [Real.log_le_log (Real.exp_pos 1) hx_ge_e, Real.log_exp 1]
  have hV_inv : (1 / (βnext ^ (-c₃)) ^ (2 * q)) = βnext ^ ((2 * c₃) * (q : ℝ)) := by
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_mul hβ_pos.le,
      ← Real.rpow_neg hβ_pos.le]; congr 1; push_cast; ring
  have hβ_le1 : βnext ≤ 1 := hβ_le.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hdiv_rw : (q.factorial : ℝ) * L ^ q / (βnext ^ (-c₃)) ^ (2 * q) =
      (q.factorial : ℝ) * L ^ q * βnext ^ ((2 * c₃) * (q : ℝ)) := by
    rw [div_eq_mul_inv, ← hV_inv, one_div]
  by_cases hsmall : θ / 2 < βnext
  · have hq_le1 : q ≤ 1 := by
      have : q < 2 := (Nat.floor_lt (by positivity)).mpr
        ((div_lt_iff₀ hβ_pos).mpr (by norm_num; linarith))
      omega
    have hfac_le1 : (q.factorial : ℝ) ≤ 1 := by interval_cases q <;> norm_num
    have hLq_le : L ^ q ≤ max 1 L := by interval_cases q <;> simp
    have hβpow_le1 : βnext ^ ((2 * c₃) * (q : ℝ)) ≤ 1 :=
      Real.rpow_le_one hβ_pos.le hβ_le1 (by positivity)
    have hx_lt : x < 2 / θ := by dsimp [x]; rw [div_lt_div_iff₀ hβ_pos hθ_pos]; linarith
    have hlogx_le : Real.log x ≤ 2 / θ :=
      ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)).trans hx_lt.le
    have h1_le_exp : 1 ≤ Real.exp (4 / (θ ^ 2 * harperC4 c₁ c₃)) *
        Real.exp (-βnext⁻¹ * Real.log (1 / βnext) / harperC4 c₁ c₃) := by
      rw [← Real.exp_add]; refine Real.one_le_exp ?_
      have hmul : x * Real.log x ≤ 4 / θ ^ 2 :=
        (mul_le_mul hx_lt.le hlogx_le (by linarith) (by positivity)).trans_eq (by ring)
      have hdiv := div_le_div_of_nonneg_right hmul hc4_pos.le; rw [div_div] at hdiv
      have heq : -βnext⁻¹ * Real.log (1 / βnext) / harperC4 c₁ c₃ =
          -(x * Real.log x / harperC4 c₁ c₃) := by dsimp [x]; rw [one_div]; ring
      linarith
    calc (1 / βnext) * ((q.factorial : ℝ) * L ^ q / (βnext ^ (-c₃)) ^ (2 * q))
        = x * ((q.factorial : ℝ) * L ^ q * βnext ^ ((2 * c₃) * (q : ℝ))) := by rw [hdiv_rw]
      _ ≤ (2 / θ) * (1 * max 1 L * 1) :=
            mul_le_mul hx_lt.le (by gcongr) (by positivity) (by positivity)
      _ = (2 / θ) * max 1 L * 1 := by ring
      _ ≤ (2 / θ) * max 1 L * (Real.exp (4 / (θ ^ 2 * harperC4 c₁ c₃)) *
            Real.exp (-βnext⁻¹ * Real.log (1 / βnext) / harperC4 c₁ c₃)) := by gcongr
      _ = C₁ * Real.exp (-βnext⁻¹ * Real.log (1 / βnext) / harperC4 c₁ c₃) := by dsimp [C₁]; ring
      _ ≤ max C₁ C₂ * Real.exp (-βnext⁻¹ * Real.log (1 / βnext) / harperC4 c₁ c₃) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · push Not at hsmall
    have hq1 : 1 ≤ q := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hβ_pos]; linarith)
    have hq_le : (q : ℝ) ≤ θ * x := by
      have h : (q : ℝ) ≤ θ / βnext := Nat.floor_le (div_nonneg hθ_pos.le hβ_pos.le)
      rwa [div_eq_mul_one_div] at h
    have hq_gt : θ * x - 1 < (q : ℝ) := by
      have h : θ / βnext < (q : ℝ) + 1 := Nat.lt_floor_add_one (θ / βnext)
      rw [div_eq_mul_one_div] at h; linarith
    have hfac := factorial_le_exp_mul_self_mul_div_exp_pow q hq1
    have hβ_split : βnext ^ ((2 * c₃) * (q : ℝ)) =
        βnext ^ q * βnext ^ ((2 * c₃ - 1) * (q : ℝ)) := by
      rw [← Real.rpow_natCast βnext q, ← Real.rpow_add hβ_pos]; congr 1; ring
    have hbase_pow : ((q : ℝ) / Real.exp 1) ^ q * L ^ q * βnext ^ q ≤ Real.exp (B * x) := by
      have hqb : (q : ℝ) * βnext ≤ θ := by
        have h := mul_le_mul_of_nonneg_right hq_le hβ_pos.le
        have hcancel : θ * x * βnext = θ := by dsimp [x]; field_simp [hβ_pos.ne']
        linarith
      have hbase_le : (q : ℝ) / Real.exp 1 * L * βnext ≤ max 1 (θ * L / Real.exp 1) :=
        ((show (q : ℝ) / Real.exp 1 * L * βnext = ((q : ℝ) * βnext) * L / Real.exp 1 by
          ring).trans_le (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hqb hL_pos.le) (Real.exp_pos 1).le)).trans
              (le_max_right _ _)
      rw [← mul_pow, ← mul_pow]
      have hm_pos : 0 < max 1 (θ * L / Real.exp 1) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      calc ((q : ℝ) / Real.exp 1 * L * βnext) ^ q
          ≤ (max 1 (θ * L / Real.exp 1)) ^ q := pow_le_pow_left₀ (by positivity) hbase_le q
        _ = Real.exp ((q : ℝ) * Real.log (max 1 (θ * L / Real.exp 1))) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos hm_pos, mul_comm]
        _ ≤ Real.exp (B * x) := Real.exp_le_exp.mpr (by
            dsimp [B]; rw [mul_right_comm]
            exact mul_le_mul_of_nonneg_right hq_le (Real.log_nonneg (le_max_left 1 _)))
    have hβ_rem : βnext ^ ((2 * c₃ - 1) * (q : ℝ)) ≤
        x * Real.exp (-(2 * c₃ - 1) * θ * x * Real.log x) := by
      have hlogβ : Real.log βnext = -Real.log x := by dsimp [x]; rw [one_div, Real.log_inv, neg_neg]
      rw [Real.rpow_def_of_pos hβ_pos, hlogβ]
      conv_rhs => lhs; rw [← Real.exp_log (by linarith : 0 < x)]
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have h1 := mul_le_mul_of_nonneg_right
        (mul_lt_mul_of_pos_left hq_gt (by linarith : 0 < 2 * c₃ - 1)).le
        (by linarith : 0 ≤ Real.log x)
      nlinarith
    have hx3_bd : x ^ 3 * Real.exp (x * (B - ε * Real.log x)) ≤
        max 6 (X₀ ^ 3 * Real.exp (X₀ * B)) := by
      by_cases hx_le : x ≤ X₀
      · refine le_trans ?_ (le_max_right _ _)
        have hB_nn : 0 ≤ B := mul_nonneg hθ_pos.le (Real.log_nonneg (le_max_left _ _))
        exact mul_le_mul (pow_le_pow_left₀ (by linarith) hx_le 3)
          (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hε_pos.le (by linarith : 0 ≤ Real.log x)]))
          (Real.exp_pos _).le (by positivity)
      · push Not at hx_le; refine le_trans ?_ (le_max_left _ _)
        have hlog_gt : (B + 1) / ε < Real.log x := by
          have h := Real.log_lt_log (Real.exp_pos _) ((le_max_right _ _).trans_lt hx_le)
          rwa [Real.log_exp] at h
        have hBε : B - ε * Real.log x ≤ -1 := by linarith [(div_lt_iff₀ hε_pos).mp hlog_gt]
        have h6 : x ^ 3 / 6 ≤ Real.exp x := by
          have hterm : x ^ 3 / ((3 : ℕ).factorial : ℝ) ≤ ∑ i ∈ range 4, x ^ i / (i.factorial : ℝ) :=
            single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg (by linarith : 0 ≤ x) i)
              (Nat.cast_nonneg _)) (mem_range.mpr (by decide))
          norm_num [Nat.factorial] at hterm
          exact hterm.trans (Real.sum_le_exp_of_nonneg (by linarith) 4)
        have hx3_neg : x ^ 3 * Real.exp (-x) ≤ 6 := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos x)]; linarith
        exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
          (by positivity)).trans hx3_neg
    have hxq_le : x * (q : ℝ) ≤ x ^ 2 := by nlinarith
    have hexp_comb : Real.exp (B * x) * Real.exp (-(2 * c₃ - 1) * θ * x * Real.log x) =
        Real.exp (x * (B - ε * Real.log x)) *
          Real.exp (-βnext⁻¹ * Real.log (1 / βnext) / harperC4 c₁ c₃) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [ε, x]; rw [one_div]; ring
    calc (1 / βnext) * ((q.factorial : ℝ) * L ^ q / (βnext ^ (-c₃)) ^ (2 * q))
        = x * ((q.factorial : ℝ) * L ^ q * (βnext ^ q * βnext ^ ((2 * c₃ - 1) * (q : ℝ)))) := by
            rw [hdiv_rw, hβ_split]
      _ ≤ x * ((Real.exp 1 * (q : ℝ) * ((q : ℝ) / Real.exp 1) ^ q) * L ^ q *
            (βnext ^ q * βnext ^ ((2 * c₃ - 1) * (q : ℝ)))) := by gcongr
      _ = Real.exp 1 * (x * (q : ℝ)) * (((q : ℝ) / Real.exp 1) ^ q * L ^ q * βnext ^ q) *
            βnext ^ ((2 * c₃ - 1) * (q : ℝ)) := by ring
      _ ≤ Real.exp 1 * x ^ 2 * Real.exp (B * x) *
            (x * Real.exp (-(2 * c₃ - 1) * θ * x * Real.log x)) := by gcongr
      _ = Real.exp 1 * (x ^ 3 * Real.exp (x * (B - ε * Real.log x))) *
            Real.exp (-βnext⁻¹ * Real.log (1 / βnext) / harperC4 c₁ c₃) := by
            calc Real.exp 1 * x ^ 2 * Real.exp (B * x) *
                  (x * Real.exp (-(2 * c₃ - 1) * θ * x * Real.log x))
                = Real.exp 1 * x ^ 3 * (Real.exp (B * x) *
                    Real.exp (-(2 * c₃ - 1) * θ * x * Real.log x)) := by ring
              _ = _ := by rw [hexp_comb]; ring
      _ ≤ C₂ * Real.exp (-βnext⁻¹ * Real.log (1 / βnext) / harperC4 c₁ c₃) := by dsimp [C₂]; gcongr
      _ ≤ max C₁ C₂ * Real.exp (-βnext⁻¹ * Real.log (1 / βnext) / harperC4 c₁ c₃) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- Specialization of the Markov tail bound at `(taoC1, taoC2, taoC3)` with explicit
$e q \beta_{\mathrm{next}}^{10}$ prefactor. -/
theorem harper_tail_bound {θ βnext : ℝ} (hθ_lo : 29 / 50 ≤ θ) (hθ_hi : θ ≤ 3 / 5)
    (hβnext_pos : 0 < βnext) (hβnext_le : βnext ≤ (10 : ℝ) ^ (-7 : ℤ)) :
    let q : ℕ := Nat.floor (θ / βnext)
    (q.factorial : ℝ) * (101 / 100 : ℝ) ^ q / (βnext ^ (-taoC3)) ^ (2 * q) ≤
      Real.exp 1 * (q : ℝ) * βnext ^ 10 *
        Real.exp (-βnext⁻¹ * Real.log (1 / βnext) / harperC4 taoC1 taoC3) := by
  intro q
  have hinv : (10 ^ 7 : ℝ) ≤ 1 / βnext := by
    rw [le_div_iff₀ hβnext_pos]
    have h := mul_le_mul_of_nonneg_left hβnext_le (by norm_num : (0 : ℝ) ≤ 10 ^ 7)
    norm_num at h; linarith
  have hq1 : 1 ≤ q := Nat.le_floor
    (by rw [Nat.cast_one, show θ / βnext = θ * (1 / βnext) by ring]; nlinarith)
  have hq_le : (q : ℝ) ≤ θ / βnext := Nat.floor_le (by positivity)
  have hq_gt : θ / βnext - 1 < (q : ℝ) := by linarith [Nat.lt_floor_add_one (θ / βnext)]
  have hfac := factorial_le_exp_mul_self_mul_div_exp_pow q hq1
  have hV_inv : (1 / (βnext ^ (-taoC3)) ^ (2 * q)) = βnext ^ ((2 * taoC3) * (q : ℝ)) := by
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_mul hβnext_pos.le,
      ← Real.rpow_neg hβnext_pos.le]; congr 1; push_cast; ring
  have hβ_split : βnext ^ ((2 * taoC3) * (q : ℝ)) =
      βnext ^ q * βnext ^ ((2 * taoC3 - 1) * (q : ℝ)) := by
    rw [← Real.rpow_natCast βnext q, ← Real.rpow_add hβnext_pos]; congr 1; ring
  have hpow_le1 : (((q : ℝ) / Real.exp 1) ^ q) * (101 / 100 : ℝ) ^ q * βnext ^ q ≤ 1 := by
    rw [← mul_pow, ← mul_pow]; refine pow_le_one₀ (by positivity) ?_
    have hqb : (q : ℝ) * βnext ≤ 3 / 5 := ((mul_le_mul_of_nonneg_right hq_le
      hβnext_pos.le).trans_eq (div_mul_cancel₀ _ hβnext_pos.ne')).trans hθ_hi
    calc ((q : ℝ) / Real.exp 1) * (101 / 100 : ℝ) * βnext
        = ((q : ℝ) * βnext) * (101 / 100 : ℝ) / Real.exp 1 := by ring
      _ ≤ (3 / 5 : ℝ) * (101 / 100 : ℝ) / 2 := div_le_div₀ (by norm_num)
          (mul_le_mul_of_nonneg_right hqb (by norm_num)) (by norm_num)
          (by linarith [Real.exp_one_gt_d9])
      _ ≤ 1 := by norm_num
  have hq_c3_ge : (harperC4 taoC1 taoC3)⁻¹ / βnext + 10 ≤ (2 * taoC3 - 1) * (q : ℝ) := by
    rw [harperC4_tao_eq, taoC3_def]
    have h1 : (11 : ℝ) ≤ (1 / 1000 : ℝ) / βnext := by
      rw [show (1 / 1000 : ℝ) / βnext = (1 / 1000) * (1 / βnext) by ring]; linarith
    have h2 : (7 / 2 : ℝ)⁻¹ / βnext + (1 / 1000 : ℝ) / βnext ≤ ((1 / 2 : ℝ) * θ) / βnext :=
      (add_div _ _ _).symm.trans_le (div_le_div_of_nonneg_right (by linarith) hβnext_pos.le)
    have h3 : ((1 / 2 : ℝ) * θ) / βnext - 1 / 2 < (1 / 2 : ℝ) * (q : ℝ) := by
      have h := mul_lt_mul_of_pos_left hq_gt (by norm_num : (0 : ℝ) < 1 / 2)
      linarith [show (1 / 2 : ℝ) * (θ / βnext - 1) = ((1 / 2 : ℝ) * θ) / βnext - 1 / 2 by ring]
    linarith
  have hβ_half_le : βnext ^ ((2 * taoC3 - 1) * (q : ℝ)) ≤
      βnext ^ 10 * Real.exp (-βnext⁻¹ * Real.log (1 / βnext) / harperC4 taoC1 taoC3) := by
    refine (Real.rpow_le_rpow_of_exponent_ge hβnext_pos (hβnext_le.trans (by norm_num))
      hq_c3_ge).trans_eq ?_
    rw [Real.rpow_add hβnext_pos, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      mul_comm _ (βnext ^ (10 : ℕ))]; congr 1
    rw [Real.rpow_def_of_pos hβnext_pos, one_div, Real.log_inv]; congr 1; ring
  calc (q.factorial : ℝ) * (101 / 100 : ℝ) ^ q / (βnext ^ (-taoC3)) ^ (2 * q)
      = (q.factorial : ℝ) * (101 / 100 : ℝ) ^ q * βnext ^ ((2 * taoC3) * (q : ℝ)) := by
        rw [div_eq_mul_inv, ← hV_inv, one_div]
    _ ≤ (Real.exp 1 * (q : ℝ) * ((q : ℝ) / Real.exp 1) ^ q) * (101 / 100 : ℝ) ^ q *
          (βnext ^ q * βnext ^ ((2 * taoC3 - 1) * (q : ℝ))) := by rw [hβ_split]; gcongr
    _ = Real.exp 1 * (q : ℝ) * ((((q : ℝ) / Real.exp 1) ^ q) * (101 / 100 : ℝ) ^ q * βnext ^ q) *
          βnext ^ ((2 * taoC3 - 1) * (q : ℝ)) := by ring
    _ ≤ Real.exp 1 * (q : ℝ) * 1 * βnext ^ ((2 * taoC3 - 1) * (q : ℝ)) := by gcongr
    _ ≤ Real.exp 1 * (q : ℝ) * (βnext ^ 10 *
          Real.exp (-βnext⁻¹ * Real.log (1 / βnext) / harperC4 taoC1 taoC3)) := by
        rw [mul_one]; gcongr
    _ = Real.exp 1 * (q : ℝ) * βnext ^ 10 *
          Real.exp (-βnext⁻¹ * Real.log (1 / βnext) / harperC4 taoC1 taoC3) := by ring

/-- Integrability on $[T, 2T]$ of the Harper prime-sum exponential integrand for any $c_1$. -/
theorem harper_integrand_integrableOn_param (c₁ : ℝ) {k_w T : ℝ} (n : ℕ) : IntegrableOn (fun t : ℝ ↦
      Real.exp (2 * k_w * (∑ p ∈ Nat.primesBelow (⌊T ^ harperBeta c₁ T n⌋₊ + 1),
        (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta c₁ T n * Real.log T) : ℝ) : ℂ) +
          (t : ℂ) * Complex.I) * ((Real.log (T ^ harperBeta c₁ T n / (p : ℝ)) /
            Real.log (T ^ harperBeta c₁ T n) : ℝ) : ℂ)).re)) (Set.Icc T (2 * T)) := by
  have hsum_cont : Continuous (fun t : ℝ ↦ ∑ p ∈ Nat.primesBelow (⌊T ^ harperBeta c₁ T n⌋₊ + 1),
        (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta c₁ T n * Real.log T) : ℝ) : ℂ) +
          (t : ℂ) * Complex.I) * ((Real.log (T ^ harperBeta c₁ T n / (p : ℝ)) /
            Real.log (T ^ harperBeta c₁ T n) : ℝ) : ℂ)) := by
    refine continuous_finsetSum _ fun p hp ↦ ?_
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mem_primesBelow.mp hp).2.ne_zero
    have hexp_cont : Continuous (fun t : ℝ ↦
        ((1 / 2 + 1 / (harperBeta c₁ T n * Real.log T) : ℝ) : ℂ) +
          (t : ℂ) * Complex.I) := by fun_prop
    exact (continuous_const.div (hexp_cont.const_cpow (Or.inl hp_ne))
      (fun _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hp_ne))).mul continuous_const
  exact ((Real.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_re.comp hsum_cont))).continuousOn).integrableOn_Icc

/-- Specialization of `harper_integrand_integrableOn_param` at `taoC1`. -/
theorem harper_integrand_integrableOn {k_w T : ℝ} (n : ℕ) : IntegrableOn (fun t : ℝ ↦
      Real.exp (2 * k_w * (∑ p ∈ Nat.primesBelow (⌊T ^ harperBeta taoC1 T n⌋₊ + 1),
        (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta taoC1 T n * Real.log T) : ℝ) : ℂ) +
          (t : ℂ) * Complex.I) * ((Real.log (T ^ harperBeta taoC1 T n / (p : ℝ)) /
            Real.log (T ^ harperBeta taoC1 T n) : ℝ) : ℂ)).re)) (Set.Icc T (2 * T)) :=
  harper_integrand_integrableOn_param taoC1 n

/-- Elementary ceiling bound $\lceil T^\theta \rceil \le 2 T^\theta$ for $T > 1$ and
$\theta \ge 0$. -/
theorem harper_ceil_rpow_le {T θ : ℝ} (hT_gt1 : 1 < T) (hθ : 0 ≤ θ) :
    (Nat.ceil (T ^ θ) : ℝ) ≤ 2 * T ^ θ := by
  have h1 : 1 ≤ T ^ θ := Real.one_le_rpow hT_gt1.le hθ
  have hc := Nat.ceil_lt_add_one (Real.rpow_nonneg (zero_lt_one.trans hT_gt1).le θ); linarith

end Papers.arxiv_2407_20023
