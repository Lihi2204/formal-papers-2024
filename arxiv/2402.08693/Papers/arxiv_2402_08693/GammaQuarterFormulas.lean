module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cetin Hakimoglu, "Accelerating the
   Hypergeometric Function with the Beta Integral to Derive New Infinite Series for $\pi$ and
   Values of the Gamma Function", arXiv:2402.08693, https://arxiv.org/abs/2402.08693v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08693.HigherOrderAcceleration

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Gauss
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Hypergeometric
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Lemniscate

/-!
# Accelerated Series for $\Gamma(1/4)$ and $\Gamma(3/4)$

This module formalizes the final part of Section 5 of `main.tex`
(equations (5.11)–(5.14)): quadratic hypergeometric evaluations at $z = -1/8$ and $z = 1/9$ in
terms of $\Gamma(1/4)$ and $\Gamma(3/4)$, their pairwise-accelerated infinite series via
equation (5.6), and a counterexample and repaired identity for equation (5.14).

## Main declarations

- `hypergeometric_quarter_three_quarters_ninth`: quadratic hypergeometric evaluation (5.12),
  ${}_2 F_1(1/4, 3/4; 1; 1/9) = \frac{\sqrt{3\pi} [\Gamma(1/4)]^2}{4\pi^2}$.
- `hypergeometric_quarter_quarter_neg_eighth`: quadratic hypergeometric evaluation (5.11),
  ${}_2 F_1(1/4, 1/4; 1; -1/8) = \frac{\sqrt{\pi}}{2^{1/4} [\Gamma(3/4)]^2}$.
- `gamma_one_fourth_sq_series_ninth`: accelerated series (5.13) for
  $\frac{36\sqrt{3} [\Gamma(1/4)]^2}{\pi^{3/2}}$.
- `eq_5_14_counterexample` and `gamma_one_fourth_sq_series_eighth_repaired`: source erratum in
  equation (5.14) and its repaired series for $\frac{128\pi^{1/2}}{2^{1/4}[\Gamma(3/4)]^2}$.

## Source correspondence

- `main.tex` (`arXiv:2402.08693`, CC BY 4.0): Section 5,
  equations (5.11)–(5.14).

## Formalization Notes

- Equation (5.14) prints the linear coefficient $448 n$ instead of $496 n$ in the numerator
  $448 n^2 + 496 n + 127$.
-/

public section

namespace Papers.arxiv_2402_08693

open Filter MeasureTheory Set
open scoped Topology Nat

/-! ### Pochhammer and Binomial Series Helpers -/

private lemma ascPochhammer_eval_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_nonneg ih (by positivity)

private lemma ascPochhammer_quarter_mul_three_quarters_mul_four_pow (k : ℕ) :
    (ascPochhammer ℝ k).eval (1 / 4 : ℝ) * (ascPochhammer ℝ k).eval (3 / 4 : ℝ) *
        (4 : ℝ) ^ k =
      (ascPochhammer ℝ (2 * k)).eval (1 / 2 : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, pow_succ, h2k,
      ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    push_cast
    calc
      (ascPochhammer ℝ k).eval (1 / 4) * (1 / 4 + (k : ℝ)) *
          ((ascPochhammer ℝ k).eval (3 / 4) * (3 / 4 + (k : ℝ))) * ((4 : ℝ) ^ k * 4)
        = ((ascPochhammer ℝ k).eval (1 / 4) * (ascPochhammer ℝ k).eval (3 / 4) * (4 : ℝ) ^ k) *
            ((1 / 2 + 2 * (k : ℝ)) * (1 / 2 + (2 * (k : ℝ) + 1))) := by ring
      _ = (ascPochhammer ℝ (2 * k)).eval (1 / 2) *
            ((1 / 2 + 2 * (k : ℝ)) * (1 / 2 + (2 * (k : ℝ) + 1))) := by rw [ih]
      _ = (ascPochhammer ℝ (2 * k)).eval (1 / 2) * (1 / 2 + 2 * (k : ℝ)) *
            (1 / 2 + (2 * (k : ℝ) + 1)) := by ring

private lemma ascPochhammer_half_mul_four_pow' (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 / 2 : ℝ) * (4 : ℝ) ^ n =
      (Nat.centralBinom n : ℝ) * (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcb := Nat.succ_mul_centralBinom_succ n
    have hcb_real : ((n + 1 : ℕ) : ℝ) * (Nat.centralBinom (n + 1) : ℝ) =
        2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
      exact_mod_cast hcb
    push_cast at hcb_real
    rw [ascPochhammer_succ_eval, pow_succ, Nat.factorial_succ]
    push_cast
    calc
      (ascPochhammer ℝ n).eval (1 / 2) * (1 / 2 + (n : ℝ)) * ((4 : ℝ) ^ n * 4)
        = ((ascPochhammer ℝ n).eval (1 / 2) * (4 : ℝ) ^ n) * (2 * (2 * (n : ℝ) + 1)) := by ring
      _ = (Nat.centralBinom n : ℝ) * (n ! : ℝ) * (2 * (2 * (n : ℝ) + 1)) := by rw [ih]
      _ = (2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ)) * (n ! : ℝ) := by ring
      _ = (((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ)) * (n ! : ℝ) := by rw [← hcb_real]
      _ = (Nat.centralBinom (n + 1) : ℝ) * (((n : ℝ) + 1) * (n ! : ℝ)) := by ring

private lemma ring_choose_add_sub_one_eq_ascPochhammer (a : ℝ) (m : ℕ) :
    Ring.choose (a + (m : ℝ) - 1) m = (ascPochhammer ℝ m).eval a / (m ! : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : a + ((m + 1 : ℕ) : ℝ) - 1 = (a + (m : ℝ) - 1) + 1 := by push_cast; ring
    rw [h1, Ring.choose_succ_succ, ih, ascPochhammer_succ_eval, Nat.factorial_succ]
    have hrec : Ring.choose (a + (m : ℝ) - 1) (m + 1) =
        Ring.choose (a + (m : ℝ) - 1) m * ((a - 1) / ((m : ℝ) + 1)) := by
      have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
      have hsm := Ring.choose_smul_choose (a + (m : ℝ) - 1) (Nat.le_succ m)
      have hsub : m + 1 - m = 1 := by omega
      rw [hsub, Ring.choose_one_right, nsmul_eq_mul, Nat.choose_succ_self_right,
        Nat.cast_add, Nat.cast_one, Nat.succ_eq_add_one] at hsm
      have hdiff : a + (m : ℝ) - 1 - (m : ℝ) = a - 1 := by ring
      rw [hdiff] at hsm
      rw [← mul_div_assoc, eq_div_iff hm1, mul_comm]
      exact hsm
    rw [hrec, ih]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    push_cast
    field_simp [hm1, hfac]
    ring

private lemma hasSum_inv_one_sub_rpow_series (a : ℝ) {u : ℝ} (hu : |u| < 1) :
    HasSum (fun m : ℕ ↦ ((ascPochhammer ℝ m).eval a / (m ! : ℝ)) * u ^ m)
      (1 / (1 - u) ^ a) := by
  have hps := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a).hasSum (y := u)
    (by simp [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_one, hu])
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, one_div, smul_eq_mul, zero_add,
    ring_choose_add_sub_one_eq_ascPochhammer] using hps

private lemma neg_natCast_ascPochhammer_div_factorial {n k : ℕ} (hk : k ≤ n) :
    (ascPochhammer ℝ k).eval (-(n : ℝ)) / (n ! : ℝ) =
      (-1 : ℝ) ^ k / ((n - k)! : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    rw [ascPochhammer_succ_eval]
    have hrec := ih hk'
    have hfac_sub : ((n - (k + 1))! : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnk_ne : ((n - (k + 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hsub_fac : ((n - k)! : ℝ) = ((n - (k + 1) + 1 : ℕ) : ℝ) * ((n - (k + 1))! : ℝ) := by
      rw [hsub, Nat.factorial_succ]
      push_cast
      ring
    have hnk_cast : -(n : ℝ) + (k : ℝ) = -(((n - (k + 1) + 1 : ℕ) : ℝ)) := by
      have : n = k + (n - (k + 1) + 1) := by omega
      have hcast : (n : ℝ) = (k : ℝ) + ((n - (k + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    rw [mul_div_right_comm, hrec, hsub_fac, hnk_cast, pow_succ]
    field_simp [hfac_sub, hnk_ne]

private lemma ascPochhammer_half_sub_nat_eq (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 / 2 - (n : ℝ)) =
      (-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval (1 / 2 : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : 1 / 2 - ((n + 1 : ℕ) : ℝ) + (1 : ℕ) = 1 / 2 - (n : ℝ) := by push_cast; ring
    have hadd : (ascPochhammer ℝ (n + 1)).eval (1 / 2 - ((n + 1 : ℕ) : ℝ)) =
        (ascPochhammer ℝ 1).eval (1 / 2 - ((n + 1 : ℕ) : ℝ)) *
          (ascPochhammer ℝ n).eval (1 / 2 - ((n + 1 : ℕ) : ℝ) + (1 : ℕ)) := by
      rw [Nat.add_comm n 1, ascPochhammer_eval_add_nat]
    have hev1 : (ascPochhammer ℝ 1).eval (1 / 2 - ((n + 1 : ℕ) : ℝ)) =
        1 / 2 - ((n + 1 : ℕ) : ℝ) := by simp
    conv_lhs => rw [hadd, hev1, h2, ih]
    rw [ascPochhammer_succ_eval, pow_succ]
    push_cast
    ring

private lemma chu_vandermonde_half_coeff (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      ((ascPochhammer ℝ k).eval (1 / 4 : ℝ) * (ascPochhammer ℝ k).eval (3 / 4 : ℝ) /
        ((k ! : ℝ) ^ 2)) * (4 : ℝ) ^ k *
      ((-1 : ℝ) ^ (n - k) * ((ascPochhammer ℝ (n - k)).eval (2 * (k : ℝ) + 1 / 2) /
        ((n - k)! : ℝ))) =
    ((ascPochhammer ℝ n).eval (1 / 2 : ℝ) / (n ! : ℝ)) ^ 2 := by
  have hcv := ordinaryHypergeometric_neg_natCast_one n (n + 1 / 2 : ℝ) (c := (1 : ℝ))
    (fun k _ ↦ by positivity)
  rw [ordinaryHypergeometric_eq_tsum] at hcv
  simp only [smul_eq_mul] at hcv
  have hsum_finite :
      ∑' k : ℕ, ((k ! : ℝ)⁻¹ * (ascPochhammer ℝ k).eval (-(n : ℝ)) *
        (ascPochhammer ℝ k).eval (n + 1 / 2 : ℝ) *
        ((ascPochhammer ℝ k).eval (1 : ℝ))⁻¹) * (1 : ℝ) ^ k =
      ∑ k ∈ Finset.range (n + 1),
        ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval (n + 1 / 2 : ℝ)) /
          ((k ! : ℝ) ^ 2) := by
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [ascPochhammer_eval_one_eq_factorial, one_pow, mul_one, sq, div_eq_mul_inv]
      ring
    · intro k hk
      rw [Finset.mem_range, not_lt] at hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      have hzero : (ascPochhammer ℝ (n + 1 + m)).eval (-(n : ℝ)) = 0 := by
        rw [ascPochhammer_eval_eq_prod_range]
        refine Finset.prod_eq_zero (Finset.mem_range.mpr (show n < n + 1 + m by omega)) ?_
        simp
      simp [hzero]
  rw [hsum_finite] at hcv
  have hrhs_cv :
      (ascPochhammer ℝ n).eval (1 - ((n : ℝ) + 1 / 2)) / (ascPochhammer ℝ n).eval (1 : ℝ) =
      (-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval (1 / 2 : ℝ) / (n ! : ℝ) := by
    have hsub : 1 - ((n : ℝ) + 1 / 2) = 1 / 2 - (n : ℝ) := by ring
    rw [hsub, ascPochhammer_half_sub_nat_eq, ascPochhammer_eval_one_eq_factorial]
  rw [hrhs_cv] at hcv
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ((ascPochhammer ℝ k).eval (1 / 4 : ℝ) * (ascPochhammer ℝ k).eval (3 / 4 : ℝ) /
        ((k ! : ℝ) ^ 2)) * (4 : ℝ) ^ k *
      ((-1 : ℝ) ^ (n - k) * ((ascPochhammer ℝ (n - k)).eval (2 * (k : ℝ) + 1 / 2) /
        ((n - k)! : ℝ))) =
      ((-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval (1 / 2 : ℝ) / (n ! : ℝ)) *
        (((ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval (n + 1 / 2 : ℝ)) /
          ((k ! : ℝ) ^ 2)) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpoch1 :
        (ascPochhammer ℝ k).eval (1 / 4 : ℝ) * (ascPochhammer ℝ k).eval (3 / 4 : ℝ) *
          (4 : ℝ) ^ k * (ascPochhammer ℝ (n - k)).eval (2 * (k : ℝ) + 1 / 2) =
        (ascPochhammer ℝ n).eval (1 / 2 : ℝ) * (ascPochhammer ℝ k).eval (n + 1 / 2 : ℝ) := by
      rw [ascPochhammer_quarter_mul_three_quarters_mul_four_pow]
      have h2k_eq : 2 * (k : ℝ) + 1 / 2 = 1 / 2 + ((2 * k : ℕ) : ℝ) := by push_cast; ring
      rw [h2k_eq, ← ascPochhammer_eval_add_nat]
      have hidx : 2 * k + (n - k) = n + k := by omega
      rw [hidx, ascPochhammer_eval_add_nat]
      have hn_eq : 1 / 2 + (n : ℝ) = (n : ℝ) + 1 / 2 := by ring
      rw [hn_eq]
    have hsign : (-1 : ℝ) ^ (n - k) / ((n - k)! : ℝ) =
        (-1 : ℝ) ^ n * ((ascPochhammer ℝ k).eval (-(n : ℝ)) / (n ! : ℝ)) := by
      rw [neg_natCast_ascPochhammer_div_factorial hkn, mul_div_assoc', ← pow_add]
      have hparity : (-1 : ℝ) ^ (n + k) = (-1 : ℝ) ^ (n - k) := by
        have hnk2 : n + k = (n - k) + 2 * k := by omega
        rw [hnk2, pow_add, pow_mul]
        norm_num
      rw [hparity]
    have hk_fac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnk_fac : ((n - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hn_fac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    calc
      ((ascPochhammer ℝ k).eval (1 / 4 : ℝ) * (ascPochhammer ℝ k).eval (3 / 4 : ℝ) /
          ((k ! : ℝ) ^ 2)) * (4 : ℝ) ^ k *
        ((-1 : ℝ) ^ (n - k) * ((ascPochhammer ℝ (n - k)).eval (2 * (k : ℝ) + 1 / 2) /
          ((n - k)! : ℝ)))
        = (((ascPochhammer ℝ k).eval (1 / 4 : ℝ) * (ascPochhammer ℝ k).eval (3 / 4 : ℝ) *
            (4 : ℝ) ^ k * (ascPochhammer ℝ (n - k)).eval (2 * (k : ℝ) + 1 / 2)) *
            ((-1 : ℝ) ^ (n - k) / ((n - k)! : ℝ))) / ((k ! : ℝ) ^ 2) := by
          field_simp [hk_fac, hnk_fac]
      _ = (((ascPochhammer ℝ n).eval (1 / 2 : ℝ) * (ascPochhammer ℝ k).eval (n + 1 / 2 : ℝ)) *
            ((-1 : ℝ) ^ n * ((ascPochhammer ℝ k).eval (-(n : ℝ)) / (n ! : ℝ)))) /
            ((k ! : ℝ) ^ 2) := by
          rw [hpoch1, hsign]
      _ = ((-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval (1 / 2 : ℝ) / (n ! : ℝ)) *
            (((ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval (n + 1 / 2 : ℝ)) /
              ((k ! : ℝ) ^ 2)) := by
          field_simp [hk_fac, hn_fac]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hcv]
  have hneg1 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hmul : ((-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval (1 / 2 : ℝ) / (n ! : ℝ)) *
      ((-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval (1 / 2 : ℝ) / (n ! : ℝ)) =
      ((ascPochhammer ℝ n).eval (1 / 2 : ℝ) / (n ! : ℝ)) ^ 2 := by
    calc
      ((-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval (1 / 2 : ℝ) / (n ! : ℝ)) *
          ((-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval (1 / 2 : ℝ) / (n ! : ℝ))
        = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
            ((ascPochhammer ℝ n).eval (1 / 2 : ℝ) / (n ! : ℝ)) ^ 2 := by ring
      _ = ((ascPochhammer ℝ n).eval (1 / 2 : ℝ) / (n ! : ℝ)) ^ 2 := by rw [hneg1, one_mul]
  exact hmul

private lemma quad_transform_quarter_three_quarters {x : ℝ} (hx : |x| < 1 / 8) :
    ₂F₁ (1 / 4 : ℝ) (3 / 4) 1 (4 * x / (1 + x) ^ 2) =
      (1 + x) ^ (1 / 2 : ℝ) * ₂F₁ (1 / 2 : ℝ) (1 / 2) 1 x := by
  have hx1 : |x| < 1 := by linarith
  have h1px_pos : 0 < 1 + x := by linarith [(abs_lt.mp hx1).1]
  have h1mx_pos : 0 < 1 - |x| := by linarith
  have hratio : 4 * |x| / (1 - |x|) ^ 2 < 1 := by
    rw [div_lt_one (sq_pos_of_pos h1mx_pos)]
    nlinarith [abs_nonneg x]
  let c : ℕ → ℝ := fun k ↦
    ((ascPochhammer ℝ k).eval (1 / 4 : ℝ) * (ascPochhammer ℝ k).eval (3 / 4 : ℝ) /
      ((k ! : ℝ) ^ 2)) * (4 : ℝ) ^ k
  let b : ℕ → ℕ → ℝ := fun k m ↦
    ((ascPochhammer ℝ m).eval (2 * (k : ℝ) + 1 / 2) / (m ! : ℝ)) * (-x) ^ m
  let B : ℕ → ℕ → ℝ := fun k m ↦
    ((ascPochhammer ℝ m).eval (2 * (k : ℝ) + 1 / 2) / (m ! : ℝ)) * |x| ^ m
  have hc_nonneg : ∀ k : ℕ, 0 ≤ c k := fun k ↦ by
    have h1 := ascPochhammer_eval_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) k
    have h2 := ascPochhammer_eval_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) k
    positivity
  have hB_nonneg : ∀ k m : ℕ, 0 ≤ B k m := fun k m ↦ by
    have h1 := ascPochhammer_eval_nonneg (by positivity : 0 ≤ 2 * (k : ℝ) + 1 / 2) m
    positivity
  have hB_sum : ∀ k : ℕ, HasSum (B k) (1 / (1 - |x|) ^ (2 * (k : ℝ) + 1 / 2)) :=
    fun k ↦ hasSum_inv_one_sub_rpow_series (2 * (k : ℝ) + 1 / 2) (u := |x|) (by simpa using hx1)
  have hb_sum : ∀ k : ℕ, HasSum (b k) (1 / (1 + x) ^ (2 * (k : ℝ) + 1 / 2)) := by
    intro k
    have h := hasSum_inv_one_sub_rpow_series (2 * (k : ℝ) + 1 / 2) (u := -x) (by simpa)
    simpa [b, sub_neg_eq_add] using h
  have houter_bound :
      Summable (fun k : ℕ ↦ c k * |x| ^ k * (1 / (1 - |x|) ^ (2 * (k : ℝ) + 1 / 2))) := by
    have hgeom : Summable (fun k : ℕ ↦ (1 - |x|) ^ (-(1 / 2 : ℝ)) *
        (4 * |x| / (1 - |x|) ^ 2) ^ k) :=
      (summable_geometric_of_lt_one (by positivity) hratio).mul_left _
    refine Summable.of_nonneg_of_le
      (fun k ↦ by positivity [hc_nonneg k]) (fun k ↦ ?_) hgeom
    have hck_le : c k ≤ (4 : ℝ) ^ k := by
      have h1 := ascPochhammer_ratio_nonneg_le_one (by norm_num : (0 : ℝ) < 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1) k
      have h2 := ascPochhammer_ratio_nonneg_le_one (by norm_num : (0 : ℝ) < 3 / 4)
        (by norm_num : (3 / 4 : ℝ) < 1) k
      simp only [ascPochhammer_eval_one_eq_factorial] at h1 h2
      have hsq : ((k ! : ℝ) ^ 2) = (k ! : ℝ) * (k ! : ℝ) := sq _
      have hrew : (ascPochhammer ℝ k).eval (1 / 4 : ℝ) * (ascPochhammer ℝ k).eval (3 / 4 : ℝ) /
          ((k ! : ℝ) ^ 2) =
          ((ascPochhammer ℝ k).eval (1 / 4 : ℝ) / (k ! : ℝ)) *
            ((ascPochhammer ℝ k).eval (3 / 4 : ℝ) / (k ! : ℝ)) := by
        rw [hsq, div_mul_div_comm]
      dsimp only [c]
      rw [hrew]
      have hprod_le : ((ascPochhammer ℝ k).eval (1 / 4 : ℝ) / (k ! : ℝ)) *
          ((ascPochhammer ℝ k).eval (3 / 4 : ℝ) / (k ! : ℝ)) ≤ 1 := by
        nlinarith [h1.1, h1.2, h2.1, h2.2]
      exact mul_le_of_le_one_left (by positivity) hprod_le
    have hrpow : 1 / (1 - |x|) ^ (2 * (k : ℝ) + 1 / 2) =
        (1 - |x|) ^ (-(1 / 2 : ℝ)) * ((1 - |x|) ^ 2)⁻¹ ^ k := by
      rw [one_div, ← Real.rpow_neg h1mx_pos.le,
        show -(2 * (k : ℝ) + 1 / 2) = -(1 / 2 : ℝ) + (-2 : ℝ) * (k : ℝ) by ring,
        Real.rpow_add h1mx_pos, Real.rpow_mul h1mx_pos.le, Real.rpow_natCast]
      congr 2
      have h2 : (-2 : ℝ) = -((2 : ℕ) : ℝ) := by norm_num
      rw [h2, Real.rpow_neg h1mx_pos.le, Real.rpow_natCast]
    rw [hrpow]
    calc
      c k * |x| ^ k * ((1 - |x|) ^ (-(1 / 2 : ℝ)) * ((1 - |x|) ^ 2)⁻¹ ^ k)
        ≤ (4 : ℝ) ^ k * |x| ^ k * ((1 - |x|) ^ (-(1 / 2 : ℝ)) * ((1 - |x|) ^ 2)⁻¹ ^ k) := by
          gcongr
      _ = (1 - |x|) ^ (-(1 / 2 : ℝ)) * (4 * |x| / (1 - |x|) ^ 2) ^ k := by
          calc
            (4 : ℝ) ^ k * |x| ^ k * ((1 - |x|) ^ (-(1 / 2 : ℝ)) * ((1 - |x|) ^ 2)⁻¹ ^ k)
              = (1 - |x|) ^ (-(1 / 2 : ℝ)) *
                  ((4 : ℝ) ^ k * |x| ^ k * ((1 - |x|) ^ 2)⁻¹ ^ k) := by ring
            _ = (1 - |x|) ^ (-(1 / 2 : ℝ)) * (4 * |x| / (1 - |x|) ^ 2) ^ k := by
                simp only [mul_pow, div_eq_mul_inv, inv_pow]
  let g : ℕ × ℕ → ℝ := fun p ↦ c p.1 * x ^ p.1 * b p.1 p.2
  let G : ℕ × ℕ → ℝ := fun p ↦ c p.1 * |x| ^ p.1 * B p.1 p.2
  have hnorm_g : ∀ p : ℕ × ℕ, ‖g p‖ = G p := by
    intro ⟨k, m⟩
    have hpoch := ascPochhammer_eval_nonneg (by positivity : 0 ≤ 2 * (k : ℝ) + 1 / 2) m
    have hdiv : 0 ≤ (ascPochhammer ℝ m).eval (2 * (k : ℝ) + 1 / 2) / (m ! : ℝ) := by
      positivity
    simp only [g, G, b, B, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg,
      abs_of_nonneg (hc_nonneg k), abs_of_nonneg hdiv]
  have hG_sum : Summable G := by
    rw [summable_prod_of_nonneg fun p ↦ by rw [← hnorm_g p]; exact norm_nonneg _]
    refine ⟨fun k ↦ (hB_sum k).summable.mul_left (c k * |x| ^ k), ?_⟩
    simpa only [G, tsum_mul_left, fun k ↦ (hB_sum k).tsum_eq] using houter_bound
  have hg_sum : Summable g :=
    Summable.of_norm_bounded (g := G) hG_sum fun p ↦ (hnorm_g p).le
  have hrow : ∑' p : ℕ × ℕ, g p =
      (1 + x) ^ (-(1 / 2 : ℝ)) * ₂F₁ (1 / 4 : ℝ) (3 / 4) 1 (4 * x / (1 + x) ^ 2) := by
    rw [hg_sum.tsum_prod]
    have hrow_k : ∀ k : ℕ, (∑' m : ℕ, g (k, m)) =
        (1 + x) ^ (-(1 / 2 : ℝ)) *
          (ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 4) 1 k *
            (4 * x / (1 + x) ^ 2) ^ k) := by
      intro k
      simp only [g, tsum_mul_left, (hb_sum k).tsum_eq]
      have hrpow : 1 / (1 + x) ^ (2 * (k : ℝ) + 1 / 2) =
          (1 + x) ^ (-(1 / 2 : ℝ)) * ((1 + x) ^ 2)⁻¹ ^ k := by
        rw [one_div, ← Real.rpow_neg h1px_pos.le,
          show -(2 * (k : ℝ) + 1 / 2) = -(1 / 2 : ℝ) + (-2 : ℝ) * (k : ℝ) by ring,
          Real.rpow_add h1px_pos, Real.rpow_mul h1px_pos.le, Real.rpow_natCast]
        congr 2
        have h2 : (-2 : ℝ) = -((2 : ℕ) : ℝ) := by norm_num
        rw [h2, Real.rpow_neg h1px_pos.le, Real.rpow_natCast]
      rw [hrpow]
      simp only [c, ordinaryHypergeometricCoefficient, ascPochhammer_eval_one_eq_factorial,
        mul_pow, ← inv_pow, div_eq_mul_inv]
      ring
    simp_rw [hrow_k]
    rw [tsum_mul_left, ordinaryHypergeometric_eq_tsum]
    simp only [ordinaryHypergeometricCoefficient, smul_eq_mul]
  have hdiag : ∑' p : ℕ × ℕ, g p = ₂F₁ (1 / 2 : ℝ) (1 / 2) 1 x := by
    let e : (Σ n : ℕ, {p : ℕ × ℕ // p.1 + p.2 = n}) ≃ ℕ × ℕ :=
      Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ ↦ p.1 + p.2)
    have hsum_e : Summable (g ∘ e) := e.summable_iff.mpr hg_sum
    rw [← e.tsum_eq g]
    change ∑' q, (g ∘ e) q = _
    rw [hsum_e.tsum_sigma, ordinaryHypergeometric_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    let eqv : {p : ℕ × ℕ // p.1 + p.2 = n} ≃ Finset.antidiagonal n :=
      { toFun := fun p ↦ ⟨p.1, Finset.mem_antidiagonal.mpr p.2⟩
        invFun := fun q ↦ ⟨q.1, Finset.mem_antidiagonal.mp q.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hfin : (∑' p : {p : ℕ × ℕ // p.1 + p.2 = n}, (g ∘ e) ⟨n, p⟩) =
        ∑ p ∈ Finset.antidiagonal n, g p := by
      change ∑' p : {p : ℕ × ℕ // p.1 + p.2 = n},
        (fun q : Finset.antidiagonal n ↦ g q.1) (eqv p) = _
      rw [Equiv.tsum_eq eqv (fun q : Finset.antidiagonal n ↦ g q.1), tsum_fintype]
      exact Finset.sum_coe_sort (Finset.antidiagonal n) g
    rw [hfin, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k m ↦ g (k, m)) n]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        g (k, n - k) =
          (((ascPochhammer ℝ k).eval (1 / 4 : ℝ) * (ascPochhammer ℝ k).eval (3 / 4 : ℝ) /
            ((k ! : ℝ) ^ 2)) * (4 : ℝ) ^ k *
          ((-1 : ℝ) ^ (n - k) * ((ascPochhammer ℝ (n - k)).eval (2 * (k : ℝ) + 1 / 2) /
            ((n - k)! : ℝ)))) * x ^ n := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow : x ^ k * (-x) ^ (n - k) = (-1 : ℝ) ^ (n - k) * x ^ n := by
        rw [neg_eq_neg_one_mul, mul_pow, ← mul_assoc, mul_comm (x ^ k), mul_assoc, ← pow_add,
          Nat.add_sub_of_le hkn]
      simp only [g, b]
      calc
        c k * x ^ k * (((ascPochhammer ℝ (n - k)).eval (2 * (k : ℝ) + 1 / 2) /
            ((n - k)! : ℝ)) * (-x) ^ (n - k))
          = c k * ((ascPochhammer ℝ (n - k)).eval (2 * (k : ℝ) + 1 / 2) / ((n - k)! : ℝ)) *
              (x ^ k * (-x) ^ (n - k)) := by ring
        _ = c k * ((ascPochhammer ℝ (n - k)).eval (2 * (k : ℝ) + 1 / 2) / ((n - k)! : ℝ)) *
              ((-1 : ℝ) ^ (n - k) * x ^ n) := by rw [hpow]
        _ = (c k * ((-1 : ℝ) ^ (n - k) *
              ((ascPochhammer ℝ (n - k)).eval (2 * (k : ℝ) + 1 / 2) / ((n - k)! : ℝ)))) *
              x ^ n := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, chu_vandermonde_half_coeff]
    simp only [ascPochhammer_eval_one_eq_factorial, div_pow, smul_eq_mul]
    ring
  rw [hrow] at hdiag
  have hmul := congrArg (fun t ↦ (1 + x) ^ (1 / 2 : ℝ) * t) hdiag
  rw [← mul_assoc, ← Real.rpow_add h1px_pos, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
  exact hmul

/-! ### Quadratic Hypergeometric Evaluations (Equations 5.11 and 5.12) -/

/-- Equation (5.12): evaluation of ${}_2 F_1(1/4, 3/4; 1; 1/9)$ in terms of $\Gamma(1/4)^2$. -/
theorem hypergeometric_quarter_three_quarters_ninth :
    ₂F₁ (1 / 4 : ℝ) (3 / 4) 1 (1 / 9) =
      Real.sqrt (3 * Real.pi) * Real.Gamma (1 / 4) ^ 2 / (4 * Real.pi ^ 2) := by
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let k₀ : ℝ := 3 - 2 * Real.sqrt 2
  let x₀ : ℝ := k₀ ^ 2
  have hk₀_pos : 0 < k₀ := by
    dsimp [k₀]
    nlinarith
  have hk₀_lt : k₀ < 1 := by
    dsimp [k₀]
    nlinarith
  have hx₀_pos : 0 < x₀ := sq_pos_of_pos hk₀_pos
  have hx₀_lt : x₀ < 1 / 8 := by
    have h1 : (135 : ℝ) / 8 < 12 * Real.sqrt 2 := by nlinarith
    dsimp [x₀, k₀]
    nlinarith
  have hx₀_abs : |x₀| < 1 / 8 := by rwa [abs_of_pos hx₀_pos]
  have harg : 4 * x₀ / (1 + x₀) ^ 2 = 1 / 9 := by
    have hden : 1 + x₀ ≠ 0 := by linarith
    dsimp [x₀, k₀]
    field_simp [hden]
    nlinarith
  have hquad := quad_transform_quarter_three_quarters hx₀_abs
  rw [harg] at hquad
  have hleg1 := TauCeti.Real.legendreK_eq_ordinaryHypergeometric (k := k₀) (by nlinarith)
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have h2f1_half : ₂F₁ (1 / 2 : ℝ) (1 / 2) 1 x₀ =
      (2 / Real.pi) * TauCeti.Real.legendreK k₀ := by
    dsimp [x₀]
    rw [hleg1]
    field_simp [hpi_ne]
  have hsqrt_k₀ : Real.sqrt k₀ = Real.sqrt 2 - 1 := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ Real.sqrt 2 - 1)]
    congr 1
    dsimp [k₀]
    nlinarith
  have hlanden_arg : 2 * Real.sqrt k₀ / (1 + k₀) = 1 / Real.sqrt 2 := by
    rw [hsqrt_k₀]
    have h42 : 4 - 2 * Real.sqrt 2 ≠ 0 := by nlinarith
    have h1k : 1 + k₀ = 4 - 2 * Real.sqrt 2 := by dsimp [k₀]; ring
    rw [h1k]
    field_simp [h42, hsqrt2_pos.ne']
    nlinarith
  have hlanden := TauCeti.Real.legendreK_two_mul_sqrt_div_one_add hk₀_pos.le hk₀_lt
  rw [hlanden_arg, TauCeti.Real.legendreK_one_div_sqrt_two] at hlanden
  have h1pk₀ : 0 < 1 + k₀ := by linarith
  have hleg_k₀ : TauCeti.Real.legendreK k₀ =
      Real.Gamma (1 / 4) ^ 2 / (4 * Real.sqrt Real.pi * (1 + k₀)) := by
    rw [eq_div_iff (by positivity)]
    calc
      TauCeti.Real.legendreK k₀ * (4 * Real.sqrt Real.pi * (1 + k₀))
        = (1 + k₀) * TauCeti.Real.legendreK k₀ * (4 * Real.sqrt Real.pi) := by ring
      _ = (Real.Gamma (1 / 4) ^ 2 / (4 * Real.sqrt Real.pi)) * (4 * Real.sqrt Real.pi) := by
          rw [← hlanden]
      _ = Real.Gamma (1 / 4) ^ 2 := by
          field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  have hsqrt_1px₀ : Real.sqrt (1 + x₀) = Real.sqrt 3 * (2 - Real.sqrt 2) := by
    rw [← Real.sqrt_sq (by nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)] :
      0 ≤ Real.sqrt 3 * (2 - Real.sqrt 2))]
    congr 1
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    dsimp [x₀, k₀]
    nlinarith
  have h1px₀_rpow : (1 + x₀) ^ (1 / 2 : ℝ) = Real.sqrt 3 * (2 - Real.sqrt 2) := by
    rw [← Real.sqrt_eq_rpow, hsqrt_1px₀]
  rw [hquad, h1px₀_rpow, h2f1_half, hleg_k₀, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  have h2m2 : 2 - Real.sqrt 2 ≠ 0 := by nlinarith
  have hsqrt_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsq_pi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have h1k₀_eq : 1 + k₀ = 2 * (2 - Real.sqrt 2) := by dsimp [k₀]; ring
  rw [h1k₀_eq]
  field_simp [hpi_ne, h2m2, hsqrt_pi]
  nlinarith

/-- Equation (5.11): evaluation of ${}_2 F_1(1/4, 1/4; 1; -1/8)$ in terms of $\Gamma(3/4)^{-2}$,
deduced from equation (5.12) via Euler's integral transformation $t \mapsto 1 - t$ and Euler's
reflection formula for $\Gamma(1/4)\Gamma(3/4)$. -/
theorem hypergeometric_quarter_quarter_neg_eighth :
    ₂F₁ (1 / 4 : ℝ) (1 / 4) 1 (-(1 / 8)) =
      Real.sqrt Real.pi / ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.Gamma (3 / 4) ^ 2) := by
  have he1 := Real.ordinaryHypergeometric_eq_euler_integral (1 / 4 : ℝ)
    (a := 1 / 4) (c := 1) (x := -(1 / 8)) (by norm_num) (by norm_num) (by norm_num)
  have he2 := Real.ordinaryHypergeometric_eq_euler_integral (1 / 4 : ℝ)
    (a := 3 / 4) (c := 1) (x := 1 / 9) (by norm_num) (by norm_num) (by norm_num)
  rw [ordinaryHypergeometric_symm] at he2
  have h1m34 : (1 : ℝ) - 3 / 4 = 1 / 4 := by norm_num
  have h1m14 : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
  rw [h1m34] at he2
  rw [h1m14] at he1
  have hint_sub :
      (∫ t : ℝ in (0 : ℝ)..1, t ^ ((1 / 4 : ℝ) - 1) * (1 - t) ^ ((3 / 4 : ℝ) - 1) *
        (1 - -(1 / 8 : ℝ) * t) ^ (-(1 / 4 : ℝ))) =
      (8 / 9 : ℝ) ^ (1 / 4 : ℝ) *
        ∫ t : ℝ in (0 : ℝ)..1, t ^ ((3 / 4 : ℝ) - 1) * (1 - t) ^ ((1 / 4 : ℝ) - 1) *
          (1 - (1 / 9 : ℝ) * t) ^ (-(1 / 4 : ℝ)) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (f := fun u : ℝ ↦ u ^ ((1 / 4 : ℝ) - 1) * (1 - u) ^ ((3 / 4 : ℝ) - 1) *
        (1 - -(1 / 8 : ℝ) * u) ^ (-(1 / 4 : ℝ))) (a := 0) (b := 1) (d := 1)
    simp only [sub_zero, sub_self] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le zero_le_one]
    filter_upwards with t ht
    have hden2 : 0 < 1 - (1 / 9 : ℝ) * t := by linarith [ht.2]
    have hbase : 1 - -(1 / 8 : ℝ) * (1 - t) = (9 / 8 : ℝ) * (1 - (1 / 9 : ℝ) * t) := by ring
    have hrpow_base : (1 - -(1 / 8 : ℝ) * (1 - t)) ^ (-(1 / 4 : ℝ)) =
        (8 / 9 : ℝ) ^ (1 / 4 : ℝ) * (1 - (1 / 9 : ℝ) * t) ^ (-(1 / 4 : ℝ)) := by
      rw [hbase, Real.mul_rpow (by norm_num) hden2.le, Real.rpow_neg (by norm_num),
        ← Real.inv_rpow (by norm_num), inv_div]
    rw [sub_sub_cancel, hrpow_base]
    ring
  have hg14_ne : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hg34_ne : Real.Gamma (3 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hpfaff : ₂F₁ (1 / 4 : ℝ) (1 / 4) 1 (-(1 / 8)) =
      (8 / 9 : ℝ) ^ (1 / 4 : ℝ) * ₂F₁ (1 / 4 : ℝ) (3 / 4) 1 (1 / 9) := by
    rw [he1, he2, hint_sub]
    field_simp [hg14_ne, hg34_ne]
  have hrefl := Real.Gamma_mul_Gamma_one_sub (1 / 4 : ℝ)
  have h1m : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
  have hsin : Real.sin (Real.pi * (1 / 4 : ℝ)) = Real.sqrt 2 / 2 := by
    rw [mul_one_div, Real.sin_pi_div_four]
  rw [h1m, hsin] at hrefl
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hg14_sq : Real.Gamma (1 / 4) ^ 2 = 2 * Real.pi ^ 2 / Real.Gamma (3 / 4) ^ 2 := by
    have hprod : Real.Gamma (1 / 4) * Real.Gamma (3 / 4) = Real.pi * Real.sqrt 2 := by
      calc
        Real.Gamma (1 / 4) * Real.Gamma (3 / 4)
          = (Real.Gamma (1 / 4) * Real.Gamma (3 / 4) * Real.sqrt 2) / Real.sqrt 2 := by
              field_simp [hsqrt2_ne]
        _ = (Real.pi / (Real.sqrt 2 / 2) * Real.sqrt 2) / Real.sqrt 2 := by rw [hrefl]
        _ = Real.pi * Real.sqrt 2 := by
              field_simp [hsqrt2_ne]
              linarith [hsq2]
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hprod
    rw [mul_pow, mul_pow, hsq2] at hsq
    exact (eq_div_iff (pow_ne_zero 2 hg34_ne)).mpr (by linarith)
  have h89 : (8 / 9 : ℝ) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (3 / 4 : ℝ) / Real.sqrt 3 := by
    rw [Real.div_rpow (by norm_num) (by norm_num)]
    have h8 : (8 : ℝ) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (3 / 4 : ℝ) := by
      have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
      rw [this, ← Real.rpow_mul zero_le_two]
      norm_num
    have h9 : (9 : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt 3 := by
      rw [Real.sqrt_eq_rpow]
      have : (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [this, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h8, h9]
  have h2pow : (2 : ℝ) ^ (3 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
    rw [← Real.rpow_add zero_lt_two]
    norm_num
  rw [hpfaff, hypergeometric_quarter_three_quarters_ninth, h89, hg14_sq,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have h2_14_ne : (2 : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  field_simp [hsqrt3_ne, hpi_ne, hg34_ne, h2_14_ne]
  nlinarith

/-! ### Accelerated Series for $\Gamma(1/4)^2$ and $\Gamma(3/4)^{-2}$ (Equations 5.13 and 5.14) -/

/-- Equation (5.13): pairwise-accelerated infinite series for
$\frac{36 \sqrt{3} [\Gamma(1/4)]^2}{\pi^{3/2}}$. -/
theorem gamma_one_fourth_sq_series_ninth :
    36 * Real.sqrt 3 * Real.Gamma (1 / 4) ^ 2 / Real.pi ^ (3 / 2 : ℝ) =
      ∑' n : ℕ,
        (640 * (n : ℝ) ^ 2 + 608 * n + 147) * ((8 * n)! : ℝ) /
          (((2 * n + 1)! : ℝ) ^ 2 * ((4 * n)! : ℝ) * (24 : ℝ) ^ (4 * n)) := by
  have h3f2_eq :
      hypergeometric3F2 (1 : ℝ) (1 / 4 : ℝ) (3 / 4 : ℝ) (1 : ℝ) (1 : ℝ) (1 / 9 : ℝ) =
      ₂F₁ (1 / 4 : ℝ) (3 / 4) 1 (1 / 9) := by
    rw [hypergeometric3F2_one_eq_tsum, ordinaryHypergeometric_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    simp only [ascPochhammer_eval_one_eq_factorial, smul_eq_mul]
    have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hfac]
  have haccel := hypergeometric3F2_one_even_odd_accel
    (x₁ := 1 / 4) (x₂ := 3 / 4) (y₁ := 1) (y₂ := 1) (z := 1 / 9)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h3f2_eq, hypergeometric_quarter_three_quarters_ninth] at haccel
  have hmul := congrArg (fun t : ℝ ↦ 144 * t) haccel
  have hlhs : 144 * (Real.sqrt (3 * Real.pi) * Real.Gamma (1 / 4) ^ 2 / (4 * Real.pi ^ 2)) =
      36 * Real.sqrt 3 * Real.Gamma (1 / 4) ^ 2 / Real.pi ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    have hpi2 : Real.pi ^ (2 : ℝ) = Real.pi ^ (3 / 2 : ℝ) * Real.pi ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add Real.pi_pos]
      norm_num
    have hpi2' : Real.pi ^ (2 : ℕ) = Real.pi ^ (2 : ℝ) := (Real.rpow_two Real.pi).symm
    have hpi32 : Real.pi ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    have hpi12 : Real.pi ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    rw [hpi2', hpi2]
    field_simp [hpi32, hpi12]
    rw [Real.sqrt_eq_rpow]
    ring
  rw [hlhs, ← tsum_mul_left] at hmul
  rw [hmul]
  refine tsum_congr fun n ↦ ?_
  have hpoch_prod :
      (ascPochhammer ℝ (2 * n)).eval (1 / 4 : ℝ) * (ascPochhammer ℝ (2 * n)).eval (3 / 4 : ℝ) =
      ((8 * n)! : ℝ) / (((4 * n)! : ℝ) * (2 : ℝ) ^ (12 * n)) := by
    have h1 := ascPochhammer_quarter_mul_three_quarters_mul_four_pow (2 * n)
    have h2 := ascPochhammer_half_mul_four_pow' (4 * n)
    have hcb :
        (Nat.centralBinom (4 * n) : ℝ) * ((4 * n)! : ℝ) = ((8 * n)! : ℝ) / ((4 * n)! : ℝ) := by
      have hcb_eq : (8 * n).choose (4 * n) = Nat.centralBinom (4 * n) := by
        rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (4 * n) = 8 * n by ring]
      have hdvd : (4 * n)! ∣ (8 * n)! := by
        have hch := Nat.choose_mul_factorial_mul_factorial (show 4 * n ≤ 8 * n by omega)
        rw [show 8 * n - 4 * n = 4 * n by omega, hcb_eq] at hch
        refine ⟨Nat.centralBinom (4 * n) * (4 * n)!, ?_⟩
        calc
          (8 * n)! = Nat.centralBinom (4 * n) * (4 * n)! * (4 * n)! := hch.symm
          _ = (4 * n)! * (Nat.centralBinom (4 * n) * (4 * n)!) := by ring
      have hnat : Nat.centralBinom (4 * n) * (4 * n)! = (8 * n)! / (4 * n)! := by
        have hch := Nat.choose_mul_factorial_mul_factorial (show 4 * n ≤ 8 * n by omega)
        rw [show 8 * n - 4 * n = 4 * n by omega, hcb_eq] at hch
        rw [← hch, Nat.mul_div_cancel _ (Nat.factorial_pos _)]
      rw [← Nat.cast_mul, hnat, Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
    have h4pow : (4 : ℝ) ^ (2 * n) * (4 : ℝ) ^ (4 * n) = (2 : ℝ) ^ (12 * n) := by
      rw [← pow_add, show 2 * n + 4 * n = 6 * n by ring,
        show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, show 2 * (6 * n) = 12 * n by ring]
    have h4_2n : (4 : ℝ) ^ (2 * n) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h4_4n : (4 : ℝ) ^ (4 * n) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [show 2 * (2 * n) = 4 * n by ring] at h1
    rw [hcb] at h2
    calc
      (ascPochhammer ℝ (2 * n)).eval (1 / 4 : ℝ) * (ascPochhammer ℝ (2 * n)).eval (3 / 4 : ℝ)
        = ((ascPochhammer ℝ (2 * n)).eval (1 / 4 : ℝ) *
            (ascPochhammer ℝ (2 * n)).eval (3 / 4 : ℝ) * (4 : ℝ) ^ (2 * n)) /
            (4 : ℝ) ^ (2 * n) := by field_simp [h4_2n]
      _ = (ascPochhammer ℝ (4 * n)).eval (1 / 2 : ℝ) / (4 : ℝ) ^ (2 * n) := by rw [h1]
      _ = ((ascPochhammer ℝ (4 * n)).eval (1 / 2 : ℝ) * (4 : ℝ) ^ (4 * n)) /
            ((4 : ℝ) ^ (2 * n) * (4 : ℝ) ^ (4 * n)) := by field_simp [h4_2n, h4_4n]
      _ = (((8 * n)! : ℝ) / ((4 * n)! : ℝ)) / (2 : ℝ) ^ (12 * n) := by rw [h2, h4pow]
      _ = ((8 * n)! : ℝ) / (((4 * n)! : ℝ) * (2 : ℝ) ^ (12 * n)) := by rw [div_div]
  have hfac2n1 : ((2 * n + 1)! : ℝ) = ((2 * (n : ℝ) + 1)) * ((2 * n)! : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have h24 : (24 : ℝ) ^ (4 * n) = (2 : ℝ) ^ (12 * n) * (9 : ℝ) ^ (2 * n) := by
    have h24_eq : (24 : ℝ) = (2 : ℝ) ^ 3 * (3 : ℝ) := by norm_num
    have h9_eq : (9 : ℝ) = (3 : ℝ) ^ 2 := by norm_num
    rw [h24_eq, h9_eq, mul_pow, ← pow_mul, ← pow_mul, show 3 * (4 * n) = 12 * n by ring,
      show 2 * (2 * n) = 4 * n by ring]
  rw [hpoch_prod]
  simp only [ascPochhammer_eval_one_eq_factorial, hfac2n1, h24, one_div, inv_pow]
  have hfac2n : ((2 * n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac4n : ((4 * n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  have h2_12 : (2 : ℝ) ^ (12 * n) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h9_2n : (9 : ℝ) ^ (2 * n) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hfac2n, hfac4n, h2n1, h2_12, h9_2n]
  ring

/-- Repaired equation (5.14): pairwise-accelerated infinite series for
$\frac{128 \pi^{1/2}}{2^{1/4} [\Gamma(3/4)]^2}$, correcting the printed linear numerator
coefficient $448 n$ in `main.tex` to $496 n$. -/
theorem gamma_one_fourth_sq_series_eighth_repaired :
    128 * Real.pi ^ (1 / 2 : ℝ) / ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.Gamma (3 / 4) ^ 2) =
      ∑' n : ℕ,
        (448 * (n : ℝ) ^ 2 + 496 * n + 127) *
          ((ascPochhammer ℝ n).eval (1 / 8 : ℝ) * (ascPochhammer ℝ n).eval (5 / 8 : ℝ) /
            ((2 : ℝ) ^ n * ((2 * n + 1)! : ℝ))) ^ 2 := by
  have h3f2_eq :
      hypergeometric3F2 (1 : ℝ) (1 / 4 : ℝ) (1 / 4 : ℝ) (1 : ℝ) (1 : ℝ) (-(1 / 8 : ℝ)) =
      ₂F₁ (1 / 4 : ℝ) (1 / 4) 1 (-(1 / 8)) := by
    rw [hypergeometric3F2_one_eq_tsum, ordinaryHypergeometric_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    simp only [ascPochhammer_eval_one_eq_factorial, smul_eq_mul]
    have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hfac]
  have haccel := hypergeometric3F2_one_even_odd_accel
    (x₁ := 1 / 4) (x₂ := 1 / 4) (y₁ := 1) (y₂ := 1) (z := -(1 / 8))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h3f2_eq, hypergeometric_quarter_quarter_neg_eighth] at haccel
  have hmul := congrArg (fun t : ℝ ↦ 128 * t) haccel
  rw [Real.sqrt_eq_rpow] at hmul
  have hlhs :
      128 * Real.pi ^ (1 / 2 : ℝ) / ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.Gamma (3 / 4) ^ 2) =
      128 * (Real.pi ^ (1 / 2 : ℝ) / ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.Gamma (3 / 4) ^ 2)) := by
    ring
  rw [hlhs, hmul, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hpoch_mul := ascPochhammer_eval_mul_nat (1 / 4 : ℝ) n 2 (by norm_num)
  have hrange : Finset.range 2 = {0, 1} := by decide
  rw [hrange, Finset.prod_pair (by decide : (0 : ℕ) ≠ 1)] at hpoch_mul
  have h18 : ((1 / 4 : ℝ) + (0 : ℕ)) / (2 : ℕ) = 1 / 8 := by norm_num
  have h58 : ((1 / 4 : ℝ) + (1 : ℕ)) / (2 : ℕ) = 5 / 8 := by norm_num
  rw [h18, h58, show n * 2 = 2 * n by ring] at hpoch_mul
  have hfac2n1 : ((2 * n + 1)! : ℝ) = ((2 * (n : ℝ) + 1)) * ((2 * n)! : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hpow_neg : (-(1 / 8 : ℝ)) ^ (2 * n) = ((2 : ℝ) ^ (6 * n))⁻¹ := by
    rw [(even_two_mul n).neg_pow, one_div, inv_pow,
      show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul, show 3 * (2 * n) = 6 * n by ring]
  have hpow_2n : ((2 : ℕ) : ℝ) ^ (2 * n) = (2 : ℝ) ^ (2 * n) := by norm_num
  rw [hpow_2n] at hpoch_mul
  simp only [ascPochhammer_eval_one_eq_factorial, hpoch_mul, hfac2n1, hpow_neg]
  have hfac2n : ((2 * n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  have h2_n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2_2n : (2 : ℝ) ^ (2 * n) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpow6 : (2 : ℝ) ^ (6 * n) = ((2 : ℝ) ^ (2 * n)) ^ 2 * ((2 : ℝ) ^ n) ^ 2 := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  rw [hpow6]
  field_simp [hfac2n, h2n1, h2_n, h2_2n]
  ring

/-- Counterexample showing that the printed equation (5.14) in
`main.tex` (with $448 n^2 + 448 n + 127$ instead of
$448 n^2 + 496 n + 127$) is false. -/
theorem eq_5_14_counterexample :
    128 * Real.pi ^ (1 / 2 : ℝ) / ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.Gamma (3 / 4) ^ 2) ≠
      ∑' n : ℕ,
        (448 * (n : ℝ) ^ 2 + 448 * n + 127) *
          ((ascPochhammer ℝ n).eval (1 / 8 : ℝ) * (ascPochhammer ℝ n).eval (5 / 8 : ℝ) /
            ((2 : ℝ) ^ n * ((2 * n + 1)! : ℝ))) ^ 2 := by
  rw [gamma_one_fourth_sq_series_eighth_repaired]
  let w : ℕ → ℝ := fun n ↦
    ((ascPochhammer ℝ n).eval (1 / 8 : ℝ) * (ascPochhammer ℝ n).eval (5 / 8 : ℝ) /
      ((2 : ℝ) ^ n * ((2 * n + 1)! : ℝ))) ^ 2
  have hw_nonneg : ∀ n : ℕ, 0 ≤ w n := fun n ↦ sq_nonneg _
  have hw_bound : ∀ n : ℕ, w n ≤ (1 / 4 : ℝ) ^ n := by
    intro n
    have h1 := ascPochhammer_ratio_nonneg_le_one (by norm_num : (0 : ℝ) < 1 / 8)
      (by norm_num : (1 / 8 : ℝ) < 1) n
    have h2 := ascPochhammer_ratio_nonneg_le_one (by norm_num : (0 : ℝ) < 5 / 8)
      (by norm_num : (5 / 8 : ℝ) < 1) n
    simp only [ascPochhammer_eval_one_eq_factorial] at h1 h2
    have hfac_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hfac2 : ((n ! : ℝ) ^ 2) ≤ ((2 * n + 1)! : ℝ) := by
      have hnat : (n !) ^ 2 ≤ (2 * n + 1)! := by
        calc
          (n !) ^ 2 = n ! * n ! := sq _
          _ ≤ (2 * n).choose n * (n ! * n !) :=
            Nat.le_mul_of_pos_left _ (Nat.choose_pos (by omega))
          _ = (2 * n)! := by
            rw [← mul_assoc]
            have hch := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
            rw [show 2 * n - n = n by omega] at hch
            exact hch
          _ ≤ (2 * n + 1)! := Nat.factorial_le (by omega)
      exact_mod_cast hnat
    have hbase : (ascPochhammer ℝ n).eval (1 / 8 : ℝ) * (ascPochhammer ℝ n).eval (5 / 8 : ℝ) /
        ((2 : ℝ) ^ n * ((2 * n + 1)! : ℝ)) ≤ (1 / 2 : ℝ) ^ n := by
      have hnum_nonneg : 0 ≤ (ascPochhammer ℝ n).eval (1 / 8 : ℝ) *
          (ascPochhammer ℝ n).eval (5 / 8 : ℝ) :=
        mul_nonneg (ascPochhammer_eval_nonneg (by norm_num) n)
          (ascPochhammer_eval_nonneg (by norm_num) n)
      have hprod_le : ((ascPochhammer ℝ n).eval (1 / 8 : ℝ) / (n ! : ℝ)) *
          ((ascPochhammer ℝ n).eval (5 / 8 : ℝ) / (n ! : ℝ)) ≤ 1 := by
        nlinarith [h1.1, h1.2, h2.1, h2.2]
      calc
        (ascPochhammer ℝ n).eval (1 / 8 : ℝ) * (ascPochhammer ℝ n).eval (5 / 8 : ℝ) /
            ((2 : ℝ) ^ n * ((2 * n + 1)! : ℝ))
          ≤ (ascPochhammer ℝ n).eval (1 / 8 : ℝ) * (ascPochhammer ℝ n).eval (5 / 8 : ℝ) /
              ((2 : ℝ) ^ n * ((n ! : ℝ) ^ 2)) := by gcongr
        _ = ((ascPochhammer ℝ n).eval (1 / 8 : ℝ) / (n ! : ℝ)) *
              ((ascPochhammer ℝ n).eval (5 / 8 : ℝ) / (n ! : ℝ)) * (1 / 2 : ℝ) ^ n := by
            rw [one_div_pow, sq]
            field_simp [hfac_pos.ne', pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0)]
        _ ≤ 1 * (1 / 2 : ℝ) ^ n := by gcongr
        _ = (1 / 2 : ℝ) ^ n := one_mul _
    calc
      w n ≤ ((1 / 2 : ℝ) ^ n) ^ 2 := by
        dsimp only [w]
        gcongr
        have hnum_nonneg : 0 ≤ (ascPochhammer ℝ n).eval (1 / 8 : ℝ) *
            (ascPochhammer ℝ n).eval (5 / 8 : ℝ) :=
          mul_nonneg (ascPochhammer_eval_nonneg (by norm_num) n)
            (ascPochhammer_eval_nonneg (by norm_num) n)
        positivity
      _ = (1 / 4 : ℝ) ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hsum_w : Summable w :=
    Summable.of_nonneg_of_le hw_nonneg hw_bound
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hsum_n : Summable (fun n : ℕ ↦ (n : ℝ) * w n) := by
    have hdom : Summable (fun n : ℕ ↦ (n : ℝ) * (1 / 4 : ℝ) ^ n) :=
      (summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1 / 4 : ℝ)‖ < 1)).congr
        fun n ↦ by simp [pow_one, one_div, inv_pow]
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (Nat.cast_nonneg n) (hw_nonneg n))
      (fun n ↦ ?_) hdom
    gcongr
    exact hw_bound n
  have hsum_n2 : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * w n) := by
    have hdom : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * (1 / 4 : ℝ) ^ n) :=
      (summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num : ‖(1 / 4 : ℝ)‖ < 1)).congr
        fun n ↦ by simp [one_div, inv_pow]
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (sq_nonneg _) (hw_nonneg n))
      (fun n ↦ ?_) hdom
    gcongr
    exact hw_bound n
  have hsum_lhs : Summable (fun n : ℕ ↦ (448 * (n : ℝ) ^ 2 + 496 * n + 127) * w n) := by
    have h1 := ((hsum_n2.mul_left 448).add (hsum_n.mul_left 496)).add (hsum_w.mul_left 127)
    refine h1.congr fun n ↦ ?_
    ring
  have hsum_rhs : Summable (fun n : ℕ ↦ (448 * (n : ℝ) ^ 2 + 448 * n + 127) * w n) := by
    have h1 := ((hsum_n2.mul_left 448).add (hsum_n.mul_left 448)).add (hsum_w.mul_left 127)
    refine h1.congr fun n ↦ ?_
    ring
  have hdiff :
      (∑' n : ℕ, (448 * (n : ℝ) ^ 2 + 496 * n + 127) * w n) -
        (∑' n : ℕ, (448 * (n : ℝ) ^ 2 + 448 * n + 127) * w n) =
      ∑' n : ℕ, 48 * ((n : ℝ) * w n) := by
    rw [← hsum_lhs.tsum_sub hsum_rhs]
    refine tsum_congr fun n ↦ ?_
    ring
  have hpos : 0 < ∑' n : ℕ, 48 * ((n : ℝ) * w n) := by
    rw [tsum_mul_left]
    refine mul_pos (by norm_num) ?_
    refine hsum_n.tsum_pos (fun n ↦ mul_nonneg (Nat.cast_nonneg n) (hw_nonneg n)) 1 ?_
    have h18 : 0 < (ascPochhammer ℝ 1).eval (1 / 8 : ℝ) := by simp
    have h58 : 0 < (ascPochhammer ℝ 1).eval (5 / 8 : ℝ) := by simp
    simp only [Nat.cast_one, one_mul, w]
    positivity
  intro heq
  dsimp only [w] at hdiff
  linarith

end Papers.arxiv_2402_08693
