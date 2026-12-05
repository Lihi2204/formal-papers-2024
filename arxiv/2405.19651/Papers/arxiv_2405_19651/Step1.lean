module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiehong Zhao, Zhen-Hang Yang, "Absolutely
   monotonic functions related to the asymptotic formula for the complete elliptic integral of
   the first kind", arXiv:2405.19651, https://arxiv.org/abs/2405.19651. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19651.SeriesCriteria

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Order
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Step 1: Power Series and Differential Identities for `exp(K(√x))`, `G_p(x)`, and `G(x)`

Establishes the Maclaurin power series representations on `[0, 1)` (and analytic extensions on
`(-1, 1)`) of `exp(K(√x))`, `G_p(x)`, and `G(x)` via the first-order ODE for `exp(K(√x))`
and Cauchy multiplication, as well as the uniqueness of the coefficient sequence `b_n` and the
derivative identity `G'(x) = (π / 64) exp(K(√x)) g(x)` on `(0, 1)`.

## Main declarations

* `Papers.arxiv_2405_19651.expEllipticCoeff_le_exp_pi_div_two`: uniform coefficient bound
  `b_n ≤ exp(π / 2)`.
* `Papers.arxiv_2405_19651.hasSum_expEllipticCoeff_pow`,
  `Papers.arxiv_2405_19651.hasSum_exp_legendreK_sqrt`: Step 1 / Lemma 1.
* `Papers.arxiv_2405_19651.eq_expEllipticCoeff_of_hasSum`: uniqueness of the Maclaurin
  coefficients of `exp(K(√x))`.
* `Papers.arxiv_2405_19651.hasSum_funcG`, `Papers.arxiv_2405_19651.hasFPowerSeriesOnBall_funcG`,
  `Papers.arxiv_2405_19651.contDiffOn_funcG`: power series and smoothness of
  `G_p`.
* `Papers.arxiv_2405_19651.hasSum_auxG`, `Papers.arxiv_2405_19651.hasFPowerSeriesOnBall_auxG`,
  `Papers.arxiv_2405_19651.hasDerivAt_auxG`: Step 1 expansion and derivative
  identity for `G`.

## Source correspondence

* `main.tex` (`arXiv:2405.19651v1`):
  - Eq. & Lemma 1: `hasSum_exp_legendreK_sqrt`,
    `eq_expEllipticCoeff_of_hasSum`.
  - Eq. & Eq.: `hasSum_auxG`.
  - Derivative formula before Eq.: `hasDerivAt_auxG`.
  - Eq.: `hasSum_funcG`.

## Formalization Notes

None for the results in this file.
-/

namespace Papers.arxiv_2405_19651

open Finset Filter Real Set TauCeti.Real
open scoped ContDiff ENNReal Topology

public section

/-- Upper bound `0 < b_n ≤ exp(π / 2)` for all `n : ℕ`. -/
theorem expEllipticCoeff_le_exp_pi_div_two (n : ℕ) :
    expEllipticCoeff n ≤ Real.exp (Real.pi / 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [expEllipticCoeff_succ]
      have hsum_le : ∑ k ∈ range (m + 1),
          (wallisRatio k ^ 2 / ((k : ℝ) + 1)) * expEllipticCoeff (m - k) ≤
          (4 / Real.pi) * Real.exp (Real.pi / 2) := by
        calc
          ∑ k ∈ range (m + 1),
              (wallisRatio k ^ 2 / ((k : ℝ) + 1)) * expEllipticCoeff (m - k) ≤
            ∑ k ∈ range (m + 1),
              (wallisRatio k ^ 2 / ((k : ℝ) + 1)) * Real.exp (Real.pi / 2) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk' : m - k < m + 1 := Nat.lt_succ_of_le (Nat.sub_le m k)
            exact mul_le_mul_of_nonneg_left (ih (m - k) hk') (by positivity)
          _ = (∑ k ∈ range (m + 1), wallisRatio k ^ 2 / ((k : ℝ) + 1)) *
              Real.exp (Real.pi / 2) := by
            rw [← Finset.sum_mul]
          _ ≤ (4 / Real.pi) * Real.exp (Real.pi / 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            have hle := hasSum_wallisRatio_sq_div_succ.summable.sum_le_tsum (range (m + 1))
              fun k _ ↦ by positivity
            rwa [hasSum_wallisRatio_sq_div_succ.tsum_eq] at hle
      have hm_le : ((m : ℝ) / ((m : ℝ) + 1)) * expEllipticCoeff m ≤
          ((m : ℝ) / ((m : ℝ) + 1)) * Real.exp (Real.pi / 2) :=
        mul_le_mul_of_nonneg_left (ih m (Nat.lt_succ_self m)) (by positivity)
      have hpi_le : (Real.pi / (8 * ((m : ℝ) + 1))) *
          ∑ k ∈ range (m + 1), (wallisRatio k ^ 2 / ((k : ℝ) + 1)) * expEllipticCoeff (m - k) ≤
          (1 / (2 * ((m : ℝ) + 1))) * Real.exp (Real.pi / 2) := by
        calc
          (Real.pi / (8 * ((m : ℝ) + 1))) *
              ∑ k ∈ range (m + 1), (wallisRatio k ^ 2 / ((k : ℝ) + 1)) * expEllipticCoeff (m - k) ≤
            (Real.pi / (8 * ((m : ℝ) + 1))) * ((4 / Real.pi) * Real.exp (Real.pi / 2)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = (1 / (2 * ((m : ℝ) + 1))) * Real.exp (Real.pi / 2) := by
            have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
            have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
            field_simp
            ring
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      calc
        ((m : ℝ) / ((m : ℝ) + 1)) * expEllipticCoeff m +
            (Real.pi / (8 * ((m : ℝ) + 1))) * ∑ k ∈ range (m + 1),
              (wallisRatio k ^ 2 / ((k : ℝ) + 1)) * expEllipticCoeff (m - k) ≤
          ((m : ℝ) / ((m : ℝ) + 1)) * Real.exp (Real.pi / 2) +
            (1 / (2 * ((m : ℝ) + 1))) * Real.exp (Real.pi / 2) := add_le_add hm_le hpi_le
        _ = ((m : ℝ) / ((m : ℝ) + 1) + 1 / (2 * ((m : ℝ) + 1))) * Real.exp (Real.pi / 2) := by
          rw [← add_mul]
        _ ≤ 1 * Real.exp (Real.pi / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          rw [div_add_div _ _ hm1 (mul_ne_zero two_ne_zero hm1), div_le_one (by positivity)]
          nlinarith [Nat.cast_nonneg (α := ℝ) m]
        _ = Real.exp (Real.pi / 2) := one_mul _

/-- Summability of `expEllipticCoeff n * x ^ n` for `|x| < 1`. -/
theorem summable_norm_expEllipticCoeff_pow {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ ‖expEllipticCoeff n * x ^ n‖) := by
  have hgeom : Summable (fun n : ℕ ↦ Real.exp (Real.pi / 2) * |x| ^ n) :=
    (summable_geometric_of_lt_one (abs_nonneg x) hx).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (expEllipticCoeff_pos n)]
  exact mul_le_mul_of_nonneg_right (expEllipticCoeff_le_exp_pi_div_two n)
    (pow_nonneg (abs_nonneg x) n)

private lemma summable_norm_wallisSq_div_succ_pow {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ ‖(wallisRatio n ^ 2 / ((n : ℝ) + 1)) * x ^ n‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_geometric_of_lt_one (abs_nonneg x) hx)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have hw0 : 0 ≤ wallisRatio n := wallisRatio_nonneg n
  have hw1 : wallisRatio n ≤ 1 := by
    rw [wallisRatio_def]
    exact Real.centralBinomHalf_le_one n
  have hfrac0 : 0 ≤ wallisRatio n ^ 2 / ((n : ℝ) + 1) := by positivity
  have hfrac1 : wallisRatio n ^ 2 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  rw [abs_of_nonneg hfrac0]
  exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg x) n) hfrac1

/-- **Step 1 / Lemma 1**: On `(-1, 1)`, the power series `∑_{n=0}^∞ b_n x^n`
sums to `exp((π / 2) F(1/2, 1/2; 1; x))`. -/
theorem hasSum_expEllipticCoeff_pow {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ expEllipticCoeff n * x ^ n)
      (Real.exp ((Real.pi / 2) * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 x)) := by
  set S : ℝ → ℝ := fun t ↦ ∑' n : ℕ, expEllipticCoeff n * t ^ n
  set L : ℝ → ℝ := fun t ↦ (Real.pi / 2) * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 t
  have hS_fps : HasFPowerSeriesOnBall S (FormalMultilinearSeries.ofScalars ℝ expEllipticCoeff)
      0 1 := by
    simpa using hasFPowerSeriesOnBall_of_hasSum_pow zero_lt_one fun t ht ↦
      (summable_norm_expEllipticCoeff_pow ht).of_norm.hasSum
  have hS_ode : ∀ t ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt S ((Real.pi / 8) * ordinaryHypergeometric (3 / 2 : ℝ) (3 / 2) 2 t * S t) t := by
    intro t ht
    have ht_abs : |t| < 1 := abs_lt.mpr ht
    have hte : ‖t‖ₑ < (1 : ℝ≥0∞) := by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_one]
      exact ht_abs
    have hderiv0 : HasDerivAt S
        ((FormalMultilinearSeries.ofScalars ℝ expEllipticCoeff).changeOrigin t 1 fun _ ↦ 1)
        (0 + t) :=
      (hS_fps.changeOrigin hte).hasFPowerSeriesAt.hasDerivAt
    rw [zero_add] at hderiv0
    have hsum_d := ContinuousMultilinearMap.hasSum_eval
      (((FormalMultilinearSeries.ofScalars ℝ expEllipticCoeff).hasFPowerSeriesOnBall_changeOrigin 1
        (hS_fps.r_pos.trans_le hS_fps.r_le)).hasSum
          (mem_eball_zero_iff.mpr (hte.trans_le hS_fps.r_le)))
      fun _ ↦ (1 : ℝ)
    rw [zero_add] at hsum_d
    have hsum_deriv : HasSum
        (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * expEllipticCoeff (n + 1) * t ^ n)
        ((FormalMultilinearSeries.ofScalars ℝ expEllipticCoeff).changeOrigin t 1 fun _ ↦ 1) := by
      refine hsum_d.congr_fun fun n ↦ ?_
      have hc : (1 + n).choose n = n + 1 := by rw [add_comm, Nat.choose_succ_self_right]
      rw [FormalMultilinearSeries.changeOriginSeries_ofScalars_apply, hc,
        show 1 + n = n + 1 by omega]
      simp [nsmul_eq_mul, smul_eq_mul]
      ring
    have hsum_deriv' : HasSum
        (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * expEllipticCoeff (n + 1) * t ^ n)
        (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * expEllipticCoeff (n + 1) * t ^ n) :=
      hsum_deriv.summable.hasSum
    have hderiv1 : HasDerivAt S
        (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * expEllipticCoeff (n + 1) * t ^ n) t := by
      rw [← hsum_deriv.tsum_eq] at hderiv0
      exact hderiv0
    have hsum_S := (summable_norm_expEllipticCoeff_pow ht_abs).of_norm.hasSum
    have hsum_nS : HasSum (fun n : ℕ ↦ (n : ℝ) * expEllipticCoeff n * t ^ n)
        (t * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * expEllipticCoeff (n + 1) * t ^ n) := by
      have hmul := hsum_deriv'.mul_left t
      have hmul' : HasSum
          (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * expEllipticCoeff (n + 1) * t ^ (n + 1))
          (t * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * expEllipticCoeff (n + 1) * t ^ n) := by
        refine hmul.congr_fun fun n ↦ ?_
        rw [pow_succ]
        ring
      have h0 : (∑ i ∈ range 1, (i : ℝ) * expEllipticCoeff i * t ^ i) = 0 := by simp
      exact (hasSum_nat_add_iff' 1).mp (by
        rw [h0, sub_zero]
        exact hmul'.congr_fun fun n ↦ by push_cast; rfl)
    have hsum_F2 := hasSum_ordinaryHypergeometric_half_half_two ht_abs
    have hnorm_F2 := summable_norm_wallisSq_div_succ_pow ht_abs
    have hprod := hasSum_sum_range_mul_of_summable_norm hnorm_F2
      (summable_norm_expEllipticCoeff_pow ht_abs)
    rw [hsum_F2.tsum_eq, hsum_S.tsum_eq] at hprod
    have hcauchy : HasSum
        (fun n : ℕ ↦ (∑ k ∈ range (n + 1),
          (wallisRatio k ^ 2 / ((k : ℝ) + 1)) * expEllipticCoeff (n - k)) * t ^ n)
        (ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 t * S t) := by
      refine hprod.congr_fun fun n ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k + (n - k) = n := Nat.add_sub_of_le (Finset.mem_range_succ_iff.mp hk)
      have hpow : t ^ k * t ^ (n - k) = t ^ n := by rw [← pow_add, hkn]
      calc
        (wallisRatio k ^ 2 / ((k : ℝ) + 1)) * expEllipticCoeff (n - k) * t ^ n =
            (wallisRatio k ^ 2 / ((k : ℝ) + 1)) * expEllipticCoeff (n - k) *
              (t ^ k * t ^ (n - k)) := by rw [hpow]
        _ = (wallisRatio k ^ 2 / ((k : ℝ) + 1) * t ^ k) *
              (expEllipticCoeff (n - k) * t ^ (n - k)) := by ring
    have hdiff_sum := hsum_deriv'.sub hsum_nS
    have hrhs_sum := hcauchy.mul_left (Real.pi / 8)
    have hrec_eq : (1 - t) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * expEllipticCoeff (n + 1) * t ^ n =
        (Real.pi / 8) * (ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 t * S t) := by
      have huniq := hdiff_sum.unique (hrhs_sum.congr_fun fun n ↦ ?_)
      · linarith
      · push_cast
        have hrec := succ_mul_expEllipticCoeff_succ n
        linear_combination (t ^ n) * hrec
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
    have heuler := Real.ordinaryHypergeometric_euler_transform (3 / 2 : ℝ) (3 / 2) (c := 2)
      (fun n ↦ by positivity) ht_abs
    rw [show (2 - 3 / 2 - 3 / 2 : ℝ) = -1 by norm_num,
      show (2 - 3 / 2 : ℝ) = 1 / 2 by norm_num, Real.rpow_neg_one] at heuler
    have hderiv_val : ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * expEllipticCoeff (n + 1) * t ^ n =
        (Real.pi / 8) * ordinaryHypergeometric (3 / 2 : ℝ) (3 / 2) 2 t * S t := by
      rw [heuler]
      have hdiv : ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * expEllipticCoeff (n + 1) * t ^ n =
          ((Real.pi / 8) * (ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 t * S t)) / (1 - t) := by
        rw [← hrec_eq, mul_div_cancel_left₀ _ h1t]
      rw [hdiv]
      field_simp
    rwa [← hderiv_val]
  have hL_ode : ∀ t ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt L ((Real.pi / 8) * ordinaryHypergeometric (3 / 2 : ℝ) (3 / 2) 2 t) t := by
    intro t ht
    have h := (hasDerivAt_ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) (c := 1)
      (fun n ↦ by positivity) (by simpa using abs_lt.mpr ht)).const_mul (Real.pi / 2)
    refine h.congr_deriv ?_
    norm_num
    ring
  have hconst : ∀ t ∈ Ioo (-1 : ℝ) 1, S t * Real.exp (-L t) = 1 := by
    have h0mem : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
    have heq : ∀ t ∈ Ioo (-1 : ℝ) 1, S t * Real.exp (-L t) = S 0 * Real.exp (-L 0) :=
      fun t ht ↦ isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (f := fun u ↦ S u * Real.exp (-L u))
        (fun u hu ↦
          (HasDerivAt.differentiableAt
            ((hS_ode u hu).fun_mul ((hL_ode u hu).fun_neg.exp))).differentiableWithinAt)
        (fun u hu ↦ by
          change deriv (fun v ↦ S v * Real.exp (-L v)) u = 0
          have hd := (hS_ode u hu).fun_mul ((hL_ode u hu).fun_neg.exp)
          rw [hd.deriv]
          ring)
        ht h0mem
    have hval0 : S 0 * Real.exp (-L 0) = 1 := by
      have hS0 : S 0 = Real.exp (Real.pi / 2) := by
        simp only [S]
        rw [tsum_eq_single 0 fun n hn ↦ by simp [hn]]
        simp
      have hL0 : L 0 = Real.pi / 2 := by simp [L]
      rw [hS0, hL0, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    intro t ht
    rw [heq t ht, hval0]
  have hmem : x ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hx
  have hSx : S x = Real.exp (L x) := by
    have h := hconst x hmem
    calc
      S x = (S x * Real.exp (-L x)) * Real.exp (L x) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ = Real.exp (L x) := by rw [h, one_mul]
  rw [← hSx]
  exact (summable_norm_expEllipticCoeff_pow hx).of_norm.hasSum

/-- **Step 1 / Lemma 1**: On `[0, 1)`, `exp(K(√x)) = ∑_{n=0}^∞ b_n x^n`. -/
theorem hasSum_exp_legendreK_sqrt {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n : ℕ ↦ expEllipticCoeff n * x ^ n) (Real.exp (legendreK (Real.sqrt x))) := by
  rw [legendreK_sqrt_eq hx0 hx1]
  exact hasSum_expEllipticCoeff_pow (by rw [abs_of_nonneg hx0]; exact hx1)

/-- Analytic extension of `exp(K(√x))` to `(-1, 1)` admits `expEllipticCoeff` as its scalar
power series. -/
theorem hasFPowerSeriesOnBall_exp_analytic :
    HasFPowerSeriesOnBall
      (fun x : ℝ ↦ Real.exp ((Real.pi / 2) * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 x))
      (FormalMultilinearSeries.ofScalars ℝ expEllipticCoeff) 0 1 := by
  rw [← ENNReal.ofReal_one]
  exact hasFPowerSeriesOnBall_of_hasSum_pow zero_lt_one fun _ hx ↦
    hasSum_expEllipticCoeff_pow hx

/-- Uniqueness of the Maclaurin coefficients `b_n`: any power series `∑ b'_n x^n` agreeing with
`exp(K(√x))` on `(0, R)` (`0 < R ≤ 1`) satisfies `b'_n = b_n` for all `n`. -/
theorem eq_expEllipticCoeff_of_hasSum {b' : ℕ → ℝ} {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1)
    (hb' : ∀ x : ℝ, |x| < R →
      HasSum (fun n : ℕ ↦ b' n * x ^ n)
        (if 0 < x then Real.exp (legendreK (Real.sqrt x)) else ∑' n : ℕ, b' n * x ^ n))
    (n : ℕ) : b' n = expEllipticCoeff n := by
  set f' : ℝ → ℝ := fun x ↦ ∑' m : ℕ, b' m * x ^ m
  have hsum' : ∀ x : ℝ, |x| < R → HasSum (fun m : ℕ ↦ b' m * x ^ m) (f' x) := fun x hx ↦ by
    have h := hb' x hx
    split_ifs at h with hpos
    · exact h.summable.hasSum
    · exact h
  have hfps' := hasFPowerSeriesOnBall_of_hasSum_pow hR0 hsum'
  set f : ℝ → ℝ := fun x ↦
    Real.exp ((Real.pi / 2) * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 x)
  have heq : EqOn (iteratedDeriv n f') (iteratedDeriv n f) (Ioo 0 R) := by
    have heq0 : EqOn f' f (Ioo 0 R) := fun x hx ↦ by
      have hxabs : |x| < R := by rw [abs_of_pos hx.1]; exact hx.2
      have h1 := hb' x hxabs
      simp only [hx.1, ↓reduceIte] at h1
      dsimp only [f', f]
      rw [h1.tsum_eq, legendreK_sqrt_eq hx.1.le (hx.2.trans_le hR1)]
    intro x hx
    rw [← iteratedDerivWithin_of_isOpen isOpen_Ioo hx,
      ← iteratedDerivWithin_of_isOpen isOpen_Ioo hx]
    exact iteratedDerivWithin_congr heq0 hx
  have hcont' : ContinuousOn (iteratedDeriv n f') (Metric.eball (0 : ℝ) (ENNReal.ofReal R)) :=
    (hfps'.analyticOnNhd.contDiffOn_of_completeSpace.continuousOn_iteratedDerivWithin
      (mod_cast le_top) Metric.isOpen_eball.uniqueDiffOn).congr fun x hx ↦
      (iteratedDerivWithin_of_isOpen Metric.isOpen_eball hx).symm
  have hcd : ContDiffOn ℝ ∞ f (Metric.eball (0 : ℝ) 1) :=
    hasFPowerSeriesOnBall_exp_analytic.analyticOnNhd.contDiffOn_of_completeSpace
  have hcont : ContinuousOn (iteratedDeriv n f) (Metric.eball (0 : ℝ) 1) :=
    (hcd.continuousOn_iteratedDerivWithin (mod_cast le_top) Metric.isOpen_eball.uniqueDiffOn).congr
      fun x hx ↦ (iteratedDerivWithin_of_isOpen Metric.isOpen_eball hx).symm
  have hlim' : Tendsto (iteratedDeriv n f') (𝓝[>] 0) (𝓝 (iteratedDeriv n f' 0)) :=
    (hcont'.continuousAt (Metric.isOpen_eball.mem_nhds
      (Metric.mem_eball_self (ENNReal.ofReal_pos.mpr hR0)))).tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (iteratedDeriv n f) (𝓝[>] 0) (𝓝 (iteratedDeriv n f 0)) :=
    (hcont.continuousAt (Metric.isOpen_eball.mem_nhds
      (Metric.mem_eball_self zero_lt_one))).tendsto.mono_left nhdsWithin_le_nhds
  have hlim'' : Tendsto (iteratedDeriv n f') (𝓝[>] 0) (𝓝 (iteratedDeriv n f 0)) :=
    hlim.congr' (by filter_upwards [Ioo_mem_nhdsGT hR0] with x hx; exact (heq hx).symm)
  have h0eq : iteratedDeriv n f' 0 = iteratedDeriv n f 0 := tendsto_nhds_unique hlim' hlim''
  rw [iteratedDeriv_at_zero_of_hasFPowerSeriesOnBall hfps' n,
    iteratedDeriv_at_zero_of_hasFPowerSeriesOnBall hasFPowerSeriesOnBall_exp_analytic n] at h0eq
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) h0eq

/-- Equation: On `[0, 1)`, `G_p(x) = ∑_{n=0}^∞ c_n(p) x^n`. -/
theorem hasSum_funcG {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (p : ℝ) :
    HasSum (fun n : ℕ ↦ gCoeff p n * x ^ n) (funcG p x) := by
  have hxabs : |x| < 1 := by rw [abs_of_nonneg hx0]; exact hx1
  have h := (hasSum_exp_legendreK_sqrt hx0 hx1).sub ((hasSum_inv_sqrt_one_sub hxabs).mul_left p)
  rw [show Real.exp (legendreK (Real.sqrt x)) - p * (1 / Real.sqrt (1 - x)) = funcG p x by
    rw [funcG_def]; ring] at h
  refine h.congr_fun fun n ↦ ?_
  rw [gCoeff_def]
  ring

/-- Analytic extension of `G_p` to `(-1, 1)` and its scalar power series representation. -/
theorem hasFPowerSeriesOnBall_funcG (p : ℝ) :
    HasFPowerSeriesOnBall
      (fun x : ℝ ↦ Real.exp ((Real.pi / 2) * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 x) -
        p / Real.sqrt (1 - x))
      (FormalMultilinearSeries.ofScalars ℝ (gCoeff p)) 0 1 := by
  rw [← ENNReal.ofReal_one]
  refine hasFPowerSeriesOnBall_of_hasSum_pow zero_lt_one fun x hx ↦ ?_
  have h := (hasSum_expEllipticCoeff_pow hx).sub ((hasSum_inv_sqrt_one_sub hx).mul_left p)
  rw [show Real.exp ((Real.pi / 2) * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 x) -
      p * (1 / Real.sqrt (1 - x)) =
    Real.exp ((Real.pi / 2) * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 x) -
      p / Real.sqrt (1 - x) by ring] at h
  refine h.congr_fun fun n ↦ ?_
  rw [gCoeff_def]
  ring

/-- Agreement of `funcG p` with its analytic power series on `[0, 1)`. -/
theorem eqOn_funcG_analytic (p : ℝ) :
    EqOn (funcG p)
      (fun x : ℝ ↦ Real.exp ((Real.pi / 2) * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 x) -
        p / Real.sqrt (1 - x))
      (Ico 0 1) := by
  intro x hx
  rw [funcG_def, legendreK_sqrt_eq hx.1 hx.2]

/-- Smoothness of `funcG p` on `(0, 1)`. -/
theorem contDiffOn_funcG (p : ℝ) : ContDiffOn ℝ ∞ (funcG p) (Ioo 0 1) := by
  have hsub : Ioo (0 : ℝ) 1 ⊆ Metric.eball (0 : ℝ) 1 := by
    intro x hx
    rw [mem_eball_zero_iff, Real.eNorm_eq_ofReal_abs, abs_of_pos hx.1, ENNReal.ofReal_lt_one]
    exact hx.2
  exact ((hasFPowerSeriesOnBall_funcG p).analyticOnNhd.contDiffOn_of_completeSpace.mono hsub).congr
    fun x hx ↦ eqOn_funcG_analytic p ⟨hx.1.le, hx.2⟩

/-- **Step 1 / Equation**: On `[0, 1)`,
`G(x) = ∑_{n=0}^∞ [(n + 1) b_{n+1} - (n + 1/2) b_n] x^n`. -/
theorem hasSum_auxG {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum
      (fun n : ℕ ↦ (((n : ℝ) + 1) * expEllipticCoeff (n + 1) -
        ((n : ℝ) + 1 / 2) * expEllipticCoeff n) * x ^ n)
      (auxG x) := by
  have hxabs : |x| < 1 := by rw [abs_of_nonneg hx0]; exact hx1
  have hF2 := hasSum_ordinaryHypergeometric_half_half_two hxabs
  have hexp := hasSum_exp_legendreK_sqrt hx0 hx1
  have hnorm_F2 := summable_norm_wallisSq_div_succ_pow hxabs
  have hprod := hasSum_sum_range_mul_of_summable_norm hnorm_F2
    (summable_norm_expEllipticCoeff_pow hxabs)
  rw [hF2.tsum_eq, hexp.tsum_eq] at hprod
  have hcauchy : HasSum
      (fun n : ℕ ↦ (∑ k ∈ range (n + 1),
        (wallisRatio k ^ 2 / ((k : ℝ) + 1)) * expEllipticCoeff (n - k)) * x ^ n)
      (ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 x * Real.exp (legendreK (Real.sqrt x))) := by
    refine hprod.congr_fun fun n ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k + (n - k) = n := Nat.add_sub_of_le (Finset.mem_range_succ_iff.mp hk)
    have hpow : x ^ k * x ^ (n - k) = x ^ n := by rw [← pow_add, hkn]
    calc
      (wallisRatio k ^ 2 / ((k : ℝ) + 1)) * expEllipticCoeff (n - k) * x ^ n =
          (wallisRatio k ^ 2 / ((k : ℝ) + 1)) * expEllipticCoeff (n - k) *
            (x ^ k * x ^ (n - k)) := by rw [hpow]
      _ = (wallisRatio k ^ 2 / ((k : ℝ) + 1) * x ^ k) *
            (expEllipticCoeff (n - k) * x ^ (n - k)) := by ring
  have h := (hcauchy.mul_left (Real.pi / 8)).sub (hexp.mul_left (1 / 2))
  rw [show (Real.pi / 8) *
      (ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 x * Real.exp (legendreK (Real.sqrt x))) -
      (1 / 2) * Real.exp (legendreK (Real.sqrt x)) = auxG x by rw [auxG_def]; ring] at h
  refine h.congr_fun fun n ↦ ?_
  have hrec := succ_mul_expEllipticCoeff_succ n
  linear_combination (x ^ n) * hrec

/-- Analytic extension of `G` on `(-1, 1)` and its scalar power series representation. -/
theorem hasFPowerSeriesOnBall_auxG :
    HasFPowerSeriesOnBall
      (fun x : ℝ ↦ ((Real.pi / 8) * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 x - 1 / 2) *
        Real.exp ((Real.pi / 2) * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 x))
      (FormalMultilinearSeries.ofScalars ℝ fun n : ℕ ↦
        ((n : ℝ) + 1) * expEllipticCoeff (n + 1) - ((n : ℝ) + 1 / 2) * expEllipticCoeff n)
      0 1 := by
  rw [← ENNReal.ofReal_one]
  refine hasFPowerSeriesOnBall_of_hasSum_pow zero_lt_one fun x hx ↦ ?_
  have hF2 := hasSum_ordinaryHypergeometric_half_half_two hx
  have hexp := hasSum_expEllipticCoeff_pow hx
  have hnorm_F2 := summable_norm_wallisSq_div_succ_pow hx
  have hprod := hasSum_sum_range_mul_of_summable_norm hnorm_F2
    (summable_norm_expEllipticCoeff_pow hx)
  rw [hF2.tsum_eq, hexp.tsum_eq] at hprod
  have hcauchy : HasSum
      (fun n : ℕ ↦ (∑ k ∈ range (n + 1),
        (wallisRatio k ^ 2 / ((k : ℝ) + 1)) * expEllipticCoeff (n - k)) * x ^ n)
      (ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 x *
        Real.exp ((Real.pi / 2) * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 x)) := by
    refine hprod.congr_fun fun n ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k + (n - k) = n := Nat.add_sub_of_le (Finset.mem_range_succ_iff.mp hk)
    have hpow : x ^ k * x ^ (n - k) = x ^ n := by rw [← pow_add, hkn]
    calc
      (wallisRatio k ^ 2 / ((k : ℝ) + 1)) * expEllipticCoeff (n - k) * x ^ n =
          (wallisRatio k ^ 2 / ((k : ℝ) + 1)) * expEllipticCoeff (n - k) *
            (x ^ k * x ^ (n - k)) := by rw [hpow]
      _ = (wallisRatio k ^ 2 / ((k : ℝ) + 1) * x ^ k) *
            (expEllipticCoeff (n - k) * x ^ (n - k)) := by ring
  have h := (hcauchy.mul_left (Real.pi / 8)).sub (hexp.mul_left (1 / 2))
  rw [show (Real.pi / 8) *
      (ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 x *
        Real.exp ((Real.pi / 2) * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 x)) -
      (1 / 2) *
        Real.exp ((Real.pi / 2) * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 x) =
    ((Real.pi / 8) * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 x - 1 / 2) *
      Real.exp ((Real.pi / 2) * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 x) by ring] at h
  refine h.congr_fun fun n ↦ ?_
  have hrec := succ_mul_expEllipticCoeff_succ n
  linear_combination (x ^ n) * hrec

/-- Agreement of `auxG` with its analytic power series on `[0, 1)`. -/
theorem eqOn_auxG_analytic :
    EqOn auxG
      (fun x : ℝ ↦ ((Real.pi / 8) * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 x - 1 / 2) *
        Real.exp ((Real.pi / 2) * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 x))
      (Ico 0 1) := by
  intro x hx
  rw [auxG_def, legendreK_sqrt_eq hx.1 hx.2]

/-- Smoothness of `auxG` on `(0, 1)`. -/
theorem contDiffOn_auxG : ContDiffOn ℝ ∞ auxG (Ioo 0 1) := by
  have hsub : Ioo (0 : ℝ) 1 ⊆ Metric.eball (0 : ℝ) 1 := by
    intro x hx
    rw [mem_eball_zero_iff, Real.eNorm_eq_ofReal_abs, abs_of_pos hx.1, ENNReal.ofReal_lt_one]
    exact hx.2
  exact (hasFPowerSeriesOnBall_auxG.analyticOnNhd.contDiffOn_of_completeSpace.mono hsub).congr
    fun x hx ↦ eqOn_auxG_analytic ⟨hx.1.le, hx.2⟩

/-- Derivative formula `G'(x) = (π / 64) exp(K(√x)) g(x)` for `x ∈ (0, 1)`. -/
theorem hasDerivAt_auxG {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt auxG
      ((Real.pi / 64) * Real.exp (legendreK (Real.sqrt x)) * auxLittleG x) x := by
  have hxabs : |x| < 1 := by rw [abs_of_pos hx0]; exact hx1
  have hF2 : HasDerivAt (ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2)
      ((1 / 8) * ordinaryHypergeometric (3 / 2 : ℝ) (3 / 2) 3 x) x := by
    have h := hasDerivAt_ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) (c := 2)
      (fun n ↦ by positivity) (by simpa using hxabs)
    refine h.congr_deriv ?_
    norm_num
  have hK : HasDerivAt (fun t : ℝ ↦ legendreK (Real.sqrt t))
      ((Real.pi / 8) * ordinaryHypergeometric (3 / 2 : ℝ) (3 / 2) 2 x) x := by
    have h1 := (hasDerivAt_ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) (c := 1)
      (fun n ↦ by positivity) (by simpa using hxabs)).const_mul (Real.pi / 2)
    have h2 : HasDerivAt (fun t : ℝ ↦ (Real.pi / 2) *
        ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 t)
        ((Real.pi / 8) * ordinaryHypergeometric (3 / 2 : ℝ) (3 / 2) 2 x) x := by
      refine h1.congr_deriv ?_
      norm_num
      ring
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx0 hx1] with t ht
    exact legendreK_sqrt_eq ht.1.le ht.2
  have hprod := ((hF2.const_mul (Real.pi / 8)).sub_const (1 / 2)).mul hK.exp
  refine hprod.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ auxG_def t) |>.congr_deriv ?_
  rw [auxLittleG_def]
  ring

end

end Papers.arxiv_2405_19651
