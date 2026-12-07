module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Solutions for $k$-generalized
   Fibonacci numbers using Fuss-Catalan numbers", arXiv:2410.07922 (v4),
   https://arxiv.org/abs/2410.07922v4. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07922.FussCatalanSeries

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Root Verification and Bounds for Fuss-Catalan Series

This module completes the analytic root verification and localization bounds in Section 2 of
S. R. Mane, *Solutions for $k$-generalized Fibonacci numbers using Fuss-Catalan numbers*
(`arXiv:2410.07922v4`):

* Two-sided bounds $2 - 2^{1-k} < \zeta_0 < 2 - 2^{-k}$ on the principal root (`principalRoot k`).
* Evaluation of the Lagrange inversion series at $2^{-(k+1)}$ and $e^{2\pi i j / k} / 2^{(k+1)/k}$
  to prove that $\zeta_0$ and $\zeta_1, \dots, \zeta_{k-1}$ are roots of
  $B_k(x) = x^{k+1} - 2x^k + 1$ and $A_k(x)$.
* Strict unit-disk containment $\|\zeta_j\| < 1$ for every secondary root $1 \le j \le k-1$.

## Main declarations

* `Papers.arxiv_2410_07922.eval_formal_series_pow`: power-series Cauchy product evaluation.
* `Papers.arxiv_2410_07922.principalRoot_bounds`: two-sided bounds on $\zeta_0$.
* `Papers.arxiv_2410_07922.isRoot_principalRoot_trinomialPoly`,
  `Papers.arxiv_2410_07922.isRoot_principalRoot_auxPoly`: $\zeta_0$ is a root of $B_k$ and $A_k$.
* `Papers.arxiv_2410_07922.secondary_series_rel`,
  `Papers.arxiv_2410_07922.secondaryRoot_zero_eq_one`,
  `Papers.arxiv_2410_07922.isRoot_secondaryRoot_trinomialPoly`,
  `Papers.arxiv_2410_07922.norm_secondaryRoot_lt_one`,
  `Papers.arxiv_2410_07922.isRoot_secondaryRoot_auxPoly`: secondary root verification and
  unit-disk localization.
* `Papers.arxiv_2410_07922.isRoot_fibRoot_auxPoly`: every `fibRoot k j` is a root of $A_k$.

## Source correspondence

* `\label{eq:DM_prin}`: `isRoot_principalRoot_trinomialPoly`, `isRoot_principalRoot_auxPoly`
* `\label{eq:secroots}`: `isRoot_secondaryRoot_trinomialPoly`, `isRoot_secondaryRoot_auxPoly`
* `\label{eq:better_bounds_prin}`: `principalRoot_bounds`
* `\label{eq:W_bounds_sec}`: `norm_secondaryRoot_lt_one`
-/

public section

open Finset Filter Polynomial PowerSeries
open scoped Topology

namespace Papers.arxiv_2410_07922

section AnalyticEval

private lemma cpow_two_succ_div (k : ℕ) :
    (2 : ℂ) ^ (((k : ℂ) + 1) / (k : ℂ)) =
      (((2 : ℝ) ^ (((k : ℝ) + 1) / (k : ℝ)) : ℝ) : ℂ) := by
  have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  have hexp : (((k : ℂ) + 1) / (k : ℂ)) = ((((k : ℝ) + 1) / (k : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [h2, hexp, ← Complex.ofReal_cpow zero_le_two]

private lemma norm_secBase (k j : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (k : ℂ)) /
        (2 : ℂ) ^ (((k : ℂ) + 1) / (k : ℂ))‖ =
      (2 : ℝ) ^ (-(((k : ℝ) + 1) / (k : ℝ))) := by
  rw [norm_div, cpow_two_succ_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have harg : (2 * Real.pi * Complex.I * (j : ℂ) / (k : ℂ)) =
      ((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I, one_div, ← Real.rpow_neg zero_le_two]

/-- Evaluation of the `m`-th power of an absolutely convergent rational power series over a
complete normed field of characteristic zero, preserving absolute summability. -/
theorem eval_formal_series_pow {K : Type*} [NormedField K] [CharZero K] [CompleteSpace K]
    (a : ℕ → ℚ) (z : K) (hz : Summable (fun n ↦ ‖(a n : K) * z ^ n‖)) (m : ℕ) :
    (∑' n : ℕ, (a n : K) * z ^ n) ^ m =
      ∑' n : ℕ, ((PowerSeries.coeff n ((PowerSeries.mk a) ^ m) : ℚ) : K) * z ^ n ∧
        Summable (fun n ↦ ‖((PowerSeries.coeff n ((PowerSeries.mk a) ^ m) : ℚ) : K) * z ^ n‖) := by
  induction m with
  | zero =>
    have h0 : (fun n : ℕ ↦ ((PowerSeries.coeff n ((PowerSeries.mk a) ^ 0) : ℚ) : K) * z ^ n) =
        fun n ↦ if n = 0 then (1 : K) else 0 := by
      ext n; cases n <;> simp
    have h0n : (fun n : ℕ ↦ ‖((PowerSeries.coeff n ((PowerSeries.mk a) ^ 0) : ℚ) : K) * z ^ n‖) =
        fun n ↦ if n = 0 then ‖(1 : K)‖ else 0 := by
      ext n; cases n <;> simp
    refine ⟨by rw [pow_zero, h0, tsum_ite_eq], by
      rw [h0n]
      exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
        simp [Finset.notMem_singleton.mp hn]⟩
  | succ m ih =>
    obtain ⟨heq, hsum_m⟩ := ih
    rw [pow_succ', heq]
    have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hz hsum_m
    have hanti :
        (fun n : ℕ ↦ ∑ ij ∈ Finset.antidiagonal n,
          ((a ij.1 : K) * z ^ ij.1) *
            (((PowerSeries.coeff ij.2 ((PowerSeries.mk a) ^ m) : ℚ) : K) * z ^ ij.2)) =
          fun n : ℕ ↦
            ((PowerSeries.coeff n (PowerSeries.mk a * (PowerSeries.mk a) ^ m) : ℚ) : K) *
              z ^ n := by
      ext n
      rw [PowerSeries.coeff_mul, Rat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      have hij_eq : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
      have hcoef : PowerSeries.coeff ij.1 (PowerSeries.mk a) = a ij.1 := by simp
      rw [hcoef]; push_cast; rw [← hij_eq, pow_add]; ring
    rw [hprod, hanti, ← pow_succ']
    refine ⟨rfl, ?_⟩
    have hnorm_sum :=
      @summable_norm_sum_mul_antidiagonal_of_summable_norm K _
        (fun n ↦ (a n : K) * z ^ n)
        (fun n ↦ ((PowerSeries.coeff n ((PowerSeries.mk a) ^ m) : ℚ) : K) * z ^ n) hz hsum_m
    exact hnorm_sum.congr fun n ↦ by rw [congrFun hanti n, ← pow_succ']

private lemma one_sub_series_eval {K : Type*} [NormedField K] [CharZero K] [CompleteSpace K]
    (a : ℕ → ℚ) (z : K) (hz : Summable (fun n : ℕ ↦ ‖(a n : K) * z ^ n‖)) :
    (∑' n : ℕ, ((PowerSeries.coeff n (1 - PowerSeries.mk a) : ℚ) : K) * z ^ n) =
        1 - ∑' n : ℕ, (a n : K) * z ^ n ∧
      Summable (fun n : ℕ ↦
        ‖((PowerSeries.coeff n (1 - PowerSeries.mk a) : ℚ) : K) * z ^ n‖) := by
  have hcoeff : ∀ n : ℕ,
      ((PowerSeries.coeff n (1 - PowerSeries.mk a) : ℚ) : K) * z ^ n =
        (if n = 0 then (1 : K) else 0) - (a n : K) * z ^ n := fun n ↦ by
    cases n <;> simp
  have h0 : Summable (fun n : ℕ ↦ if n = 0 then (1 : K) else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp [Finset.notMem_singleton.mp hn]
  have h0n : Summable (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp [Finset.notMem_singleton.mp hn]
  refine ⟨?_, ?_⟩
  · simp_rw [hcoeff]
    rw [Summable.tsum_sub h0 hz.of_norm, tsum_ite_eq]
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (h0n.add hz)
    rw [hcoeff n]
    refine (norm_sub_le _ _).trans_eq ?_
    congr 1; split_ifs <;> simp

private lemma coeff_prinSeries_nonneg {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    let Z : PowerSeries ℚ := PowerSeries.lagrangeSeries (invOneSubSeries (k : ℚ))
      (isUnit_constantCoeff_invOneSubSeries _)
    0 ≤ ((PowerSeries.coeff n Z : ℚ) : ℝ) := by
  intro Z
  have hk0 : 0 < k := by omega
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_lagrangeSeries]
    simp
  | succ m =>
    rw [coeff_lagrangeSeries_invOneSub_nat_eq_mul_fussCatalan (Nat.succ_pos m) hk0]
    exact mul_nonneg (Nat.cast_nonneg _)
      (fussCatalanCoeff_pos (Nat.mul_pos (Nat.succ_pos m) hk0) hk0).le

private lemma principal_series_rel {k : ℕ} (hk : 2 ≤ k) (s : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ)))) :
    let Z : PowerSeries ℚ := PowerSeries.lagrangeSeries (invOneSubSeries (k : ℚ))
      (isUnit_constantCoeff_invOneSubSeries _)
    let a : ℕ → ℚ := fun n ↦ PowerSeries.coeff n Z
    Summable (fun n : ℕ ↦ (a n : ℝ) * s ^ n) ∧
      (∑' n : ℕ, (a n : ℝ) * s ^ n) * (1 - ∑' n : ℕ, (a n : ℝ) * s ^ n) ^ k = s := by
  intro Z a
  have hk1 : 1 ≤ k := by omega
  let τ : ℝ := (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ)))
  have ha_nonneg : ∀ n, 0 ≤ (a n : ℝ) := coeff_prinSeries_nonneg hk
  have hsum_τ : Summable (fun n : ℕ ↦ (a n : ℝ) * τ ^ n) := by
    have h0 := (summable_principalRoot_series hk).mul_left (k : ℝ)
    rw [← summable_nat_add_iff 1]
    refine h0.congr fun m ↦ ?_
    dsimp [a, Z, τ]
    rw [coeff_lagrangeSeries_invOneSub_nat_eq_mul_fussCatalan (Nat.succ_pos m) hk1,
      Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow, div_eq_mul_inv]
    ring
  have hsum_pos : Summable (fun n : ℕ ↦ (a n : ℝ) * s ^ n) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (ha_nonneg n) (pow_nonneg hs0 n))
      (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hs1 n) (ha_nonneg n)) hsum_τ
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖(a n : ℝ) * s ^ n‖) :=
    hsum_pos.congr fun n ↦
      (Real.norm_of_nonneg (mul_nonneg (ha_nonneg n) (pow_nonneg hs0 n))).symm
  set y : ℝ := ∑' n : ℕ, (a n : ℝ) * s ^ n
  have hmk_Z : PowerSeries.mk a = Z := by ext; simp [a]
  have hpoly_ps : (PowerSeries.mk a) * (1 - PowerSeries.mk a) ^ k = PowerSeries.X := by
    rw [hmk_Z]; exact lagrangeSeries_invOneSub_nat_poly k
  obtain ⟨h1_eq, h1_sum⟩ := one_sub_series_eval a s hnorm_sum
  obtain ⟨hpow_eq, hpow_sum⟩ :=
    eval_formal_series_pow (fun n ↦ PowerSeries.coeff n (1 - PowerSeries.mk a)) s h1_sum k
  have hmk_sub : PowerSeries.mk (fun n ↦ PowerSeries.coeff n (1 - PowerSeries.mk a)) =
      1 - PowerSeries.mk a := by ext; simp
  rw [hmk_sub] at hpow_eq hpow_sum
  rw [h1_eq] at hpow_eq
  have hprod_eval := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnorm_sum hpow_sum
  have hanti :
      (fun n : ℕ ↦ ∑ ij ∈ Finset.antidiagonal n,
        ((a ij.1 : ℝ) * s ^ ij.1) *
          (((PowerSeries.coeff ij.2 ((1 - PowerSeries.mk a) ^ k) : ℚ) : ℝ) * s ^ ij.2)) =
        fun n : ℕ ↦ if n = 1 then s else 0 := by
    ext n
    have hcoeff_n :
        ((PowerSeries.coeff n (PowerSeries.mk a * (1 - PowerSeries.mk a) ^ k) : ℚ) : ℝ) * s ^ n =
          if n = 1 then s else 0 := by
      rw [hpoly_ps]
      rcases n with _ | _ | m <;> simp [PowerSeries.coeff_X]
    rw [← hcoeff_n, PowerSeries.coeff_mul, Rat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hij_eq : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
    push_cast; simp only [PowerSeries.coeff_mk]; rw [← hij_eq, pow_add]; ring
  rw [hanti, tsum_ite_eq, ← hpow_eq] at hprod_eval
  exact ⟨hsum_pos, by simpa [y] using hprod_eval⟩

private lemma principalRoot_eq_two_mul_one_sub {k : ℕ} (hk : 2 ≤ k) :
    let Z : PowerSeries ℚ := PowerSeries.lagrangeSeries (invOneSubSeries (k : ℚ))
      (isUnit_constantCoeff_invOneSubSeries _)
    let τ : ℝ := (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ)))
    principalRoot k = 2 * (1 - ∑' n : ℕ, ((PowerSeries.coeff n Z : ℚ) : ℝ) * τ ^ n) := by
  intro Z τ
  have hk1 : 1 ≤ k := by omega
  have ha0 : PowerSeries.coeff 0 Z = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_lagrangeSeries]
  have hsum_τ : Summable (fun n : ℕ ↦ ((PowerSeries.coeff n Z : ℚ) : ℝ) * τ ^ n) := by
    have h := (principal_series_rel hk τ (by positivity) le_rfl).1
    dsimp only at h
    exact h
  have hy_shift :
      (∑' n : ℕ, ((PowerSeries.coeff n Z : ℚ) : ℝ) * τ ^ n) =
        ∑' m : ℕ, ((PowerSeries.coeff (m + 1) Z : ℚ) : ℝ) * τ ^ (m + 1) := by
    rw [Summable.tsum_eq_zero_add hsum_τ, ha0, Rat.cast_zero, zero_mul, zero_add]
  rw [principalRoot_def, hy_shift]
  have hterm :
      (fun m : ℕ ↦ ((PowerSeries.coeff (m + 1) Z : ℚ) : ℝ) * τ ^ (m + 1)) =
        fun m : ℕ ↦ (k : ℝ) *
          (fussCatalanCoeff ((m + 1) * k) k / (2 : ℝ) ^ ((m + 1) * (k + 1))) := by
    ext m
    dsimp [Z, τ]
    rw [coeff_lagrangeSeries_invOneSub_nat_eq_mul_fussCatalan (Nat.succ_pos m) hk1,
      Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow, div_eq_mul_inv]
    ring
  rw [hterm, tsum_mul_left]; ring

/-- Principal root location bounds (eq. (3.3) of `arXiv:2410.07922v4`):
$2 - 2^{1-k} < \zeta_0 < 2 - 2^{-k}$ for every $k \ge 2$. -/
theorem principalRoot_bounds {k : ℕ} (hk : 2 ≤ k) :
    2 - 1 / (2 : ℝ) ^ (k - 1) < principalRoot k ∧ principalRoot k < 2 - 1 / (2 : ℝ) ^ k := by
  have hk1 : 1 ≤ k := by omega
  have hsum := summable_principalRoot_series hk
  let f : ℕ → ℝ := fun m ↦ fussCatalanCoeff ((m + 1) * k) k / (2 : ℝ) ^ ((m + 1) * (k + 1))
  have hf_pos : ∀ m, 0 < f m := fun m ↦
    div_pos (fussCatalanCoeff_pos (Nat.mul_pos (Nat.succ_pos m) hk1) hk1) (by positivity)
  have hf0 : f 0 = 1 / ((k : ℝ) * (2 : ℝ) ^ (k + 1)) := by
    dsimp [f]
    rw [fussCatalanCoeff_mul_eq_choose le_rfl hk1, one_mul, one_mul]
    simp only [mul_one, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, div_div]
  have hlt_tsum : f 0 < ∑' m : ℕ, f m := by
    rw [Summable.tsum_eq_zero_add hsum,
      Summable.tsum_eq_zero_add ((summable_nat_add_iff 1).mpr hsum)]
    have hnonneg : 0 ≤ ∑' m : ℕ, f (m + 2) := tsum_nonneg fun m ↦ (hf_pos (m + 2)).le
    linarith [hf_pos 1]
  have hupper : principalRoot k < 2 - 1 / (2 : ℝ) ^ k := by
    rw [principalRoot_def]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have h1 : 2 * (k : ℝ) * f 0 = 1 / (2 : ℝ) ^ k := by
      rw [hf0, pow_succ]; field_simp [hk_pos.ne']
    nlinarith [show 0 < (k : ℝ) from hk_pos]
  let Z : PowerSeries ℚ := PowerSeries.lagrangeSeries (invOneSubSeries (k : ℚ))
    (isUnit_constantCoeff_invOneSubSeries _)
  let a : ℕ → ℚ := fun n ↦ PowerSeries.coeff n Z
  have ha0 : a 0 = 0 := by
    dsimp [a]
    rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_lagrangeSeries]
  let τ : ℝ := (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ)))
  have hτ_pos : 0 < τ := by positivity
  have hτ_eq : τ = 1 / (2 : ℝ) ^ (k + 1) := by
    dsimp [τ]; rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div]
  have ha_nonneg : ∀ n, 0 ≤ (a n : ℝ) := coeff_prinSeries_nonneg hk
  let g : ℝ → ℝ := fun s ↦ ∑' n : ℕ, (a n : ℝ) * s ^ n
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) τ) := by
    refine continuousOn_tsum (u := fun n ↦ (a n : ℝ) * τ ^ n)
      (fun n ↦ (continuous_const.mul (continuous_pow n)).continuousOn)
      (principal_series_rel hk τ hτ_pos.le le_rfl).1 (fun n s hs ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (ha_nonneg n) (pow_nonneg hs.1 n))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2 n) (ha_nonneg n)
  have hg0 : g 0 = 0 := by
    dsimp [g]
    have h0 : (fun n : ℕ ↦ (a n : ℝ) * (0 : ℝ) ^ n) = fun _ ↦ 0 := by
      ext n; cases n <;> simp [ha0]
    rw [h0, tsum_zero]
  have htarget_gt : τ < (1 / (2 : ℝ) ^ k) * (1 - 1 / (2 : ℝ) ^ k) ^ k := by
    have hpow_gt : (1 / 2 : ℝ) < (1 - 1 / (2 : ℝ) ^ k) ^ k := by
      rcases eq_or_lt_of_le hk with rfl | hk3
      · norm_num
      · have h2k : ∀ n : ℕ, 3 ≤ n → 2 * n < 2 ^ n := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base => norm_num
          | succ m hm ih => rw [pow_succ']; omega
        have hk_lt : (k : ℝ) / (2 : ℝ) ^ k < 1 / 2 := by
          rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
          have : (2 : ℝ) * (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast h2k k hk3
          linarith
        have hbern : 1 - (k : ℝ) / (2 : ℝ) ^ k ≤ (1 - 1 / (2 : ℝ) ^ k) ^ k := by
          have h1 : 1 + (k : ℝ) * (-(1 / (2 : ℝ) ^ k)) ≤ (1 + (-(1 / (2 : ℝ) ^ k))) ^ k := by
            refine one_add_mul_le_pow ?_ k
            have : 1 / (2 : ℝ) ^ k ≤ 1 :=
              div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)
            linarith
          rwa [show 1 + (k : ℝ) * (-(1 / (2 : ℝ) ^ k)) = 1 - (k : ℝ) / (2 : ℝ) ^ k by ring,
            show 1 + (-(1 / (2 : ℝ) ^ k)) = 1 - 1 / (2 : ℝ) ^ k by ring] at h1
        linarith
    rw [show τ = (1 / (2 : ℝ) ^ k) * (1 / 2 : ℝ) by rw [hτ_eq, pow_succ]; ring]
    exact mul_lt_mul_of_pos_left hpow_gt (by positivity)
  have hg_lt : g τ < 1 / (2 : ℝ) ^ k := by
    by_contra hge
    push Not at hge
    have hmem : 1 / (2 : ℝ) ^ k ∈ Set.Icc (g 0) (g τ) := ⟨by rw [hg0]; positivity, hge⟩
    obtain ⟨s, hs, hgs_eq⟩ := intermediate_value_Icc hτ_pos.le hg_cont hmem
    have hrel := (principal_series_rel hk s hs.1 hs.2).2
    change g s * (1 - g s) ^ k = s at hrel
    rw [hgs_eq] at hrel
    linarith [hs.2]
  have hy_eq : principalRoot k = 2 * (1 - g τ) := principalRoot_eq_two_mul_one_sub hk
  have hlower : 2 - 1 / (2 : ℝ) ^ (k - 1) < principalRoot k := by
    rw [hy_eq]
    have hpow_eq : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
    have h2_ne : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
    have hmul2 : 2 * (1 / (2 : ℝ) ^ k) = 1 / (2 : ℝ) ^ (k - 1) := by
      rw [hpow_eq]; field_simp [h2_ne]
    linarith
  exact ⟨hlower, hupper⟩

/-- `principalRoot k` is a root of `trinomialPoly k ℝ` ($B_k(\zeta_0) = 0$) for every $k \ge 2$. -/
theorem isRoot_principalRoot_trinomialPoly {k : ℕ} (hk : 2 ≤ k) :
    (trinomialPoly k ℝ).IsRoot (principalRoot k) := by
  let Z : PowerSeries ℚ := PowerSeries.lagrangeSeries (invOneSubSeries (k : ℚ))
    (isUnit_constantCoeff_invOneSubSeries _)
  let τ : ℝ := (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ)))
  set y : ℝ := ∑' n : ℕ, ((PowerSeries.coeff n Z : ℚ) : ℝ) * τ ^ n
  have hy_poly : y * (1 - y) ^ k = τ := (principal_series_rel hk τ (by positivity) le_rfl).2
  have hy_eq : principalRoot k = 2 * (1 - y) := principalRoot_eq_two_mul_one_sub hk
  simp only [Polynomial.IsRoot.def, trinomialPoly_def, eval_add, eval_sub, eval_pow, eval_mul,
    eval_ofNat, eval_X, eval_one, hy_eq]
  have hpow2 : (2 : ℝ) ^ (k + 1) * τ = 1 := by
    dsimp [τ]
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, mul_inv_cancel₀ (by positivity)]
  calc
    (2 * (1 - y)) ^ (k + 1) - 2 * (2 * (1 - y)) ^ k + 1
      = 1 - (2 : ℝ) ^ (k + 1) * (y * (1 - y) ^ k) := by rw [mul_pow, mul_pow, pow_succ']; ring
    _ = 1 - (2 : ℝ) ^ (k + 1) * τ := by rw [hy_poly]
    _ = 0 := by rw [hpow2, sub_self]

/-- `principalRoot k` is a root of `auxPoly k ℝ` ($A_k(\zeta_0) = 0$) for every $k \ge 2$. -/
theorem isRoot_principalRoot_auxPoly {k : ℕ} (hk : 2 ≤ k) :
    (auxPoly k ℝ).IsRoot (principalRoot k) := by
  have hB := isRoot_principalRoot_trinomialPoly hk
  rw [← X_sub_one_mul_auxPoly, Polynomial.IsRoot.def, eval_mul, eval_sub, eval_X, eval_one] at hB
  rcases mul_eq_zero.mp hB with h1 | hA
  · exfalso
    have hgt := (principalRoot_bounds hk).1
    have hge1 : (1 : ℝ) ≤ 2 - 1 / (2 : ℝ) ^ (k - 1) := by
      have : 1 / (2 : ℝ) ^ (k - 1) ≤ 1 :=
        div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)
      linarith
    linarith [sub_eq_zero.mp h1]
  · exact hA

/-- Analytic functional equation and absolute summability for the secondary Fuss-Catalan
Lagrange series $\sum a_n t^n$ on the closed disk $\|t\| \le 2^{-(k+1)/k}$. -/
theorem secondary_series_rel {k : ℕ} (hk : 2 ≤ k) (t : ℂ)
    (ht : ‖t‖ ≤ (2 : ℝ) ^ (-(((k : ℝ) + 1) / (k : ℝ)))) :
    let Z : PowerSeries ℚ := PowerSeries.lagrangeSeries (invOneSubSeries (1 / (k : ℚ)))
      (isUnit_constantCoeff_invOneSubSeries _)
    let a : ℕ → ℚ := fun n ↦ PowerSeries.coeff n Z
    Summable (fun n : ℕ ↦ ‖(a n : ℂ) * t ^ n‖) ∧
      (∑' n : ℕ, (a n : ℂ) * t ^ n) ^ k * (1 - ∑' n : ℕ, (a n : ℂ) * t ^ n) = t ^ k := by
  intro Z a
  have hk1 : 1 ≤ k := by omega
  have hnorm_0 : Summable (fun n : ℕ ↦ ‖(a n : ℂ) * t ^ n‖) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (summable_secondaryRoot_series hk 0).norm
    rw [norm_mul, norm_pow, norm_mul, norm_pow]
    dsimp [a, Z]
    rw [← Complex.ofReal_ratCast,
      coeff_lagrangeSeries_invOneSub_eq_fussCatalan (Nat.succ_pos m) hk1,
      Complex.norm_real, Real.norm_of_nonneg (fussCatalanCoeff_pos (by omega) hk1).le,
      norm_secBase]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg t) ht (m + 1))
      (fussCatalanCoeff_pos (by omega) hk1).le
  set w : ℂ := ∑' n : ℕ, (a n : ℂ) * t ^ n
  have hmk_Z : PowerSeries.mk a = Z := by ext; simp [a]
  have hpoly_ps :
      (PowerSeries.mk a) ^ k * (1 - PowerSeries.mk a) = PowerSeries.X ^ k := by
    rw [hmk_Z]; exact lagrangeSeries_invOneSub_div_poly hk1
  obtain ⟨hpow_eq, hpow_sum⟩ := eval_formal_series_pow a t hnorm_0 k
  obtain ⟨h1_eq, h1_sum⟩ := one_sub_series_eval a t hnorm_0
  have hprod_eval := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hpow_sum h1_sum
  have hanti :
      (fun n : ℕ ↦ ∑ ij ∈ Finset.antidiagonal n,
        (((PowerSeries.coeff ij.1 ((PowerSeries.mk a) ^ k) : ℚ) : ℂ) * t ^ ij.1) *
          (((PowerSeries.coeff ij.2 (1 - PowerSeries.mk a) : ℚ) : ℂ) * t ^ ij.2)) =
        fun n : ℕ ↦ if n = k then t ^ k else 0 := by
    ext n
    have hcoeff_n :
        ((PowerSeries.coeff n ((PowerSeries.mk a) ^ k * (1 - PowerSeries.mk a)) : ℚ) : ℂ) * t ^ n =
          if n = k then t ^ k else 0 := by
      rw [hpoly_ps, PowerSeries.coeff_X_pow]
      split_ifs with hnk <;> simp [hnk]
    rw [← hcoeff_n, PowerSeries.coeff_mul, Rat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hij_eq : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
    push_cast; rw [← hij_eq, pow_add]; ring
  rw [hanti, tsum_ite_eq, ← hpow_eq, h1_eq] at hprod_eval
  exact ⟨hnorm_0, by simpa [w] using hprod_eval⟩

/-- Each `secondaryRoot k j` ($j \in \mathbb{N}$) is a root of `trinomialPoly k ℂ` for $k \ge 2$. -/
theorem isRoot_secondaryRoot_trinomialPoly {k : ℕ} (hk : 2 ≤ k) (j : ℕ) :
    (trinomialPoly k ℂ).IsRoot (secondaryRoot k j) := by
  let Z : PowerSeries ℚ := PowerSeries.lagrangeSeries (invOneSubSeries (1 / (k : ℚ)))
    (isUnit_constantCoeff_invOneSubSeries _)
  let a : ℕ → ℚ := fun n ↦ PowerSeries.coeff n Z
  have ha0 : a 0 = 0 := by
    dsimp [a]
    rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_lagrangeSeries]
  let t : ℂ := Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (k : ℂ)) /
    (2 : ℂ) ^ (((k : ℂ) + 1) / (k : ℂ))
  obtain ⟨hnorm_0, hw_poly⟩ := secondary_series_rel hk t (norm_secBase k j).le
  have hsum_a : Summable (fun n : ℕ ↦ (a n : ℂ) * t ^ n) := hnorm_0.of_norm
  set w : ℂ := ∑' n : ℕ, (a n : ℂ) * t ^ n
  have hw_eq : secondaryRoot k j = 2 * w := by
    have hw_shift : w = ∑' m : ℕ, (a (m + 1) : ℂ) * t ^ (m + 1) := by
      dsimp [w]; rw [Summable.tsum_eq_zero_add hsum_a, ha0, Rat.cast_zero, zero_mul, zero_add]
    rw [secondaryRoot_def, hw_shift]
    refine congrArg (2 * ·) (tsum_congr fun m ↦ ?_)
    dsimp [a, Z, t]
    rw [← Complex.ofReal_ratCast,
      coeff_lagrangeSeries_invOneSub_eq_fussCatalan (Nat.succ_pos m) (by omega)]
  have htk : t ^ k = ((2 : ℂ) ^ (k + 1))⁻¹ := by
    dsimp [t]
    rw [div_pow, ← Complex.exp_nat_mul]
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hexp1 : (k : ℂ) * (2 * Real.pi * Complex.I * (j : ℂ) / (k : ℂ)) =
        (j : ℕ) * (2 * Real.pi * Complex.I) := by field_simp [hk_ne]
    rw [hexp1, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, one_div]
    rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0), ← Complex.exp_nat_mul]
    have hexp2 : (k : ℂ) * (Complex.log 2 * (((k : ℂ) + 1) / (k : ℂ))) =
        Complex.log 2 * ((k + 1 : ℕ) : ℂ) := by push_cast; field_simp [hk_ne]
    rw [hexp2, ← Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_natCast]
  rw [Polynomial.IsRoot.def, trinomialPoly_def, eval_add, eval_sub, eval_pow, eval_mul,
    eval_ofNat, eval_pow, eval_X, eval_one, hw_eq]
  have hpow2 : (2 : ℂ) ^ (k + 1) * t ^ k = 1 := by
    rw [htk, mul_inv_cancel₀ (pow_ne_zero _ (by norm_num))]
  calc
    (2 * w) ^ (k + 1) - 2 * (2 * w) ^ k + 1
      = 1 - (2 : ℂ) ^ (k + 1) * (w ^ k * (1 - w)) := by rw [mul_pow, mul_pow, pow_succ']; ring
    _ = 1 - (2 : ℂ) ^ (k + 1) * t ^ k := by rw [hw_poly]
    _ = 0 := by rw [hpow2, sub_self]

/-- Value of the $j = 0$ secondary Fuss-Catalan series: `secondaryRoot k 0 = 1` for $k \ge 2$. -/
theorem secondaryRoot_zero_eq_one {k : ℕ} (hk : 2 ≤ k) :
    secondaryRoot k 0 = 1 := by
  let Z : PowerSeries ℚ := PowerSeries.lagrangeSeries (invOneSubSeries (1 / (k : ℚ)))
    (isUnit_constantCoeff_invOneSubSeries _)
  let a : ℕ → ℚ := fun n ↦ PowerSeries.coeff n Z
  have ha0 : a 0 = 0 := by
    dsimp [a]
    rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_lagrangeSeries]
  let r : ℝ := (2 : ℝ) ^ (-(((k : ℝ) + 1) / (k : ℝ)))
  have hr_pos : 0 < r := by positivity
  have ha_nonneg : ∀ n, 0 ≤ (a n : ℝ) := fun n ↦ by
    cases n with
    | zero => simp [ha0]
    | succ m =>
      dsimp [a, Z]
      rw [coeff_lagrangeSeries_invOneSub_eq_fussCatalan (Nat.succ_pos m) (by omega)]
      exact (fussCatalanCoeff_pos (by omega) (by omega)).le
  have hrk_eq : r ^ k = (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ))) := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hexp : -(((k : ℝ) + 1) / (k : ℝ)) * (k : ℝ) = -(((k + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp [hk_ne]
    rw [hexp]
  have hsum_r : Summable (fun n : ℕ ↦ (a n : ℝ) * r ^ n) := by
    obtain ⟨hnorm, _⟩ := secondary_series_rel hk (r : ℂ)
      (by rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le])
    refine hnorm.congr fun n ↦ ?_
    change ‖((a n : ℚ) : ℂ) * (r : ℂ) ^ n‖ = (a n : ℝ) * r ^ n
    rw [norm_mul, norm_pow, ← Complex.ofReal_ratCast, Complex.norm_real,
      Real.norm_of_nonneg (ha_nonneg n), Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  let g : ℝ → ℝ := fun s ↦ 2 * ∑' n : ℕ, (a n : ℝ) * s ^ n
  have hg_rel : ∀ s ∈ Set.Icc (0 : ℝ) r, (g s / 2) ^ k * (1 - g s / 2) = s ^ k := by
    intro s hs
    have hs_norm : ‖(s : ℂ)‖ ≤ r := by
      rw [Complex.norm_real, Real.norm_of_nonneg hs.1]; exact hs.2
    obtain ⟨_, hrel⟩ := secondary_series_rel hk (s : ℂ) hs_norm
    have hcast : ((∑' n : ℕ, (a n : ℝ) * s ^ n : ℝ) : ℂ) =
        ∑' n : ℕ, (a n : ℂ) * (s : ℂ) ^ n := by
      rw [Complex.ofReal_tsum]; refine tsum_congr fun n ↦ by push_cast; rfl
    have hre := congrArg Complex.re hrel
    rw [← hcast] at hre
    norm_cast at hre
    simpa [show g s / 2 = ∑' n : ℕ, (a n : ℝ) * s ^ n by dsimp [g]; ring] using hre
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) r) := by
    refine ContinuousOn.mul continuousOn_const ?_
    refine continuousOn_tsum (u := fun n ↦ (a n : ℝ) * r ^ n)
      (fun n ↦ (continuous_const.mul (continuous_pow n)).continuousOn) hsum_r fun n s hs ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (ha_nonneg n) (pow_nonneg hs.1 n))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2 n) (ha_nonneg n)
  have hg0 : g 0 = 0 := by
    dsimp [g]
    have h0 : (fun n : ℕ ↦ (a n : ℝ) * (0 : ℝ) ^ n) = fun _ ↦ 0 := by
      ext n; cases n <;> simp [ha0]
    rw [h0, tsum_zero, mul_zero]
  have hgr_le_one : g r ≤ 1 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨s, hs, hgs_eq⟩ :=
      intermediate_value_Icc hr_pos.le hg_cont ⟨by linarith, hgt.le⟩
    have hpoly := hg_rel s hs
    rw [hgs_eq] at hpoly
    have hsk_eq : s ^ k = (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ))) := by
      have h1 : ((1 : ℝ) / 2) ^ k * (1 - 1 / 2) = (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ))) := by
        rw [one_div_pow, Real.rpow_neg zero_le_two, Real.rpow_natCast, pow_succ]
        field_simp; ring
      linarith
    have hsr_eq : s = r := (pow_left_inj₀ hs.1 hr_pos.le (by omega)).mp (hsk_eq.trans hrk_eq.symm)
    subst hsr_eq; linarith
  have hgr_eq_one : g r = 1 := by
    have hpoly := hg_rel r ⟨hr_pos.le, le_rfl⟩
    rw [hrk_eq] at hpoly
    have hgr_nonneg : 0 ≤ g r := mul_nonneg zero_le_two
      (tsum_nonneg fun n ↦ mul_nonneg (ha_nonneg n) (pow_nonneg hr_pos.le n))
    by_contra hne
    have hlt : g r < 1 := lt_of_le_of_ne hgr_le_one hne
    set u : ℝ := g r
    have hber : u ^ k * (2 - u) < 1 := by
      have h3 : u * (2 - u) < 1 := by nlinarith [sq_pos_of_pos (sub_pos.mpr hlt)]
      have huk_le : u ^ (k - 1) ≤ 1 := pow_le_one₀ hgr_nonneg hlt.le
      calc
        u ^ k * (2 - u) = u ^ (k - 1) * (u * (2 - u)) := by
          conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ k by omega), pow_succ]
          ring
        _ ≤ 1 * (u * (2 - u)) := mul_le_mul_of_nonneg_right huk_le (by nlinarith)
        _ < 1 := by linarith
    have heq1 : (g r / 2) ^ k * (1 - g r / 2) = (u ^ k * (2 - u)) * (1 / 2 : ℝ) ^ (k + 1) := by
      dsimp [u]; rw [div_pow, one_div_pow, pow_succ]; field_simp
    have hhalf_eq : (1 / 2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ))) := by
      rw [one_div_pow, Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div]
    rw [hhalf_eq] at heq1
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ))) by positivity]
  have hsec0 : secondaryRoot k 0 = (g r : ℂ) := by
    have hshift : g r = 2 * ∑' m : ℕ, (a (m + 1) : ℝ) * r ^ (m + 1) := by
      dsimp [g]; rw [Summable.tsum_eq_zero_add hsum_r]; simp [ha0]
    rw [secondaryRoot_def, hshift, Complex.ofReal_mul, Complex.ofReal_tsum]
    refine congrArg (2 * ·) (tsum_congr fun m ↦ ?_)
    push_cast
    change (fussCatalanCoeff (m + 1) k : ℂ) *
        (Complex.exp (2 * Real.pi * Complex.I * (0 : ℂ) / (k : ℂ)) /
          (2 : ℂ) ^ (((k : ℂ) + 1) / (k : ℂ))) ^ (m + 1) =
      ((PowerSeries.coeff (m + 1) Z : ℚ) : ℂ) * (r : ℂ) ^ (m + 1)
    dsimp [Z]
    rw [← Complex.ofReal_ratCast,
      coeff_lagrangeSeries_invOneSub_eq_fussCatalan (Nat.succ_pos m) (by omega)]
    dsimp [r]
    simp only [mul_zero, zero_div, Complex.exp_zero, one_div]
    congr 1
    rw [Real.rpow_neg zero_le_two, Complex.ofReal_inv, cpow_two_succ_div]
  rw [hsec0, hgr_eq_one, Complex.ofReal_one]

/-- Strict unit-disk upper bound $\|\zeta_j\| < 1$ for every secondary root $1 \le j \le k - 1$
and $k \ge 2$ (eq. (3.4) of `arXiv:2410.07922v4`). -/
theorem norm_secondaryRoot_lt_one {k j : ℕ} (hk : 2 ≤ k) (hj0 : 1 ≤ j) (hjk : j < k) :
    ‖secondaryRoot k j‖ < 1 := by
  let t : ℂ := Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (k : ℂ)) /
    (2 : ℂ) ^ (((k : ℂ) + 1) / (k : ℂ))
  let u : ℕ → ℂ := fun n ↦ (fussCatalanCoeff (n + 1) k : ℂ) * t ^ (n + 1)
  have hsum_u : Summable u := summable_secondaryRoot_series hk j
  have hsum_norm : Summable (fun n ↦ ‖u n‖) := hsum_u.norm
  have hnorm_sum_eq : 2 * ∑' n : ℕ, ‖u n‖ = 1 := by
    have h0 := congrArg Complex.re (secondaryRoot_zero_eq_one hk)
    rw [secondaryRoot_def] at h0
    have hterm : (fun n : ℕ ↦ ‖u n‖) = fun n : ℕ ↦
        ((fussCatalanCoeff (n + 1) k : ℂ) *
          (Complex.exp (2 * Real.pi * Complex.I * ((0 : ℕ) : ℂ) / (k : ℂ)) /
            (2 : ℂ) ^ (((k : ℂ) + 1) / (k : ℂ))) ^ (n + 1)).re := by
      ext n
      dsimp [u]
      rw [norm_mul, norm_pow, norm_secBase, Complex.norm_real,
        Real.norm_of_nonneg (fussCatalanCoeff_pos (by omega) (by omega)).le]
      simp only [Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, one_div]
      rw [cpow_two_succ_div, ← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re, Real.rpow_neg zero_le_two]
    rw [hterm, ← Complex.re_tsum (summable_secondaryRoot_series hk 0)]
    simpa using h0
  have hsplit_u : ∑' n : ℕ, u n = u 0 + (u 1 + ∑' n : ℕ, u (n + 2)) := by
    rw [Summable.tsum_eq_zero_add hsum_u,
      Summable.tsum_eq_zero_add ((summable_nat_add_iff 1).mpr hsum_u)]
  have hsplit_n : ∑' n : ℕ, ‖u n‖ = ‖u 0‖ + (‖u 1‖ + ∑' n : ℕ, ‖u (n + 2)‖) := by
    rw [Summable.tsum_eq_zero_add hsum_norm,
      Summable.tsum_eq_zero_add ((summable_nat_add_iff 1).mpr hsum_norm)]
  have hstrict : ‖u 0 + u 1‖ < ‖u 0‖ + ‖u 1‖ := by
    have hb1 : fussCatalanCoeff 1 k = 1 := fussCatalanCoeff_one (by omega)
    set b2 : ℝ := fussCatalanCoeff 2 k
    have hb2_pos : 0 < b2 := fussCatalanCoeff_pos (by omega) (by omega)
    have ht_ne : t ≠ 0 := by
      dsimp [t]
      refine div_ne_zero (Complex.exp_ne_zero _) ?_
      rw [Complex.cpow_def_of_ne_zero (by norm_num)]
      exact Complex.exp_ne_zero _
    have hu0_eq : u 0 = t := by simp [u, hb1]
    have hu1_eq : u 1 = t * ((b2 : ℂ) * t) := by dsimp [u, b2]; ring
    conv_lhs => rw [hu0_eq, hu1_eq, ← mul_one_add, norm_mul]
    conv_rhs =>
      rw [hu0_eq, hu1_eq, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb2_pos.le]
    have hr_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht_ne
    have hlt_one : ‖1 + (b2 : ℂ) * t‖ < 1 + b2 * ‖t‖ := by
      have hsq : ‖1 + (b2 : ℂ) * t‖ ^ 2 < (1 + b2 * ‖t‖) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.one_im, Complex.mul_im,
          zero_add]
        have hnorm_sq : t.re ^ 2 + t.im ^ 2 = ‖t‖ ^ 2 := by
          rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, sq]
        have hre_lt : t.re < ‖t‖ := by
          have harg_j : (2 * Real.pi * Complex.I * (j : ℂ) / (k : ℂ)) =
              ((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          set d : ℝ := (2 : ℝ) ^ (((k : ℝ) + 1) / (k : ℝ))
          have hd_pos : 0 < d := by positivity
          have ht_re : t.re = Real.cos (2 * Real.pi * (j : ℝ) / (k : ℝ)) / d := by
            dsimp [t, d]
            rw [harg_j, cpow_two_succ_div, Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re]
          have ht_norm : ‖t‖ = 1 / d := by
            dsimp [t, d]
            rw [harg_j, cpow_two_succ_div, norm_div, Complex.norm_exp_ofReal_mul_I,
              Complex.norm_real, Real.norm_of_nonneg hd_pos.le]
          rw [ht_re, ht_norm, div_lt_div_iff_of_pos_right hd_pos]
          set θ : ℝ := 2 * Real.pi * (j : ℝ) / (k : ℝ)
          have hθ_pos : 0 < θ := by positivity
          have hθ_lt : θ < 2 * Real.pi := by
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ))]
            have hjk_r : (j : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hjk
            nlinarith [Real.pi_pos]
          rcases le_total θ Real.pi with hle | hge
          · calc
              Real.cos θ < Real.cos 0 := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
                ⟨hθ_pos.le, hle⟩ hθ_pos
              _ = 1 := Real.cos_zero
          · calc
              Real.cos θ = Real.cos (2 * Real.pi - θ) := (Real.cos_two_pi_sub θ).symm
              _ < Real.cos 0 := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
                ⟨by linarith, by linarith⟩ (by linarith)
              _ = 1 := Real.cos_zero
        nlinarith [sq_nonneg t.im, sq_nonneg b2]
      nlinarith [norm_nonneg (1 + (b2 : ℂ) * t), mul_nonneg hb2_pos.le hr_pos.le]
    nlinarith
  have htail_le : ‖∑' n : ℕ, u (n + 2)‖ ≤ ∑' n : ℕ, ‖u (n + 2)‖ :=
    norm_tsum_le_tsum_norm ((summable_nat_add_iff 2).mpr hsum_norm)
  have htotal_lt : ‖∑' n : ℕ, u n‖ < ∑' n : ℕ, ‖u n‖ := by
    rw [hsplit_u, hsplit_n]
    calc
      ‖u 0 + (u 1 + ∑' n : ℕ, u (n + 2))‖
        = ‖(u 0 + u 1) + ∑' n : ℕ, u (n + 2)‖ := by ring_nf
      _ ≤ ‖u 0 + u 1‖ + ‖∑' n : ℕ, u (n + 2)‖ := norm_add_le _ _
      _ < (‖u 0‖ + ‖u 1‖) + ∑' n : ℕ, ‖u (n + 2)‖ := by linarith
      _ = ‖u 0‖ + (‖u 1‖ + ∑' n : ℕ, ‖u (n + 2)‖) := by ring
  rw [secondaryRoot_def, norm_mul, Complex.norm_ofNat]
  linarith

/-- Each secondary root $\zeta_j$ ($1 \le j \le k - 1$) is a root of `auxPoly k ℂ` for $k \ge 2$. -/
theorem isRoot_secondaryRoot_auxPoly {k j : ℕ} (hk : 2 ≤ k) (hj0 : 1 ≤ j) (hjk : j < k) :
    (auxPoly k ℂ).IsRoot (secondaryRoot k j) := by
  have hB := isRoot_secondaryRoot_trinomialPoly hk j
  rw [← X_sub_one_mul_auxPoly, Polynomial.IsRoot.def, eval_mul, eval_sub, eval_X, eval_one] at hB
  rcases mul_eq_zero.mp hB with h1 | hA
  · exfalso
    have hlt := norm_secondaryRoot_lt_one hk hj0 hjk
    rw [sub_eq_zero.mp h1, norm_one] at hlt
    exact lt_irrefl 1 hlt
  · exact hA

/-- Every `fibRoot k j` ($j : \mathrm{Fin}\,k$) is a root of `auxPoly k ℂ` for $k \ge 2$. -/
theorem isRoot_fibRoot_auxPoly {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    (auxPoly k ℂ).IsRoot (fibRoot k j) := by
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
  · have h0 : j = ⟨0, by omega⟩ := Fin.ext hj0
    have hmap : (auxPoly k ℝ).map (algebraMap ℝ ℂ) = auxPoly k ℂ := by
      simp [auxPoly_def, Polynomial.map_sum]
    rw [h0, fibRoot_zero (by omega), Polynomial.IsRoot.def, ← hmap, Polynomial.eval_map]
    have hr := isRoot_principalRoot_auxPoly hk
    rw [Polynomial.IsRoot.def] at hr
    change (auxPoly k ℝ).eval₂ (algebraMap ℝ ℂ) ((algebraMap ℝ ℂ) (principalRoot k)) = 0
    rw [Polynomial.eval₂_at_apply, hr, map_zero]
  · rw [fibRoot_of_pos hjpos]
    exact isRoot_secondaryRoot_auxPoly hk hjpos j.isLt

end AnalyticEval

end Papers.arxiv_2410_07922
