module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi, "The number of real zeros of
   polynomials with constrained coefficients", arXiv:2409.09553,
   https://arxiv.org/abs/2409.09553. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2409_09553.Defs

import Mathlib.Analysis.Analytic.Polynomial
import Papers.arxiv_2409_09553.RadialCore

/-!
# Radial Interval and Disk Zero-Count Bounds

This module formalizes the real-interval and central-disk zero-count bounds (Lemmas 4.4–4.6) from
Section 4 of Tamás Erdélyi, *The number of real zeros of polynomials with constrained coefficients*
(`arXiv:2409.09553`), completely under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_09553.log_add_one_le_two_rpow_half`,
  `Papers.arxiv_2409_09553.exists_point_log_norm_ge_of_sSup_Icc`,
  `Papers.arxiv_2409_09553.norm_eval_le_of_norm_le_one_add`:
  logarithmic bound, compact-interval supremum witness extraction, and polynomial modulus bound on
  closed disks of radius `1 + t`.
* `Papers.arxiv_2409_09553.lemma_4_4`, `Papers.arxiv_2409_09553.lemma_4_5`,
  `Papers.arxiv_2409_09553.lemma_4_6`:
  real and central-disk zero-count bounds on `J_{n,M}`, `I_a`, and `closedBall 0 (1 / 4)`.

## Source correspondence

* `main.tex`:
  - Section 4 lines 168–238: `lemma_4_4`, `lemma_4_5`, `lemma_4_6`.
-/

public section

open Metric Set Polynomial

namespace Papers.arxiv_2409_09553

/-! ### Auxiliary analytic and elementary inequalities -/

private lemma log_add_one_le_two_sqrt {x : ℝ} (hx : 0 ≤ x) :
    Real.log (x + 1) ≤ 2 * Real.sqrt x := by
  have hx1 : 0 < x + 1 := by linarith
  have hs_pos : 0 < Real.sqrt (x + 1) := Real.sqrt_pos.mpr hx1
  have hs_le : Real.sqrt (x + 1) ≤ Real.sqrt x + 1 := by
    have hsq : Real.sqrt (x + 1) ^ 2 ≤ (Real.sqrt x + 1) ^ 2 := by
      rw [Real.sq_sqrt hx1.le]
      nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]
    nlinarith [Real.sqrt_nonneg (x + 1), Real.sqrt_nonneg x]
  have hlog_eq : Real.log (x + 1) = 2 * Real.log (Real.sqrt (x + 1)) := by
    conv_lhs => rw [← Real.sq_sqrt hx1.le]
    rw [Real.log_pow]
    ring
  have hlog_le : Real.log (Real.sqrt (x + 1)) ≤ Real.sqrt (x + 1) - 1 :=
    Real.log_le_sub_one_of_pos hs_pos
  linarith

/-- Elementary upper bound `Real.log (x + 1) ≤ 2 * x ^ (1 / 2 : ℝ)` for every `0 ≤ x`. -/
lemma log_add_one_le_two_rpow_half {x : ℝ} (hx : 0 ≤ x) :
    Real.log (x + 1) ≤ 2 * x ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  exact log_add_one_le_two_sqrt hx

/-- Witness extraction on a compact interval `Set.Icc a b`: given `a ≤ b`, `0 < B`, and a lower
bound `B ≤ sSup ((fun x : ℝ ↦ ‖P.eval (x : ℂ)‖) '' Set.Icc a b)`, there exists a point
`x₀ ∈ Set.Icc a b` where `P.eval (x₀ : ℂ) ≠ 0` and `Real.log B ≤ Real.log ‖P.eval (x₀ : ℂ)‖`. -/
lemma exists_point_log_norm_ge_of_sSup_Icc {P : ℂ[X]} {a b B : ℝ}
    (hab : a ≤ b) (hB_pos : 0 < B)
    (hsup : B ≤ sSup ((fun x : ℝ ↦ ‖P.eval (x : ℂ)‖) '' Set.Icc a b)) :
    ∃ x₀ ∈ Set.Icc a b, P.eval (x₀ : ℂ) ≠ 0 ∧ Real.log B ≤ Real.log ‖P.eval (x₀ : ℂ)‖ := by
  have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab
  have hcont : ContinuousOn (fun x : ℝ ↦ ‖P.eval (x : ℂ)‖) (Set.Icc a b) :=
    continuous_norm.comp_continuousOn
      (((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P).continuousOn).comp
        Complex.continuous_ofReal.continuousOn (fun _ _ ↦ Set.mem_univ _))
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  have hsup_le : sSup ((fun x : ℝ ↦ ‖P.eval (x : ℂ)‖) '' Set.Icc a b) ≤ ‖P.eval (x₀ : ℂ)‖ :=
    csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hx₀_max hx)
  have hB_le : B ≤ ‖P.eval (x₀ : ℂ)‖ := hsup.trans hsup_le
  have hnorm_pos : 0 < ‖P.eval (x₀ : ℂ)‖ := lt_of_lt_of_le hB_pos hB_le
  exact ⟨x₀, hx₀_mem, norm_pos_iff.mp hnorm_pos, Real.log_le_log hB_pos hB_le⟩

/-- Pointwise modulus bound `‖P.eval z‖ ≤ (n + 1 : ℝ) * M * (1 + t) ^ n` for a constrained
polynomial `P` (`IsConstrainedPoly n M P`) whenever `0 ≤ t` and `‖z‖ ≤ 1 + t`. -/
lemma norm_eval_le_of_norm_le_one_add {n : ℕ} {M t : ℝ} {P : ℂ[X]}
    (hP : IsConstrainedPoly n M P) (ht : 0 ≤ t) {z : ℂ} (hz : ‖z‖ ≤ 1 + t) :
    ‖P.eval z‖ ≤ (n + 1 : ℝ) * M * (1 + t) ^ n := by
  have hM0 : 0 ≤ M := zero_le_one.trans hP.one_le_bound
  have h1t : 1 ≤ 1 + t := by linarith
  have hrange : Finset.range (P.natDegree + 1) ⊆ Finset.range (n + 1) :=
    Finset.range_mono (Nat.succ_le_succ hP.natDegree_le)
  calc
    ‖P.eval z‖ = ‖∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * z ^ j‖ := by
      rw [eval_eq_sum_range]
    _ ≤ ∑ j ∈ Finset.range (P.natDegree + 1), ‖P.coeff j * z ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (n + 1), ‖P.coeff j * z ^ j‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hrange fun _ _ _ ↦ norm_nonneg _
    _ = ∑ j ∈ Finset.range (n + 1), ‖P.coeff j‖ * ‖z‖ ^ j := by simp [norm_pow]
    _ ≤ ∑ j ∈ Finset.range (n + 1), M * (1 + t) ^ n := by
      gcongr with j hj
      · exact hP.norm_coeff_le j
      · have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        calc
          ‖z‖ ^ j ≤ (1 + t) ^ j := pow_le_pow_left₀ (norm_nonneg z) hz j
          _ ≤ (1 + t) ^ n := pow_le_pow_right₀ h1t hj_le
    _ = (n + 1 : ℝ) * M * (1 + t) ^ n := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-! ### Section 4 Real-Interval and Disk Zero-Count Bounds (Lemmas 4.4–4.6) -/

/-- Real zero-count upper bound on `J_{n,M} = [1 - n ^ (-1 / 2) * (1 + log M) ^ (1 / 2), 1]`
when `1 ≤ M` and `1 + log M ≤ n`. -/
theorem lemma_4_4 :
    ∃ c₄ > 0, ∀ {n : ℕ} {M : ℝ} {P : ℂ[X]}, IsConstrainedPoly n M P →
      1 + Real.log M ≤ (n : ℝ) →
      (realZeroCountIn P
          (Set.Icc (1 - (n : ℝ) ^ (-(1 / 2 : ℝ)) * (1 + Real.log M) ^ (1 / 2 : ℝ)) 1) : ℝ) ≤
        c₄ * ((n : ℝ) * (1 + Real.log M)) ^ (1 / 2 : ℝ) := by
  obtain ⟨c₃, hc₃, hlem43⟩ := lemma_4_3
  refine ⟨(5 + 2 * c₃) / Real.log 2, by positivity, fun {n} {M} {P} hP hlog_le_n ↦ ?_⟩
  have hM : 1 ≤ M := hP.one_le_bound
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg hM
  have hL_ge1 : 1 ≤ 1 + Real.log M := by linarith
  have hL_pos : 0 < 1 + Real.log M := by linarith
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := hL_ge1.trans hlog_le_n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  set L : ℝ := 1 + Real.log M
  set r : ℝ := (n : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ (1 / 2 : ℝ)
  have hr_pos : 0 < r := mul_pos (Real.rpow_pos_of_pos hn_pos _) (Real.rpow_pos_of_pos hL_pos _)
  have hr_le1 : r ≤ 1 := by
    have hL_rpow : L ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hL_pos.le hlog_le_n (by norm_num)
    calc
      r = (n : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ (1 / 2 : ℝ) := rfl
      _ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hL_rpow (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (-(1 / 2 : ℝ) + (1 / 2 : ℝ)) := (Real.rpow_add hn_pos _ _).symm
      _ = 1 := by norm_num
  set a : ℝ := (4 / 5 : ℝ) * r
  have ha_mem : a ∈ Set.Ioc 0 (4 / 5) := ⟨by positivity, by dsimp [a]; linarith⟩
  have h5a4 : 5 * a / 4 = r := by dsimp [a]; ring
  have hB_pos : 0 < (Real.exp 1 * M) ^ (-c₃ / a) :=
    Real.rpow_pos_of_pos (mul_pos (Real.exp_pos 1) hM_pos) _
  obtain ⟨x₀, hx₀_mem, hx₀_ne, hx₀_log⟩ := exists_point_log_norm_ge_of_sSup_Icc
    (by linarith [ha_mem.1] : 1 - 5 * a / 4 ≤ 1 - a) hB_pos (hlem43 hP ha_mem)
  have hlogB_eq : Real.log ((Real.exp 1 * M) ^ (-c₃ / a)) =
      -(5 / 4 : ℝ) * c₃ * ((n : ℝ) * L) ^ (1 / 2 : ℝ) := by
    rw [Real.log_rpow (mul_pos (Real.exp_pos 1) hM_pos),
      Real.log_mul (Real.exp_pos 1).ne' hM_pos.ne', Real.log_exp]
    have ha_inv : a⁻¹ = (5 / 4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) * L ^ (-(1 / 2 : ℝ)) := by
      dsimp [a, r]
      rw [mul_inv, mul_inv, ← Real.rpow_neg hn_pos.le, neg_neg, ← Real.rpow_neg hL_pos.le]
      norm_num
      ring
    have hL_split : L ^ (-(1 / 2 : ℝ)) * L = L ^ (1 / 2 : ℝ) := by
      calc
        L ^ (-(1 / 2 : ℝ)) * L = L ^ (-(1 / 2 : ℝ)) * L ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = L ^ (-(1 / 2 : ℝ) + 1) := (Real.rpow_add hL_pos _ _).symm
        _ = L ^ (1 / 2 : ℝ) := by norm_num
    calc
      (-c₃ / a) * (1 + Real.log M) = -c₃ * a⁻¹ * L := by dsimp [L]; ring
      _ = -(5 / 4 : ℝ) * c₃ * ((n : ℝ) ^ (1 / 2 : ℝ) * (L ^ (-(1 / 2 : ℝ)) * L)) := by
        rw [ha_inv]
        ring
      _ = -(5 / 4 : ℝ) * c₃ * ((n : ℝ) ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ)) := by rw [hL_split]
      _ = -(5 / 4 : ℝ) * c₃ * ((n : ℝ) * L) ^ (1 / 2 : ℝ) := by
        rw [Real.mul_rpow hn_pos.le hL_pos.le]
  have hx₀_lower : -2 * c₃ * ((n : ℝ) * L) ^ (1 / 2 : ℝ) ≤ Real.log ‖P.eval (x₀ : ℂ)‖ := by
    have hprod_nn : 0 ≤ ((n : ℝ) * L) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
    nlinarith [hx₀_log, hlogB_eq]
  have hx₀_bounds : 0 ≤ x₀ ∧ x₀ ≤ 1 := by
    rcases hx₀_mem with ⟨h1, h2⟩
    rw [h5a4] at h1
    exact ⟨by linarith, by linarith [ha_mem.1]⟩
  set B : ℝ := (n + 1 : ℝ) * M * Real.exp (2 * ((n : ℝ) * L) ^ (1 / 2 : ℝ))
  have hB_ge1 : 1 ≤ B := by
    dsimp [B]
    have hexp1 : 1 ≤ Real.exp (2 * ((n : ℝ) * L) ^ (1 / 2 : ℝ)) :=
      Real.one_le_exp (by positivity)
    have hnm : 1 ≤ ((n : ℝ) + 1) * M := by nlinarith
    exact one_le_mul_of_one_le_of_one_le hnm hexp1
  have hball_bound : ∀ z ∈ Metric.closedBall (x₀ : ℂ) (2 * r), ‖P.eval z‖ ≤ B := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hz_norm : ‖z‖ ≤ 1 + 2 * r := by
      have htri : ‖z‖ ≤ ‖(x₀ : ℂ)‖ + ‖z - (x₀ : ℂ)‖ := by
        simpa using norm_add_le (x₀ : ℂ) (z - (x₀ : ℂ))
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx₀_bounds.1] at htri
      linarith
    have hpow_le : (1 + 2 * r) ^ n ≤ Real.exp (2 * ((n : ℝ) * L) ^ (1 / 2 : ℝ)) := by
      calc
        (1 + 2 * r) ^ n ≤ Real.exp (2 * r) ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (2 * r)]) n
        _ = Real.exp ((n : ℝ) * (2 * r)) := by
          rw [← Real.exp_nat_mul]
        _ = Real.exp (2 * ((n : ℝ) * L) ^ (1 / 2 : ℝ)) := by
          congr 1
          have hnr : (n : ℝ) * r = ((n : ℝ) * L) ^ (1 / 2 : ℝ) := by
            calc
              (n : ℝ) * r = ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) * L ^ (1 / 2 : ℝ) := by
                dsimp [r]
                rw [Real.rpow_one]
                ring
              _ = (n : ℝ) ^ (1 + -(1 / 2 : ℝ)) * L ^ (1 / 2 : ℝ) := by
                rw [← Real.rpow_add hn_pos]
              _ = ((n : ℝ) * L) ^ (1 / 2 : ℝ) := by
                norm_num [Real.mul_rpow hn_pos.le hL_pos.le]
          linarith
    calc
      ‖P.eval z‖ ≤ (n + 1 : ℝ) * M * (1 + 2 * r) ^ n :=
        norm_eval_le_of_norm_le_one_add hP (by positivity) hz_norm
      _ ≤ (n + 1 : ℝ) * M * Real.exp (2 * ((n : ℝ) * L) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have hjensen := zeroCountIn_closedBall_le_of_bound hP.ne_zero hr_pos (by linarith) hB_ge1
    hx₀_ne hball_bound
  have hdiv2 : (2 * r) / r = 2 := by field_simp [hr_pos.ne']
  rw [hdiv2] at hjensen
  have hsub_ball : ((↑) : ℝ → ℂ) '' Set.Icc (1 - r) 1 ⊆ Metric.closedBall (x₀ : ℂ) r := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_le]
    rcases hx₀_mem with ⟨hx₀_lo, hx₀_hi⟩
    rw [h5a4] at hx₀_lo
    exact ⟨by linarith [hx.1, hx₀_hi], by linarith [hx.2, hx₀_lo]⟩
  have hmono : (realZeroCountIn P (Set.Icc (1 - r) 1) : ℝ) ≤
      (zeroCountIn P (Metric.closedBall (x₀ : ℂ) r) : ℝ) := by
    rw [realZeroCountIn_def]
    exact Nat.cast_le.mpr (zeroCountIn_mono P hsub_ball)
  set Y : ℝ := ((n : ℝ) * L) ^ (1 / 2 : ℝ)
  have hY_nn : 0 ≤ Y := Real.rpow_nonneg (by positivity) _
  have hlogM_le_Y : Real.log M ≤ Y := by
    have hsq : (Real.log M) ^ 2 ≤ (n : ℝ) * L := by
      have h1 : Real.log M ≤ L := by dsimp [L]; linarith
      nlinarith
    have hY_sq : Y ^ 2 = (n : ℝ) * L := by
      rw [← Real.rpow_two]
      dsimp [Y]
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    nlinarith
  have hlogn_le_Y : Real.log ((n : ℝ) + 1) ≤ 2 * Y := by
    have h1 := log_add_one_le_two_rpow_half hn_pos.le
    have h2 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ Y := by
      dsimp [Y]
      exact Real.rpow_le_rpow hn_pos.le (by nlinarith) (by norm_num)
    linarith
  have hlog_num : Real.log (B / ‖P.eval (x₀ : ℂ)‖) ≤ (5 + 2 * c₃) * Y := by
    have hP_pos : 0 < ‖P.eval (x₀ : ℂ)‖ := norm_pos_iff.mpr hx₀_ne
    rw [Real.log_div (by positivity) hP_pos.ne']
    have hlogB : Real.log B = Real.log ((n : ℝ) + 1) + Real.log M + 2 * Y := by
      dsimp [B]
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_mul (by positivity) hM_pos.ne', Real.log_exp]
    linarith
  calc
    (realZeroCountIn P (Set.Icc (1 - r) 1) : ℝ)
      ≤ Real.log (B / ‖P.eval (x₀ : ℂ)‖) / Real.log 2 := hmono.trans hjensen
    _ ≤ ((5 + 2 * c₃) * Y) / Real.log 2 :=
      div_le_div_of_nonneg_right hlog_num (Real.log_pos (by norm_num)).le
    _ = ((5 + 2 * c₃) / Real.log 2) * Y := by ring

/-- Real zero-count upper bound on `I_a = [1 - 5 * a / 4, 1 - a]` for `a ∈ (0, 4 / 5]`. -/
theorem lemma_4_5 :
    ∃ c₅ > 0, ∀ {n : ℕ} {M : ℝ} {P : ℂ[X]}, IsConstrainedPoly n M P →
      ∀ {a : ℝ}, a ∈ Set.Ioc 0 (4 / 5) →
      (realZeroCountIn P (Set.Icc (1 - 5 * a / 4) (1 - a)) : ℝ) ≤
        (c₅ / a) * (1 + Real.log M) := by
  obtain ⟨c₃, hc₃, hlem43⟩ := lemma_4_3
  refine ⟨(2 + c₃) / Real.log 2, by positivity, fun {n} {M} {P} hP {a} ha ↦ ?_⟩
  rcases ha with ⟨ha_pos, ha_le⟩
  have hM : 1 ≤ M := hP.one_le_bound
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg hM
  have hB_pos : 0 < (Real.exp 1 * M) ^ (-c₃ / a) :=
    Real.rpow_pos_of_pos (mul_pos (Real.exp_pos 1) hM_pos) _
  obtain ⟨x₀, hx₀_mem, hx₀_ne, hx₀_log⟩ := exists_point_log_norm_ge_of_sSup_Icc
    (by linarith : 1 - 5 * a / 4 ≤ 1 - a) hB_pos (hlem43 hP ⟨ha_pos, ha_le⟩)
  have hx₀_lower : -(c₃ / a) * (1 + Real.log M) ≤ Real.log ‖P.eval (x₀ : ℂ)‖ := by
    rw [Real.log_rpow (mul_pos (Real.exp_pos 1) hM_pos),
      Real.log_mul (Real.exp_pos 1).ne' hM_pos.ne', Real.log_exp, neg_div] at hx₀_log
    linarith
  have hx₀_bounds : 0 ≤ x₀ ∧ x₀ ≤ 1 - a := ⟨by linarith [hx₀_mem.1], hx₀_mem.2⟩
  set B : ℝ := 2 * M / a
  have hB_ge1 : 1 ≤ B := by
    dsimp [B]
    rw [one_le_div ha_pos]
    linarith
  have hball_bound : ∀ z ∈ Metric.closedBall (x₀ : ℂ) (a / 2), ‖P.eval z‖ ≤ B := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hz_norm : ‖z‖ ≤ 1 - a / 2 := by
      have htri : ‖z‖ ≤ ‖(x₀ : ℂ)‖ + ‖z - (x₀ : ℂ)‖ := by
        simpa using norm_add_le (x₀ : ℂ) (z - (x₀ : ℂ))
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx₀_bounds.1] at htri
      linarith
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    calc
      ‖P.eval z‖ ≤ M / (1 - ‖z‖) := hP.isDiskGrowth.norm_le hz_ball
      _ ≤ M / (a / 2) := div_le_div_of_nonneg_left hM_pos.le (by positivity) (by linarith)
      _ = B := by dsimp [B]; field_simp [ha_pos.ne']
  have hjensen := zeroCountIn_closedBall_le_of_bound hP.ne_zero (by positivity : (0 : ℝ) < a / 4)
    (by linarith : a / 4 < a / 2) hB_ge1 hx₀_ne hball_bound
  have hdiv2 : (a / 2) / (a / 4) = 2 := by
    field_simp [ha_pos.ne']
    norm_num
  rw [hdiv2] at hjensen
  have hsub_ball :
      ((↑) : ℝ → ℂ) '' Set.Icc (1 - 5 * a / 4) (1 - a) ⊆ Metric.closedBall (x₀ : ℂ) (a / 4) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hx.1, hx₀_mem.2], by linarith [hx.2, hx₀_mem.1]⟩
  have hmono : (realZeroCountIn P (Set.Icc (1 - 5 * a / 4) (1 - a)) : ℝ) ≤
      (zeroCountIn P (Metric.closedBall (x₀ : ℂ) (a / 4)) : ℝ) := by
    rw [realZeroCountIn_def]
    exact Nat.cast_le.mpr (zeroCountIn_mono P hsub_ball)
  have ha_inv_ge1 : 1 ≤ a⁻¹ := by
    rw [one_le_inv₀ ha_pos]
    linarith
  have hlog_inv_a : Real.log (a⁻¹) ≤ a⁻¹ := by
    have := Real.log_le_sub_one_of_pos (inv_pos.mpr ha_pos)
    linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog_num : Real.log (B / ‖P.eval (x₀ : ℂ)‖) ≤ ((2 + c₃) / a) * (1 + Real.log M) := by
    have hP_pos : 0 < ‖P.eval (x₀ : ℂ)‖ := norm_pos_iff.mpr hx₀_ne
    rw [Real.log_div (by positivity) hP_pos.ne']
    have hlogB : Real.log B = Real.log 2 + Real.log M + Real.log (a⁻¹) := by
      dsimp [B]
      rw [div_eq_mul_inv, Real.log_mul (by positivity) (inv_ne_zero ha_pos.ne'),
        Real.log_mul (by norm_num) hM_pos.ne']
    have hlogM_scaled : Real.log M ≤ a⁻¹ * Real.log M :=
      le_mul_of_one_le_left hlogM_nn ha_inv_ge1
    have h2_scaled : Real.log 2 + Real.log (a⁻¹) ≤ 2 * a⁻¹ := by linarith
    have hcomb : Real.log B - Real.log ‖P.eval (x₀ : ℂ)‖ ≤ (2 + c₃) * a⁻¹ * (1 + Real.log M) := by
      have h1 : (2 + c₃) * a⁻¹ * (1 + Real.log M) =
          2 * a⁻¹ + 2 * a⁻¹ * Real.log M + (c₃ / a) * (1 + Real.log M) := by
        rw [div_eq_mul_inv]
        ring
      nlinarith [mul_nonneg (inv_nonneg.mpr ha_pos.le) hlogM_nn]
    rw [div_eq_mul_inv]
    exact hcomb
  calc
    (realZeroCountIn P (Set.Icc (1 - 5 * a / 4) (1 - a)) : ℝ)
      ≤ Real.log (B / ‖P.eval (x₀ : ℂ)‖) / Real.log 2 := hmono.trans hjensen
    _ ≤ (((2 + c₃) / a) * (1 + Real.log M)) / Real.log 2 :=
      div_le_div_of_nonneg_right hlog_num (Real.log_pos (by norm_num)).le
    _ = (((2 + c₃) / Real.log 2) / a) * (1 + Real.log M) := by ring

/-- Central disk zero-count bound: every constrained polynomial `P` of the form (1.1) has at most
`log (2 * M) / log 2` zeros in `Metric.closedBall 0 (1 / 4)`. -/
theorem lemma_4_6 {n : ℕ} {M : ℝ} {P : ℂ[X]} (hP : IsConstrainedPoly n M P) :
    (zeroCountIn P (Metric.closedBall 0 (1 / 4)) : ℝ) ≤ Real.log (2 * M) / Real.log 2 := by
  have hM : 1 ≤ M := hP.one_le_bound
  have hball_bound : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 2), ‖P.eval z‖ ≤ 2 * M := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    calc
      ‖P.eval z‖ ≤ M / (1 - ‖z‖) := hP.isDiskGrowth.norm_le hz_ball
      _ ≤ M / (1 - 1 / 2) := div_le_div_of_nonneg_left (zero_le_one.trans hM) (by norm_num)
        (by linarith)
      _ = 2 * M := by ring
  have hjensen := zeroCountIn_closedBall_le_of_bound hP.ne_zero (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1 / 2) (by linarith) hP.eval_zero_ne_zero hball_bound
  rw [hP.norm_eval_zero, div_one, show ((1 / 2 : ℝ) / (1 / 4 : ℝ)) = 2 by norm_num] at hjensen
  exact hjensen

end Papers.arxiv_2409_09553
