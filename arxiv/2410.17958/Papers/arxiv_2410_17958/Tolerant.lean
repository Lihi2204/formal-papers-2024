module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Anindya De, Shivam Nadimpalli,
   Rocco A. Servedio, Erik Waingarten, "Lower Bounds for Convexity Testing", arXiv:2410.17958,
   https://arxiv.org/abs/2410.17958. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17958.TolerantIndist

import CslibFrontier.Foundations.Probability.Gaussian.CDF
import CslibFrontier.Foundations.Probability.Gaussian.Correlated
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Quantile
import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 5 (Part 4): Lemma 27 (`lem:xynear`), Lemma 25 (`lemma:bad-is-unlikely`),
and Theorem 2 (`thm:tolerant`)

This module proves Lemma 27 (`tolerant_lem_xynear`), Lemma 25 (`bad_is_unlikely`), and headline
Theorem 2 (`tolerant_nonadaptive_lower_bound`) of `arXiv:2410.17958`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Metric Finset
open scoped ENNReal NNReal RealInnerProductSpace Topology Nat

namespace Papers.arxiv_2410_17958

private theorem bivariate_tail_bound_of_rho_le {n N : ℕ} (hn1 : 1 ≤ n) {r c₁ δ c' C_τ : ℝ}
    (hr_pos : 0 < r) (hδ_pos : 0 < δ) (hc'_eq : c' = √δ / 8)
    (hr_lb : (n : ℝ) ^ (1 / 4 : ℝ) ≤ r / √(n : ℝ))
    (hr_ub : r ≤ 3 * (n : ℝ) ^ (3 / 4 : ℝ))
    (hc'_ge1 : 1 ≤ c' * (n : ℝ) ^ (1 / 8 : ℝ))
    (hCτ_pos : 0 < C_τ)
    (hCτ_small2 : 6 * C_τ * (n : ℝ) ^ (-1 / 4 : ℝ) ≤ δ / 4)
    {x' y' ux uy : Euc n} (hux : ‖ux‖ = 1) (huy : ‖uy‖ = 1)
    (hy_lb : √(n : ℝ) - C_τ ≤ ‖y'‖) (hy_gt_half : (3 / 4) * √(n : ℝ) ≤ ‖y'‖)
    (hyx_ord : ‖y'‖ ≤ ‖x'‖) (hx_ball : ‖x'‖ ≤ √(n : ℝ))
    (hρ_pos : 0 < ⟪ux, uy⟫) (hρ_ub : ⟪ux, uy⟫ ≤ 1 - (δ / 2) * (n : ℝ) ^ (-1 / 4 : ℝ)) :
    (gaussianMeasure n).real {v : Euc n | r / ‖x'‖ < ⟪ux, v⟫ ∧ r / ‖y'‖ < ⟪uy, v⟫} ≤
      stdPhi (-(r / ‖x'‖)) *
        max (c₁ / (N : ℝ)) (2 * Real.exp (-(c' ^ 2 / 2) * (n : ℝ) ^ (1 / 4 : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hny_pos : 0 < ‖y'‖ := by linarith only [hy_gt_half, Real.sqrt_pos.2 hn_pos]
  have hnx_pos : 0 < ‖x'‖ := hny_pos.trans_le hyx_ord
  set h : ℝ := r / ‖x'‖
  set k : ℝ := r / ‖y'‖
  set ρ : ℝ := ⟪ux, uy⟫
  have hh_ge_rn : r / √(n : ℝ) ≤ h := div_le_div_of_nonneg_left hr_pos.le hnx_pos hx_ball
  have hh_ge_n4 : (n : ℝ) ^ (1 / 4 : ℝ) ≤ h := hr_lb.trans hh_ge_rn
  have hh_pos : 0 < h := (Real.rpow_pos_of_pos hn_pos _).trans_le hh_ge_n4
  have hhk : h ≤ k := div_le_div_of_nonneg_left hr_pos.le hny_pos hyx_ord
  have hk_pos : 0 < k := hh_pos.trans_le hhk
  have hk_ge_n4 : (n : ℝ) ^ (1 / 4 : ℝ) ≤ k := hh_ge_n4.trans hhk
  have hδ2_pos : 0 < (δ / 2) * (n : ℝ) ^ (-1 / 4 : ℝ) :=
    mul_pos (half_pos hδ_pos) (Real.rpow_pos_of_pos hn_pos _)
  have hρ_lt1 : ρ < 1 := by linarith only [hρ_ub, hδ2_pos]
  have hbiv := stdGaussian_bivariate_tail hux huy hρ_pos hρ_lt1 h k
  have hexp_le1 : Real.exp ((h ^ 2 - k ^ 2) / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : h ^ 2 ≤ k ^ 2 := (sq_le_sq₀ hh_pos.le hk_pos.le).2 hhk
    linarith only [this]
  set σ : ℝ := √(1 - ρ ^ 2)
  have h1_sub_ρ : (δ / 2) * (n : ℝ) ^ (-1 / 4 : ℝ) ≤ 1 - ρ := by linarith only [hρ_ub]
  have h1_sub_ρ_pos : 0 < 1 - ρ := by linarith only [hρ_lt1]
  have h1_sub_ρ2_pos : 0 < 1 - ρ ^ 2 := by nlinarith only [hρ_pos, hρ_lt1]
  have hσ_pos : 0 < σ := Real.sqrt_pos.2 h1_sub_ρ2_pos
  have hσ_ub : σ ≤ 2 * √(1 - ρ) := by
    dsimp [σ]
    rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt h1_sub_ρ_pos.le]
    nlinarith only [hρ_pos, hρ_lt1]
  have hratio_lb : c' * (n : ℝ) ^ (-1 / 8 : ℝ) ≤ ((1 / 2) * (1 - ρ)) / σ := by
    have hs_lb : (√δ / 2) * (n : ℝ) ^ (-1 / 8 : ℝ) ≤ √(1 - ρ) := by
      rw [Real.le_sqrt (by positivity) h1_sub_ρ_pos.le, mul_pow, div_pow, Real.sq_sqrt hδ_pos.le,
        ← Real.rpow_natCast ((n : ℝ) ^ (-1 / 8 : ℝ)) 2, ← Real.rpow_mul hn_pos.le,
        show (-1 / 8 : ℝ) * (2 : ℕ) = -1 / 4 by norm_num]
      have h42 : δ / 2 ^ 2 ≤ δ / 2 := by linarith only [hδ_pos]
      exact (mul_le_mul_of_nonneg_right h42 (Real.rpow_nonneg hn_pos.le _)).trans h1_sub_ρ
    calc c' * (n : ℝ) ^ (-1 / 8 : ℝ)
        = ((√δ / 2) * (n : ℝ) ^ (-1 / 8 : ℝ)) / 4 := by rw [hc'_eq]; ring
      _ ≤ √(1 - ρ) / 4 := div_le_div_of_nonneg_right hs_lb (by norm_num)
      _ = ((1 / 2) * (1 - ρ)) / (2 * √(1 - ρ)) := by
          rw [div_eq_div_iff (by norm_num) (by positivity),
            show √(1 - ρ) * (2 * √(1 - ρ)) = 2 * (√(1 - ρ) * √(1 - ρ)) by ring,
            Real.mul_self_sqrt h1_sub_ρ_pos.le]; ring
      _ ≤ ((1 / 2) * (1 - ρ)) / σ :=
          div_le_div_of_nonneg_left (by positivity) hσ_pos hσ_ub
  have harg1 : (ρ * h - k) / σ ≤ -c' * (n : ℝ) ^ (1 / 8 : ℝ) := by
    have hnum : ρ * h - k ≤ -((1 / 2) * (1 - ρ)) * h := by nlinarith only [hhk, hh_pos, hρ_lt1]
    calc (ρ * h - k) / σ ≤ (-((1 / 2) * (1 - ρ)) * h) / σ :=
          div_le_div_of_nonneg_right hnum hσ_pos.le
      _ = -((((1 / 2) * (1 - ρ)) / σ) * h) := by ring
      _ ≤ -((c' * (n : ℝ) ^ (-1 / 8 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ)) :=
          neg_le_neg (mul_le_mul hratio_lb hh_ge_n4 (by positivity) (by positivity))
      _ = -c' * (n : ℝ) ^ (1 / 8 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hn_pos, show (-1 / 8 : ℝ) + 1 / 4 = 1 / 8 by norm_num]
          ring
  have harg2 : (ρ * k - h) / σ ≤ -c' * (n : ℝ) ^ (1 / 8 : ℝ) := by
    have hkh_diff : k - h ≤ 6 * C_τ * (n : ℝ) ^ (-1 / 4 : ℝ) := by
      have h1 : k - h = r * (‖x'‖ - ‖y'‖) / (‖x'‖ * ‖y'‖) := by
        dsimp [h, k]; field_simp
      have hxy_gap : ‖x'‖ - ‖y'‖ ≤ C_τ := by linarith only [hx_ball, hy_lb]
      have hprod_ge : (n : ℝ) / 2 ≤ ‖x'‖ * ‖y'‖ := by
        have hm := mul_le_mul (hy_gt_half.trans hyx_ord) hy_gt_half (by positivity) hnx_pos.le
        have hsn2 := Real.mul_self_sqrt hn_pos.le
        nlinarith only [hm, hsn2, hn_pos]
      rw [h1]
      calc r * (‖x'‖ - ‖y'‖) / (‖x'‖ * ‖y'‖)
          ≤ (3 * (n : ℝ) ^ (3 / 4 : ℝ) * C_τ) / ((n : ℝ) / 2) := by
            refine div_le_div₀ (by positivity)
              (mul_le_mul hr_ub hxy_gap (sub_nonneg.2 hyx_ord) (by positivity))
              (by positivity) hprod_ge
        _ = 6 * C_τ * ((n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (-1 : ℝ)) := by
            rw [Real.rpow_neg_one]; field_simp; ring
        _ = 6 * C_τ * (n : ℝ) ^ (-1 / 4 : ℝ) := by
            rw [← Real.rpow_add hn_pos, show (3 / 4 : ℝ) + (-1) = -1 / 4 by norm_num]
    have h1ρk_ge : δ / 2 ≤ (1 - ρ) * k := by
      calc δ / 2 = ((δ / 2) * (n : ℝ) ^ (-1 / 4 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) := by
            rw [mul_assoc, ← Real.rpow_add hn_pos, show (-1 / 4 : ℝ) + 1 / 4 = 0 by norm_num,
              Real.rpow_zero, mul_one]
        _ ≤ (1 - ρ) * k := mul_le_mul h1_sub_ρ hk_ge_n4 (by positivity) h1_sub_ρ_pos.le
    have hnum : ρ * k - h ≤ -((1 / 2) * (1 - ρ)) * k := by
      linarith only [hkh_diff, hCτ_small2, h1ρk_ge]
    calc (ρ * k - h) / σ ≤ (-((1 / 2) * (1 - ρ)) * k) / σ :=
          div_le_div_of_nonneg_right hnum hσ_pos.le
      _ = -((((1 / 2) * (1 - ρ)) / σ) * k) := by ring
      _ ≤ -((c' * (n : ℝ) ^ (-1 / 8 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ)) :=
          neg_le_neg (mul_le_mul hratio_lb hk_ge_n4 (by positivity) (by positivity))
      _ = -c' * (n : ℝ) ^ (1 / 8 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hn_pos, show (-1 / 8 : ℝ) + 1 / 4 = 1 / 8 by norm_num]
          ring
  have hphi_ub : stdPhi (-c' * (n : ℝ) ^ (1 / 8 : ℝ)) ≤
      Real.exp (-(c' ^ 2 / 2) * (n : ℝ) ^ (1 / 4 : ℝ)) := by
    set u := c' * (n : ℝ) ^ (1 / 8 : ℝ)
    have hm := gaussian_tail_le_mills (r := u) (by linarith only [hc'_ge1])
    have hcoef : (√(2 * π))⁻¹ * (1 / u) ≤ 1 := by
      have hpi : 1 ≤ √(2 * π) := Real.one_le_sqrt.2 (by linarith [Real.pi_gt_three])
      exact (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hpi)).trans
        (div_le_one_of_le₀ hc'_ge1 (by positivity))
    have heq_neg : stdPhi (-u) = 1 - stdPhi u := stdPhi_neg u
    have hu2 : -u ^ 2 / 2 = -(c' ^ 2 / 2) * (n : ℝ) ^ (1 / 4 : ℝ) := by
      dsimp [u]
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hn_pos.le,
        show (1 / 8 : ℝ) * (2 : ℕ) = 1 / 4 by norm_num]
      ring
    rw [show -c' * (n : ℝ) ^ (1 / 8 : ℝ) = -u by ring, heq_neg, ← hu2]
    exact hm.trans (mul_le_of_le_one_left (Real.exp_pos _).le hcoef)
  have h1 := (monotone_cdf _ harg1).trans hphi_ub
  have h2 := (monotone_cdf _ harg2).trans hphi_ub
  have hbrack : stdPhi ((ρ * h - k) / σ) +
      ρ * Real.exp ((h ^ 2 - k ^ 2) / 2) * stdPhi ((ρ * k - h) / σ) ≤
      2 * Real.exp (-(c' ^ 2 / 2) * (n : ℝ) ^ (1 / 4 : ℝ)) := by
    have hρ_exp_le1 : ρ * Real.exp ((h ^ 2 - k ^ 2) / 2) ≤ 1 :=
      (mul_le_of_le_one_left (Real.exp_pos _).le hρ_lt1.le).trans hexp_le1
    have hmul2 : ρ * Real.exp ((h ^ 2 - k ^ 2) / 2) * stdPhi ((ρ * k - h) / σ) ≤
        stdPhi ((ρ * k - h) / σ) :=
      mul_le_of_le_one_left (cdf_nonneg _ _) hρ_exp_le1
    linarith only [h1, h2, hmul2]
  calc (gaussianMeasure n).real {v : Euc n | h < ⟪ux, v⟫ ∧ k < ⟪uy, v⟫}
      ≤ stdPhi (-h) * (2 * Real.exp (-(c' ^ 2 / 2) * (n : ℝ) ^ (1 / 4 : ℝ))) :=
        hbiv.trans (mul_le_mul_of_nonneg_left hbrack (cdf_nonneg _ _))
    _ ≤ stdPhi (-h) * max (c₁ / (N : ℝ)) _ :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (cdf_nonneg _ _)

private theorem prob_same_uniqueFlap_ordered_le {n N : ℕ} (hn1 : 1 ≤ n) {r c₁ δ c' : ℝ}
    (hr_pos : 0 < r) (_hc₁_pos : 0 < c₁) (hδ_pos : 0 < δ) (hc'_eq : c' = √δ / 8)
    (hstd_r : stdPhi (r / √(n : ℝ)) = 1 - c₁ / (N : ℝ))
    (hr_lb : (n : ℝ) ^ (1 / 4 : ℝ) ≤ r / √(n : ℝ))
    (hr_ub : r ≤ 3 * (n : ℝ) ^ (3 / 4 : ℝ))
    (hc'_ge1 : 1 ≤ c' * (n : ℝ) ^ (1 / 8 : ℝ))
    {C_τ : ℝ} (hCτ_pos : 0 < C_τ)
    (hCτ_small1 : 2 * C_τ * √(n : ℝ) ≤ (δ / 2) * (n : ℝ) ^ (3 / 4 : ℝ))
    (hCτ_small2 : 6 * C_τ * (n : ℝ) ^ (-1 / 4 : ℝ) ≤ δ / 4)
    (hδ_n : δ * (n : ℝ) ^ (-1 / 4 : ℝ) ≤ 1 / 2)
    {x' y' : Euc n}
    (hy_lb : √(n : ℝ) - C_τ ≤ ‖y'‖) (hy_gt_half : (3 / 4) * √(n : ℝ) ≤ ‖y'‖)
    (hyx_ord : ‖y'‖ ≤ ‖x'‖) (hx_ball : ‖x'‖ ≤ √(n : ℝ))
    (hxy_diff_sq : (2 * δ) * (n : ℝ) ^ (3 / 4 : ℝ) ≤ ‖x' - y'‖ ^ 2) :
    (nazarovDraw n N).real
      {g : Fin N → Euc n | ∃ ℓ : Fin N,
        x' ∈ nazarovUniqueFlap r g ℓ ∧ y' ∈ nazarovUniqueFlap r g ℓ} ≤
      max (c₁ / (N : ℝ)) (2 * Real.exp (-(c' ^ 2 / 2) * (n : ℝ) ^ (1 / 4 : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hny_pos : 0 < ‖y'‖ := by linarith only [hy_gt_half, Real.sqrt_pos.2 hn_pos]
  have hnx_pos : 0 < ‖x'‖ := hny_pos.trans_le hyx_ord
  have hx0 : x' ≠ 0 := norm_pos_iff.1 hnx_pos
  set h : ℝ := r / ‖x'‖
  set k : ℝ := r / ‖y'‖
  have hh_ge_rn : r / √(n : ℝ) ≤ h := div_le_div_of_nonneg_left hr_pos.le hnx_pos hx_ball
  have hh_pos : 0 < h := (Real.rpow_pos_of_pos hn_pos _).trans_le (hr_lb.trans hh_ge_rn)
  have hhk : h ≤ k := div_le_div_of_nonneg_left hr_pos.le hny_pos hyx_ord
  let ux : Euc n := ‖x'‖⁻¹ • x'
  let uy : Euc n := ‖y'‖⁻¹ • y'
  have hux : ‖ux‖ = 1 := by simp [ux, norm_smul, hnx_pos.ne']
  have huy : ‖uy‖ = 1 := by simp [uy, norm_smul, hny_pos.ne']
  set ρ : ℝ := ⟪ux, uy⟫
  set Q_xy : ℝ := (gaussianMeasure n).real {v : Euc n | h < ⟪ux, v⟫ ∧ k < ⟪uy, v⟫}
  have hunion_le : (nazarovDraw n N).real
      {g : Fin N → Euc n | ∃ ℓ : Fin N,
        x' ∈ nazarovUniqueFlap r g ℓ ∧ y' ∈ nazarovUniqueFlap r g ℓ} ≤
      (N : ℝ) * (Q_xy * stdPhi h ^ (N - 1)) := by
    have hset : {g : Fin N → Euc n | ∃ ℓ : Fin N,
        x' ∈ nazarovUniqueFlap r g ℓ ∧ y' ∈ nazarovUniqueFlap r g ℓ} =
        ⋃ ℓ ∈ (univ : Finset (Fin N)),
          {g | x' ∈ nazarovUniqueFlap r g ℓ ∧ y' ∈ nazarovUniqueFlap r g ℓ} := by
      ext g; simp
    rw [hset]
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hterm : ∀ ℓ : Fin N,
        (nazarovDraw n N).real {g | x' ∈ nazarovUniqueFlap r g ℓ ∧ y' ∈ nazarovUniqueFlap r g ℓ} ≤
          Q_xy * stdPhi h ^ (N - 1) := fun ℓ ↦ by
      let S_coord : Fin N → Set (Euc n) := fun j ↦
        if j = ℓ then {v | h < ⟪ux, v⟫ ∧ k < ⟪uy, v⟫} else {v | ⟪ux, v⟫ ≤ h}
      have hsub_rect : {g : Fin N → Euc n |
          x' ∈ nazarovUniqueFlap r g ℓ ∧ y' ∈ nazarovUniqueFlap r g ℓ} ⊆
          Set.univ.pi S_coord := by
        rintro g ⟨hxU, hyU⟩ j -
        dsimp [S_coord]
        split_ifs with hj
        · rw [hj]
          have h1 : r < ⟪x', g ℓ⟫ := not_le.1 hxU.1.2
          have h2 : r < ⟪y', g ℓ⟫ := not_le.1 hyU.1.2
          refine ⟨?_, ?_⟩
          · dsimp [ux, h]; rw [real_inner_smul_left, div_eq_inv_mul]
            exact mul_lt_mul_of_pos_left h1 (inv_pos.2 hnx_pos)
          · dsimp [uy, k]; rw [real_inner_smul_left, div_eq_inv_mul]
            exact mul_lt_mul_of_pos_left h2 (inv_pos.2 hny_pos)
        · have hnot : x' ∉ nazarovFlap r (g j) := fun hfj ↦
            hxU.2 (mem_biUnion (Finset.mem_erase.2 ⟨hj, mem_univ j⟩) hfj)
          have hle : ⟪x', g j⟫ ≤ r := by
            by_contra hgt; exact hnot ⟨by simpa using hx_ball, hgt⟩
          dsimp [ux, h]; rw [real_inner_smul_left, div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hnx_pos.le)
      refine (measureReal_mono hsub_rect).trans_eq ?_
      rw [nazarovDraw_eq_pi, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod,
        ← Finset.mul_prod_erase univ _ (mem_univ ℓ)]
      have hℓ_eq : (gaussianMeasure n (S_coord ℓ)).toReal = Q_xy := by
        simp [S_coord, Q_xy, measureReal_def]
      have hj_eq : ∀ j ∈ (univ : Finset (Fin N)).erase ℓ,
          (gaussianMeasure n (S_coord j)).toReal = stdPhi h := fun j hj ↦ by
        have hjne : j ≠ ℓ := (Finset.mem_erase.1 hj).1
        have h1 : {v : Euc n | ⟪ux, v⟫ ≤ h} = {v : Euc n | x' ∈ nazarovHalfspace r v} := by
          ext v; simp only [mem_ofPred_eq, mem_nazarovHalfspace_iff]; dsimp [ux, h]
          rw [real_inner_smul_left, div_eq_inv_mul]
          exact ⟨fun hle ↦ by
            have := mul_le_mul_of_nonneg_left hle hnx_pos.le
            rwa [← mul_assoc, mul_inv_cancel₀ hnx_pos.ne', one_mul,
              ← mul_assoc, mul_inv_cancel₀ hnx_pos.ne', one_mul] at this,
            fun hle ↦ mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hnx_pos.le)⟩
        simp only [S_coord, hjne, ↓reduceIte, ← measureReal_def, h1]
        have hcomp : {v : Euc n | x' ∈ nazarovHalfspace r v} =
            ({v : Euc n | x' ∉ nazarovHalfspace r v})ᶜ := by ext v; simp
        have hmh : MeasurableSet {v : Euc n | x' ∉ nazarovHalfspace r v} :=
          (measurableSet_le (f := fun v : Euc n ↦ ⟪x', v⟫) (g := fun _ ↦ r)
            (Continuous.inner continuous_const continuous_id).measurable measurable_const).compl
        rw [hcomp, probReal_compl_eq_one_sub hmh, prob_notMem_nazarovHalfspace hx0 r]
        dsimp [h]; ring
      rw [hℓ_eq, Finset.prod_congr rfl hj_eq, Finset.prod_const,
        Finset.card_erase_of_mem (mem_univ ℓ), Finset.card_univ, Fintype.card_fin]
    calc ∑ ℓ ∈ (univ : Finset (Fin N)),
          (nazarovDraw n N).real {g | x' ∈ nazarovUniqueFlap r g ℓ ∧ y' ∈ nazarovUniqueFlap r g ℓ}
        ≤ ∑ _ ∈ (univ : Finset (Fin N)), (Q_xy * stdPhi h ^ (N - 1)) :=
          Finset.sum_le_sum fun ℓ _ ↦ hterm ℓ
      _ = (N : ℝ) * (Q_xy * stdPhi h ^ (N - 1)) := by simp [nsmul_eq_mul]
  have huniq_le1 : (N : ℝ) * ((1 - stdPhi h) * stdPhi h ^ (N - 1)) ≤ 1 := by
    have hprob := prob_mem_nazarovUniqueUnion (N := N) hx0 r
    simp only [hx_ball, ↓reduceIte] at hprob
    dsimp [h]; rw [← hprob]; exact measureReal_le_one
  have hstd_neg_h : stdPhi (-h) = 1 - stdPhi h := stdPhi_neg h
  suffices hQ_bound : Q_xy ≤
      stdPhi (-h) * max (c₁ / (N : ℝ)) (2 * Real.exp (-(c' ^ 2 / 2) * (n : ℝ) ^ (1 / 4 : ℝ))) by
    set η := max (c₁ / (N : ℝ)) (2 * Real.exp (-(c' ^ 2 / 2) * (n : ℝ) ^ (1 / 4 : ℝ)))
    have hη_nonneg : 0 ≤ η := le_max_of_le_right (by positivity)
    calc (nazarovDraw n N).real
          {g | ∃ ℓ, x' ∈ nazarovUniqueFlap r g ℓ ∧ y' ∈ nazarovUniqueFlap r g ℓ}
        ≤ (N : ℝ) * ((stdPhi (-h) * η) * stdPhi h ^ (N - 1)) :=
          hunion_le.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hQ_bound (pow_nonneg (cdf_nonneg _ _) _))
              (Nat.cast_nonneg N))
      _ = η * ((N : ℝ) * ((1 - stdPhi h) * stdPhi h ^ (N - 1))) := by rw [hstd_neg_h]; ring
      _ ≤ η * 1 := mul_le_mul_of_nonneg_left huniq_le1 hη_nonneg
      _ = η := mul_one η
  rcases le_or_gt ρ 0 with hρ_nonpos | hρ_pos
  · have hS : MeasurableSet {p : ℝ × ℝ | h < p.1 ∧ k < p.2} :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_const measurable_snd)
    have hmap := stdGaussian_map_inner_prod_eq_correlatedGaussian hux huy
    have hQ_corr : Q_xy = (correlatedGaussian ρ).real {p : ℝ × ℝ | h < p.1 ∧ k < p.2} := by
      dsimp [Q_xy, ρ]; rw [gaussianMeasure_eq_stdGaussian]
      have hpre : {v : Euc n | h < ⟪ux, v⟫ ∧ k < ⟪uy, v⟫} =
          (fun v : Euc n ↦ (⟪ux, v⟫, ⟪uy, v⟫)) ⁻¹' {p : ℝ × ℝ | h < p.1 ∧ k < p.2} := rfl
      have hm_pair : Measurable fun v : Euc n ↦ (⟪ux, v⟫, ⟪uy, v⟫) :=
        ((Continuous.inner (f := fun _ : Euc n ↦ ux) continuous_const continuous_id).prodMk
          (Continuous.inner (f := fun _ : Euc n ↦ uy) continuous_const continuous_id)).measurable
      rw [hpre, ← map_measureReal_apply hm_pair hS, hmap]
    rw [hQ_corr, correlatedGaussian_def, map_measureReal_apply (by fun_prop) hS]
    have hsub_ind : (fun g : ℝ × ℝ ↦ (g.1, ρ * g.1 + √(1 - ρ ^ 2) * g.2)) ⁻¹'
        {p : ℝ × ℝ | h < p.1 ∧ k < p.2} ⊆ Ioi h ×ˢ Ioi k := by
      rintro ⟨z1, z2⟩ ⟨hz1, hz2⟩
      change h < z1 at hz1
      change k < ρ * z1 + √(1 - ρ ^ 2) * z2 at hz2
      have hρz1 : ρ * z1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hρ_nonpos (hh_pos.trans hz1).le
      have hsz2 : k < √(1 - ρ ^ 2) * z2 := by linarith only [hz2, hρz1]
      have hs_le1 : √(1 - ρ ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith only [sq_nonneg ρ])
      have hz2_pos : 0 < z2 := by
        by_contra hle; push Not at hle
        linarith only [hsz2, hh_pos, hhk,
          mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg (1 - ρ ^ 2)) hle]
      exact ⟨hz1, hsz2.trans_le (mul_le_of_le_one_left hz2_pos.le hs_le1)⟩
    have hprod_val : ((gaussianReal 0 1).prod (gaussianReal 0 1)).real (Ioi h ×ˢ Ioi k) =
        stdPhi (-h) * stdPhi (-k) := by
      rw [measureReal_prod_prod]
      have hIoi : ∀ t : ℝ, (gaussianReal 0 1).real (Ioi t) = stdPhi (-t) := fun t ↦ by
        rw [stdPhi_neg, stdPhi_eq_cdf, ← compl_Iic,
          probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real]
      rw [hIoi h, hIoi k]
    have hk_le : stdPhi (-k) ≤ c₁ / (N : ℝ) := by
      rw [stdPhi_neg, stdPhi_eq_cdf]
      have hmono : cdf (gaussianReal 0 1) (r / √(n : ℝ)) ≤ cdf (gaussianReal 0 1) k :=
        (monotone_cdf _) (hh_ge_rn.trans hhk)
      rw [stdPhi_eq_cdf] at hstd_r
      linarith only [hstd_r, hmono]
    calc (((gaussianReal 0 1).prod (gaussianReal 0 1)).real _)
        ≤ stdPhi (-h) * stdPhi (-k) := (measureReal_mono hsub_ind).trans_eq hprod_val
      _ ≤ stdPhi (-h) * (c₁ / (N : ℝ)) := mul_le_mul_of_nonneg_left hk_le (cdf_nonneg _ _)
      _ ≤ stdPhi (-h) * max (c₁ / (N : ℝ)) _ :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (cdf_nonneg _ _)
  · have hρ_ub : ρ ≤ 1 - (δ / 2) * (n : ℝ) ^ (-1 / 4 : ℝ) := by
      have hinner_eq : ‖x' - y'‖ ^ 2 = ‖x'‖ ^ 2 - 2 * ⟪x', y'⟫ + ‖y'‖ ^ 2 :=
        norm_sub_sq_real x' y'
      have hx2_le : ‖x'‖ ^ 2 ≤ (n : ℝ) :=
        (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 hx_ball
          |>.trans_eq (Real.sq_sqrt hn_pos.le)
      have hy2_le : ‖y'‖ ^ 2 ≤ (n : ℝ) :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hyx_ord |>.trans hx2_le
      have hinner_ub : ⟪x', y'⟫ ≤ (n : ℝ) - δ * (n : ℝ) ^ (3 / 4 : ℝ) := by
        linarith only [hinner_eq, hx2_le, hy2_le, hxy_diff_sq]
      have hprod_lb : (n : ℝ) - 2 * C_τ * √(n : ℝ) ≤ ‖x'‖ * ‖y'‖ := by
        rcases le_or_gt 0 (√(n : ℝ) - C_τ) with hsub_nn | hsub_neg
        · have hsq := mul_self_le_mul_self hsub_nn hy_lb
          have h1 : (√(n : ℝ) - C_τ) * (√(n : ℝ) - C_τ) =
              (n : ℝ) - 2 * C_τ * √(n : ℝ) + C_τ ^ 2 := by
            calc (√(n : ℝ) - C_τ) * (√(n : ℝ) - C_τ)
                = √(n : ℝ) * √(n : ℝ) - 2 * C_τ * √(n : ℝ) + C_τ ^ 2 := by ring
              _ = (n : ℝ) - 2 * C_τ * √(n : ℝ) + C_τ ^ 2 := by rw [Real.mul_self_sqrt hn_pos.le]
          have h2 : ‖y'‖ * ‖y'‖ ≤ ‖x'‖ * ‖y'‖ := mul_le_mul_of_nonneg_right hyx_ord hny_pos.le
          linarith only [hsq, h1, h2, sq_nonneg C_τ]
        · have h1 : (n : ℝ) - 2 * C_τ * √(n : ℝ) ≤ 0 := by
            have hsn_nn : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
            have hm := mul_le_mul_of_nonneg_right hsub_neg.le hsn_nn
            rw [sub_mul, Real.mul_self_sqrt hn_pos.le] at hm
            linarith only [hm, mul_nonneg hCτ_pos.le hsn_nn]
          exact h1.trans (mul_nonneg hnx_pos.le hny_pos.le)
      have hρ_eq : ρ = ⟪x', y'⟫ / (‖x'‖ * ‖y'‖) := by
        dsimp [ρ, ux, uy]
        rw [real_inner_smul_left, real_inner_smul_right]; field_simp
      rw [hρ_eq, div_le_iff₀ (mul_pos hnx_pos hny_pos)]
      have h1_sub_pos : 0 ≤ 1 - (δ / 2) * (n : ℝ) ^ (-1 / 4 : ℝ) := by
        linarith only [hδ_n, mul_nonneg hδ_pos.le (Real.rpow_nonneg hn_pos.le (-1 / 4 : ℝ))]
      calc ⟪x', y'⟫ ≤ (n : ℝ) - δ * (n : ℝ) ^ (3 / 4 : ℝ) := hinner_ub
        _ ≤ (1 - (δ / 2) * (n : ℝ) ^ (-1 / 4 : ℝ)) * ((n : ℝ) - 2 * C_τ * √(n : ℝ)) := by
            have hrp1 : (n : ℝ) ^ (-1 / 4 : ℝ) * (n : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) := by
              conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
              rw [← Real.rpow_add hn_pos]
              norm_num
            have hexpnd : (1 - (δ / 2) * (n : ℝ) ^ (-1 / 4 : ℝ)) * ((n : ℝ) - 2 * C_τ * √(n : ℝ)) =
                (n : ℝ) - 2 * C_τ * √(n : ℝ) - (δ / 2) * ((n : ℝ) ^ (-1 / 4 : ℝ) * (n : ℝ)) +
                  (δ / 2) * (n : ℝ) ^ (-1 / 4 : ℝ) * (2 * C_τ * √(n : ℝ)) := by ring
            rw [hexpnd, hrp1]
            have hrp2 : 0 ≤ (δ / 2) * (n : ℝ) ^ (-1 / 4 : ℝ) * (2 * C_τ * √(n : ℝ)) := by positivity
            linarith only [hCτ_small1, hrp2]
        _ ≤ (1 - (δ / 2) * (n : ℝ) ^ (-1 / 4 : ℝ)) * (‖x'‖ * ‖y'‖) :=
            mul_le_mul_of_nonneg_left hprod_lb h1_sub_pos
    exact bivariate_tail_bound_of_rho_le hn1 hr_pos hδ_pos hc'_eq hr_lb hr_ub hc'_ge1 hCτ_pos
      hCτ_small2 hux huy hy_lb hy_gt_half hyx_ord hx_ball hρ_pos hρ_ub

private theorem tolerantStar_prob_le_of_asymp {n N : ℕ} (hn4 : 4 ≤ n)
    {r c₁ τ c δ c' C_τ c₃ : ℝ} (hc₁ : 0 < c₁) (hδ_pos : 0 < δ) (hδ_le : δ ≤ c ^ 2 / 16)
    (hc'_eq : c' = √δ / 8) (hCτ_pos : 0 < C_τ) (hCτ_eq : C_τ = √(2 * Real.log (2 / τ)) + 1)
    (hc₃_16 : c₃ ≤ 1 / 64) (hc₃_c' : c₃ ≤ c' ^ 2 / 16)
    (hceil_lb : (2 : ℝ) ^ √(n : ℝ) ≤ (N : ℝ))
    (hr_lb : (n : ℝ) ^ (1 / 4 : ℝ) ≤ r / √(n : ℝ))
    (hr_ub : r ≤ 3 * (n : ℝ) ^ (3 / 4 : ℝ))
    (hstd_r : stdPhi (r / √(n : ℝ)) = 1 - c₁ / (N : ℝ))
    (hsh_cond : 4 * √(2 * Real.log (2 / τ)) ≤ √((n + 1 : ℕ) : ℝ))
    (hCτ_sn : 4 * C_τ ≤ √(n : ℝ))
    (hc_n38 : 2 ≤ (c / 2) * (n : ℝ) ^ (3 / 8 : ℝ))
    (hc'_ge1 : 1 ≤ c' * (n : ℝ) ^ (1 / 8 : ℝ))
    (hCτ_s1 : (2 * C_τ) * (n : ℝ) ^ (-1 / 4 : ℝ) ≤ δ / 2)
    (hCτ_s2 : 6 * C_τ * (n : ℝ) ^ (-1 / 4 : ℝ) ≤ δ / 4)
    (hδ_n : δ * (n : ℝ) ^ (-1 / 4 : ℝ) ≤ 1 / 2)
    (htail1 : 6 * Real.exp (-(1 / 8) * (n : ℝ) ^ (1 / 4 : ℝ)) ≤
      (1 / 2) * Real.exp (-(1 / 16) * (n : ℝ) ^ (1 / 4 : ℝ)))
    (htail2 : 2 * Real.exp (-(c' ^ 2 / 2) * (n : ℝ) ^ (1 / 4 : ℝ)) ≤
      (1 / 2) * Real.exp (-(c' ^ 2 / 4) * (n : ℝ) ^ (1 / 4 : ℝ)))
    (htail3 : c₁ * (2 : ℝ) ^ (-√(n : ℝ)) ≤
      (1 / 2) * Real.exp (-(1 / 16) * (n : ℝ) ^ (1 / 4 : ℝ)))
    {x y : Euc (n + 1)} (hx : x ∈ tolerantShell n τ) (hy : y ∈ tolerantShell n τ)
    (hxy : c * (n : ℝ) ^ (3 / 8 : ℝ) < ‖x - y‖) :
    ((haarOrthogonal (n + 1)).prod (nazarovDraw n N)).real (tolerantStar r x y) ≤
      (2 : ℝ) ^ (-4 * c₃ * (n : ℝ) ^ (1 / 4 : ℝ)) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hr_pos : 0 < r := by
    have : 0 < r / √(n : ℝ) := (Real.rpow_pos_of_pos hn_pos _).trans_le hr_lb
    exact (div_pos_iff_of_pos_right (Real.sqrt_pos.2 hn_pos)).1 this
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln2_lt1 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp two_pos]; linarith [Real.exp_one_gt_d9]
  have hc3_16_ln : 4 * c₃ * Real.log 2 ≤ 1 / 16 := by
    have hm : c₃ * Real.log 2 ≤ (1 / 64) * 1 :=
      mul_le_mul hc₃_16 hln2_lt1.le hln2_pos.le (by norm_num)
    linarith
  have hc3_c'_ln : 4 * c₃ * Real.log 2 ≤ c' ^ 2 / 4 := by
    have hm : c₃ * Real.log 2 ≤ (c' ^ 2 / 16) * 1 :=
      mul_le_mul hc₃_c' hln2_lt1.le hln2_pos.le (by positivity)
    linarith
  have hexp_16_le : Real.exp (-(1 / 16) * (n : ℝ) ^ (1 / 4 : ℝ)) ≤
      (2 : ℝ) ^ (-4 * c₃ * (n : ℝ) ^ (1 / 4 : ℝ)) := by
    rw [Real.rpow_def_of_pos two_pos, Real.exp_le_exp]
    have hm := mul_le_mul_of_nonneg_right hc3_16_ln (Real.rpow_nonneg hn_pos.le (1 / 4 : ℝ))
    linarith
  have hexp_c'_le : Real.exp (-(c' ^ 2 / 4) * (n : ℝ) ^ (1 / 4 : ℝ)) ≤
      (2 : ℝ) ^ (-4 * c₃ * (n : ℝ) ^ (1 / 4 : ℝ)) := by
    rw [Real.rpow_def_of_pos two_pos, Real.exp_le_exp]
    have hm := mul_le_mul_of_nonneg_right hc3_c'_ln (Real.rpow_nonneg hn_pos.le (1 / 4 : ℝ))
    linarith
  let GoodU : Set (OrthogonalGroup (n + 1)) :=
    {U | ‖x‖ - 1 ≤ ‖tolControl U x‖ ∧ ‖y‖ - 1 ≤ ‖tolControl U y‖ ∧
      c * (n : ℝ) ^ (3 / 8 : ℝ) - 1 ≤ ‖tolControl U (x - y)‖}
  have hmC : ∀ z : Euc (n + 1), Measurable fun U : OrthogonalGroup (n + 1) ↦ ‖tolControl U z‖ :=
    fun z ↦ (continuous_norm.comp
      ((continuous_tolControl_uncurry n).comp (continuous_id.prodMk continuous_const))).measurable
  have hGoodUm : MeasurableSet GoodU :=
    (measurableSet_le measurable_const (hmC x)).inter
      ((measurableSet_le measurable_const (hmC y)).inter
        (measurableSet_le measurable_const (hmC (x - y))))
  have hGoodUc_prob : (haarOrthogonal (n + 1)).real GoodUᶜ ≤
      (1 / 2) * (2 : ℝ) ^ (-4 * c₃ * (n : ℝ) ^ (1 / 4 : ℝ)) := by
    have hclm := tolerant_clm_goodxy hn4 hsh_cond hx hy hxy
    rw [probReal_compl_eq_one_sub hGoodUm]
    linarith [htail1, mul_le_mul_of_nonneg_left hexp_16_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hslice_le : ∀ U ∈ GoodU,
      (nazarovDraw n N).real {g | (U, g) ∈ tolerantStar r x y} ≤
        (1 / 2) * (2 : ℝ) ^ (-4 * c₃ * (n : ℝ) ^ (1 / 4 : ℝ)) := by
    rintro U ⟨hxC_lb, hyC_lb, hxyC_lb⟩
    set x' := tolControl U x
    set y' := tolControl U y
    have hslice_eq : {g : Fin N → Euc n | (U, g) ∈ tolerantStar r x y} =
        {g | ∃ ℓ : Fin N, x' ∈ nazarovUniqueFlap r g ℓ ∧ y' ∈ nazarovUniqueFlap r g ℓ} := by
      ext g; simp [mem_tolerantStar_iff, flapSupport_eq_singleton_iff, x', y']
    rw [hslice_eq]
    by_cases hballs : ‖x'‖ ≤ √(n : ℝ) ∧ ‖y'‖ ≤ √(n : ℝ)
    · have hsn_le_sn1 : √(n : ℝ) ≤ √((n + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by push_cast; linarith)
      have hx'_lb : √(n : ℝ) - C_τ ≤ ‖x'‖ := by rw [hCτ_eq]; linarith [hx.1]
      have hy'_lb : √(n : ℝ) - C_τ ≤ ‖y'‖ := by rw [hCτ_eq]; linarith [hy.1]
      have hx'_gt : (3 / 4) * √(n : ℝ) ≤ ‖x'‖ := by linarith
      have hy'_gt : (3 / 4) * √(n : ℝ) ≤ ‖y'‖ := by linarith
      have hxy'_diff_sq : (2 * δ) * (n : ℝ) ^ (3 / 4 : ℝ) ≤ ‖x' - y'‖ ^ 2 := by
        have hsub_eq : x' - y' = tolControl U (x - y) := (map_sub (tolControl U) x y).symm
        rw [hsub_eq]
        have h1 : (c / 2) * (n : ℝ) ^ (3 / 8 : ℝ) ≤ ‖tolControl U (x - y)‖ := by linarith
        have hsq := mul_self_le_mul_self (by linarith) h1
        have h2 : ((c / 2) * (n : ℝ) ^ (3 / 8 : ℝ)) * ((c / 2) * (n : ℝ) ^ (3 / 8 : ℝ)) =
            (c ^ 2 / 4) * (n : ℝ) ^ (3 / 4 : ℝ) := by
          rw [mul_mul_mul_comm, ← Real.rpow_add hn_pos,
            show (3 / 8 : ℝ) + 3 / 8 = 3 / 4 by norm_num]
          ring
        have hδ_le' : 2 * δ ≤ c ^ 2 / 4 := by linarith
        calc (2 * δ) * (n : ℝ) ^ (3 / 4 : ℝ)
            ≤ (c ^ 2 / 4) * (n : ℝ) ^ (3 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right hδ_le' (Real.rpow_nonneg hn_pos.le _)
          _ ≤ ‖tolControl U (x - y)‖ ^ 2 := by rw [sq]; linarith
      have hCτ_s1_full : 2 * C_τ * √(n : ℝ) ≤ (δ / 2) * (n : ℝ) ^ (3 / 4 : ℝ) := by
        have := mul_le_mul_of_nonneg_right hCτ_s1 (Real.rpow_nonneg hn_pos.le (3 / 4 : ℝ))
        rwa [mul_assoc, ← Real.rpow_add hn_pos, show (-1 / 4 : ℝ) + 3 / 4 = 1 / 2 by norm_num,
          ← Real.sqrt_eq_rpow] at this
      have hmax_le : max (c₁ / (N : ℝ))
          (2 * Real.exp (-(c' ^ 2 / 2) * (n : ℝ) ^ (1 / 4 : ℝ))) ≤
          (1 / 2) * (2 : ℝ) ^ (-4 * c₃ * (n : ℝ) ^ (1 / 4 : ℝ)) := by
        refine max_le ?_ ?_
        · have hc1_div : c₁ / (N : ℝ) ≤ c₁ * (2 : ℝ) ^ (-√(n : ℝ)) := by
            rw [Real.rpow_neg two_pos.le, ← div_eq_mul_inv]
            exact div_le_div_of_nonneg_left hc₁.le (by positivity) hceil_lb
          exact hc1_div.trans (htail3.trans
            (mul_le_mul_of_nonneg_left hexp_16_le (by norm_num)))
        · exact htail2.trans (mul_le_mul_of_nonneg_left hexp_c'_le (by norm_num))
      rcases le_total ‖y'‖ ‖x'‖ with hle | hle
      · exact (prob_same_uniqueFlap_ordered_le hn1 hr_pos hc₁ hδ_pos hc'_eq hstd_r hr_lb hr_ub
          hc'_ge1 hCτ_pos hCτ_s1_full hCτ_s2 hδ_n hy'_lb hy'_gt hle hballs.1
          hxy'_diff_sq).trans hmax_le
      · have hsymm : {g : Fin N → Euc n |
            ∃ ℓ, x' ∈ nazarovUniqueFlap r g ℓ ∧ y' ∈ nazarovUniqueFlap r g ℓ} =
            {g | ∃ ℓ, y' ∈ nazarovUniqueFlap r g ℓ ∧ x' ∈ nazarovUniqueFlap r g ℓ} := by
          ext g; exact exists_congr fun _ ↦ and_comm
        rw [hsymm]
        rw [norm_sub_rev] at hxy'_diff_sq
        exact (prob_same_uniqueFlap_ordered_le hn1 hr_pos hc₁ hδ_pos hc'_eq hstd_r hr_lb hr_ub
          hc'_ge1 hCτ_pos hCτ_s1_full hCτ_s2 hδ_n hx'_lb hx'_gt hle hballs.2
          hxy'_diff_sq).trans hmax_le
    · have hemp : {g : Fin N → Euc n |
          ∃ ℓ : Fin N, x' ∈ nazarovUniqueFlap r g ℓ ∧ y' ∈ nazarovUniqueFlap r g ℓ} = ∅ := by
        ext g
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists]
        rintro ℓ ⟨hxU, hyU⟩
        exact hballs ⟨by simpa using hxU.1.1, by simpa using hyU.1.1⟩
      rw [hemp, measureReal_empty]; positivity
  have hsub_star : tolerantStar (N := N) r x y ⊆
      (GoodUᶜ ×ˢ Set.univ) ∪ (tolerantStar (N := N) r x y ∩ (GoodU ×ˢ Set.univ)) := fun Ug hUg ↦ by
    by_cases hU : Ug.1 ∈ GoodU
    · exact Or.inr ⟨hUg, hU, trivial⟩
    · exact Or.inl ⟨hU, trivial⟩
  have hterm1 : ((haarOrthogonal (n + 1)).prod (nazarovDraw n N)).real (GoodUᶜ ×ˢ Set.univ) =
      (haarOrthogonal (n + 1)).real GoodUᶜ := by
    rw [measureReal_prod_prod, probReal_univ, mul_one]
  have hm_inter : MeasurableSet (tolerantStar (N := N) r x y ∩ (GoodU ×ˢ Set.univ)) :=
    (measurableSet_tolerantStar (N := N) r x y).inter (hGoodUm.prod MeasurableSet.univ)
  have hterm2 : ((haarOrthogonal (n + 1)).prod (nazarovDraw n N)).real
      (tolerantStar (N := N) r x y ∩ (GoodU ×ˢ Set.univ)) ≤
      (1 / 2) * (2 : ℝ) ^ (-4 * c₃ * (n : ℝ) ^ (1 / 4 : ℝ)) := by
    rw [measureReal_def, Measure.prod_apply hm_inter]
    set bound_val := (1 / 2) * (2 : ℝ) ^ (-4 * c₃ * (n : ℝ) ^ (1 / 4 : ℝ))
    have hl_le : ∫⁻ U, nazarovDraw n N {g | (U, g) ∈ tolerantStar r x y ∩ (GoodU ×ˢ Set.univ)}
        ∂haarOrthogonal (n + 1) ≤ ENNReal.ofReal bound_val := by
      calc ∫⁻ U, nazarovDraw n N {g | (U, g) ∈ tolerantStar r x y ∩ (GoodU ×ˢ Set.univ)}
            ∂haarOrthogonal (n + 1)
          ≤ ∫⁻ _, ENNReal.ofReal bound_val ∂haarOrthogonal (n + 1) := by
            refine lintegral_mono fun U ↦ ?_
            by_cases hU : U ∈ GoodU
            · have heq : {g : Fin N → Euc n |
                  (U, g) ∈ tolerantStar (N := N) r x y ∩ (GoodU ×ˢ Set.univ)} =
                  {g : Fin N → Euc n | (U, g) ∈ tolerantStar (N := N) r x y} := by ext g; simp [hU]
              rw [heq, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
              exact ENNReal.ofReal_le_ofReal (hslice_le U hU)
            · simp [hU]
        _ = ENNReal.ofReal bound_val := by rw [lintegral_const, measure_univ, mul_one]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hl_le).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hub := (measureReal_mono hsub_star).trans
    (measureReal_union_le (μ := (haarOrthogonal (n + 1)).prod (nazarovDraw n N)) _ _)
  rw [hterm1] at hub
  linarith

/-- **Lemma 27 (`lem:xynear`, `anindya-indistinguishability.tex:132-134, 193-331`)**:
for any constants $c_1 > 0$, $0 < \tau \le 1$, and $c > 0$, there exist $c_{3,\max} > 0$ and
$n_0 \in \mathbb{N}$ such that for every $0 < c_3 \le c_{3,\max}$, every $n \ge n_0$, and every
$x, y \in \mathrm{Shell}_{n+1}$ with $\|x - y\| > c n^{3/8}$, we have
$\Pr[\star] \le 2^{-4 c_3 n^{1/4}}$. -/
theorem tolerant_lem_xynear {c₁ τ c : ℝ} (hc₁ : 0 < c₁) (_hτ0 : 0 < τ) (_hτ1 : τ ≤ 1)
    (hc : 0 < c) :
    ∃ c₃_max : ℝ, 0 < c₃_max ∧ ∃ n₀ : ℕ, ∀ c₃ : ℝ, 0 < c₃ → c₃ ≤ c₃_max →
      ∀ n ≥ n₀, ∀ x y : Euc (n + 1),
        x ∈ tolerantShell n τ → y ∈ tolerantShell n τ →
        c * (n : ℝ) ^ (3 / 8 : ℝ) < ‖x - y‖ →
        ((haarOrthogonal (n + 1)).prod (nazarovDraw n (nazarovDefaultN n))).real
          (tolerantStar (nazarovRadius n (nazarovDefaultN n) c₁) x y) ≤
          (2 : ℝ) ^ (-4 * c₃ * (n : ℝ) ^ (1 / 4 : ℝ)) := by
  set δ : ℝ := min 1 (c ^ 2 / 16)
  have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
  set c' : ℝ := √δ / 8
  have hc'_pos : 0 < c' := by positivity
  set c₃_max : ℝ := min (1 / 64) (c' ^ 2 / 16)
  have hc₃_max_pos : 0 < c₃_max := lt_min (by norm_num) (by positivity)
  set C_τ : ℝ := √(2 * Real.log (2 / τ)) + 1
  have hCτ_pos : 0 < C_τ := by positivity
  have htend_n4 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have htend_n8 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 8 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have htend_inv4 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-1 / 4 : ℝ)) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ (n : ℝ) ^ (-1 / 4 : ℝ)) = fun n : ℕ ↦ ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ :=
      funext fun n ↦ by rw [show (-1 / 4 : ℝ) = -(1 / 4) by ring, Real.rpow_neg (Nat.cast_nonneg n)]
    rw [heq]; exact tendsto_inv_atTop_zero.comp htend_n4
  have htend_2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ √(n : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have htend_inv2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-√(n : ℝ))) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ (2 : ℝ) ^ (-√(n : ℝ))) = fun n : ℕ ↦ ((2 : ℝ) ^ √(n : ℝ))⁻¹ :=
      funext fun n ↦ Real.rpow_neg two_pos.le _
    rw [heq]; exact tendsto_inv_atTop_zero.comp htend_2
  have hev_rad : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (1 / 4 : ℝ) ≤
        nazarovRadius n (nazarovDefaultN n) c₁ / √(n : ℝ) ∧
      nazarovRadius n (nazarovDefaultN n) c₁ ≤ 3 * (n : ℝ) ^ (3 / 4 : ℝ) ∧
      stdPhi (nazarovRadius n (nazarovDefaultN n) c₁ / √(n : ℝ)) =
        1 - c₁ / (nazarovDefaultN n : ℝ) := by
    have hev_c1 := htend_inv2.eventually (ge_mem_nhds hc₁)
    have hev_72 := htend_2.eventually (eventually_ge_atTop (72 * c₁))
    have hlogr : Tendsto (fun n : ℕ ↦
        Real.log (nazarovRadius n (nazarovDefaultN n) c₁) / √(n : ℝ)) atTop (𝓝 0) := by
      have hln_div_sn : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / √(n : ℝ)) atTop (𝓝 0) := by
        have hsn := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
        refine squeeze_zero' ?_ ?_ (by
          simpa using
            (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hsn)).const_mul 4)
        · filter_upwards [eventually_ge_atTop 1] with n hn
          exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (Real.sqrt_nonneg _)
        · filter_upwards [eventually_ge_atTop 1] with n hn
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
          have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn_pos
          have hsq1 := mul_self_le_mul_self (Real.sqrt_nonneg _)
            (by linarith [Real.add_one_le_exp √(√(n : ℝ))] :
              √(√(n : ℝ)) ≤ Real.exp √(√(n : ℝ)))
          rw [Real.mul_self_sqrt (Real.sqrt_nonneg _), ← Real.exp_add, ← two_mul] at hsq1
          have hsq2 := mul_self_le_mul_self (Real.sqrt_nonneg _) hsq1
          rw [Real.mul_self_sqrt hn_pos.le, ← Real.exp_add,
            show 2 * √(√(n : ℝ)) + 2 * √(√(n : ℝ)) = 4 * √(√(n : ℝ)) by ring] at hsq2
          have hlog_le := Real.log_le_log hn_pos hsq2
          rw [Real.log_exp] at hlog_le
          calc Real.log (n : ℝ) / √(n : ℝ) ≤ (4 * √(√(n : ℝ))) / √(n : ℝ) :=
                div_le_div_of_nonneg_right hlog_le hsn_pos.le
            _ = 4 * (√(√(n : ℝ)))⁻¹ := by
                have hss_pos : 0 < √(√(n : ℝ)) := Real.sqrt_pos.2 hsn_pos
                rw [eq_mul_inv_iff_mul_eq₀ hss_pos.ne', div_mul_eq_mul_div, mul_assoc,
                  Real.mul_self_sqrt hsn_pos.le, mul_div_cancel_right₀ _ hsn_pos.ne']
      have hconst_sn : Tendsto (fun n : ℕ ↦ Real.log 6 / √(n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      have hsum0 : Tendsto
          (fun n : ℕ ↦ Real.log 6 / √(n : ℝ) + 2 * (Real.log (n : ℝ) / √(n : ℝ)))
          atTop (𝓝 0) := by
        simpa using hconst_sn.add (hln_div_sn.const_mul 2)
      refine squeeze_zero' ?_ ?_ hsum0
      · filter_upwards [eventually_ge_atTop 90000, hev_c1, hev_72] with n hn _ h72
        have hceil_lb : (2 : ℝ) ^ √(n : ℝ) ≤ (nazarovDefaultN n : ℝ) := Nat.le_ceil _
        have hz2 := two_lt_nazarovRadius_div_sqrt (n := n) (by omega) hc₁ (h72.trans hceil_lb)
        have hsn_ge1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ n))
        have hr_gt1 : 1 ≤ nazarovRadius n (nazarovDefaultN n) c₁ := by
          have hsn_pos : 0 < √(n : ℝ) := by positivity
          have := mul_lt_mul_of_pos_right hz2 hsn_pos
          rw [div_mul_cancel₀ _ hsn_pos.ne'] at this; nlinarith
        exact div_nonneg (Real.log_nonneg hr_gt1) (Real.sqrt_nonneg _)
      · filter_upwards [eventually_ge_atTop 90000, hev_c1, hev_72] with n hn hc1 h72
        set N := nazarovDefaultN n
        have hceil_lb : (2 : ℝ) ^ √(n : ℝ) ≤ (N : ℝ) := Nat.le_ceil _
        have h2_ge1 : 1 ≤ (2 : ℝ) ^ √(n : ℝ) :=
          Real.one_le_rpow (by norm_num) (Real.sqrt_nonneg _)
        have hceil_ub : (N : ℝ) ≤ 2 * (2 : ℝ) ^ √(n : ℝ) := by
          have hlt : (N : ℝ) ≤ (2 : ℝ) ^ √(n : ℝ) + 1 := by
            dsimp [N]; rw [nazarovDefaultN_eq_ceil]
            exact (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ √(n : ℝ))).le
          linarith [h2_ge1]
        have hr_pos : 0 < nazarovRadius n N c₁ :=
          nazarovRadius_pos (by omega) hc₁ (by linarith [h72.trans hceil_lb])
        have hr_sq := nazarovRadius_sq_le_six_mul_sqrt hn hc₁ hc1 hceil_ub (h72.trans hceil_lb)
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hsn_le_n : √(n : ℝ) ≤ n := by
          rw [Real.sqrt_le_iff]
          have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
          exact ⟨hn_pos.le, by nlinarith⟩
        have hr_le : nazarovRadius n N c₁ ≤ 6 * (n : ℝ) ^ 2 := by
          refine (sq_le_sq₀ hr_pos.le (by positivity)).1 ?_
          have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
          have h1 : (nazarovRadius n N c₁) ^ 2 ≤ 6 * (n : ℝ) ^ 2 := by
            have hm := mul_le_mul_of_nonneg_left hsn_le_n (by positivity : 0 ≤ 6 * (n : ℝ))
            linarith [sq (n : ℝ)]
          have h2 : 6 * (n : ℝ) ^ 2 ≤ (6 * (n : ℝ) ^ 2) ^ 2 := by
            nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 1), pow_le_pow_left₀ zero_le_one this 2]
          exact h1.trans h2
        have hlog_r := Real.log_le_log hr_pos hr_le
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog_r
        have := div_le_div_of_nonneg_right hlog_r (Real.sqrt_nonneg (n : ℝ))
        linarith [show (Real.log 6 + ↑(2 : ℕ) * Real.log (n : ℝ)) / √(n : ℝ) =
          Real.log 6 / √(n : ℝ) + 2 * (Real.log (n : ℝ) / √(n : ℝ)) by push_cast; ring]
    have hconst_c1 : Tendsto (fun n : ℕ ↦ |Real.log ((3 / 4) / c₁)| / √(n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    filter_upwards [eventually_ge_atTop 90000, hev_c1, hev_72,
      hlogr.eventually (gt_mem_nhds (by positivity : 0 < (1 / 16) * Real.log 2)),
      hconst_c1.eventually (gt_mem_nhds (by positivity : 0 < (1 / 16) * Real.log 2))]
      with n hn hc1 h72 hlr hlc
    set N := nazarovDefaultN n
    set r := nazarovRadius n N c₁
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hceil_lb : (2 : ℝ) ^ √(n : ℝ) ≤ (N : ℝ) := Nat.le_ceil _
    have h2_ge1 : 1 ≤ (2 : ℝ) ^ √(n : ℝ) := Real.one_le_rpow (by norm_num) (Real.sqrt_nonneg _)
    have hceil_ub : (N : ℝ) ≤ 2 * (2 : ℝ) ^ √(n : ℝ) := by
      have hlt : (N : ℝ) ≤ (2 : ℝ) ^ √(n : ℝ) + 1 := by
        dsimp [N]; rw [nazarovDefaultN_eq_ceil]
        exact (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ √(n : ℝ))).le
      linarith [h2_ge1]
    have hr_pos : 0 < r := nazarovRadius_pos (by omega) hc₁ (by linarith [h72.trans hceil_lb])
    have hlow := nazarovRadius_sq_lower (n := n) (N := N) (by omega) hc₁ (h72.trans hceil_lb)
    have hsqrt_ge1 : 1 ≤ √((n : ℝ) / (2 * π)) := by
      rw [Real.one_le_sqrt, one_le_div (by positivity)]
      have : (90000 : ℝ) ≤ n := by exact_mod_cast hn
      linarith [Real.pi_lt_four]
    have harg_ge : ((3 / 4) / c₁) * (2 : ℝ) ^ √(n : ℝ) ≤
        (3 / 4) * ((N : ℝ) / c₁) * √((n : ℝ) / (2 * π)) := by
      calc ((3 / 4) / c₁) * (2 : ℝ) ^ √(n : ℝ)
          ≤ ((3 / 4) / c₁) * (N : ℝ) * 1 := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left hceil_lb (by positivity)
        _ ≤ ((3 / 4) * ((N : ℝ) / c₁)) * √((n : ℝ) / (2 * π)) := by
            rw [show (3 / 4) / c₁ * (N : ℝ) = (3 / 4) * ((N : ℝ) / c₁) by ring]
            exact mul_le_mul_of_nonneg_left hsqrt_ge1 (by positivity)
    have hlog_lb : Real.log ((3 / 4) / c₁) + √(n : ℝ) * Real.log 2 ≤
        Real.log ((3 / 4) * ((N : ℝ) / c₁) * √((n : ℝ) / (2 * π))) := by
      have := Real.log_le_log (by positivity) harg_ge
      rwa [Real.log_mul (by positivity) (by positivity),
        Real.rpow_def_of_pos two_pos, Real.log_exp, mul_comm (Real.log 2)] at this
    have hr2_lb : (7 / 8) * √(n : ℝ) * Real.log 2 ≤ r ^ 2 / (2 * (n : ℝ)) := by
      have h1 : Real.log r < (1 / 16) * Real.log 2 * √(n : ℝ) :=
        (div_lt_iff₀ (by positivity)).1 hlr
      have h2 : |Real.log ((3 / 4) / c₁)| < (1 / 16) * Real.log 2 * √(n : ℝ) :=
        (div_lt_iff₀ (by positivity)).1 hlc
      dsimp [r] at h1 ⊢
      linarith [neg_abs_le (Real.log ((3 / 4) / c₁))]
    have hln2_gt : (4 / 7 : ℝ) ≤ Real.log 2 := by
      rw [Real.le_log_iff_exp_le two_pos]
      have h := Real.exp_one_lt_d9
      by_contra hnot; push Not at hnot
      have h7 := pow_lt_pow_left₀ hnot two_pos.le (by omega : 7 ≠ 0)
      rw [← Real.exp_nat_mul, show (7 : ℕ) * (4 / 7 : ℝ) = 4 by norm_num] at h7
      have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      have h4_lt : (Real.exp 1) ^ 4 < 128 :=
        (pow_lt_pow_left₀ h (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
      rw [he4] at h7
      linarith [show (2 : ℝ) ^ 7 = 128 by norm_num]
    have hr_div_lb : (n : ℝ) ^ (1 / 4 : ℝ) ≤ r / √(n : ℝ) := by
      refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
      rw [div_pow, Real.sq_sqrt hn_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      norm_num; rw [← Real.sqrt_eq_rpow]
      have h1 : √(n : ℝ) * (n : ℝ) ≤ r ^ 2 := by
        have h2 := (le_div_iff₀ (by positivity : 0 < 2 * (n : ℝ))).1 hr2_lb
        have hm := mul_le_mul_of_nonneg_left hln2_gt (by positivity : 0 ≤ (7 / 8) * √(n : ℝ))
        have hm2 := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 2 * (n : ℝ))
        linarith only [h2, hm2]
      exact (le_div_iff₀ hn_pos).2 h1
    have hr_ub_val : r ≤ 3 * (n : ℝ) ^ (3 / 4 : ℝ) := by
      have hr_sq := nazarovRadius_sq_le_six_mul_sqrt hn hc₁ hc1 hceil_ub (h72.trans hceil_lb)
      refine (sq_le_sq₀ hr_pos.le (by positivity)).1 ?_
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hn_pos.le,
        show (3 / 4 : ℝ) * (2 : ℕ) = 3 / 2 by norm_num]
      have h32 : (n : ℝ) * √(n : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hn_pos.le (by norm_num)]
        norm_num
      dsimp [r]
      rw [← h32]
      have h9 : (3 : ℝ) ^ 2 = 9 := by norm_num
      rw [h9]
      linarith [mul_nonneg hn_pos.le (Real.sqrt_nonneg (n : ℝ))]
    exact ⟨hr_div_lb, hr_ub_val,
      stdPhi_nazarovRadius (by omega) hc₁ (by linarith [h72.trans hceil_lb])⟩
  have hev_shell : ∀ᶠ n : ℕ in atTop,
      4 * √(2 * Real.log (2 / τ)) ≤ √((n + 1 : ℕ) : ℝ) ∧
      4 * C_τ ≤ √(n : ℝ) ∧
      2 ≤ (c / 2) * (n : ℝ) ^ (3 / 8 : ℝ) ∧
      1 ≤ c' * (n : ℝ) ^ (1 / 8 : ℝ) ∧
      (2 * C_τ) * (n : ℝ) ^ (-1 / 4 : ℝ) ≤ δ / 2 ∧
      6 * C_τ * (n : ℝ) ^ (-1 / 4 : ℝ) ≤ δ / 4 ∧
      δ * (n : ℝ) ^ (-1 / 4 : ℝ) ≤ 1 / 2 := by
    have hsn1 := Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hsn := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hn38 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 8 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hsn1.eventually (eventually_ge_atTop _),
      hsn.eventually (eventually_ge_atTop (4 * C_τ)),
      hn38.eventually (eventually_ge_atTop (4 / c)),
      htend_n8.eventually (eventually_ge_atTop (1 / c')),
      htend_inv4.eventually (ge_mem_nhds (by positivity : 0 < (δ / 2) / (2 * C_τ))),
      htend_inv4.eventually (ge_mem_nhds (by positivity : 0 < (δ / 4) / (6 * C_τ))),
      htend_inv4.eventually (ge_mem_nhds (by positivity : 0 < (1 / 2) / δ))]
      with n h1 h2 h3 h4 h5 h6 h7
    refine ⟨h1, h2, ?_, ?_, ?_, ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ c / 2 by positivity)
      linarith [show (c / 2) * (4 / c) = 2 by field_simp; ring]
    · have := mul_le_mul_of_nonneg_left h4 hc'_pos.le
      rwa [mul_one_div_cancel hc'_pos.ne'] at this
    · have := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 2 * C_τ)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    · have := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 6 * C_τ)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    · have := mul_le_mul_of_nonneg_left h7 hδ_pos.le
      rwa [mul_div_cancel₀ _ hδ_pos.ne'] at this
  have hev_tails : ∀ᶠ n : ℕ in atTop,
      6 * Real.exp (-(1 / 8) * (n : ℝ) ^ (1 / 4 : ℝ)) ≤
        (1 / 2) * Real.exp (-(1 / 16) * (n : ℝ) ^ (1 / 4 : ℝ)) ∧
      2 * Real.exp (-(c' ^ 2 / 2) * (n : ℝ) ^ (1 / 4 : ℝ)) ≤
        (1 / 2) * Real.exp (-(c' ^ 2 / 4) * (n : ℝ) ^ (1 / 4 : ℝ)) ∧
      c₁ * (2 : ℝ) ^ (-√(n : ℝ)) ≤
        (1 / 2) * Real.exp (-(1 / 16) * (n : ℝ) ^ (1 / 4 : ℝ)) := by
    have h1 := htend_n4.eventually (eventually_ge_atTop (16 * Real.log 12))
    have h2 := htend_n4.eventually (eventually_ge_atTop ((4 / c' ^ 2) * Real.log 4))
    have hln2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      rw [Real.le_log_iff_exp_le two_pos]
      by_contra hnot; push Not at hnot
      have := mul_lt_mul'' hnot hnot two_pos.le two_pos.le
      rw [← Real.exp_add, add_halves] at this
      linarith [Real.exp_one_lt_d9]
    have h3 := htend_n4.eventually (eventually_ge_atTop (4 * |Real.log (2 * c₁)|))
    filter_upwards [eventually_ge_atTop 1, h1, h2, h3] with n hn1 h1n h2n h3n
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    refine ⟨?_, ?_, ?_⟩
    · have hlog12 : Real.log 12 ≤ (1 / 16) * (n : ℝ) ^ (1 / 4 : ℝ) := by linarith
      have hexp12 : (12 : ℝ) ≤ Real.exp ((1 / 16) * (n : ℝ) ^ (1 / 4 : ℝ)) := by
        rw [← Real.log_le_iff_le_exp (by norm_num)]; exact hlog12
      have hmul := mul_le_mul_of_nonneg_right hexp12
        (Real.exp_pos (-(1 / 8) * (n : ℝ) ^ (1 / 4 : ℝ))).le
      rw [← Real.exp_add,
        show (1 / 16) * (n : ℝ) ^ (1 / 4 : ℝ) + -(1 / 8) * (n : ℝ) ^ (1 / 4 : ℝ) =
          -(1 / 16) * (n : ℝ) ^ (1 / 4 : ℝ) by ring] at hmul
      linarith
    · have hlog4 : Real.log 4 ≤ (c' ^ 2 / 4) * (n : ℝ) ^ (1 / 4 : ℝ) := by
        have := mul_le_mul_of_nonneg_left h2n (by positivity : 0 ≤ c' ^ 2 / 4)
        rwa [show (c' ^ 2 / 4) * (4 / c' ^ 2 * Real.log 4) = Real.log 4 by field_simp] at this
      have hexp4 : (4 : ℝ) ≤ Real.exp ((c' ^ 2 / 4) * (n : ℝ) ^ (1 / 4 : ℝ)) := by
        rw [← Real.log_le_iff_le_exp (by norm_num)]; exact hlog4
      have hmul := mul_le_mul_of_nonneg_right hexp4
        (Real.exp_pos (-(c' ^ 2 / 2) * (n : ℝ) ^ (1 / 4 : ℝ))).le
      rw [← Real.exp_add,
        show (c' ^ 2 / 4) * (n : ℝ) ^ (1 / 4 : ℝ) + -(c' ^ 2 / 2) * (n : ℝ) ^ (1 / 4 : ℝ) =
          -(c' ^ 2 / 4) * (n : ℝ) ^ (1 / 4 : ℝ) by ring] at hmul
      linarith
    · have hsn_ge_n4 : (n : ℝ) ^ (1 / 4 : ℝ) ≤ √(n : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
      have h2_le : c₁ * (2 : ℝ) ^ (-√(n : ℝ)) ≤
          (1 / 2) * ((2 * c₁) * Real.exp (-(1 / 2) * (n : ℝ) ^ (1 / 4 : ℝ))) := by
        rw [Real.rpow_def_of_pos two_pos]
        have hm1 : (1 / 2) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ Real.log 2 * √(n : ℝ) :=
          mul_le_mul hln2_ge hsn_ge_n4 (Real.rpow_nonneg (Nat.cast_nonneg n) _) (by positivity)
        have hexp_le : Real.exp (Real.log 2 * -√(n : ℝ)) ≤
            Real.exp (-(1 / 2) * (n : ℝ) ^ (1 / 4 : ℝ)) :=
          Real.exp_le_exp.2 (by linarith)
        linarith [mul_le_mul_of_nonneg_left hexp_le hc₁.le]
      have hlog_2c1 : Real.log (2 * c₁) ≤ (1 / 4) * (n : ℝ) ^ (1 / 4 : ℝ) := by
        linarith [le_abs_self (Real.log (2 * c₁))]
      have hexp_2c1 : 2 * c₁ ≤ Real.exp ((1 / 4) * (n : ℝ) ^ (1 / 4 : ℝ)) := by
        rw [← Real.log_le_iff_le_exp (by positivity)]; exact hlog_2c1
      calc c₁ * (2 : ℝ) ^ (-√(n : ℝ))
          ≤ (1 / 2) * (Real.exp ((1 / 4) * (n : ℝ) ^ (1 / 4 : ℝ)) *
              Real.exp (-(1 / 2) * (n : ℝ) ^ (1 / 4 : ℝ))) :=
            h2_le.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hexp_2c1 (Real.exp_pos _).le) (by norm_num))
        _ = (1 / 2) * Real.exp (-(1 / 4) * (n : ℝ) ^ (1 / 4 : ℝ)) := by
            rw [← Real.exp_add]; congr 2; ring
        _ ≤ (1 / 2) * Real.exp (-(1 / 16) * (n : ℝ) ^ (1 / 4 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
            have hrp_nn : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
            linarith
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    (((eventually_ge_atTop 90000).and hev_rad).and (hev_shell.and hev_tails))
  refine ⟨c₃_max, hc₃_max_pos, n₀, fun c₃ _hc₃0 hc₃_ub n hn x y hx hy hxy ↦ ?_⟩
  obtain ⟨⟨hn90, hr_lb, hr_ub, hstd_r⟩, ⟨hsh_cond, hCτ_sn, hc_n38, hc'_ge1, hCτ_s1, hCτ_s2, hδ_n⟩,
    ⟨htail1, htail2, htail3⟩⟩ := hn₀ n hn
  exact tolerantStar_prob_le_of_asymp (by omega) hc₁ hδ_pos (min_le_right _ _) rfl hCτ_pos rfl
    (hc₃_ub.trans (min_le_left _ _)) (hc₃_ub.trans (min_le_right _ _)) (Nat.le_ceil _)
    hr_lb hr_ub hstd_r hsh_cond hCτ_sn hc_n38 hc'_ge1 hCτ_s1 hCτ_s2 hδ_n htail1 htail2 htail3
    hx hy hxy

/-! ### Lemma 25 (`lemma:bad-is-unlikely`) and Theorem 2 (`thm:tolerant`) -/

/-- **Lemma 25 (`lemma:bad-is-unlikely`, `anindya-indistinguishability.tex:79-145`)**:
for any constants $c_1 > 0$, $0 < c_2 < 1/2$, and $0 < \tau \le 1$, there exist constants
$c_3 > 0$ and $n_0 \in \mathbb{N}$ such that for every $n \ge n_0$ and every finite query set
$Q \subseteq \mathbb{R}^{n+1}$ of size $|Q| \le 2^{c_3 n^{1/4}}$, we have
$\Pr[\mathrm{Bad}] \le 2^{-2 c_3 n^{1/4}}$ (hence $\Pr[\mathrm{Bad}] = o(1)$). -/
theorem bad_is_unlikely {c₁ c₂ τ : ℝ} (hc₁ : 0 < c₁) (hc₂0 : 0 < c₂) (hc₂1 : c₂ < 1 / 2)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ Q : Finset (Euc (n + 1)),
      (Q.card : ℝ) ≤ (2 : ℝ) ^ (c₃ * (n : ℝ) ^ (1 / 4 : ℝ)) →
      ((haarOrthogonal (n + 1)).prod (nazarovDraw n (nazarovDefaultN n))).real
        (tolerantBad (nazarovRadius n (nazarovDefaultN n) c₁) c₂ τ Q) ≤
        (2 : ℝ) ^ (-2 * c₃ * (n : ℝ) ^ (1 / 4 : ℝ)) := by
  have hgap_pos : 0 < tolerantGapWidth c₂ := (tolerantQuantile_order hc₂0 hc₂1).2.2.2.2
  -- Fix threshold constant `c := tolerantGapWidth c₂ / 8 > 0` (valid for all `0 < c₃ ≤ 1` since
  -- `4 * √(c₃ + 1) ≤ 4 * √2 < 8`!)
  set c : ℝ := tolerantGapWidth c₂ / 8
  have hc_pos : 0 < c := by positivity
  obtain ⟨c₃_max, hc₃_max_pos, n₀, hn₀⟩ := tolerant_lem_xynear hc₁ hτ0 hτ1 hc_pos
  set c₃ : ℝ := min 1 c₃_max
  have hc₃_pos : 0 < c₃ := lt_min one_pos hc₃_max_pos
  have hc_le_far : c ≤ tolerantGapWidth c₂ / (4 * √(c₃ + 1)) := by
    dsimp [c]
    refine div_le_div_of_nonneg_left hgap_pos.le (by positivity) ?_
    have hc3_le1 : c₃ ≤ 1 := min_le_left _ _
    have hs2 : √(c₃ + 1) ≤ 2 := by rw [Real.sqrt_le_iff]; refine ⟨by positivity, by linarith⟩
    linarith
  refine ⟨c₃, hc₃_pos, max 1 n₀, fun n hn Q hQ_card ↦ ?_⟩
  have hn_1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_0 : n₀ ≤ n := le_trans (le_max_right _ _) hn
  set N := nazarovDefaultN n
  set r := nazarovRadius n N c₁
  set P_ug := (haarOrthogonal (n + 1)).prod (nazarovDraw n N)
  -- Each pair `(x, y) ∈ Q ×ˢ Q` has `P_ug.real {tolerantBadPair} ≤ 2^{-4 c₃ n^{1/4}}`!
  have hpair_ub : ∀ p ∈ Q ×ˢ Q,
      P_ug.real {Ug | tolerantBadPair r c₂ τ p.1 p.2 Ug} ≤
        (2 : ℝ) ^ (-4 * c₃ * (n : ℝ) ^ (1 / 4 : ℝ)) := by
    rintro ⟨x, y⟩ hp
    by_cases hsh : x ∈ tolerantShell n τ ∧ y ∈ tolerantShell n τ
    · rcases le_or_gt (‖x - y‖) (c * (n : ℝ) ^ (3 / 8 : ℝ)) with hfar | hnear
      · -- `‖x - y‖ ≤ c n^{3/8}`: bound by `tolerantDiamond` (`tolerant_lem_xyfar`)!
        have hsub : {Ug : OrthogonalGroup (n + 1) × (Fin N → Euc n) |
            tolerantBadPair r c₂ τ x y Ug} ⊆ tolerantDiamond c₂ x y ×ˢ univ :=
          fun Ug ⟨_, _, _, hdist⟩ ↦ ⟨tolerantGapWidth_le_abs_sub hc₂0 hc₂1 hdist, trivial⟩
        have hprod_eq : P_ug.real (tolerantDiamond c₂ x y ×ˢ univ) =
            (haarOrthogonal (n + 1)).real (tolerantDiamond c₂ x y) := by
          dsimp [P_ug]; rw [measureReal_prod_prod, probReal_univ, mul_one]
        exact (measureReal_mono hsub).trans
          (hprod_eq.trans_le (tolerant_lem_xyfar hn_1 hc₂0 hc₂1 hc₃_pos hc_le_far hfar))
      · -- `‖x - y‖ > c n^{3/8}`: bound by `tolerantStar` (`tolerant_lem_xynear`)!
        have hsub : {Ug : OrthogonalGroup (n + 1) × (Fin N → Euc n) |
            tolerantBadPair r c₂ τ x y Ug} ⊆ tolerantStar r x y := fun _ ⟨_, _, hst, _⟩ ↦ hst
        exact (measureReal_mono hsub).trans
          (hn₀ c₃ hc₃_pos (min_le_right _ _) n hn_0 x y hsh.1 hsh.2 hnear)
    · have hemp : {Ug : OrthogonalGroup (n + 1) × (Fin N → Euc n) |
          tolerantBadPair r c₂ τ x y Ug} = ∅ := by
        ext Ug; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨hx, hy, -⟩; exact hsh ⟨hx, hy⟩
      rw [hemp, measureReal_empty]; positivity
  -- Union bound over `Q ×ˢ Q` (`|Q ×ˢ Q| = |Q|^2 ≤ 2^{2 c₃ n^{1/4}}`)
  have hunion : tolerantBad (N := N) r c₂ τ Q =
      ⋃ p ∈ Q ×ˢ Q, {Ug | tolerantBadPair (N := N) r c₂ τ p.1 p.2 Ug} := by
    ext Ug
    simp only [mem_tolerantBad_iff, mem_ofPred_eq, mem_iUnion, Finset.mem_product, Prod.exists,
      exists_prop]
    exact ⟨fun ⟨x, hx, y, hy, h⟩ ↦ ⟨x, y, ⟨hx, hy⟩, h⟩,
      fun ⟨x, y, ⟨hx, hy⟩, h⟩ ↦ ⟨x, hx, y, hy, h⟩⟩
  rw [hunion]
  have hcard_sq : ((Q ×ˢ Q).card : ℝ) ≤ (2 : ℝ) ^ (2 * c₃ * (n : ℝ) ^ (1 / 4 : ℝ)) := by
    rw [Finset.card_product, Nat.cast_mul]
    calc (Q.card : ℝ) * (Q.card : ℝ)
        ≤ (2 : ℝ) ^ (c₃ * (n : ℝ) ^ (1 / 4 : ℝ)) *
            (2 : ℝ) ^ (c₃ * (n : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul hQ_card hQ_card (Nat.cast_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (2 * c₃ * (n : ℝ) ^ (1 / 4 : ℝ)) := by
          rw [← Real.rpow_add two_pos]; congr 1; ring
  calc P_ug.real (⋃ p ∈ Q ×ˢ Q, {Ug | tolerantBadPair (N := N) r c₂ τ p.1 p.2 Ug})
      ≤ ∑ p ∈ Q ×ˢ Q, P_ug.real {Ug | tolerantBadPair (N := N) r c₂ τ p.1 p.2 Ug} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ Q ×ˢ Q, (2 : ℝ) ^ (-4 * c₃ * (n : ℝ) ^ (1 / 4 : ℝ)) :=
        Finset.sum_le_sum hpair_ub
    _ = ((Q ×ˢ Q).card : ℝ) * (2 : ℝ) ^ (-4 * c₃ * (n : ℝ) ^ (1 / 4 : ℝ)) := by
        simp [nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (2 * c₃ * (n : ℝ) ^ (1 / 4 : ℝ)) *
          (2 : ℝ) ^ (-4 * c₃ * (n : ℝ) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard_sq (by positivity)
    _ = (2 : ℝ) ^ (-2 * c₃ * (n : ℝ) ^ (1 / 4 : ℝ)) := by
        rw [← Real.rpow_add two_pos]; congr 1; ring

/-- **Theorem 2 (`thm:tolerant`, `intro.tex:69-73`)**:
there exist absolute constants $0 < \varepsilon_1 < \varepsilon_2 < 1 / 2$, $c > 0$, and
$n_0 \in \mathbb{N}$ such that for every $n \ge n_0$ and every $q \in \mathbb{N}$ with
$q \le 2^{c n^{1/4}}$, no $q$-query randomized non-adaptive $(\varepsilon_1,
\varepsilon_2)$-tolerant
convexity tester over $\mathbb{R}^n$ with respect to $N(0, I_n)$ exists. -/
theorem tolerant_nonadaptive_lower_bound :
    ∃ ε₁ ε₂ c : ℝ, 0 < ε₁ ∧ ε₁ < ε₂ ∧ ε₂ < 1 / 2 ∧ 0 < c ∧
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ q : ℕ, (q : ℝ) ≤ (2 : ℝ) ^ (c * (n : ℝ) ^ (1 / 4 : ℝ)) →
        ¬ ∃ A : RandNonAdaptiveAlg n q, IsNonAdaptiveTolerantConvexityTester A ε₁ ε₂ := by
  -- Step 1: unpack uniform constants `(c₁, c₂, τ, ε₁, ε₂)` from `tolerantConstEps_bounds`
  obtain ⟨c₁, c₂, τ, ε₁, ε₂, hc₁, hc₂0, hc₂1, hτ0, hτ1, hε₁0, hε₁₂, hε₂_half, n_eps, hn_eps⟩ :=
    tolerantConstEps_bounds
  -- Step 2: unpack `exists_measurable_goodNo_tolerant` and `bad_is_unlikely`
  obtain ⟨n_no, hn_no⟩ := exists_measurable_goodNo_tolerant hc₁ hc₂0 hc₂1 hτ0 hτ1
  obtain ⟨c₃, hc₃_pos, n_bad, hn_bad⟩ := bad_is_unlikely hc₁ hc₂0 hc₂1 hτ0 hτ1
  -- Set `c := c₃ / 4 > 0` so that for large `m = n - 1`, `45 * 2^{c n^{1/4}} ≤ 2^{c₃ m^{1/4}}`
  -- AND `2^{-2 c₃ m^{1/4}} < 1 / 10`!
  set c : ℝ := c₃ / 4
  have hc_pos : 0 < c := by positivity
  have htend_m4 : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hsn1 : ∀ᶠ m : ℕ in atTop, 4 * √(2 * Real.log (2 / τ)) ≤ √((m + 1 : ℕ) : ℝ) :=
    (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).eventually
      (eventually_ge_atTop _)
  -- Note `45 ≤ 2^6`, and for `m ≥ 1`, `(m + 1)^{1/4} ≤ 2 * m^{1/4}`, so `c * (m + 1)^{1/4} + 6 ≤
  -- (c₃ / 2) * m^{1/4} + 6 ≤ c₃ * m^{1/4}` once `(c₃ / 2) * m^{1/4} ≥ 6`!
  have hev_amp : ∀ᶠ m : ℕ in atTop, (12 / c₃ : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) :=
    htend_m4.eventually (eventually_ge_atTop (12 / c₃))
  obtain ⟨m_asy, hm_asy⟩ := eventually_atTop.1 (hsn1.and hev_amp)
  set m₀ : ℕ := max 1 (max (max n_eps n_no) (max n_bad m_asy))
  refine ⟨ε₁, ε₂, c, hε₁0, hε₁₂, hε₂_half, hc_pos, m₀ + 1, fun n hn q hq ⟨A, hA⟩ ↦ ?_⟩
  set m : ℕ := n - 1
  have hm_eq : m + 1 = n := Nat.sub_add_cancel (by omega)
  have hm_ge : m₀ ≤ m := by omega
  have hm_1 : 1 ≤ m := le_trans (le_max_left _ _) hm_ge
  have hm_eps : n_eps ≤ m :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hm_ge)
  have hm_no : n_no ≤ m :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hm_ge)
  have hm_bad : n_bad ≤ m :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hm_ge)
  have hm_a : m_asy ≤ m :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hm_ge)
  obtain ⟨hsh_m, h12_m⟩ := hm_asy m hm_a
  obtain ⟨hε₁_le, hε₂_ge⟩ := hn_eps m hm_eps
  -- Pull `A` to `Euc (m + 1)` and amplify 45-fold (`amplify45`) so success prob is `≥ 211 / 256`!
  have hm_le_n : m + 1 ≤ n := hm_eq.le
  let A_m : RandNonAdaptiveAlg (m + 1) q := A.pullbackProjFirst hm_le_n
  have hA_m : IsNonAdaptiveTolerantConvexityTester A_m ε₁ ε₂ := hA.pullback hm_le_n
  let A_amp : RandNonAdaptiveAlg (m + 1) (45 * q) := A_m.amplify45
  -- Good yes/no events on `TolerantSample m (nazarovDefaultN m)`
  set N := nazarovDefaultN m
  set r := nazarovRadius m N c₁
  obtain ⟨Gyes, hGyes_m, hpYes, hdYes⟩ :=
    exists_measurable_goodYes_tolerant (N := N) c₁ hc₂0 hc₂1 hτ0 hτ1 hsh_m
  obtain ⟨Gno, hGno_m, hpNo, hdNo⟩ := hn_no m hm_no
  -- Measurability of `decide (p.2 ∈ tolerantYesSet / tolerantNoSet)`
  have hinstY : Measurable fun p : TolerantSample m N × Euc (m + 1) ↦
      @decide (p.2 ∈ tolerantYesSet r c₂ τ p.1) (Classical.propDecidable _) := by
    classical
    have heq : (fun p : TolerantSample m N × Euc (m + 1) ↦
        @decide (p.2 ∈ tolerantYesSet r c₂ τ p.1) (Classical.propDecidable _)) =
        fun p ↦ if p.2 ∈ tolerantYesSet r c₂ τ p.1 then true else false :=
      funext fun p ↦ by by_cases h : p.2 ∈ tolerantYesSet r c₂ τ p.1 <;> simp [h]
    rw [heq]
    exact Measurable.ite (measurableSet_uncurry_tolerantYesSet m N r c₂ τ)
      measurable_const measurable_const
  have hinstN : Measurable fun p : TolerantSample m N × Euc (m + 1) ↦
      @decide (p.2 ∈ tolerantNoSet r c₂ τ p.1) (Classical.propDecidable _) := by
    classical
    have heq : (fun p : TolerantSample m N × Euc (m + 1) ↦
        @decide (p.2 ∈ tolerantNoSet r c₂ τ p.1) (Classical.propDecidable _)) =
        fun p ↦ if p.2 ∈ tolerantNoSet r c₂ τ p.1 then true else false :=
      funext fun p ↦ by by_cases h : p.2 ∈ tolerantNoSet r c₂ τ p.1 <;> simp [h]
    rw [heq]
    exact Measurable.ite (measurableSet_uncurry_tolerantNoSet m N r c₂ τ)
      measurable_const measurable_const
  -- Apply `yao_two_distributions` with `α = 211 / 256`, `pYes = 1 / 2`, `pNo = 9 / 10`:
  -- `(1/2 + 9/10) * (211/256) - 1 = (7/5)*(211/256) - 1 = 1477/1280 - 1 = 197/1280 > 1/7`!
  obtain ⟨A₀, hA₀_gap⟩ := yao_two_distributions (α := 211 / 256) (pYes := 1 / 2) (pNo := 9 / 10)
    (by norm_num) (tolerantMeasure m N) (tolerantMeasure m N)
    (tolerantYesSet r c₂ τ) (tolerantNoSet r c₂ τ) hinstY hinstN hGyes_m hGno_m hpYes hpNo A_amp
    (fun ω hω ↦ A_m.acceptProb_amplify45_ge (measurableSet_tolerantYesSet r c₂ τ ω)
      (hA_m.1 _ ((hdYes ω hω).trans hε₁_le)))
    (fun ω hω ↦ A_m.rejectProb_amplify45_ge (measurableSet_tolerantNoSet r c₂ τ ω)
      (hA_m.2 _ (hε₂_ge.trans (hdNo ω hω))))
  -- Meanwhile `|Finset.univ.image A₀.queries| ≤ 45 * q ≤ 2^{c₃ m^{1/4}}`!
  set Q := Finset.univ.image A₀.queries
  have hQ_card : (Q.card : ℝ) ≤ (2 : ℝ) ^ (c₃ * (m : ℝ) ^ (1 / 4 : ℝ)) := by
    have hcard_le : Q.card ≤ 45 * q :=
      Finset.card_image_le.trans (by simp only [Finset.card_univ, Fintype.card_fin, le_refl])
    have h45_le : (45 : ℝ) ≤ (2 : ℝ) ^ (6 : ℝ) := by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm_1
    have hn_le_2m : (n : ℝ) ≤ 2 * (m : ℝ) := by
      have : n ≤ 2 * m := by omega
      exact_mod_cast this
    have hn4_le : (n : ℝ) ^ (1 / 4 : ℝ) ≤ 2 * (m : ℝ) ^ (1 / 4 : ℝ) := by
      calc (n : ℝ) ^ (1 / 4 : ℝ)
          ≤ (2 * (m : ℝ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le_2m (by norm_num)
        _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) :=
            Real.mul_rpow two_pos.le hm_pos.le
        _ ≤ 2 * (m : ℝ) ^ (1 / 4 : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hm_pos.le _)
            exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2)
    have hcm : 6 + c * (n : ℝ) ^ (1 / 4 : ℝ) ≤ c₃ * (m : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : 6 ≤ (c₃ / 2) * (m : ℝ) ^ (1 / 4 : ℝ) := by
        have := mul_le_mul_of_nonneg_left h12_m (show 0 ≤ c₃ / 2 by positivity)
        linarith [show (c₃ / 2) * (12 / c₃) = 6 by field_simp; ring]
      have h2 := mul_le_mul_of_nonneg_left hn4_le (by positivity : 0 ≤ c₃ / 4)
      dsimp [c]
      linarith
    calc (Q.card : ℝ) ≤ (45 : ℝ) * (q : ℝ) := by exact_mod_cast hcard_le
      _ ≤ (2 : ℝ) ^ (6 : ℝ) * (2 : ℝ) ^ (c * (n : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul h45_le hq (Nat.cast_nonneg q) (by positivity)
      _ = (2 : ℝ) ^ (6 + c * (n : ℝ) ^ (1 / 4 : ℝ)) := (Real.rpow_add two_pos _ _).symm
      _ ≤ (2 : ℝ) ^ (c₃ * (m : ℝ) ^ (1 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hcm
  have hbad_ub := hn_bad m hm_bad Q hQ_card
  have hbad_small : (2 : ℝ) ^ (-2 * c₃ * (m : ℝ) ^ (1 / 4 : ℝ)) ≤ 1 / 16 := by
    have hexp_m : 2 * c₃ * (m : ℝ) ^ (1 / 4 : ℝ) ≥ 24 := by
      have := mul_le_mul_of_nonneg_left h12_m (show 0 ≤ 2 * c₃ by positivity)
      linarith [show (2 * c₃) * (12 / c₃) = 24 by field_simp; ring]
    calc (2 : ℝ) ^ (-2 * c₃ * (m : ℝ) ^ (1 / 4 : ℝ))
        ≤ (2 : ℝ) ^ (-4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 16 := by
          rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg two_pos.le,
            Real.rpow_natCast]
          norm_num
  have hacc_ub := accept_diff_le_prob_tolerantBad (N := N) (τ := τ) r hc₂0 hc₂1 A₀
  dsimp only [Q, N, r] at hbad_ub hA₀_gap hacc_ub
  linarith

end Papers.arxiv_2410_17958
