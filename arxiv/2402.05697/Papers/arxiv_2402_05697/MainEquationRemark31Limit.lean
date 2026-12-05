module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Yurko, "Global Solution of the
   Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex
   Weights", arXiv:2402.05697 (v1), https://arxiv.org/abs/2402.05697. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05697.MainEquationRemark31

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Remark 3.1 Eq. (3.7) Weighted Ray-Limit Recovery

This module proves:

1. `constPotentialJumpSL_lam_mul_mapP0Left_tendsto`: for `L = constPotentialJumpSL c` and
   `Ltilde = constPotentialJumpSL ctilde`, at every `x ∈ (0, 1)`, along `λ_k = (2 k π)²`,
   `λ_k * P₀(x, λ_k) → -(c - c̃) * x / (2 * a₁²)`.
2. `remark31RayDensityLimit`, `remark31RayF`: spatial derivative `d/dx` of the `O(1/λ)` ray-limit
   density `remark31RayDensityLimit c ctilde`.
3. `repaired_remark_3_1_const_potential`: `q(x) = q̃(x) - 2 r(x) remark31RayF c ctilde x` for
   `x ∈ (0, b)`.
4. `counterexample_literal_remark_3_1_ray_missing_weight`: for `q ≡ 1, q̃ ≡ 0, a₁ = 2i`
   (`r(x) = -4`), `remark31RayF 1 0 x = 1 / 8`, `q̃(x) - 2 r(x) remark31RayF 1 0 x = 1 = q(x)`,
   while `q̃(x) - 2 remark31RayF 1 0 x = -1 / 4 ≠ 1`.

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), lines 503–509.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2402_05697

private lemma exp_neg_mul_le_inv_sq {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 2 / (u ^ 2 + 2) := by
  have hexp : u ^ 2 / 2 + 1 ≤ Real.exp u := by
    have h3 := Real.sum_le_exp_of_nonneg hu 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial, Nat.cast_one, div_one, pow_one] at h3
    norm_num at h3
    linarith
  rw [Real.exp_neg, ← one_div]
  have hpos : 0 < u ^ 2 / 2 + 1 := by positivity
  have h1 := one_div_le_one_div_of_le hpos hexp
  have heq : (1 : ℝ) / (u ^ 2 / 2 + 1) = 2 / (u ^ 2 + 2) := by
    field_simp
  linarith

private lemma real_exp_quad_err {u : ℝ} (hu : |u| ≤ 1) :
    |Real.exp u - 1 - u| ≤ u ^ 2 := by
  have h1 := Complex.norm_exp_sub_one_sub_id_le (x := (u : ℂ)) (by simpa using hu)
  have hid : (Complex.exp (u : ℂ) - 1 - (u : ℂ)) =
      (((Real.exp u - 1 - u : ℝ)) : ℂ) := by
    rw [← Complex.ofReal_exp]; push_cast; rfl
  rw [hid, Complex.norm_real, Real.norm_eq_abs] at h1
  simpa using h1

private lemma remark31_main_term_part1 {c ctilde x ρ w₁ w₂ : ℝ} {k : ℕ}
    (hx0 : 0 < x) (hx1 : x < 1) (hρ_pos : 0 < ρ) (hkr : (k : ℝ) + 1 ≤ ρ)
    (hw₁_pos : 0 < w₁) (hw₂_pos : 0 < w₂) (hw₁_ge : ρ ≤ w₁) (hw₂_ge : ρ ≤ w₂)
    (hw₁_le : w₁ ≤ 3 * ρ) (hw₂_le : w₂ ≤ 3 * ρ)
    (hδ_abs : |w₁ - w₂| ≤ (|c| + |ctilde|) / (2 * ρ)) (hδx_le1 : |(w₁ - w₂) * x| ≤ 1) :
    |(ρ ^ 2 / (2 * w₁ * w₂)) *
        (w₁ * (Real.exp ((w₁ - w₂) * x) - 1 - (w₁ - w₂) * x) -
          w₂ * (Real.exp (-(w₁ - w₂) * x) - 1 + (w₁ - w₂) * x) +
          (w₁ - w₂))| ≤
      (|c| + |ctilde| + 1) ^ 2 * 4 / ((k : ℝ) + 1) := by
  set δ : ℝ := w₁ - w₂
  have hq1 : |Real.exp (δ * x) - 1 - δ * x| ≤ (δ * x) ^ 2 := real_exp_quad_err hδx_le1
  have hq2 : |Real.exp (-δ * x) - 1 + δ * x| ≤ (δ * x) ^ 2 := by
    have h := real_exp_quad_err (by simpa [neg_mul, abs_neg] using hδx_le1 : |(-δ * x)| ≤ 1)
    have hsq : (-δ * x) ^ 2 = (δ * x) ^ 2 := by ring
    have hid : Real.exp (-δ * x) - 1 - (-δ * x) = Real.exp (-δ * x) - 1 + δ * x := by ring
    rwa [hid, hsq] at h
  have hpre : ρ ^ 2 / (2 * w₁ * w₂) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]
    nlinarith
  have hpre0 : 0 ≤ ρ ^ 2 / (2 * w₁ * w₂) := by positivity
  have hδ2_le : δ ^ 2 ≤ (|c| + |ctilde|) ^ 2 / (4 * ρ ^ 2) := by
    rw [← sq_abs δ]
    exact (pow_le_pow_left₀ (abs_nonneg _) hδ_abs 2).trans (by rw [div_pow]; ring_nf; rfl)
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  have hdx2 : (δ * x) ^ 2 ≤ δ ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg δ]
  have hinner : |w₁ * (Real.exp (δ * x) - 1 - δ * x) -
      w₂ * (Real.exp (-δ * x) - 1 + δ * x) + δ| ≤
      6 * ρ * ((|c| + |ctilde|) ^ 2 / (4 * ρ ^ 2)) + (|c| + |ctilde|) / (2 * ρ) := by
    have ha1 := abs_add_le
      (w₁ * (Real.exp (δ * x) - 1 - δ * x) - w₂ * (Real.exp (-δ * x) - 1 + δ * x)) δ
    have ha2 := abs_sub (w₁ * (Real.exp (δ * x) - 1 - δ * x))
      (w₂ * (Real.exp (-δ * x) - 1 + δ * x))
    rw [abs_mul, abs_mul, abs_of_pos hw₁_pos, abs_of_pos hw₂_pos] at ha2
    have htri : |w₁ * (Real.exp (δ * x) - 1 - δ * x) -
        w₂ * (Real.exp (-δ * x) - 1 + δ * x) + δ| ≤
        w₁ * |Real.exp (δ * x) - 1 - δ * x| +
          w₂ * |Real.exp (-δ * x) - 1 + δ * x| + |δ| := by linarith
    have hm1 := mul_le_mul hw₁_le (hq1.trans hdx2) (abs_nonneg _) (by positivity)
    have hm2 := mul_le_mul hw₂_le (hq2.trans hdx2) (abs_nonneg _) (by positivity)
    have hm3 : (3 * ρ) * δ ^ 2 ≤ (3 * ρ) * ((|c| + |ctilde|) ^ 2 / (4 * ρ ^ 2)) :=
      mul_le_mul_of_nonneg_left hδ2_le (by positivity)
    linarith
  have hinner_nonneg : 0 ≤ |w₁ * (Real.exp (δ * x) - 1 - δ * x) -
      w₂ * (Real.exp (-δ * x) - 1 + δ * x) + δ| := abs_nonneg _
  rw [abs_mul, abs_of_nonneg hpre0]
  have hmul := mul_le_mul hpre hinner hinner_nonneg (by positivity)
  have hsimp : (1 / 2 : ℝ) * (6 * ρ * ((|c| + |ctilde|) ^ 2 / (4 * ρ ^ 2)) +
      (|c| + |ctilde|) / (2 * ρ)) =
      (3 * (|c| + |ctilde|) ^ 2 + (|c| + |ctilde|)) / (4 * ρ) := by
    field_simp [hρ_pos.ne']; ring
  have hfin : (3 * (|c| + |ctilde|) ^ 2 + (|c| + |ctilde|)) / (4 * ρ) ≤
      (|c| + |ctilde| + 1) ^ 2 * 4 / ((k : ℝ) + 1) := by
    have hnum : 3 * (|c| + |ctilde|) ^ 2 + (|c| + |ctilde|) ≤ (|c| + |ctilde| + 1) ^ 2 * 16 := by
      nlinarith [abs_nonneg c, abs_nonneg ctilde]
    have hden : ((k : ℝ) + 1) * 4 ≤ 4 * ρ := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right hnum (by positivity : 0 ≤ (k : ℝ) + 1)
    have h2 : ((|c| + |ctilde| + 1) ^ 2 * 16) * ((k : ℝ) + 1) =
        (|c| + |ctilde| + 1) ^ 2 * 4 * (((k : ℝ) + 1) * 4) := by ring
    have h3 := mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ (|c| + |ctilde| + 1) ^ 2 * 4)
    linarith
  linarith

private lemma remark31_main_term_part2 {c ctilde x ρ w₁ w₂ : ℝ} {k : ℕ}
    (hx0 : 0 < x) (hx1 : x < 1) (hρ_pos : 0 < ρ) (hkr : (k : ℝ) + 1 ≤ ρ)
    (hw₁_sq : w₁ ^ 2 = 4 * ρ ^ 2 + c) (hw₂_sq : w₂ ^ 2 = 4 * ρ ^ 2 + ctilde)
    (hw₁_ge : ρ ≤ w₁) (hw₂_ge : ρ ≤ w₂) (hw₁_le : w₁ ≤ 3 * ρ) :
    |ρ ^ 2 * (w₁ + w₂) * (w₁ - w₂) * x / (2 * w₁ * w₂) - (c - ctilde) * x / 8| ≤
      (|c| + |ctilde| + 1) ^ 2 * 4 / ((k : ℝ) + 1) := by
  have hw₁_pos : 0 < w₁ := lt_of_lt_of_le hρ_pos hw₁_ge
  have hw₂_pos : 0 < w₂ := lt_of_lt_of_le hρ_pos hw₂_ge
  have hsub : (w₁ + w₂) * (w₁ - w₂) = c - ctilde := by linarith [hw₁_sq, hw₂_sq]
  have h_alg2 : ρ ^ 2 * (w₁ + w₂) * (w₁ - w₂) * x / (2 * w₁ * w₂) - (c - ctilde) * x / 8 =
      (c - ctilde) * x * (4 * ρ ^ 2 - w₁ * w₂) / (8 * w₁ * w₂) := by
    calc
      ρ ^ 2 * (w₁ + w₂) * (w₁ - w₂) * x / (2 * w₁ * w₂) - (c - ctilde) * x / 8
          = ρ ^ 2 * ((w₁ + w₂) * (w₁ - w₂)) * x / (2 * w₁ * w₂) - (c - ctilde) * x / 8 := by ring
      _ = ρ ^ 2 * (c - ctilde) * x / (2 * w₁ * w₂) - (c - ctilde) * x / 8 := by rw [hsub]
      _ = (c - ctilde) * x * (4 * ρ ^ 2 - w₁ * w₂) / (8 * w₁ * w₂) := by
            field_simp [hw₁_pos.ne', hw₂_pos.ne']; ring
  have h4ρ_diff : |4 * ρ ^ 2 - w₁ * w₂| ≤ 2 * (|c| + |ctilde|) := by
    have h1 : |2 * ρ - w₁| ≤ |c| / (3 * ρ) := by
      have hsq : (2 * ρ - w₁) * (2 * ρ + w₁) = -c := by linear_combination -hw₁_sq
      have habs : |2 * ρ - w₁| * (2 * ρ + w₁) = |c| := by
        rw [← abs_of_pos (by linarith : 0 < 2 * ρ + w₁), ← abs_mul, hsq, abs_neg]
      have hden : 3 * ρ ≤ 2 * ρ + w₁ := by linarith
      have hm : |2 * ρ - w₁| * (3 * ρ) ≤ |c| :=
        (mul_le_mul_of_nonneg_left hden (abs_nonneg _)).trans habs.le
      exact (le_div_iff₀ (by positivity : 0 < 3 * ρ)).mpr hm
    have h2 : |2 * ρ - w₂| ≤ |ctilde| / (3 * ρ) := by
      have hsq : (2 * ρ - w₂) * (2 * ρ + w₂) = -ctilde := by linear_combination -hw₂_sq
      have habs : |2 * ρ - w₂| * (2 * ρ + w₂) = |ctilde| := by
        rw [← abs_of_pos (by linarith : 0 < 2 * ρ + w₂), ← abs_mul, hsq, abs_neg]
      have hden : 3 * ρ ≤ 2 * ρ + w₂ := by linarith
      have hm : |2 * ρ - w₂| * (3 * ρ) ≤ |ctilde| :=
        (mul_le_mul_of_nonneg_left hden (abs_nonneg _)).trans habs.le
      exact (le_div_iff₀ (by positivity : 0 < 3 * ρ)).mpr hm
    have hid : 4 * ρ ^ 2 - w₁ * w₂ = (2 * ρ - w₁) * (2 * ρ) + w₁ * (2 * ρ - w₂) := by ring
    rw [hid]
    have htri := abs_add_le ((2 * ρ - w₁) * (2 * ρ)) (w₁ * (2 * ρ - w₂))
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * ρ), abs_mul, abs_of_pos hw₁_pos] at htri
    have hm1 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * ρ)
    have hm2 := mul_le_mul hw₁_le h2 (abs_nonneg _) (by positivity)
    have htmp : (|c| / (3 * ρ)) * (2 * ρ) + (3 * ρ) * (|ctilde| / (3 * ρ)) =
        2 / 3 * |c| + |ctilde| := by field_simp [hρ_pos.ne']
    linarith [abs_nonneg c, abs_nonneg ctilde]
  rw [h_alg2, abs_div, abs_mul, abs_mul, abs_of_pos hx0,
    abs_of_pos (by positivity : 0 < 8 * w₁ * w₂)]
  have hnum1 : |c - ctilde| ≤ |c| + |ctilde| := abs_sub c ctilde
  have hnum_bnd : |c - ctilde| * x * |4 * ρ ^ 2 - w₁ * w₂| ≤
      (|c| + |ctilde|) * 1 * (2 * (|c| + |ctilde|)) := by
    have hcx : |c - ctilde| * x ≤ (|c| + |ctilde|) * 1 :=
      mul_le_mul hnum1 hx1.le hx0.le (by positivity)
    exact mul_le_mul hcx h4ρ_diff (abs_nonneg _) (by positivity)
  have hden_lb : 8 * ρ * ρ ≤ 8 * w₁ * w₂ := by nlinarith
  have hfrac := div_le_div₀ (by positivity) hnum_bnd (by positivity) hden_lb
  have hsimp : (|c| + |ctilde|) * 1 * (2 * (|c| + |ctilde|)) / (8 * ρ * ρ) =
      2 * (|c| + |ctilde|) ^ 2 / (8 * ρ ^ 2) := by ring
  have hfin : 2 * (|c| + |ctilde|) ^ 2 / (8 * ρ ^ 2) ≤
      (|c| + |ctilde| + 1) ^ 2 * 4 / ((k : ℝ) + 1) := by
    have hnum : 2 * (|c| + |ctilde|) ^ 2 ≤ (|c| + |ctilde| + 1) ^ 2 * 32 := by
      nlinarith [abs_nonneg c, abs_nonneg ctilde]
    have hden : ((k : ℝ) + 1) * 8 ≤ 8 * ρ ^ 2 := by nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right hnum (by positivity : 0 ≤ (k : ℝ) + 1)
    have h2 : ((|c| + |ctilde| + 1) ^ 2 * 32) * ((k : ℝ) + 1) =
        (|c| + |ctilde| + 1) ^ 2 * 4 * (((k : ℝ) + 1) * 8) := by ring
    have h3 := mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ (|c| + |ctilde| + 1) ^ 2 * 4)
    linarith
  linarith

private lemma remark31_main_term_bound {c ctilde x ρ w₁ w₂ : ℝ} {k : ℕ}
    (hx0 : 0 < x) (hx1 : x < 1) (hρ_ge : 6 ≤ ρ) (hkr : (k : ℝ) + 1 ≤ ρ)
    (hw₁_sq : w₁ ^ 2 = 4 * ρ ^ 2 + c) (hw₂_sq : w₂ ^ 2 = 4 * ρ ^ 2 + ctilde)
    (hw₁_ge : ρ ≤ w₁) (hw₂_ge : ρ ≤ w₂) (hw₁_le : w₁ ≤ 3 * ρ) (hw₂_le : w₂ ≤ 3 * ρ)
    (hδ_abs : |w₁ - w₂| ≤ (|c| + |ctilde|) / (2 * ρ)) (hδx_le1 : |(w₁ - w₂) * x| ≤ 1) :
    |ρ ^ 2 * (Real.exp ((w₁ - w₂) * x) / (2 * w₂) - Real.exp (-(w₁ - w₂) * x) / (2 * w₁)) -
        (c - ctilde) * x / 8| ≤
      (|c| + |ctilde| + 1) ^ 2 * 8 / ((k : ℝ) + 1) := by
  set δ : ℝ := w₁ - w₂
  have hρ_pos : 0 < ρ := by linarith
  have hw₁_pos : 0 < w₁ := lt_of_lt_of_le hρ_pos hw₁_ge
  have hw₂_pos : 0 < w₂ := lt_of_lt_of_le hρ_pos hw₂_ge
  have h_id : ρ ^ 2 * (Real.exp (δ * x) / (2 * w₂) - Real.exp (-δ * x) / (2 * w₁)) -
      (c - ctilde) * x / 8 =
      (ρ ^ 2 / (2 * w₁ * w₂)) *
        (w₁ * (Real.exp (δ * x) - 1 - δ * x) - w₂ * (Real.exp (-δ * x) - 1 + δ * x) + δ) +
      (ρ ^ 2 * (w₁ + w₂) * δ * x / (2 * w₁ * w₂) - (c - ctilde) * x / 8) := by
    have h1 : w₁ * (Real.exp (δ * x) - 1 - δ * x) - w₂ * (Real.exp (-δ * x) - 1 + δ * x) + δ =
        w₁ * Real.exp (δ * x) - w₂ * Real.exp (-δ * x) - (w₁ + w₂) * δ * x := by
      dsimp only [δ]; ring
    rw [h1]
    field_simp [hw₁_pos.ne', hw₂_pos.ne']
    ring
  have hp1 := remark31_main_term_part1 hx0 hx1 hρ_pos hkr hw₁_pos hw₂_pos hw₁_ge hw₂_ge
    hw₁_le hw₂_le hδ_abs hδx_le1
  have hp2 := remark31_main_term_part2 hx0 hx1 hρ_pos hkr hw₁_sq hw₂_sq hw₁_ge hw₂_ge hw₁_le
  rw [show w₁ - w₂ = δ from rfl] at hp1 hp2
  rw [h_id]
  calc
    |(ρ ^ 2 / (2 * w₁ * w₂)) *
          (w₁ * (Real.exp (δ * x) - 1 - δ * x) - w₂ * (Real.exp (-δ * x) - 1 + δ * x) + δ) +
        (ρ ^ 2 * (w₁ + w₂) * δ * x / (2 * w₁ * w₂) - (c - ctilde) * x / 8)|
        ≤ |(ρ ^ 2 / (2 * w₁ * w₂)) *
              (w₁ * (Real.exp (δ * x) - 1 - δ * x) - w₂ * (Real.exp (-δ * x) - 1 + δ * x) + δ)| +
            |ρ ^ 2 * (w₁ + w₂) * δ * x / (2 * w₁ * w₂) - (c - ctilde) * x / 8| :=
          abs_add_le _ _
    _ ≤ (|c| + |ctilde| + 1) ^ 2 * 4 / ((k : ℝ) + 1) +
          (|c| + |ctilde| + 1) ^ 2 * 4 / ((k : ℝ) + 1) := add_le_add hp1 hp2
    _ = (|c| + |ctilde| + 1) ^ 2 * 8 / ((k : ℝ) + 1) := by ring

private lemma remark31_exp_tail_bound {c ctilde x ρ w₁ w₂ : ℝ} {k : ℕ}
    (hx0 : 0 < x) (hρ_ge : 6 ≤ ρ) (hkr : (k : ℝ) + 1 ≤ ρ) (hρx_ge : 24 ≤ ρ * x)
    (hw₁_ge : ρ ≤ w₁) (hw₂_ge : ρ ≤ w₂)
    (hδ_abs : |w₁ - w₂| ≤ (|c| + |ctilde|) / (2 * ρ)) :
    |ρ ^ 2 * (Real.exp (-(w₁ + w₂) * x) / (2 * w₂) -
        Real.exp (-(w₁ + w₂) * x) / (2 * w₁))| ≤
      (|c| + |ctilde| + 1) ^ 2 * 10 / ((k : ℝ) + 1) := by
  have hρ_pos : 0 < ρ := by linarith
  have hw₁_pos : 0 < w₁ := lt_of_lt_of_le hρ_pos hw₁_ge
  have hw₂_pos : 0 < w₂ := lt_of_lt_of_le hρ_pos hw₂_ge
  have hid : ρ ^ 2 * (Real.exp (-(w₁ + w₂) * x) / (2 * w₂) -
      Real.exp (-(w₁ + w₂) * x) / (2 * w₁)) =
      ρ ^ 2 * Real.exp (-(w₁ + w₂) * x) * (w₁ - w₂) / (2 * w₁ * w₂) := by
    field_simp [hw₁_pos.ne', hw₂_pos.ne']
  rw [hid, abs_div, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ρ),
    abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : 0 < 2 * w₁ * w₂)]
  have hexp_le : Real.exp (-(w₁ + w₂) * x) ≤ 2 / (((w₁ + w₂) * x) ^ 2 + 2) := by
    have h := exp_neg_mul_le_inv_sq (by positivity : 0 ≤ (w₁ + w₂) * x)
    rwa [show -((w₁ + w₂) * x) = -(w₁ + w₂) * x by ring] at h
  have hwx_ge : 2 * ρ * x ≤ (w₁ + w₂) * x := by nlinarith
  have hexp_le2 : Real.exp (-(w₁ + w₂) * x) ≤ 2 / (4 * ρ ^ 2 * x ^ 2) := by
    have hpos : 0 < 4 * ρ ^ 2 * x ^ 2 := by positivity
    have h1 : 4 * ρ ^ 2 * x ^ 2 ≤ ((w₁ + w₂) * x) ^ 2 + 2 := by nlinarith
    exact hexp_le.trans (div_le_div_of_nonneg_left zero_le_two hpos h1)
  have hρx_ge1 : 1 ≤ ρ * x := by linarith
  have hnum_bnd : ρ ^ 2 * Real.exp (-(w₁ + w₂) * x) * |w₁ - w₂| ≤
      ρ ^ 2 * (2 / (4 * ρ ^ 2 * x ^ 2)) * ((|c| + |ctilde|) / (2 * ρ)) := by
    have h1 := mul_le_mul_of_nonneg_left hexp_le2 (sq_nonneg ρ)
    exact mul_le_mul h1 hδ_abs (abs_nonneg _) (by positivity)
  have hden_lb : 2 * ρ * ρ ≤ 2 * w₁ * w₂ := by nlinarith
  have hfrac1 := div_le_div₀ (by positivity) hnum_bnd (by positivity) hden_lb
  have hsimp1 : ρ ^ 2 * (2 / (4 * ρ ^ 2 * x ^ 2)) * ((|c| + |ctilde|) / (2 * ρ)) / (2 * ρ * ρ) =
      (|c| + |ctilde|) / (8 * (ρ * x) ^ 2 * ρ) := by
    field_simp [hρ_pos.ne', hx0.ne']; ring
  have hfrac2 : (|c| + |ctilde|) / (8 * (ρ * x) ^ 2 * ρ) ≤
      (|c| + |ctilde|) / (8 * 1 ^ 2 * ((k : ℝ) + 1)) := by
    have hden2 : 8 * 1 ^ 2 * ((k : ℝ) + 1) ≤ 8 * (ρ * x) ^ 2 * ρ := by nlinarith
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden2
  have hfin : (|c| + |ctilde|) / (8 * 1 ^ 2 * ((k : ℝ) + 1)) ≤
      (|c| + |ctilde| + 1) ^ 2 * 10 / ((k : ℝ) + 1) := by
    have hnum : |c| + |ctilde| ≤ (|c| + |ctilde| + 1) ^ 2 * 80 := by
      nlinarith [abs_nonneg c, abs_nonneg ctilde]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right hnum (by positivity : 0 ≤ (k : ℝ) + 1)
    linarith
  linarith

private lemma remark31_cross_error_bound {x ρ wa wb : ℝ} {k : ℕ} {Ea : ℂ}
    (hx0 : 0 < x) (h1x : 0 < 1 - x) (hρ_ge : 6 ≤ ρ) (hkr : (k : ℝ) + 1 ≤ ρ)
    (hρ1x_ge : 24 ≤ ρ * (1 - x)) (hwa_ge : ρ ≤ wa) (hwb_ge : ρ ≤ wb) (hdiff_ab : |wa - wb| ≤ 1)
    (hEa : ‖Ea‖ ≤ 25 * Real.exp (-wa * (2 - x)) / wa) :
    ‖((ρ : ℂ) ^ 2) * (Ea * (Real.cosh (wb * x) : ℂ))‖ ≤
      (50 / (1 - x) ^ 2) / ((k : ℝ) + 1) := by
  have hρ_pos : 0 < ρ := by linarith
  have hwa_pos : 0 < wa := lt_of_lt_of_le hρ_pos hwa_ge
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
  have hcosh_le : Real.cosh (wb * x) ≤ Real.exp (wb * x) := by
    rw [Real.cosh_eq]
    have h1 : Real.exp (-(wb * x)) ≤ Real.exp (wb * x) := Real.exp_le_exp.mpr (by nlinarith)
    linarith
  have hexp_comb : Real.exp (-wa * (2 - x)) * Real.exp (wb * x) =
      Real.exp (-(wa * (2 - x) - wb * x)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hu_ge : ρ * (1 - x) ≤ wa * (2 - x) - wb * x := by
    have hid : wa * (2 - x) - wb * x = 2 * wa * (1 - x) + (wa - wb) * x := by ring
    have habs : -1 ≤ (wa - wb) * x := by
      have h1 : |(wa - wb) * x| ≤ 1 := by
        rw [abs_mul, abs_of_pos hx0]
        nlinarith [abs_nonneg (wa - wb)]
      linarith [(abs_le.mp h1).1]
    rw [hid]
    nlinarith [hρ1x_ge]
  have hu_nonneg : 0 ≤ wa * (2 - x) - wb * x := by nlinarith
  have hexp_bnd : Real.exp (-(wa * (2 - x) - wb * x)) ≤ 2 / (ρ ^ 2 * (1 - x) ^ 2) := by
    have h1 := exp_neg_mul_le_inv_sq hu_nonneg
    have hpos : 0 < ρ ^ 2 * (1 - x) ^ 2 := by positivity
    have h2 : ρ ^ 2 * (1 - x) ^ 2 ≤ (wa * (2 - x) - wb * x) ^ 2 + 2 := by
      have hsq : (ρ * (1 - x)) ^ 2 ≤ (wa * (2 - x) - wb * x) ^ 2 := by nlinarith
      nlinarith
    exact h1.trans (div_le_div_of_nonneg_left zero_le_two hpos h2)
  have h1 : ‖Ea‖ * Real.cosh (wb * x) ≤
      (25 * Real.exp (-wa * (2 - x)) / wa) * Real.exp (wb * x) :=
    mul_le_mul hEa hcosh_le (Real.cosh_pos _).le (by positivity)
  have h2 : ρ ^ 2 * (‖Ea‖ * Real.cosh (wb * x)) ≤
      25 * ρ ^ 2 * Real.exp (-(wa * (2 - x) - wb * x)) / wa := by
    have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg ρ)
    have hid : ρ ^ 2 * ((25 * Real.exp (-wa * (2 - x)) / wa) * Real.exp (wb * x)) =
        25 * ρ ^ 2 * Real.exp (-(wa * (2 - x) - wb * x)) / wa := by
      rw [← hexp_comb]; ring
    linarith
  have h3 : 25 * ρ ^ 2 * Real.exp (-(wa * (2 - x) - wb * x)) / wa ≤
      25 * ρ ^ 2 * (2 / (ρ ^ 2 * (1 - x) ^ 2)) / ρ :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hexp_bnd (by positivity))
      hρ_pos hwa_ge
  have h4 : 25 * ρ ^ 2 * (2 / (ρ ^ 2 * (1 - x) ^ 2)) / ρ = (50 / (1 - x) ^ 2) / ρ := by
    field_simp [hρ_pos.ne', h1x.ne']; ring
  have h5 : (50 / (1 - x) ^ 2) / ρ ≤ (50 / (1 - x) ^ 2) / ((k : ℝ) + 1) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hkr
  linarith

private lemma remark31_pointwise_bound (c ctilde x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    let Mconst : ℝ := (|c| + |ctilde| + 1) ^ 2 * 30 + 100 / (1 - x) ^ 2
    ∀ᶠ k : ℕ in atTop,
      ‖(((2 * (k : ℝ) * Real.pi : ℝ) : ℂ) ^ 2) *
          mapP0Left (constPotentialJumpSL (c : ℂ)) (constPotentialJumpSL (ctilde : ℂ))
            (((2 * (k : ℝ) * Real.pi : ℝ) : ℂ) ^ 2) x -
        ((((c - ctilde) * x / 8 : ℝ)) : ℂ)‖ ≤
      Mconst / ((k : ℝ) + 1) := by
  intro Mconst
  let L := constPotentialJumpSL (c : ℂ)
  let Lt := constPotentialJumpSL (ctilde : ℂ)
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  set K0 : ℕ :=
    Nat.ceil (max (max |c| |ctilde|) (max (4 / x) (max (4 / (1 - x)) 4))) + 1
  rw [eventually_atTop]
  refine ⟨K0, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := Nat.le_trans (Nat.le_add_left 1 _) hk
  have hk_real : max (max |c| |ctilde|) (max (4 / x) (max (4 / (1 - x)) 4)) ≤ (k : ℝ) := by
    have h1 : max (max |c| |ctilde|) (max (4 / x) (max (4 / (1 - x)) 4)) ≤
        (Nat.ceil (max (max |c| |ctilde|) (max (4 / x) (max (4 / (1 - x)) 4))) : ℝ) :=
      Nat.le_ceil _
    have h2 :
        (Nat.ceil (max (max |c| |ctilde|) (max (4 / x) (max (4 / (1 - x)) 4))) : ℝ) ≤
          (k : ℝ) := by
      exact_mod_cast Nat.le_trans (Nat.le_succ _) hk
    linarith
  have hc_le : |c| ≤ (k : ℝ) := (le_max_left _ _).trans (le_max_left _ _ |>.trans hk_real)
  have hct_le : |ctilde| ≤ (k : ℝ) := (le_max_right _ _).trans (le_max_left _ _ |>.trans hk_real)
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  set ρ : ℝ := 2 * (k : ℝ) * Real.pi
  have hk_pos : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hρ_ge : 6 ≤ ρ := by dsimp only [ρ]; nlinarith
  have hkr : (k : ℝ) + 1 ≤ ρ := by dsimp only [ρ]; nlinarith
  have hρx_ge : 24 ≤ ρ * x := by
    have h1 : 4 / x ≤ (k : ℝ) :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hk_real)
    have h2 : 4 ≤ (k : ℝ) * x := by
      calc
        4 = (4 / x) * x := by field_simp [hx0.ne']
        _ ≤ (k : ℝ) * x := by gcongr
    dsimp only [ρ]; nlinarith
  have hρ1x_ge : 24 ≤ ρ * (1 - x) := by
    have h1 : 4 / (1 - x) ≤ (k : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hk_real)
    have h2 : 4 ≤ (k : ℝ) * (1 - x) := by
      calc
        4 = (4 / (1 - x)) * (1 - x) := by field_simp [h1x.ne']
        _ ≤ (k : ℝ) * (1 - x) := by gcongr
    dsimp only [ρ]; nlinarith
  set w₁ : ℝ := Real.sqrt (4 * ρ ^ 2 + c)
  set w₂ : ℝ := Real.sqrt (4 * ρ ^ 2 + ctilde)
  have hc_abs : -ρ ≤ c ∧ c ≤ ρ := abs_le.mp (by nlinarith)
  have hct_abs : -ρ ≤ ctilde ∧ ctilde ≤ ρ := abs_le.mp (by nlinarith)
  have hw₁2 : 0 < 4 * ρ ^ 2 + c := by nlinarith
  have hw₂2 : 0 < 4 * ρ ^ 2 + ctilde := by nlinarith
  have hw₁_sq : w₁ ^ 2 = 4 * ρ ^ 2 + c := Real.sq_sqrt hw₁2.le
  have hw₂_sq : w₂ ^ 2 = 4 * ρ ^ 2 + ctilde := Real.sq_sqrt hw₂2.le
  have hw₁_pos : 0 < w₁ := Real.sqrt_pos.mpr hw₁2
  have hw₂_pos : 0 < w₂ := Real.sqrt_pos.mpr hw₂2
  have hw₁_ge : ρ ≤ w₁ := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ ρ)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hw₂_ge : ρ ≤ w₂ := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ ρ)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hw₁_le : w₁ ≤ 3 * ρ := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 3 * ρ)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hw₂_le : w₂ ≤ 3 * ρ := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 3 * ρ)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨hx0.le, hx1.le⟩
  have hlam₁ : (((w₁ ^ 2 - c) / 4 : ℝ) : ℂ) = (ρ : ℂ) ^ 2 := by
    rw [hw₁_sq]; push_cast; ring
  have hlam₂ : (((w₂ ^ 2 - ctilde) / 4 : ℝ) : ℂ) = (ρ : ℂ) ^ 2 := by
    rw [hw₂_sq]; push_cast; ring
  have hsol₁ := constPotentialJumpSL_sols_left_hyperbolic c hw₁_pos hx01
  have hsol₂ := constPotentialJumpSL_sols_left_hyperbolic ctilde hw₂_pos hx01
  rw [hlam₁] at hsol₁
  rw [hlam₂] at hsol₂
  have hΦ₁ := constPotentialJumpSL_weylPhi_left_bound c hk1 hc_le hx01
  have hΦ₂ := constPotentialJumpSL_weylPhi_left_bound ctilde hk1 hct_le hx01
  set E₁ : ℂ := L.weylPhiLeft ((ρ : ℂ) ^ 2) x - ((-Real.exp (-w₁ * x) / w₁ : ℝ) : ℂ)
  set E₂ : ℂ := Lt.weylPhiLeft ((ρ : ℂ) ^ 2) x - ((-Real.exp (-w₂ * x) / w₂ : ℝ) : ℂ)
  have hΦ₁_eq : L.weylPhiLeft ((ρ : ℂ) ^ 2) x = ((-Real.exp (-w₁ * x) / w₁ : ℝ) : ℂ) + E₁ := by
    dsimp only [E₁]; ring
  have hΦ₂_eq : Lt.weylPhiLeft ((ρ : ℂ) ^ 2) x = ((-Real.exp (-w₂ * x) / w₂ : ℝ) : ℂ) + E₂ := by
    dsimp only [E₂]; ring
  have hP₀_decomp : mapP0Left L Lt ((ρ : ℂ) ^ 2) x =
      (((Real.exp ((w₁ - w₂) * x) / (2 * w₂) - Real.exp (-(w₁ - w₂) * x) / (2 * w₁) +
        (Real.exp (-(w₁ + w₂) * x) / (2 * w₂) - Real.exp (-(w₁ + w₂) * x) / (2 * w₁)) : ℝ)) : ℂ) +
        (E₁ * (Real.cosh (w₂ * x) : ℂ) - (Real.cosh (w₁ * x) : ℂ) * E₂) := by
    rw [mapP0Left_apply, hΦ₁_eq, hΦ₂_eq, hsol₁.1, hsol₂.1]
    have hid_real :
        (-Real.exp (-w₁ * x) / w₁) * Real.cosh (w₂ * x) -
            Real.cosh (w₁ * x) * (-Real.exp (-w₂ * x) / w₂) =
          Real.exp ((w₁ - w₂) * x) / (2 * w₂) - Real.exp (-(w₁ - w₂) * x) / (2 * w₁) +
            (Real.exp (-(w₁ + w₂) * x) / (2 * w₂) - Real.exp (-(w₁ + w₂) * x) / (2 * w₁)) := by
      rw [Real.cosh_eq (w₁ * x), Real.cosh_eq (w₂ * x)]
      have hexp1 : Real.exp (w₁ * x) * Real.exp (-w₂ * x) = Real.exp ((w₁ - w₂) * x) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp2 : Real.exp (-w₁ * x) * Real.exp (w₂ * x) = Real.exp (-(w₁ - w₂) * x) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp3 : Real.exp (-w₁ * x) * Real.exp (-w₂ * x) = Real.exp (-(w₁ + w₂) * x) := by
        rw [← Real.exp_add]; congr 1; ring
      have hpos1 : (-(w₁ * x) : ℝ) = -w₁ * x := by ring
      have hpos2 : (-(w₂ * x) : ℝ) = -w₂ * x := by ring
      rw [hpos1, hpos2]
      calc
        (-Real.exp (-w₁ * x) / w₁) * ((Real.exp (w₂ * x) + Real.exp (-w₂ * x)) / 2) -
            ((Real.exp (w₁ * x) + Real.exp (-w₁ * x)) / 2) * (-Real.exp (-w₂ * x) / w₂)
            = (Real.exp (w₁ * x) * Real.exp (-w₂ * x)) / (2 * w₂) -
                (Real.exp (-w₁ * x) * Real.exp (w₂ * x)) / (2 * w₁) +
                ((Real.exp (-w₁ * x) * Real.exp (-w₂ * x)) / (2 * w₂) -
                  (Real.exp (-w₁ * x) * Real.exp (-w₂ * x)) / (2 * w₁)) := by ring
        _ = Real.exp ((w₁ - w₂) * x) / (2 * w₂) - Real.exp (-(w₁ - w₂) * x) / (2 * w₁) +
              (Real.exp (-(w₁ + w₂) * x) / (2 * w₂) -
                Real.exp (-(w₁ + w₂) * x) / (2 * w₁)) := by
              rw [hexp1, hexp2, hexp3]
    have hid_c :
        (((-Real.exp (-w₁ * x) / w₁ : ℝ) : ℂ) * (Real.cosh (w₂ * x) : ℂ) -
            (Real.cosh (w₁ * x) : ℂ) * ((-Real.exp (-w₂ * x) / w₂ : ℝ) : ℂ)) =
          (((Real.exp ((w₁ - w₂) * x) / (2 * w₂) - Real.exp (-(w₁ - w₂) * x) / (2 * w₁) +
            (Real.exp (-(w₁ + w₂) * x) / (2 * w₂) -
              Real.exp (-(w₁ + w₂) * x) / (2 * w₁)) : ℝ)) : ℂ) := by
      exact_mod_cast hid_real
    calc
      (((-Real.exp (-w₁ * x) / w₁ : ℝ) : ℂ) + E₁) * (Real.cosh (w₂ * x) : ℂ) -
          (Real.cosh (w₁ * x) : ℂ) * (((-Real.exp (-w₂ * x) / w₂ : ℝ) : ℂ) + E₂)
          = (((-Real.exp (-w₁ * x) / w₁ : ℝ) : ℂ) * (Real.cosh (w₂ * x) : ℂ) -
              (Real.cosh (w₁ * x) : ℂ) * ((-Real.exp (-w₂ * x) / w₂ : ℝ) : ℂ)) +
            (E₁ * (Real.cosh (w₂ * x) : ℂ) - (Real.cosh (w₁ * x) : ℂ) * E₂) := by ring
      _ = _ := by rw [hid_c]
  have hδ_eq : w₁ - w₂ = (c - ctilde) / (w₁ + w₂) := by
    have hsq : w₁ ^ 2 - w₂ ^ 2 = c - ctilde := by linarith
    have hne : w₁ + w₂ ≠ 0 := by linarith
    field_simp [hne]
    linear_combination hsq
  have hδ_abs : |w₁ - w₂| ≤ (|c| + |ctilde|) / (2 * ρ) := by
    rw [hδ_eq, abs_div, abs_of_pos (by linarith : 0 < w₁ + w₂)]
    have hnum : |c - ctilde| ≤ |c| + |ctilde| := abs_sub c ctilde
    have hden : 2 * ρ ≤ w₁ + w₂ := by linarith
    exact div_le_div₀ (by positivity) hnum (by positivity) hden
  have hδ_le1 : |w₁ - w₂| ≤ 1 := by
    have h1 : |c| + |ctilde| ≤ 2 * (k : ℝ) := by linarith
    have h2 : (2 * (k : ℝ)) / (2 * ρ) ≤ 1 := by
      dsimp only [ρ]
      rw [div_le_one (by positivity)]
      nlinarith
    exact hδ_abs.trans ((div_le_div_of_nonneg_right h1 (by positivity)).trans h2)
  have hδx_le1 : |(w₁ - w₂) * x| ≤ 1 := by
    rw [abs_mul, abs_of_pos hx0]
    nlinarith [abs_nonneg (w₁ - w₂)]
  have hmain_diff := remark31_main_term_bound hx0 hx1 hρ_ge hkr
    hw₁_sq hw₂_sq hw₁_ge hw₂_ge hw₁_le hw₂_le hδ_abs hδx_le1
  have hexp_tail1 := remark31_exp_tail_bound hx0 hρ_ge hkr hρx_ge hw₁_ge hw₂_ge hδ_abs
  have hE1 := remark31_cross_error_bound hx0 h1x hρ_ge hkr hρ1x_ge hw₁_ge hw₂_ge hδ_le1 hΦ₁
  have hE2 := remark31_cross_error_bound hx0 h1x hρ_ge hkr hρ1x_ge hw₂_ge hw₁_ge
    (by rwa [abs_sub_comm]) hΦ₂
  have hE2' : ‖((ρ : ℂ) ^ 2) * ((Real.cosh (w₁ * x) : ℂ) * E₂)‖ ≤
      (50 / (1 - x) ^ 2) / ((k : ℝ) + 1) := by
    rw [mul_comm (Real.cosh (w₁ * x) : ℂ) E₂]
    exact hE2
  set A₁ : ℂ := (((ρ ^ 2 * (Real.exp ((w₁ - w₂) * x) / (2 * w₂) -
    Real.exp (-(w₁ - w₂) * x) / (2 * w₁)) - (c - ctilde) * x / 8 : ℝ)) : ℂ)
  set A₂ : ℂ := (((ρ ^ 2 * (Real.exp (-(w₁ + w₂) * x) / (2 * w₂) -
    Real.exp (-(w₁ + w₂) * x) / (2 * w₁)) : ℝ)) : ℂ)
  set A₃ : ℂ := ((ρ : ℂ) ^ 2) * (E₁ * (Real.cosh (w₂ * x) : ℂ))
  set A₄ : ℂ := ((ρ : ℂ) ^ 2) * ((Real.cosh (w₁ * x) : ℂ) * E₂)
  have hsplit : (((ρ : ℂ) ^ 2) * mapP0Left L Lt ((ρ : ℂ) ^ 2) x -
      ((((c - ctilde) * x / 8 : ℝ)) : ℂ)) = A₁ + A₂ + A₃ - A₄ := by
    rw [hP₀_decomp]
    dsimp only [A₁, A₂, A₃, A₄]
    push_cast
    ring
  change ‖((ρ : ℂ) ^ 2) * mapP0Left L Lt ((ρ : ℂ) ^ 2) x - ((((c - ctilde) * x / 8 : ℝ)) : ℂ)‖ ≤
    Mconst / ((k : ℝ) + 1)
  rw [hsplit]
  have htri : ‖A₁ + A₂ + A₃ - A₄‖ ≤ ‖A₁‖ + ‖A₂‖ + ‖A₃‖ + ‖A₄‖ :=
    (norm_sub_le (A₁ + A₂ + A₃) A₄).trans
      (add_le_add ((norm_add_le (A₁ + A₂) A₃).trans (add_le_add (norm_add_le A₁ A₂) le_rfl))
        le_rfl)
  have hA1 : ‖A₁‖ ≤ (|c| + |ctilde| + 1) ^ 2 * 8 / ((k : ℝ) + 1) := by
    dsimp only [A₁]
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hmain_diff
  have hA2 : ‖A₂‖ ≤ (|c| + |ctilde| + 1) ^ 2 * 10 / ((k : ℝ) + 1) := by
    dsimp only [A₂]
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hexp_tail1
  have hA3 : ‖A₃‖ ≤ (50 / (1 - x) ^ 2) / ((k : ℝ) + 1) := by
    dsimp only [A₃]; exact hE1
  have hA4 : ‖A₄‖ ≤ (50 / (1 - x) ^ 2) / ((k : ℝ) + 1) := by
    dsimp only [A₄]; exact hE2'
  have hsum_le :
      (|c| + |ctilde| + 1) ^ 2 * 8 / ((k : ℝ) + 1) +
        (|c| + |ctilde| + 1) ^ 2 * 10 / ((k : ℝ) + 1) +
        (50 / (1 - x) ^ 2) / ((k : ℝ) + 1) +
        (50 / (1 - x) ^ 2) / ((k : ℝ) + 1) ≤
      Mconst / ((k : ℝ) + 1) := by
    have hkpos : 0 < (k : ℝ) + 1 := by positivity
    dsimp only [Mconst]
    rw [← add_div, ← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hkpos.le
    have hsq : 0 ≤ (|c| + |ctilde| + 1) ^ 2 := sq_nonneg _
    have h50 : 50 / (1 - x) ^ 2 + 50 / (1 - x) ^ 2 = 100 / (1 - x) ^ 2 := by ring
    linarith only [hsq, h50]
  exact htri.trans ((add_le_add (add_le_add (add_le_add hA1 hA2) hA3) hA4).trans hsum_le)

/-- **Remark 3.1 Eq. `(3.7)` exact weighted `O(1/λ)` limit on `(0, 1)`**:
For `L = constPotentialJumpSL c` (`q ≡ c`, `r(x) = a₁² = -4`) and
`Ltilde = constPotentialJumpSL ctilde` (`q̃ ≡ c̃`, `r(x) = -4`), at every `x ∈ Ioo 0 1`,
the `O(1/λ)` asymptotic coefficient of `P₀(x, λ) = Φ(x, λ) φ̃(x, λ) - φ(x, λ) Φ̃(x, λ)` along
`λ_k = (2 k π)²` equals `-(c - c̃) * x / (2 * r(x))`, and its spatial derivative `d/dx` is
`-(q(x) - q̃(x)) / (2 * r(x))`. -/
theorem constPotentialJumpSL_lam_mul_mapP0Left_tendsto (c ctilde : ℝ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto
      (fun k : ℕ ↦
        (((2 * (k : ℝ) * Real.pi : ℝ) : ℂ) ^ 2) *
          mapP0Left (constPotentialJumpSL (c : ℂ)) (constPotentialJumpSL (ctilde : ℂ))
            (((2 * (k : ℝ) * Real.pi : ℝ) : ℂ) ^ 2) x)
      atTop
      (𝓝 (-((c : ℂ) - (ctilde : ℂ)) * (x : ℂ) /
        (2 * (constPotentialJumpSL (c : ℂ)).a₁ ^ 2))) := by
  let L := constPotentialJumpSL (c : ℂ)
  let Lt := constPotentialJumpSL (ctilde : ℂ)
  have ha₁_sq : L.a₁ ^ 2 = -4 := by
    dsimp only [L]; rw [constPotentialJumpSL_a₁]; ring_nf; rw [Complex.I_sq]; ring
  have htarget : -((c : ℂ) - (ctilde : ℂ)) * (x : ℂ) / (2 * L.a₁ ^ 2) =
      ((((c - ctilde) * x / 8 : ℝ)) : ℂ) := by
    rw [ha₁_sq]; push_cast; ring
  rw [htarget]
  set Mconst : ℝ := (|c| + |ctilde| + 1) ^ 2 * 30 + 100 / (1 - x) ^ 2
  have hbound_ev := remark31_pointwise_bound c ctilde x hx
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < ε / (Mconst + 1) by positivity)
  obtain ⟨K1, hK1⟩ := eventually_atTop.mp hbound_ev
  refine ⟨max K1 (N + 1), fun k hk ↦ ?_⟩
  have h1 := hK1 k ((le_max_left _ _).trans hk)
  have h2 : (N : ℝ) + 1 ≤ (k : ℝ) + 1 := by
    have hnat : N + 1 ≤ k + 1 := Nat.le_trans ((le_max_right _ _).trans hk) (Nat.le_succ k)
    exact_mod_cast hnat
  have hposM : 0 < Mconst + 1 := by positivity
  have hle1 : Mconst / ((k : ℝ) + 1) ≤ (Mconst + 1) * (1 / ((N : ℝ) + 1)) := by
    calc
      Mconst / ((k : ℝ) + 1)
          ≤ (Mconst + 1) / ((k : ℝ) + 1) := by gcongr; linarith
      _ ≤ (Mconst + 1) / ((N : ℝ) + 1) := by gcongr
      _ = (Mconst + 1) * (1 / ((N : ℝ) + 1)) := by ring
  have hlt : (Mconst + 1) * (1 / ((N : ℝ) + 1)) < ε := by
    calc
      (Mconst + 1) * (1 / ((N : ℝ) + 1))
          < (Mconst + 1) * (ε / (Mconst + 1)) := by gcongr
      _ = ε := by field_simp [hposM.ne']
  rw [Complex.dist_eq]
  linarith

/-- Leading `O(1/λ)` ray-limit density of `λ_k * P₀(x, λ_k)` along `λ_k = (2 k π)²` for
`constPotentialJumpSL c` vs. `constPotentialJumpSL ctilde`. -/
def remark31RayDensityLimit (c ctilde : ℝ) (x : ℝ) : ℂ :=
  limUnder atTop fun k : ℕ ↦
    (((2 * (k : ℝ) * Real.pi : ℝ) : ℂ) ^ 2) *
      mapP0Left (constPotentialJumpSL (c : ℂ)) (constPotentialJumpSL (ctilde : ℂ))
        (((2 * (k : ℝ) * Real.pi : ℝ) : ℂ) ^ 2) x

/-- Spatial derivative `ℱ_ray(x) = d/dx (remark31RayDensityLimit c ctilde x)` on `(0, 1)`. -/
def remark31RayF (c ctilde : ℝ) (x : ℝ) : ℂ :=
  deriv (remark31RayDensityLimit c ctilde) x

/-- Explicit evaluation of `remark31RayDensityLimit c ctilde x` on `Ioo 0 1` from
`constPotentialJumpSL_lam_mul_mapP0Left_tendsto`. -/
theorem remark31RayDensityLimit_eq (c ctilde : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    remark31RayDensityLimit c ctilde x =
      -((c : ℂ) - (ctilde : ℂ)) * (x : ℂ) /
        (2 * (constPotentialJumpSL (c : ℂ)).a₁ ^ 2) :=
  (constPotentialJumpSL_lam_mul_mapP0Left_tendsto c ctilde hx).limUnder_eq

/-- Exact spatial differentiability of `remark31RayDensityLimit c ctilde` on `Ioo 0 1`. -/
theorem hasDerivAt_remark31RayDensityLimit (c ctilde : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (remark31RayDensityLimit c ctilde)
      (-((c : ℂ) - (ctilde : ℂ)) / (2 * (constPotentialJumpSL (c : ℂ)).a₁ ^ 2)) x := by
  let kVal : ℂ := -((c : ℂ) - (ctilde : ℂ)) / (2 * (constPotentialJumpSL (c : ℂ)).a₁ ^ 2)
  have hlin : HasDerivAt (fun t : ℝ ↦ kVal * (t : ℂ)) kVal x := by
    have h1 := ((hasDerivAt_id x).ofReal_comp).const_mul kVal
    simpa [mul_one] using h1
  have hev : (fun t : ℝ ↦ remark31RayDensityLimit c ctilde t) =ᶠ[𝓝 x]
      (fun t : ℝ ↦ kVal * (t : ℂ)) := by
    filter_upwards [isOpen_Ioo.eventually_mem hx] with t ht
    rw [remark31RayDensityLimit_eq c ctilde ht]
    dsimp only [kVal]; ring
  exact hlin.congr_of_eventuallyEq hev

/-- Exact value of `remark31RayF c ctilde x` on `Ioo 0 1` in terms of `q`, `q̃`, and `weightR`. -/
theorem remark31RayF_eq (c ctilde : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    remark31RayF c ctilde x =
      -((constPotentialJumpSL (c : ℂ)).q x - (constPotentialJumpSL (ctilde : ℂ)).q x) /
        (2 * (constPotentialJumpSL (c : ℂ)).weightR x) := by
  rw [remark31RayF, (hasDerivAt_remark31RayDensityLimit c ctilde hx).deriv]
  rw [(constPotentialJumpSL (c : ℂ)).weightR_of_lt hx.2, constPotentialJumpSL_q,
    constPotentialJumpSL_q]

/-- **Remark 3.1 Eq. `(3.7)` weighted ray-limit reconstruction on `(0, 1)`**:
Using `remark31RayF c ctilde x := deriv (remark31RayDensityLimit c ctilde) x` computed from the
proven `O(1/λ)` limit of `λ_k * mapP0Left`, the repaired potential satisfies
`q(x) = q̃(x) - 2 * r(x) * remark31RayF c ctilde x` for every `x ∈ Ioo 0 1`. -/
theorem repaired_remark_3_1_const_potential (c ctilde : ℝ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) (constPotentialJumpSL (c : ℂ)).b) :
    let L := constPotentialJumpSL (c : ℂ)
    let Lt := constPotentialJumpSL (ctilde : ℂ)
    L.q x = Lt.q x - 2 * L.weightR x * remark31RayF c ctilde x := by
  intro L Lt
  have hx1 : x ∈ Ioo (0 : ℝ) 1 := hx
  rw [remark31RayF_eq c ctilde hx1]
  have hr : L.weightR x = L.a₁ ^ 2 := L.weightR_of_lt hx1.2
  have ha₁ : 2 * L.a₁ ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 L.ha₁_ne)
  rw [hr, mul_comm (2 * L.a₁ ^ 2) _, div_mul_cancel₀ _ ha₁]
  ring

/-- Ray-limit Remark 3.1 counterexample on `(constPotentialJumpSL 1, constPotentialJumpSL 0)`:
from `remark31RayF 1 0 x = deriv (remark31RayDensityLimit 1 0) x = 1 / 8`, the weighted formula
`q̃(x) - 2 r(x) remark31RayF 1 0 x = 1 = q(x)` holds, while the unweighted literal formula gives
`q̃(x) - 2 remark31RayF 1 0 x = -1 / 4 ≠ 1 = q(x)`. -/
theorem counterexample_literal_remark_3_1_ray_missing_weight {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) zeroPotentialJumpSL.b) :
    let L := constPotentialJumpSL (1 : ℂ)
    let Lt := constPotentialJumpSL (0 : ℂ)
    remark31RayF 1 0 x = (1 / 8 : ℂ) ∧
      Lt.q x - 2 * L.weightR x * remark31RayF 1 0 x = L.q x ∧
      Lt.q x - 2 * remark31RayF 1 0 x ≠ L.q x := by
  intro L Lt
  have hx1 : x ∈ Ioo (0 : ℝ) 1 := hx
  have hr : L.weightR x = -4 := by
    rw [L.weightR_of_lt hx1.2]
    dsimp only [L]
    rw [constPotentialJumpSL_a₁]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hF : remark31RayF 1 0 x = (1 / 8 : ℂ) := by
    rw [remark31RayF_eq 1 0 hx1, show ((1 : ℝ) : ℂ) = 1 by norm_num,
      show ((0 : ℝ) : ℂ) = 0 by norm_num, hr]
    have hq1 : L.q x = 1 := rfl
    have hq0 : Lt.q x = 0 := rfl
    rw [hq1, hq0]
    norm_num
  refine ⟨hF, ?_, ?_⟩
  · have hrep := repaired_remark_3_1_const_potential 1 0 hx1
    simpa [L, Lt] using hrep.symm
  · rw [hF]
    have hq1 : L.q x = 1 := rfl
    have hq0 : Lt.q x = 0 := rfl
    rw [hq1, hq0]
    norm_num

end Papers.arxiv_2402_05697
