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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Module.Convex
import Papers.arxiv_2409_09553.PolygonTriangulation

/-!
# Sector-Triangle Disk Covering Parameters

This module establishes the quantitative disk-covering parameters and closed-ball decomposition for
a fundamental sector triangle `convexHull ℝ {0, w, w⁻¹}`, where `w = exp (α * I)` and
`α ∈ (0, π / 3]`, for use in Tamás Erdélyi, *The number of real zeros of polynomials with
constrained coefficients* (`arXiv:2409.09553`), under standard Lean axioms.

## Main results

* `Papers.arxiv_2409_09553.exists_sector_parameters`: constructs `N₀ ≥ 1` and explicit
  parameters `γ ∈ (0, 1 / 4]` and `β > 2` such that for every `n ≥ N₀` and `ε = n ^ (-(1 / 2))`,
  `convexHull ℝ {0, w, w⁻¹}` is covered by the endpoint balls `closedBall w (β * ε)` and
  `closedBall w⁻¹ (β * ε)` together with the internally tangent balls
  `closedBall (γ * w) (1 - γ - ε)` and `closedBall (γ * w⁻¹) (1 - γ - ε)`.

## References

* Tamás Erdélyi, *The number of real zeros of polynomials with constrained coefficients*,
  `arXiv:2409.09553` (Section 5, proof of Theorem 3.3).
-/

public section

open Metric Set

namespace Papers.arxiv_2409_09553

private lemma convex_combo3_mem {S : Set ℂ} (hS : Convex ℝ S) {p₀ p₁ p₂ : ℂ}
    (hp₀ : p₀ ∈ S) (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S) {l₀ l₁ l₂ : ℝ}
    (hl₀ : 0 ≤ l₀) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hsum3 : l₀ + l₁ + l₂ = 1) :
    l₀ • p₀ + (l₁ • p₁ + l₂ • p₂) ∈ S := by
  by_cases h12 : l₁ + l₂ = 0
  · have hl₁0 : l₁ = 0 := by linarith
    have hl₂0 : l₂ = 0 := by linarith
    have hl₀1 : l₀ = 1 := by linarith
    simp [hl₀1, hl₁0, hl₂0, hp₀]
  · have hs : 0 < l₁ + l₂ := lt_of_le_of_ne (add_nonneg hl₁ hl₂) (Ne.symm h12)
    have hmid : (l₁ / (l₁ + l₂)) • p₁ + (l₂ / (l₁ + l₂)) • p₂ ∈ S :=
      hS hp₁ hp₂ (div_nonneg hl₁ hs.le) (div_nonneg hl₂ hs.le)
        (by rw [← add_div, div_self hs.ne'])
    have hcomb : l₀ • p₀ + (l₁ • p₁ + l₂ • p₂) =
        l₀ • p₀ + (l₁ + l₂) • ((l₁ / (l₁ + l₂)) • p₁ + (l₂ / (l₁ + l₂)) • p₂) := by
      simp only [smul_add, smul_smul, mul_div_cancel₀ _ hs.ne']
    rw [hcomb]
    exact hS hp₀ hmid hl₀ hs.le (by linarith)

private lemma sector_half_ball_cover {α γ β ε : ℝ}
    (hsin_pos : 0 < Real.sin α) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / 4)
    (hβ_gt : 2 < β) (hβ_ge : 4 / (Real.sin α) ^ 2 ≤ β)
    (hε_pos : 0 < ε) (hε14 : ε ≤ 1 / 4) (hεβ : ε ≤ 1 / (4 * β))
    {w : ℂ} (hw_norm : ‖w‖ = 1) (hwinv_norm : ‖w⁻¹‖ = 1)
    (hwinv_conj : w⁻¹ = starRingEnd ℂ w) (hw : w = Complex.exp ((α : ℝ) * Complex.I))
    {t₁ t₂ : ℝ} (ht₂ : 0 ≤ t₂) (ht₂₁ : t₂ ≤ t₁) (hsum : t₁ + t₂ ≤ 1) :
    t₁ • w + t₂ • w⁻¹ ∈
      Metric.closedBall w (β * ε) ∪ Metric.closedBall ((γ : ℂ) * w) (1 - γ - ε) := by
  set δ₁ := (β / 2) * ε
  have hδ₁_pos : 0 < δ₁ := by positivity
  have hδ₁_le : δ₁ ≤ 1 / 8 := by
    have hbe : β * ε ≤ 1 / 4 := by
      have h4 : ε * (4 * β) ≤ 1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * β)).mp hεβ
      linarith
    simp only [δ₁]
    linarith
  by_cases hnear : 1 - δ₁ ≤ t₁
  · refine Or.inl (Metric.mem_closedBall.mpr ?_)
    rw [dist_eq_norm]
    have hdiff : t₁ • w + t₂ • w⁻¹ - w = (t₁ - 1) • w + t₂ • w⁻¹ := by
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [hdiff]
    calc
      ‖(t₁ - 1) • w + t₂ • w⁻¹‖ ≤ ‖(t₁ - 1) • w‖ + ‖t₂ • w⁻¹‖ := norm_add_le _ _
      _ = |t₁ - 1| * ‖w‖ + |t₂| * ‖w⁻¹‖ := by
        simp only [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ = (1 - t₁) + t₂ := by
        rw [hw_norm, hwinv_norm, abs_of_nonpos (by linarith), abs_of_nonneg ht₂]
        ring
      _ ≤ δ₁ + δ₁ := by linarith
      _ = β * ε := by simp only [δ₁]; ring
  · push Not at hnear
    have hR₃_pos : 0 < 1 - γ - ε := by linarith
    have hp₀ : (0 : ℂ) ∈ Metric.closedBall ((γ : ℂ) * w) (1 - γ - ε) := by
      rw [Metric.mem_closedBall, dist_eq_norm, zero_sub, norm_neg, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hγ_pos.le, hw_norm, mul_one]
      linarith
    have hp₁ : ((1 - δ₁ : ℝ) • w) ∈ Metric.closedBall ((γ : ℂ) * w) (1 - γ - ε) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have heq : (1 - δ₁ : ℝ) • w - (γ : ℂ) * w = ((1 - δ₁ - γ : ℝ) : ℂ) * w := by
        simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
        ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hw_norm, mul_one]
      have : ε ≤ δ₁ := by
        simp only [δ₁]
        nlinarith
      linarith
    have harc : ∀ t : ℝ, δ₁ ≤ t → t ≤ 1 / 2 →
        ((1 - t) • w + t • w⁻¹) ∈ Metric.closedBall ((γ : ℂ) * w) (1 - γ - ε) := by
      intro t ht_lo ht_hi
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsq : ‖(1 - t) • w + t • w⁻¹ - (γ : ℂ) * w‖ ^ 2 ≤ (1 - γ - ε) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hwinv_conj]
        simp only [hw, Complex.real_smul, Complex.sub_re, Complex.sub_im, Complex.add_re,
          Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.ofReal_sub, Complex.ofReal_one, Complex.one_re, Complex.one_im,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.conj_re,
          Complex.conj_im, zero_mul, sub_zero, add_zero]
        have hsc : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
        have hquad :
            ((1 - t) * Real.cos α + t * Real.cos α - γ * Real.cos α) *
              ((1 - t) * Real.cos α + t * Real.cos α - γ * Real.cos α) +
            ((1 - t) * Real.sin α + t * -Real.sin α - γ * Real.sin α) *
              ((1 - t) * Real.sin α + t * -Real.sin α - γ * Real.sin α) =
            (1 - γ) ^ 2 - 4 * t * (1 - γ - t) * (Real.sin α) ^ 2 := by
          linear_combination (1 - γ) ^ 2 * hsc
        rw [hquad]
        have ht_bound : 2 * ε ≤ 4 * t * (1 - γ - t) * (Real.sin α) ^ 2 := by
          have hsin_sq_pos : 0 < (Real.sin α) ^ 2 := sq_pos_of_pos hsin_pos
          have h2δ : (2 / (Real.sin α) ^ 2) * ε ≤ δ₁ := by
            have hhalf : 2 / (Real.sin α) ^ 2 ≤ β / 2 := by
              calc
                2 / (Real.sin α) ^ 2 = (4 / (Real.sin α) ^ 2) / 2 := by ring
                _ ≤ β / 2 := by linarith [hβ_ge]
            calc
              (2 / (Real.sin α) ^ 2) * ε ≤ (β / 2) * ε :=
                mul_le_mul_of_nonneg_right hhalf hε_pos.le
              _ = δ₁ := rfl
          have ht_sin : 2 * ε ≤ t * (Real.sin α) ^ 2 := by
            calc
              2 * ε = ((2 / (Real.sin α) ^ 2) * ε) * (Real.sin α) ^ 2 := by
                rw [mul_comm (2 / (Real.sin α) ^ 2) ε, mul_assoc,
                  div_mul_cancel₀ _ hsin_sq_pos.ne', mul_comm]
              _ ≤ δ₁ * (Real.sin α) ^ 2 :=
                mul_le_mul_of_nonneg_right h2δ hsin_sq_pos.le
              _ ≤ t * (Real.sin α) ^ 2 :=
                mul_le_mul_of_nonneg_right ht_lo hsin_sq_pos.le
          have h1γt : 1 / 4 ≤ 1 - γ - t := by linarith
          calc
            2 * ε = 4 * (2 * ε) * (1 / 4) := by ring
            _ ≤ 4 * (t * (Real.sin α) ^ 2) * (1 - γ - t) := by
              have hmul1 : 4 * (2 * ε) ≤ 4 * (t * (Real.sin α) ^ 2) := by linarith
              have hnn : 0 ≤ 4 * (t * (Real.sin α) ^ 2) :=
                mul_nonneg (by norm_num) (mul_nonneg (hδ₁_pos.le.trans ht_lo) hsin_sq_pos.le)
              exact mul_le_mul hmul1 h1γt (by norm_num) hnn
            _ = 4 * t * (1 - γ - t) * (Real.sin α) ^ 2 := by ring
        have hε2 : (1 - γ - ε) ^ 2 = (1 - γ) ^ 2 - 2 * (1 - γ) * ε + ε ^ 2 := by ring
        have h1γ_le : 1 - γ ≤ 1 := by linarith
        have h2γε : 2 * (1 - γ) * ε ≤ 2 * ε := by
          have := mul_le_mul_of_nonneg_right h1γ_le hε_pos.le
          linarith
        have hε_sq_nn : 0 ≤ ε ^ 2 := sq_nonneg ε
        linarith
      exact (sq_le_sq₀ (norm_nonneg _) hR₃_pos.le).mp hsq
    have hp₂ := harc δ₁ le_rfl (by linarith)
    have hp₃ := harc (1 / 2) (by linarith) le_rfl
    set S₃ := Metric.closedBall ((γ : ℂ) * w) (1 - γ - ε)
    have hS₃_cvx : Convex ℝ S₃ := convex_closedBall _ _
    by_cases hsub : t₂ ≤ (δ₁ / (1 - δ₁)) * t₁
    · set l₀ := 1 - t₁ / (1 - δ₁)
      set l₁ := t₁ / (1 - δ₁) - t₂ / δ₁
      set l₂ := t₂ / δ₁
      have h1δ_pos : 0 < 1 - δ₁ := by linarith
      have hl₀ : 0 ≤ l₀ := by
        simp only [l₀, sub_nonneg]
        exact (div_le_one h1δ_pos).mpr hnear.le
      have hl₁ : 0 ≤ l₁ := by
        simp only [l₁, sub_nonneg]
        rw [div_le_div_iff₀ hδ₁_pos h1δ_pos]
        have h1 : t₂ / δ₁ * (1 - δ₁) ≤ t₁ := (le_div_iff₀ h1δ_pos).mp (by
          calc
            t₂ / δ₁ ≤ ((δ₁ / (1 - δ₁)) * t₁) / δ₁ := div_le_div_of_nonneg_right hsub hδ₁_pos.le
            _ = t₁ / (1 - δ₁) := by field_simp [hδ₁_pos.ne', h1δ_pos.ne'])
        rw [div_mul_eq_mul_div, div_le_iff₀ hδ₁_pos] at h1
        exact h1
      have hl₂ : 0 ≤ l₂ := div_nonneg ht₂ hδ₁_pos.le
      have hlsum : l₀ + l₁ + l₂ = 1 := by simp only [l₀, l₁, l₂]; ring
      have hc₁ : l₁ * (1 - δ₁) + l₂ * (1 - δ₁) = t₁ := by
        simp only [l₁, l₂]
        field_simp [h1δ_pos.ne', hδ₁_pos.ne']
        ring
      have hc₂ : l₂ * δ₁ = t₂ := by
        simp only [l₂]
        exact div_mul_cancel₀ t₂ hδ₁_pos.ne'
      have hcomb : t₁ • w + t₂ • w⁻¹ =
          l₀ • (0 : ℂ) + (l₁ • ((1 - δ₁ : ℝ) • w) + l₂ • ((1 - δ₁ : ℝ) • w + δ₁ • w⁻¹)) := by
        have hvec :
            l₀ • (0 : ℂ) + (l₁ • ((1 - δ₁ : ℝ) • w) + l₂ • ((1 - δ₁ : ℝ) • w + δ₁ • w⁻¹)) =
              (l₁ * (1 - δ₁) + l₂ * (1 - δ₁)) • w + (l₂ * δ₁) • w⁻¹ := by
          module
        rw [hvec, hc₁, hc₂]
      rw [hcomb]
      exact Or.inr (convex_combo3_mem hS₃_cvx hp₀ hp₁ hp₂ hl₀ hl₁ hl₂ hlsum)
    · push Not at hsub
      set d := 1 - 2 * δ₁
      have hd_pos : 0 < d := by simp only [d]; linarith
      have hd_ne : (1 - 2 * δ₁ : ℝ) ≠ 0 := hd_pos.ne'
      have h1δ_pos : 0 < 1 - δ₁ := by linarith
      set l₀ := 1 - (t₁ + t₂)
      set l₂ := (t₁ - t₂) / d
      set l₃ := (2 * (1 - δ₁) * t₂ - 2 * δ₁ * t₁) / d
      have hl₀ : 0 ≤ l₀ := by simp only [l₀]; linarith
      have hl₂ : 0 ≤ l₂ := div_nonneg (sub_nonneg.mpr ht₂₁) hd_pos.le
      have hl₃ : 0 ≤ l₃ := by
        refine div_nonneg ?_ hd_pos.le
        rw [div_mul_eq_mul_div] at hsub
        have := (div_lt_iff₀ h1δ_pos).mp hsub
        linarith
      have hlsum : l₀ + l₂ + l₃ = 1 := by
        simp only [l₀, l₂, l₃, d]
        field_simp [hd_ne]
        ring
      have hc₁ : l₂ * (1 - δ₁) + l₃ * (1 - (1 / 2 : ℝ)) = t₁ := by
        simp only [l₂, l₃, d]
        field_simp [hd_ne]
        ring
      have hc₂ : l₂ * δ₁ + l₃ * (1 / 2 : ℝ) = t₂ := by
        simp only [l₂, l₃, d]
        field_simp [hd_ne]
        ring
      have hcomb : t₁ • w + t₂ • w⁻¹ =
          l₀ • (0 : ℂ) +
            (l₂ • ((1 - δ₁ : ℝ) • w + δ₁ • w⁻¹) +
              l₃ • ((1 - (1 / 2 : ℝ)) • w + (1 / 2 : ℝ) • w⁻¹)) := by
        have hvec :
            l₀ • (0 : ℂ) +
              (l₂ • ((1 - δ₁ : ℝ) • w + δ₁ • w⁻¹) +
                l₃ • ((1 - (1 / 2 : ℝ)) • w + (1 / 2 : ℝ) • w⁻¹)) =
              (l₂ * (1 - δ₁) + l₃ * (1 - (1 / 2 : ℝ))) • w +
                (l₂ * δ₁ + l₃ * (1 / 2 : ℝ)) • w⁻¹ := by
          module
        rw [hvec, hc₁, hc₂]
      rw [hcomb]
      exact Or.inr (convex_combo3_mem hS₃_cvx hp₀ hp₂ hp₃ hl₀ hl₂ hl₃ hlsum)

/-- Constructs threshold `N₀ ≥ 1` and geometric parameters `γ`, `β` such that for all `n ≥ N₀`
and `ε = n ^ (-(1 / 2))`, the fundamental sector triangle `convexHull ℝ {0, w, w⁻¹}` is covered
by two small endpoint closed balls of radius `β * ε` and two interior tangent closed balls of
radius `1 - γ - ε`. -/
theorem exists_sector_parameters {α : ℝ} (hα : α ∈ Set.Ioc 0 (Real.pi / 3)) :
    let w : ℂ := Complex.exp ((α : ℝ) * Complex.I)
    let x₀ : ℝ := Real.cos α + (1 - Real.cos α) / 2
    let γ : ℝ := min (1 / 4) ((1 - x₀ ^ 2) / (2 * (1 - x₀ * Real.cos α)))
    let β : ℝ := 4 / (Real.sin α) ^ 2 + 2
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ 0 < γ ∧ γ ≤ 1 / 4 ∧ 2 < β ∧
      ‖(γ : ℂ) * w - (x₀ : ℂ)‖ ≤ 1 - γ ∧
      ∀ n : ℕ, N₀ ≤ n →
        let ε : ℝ := (n : ℝ) ^ (-(1 / 2 : ℝ))
        0 < ε ∧ ε ≤ 1 / 4 ∧ ε ≤ 1 / (4 * β) ∧
        ε ≤ (1 - 2 * γ) * (Real.sin α) ^ 2 / 4 ∧
        convexHull ℝ ({0, w, w⁻¹} : Set ℂ) ⊆
          Metric.closedBall w (β * ε) ∪
          Metric.closedBall w⁻¹ (β * ε) ∪
          Metric.closedBall ((γ : ℂ) * w) (1 - γ - ε) ∪
          Metric.closedBall ((γ : ℂ) * w⁻¹) (1 - γ - ε) := by
  intro w x₀ γ β
  have hα0 : 0 < α := hα.1
  have hαpi3 : α ≤ Real.pi / 3 := hα.2
  have hαpi : α < Real.pi := lt_of_le_of_lt hαpi3 (by linarith [Real.pi_pos])
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαpi
  have hcos_lt : Real.cos α < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one α) fun h ↦ ?_
    have hsc := Real.sin_sq_add_cos_sq α
    nlinarith [sq_pos_of_pos hsin_pos]
  have hcos_ge : 1 / 2 ≤ Real.cos α := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hα0.le (by linarith [Real.pi_pos]) hαpi3
  have hx₀_ge : 3 / 4 ≤ x₀ := by simp only [x₀]; linarith
  have hx₀_lt : x₀ < 1 := by simp only [x₀]; linarith
  have hx₀_pos : 0 < x₀ := by linarith
  have hnum_pos : 0 < 1 - x₀ ^ 2 := by nlinarith
  have hden_pos : 0 < 2 * (1 - x₀ * Real.cos α) := by nlinarith
  have hγ_pos : 0 < γ := lt_min (by norm_num) (div_pos hnum_pos hden_pos)
  have hγ_le : γ ≤ 1 / 4 := min_le_left _ _
  have hβ_gt : 2 < β := by
    have : 0 < 4 / (Real.sin α) ^ 2 := by positivity
    simp only [β]
    linarith
  have hβ_ge : 4 / (Real.sin α) ^ 2 ≤ β := by simp only [β]; linarith
  have hw_norm : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I α
  have hwinv_norm : ‖w⁻¹‖ = 1 := by simp [hw_norm]
  have hwinv_conj : w⁻¹ = starRingEnd ℂ w := by
    have hmul : w * starRingEnd ℂ w = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw_norm]
      norm_num
    exact inv_eq_of_mul_eq_one_right hmul
  have hγ_dist : ‖(γ : ℂ) * w - (x₀ : ℂ)‖ ≤ 1 - γ := by
    have hγ_bound : γ ≤ (1 - x₀ ^ 2) / (2 * (1 - x₀ * Real.cos α)) := min_le_right _ _
    have hγ_mul : 2 * γ * (1 - x₀ * Real.cos α) ≤ 1 - x₀ ^ 2 := by
      have := (le_div_iff₀ hden_pos).mp hγ_bound
      linarith
    have hsq : ‖(γ : ℂ) * w - (x₀ : ℂ)‖ ^ 2 ≤ (1 - γ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [w, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero]
      have hsc : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
      nlinarith [sq_nonneg γ, sq_nonneg (Real.sin α), sq_nonneg (Real.cos α)]
    exact (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp hsq
  set B := min (1 / 4) (min (1 / (4 * β)) ((1 - 2 * γ) * (Real.sin α) ^ 2 / 4))
  have hB_pos : 0 < B := by
    refine lt_min (by norm_num) (lt_min ?_ ?_)
    · positivity
    · have : 0 < 1 - 2 * γ := by linarith
      positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / B ^ 2)
  refine ⟨max 1 M, le_max_left 1 M, hγ_pos, hγ_le, hβ_gt, hγ_dist, fun n hn ↦ ?_⟩
  intro ε
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 M) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hn_pos _
  have hε_sq : ε ^ 2 = (n : ℝ)⁻¹ := by
    simp only [ε]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
    exact Real.rpow_neg_one (n : ℝ)
  have hε_le_B : ε ≤ B := by
    have hn_gt : 1 / B ^ 2 < (n : ℝ) :=
      lt_of_lt_of_le hM (Nat.cast_le.mpr (le_trans (le_max_right 1 M) hn))
    have hinv_lt : (n : ℝ)⁻¹ < B ^ 2 := by
      rw [inv_lt_comm₀ hn_pos (sq_pos_of_pos hB_pos)]
      simpa [one_div] using hn_gt
    exact (sq_le_sq₀ hε_pos.le hB_pos.le).mp (hε_sq.le.trans hinv_lt.le)
  have hε14 : ε ≤ 1 / 4 := hε_le_B.trans (min_le_left _ _)
  have hεβ : ε ≤ 1 / (4 * β) := hε_le_B.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεγ : ε ≤ (1 - 2 * γ) * (Real.sin α) ^ 2 / 4 :=
    hε_le_B.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨hε_pos, hε14, hεβ, hεγ, ?_⟩
  intro z hz
  rcases mem_convexHull_zero_pair_iff.mp hz with ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩
  rcases le_total t₂ t₁ with h21 | h12
  · rcases sector_half_ball_cover hsin_pos hγ_pos hγ_le hβ_gt hβ_ge hε_pos hε14 hεβ
        hw_norm hwinv_norm hwinv_conj rfl ht₂ h21 hsum with h1 | h3
    · exact Or.inl (Or.inl (Or.inl h1))
    · exact Or.inl (Or.inr h3)
  · have hconj_mem : t₂ • w + t₁ • w⁻¹ ∈
        Metric.closedBall w (β * ε) ∪ Metric.closedBall ((γ : ℂ) * w) (1 - γ - ε) :=
      sector_half_ball_cover hsin_pos hγ_pos hγ_le hβ_gt hβ_ge hε_pos hε14 hεβ
        hw_norm hwinv_norm hwinv_conj rfl ht₁ h12 (by linarith)
    have hconj_eq : starRingEnd ℂ (t₁ • w + t₂ • w⁻¹) = t₂ • w + t₁ • w⁻¹ := by
      rw [hwinv_conj]
      simp only [map_add, Complex.real_smul, map_mul, Complex.conj_ofReal]
      change t₁ • star w + t₂ • star (star w) = t₂ • w + t₁ • star w
      rw [star_star, add_comm]
    rcases hconj_mem with h1 | h3
    · refine Or.inl (Or.inl (Or.inr (Metric.mem_closedBall.mpr ?_)))
      rw [Metric.mem_closedBall, dist_eq_norm] at h1
      have hdiff_conj :
          starRingEnd ℂ (t₁ • w + t₂ • w⁻¹ - w⁻¹) = t₂ • w + t₁ • w⁻¹ - w := by
        rw [map_sub, hconj_eq, hwinv_conj]
        change t₂ • w + t₁ • star w - star (star w) = t₂ • w + t₁ • star w - w
        rw [star_star]
      rw [dist_eq_norm, ← norm_star]
      change ‖starRingEnd ℂ (t₁ • w + t₂ • w⁻¹ - w⁻¹)‖ ≤ β * ε
      rw [hdiff_conj]
      exact h1
    · refine Or.inr (Metric.mem_closedBall.mpr ?_)
      rw [Metric.mem_closedBall, dist_eq_norm] at h3
      have hdiff_conj :
          starRingEnd ℂ (t₁ • w + t₂ • w⁻¹ - (γ : ℂ) * w⁻¹) =
            t₂ • w + t₁ • w⁻¹ - (γ : ℂ) * w := by
        rw [map_sub, hconj_eq, map_mul, Complex.conj_ofReal, hwinv_conj]
        change t₂ • w + t₁ • star w - (γ : ℂ) * star (star w) =
          t₂ • w + t₁ • star w - (γ : ℂ) * w
        rw [star_star]
      rw [dist_eq_norm, ← norm_star]
      change ‖starRingEnd ℂ (t₁ • w + t₂ • w⁻¹ - (γ : ℂ) * w⁻¹)‖ ≤ 1 - γ - ε
      rw [hdiff_conj]
      exact h3

end Papers.arxiv_2409_09553
