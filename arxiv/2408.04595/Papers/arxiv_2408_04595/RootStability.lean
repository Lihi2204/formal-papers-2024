module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koulik Khamaru, Cun-Hui Zhang, "Inference
   with the Upper Confidence Bound Algorithm", arXiv:2408.04595 (v1),
   https://arxiv.org/abs/2408.04595. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_04595.Concentration

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Quantitative Root Stability of the Characteristic Equation

This module establishes quantitative perturbation bounds for the characteristic equation root
`n^\star` (`charEq K Δ T y = 1`) in terms of the fraction of `B_0`-near-optimal arms
(`nearOptimalArms K Δ T B_0`), proves the transfer of optimal-arm stability to every arm
`a \in [K]`, and shows `armTargetPulls (K T) (Δ T) T (a T) \to \infty` when `T / K(T) \to \infty`
and `\Delta_{a(T)}(T) / \sqrt{2 \log T} \to 0` (`arXiv:2408.04595v1`, Section 5.1.6 and
Section 5.3.1).

## Main declarations

* `Papers.«arxiv-2408.04595».charEq_nStarOpt_mul_one_add_ge`,
  `Papers.«arxiv-2408.04595».charEq_nStarOpt_mul_one_sub_le`: quantitative separation of
  `charEq K Δ T (nStarOpt * (1 ± ε))` from `1` (Section 5.3.1).
* `Papers.«arxiv-2408.04595».ratio_sub_one_le_of_charEq_close`: inversion of `charEq` proximity to
  `|y / nStarOpt K Δ T - 1| < ε`.
* `Papers.«arxiv-2408.04595».armTargetPulls_ratio_sub_one_le`: transfer of optimal-arm stability
  and sandwich bounds to every arm `a` (Section 5.1.6).
* `Papers.«arxiv-2408.04595».tendsto_armTargetPulls_atTop`: divergence `n^\star_a(T) \to \infty`.

## Source correspondence

Corresponds to `arXiv:2408.04595v1`, Section 5.1.6 and Section 5.3.1.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2408_04595

section CharacteristicRootStability

/-- Quantitative lower bound on `charEq K Δ T (nStarOpt * (1 + ε))` in terms of the fraction of
`B₀`-near-optimal arms (Section 5.3.1). -/
theorem charEq_nStarOpt_mul_one_add_ge {K T : ℕ} (hK : 0 < K) (hT : 2 ≤ T)
    {Δ : Fin K → ℝ} (hΔ₀ : Δ ⟨0, hK⟩ = 0) {B₀ ε : ℝ} (hB₀ : 0 ≤ B₀)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2) :
    1 + (((nearOptimalArms K Δ T B₀).card : ℝ) / (K : ℝ)) *
          (ε / (6 * (1 + 2 * B₀) ^ 2 * (1 + B₀) ^ 2)) ≤
      charEq K Δ T (nStarOpt K Δ T * (1 + ε)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hn_pos : 0 < nStarOpt K Δ T := nStarOpt_pos hK hT hΔ₀
  have h1ε_pos : 0 < 1 + ε := by linarith
  have hchar1 : charEq K Δ T (nStarOpt K Δ T) = 1 := charEq_nStarOpt hK hT hΔ₀
  let f : Fin K → ℝ := fun a ↦
    1 / (Real.sqrt ((T : ℝ) / (nStarOpt K Δ T * (1 + ε))) +
      Real.sqrt ((T : ℝ) * (Δ a) ^ 2 / (2 * Real.log T))) ^ 2
  let g : Fin K → ℝ := fun a ↦
    1 / (Real.sqrt ((T : ℝ) / nStarOpt K Δ T) +
      Real.sqrt ((T : ℝ) * (Δ a) ^ 2 / (2 * Real.log T))) ^ 2
  let S := nearOptimalArms K Δ T B₀
  have hfg_ge : ∀ a : Fin K, g a ≤ f a := fun a ↦
    charEq_term_monotoneOn T hT (Δ a) hn_pos (mul_pos hn_pos h1ε_pos) (by nlinarith)
  have hsplit_f : charEq K Δ T (nStarOpt K Δ T * (1 + ε)) =
      (∑ a ∈ S, f a) + ∑ a ∈ Finset.univ \ S, f a := by
    rw [charEq_def, ← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
  have hsplit_g : charEq K Δ T (nStarOpt K Δ T) =
      (∑ a ∈ S, g a) + ∑ a ∈ Finset.univ \ S, g a := by
    rw [charEq_def, ← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
  have hdiff_ge :
      ∑ a ∈ S, (f a - g a) ≤
        charEq K Δ T (nStarOpt K Δ T * (1 + ε)) - charEq K Δ T (nStarOpt K Δ T) := by
    rw [hsplit_f, hsplit_g, Finset.sum_sub_distrib]
    linarith [Finset.sum_le_sum fun a (_ : a ∈ Finset.univ \ S) ↦ hfg_ge a]
  let C : ℝ := (1 + 2 * B₀) ^ 2 * (1 + B₀) ^ 2
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hterm_diff : ∀ a ∈ S,
      (nStarOpt K Δ T / (T : ℝ)) * (ε / (6 * C)) ≤ f a - g a := by
    intro a ha
    dsimp only [S] at ha
    rw [nearOptimalArms_def] at ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    let u := Real.sqrt ((T : ℝ) / nStarOpt K Δ T)
    let v := Real.sqrt ((T : ℝ) * (Δ a) ^ 2 / (2 * Real.log T))
    let r := Real.sqrt (1 + ε)
    have hu_pos : 0 < u := Real.sqrt_pos.mpr (div_pos hT_pos hn_pos)
    have hv_nn : 0 ≤ v := Real.sqrt_nonneg _
    have hr_pos : 0 < r := Real.sqrt_pos.mpr h1ε_pos
    have hr_ge1 : 1 ≤ r := Real.one_le_sqrt.mpr (by linarith)
    have hr_le2 : r ≤ 2 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, by nlinarith⟩
    have hv_le : v ≤ B₀ * u := by
      have hmul : v = u * Real.sqrt (nStarOpt K Δ T * (Δ a) ^ 2 / (2 * Real.log T)) := by
        dsimp only [u, v]
        rw [← Real.sqrt_mul (div_nonneg hT_pos.le hn_pos.le)]
        congr 1
        field_simp [hn_pos.ne']
      rw [hmul, mul_comm]
      exact mul_le_mul_of_nonneg_right ha hu_pos.le
    have hfu_eq : Real.sqrt ((T : ℝ) / (nStarOpt K Δ T * (1 + ε))) = u / r := by
      dsimp only [u, r]
      rw [← Real.sqrt_div (div_nonneg hT_pos.le hn_pos.le)]
      congr 1
      field_simp [hn_pos.ne', h1ε_pos.ne']
    have hfa_pos : 0 < u / r + v := by positivity
    have hga_pos : 0 < u + v := by positivity
    have hdiff_id :
        f a - g a =
          ((u - u / r) * (u + v + (u / r + v))) / ((u / r + v) ^ 2 * (u + v) ^ 2) := by
      dsimp only [f, g]
      rw [hfu_eq]
      field_simp [hfa_pos.ne', hga_pos.ne']
      ring
    have hnum_ge :
        (ε / 6) * u ^ 2 ≤ (u - u / r) * (u + v + (u / r + v)) := by
      have h1 : (ε / 6) * u ≤ u - u / r := by
        have hid : u - u / r = u * ((r ^ 2 - 1) / (r * (r + 1))) := by
          field_simp [hr_pos.ne', (by linarith : r + 1 ≠ 0)]
          ring
        rw [hid, Real.sq_sqrt h1ε_pos.le]
        have hr_prod : r * (r + 1) ≤ 6 := by nlinarith
        have hfrac : ε / 6 ≤ (1 + ε - 1) / (r * (r + 1)) := by
          rw [add_sub_cancel_left, div_le_div_iff₀ (by norm_num) (by positivity)]
          exact mul_le_mul_of_nonneg_left hr_prod hε₀.le
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hfrac hu_pos.le
      have h2 : u ≤ u + v + (u / r + v) := by
        have : 0 < u / r := div_pos hu_pos hr_pos
        linarith
      have h1_nn : 0 ≤ u - u / r := by
        have : 0 ≤ (ε / 6) * u := by positivity
        linarith
      calc (ε / 6) * u ^ 2 = ((ε / 6) * u) * u := by ring
        _ ≤ (u - u / r) * (u + v + (u / r + v)) :=
            mul_le_mul h1 h2 hu_pos.le h1_nn
    have hden_le :
        (u / r + v) ^ 2 * (u + v) ^ 2 ≤ C * u ^ 4 := by
      have ha1 : u / r + v ≤ (1 + B₀) * u := by
        have : u / r ≤ u := div_le_self hu_pos.le hr_ge1
        linarith
      have ha2 : u + v ≤ (1 + 2 * B₀) * u := by linarith
      have hp1 : (u / r + v) ^ 2 ≤ ((1 + B₀) * u) ^ 2 :=
        pow_le_pow_left₀ hfa_pos.le ha1 2
      have hp2 : (u + v) ^ 2 ≤ ((1 + 2 * B₀) * u) ^ 2 :=
        pow_le_pow_left₀ hga_pos.le ha2 2
      calc (u / r + v) ^ 2 * (u + v) ^ 2
          ≤ ((1 + B₀) * u) ^ 2 * ((1 + 2 * B₀) * u) ^ 2 :=
            mul_le_mul hp1 hp2 (sq_nonneg _) (sq_nonneg _)
        _ = C * u ^ 4 := by dsimp only [C]; ring
    have hu_sq : u ^ 2 = (T : ℝ) / nStarOpt K Δ T := Real.sq_sqrt (div_nonneg hT_pos.le hn_pos.le)
    rw [hdiff_id]
    calc (nStarOpt K Δ T / (T : ℝ)) * (ε / (6 * C))
        = ((ε / 6) * u ^ 2) / (C * u ^ 4) := by
          have hrew : ((ε / 6) * u ^ 2) / (C * u ^ 4) =
              (1 / u ^ 2) * (ε / (6 * C)) := by
            field_simp [hu_pos.ne', hC_pos.ne']
          rw [hrew, hu_sq, one_div_div]
      _ ≤ ((u - u / r) * (u + v + (u / r + v))) / ((u / r + v) ^ 2 * (u + v) ^ 2) :=
          div_le_div₀ (mul_nonneg (sub_nonneg.mpr (div_le_self hu_pos.le hr_ge1))
            (by positivity)) hnum_ge (by positivity) hden_le
  have hsum_ge :
      (S.card : ℝ) * ((nStarOpt K Δ T / (T : ℝ)) * (ε / (6 * C))) ≤
        ∑ a ∈ S, (f a - g a) := by
    calc (S.card : ℝ) * ((nStarOpt K Δ T / (T : ℝ)) * (ε / (6 * C)))
        = ∑ _a ∈ S, ((nStarOpt K Δ T / (T : ℝ)) * (ε / (6 * C))) := by simp
      _ ≤ ∑ a ∈ S, (f a - g a) := Finset.sum_le_sum hterm_diff
  have hn_div_T := inv_K_le_nStarOpt_div_T hK hT hΔ₀
  have hprod_ge :
      (((S.card : ℝ) / (K : ℝ)) * (ε / (6 * C))) ≤
        (S.card : ℝ) * ((nStarOpt K Δ T / (T : ℝ)) * (ε / (6 * C))) := by
    have : (((S.card : ℝ) / (K : ℝ)) * (ε / (6 * C))) =
        (S.card : ℝ) * ((1 / (K : ℝ)) * (ε / (6 * C))) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hn_div_T (by positivity)) (Nat.cast_nonneg _)
  have hconst_eq :
      6 * (1 + 2 * B₀) ^ 2 * (1 + B₀) ^ 2 = 6 * C := by dsimp only [C]; ring
  rw [hconst_eq]
  linarith

/-- Quantitative upper bound on `charEq K Δ T (nStarOpt * (1 - ε))` in terms of the fraction of
`B₀`-near-optimal arms (Section 5.3.1). -/
theorem charEq_nStarOpt_mul_one_sub_le {K T : ℕ} (hK : 0 < K) (hT : 2 ≤ T)
    {Δ : Fin K → ℝ} (hΔ₀ : Δ ⟨0, hK⟩ = 0) {B₀ ε : ℝ} (hB₀ : 0 ≤ B₀)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2) :
    charEq K Δ T (nStarOpt K Δ T * (1 - ε)) ≤
      1 - (((nearOptimalArms K Δ T B₀).card : ℝ) / (K : ℝ)) *
        (ε / (4 * (1 + 2 * B₀) ^ 2 * (1 + B₀) ^ 2)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hn_pos : 0 < nStarOpt K Δ T := nStarOpt_pos hK hT hΔ₀
  have h1ε_pos : 0 < 1 - ε := by linarith
  have hchar1 : charEq K Δ T (nStarOpt K Δ T) = 1 := charEq_nStarOpt hK hT hΔ₀
  let f : Fin K → ℝ := fun a ↦
    1 / (Real.sqrt ((T : ℝ) / (nStarOpt K Δ T * (1 - ε))) +
      Real.sqrt ((T : ℝ) * (Δ a) ^ 2 / (2 * Real.log T))) ^ 2
  let g : Fin K → ℝ := fun a ↦
    1 / (Real.sqrt ((T : ℝ) / nStarOpt K Δ T) +
      Real.sqrt ((T : ℝ) * (Δ a) ^ 2 / (2 * Real.log T))) ^ 2
  let S := nearOptimalArms K Δ T B₀
  have hfg_le : ∀ a : Fin K, f a ≤ g a := fun a ↦
    charEq_term_monotoneOn T hT (Δ a) (mul_pos hn_pos h1ε_pos) hn_pos (by nlinarith)
  have hsplit_f : charEq K Δ T (nStarOpt K Δ T * (1 - ε)) =
      (∑ a ∈ S, f a) + ∑ a ∈ Finset.univ \ S, f a := by
    rw [charEq_def, ← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
  have hsplit_g : charEq K Δ T (nStarOpt K Δ T) =
      (∑ a ∈ S, g a) + ∑ a ∈ Finset.univ \ S, g a := by
    rw [charEq_def, ← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
  have hdiff_ge :
      ∑ a ∈ S, (g a - f a) ≤
        charEq K Δ T (nStarOpt K Δ T) - charEq K Δ T (nStarOpt K Δ T * (1 - ε)) := by
    rw [hsplit_f, hsplit_g, Finset.sum_sub_distrib]
    linarith [Finset.sum_le_sum fun a (_ : a ∈ Finset.univ \ S) ↦ hfg_le a]
  let C : ℝ := (1 + 2 * B₀) ^ 2 * (1 + B₀) ^ 2
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hterm_diff : ∀ a ∈ S,
      (nStarOpt K Δ T / (T : ℝ)) * (ε / (4 * C)) ≤ g a - f a := by
    intro a ha
    dsimp only [S] at ha
    rw [nearOptimalArms_def] at ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    let u := Real.sqrt ((T : ℝ) / nStarOpt K Δ T)
    let v := Real.sqrt ((T : ℝ) * (Δ a) ^ 2 / (2 * Real.log T))
    let r := Real.sqrt (1 - ε)
    have hu_pos : 0 < u := Real.sqrt_pos.mpr (div_pos hT_pos hn_pos)
    have hv_nn : 0 ≤ v := Real.sqrt_nonneg _
    have hr_pos : 0 < r := Real.sqrt_pos.mpr h1ε_pos
    have hr_le1 : r ≤ 1 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, by linarith⟩
    have hv_le : v ≤ B₀ * u := by
      have hmul : v = u * Real.sqrt (nStarOpt K Δ T * (Δ a) ^ 2 / (2 * Real.log T)) := by
        dsimp only [u, v]
        rw [← Real.sqrt_mul (div_nonneg hT_pos.le hn_pos.le)]
        congr 1
        field_simp [hn_pos.ne']
      rw [hmul, mul_comm]
      exact mul_le_mul_of_nonneg_right ha hu_pos.le
    have hfu_eq : Real.sqrt ((T : ℝ) / (nStarOpt K Δ T * (1 - ε))) = u / r := by
      dsimp only [u, r]
      rw [← Real.sqrt_div (div_nonneg hT_pos.le hn_pos.le)]
      congr 1
      field_simp [hn_pos.ne', h1ε_pos.ne']
    have hfa_pos : 0 < u / r + v := by positivity
    have hga_pos : 0 < u + v := by positivity
    have hdiff_id :
        g a - f a =
          ((u / r - u) * (u / r + v + (u + v))) / ((u + v) ^ 2 * (u / r + v) ^ 2) := by
      dsimp only [f, g]
      rw [hfu_eq]
      field_simp [hfa_pos.ne', hga_pos.ne']
      ring
    have hnum_ge :
        (ε / 2) * (u ^ 2 / r ^ 2) ≤ (u / r - u) * (u / r + v + (u + v)) := by
      have h1 : (ε / 2) * (u / r) ≤ u / r - u := by
        have hid : u / r - u = (u / r) * ((1 - r ^ 2) / (1 + r)) := by
          field_simp [hr_pos.ne', (by linarith : 1 + r ≠ 0)]
          ring
        rw [hid, Real.sq_sqrt h1ε_pos.le]
        have hfrac : ε / 2 ≤ (1 - (1 - ε)) / (1 + r) := by
          rw [sub_sub_cancel, div_le_div_iff₀ (by norm_num) (by positivity)]
          have : ε * (1 + r) ≤ ε * 2 := mul_le_mul_of_nonneg_left (by linarith) hε₀.le
          linarith
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hfrac (div_nonneg hu_pos.le hr_pos.le)
      have h2 : u / r ≤ u / r + v + (u + v) := by linarith
      calc (ε / 2) * (u ^ 2 / r ^ 2)
          = ((ε / 2) * (u / r)) * (u / r) := by ring
        _ ≤ (u / r - u) * (u / r + v + (u + v)) :=
            mul_le_mul h1 h2 (div_nonneg hu_pos.le hr_pos.le)
              (sub_nonneg.mpr (le_div_self hu_pos.le hr_pos hr_le1))
    have hden_le :
        (u + v) ^ 2 * (u / r + v) ^ 2 ≤ C * (u / r) ^ 4 := by
      have hur_ge : u ≤ u / r := le_div_self hu_pos.le hr_pos hr_le1
      have hv_le' : v ≤ B₀ * (u / r) := hv_le.trans (mul_le_mul_of_nonneg_left hur_ge hB₀)
      have ha1 : u + v ≤ (1 + B₀) * (u / r) := by linarith
      have ha2 : u / r + v ≤ (1 + 2 * B₀) * (u / r) := by linarith
      calc (u + v) ^ 2 * (u / r + v) ^ 2
          ≤ ((1 + B₀) * (u / r)) ^ 2 * ((1 + 2 * B₀) * (u / r)) ^ 2 :=
            mul_le_mul (pow_le_pow_left₀ hga_pos.le ha1 2)
              (pow_le_pow_left₀ hfa_pos.le ha2 2) (sq_nonneg _) (sq_nonneg _)
        _ = C * (u / r) ^ 4 := by dsimp only [C]; ring
    have hu_sq : u ^ 2 = (T : ℝ) / nStarOpt K Δ T := Real.sq_sqrt (div_nonneg hT_pos.le hn_pos.le)
    rw [hdiff_id]
    calc (nStarOpt K Δ T / (T : ℝ)) * (ε / (4 * C))
        ≤ ((ε / 2) * (u ^ 2 / r ^ 2)) / (C * (u / r) ^ 4) := by
          have hrew1 : ((ε / 2) * (u ^ 2 / r ^ 2)) / (C * (u / r) ^ 4) =
              (r ^ 2 / u ^ 2) * (ε / (2 * C)) := by
            field_simp [hu_pos.ne', hr_pos.ne', hC_pos.ne']
          rw [hrew1, hu_sq, Real.sq_sqrt h1ε_pos.le]
          have hrew2 : ((1 - ε) / ((T : ℝ) / nStarOpt K Δ T)) * (ε / (2 * C)) =
              (nStarOpt K Δ T / (T : ℝ)) * ((1 - ε) * ε / (2 * C)) := by
            field_simp [hn_pos.ne', hT_pos.ne']
          rw [hrew2]
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hn_pos.le hT_pos.le)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hhalf : ε * (2 * C) ≤ ((1 - ε) * ε) * (4 * C) := by
            have : (1 : ℝ) ≤ 2 * (1 - ε) := by linarith
            calc ε * (2 * C) = (ε * C) * 2 := by ring
              _ ≤ (ε * C) * (4 * (1 - ε)) :=
                  mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hε₀.le hC_pos.le)
              _ = ((1 - ε) * ε) * (4 * C) := by ring
          exact hhalf
      _ ≤ ((u / r - u) * (u / r + v + (u + v))) / ((u + v) ^ 2 * (u / r + v) ^ 2) :=
          div_le_div₀ (mul_nonneg (sub_nonneg.mpr (le_div_self hu_pos.le hr_pos hr_le1))
            (by positivity)) hnum_ge (by positivity) hden_le
  have hsum_ge :
      (S.card : ℝ) * ((nStarOpt K Δ T / (T : ℝ)) * (ε / (4 * C))) ≤
        ∑ a ∈ S, (g a - f a) := by
    calc (S.card : ℝ) * ((nStarOpt K Δ T / (T : ℝ)) * (ε / (4 * C)))
        = ∑ _a ∈ S, ((nStarOpt K Δ T / (T : ℝ)) * (ε / (4 * C))) := by simp
      _ ≤ ∑ a ∈ S, (g a - f a) := Finset.sum_le_sum hterm_diff
  have hn_div_T := inv_K_le_nStarOpt_div_T hK hT hΔ₀
  have hprod_ge :
      (((S.card : ℝ) / (K : ℝ)) * (ε / (4 * C))) ≤
        (S.card : ℝ) * ((nStarOpt K Δ T / (T : ℝ)) * (ε / (4 * C))) := by
    have : (((S.card : ℝ) / (K : ℝ)) * (ε / (4 * C))) =
        (S.card : ℝ) * ((1 / (K : ℝ)) * (ε / (4 * C))) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hn_div_T (by positivity)) (Nat.cast_nonneg _)
  have hconst_eq :
      4 * (1 + 2 * B₀) ^ 2 * (1 + B₀) ^ 2 = 4 * C := by dsimp only [C]; ring
  rw [hconst_eq]
  linarith

/-- If `charEq K Δ T y` is within `δ₀ * ε / (6 * (1 + 2 * B₀)^2 * (1 + B₀)^2)` of `1`, where
`δ₀ ≤ |(nearOptimalArms K Δ T B₀)| / K` and `0 < ε ≤ 1 / 2`, then `|y / nStarOpt K Δ T - 1| < ε`. -/
theorem ratio_sub_one_le_of_charEq_close {K T : ℕ} (hK : 0 < K) (hT : 2 ≤ T)
    {Δ : Fin K → ℝ} (hΔ₀ : Δ ⟨0, hK⟩ = 0) {B₀ δ₀ ε y : ℝ} (hB₀ : 0 ≤ B₀)
    (hδ₀_le : δ₀ ≤ ((nearOptimalArms K Δ T B₀).card : ℝ) / (K : ℝ))
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2) (hy_pos : 0 < y)
    (hclose : |charEq K Δ T y - 1| < δ₀ * (ε / (6 * (1 + 2 * B₀) ^ 2 * (1 + B₀) ^ 2))) :
    |y / nStarOpt K Δ T - 1| < ε := by
  have hn_pos : 0 < nStarOpt K Δ T := nStarOpt_pos hK hT hΔ₀
  have hmono := charEq_strictMonoOn hK hT hΔ₀
  have hupper_char :
      1 + δ₀ * (ε / (6 * (1 + 2 * B₀) ^ 2 * (1 + B₀) ^ 2)) ≤
        charEq K Δ T (nStarOpt K Δ T * (1 + ε)) := by
    have h1 := charEq_nStarOpt_mul_one_add_ge hK hT hΔ₀ hB₀ hε₀ hε₁
    have h2 : δ₀ * (ε / (6 * (1 + 2 * B₀) ^ 2 * (1 + B₀) ^ 2)) ≤
        (((nearOptimalArms K Δ T B₀).card : ℝ) / (K : ℝ)) *
          (ε / (6 * (1 + 2 * B₀) ^ 2 * (1 + B₀) ^ 2)) :=
      mul_le_mul_of_nonneg_right hδ₀_le (by positivity)
    linarith
  have hlower_char :
      charEq K Δ T (nStarOpt K Δ T * (1 - ε)) ≤
        1 - δ₀ * (ε / (6 * (1 + 2 * B₀) ^ 2 * (1 + B₀) ^ 2)) := by
    have h1 := charEq_nStarOpt_mul_one_sub_le hK hT hΔ₀ hB₀ hε₀ hε₁
    have h2 : δ₀ * (ε / (6 * (1 + 2 * B₀) ^ 2 * (1 + B₀) ^ 2)) ≤
        (((nearOptimalArms K Δ T B₀).card : ℝ) / (K : ℝ)) *
          (ε / (6 * (1 + 2 * B₀) ^ 2 * (1 + B₀) ^ 2)) :=
      mul_le_mul_of_nonneg_right hδ₀_le (by positivity)
    have h46 :
        (((nearOptimalArms K Δ T B₀).card : ℝ) / (K : ℝ)) *
            (ε / (6 * (1 + 2 * B₀) ^ 2 * (1 + B₀) ^ 2)) ≤
          (((nearOptimalArms K Δ T B₀).card : ℝ) / (K : ℝ)) *
            (ε / (4 * (1 + 2 * B₀) ^ 2 * (1 + B₀) ^ 2)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact div_le_div_of_nonneg_left hε₀.le (by positivity) (by nlinarith)
    linarith
  have hy_lt : y < nStarOpt K Δ T * (1 + ε) := by
    by_contra hge
    push Not at hge
    have hch_ge : charEq K Δ T (nStarOpt K Δ T * (1 + ε)) ≤ charEq K Δ T y := by
      rcases hge.lt_or_eq with hgt | rfl
      · exact (hmono (mul_pos hn_pos (by linarith)) hy_pos hgt).le
      · exact le_rfl
    linarith [(abs_lt.mp hclose).2]
  have hy_gt : nStarOpt K Δ T * (1 - ε) < y := by
    by_contra hle
    push Not at hle
    have hch_le : charEq K Δ T y ≤ charEq K Δ T (nStarOpt K Δ T * (1 - ε)) := by
      rcases hle.lt_or_eq with hlt | rfl
      · exact (hmono hy_pos (mul_pos hn_pos (by linarith)) hlt).le
      · exact le_rfl
    linarith [(abs_lt.mp hclose).1]
  rw [abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, neg_add_eq_sub, lt_div_iff₀ hn_pos]
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hn_pos]
    linarith

/-- Transfer of optimal-arm pull count stability (`|n_{0, T} / n^\star - 1| ≤ η`) and sandwich
bounds to every arm `a : Fin K` (Section 5.1.6). -/
theorem armTargetPulls_ratio_sub_one_le {K T : ℕ} (hK : 0 < K) (hT : 2 ≤ T)
    {Δ : Fin K → ℝ} (hΔ₀ : Δ ⟨0, hK⟩ = 0) (a : Fin K) {n0 na lo hi η : ℝ}
    (hn0_pos : 0 < n0) (hη_nonneg : 0 ≤ η) (hη_le : η ≤ 1 / 2)
    (hn0_close : |n0 / nStarOpt K Δ T - 1| ≤ η)
    (hlo_ge : 1 - η ≤ lo) (hhi_le : hi ≤ 1 + η)
    (hsand_lo : lo ≤ na * (1 / Real.sqrt n0 + Real.sqrt ((Δ a) ^ 2 / (2 * Real.log T))) ^ 2)
    (hsand_hi : na * (1 / Real.sqrt n0 + Real.sqrt ((Δ a) ^ 2 / (2 * Real.log T))) ^ 2 ≤ hi) :
    |na / armTargetPulls K Δ T a - 1| ≤ 32 * η := by
  have hn_pos : 0 < nStarOpt K Δ T := nStarOpt_pos hK hT hΔ₀
  have hlog_pos : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  let d := Real.sqrt ((Δ a) ^ 2 / (2 * Real.log T))
  have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
  have hratio_bounds : 1 / 2 ≤ n0 / nStarOpt K Δ T ∧ n0 / nStarOpt K Δ T ≤ 3 / 2 := by
    have := abs_le.mp hn0_close
    constructor <;> linarith
  have hinv_ratio : |nStarOpt K Δ T / n0 - 1| ≤ 2 * η := by
    have hid : nStarOpt K Δ T / n0 - 1 = -(n0 / nStarOpt K Δ T - 1) / (n0 / nStarOpt K Δ T) := by
      field_simp [hn0_pos.ne', hn_pos.ne']
      ring
    rw [hid, abs_div, abs_neg, abs_of_pos (div_pos hn0_pos hn_pos),
      div_le_iff₀ (div_pos hn0_pos hn_pos)]
    nlinarith [abs_nonneg (n0 / nStarOpt K Δ T - 1)]
  let r := Real.sqrt (nStarOpt K Δ T / n0)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hn_pos hn0_pos)
  have hr_ge_half : 1 / 2 ≤ r := by
    rw [Real.le_sqrt (by norm_num) (div_nonneg hn_pos.le hn0_pos.le), le_div_iff₀ hn0_pos]
    have h2 := hratio_bounds.2
    rw [div_le_iff₀ hn_pos] at h2
    nlinarith
  have hr_diff : |r - 1| ≤ 2 * η := by
    have hid : r - 1 = (nStarOpt K Δ T / n0 - 1) / (r + 1) := by
      have hr2 : r ^ 2 = nStarOpt K Δ T / n0 := Real.sq_sqrt (div_nonneg hn_pos.le hn0_pos.le)
      have hfac : r ^ 2 - 1 = (r - 1) * (r + 1) := by ring
      rw [eq_div_iff (by linarith : r + 1 ≠ 0), ← hfac, hr2]
    rw [hid, abs_div, abs_of_pos (by linarith : 0 < r + 1), div_le_iff₀ (by linarith)]
    nlinarith [abs_nonneg (nStarOpt K Δ T / n0 - 1)]
  let q := (1 / Real.sqrt (nStarOpt K Δ T) + d) / (1 / Real.sqrt n0 + d)
  have hq_pos : 0 < q := by
    dsimp only [q]
    positivity
  have hq_id : q - 1 = (1 - r) / (r + Real.sqrt (nStarOpt K Δ T) * d) := by
    dsimp only [q, r]
    rw [Real.sqrt_div hn_pos.le]
    field_simp [(Real.sqrt_pos.mpr hn_pos).ne', (Real.sqrt_pos.mpr hn0_pos).ne',
      (by positivity : Real.sqrt (nStarOpt K Δ T) / Real.sqrt n0 +
        Real.sqrt (nStarOpt K Δ T) * d ≠ 0),
      (by positivity : 1 / Real.sqrt n0 + d ≠ 0)]
    ring
  have hq_diff : |q - 1| ≤ 4 * η := by
    rw [hq_id, abs_div, abs_sub_comm]
    have hden_ge : 1 / 2 ≤ |r + Real.sqrt (nStarOpt K Δ T) * d| := by
      have : 0 ≤ Real.sqrt (nStarOpt K Δ T) * d := mul_nonneg (Real.sqrt_nonneg _) hd_nn
      rw [abs_of_pos (by linarith)]
      linarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith [abs_nonneg (r - 1)]
  have hq_sq_diff : |q ^ 2 - 1| ≤ 16 * η := by
    have hq_le3 : q ≤ 3 := by
      have := (abs_le.mp hq_diff).2
      linarith
    have hid : q ^ 2 - 1 = (q - 1) * (q + 1) := by ring
    rw [hid, abs_mul, abs_of_pos (by linarith : 0 < q + 1)]
    calc |q - 1| * (q + 1) ≤ (4 * η) * 4 :=
          mul_le_mul hq_diff (by linarith) (by linarith) (by positivity)
      _ = 16 * η := by ring
  have hna_ratio_eq :
      na / armTargetPulls K Δ T a =
        (na * (1 / Real.sqrt n0 + d) ^ 2) * q ^ 2 := by
    rw [armTargetPulls_def]
    dsimp only [q, d]
    have hden_ne : (1 / Real.sqrt n0 + Real.sqrt ((Δ a) ^ 2 / (2 * Real.log T))) ^ 2 ≠ 0 := by
      positivity
    field_simp [hden_ne]
  rw [hna_ratio_eq, abs_le]
  let x := na * (1 / Real.sqrt n0 + d) ^ 2
  let y := q ^ 2
  have hq_sq_bounds : -(16 * η) ≤ y - 1 ∧ y - 1 ≤ 16 * η := abs_le.mp hq_sq_diff
  have hy_nn : 0 ≤ y := sq_nonneg q
  have hx_lo : 1 - η ≤ x := hlo_ge.trans hsand_lo
  have hx_hi : x ≤ 1 + η := hsand_hi.trans hhi_le
  constructor
  · have h1 : (1 - η) * (1 - 16 * η) ≤ x * y := by
      by_cases h16 : 1 - 16 * η ≤ 0
      · nlinarith
      · push Not at h16
        exact mul_le_mul hx_lo (by linarith) h16.le (by linarith)
    nlinarith [sq_nonneg η]
  · have h2 : x * y ≤ (1 + η) * (1 + 16 * η) :=
      mul_le_mul hx_hi (by linarith) hy_nn (by linarith)
    nlinarith [sq_nonneg η]

/-- Whenever `T / K(T) → ∞` and `Δ_{a(T)}(T) / √(2 log T) → 0`, the asymptotic target pull count
`armTargetPulls (K T) (Δ T) T (a T) → ∞` as `T → ∞`. -/
theorem tendsto_armTargetPulls_atTop {K : ℕ → ℕ} (hK : ∀ T, 0 < K T)
    {Δ : (T : ℕ) → Fin (K T) → ℝ} (hΔ₀ : ∀ T, Δ T ⟨0, hK T⟩ = 0)
    (hTK : Tendsto (fun T : ℕ ↦ (T : ℝ) / (K T : ℝ)) atTop atTop)
    {a : (T : ℕ) → Fin (K T)}
    (hgap : Tendsto (fun T : ℕ ↦ Δ T (a T) / Real.sqrt (2 * Real.log T)) atTop (𝓝 0)) :
    Tendsto (fun T : ℕ ↦ armTargetPulls (K T) (Δ T) T (a T)) atTop atTop := by
  have hn_lim : Tendsto (fun T : ℕ ↦ nStarOpt (K T) (Δ T) T) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hTK
    filter_upwards [eventually_ge_atTop 2] with T hT
    have hK_pos : (0 : ℝ) < (K T : ℝ) := Nat.cast_pos.mpr (hK T)
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    have h := inv_K_le_nStarOpt_div_T (hK T) hT (hΔ₀ T)
    rw [div_le_div_iff₀ hK_pos hT_pos] at h
    rw [div_le_iff₀ hK_pos]
    nlinarith
  have hsqrt_lim : Tendsto (fun T : ℕ ↦ Real.sqrt (nStarOpt (K T) (Δ T) T)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hn_lim).congr
      fun T ↦ (Real.sqrt_eq_rpow _).symm
  have hinv_sqrt : Tendsto (fun T : ℕ ↦ 1 / Real.sqrt (nStarOpt (K T) (Δ T) T)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hsqrt_lim).congr fun T ↦ (one_div _).symm
  have hgap_sqrt :
      Tendsto (fun T : ℕ ↦ Real.sqrt ((Δ T (a T)) ^ 2 / (2 * Real.log T))) atTop (𝓝 0) := by
    have habs : Tendsto (fun T : ℕ ↦ |Δ T (a T) / Real.sqrt (2 * Real.log T)|) atTop (𝓝 0) := by
      simpa only [abs_zero] using hgap.abs
    refine habs.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with T hT
    have hlog_pos : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
    have h2log_pos : 0 < 2 * Real.log T := by positivity
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_div,
      abs_of_pos (Real.sqrt_pos.mpr h2log_pos)]
  let d : ℕ → ℝ := fun T ↦
    1 / Real.sqrt (nStarOpt (K T) (Δ T) T) + Real.sqrt ((Δ T (a T)) ^ 2 / (2 * Real.log T))
  have hd_lim : Tendsto d atTop (𝓝 0) := by
    simpa only [add_zero] using hinv_sqrt.add hgap_sqrt
  have hd_sq_pos : Tendsto (fun T : ℕ ↦ (d T) ^ 2) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using hd_lim.pow 2, ?_⟩
    filter_upwards [eventually_ge_atTop 2] with T hT
    simp only [Set.mem_Ioi]
    have hn_pos : 0 < nStarOpt (K T) (Δ T) T := nStarOpt_pos (hK T) hT (hΔ₀ T)
    have hd_pos : 0 < d T := by
      dsimp only [d]
      linarith [one_div_pos.mpr (Real.sqrt_pos.mpr hn_pos),
        Real.sqrt_nonneg ((Δ T (a T)) ^ 2 / (2 * Real.log T))]
    exact sq_pos_of_pos hd_pos
  exact (tendsto_inv_nhdsGT_zero.comp hd_sq_pos).congr fun T ↦ by
    simp [armTargetPulls_def, d, one_div]

end CharacteristicRootStability

end Papers.arxiv_2408_04595

end
