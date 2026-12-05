module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Yong, "Weighted Orlicz-Poincaré
   inequalities in product spaces", arXiv:2409.19102v2, https://arxiv.org/abs/2409.19102v2, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129680. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19102.ProductPoincare

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2409.19102`

This module constructs concrete, non-degenerate counterexamples on canonical `MeasureTheory`
carriers demonstrating four statement discrepancies in Lucas Yong, *"Weighted Orlicz-Poincaré
inequalities in product spaces"* (`arXiv:2409.19102`, `main.tex`),
together with references to the sharp repairs formalized in `Constants.lean` and
`ProductPoincare.lean`:

1. `Papers.«arxiv-2409.19102».printed_secondTermFactor_unsound` (Theorem 1, `main.tex:100`, and
   Eq. (1), `main.tex:123`): the printed second-term prefactor divides by `ν₁(I)^{s₁}` rather
   than `ν₁(I)^{1/s₁}` (the exponent produced by Hölder's inequality at `main.tex:397`).
2. `Papers.«arxiv-2409.19102».remark1_comparison_unsound_without_submultiplicativity` (Remark 1,
   `main.tex:82-84`): Remark 1 asserts `K_{p₁,Φ}(μ₁, ν₁, w₁) ≥ \widetilde{K}_{p₁,Φ}(μ₁, ν₁, w₁)`
   for any Young function without repeating the submultiplicativity hypothesis on `Φ`. For the
   invertible (non-submultiplicative) exponential Young function `MeasureTheory.expYoung`
   (`t ↦ exp t - 1`) on `I = [0, 1]` with `p = 2`, `ν = Leb`, `w = 1`, and `μ = e^{-20} · Leb`, we
   have `0 < K_{2,Φ}(μ, ν, w) < \widetilde{K}_{2,Φ}(μ, ν, w) < ∞`.
3. `Papers.«arxiv-2409.19102».bestConst2_at_one_lt_poincareConstOne` and
   `Papers.«arxiv-2409.19102».bestConst1_at_one_lt_poincareConstOne` (Theorem 1, `main.tex:105`):
   Theorem 1 asserts equality `Cᵢ = K_{1,Φ}(μᵢ, νᵢ, wᵢ)` for the optimal constants when `pᵢ = 1`.
   On `[0, 1] × [0, 1]` with `Φ(t) = t²`, sharp constant-1 generalized Minkowski gives
   `bestConst₂ ≤ (1/2) K_{1,Φ} < K_{1,Φ}` even for unit weights, and perturbing `w₁` on a null set
   gives `bestConst₁ ≤ 1 < 50 ≤ K_{1,Φ}`.
4. `Papers.«arxiv-2409.19102».two_dim_necessity_pointwise_constOne_unsound` (Theorem 2,
   `main.tex:30-42, 127`): defining `K_{1,Φ} = \widetilde{K}_{1,Φ}` via a pointwise supremum over
   `x ∈ (a, b)` makes `\widetilde{K}_{1,Φ} = ∞` whenever a measurable weight `w₁` vanishes at a
   single interior point, even though the 2D Poincaré inequality holds with finite constants and
   the essential-supremum constant `poincareConstOneEss` is finite.

## Source correspondence

* Theorem 1 (`main.tex:100`) and Eq. (1) (`main.tex:123`):
  `Papers.«arxiv-2409.19102».printed_secondTermFactor_unsound`.
* Remark 1 (`main.tex:82-84`):
  `Papers.«arxiv-2409.19102».remark1_comparison_unsound_without_submultiplicativity`.
* Theorem 1 (`main.tex:105`):
  `Papers.«arxiv-2409.19102».bestConst2_at_one_lt_poincareConstOne`,
  `Papers.«arxiv-2409.19102».bestConst1_at_one_lt_poincareConstOne`.
* Theorem 2 (`main.tex:30-42, 127`):
  `Papers.«arxiv-2409.19102».two_dim_necessity_pointwise_constOne_unsound`.
-/

public noncomputable section

namespace Papers.arxiv_2409_19102

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

section PrintedExponentCounterexample

private lemma volume_Icc_zero_one : volume (Icc (0 : ℝ) 1) = 1 := by
  rw [Real.volume_Icc]; norm_num

private lemma volume_Ioo_zero_one : volume (Ioo (0 : ℝ) 1) = 1 := by
  rw [Real.volume_Ioo]; norm_num

private lemma poincareConst_powerYoung_two_le_two :
    poincareConst (powerYoung 2) volume volume (fun _ ↦ (1 : ℝ≥0∞)) 2 0 1 ≤ 2 := by
  rw [poincareConst_of_one_lt (by norm_num : (1 : ℝ) < 2)]
  have hL : poincareLeftConst (powerYoung 2) volume volume (fun _ ↦ 1) 2 0 1 ≤ 1 := by
    rw [poincareLeftConst_def, volume_Icc_zero_one, inv_one, one_mul]
    refine iSup₂_le fun x hx ↦ ?_
    have hq : (2 : ℝ) / (2 - 1) = 2 := by norm_num
    rw [hq, youngInvENN_powerYoung (by norm_num : (1 : ℝ) ≤ 2), ENNReal.inv_rpow, inv_inv,
      ← ENNReal.rpow_mul]
    have hμx : volume (Icc x 1) ≤ 1 := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_le_one.2 (by linarith [hx.1])
    have h1' : (volume (Icc x 1) ^ ((1 / 2 : ℝ) * (1 / 2))) ^ (2 : ℝ) ≤ 1 := by
      rw [← ENNReal.rpow_mul]
      exact ENNReal.rpow_le_one hμx (by norm_num)
    have h2 : (∫⁻ t in Ioo 0 x, volume (Icc 0 t) ^ (2 : ℝ) * (1 : ℝ≥0∞) ^ (1 - (2 : ℝ))) ^
        (1 / 2 : ℝ) ≤ 1 := by
      have hint : ∫⁻ t in Ioo 0 x, volume (Icc 0 t) ^ (2 : ℝ) * (1 : ℝ≥0∞) ^ (1 - (2 : ℝ)) ≤ 1 := by
        calc ∫⁻ t in Ioo 0 x, volume (Icc 0 t) ^ (2 : ℝ) * (1 : ℝ≥0∞) ^ (1 - (2 : ℝ))
            ≤ ∫⁻ _ in Ioo 0 x, (1 : ℝ≥0∞) := by
              refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
              simp only [ENNReal.one_rpow, mul_one]
              have hνt : volume (Icc 0 t) ≤ 1 := by
                rw [Real.volume_Icc]; exact ENNReal.ofReal_le_one.2 (by linarith [ht.2, hx.2])
              exact ENNReal.rpow_le_one hνt (by norm_num)
          _ = volume (Ioo 0 x) := by simp
          _ ≤ 1 := by
              rw [Real.volume_Ioo]
              exact ENNReal.ofReal_le_one.2 (by linarith [hx.1, hx.2])
      exact ENNReal.rpow_le_one hint (by norm_num)
    simpa only [ENNReal.rpow_two, one_mul] using mul_le_mul' h1' h2
  have hR : poincareRightConst (powerYoung 2) volume volume (fun _ ↦ 1) 2 0 1 ≤ 1 := by
    rw [poincareRightConst_def, volume_Icc_zero_one, inv_one, one_mul]
    refine iSup₂_le fun x hx ↦ ?_
    have hq : (2 : ℝ) / (2 - 1) = 2 := by norm_num
    rw [hq, youngInvENN_powerYoung (by norm_num : (1 : ℝ) ≤ 2), ENNReal.inv_rpow, inv_inv,
      ← ENNReal.rpow_mul]
    have hμx : volume (Icc 0 x) ≤ 1 := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_le_one.2 (by linarith [hx.2])
    have h1' : (volume (Icc 0 x) ^ ((1 / 2 : ℝ) * (1 / 2))) ^ (2 : ℝ) ≤ 1 := by
      rw [← ENNReal.rpow_mul]
      exact ENNReal.rpow_le_one hμx (by norm_num)
    have h2 : (∫⁻ t in Ioo x 1, volume (Icc t 1) ^ (2 : ℝ) * (1 : ℝ≥0∞) ^ (1 - (2 : ℝ))) ^
        (1 / 2 : ℝ) ≤ 1 := by
      have hint : ∫⁻ t in Ioo x 1, volume (Icc t 1) ^ (2 : ℝ) * (1 : ℝ≥0∞) ^ (1 - (2 : ℝ)) ≤ 1 := by
        calc ∫⁻ t in Ioo x 1, volume (Icc t 1) ^ (2 : ℝ) * (1 : ℝ≥0∞) ^ (1 - (2 : ℝ))
            ≤ ∫⁻ _ in Ioo x 1, (1 : ℝ≥0∞) := by
              refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
              simp only [ENNReal.one_rpow, mul_one]
              have hνt : volume (Icc t 1) ≤ 1 := by
                rw [Real.volume_Icc]; exact ENNReal.ofReal_le_one.2 (by linarith [hx.1, ht.1])
              exact ENNReal.rpow_le_one hνt (by norm_num)
          _ = volume (Ioo x 1) := by simp
          _ ≤ 1 := by
              rw [Real.volume_Ioo]
              exact ENNReal.ofReal_le_one.2 (by linarith [hx.1, hx.2])
      exact ENNReal.rpow_le_one hint (by norm_num)
    simpa only [ENNReal.rpow_two, one_mul] using mul_le_mul' h1' h2
  exact (add_le_add hL hR).trans_eq one_add_one_eq_two

/-- **Counterexample to the printed second-term factor `ν₁(I)^{s₁}` in Theorem 1 (`main.tex:100`)**:
on `I × J = [0, 1] × [0, 1]` with `Φ = powerYoung 2`, `p₁ = p₂ = s₁ = 2`, `μ₁ = μ₂ = ν₂ = Leb`,
`ν₁ = 20 · Leb`, `w₁ = w₂ = 1`, and the `1`-Lipschitz function `f(x₁, x₂) = x₂`, for **every**
`C₁ : ℝ≥0∞` and **every** `C₂ ≤ twoDimSufficiencyConst Φ μ₂ ν₂ w₂ 2 0 1`, the printed upper bound
using `twoDimSecondTermFactorPrinted` is strictly less than
`‖f - rectAverage ν₁ ν₂ 0 1 0 1 f‖_{L^Φ_{μ₁ × μ₂}(I × J)}`. -/
theorem printed_secondTermFactor_unsound :
    let Φ : ℝ≥0 → ℝ≥0∞ := powerYoung 2
    let μ₁ : Measure ℝ := volume
    let μ₂ : Measure ℝ := volume
    let ν₁ : Measure ℝ := (20 : ℝ≥0∞) • volume
    let ν₂ : Measure ℝ := volume
    let w₁ : ℝ → ℝ≥0∞ := fun _ ↦ 1
    let w₂ : ℝ → ℝ≥0∞ := fun _ ↦ 1
    let f : ℝ × ℝ → ℝ := fun p ↦ p.2
    IsInvertibleYoung Φ ∧ IsSubmultiplicativeYoung Φ ∧ LipschitzWith 1 f ∧
      ∀ (C₁ C₂ : ℝ≥0∞), C₂ ≤ twoDimSufficiencyConst Φ μ₂ ν₂ w₂ 2 0 1 →
        C₁ * eMixedOrliczNorm (powerYoung 2) Φ (partialDerivX1 f)
            ((volume.restrict (Ioo 0 1)).withDensity w₁) (μ₂.restrict (Icc 0 1)) +
          twoDimSecondTermFactorPrinted Φ μ₁ ν₁ 2 0 1 * C₂ *
            eMixedOrliczNormSwap (powerYoung 2) (powerYoung 2) (partialDerivX2 f)
              (ν₁.restrict (Icc 0 1)) ((volume.restrict (Ioo 0 1)).withDensity w₂) <
          eLuxemburgNorm Φ (fun p : ℝ × ℝ ↦ f p - rectAverage ν₁ ν₂ 0 1 0 1 f)
            ((μ₁.restrict (Icc 0 1)).prod (μ₂.restrict (Icc 0 1))) := by
  intro Φ μ₁ μ₂ ν₁ ν₂ w₁ w₂ f
  have hΦ : IsInvertibleYoung Φ := isInvertibleYoung_powerYoung (by norm_num)
  have hsub : IsSubmultiplicativeYoung Φ := isSubmultiplicativeYoung_powerYoung (by norm_num)
  have hflip : LipschitzWith 1 f := LipschitzWith.prod_snd
  refine ⟨hΦ, hsub, hflip, fun C₁ C₂ hC₂ ↦ ?_⟩
  have hν₁_box : ν₁ (Icc 0 1) = 20 := by
    simp [ν₁]
  have havg : rectAverage ν₁ ν₂ 0 1 0 1 f = 1 / 2 := by
    have h1 := rectAverage_snd_only (ν₁ := ν₁) (ν₂ := ν₂) (a := 0) (b := 1) (c := 0) (d := 1)
      (by simp [hν₁_box]) (by simp [hν₁_box]) (by simp [ν₂])
      (g := fun y₂ : ℝ ↦ y₂) (continuous_id.integrableOn_Icc)
    have hint : ∫ y₂ in Icc (0 : ℝ) 1, y₂ ∂volume = 1 / 2 := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        integral_id]
      norm_num
    rw [h1]
    simp [ν₂, hint]
  have hdx1 : partialDerivX1 f = 0 := funext fun p ↦ partialDerivX1_snd_only id p
  have hdx2 : partialDerivX2 f = fun _ ↦ 1 := funext fun p ↦ by
    simp [f, partialDerivX2_apply]
  have hnorm2 : eMixedOrliczNormSwap (powerYoung 2) (powerYoung 2) (partialDerivX2 f)
      (ν₁.restrict (Icc 0 1)) ((volume.restrict (Ioo 0 1)).withDensity w₂) =
      ENNReal.ofReal (20 ^ (1 / 2 : ℝ)) := by
    rw [hdx2, repeated_norm_swap_lp_eq (by norm_num) (by norm_num) aestronglyMeasurable_const,
      lintegral_const, Measure.restrict_apply_univ, hν₁_box]
    have hwd : (volume.restrict (Ioo (0 : ℝ) 1)).withDensity w₂ = volume.restrict (Ioo 0 1) := by
      simp [w₂]
    rw [hwd, eLpNorm_const' (c := (1 : ℝ)) (p := ENNReal.ofReal 2)
        (ENNReal.ofReal_pos.2 (by norm_num)).ne' ENNReal.ofReal_ne_top,
      Measure.restrict_apply_univ, volume_Ioo_zero_one]
    simp only [eNorm_one, one_mul, ENNReal.one_rpow, mul_one, ENNReal.toReal_ofReal (by norm_num :
      (0 : ℝ) ≤ 2), one_div, ← ENNReal.ofReal_ofNat 20,
      ← ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 20) (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  have hpref : twoDimSecondTermFactorPrinted Φ μ₁ ν₁ 2 0 1 = ENNReal.ofReal (1 / 200) := by
    rw [twoDimSecondTermFactorPrinted_def]
    dsimp only [Φ]
    rw [volume_Icc_zero_one, inv_one, youngInvENN_powerYoung (by norm_num),
      ENNReal.one_rpow, inv_one, mul_one, hν₁_box,
      show (20 : ℝ≥0∞) ^ (2 : ℝ) = ENNReal.ofReal 400 by
        rw [← ENNReal.ofReal_ofNat 20, ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num)]
        norm_num,
      div_eq_mul_inv, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hC₂_bound : twoDimSufficiencyConst Φ μ₂ ν₂ w₂ 2 0 1 ≤
      ENNReal.ofReal (4 * 2 ^ (1 / 2 : ℝ)) := by
    rw [twoDimSufficiencyConst_of_one_lt (by norm_num : (1 : ℝ) < 2)]
    have hC0 : poincareC0 Φ = ENNReal.ofReal (2 * 2 ^ (1 / 2 : ℝ)) := by
      rw [poincareC0_powerYoung (by norm_num), show (1 / 2 : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ from one_div 2,
        ENNReal.inv_rpow, inv_inv, ← ENNReal.ofReal_ofNat 2,
        ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← ENNReal.ofReal_mul (by norm_num)]
    calc poincareC0 Φ * poincareConst Φ μ₂ ν₂ w₂ 2 0 1
        ≤ ENNReal.ofReal (2 * 2 ^ (1 / 2 : ℝ)) * 2 := by
          rw [hC0]
          exact mul_le_mul_of_nonneg_left poincareConst_powerYoung_two_le_two zero_le
      _ = ENNReal.ofReal (4 * 2 ^ (1 / 2 : ℝ)) := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hlhs_val : eLuxemburgNorm Φ (fun p : ℝ × ℝ ↦ f p - rectAverage ν₁ ν₂ 0 1 0 1 f)
      ((μ₁.restrict (Icc 0 1)).prod (μ₂.restrict (Icc 0 1))) =
      ENNReal.ofReal ((1 / 12 : ℝ) ^ (1 / 2 : ℝ)) := by
    rw [havg]
    have hprod := box_eLuxemburgNorm_snd_only_powerYoung (μ₁ := μ₁) (μ₂ := μ₂)
      (a := 0) (b := 1) (c := 0) (d := 1) (by norm_num : (1 : ℝ) ≤ 2)
      (g := fun y₂ : ℝ ↦ y₂ - 1 / 2)
      ((continuous_id.sub continuous_const).aestronglyMeasurable)
    dsimp only [Φ, f, μ₁, μ₂]
    have h2eq : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := ENNReal.ofReal_ofNat 2
    rw [hprod, volume_Icc_zero_one, ENNReal.one_rpow, one_mul, h2eq,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (f := fun y₂ : ℝ ↦ y₂ - 1 / 2) two_ne_zero
        ENNReal.ofNat_ne_top ((continuous_id.sub continuous_const).aestronglyMeasurable),
      ENNReal.toReal_ofNat]
    have hlint : ∫⁻ y₂ in Icc (0 : ℝ) 1, ‖y₂ - 1 / 2‖ₑ ^ (2 : ℝ) ∂volume =
        ENNReal.ofReal (1 / 12) := by
      have hae : ∀ y₂ : ℝ, ‖y₂ - 1 / 2‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((y₂ - 1 / 2) ^ 2) :=
        fun y₂ ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      simp_rw [hae]
      have hint_eq : ∫⁻ y₂ in Icc (0 : ℝ) 1, ENNReal.ofReal ((y₂ - 1 / 2) ^ 2) =
          ENNReal.ofReal (∫ y₂ in Icc (0 : ℝ) 1, (y₂ - 1 / 2) ^ 2) :=
        (ofReal_integral_eq_lintegral_ofReal
          (((continuous_id.sub continuous_const).pow 2).integrableOn_Icc)
          (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
      rw [hint_eq, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one]
      have hpoly : ∀ y₂ : ℝ, (y₂ - 1 / 2) ^ 2 = y₂ ^ 2 - y₂ + 1 / 4 := fun y₂ ↦ by ring
      simp_rw [hpoly]
      have hint_val : ∫ x in (0 : ℝ)..1, (x ^ 2 - x + 1 / 4) = 1 / 12 := by
        rw [intervalIntegral.integral_add
            (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _),
          intervalIntegral.integral_sub
            (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _),
          integral_pow, integral_id, intervalIntegral.integral_const]
        norm_num
      rw [hint_val]
    rw [hlint, ← ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num)]
  rw [hdx1, eMixedOrliczNorm_zero (isYoungFunction_powerYoung (by norm_num)).map_zero
    hΦ.isYoungFunction.map_zero, mul_zero, zero_add, hpref, hnorm2, hlhs_val]
  calc ENNReal.ofReal (1 / 200) * C₂ * ENNReal.ofReal (20 ^ (1 / 2 : ℝ))
      ≤ ENNReal.ofReal (1 / 200) * ENNReal.ofReal (4 * 2 ^ (1 / 2 : ℝ)) *
          ENNReal.ofReal (20 ^ (1 / 2 : ℝ)) := by
        gcongr
        exact hC₂.trans hC₂_bound
    _ = ENNReal.ofReal ((1 / 200) * (4 * 2 ^ (1 / 2 : ℝ)) * (20 ^ (1 / 2 : ℝ))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    _ < ENNReal.ofReal ((1 / 12 : ℝ) ^ (1 / 2 : ℝ)) := by
        rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
        have hsq : ((1 / 200 : ℝ) * (4 * 2 ^ (1 / 2 : ℝ)) * (20 ^ (1 / 2 : ℝ))) ^ 2 <
            ((1 / 12 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
          have h2 : (2 ^ (1 / 2 : ℝ)) ^ 2 = (2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          have h20 : (20 ^ (1 / 2 : ℝ)) ^ 2 = (20 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          have h12 : ((1 / 12 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (1 / 12 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          calc ((1 / 200 : ℝ) * (4 * 2 ^ (1 / 2 : ℝ)) * (20 ^ (1 / 2 : ℝ))) ^ 2
              = (1 / 200 : ℝ) ^ 2 * 16 * (2 ^ (1 / 2 : ℝ)) ^ 2 * (20 ^ (1 / 2 : ℝ)) ^ 2 := by
                ring
            _ = (1 / 200 : ℝ) ^ 2 * 16 * 2 * 20 := by rw [h2, h20]
            _ < 1 / 12 := by norm_num
            _ = ((1 / 12 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := h12.symm
        nlinarith [show 0 ≤ (1 / 200 : ℝ) * (4 * 2 ^ (1 / 2 : ℝ)) * (20 ^ (1 / 2 : ℝ)) by
          positivity, show 0 ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ) by positivity]

end PrintedExponentCounterexample

section Remark1Counterexample

private lemma youngInvENN_expYoung_ofReal {y : ℝ} (hy : 0 ≤ y) :
    youngInvENN expYoung (ENNReal.ofReal y) = ENNReal.ofReal (Real.log (1 + y)) := by
  have hlog_nn : 0 ≤ Real.log (1 + y) := Real.log_nonneg (by linarith)
  have h1 : expYoung (Real.toNNReal (Real.log (1 + y))) = ENNReal.ofReal y := by
    rw [expYoung_apply, Real.coe_toNNReal _ hlog_nn, Real.exp_log (by linarith),
      add_sub_cancel_left]
  rw [← h1, isInvertibleYoung_expYoung.youngInvENN_apply,
    ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hlog_nn]

/-- **Counterexample to Remark 1 (`main.tex:82-84`) without submultiplicativity**:
for the invertible exponential Young function `MeasureTheory.expYoung t = exp t - 1` on
`I = [0, 1]` with `p = 2`, `ν = Leb`, `w = 1`, and `μ = e^{-20} · Leb`, the inequality
`K_{2,Φ}(μ, ν, w) ≥ \widetilde{K}_{2,Φ}(μ, ν, w)` fails strictly:
`0 < poincareConst expYoung μ ν w 2 0 1 < poincareTildeConst expYoung μ ν w 2 0 1`. -/
theorem remark1_comparison_unsound_without_submultiplicativity :
    let μ : Measure ℝ := ENNReal.ofReal (Real.exp (-20)) • volume
    let ν : Measure ℝ := volume
    let w : ℝ → ℝ≥0∞ := fun _ ↦ 1
    IsInvertibleYoung expYoung ∧
      0 < poincareConst expYoung μ ν w 2 0 1 ∧
      poincareConst expYoung μ ν w 2 0 1 < poincareTildeConst expYoung μ ν w 2 0 1 := by
  intro μ ν w
  refine ⟨isInvertibleYoung_expYoung, ?_, ?_⟩
  · rw [poincareConst_of_one_lt (by norm_num : (1 : ℝ) < 2), pos_iff_ne_zero]
    intro hzero
    have hL0 : poincareLeftConst expYoung μ ν w 2 0 1 = 0 := (add_eq_zero.1 hzero).1
    rw [poincareLeftConst_def, volume_Icc_zero_one, inv_one, one_mul] at hL0
    have hhalf := (le_iSup₂ (f := fun x (_ : x ∈ Ioo (0 : ℝ) 1) ↦
      (youngInvENN expYoung ((μ (Icc x 1)) ^ (1 / 2 : ℝ))⁻¹)⁻¹ ^ 2 *
        (∫⁻ t in Ioo 0 x, ν (Icc 0 t) ^ (2 / (2 - 1)) * w t ^ (1 - 2 / (2 - 1))) ^
          (1 / (2 / (2 - 1)))) (1 / 2 : ℝ) (by norm_num)).trans_eq hL0
    rw [nonpos_iff_eq_zero, mul_eq_zero] at hhalf
    rcases hhalf with h1 | h2
    · rw [pow_eq_zero_iff (by norm_num), ENNReal.inv_eq_zero] at h1
      have hμ_pos : 0 < μ (Icc (1 / 2 : ℝ) 1) := by
        simp only [μ, smul_apply, smul_eq_mul, Real.volume_Icc]
        exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
          (ENNReal.ofReal_pos.2 (by norm_num)).ne'
      have hμ_top : μ (Icc (1 / 2 : ℝ) 1) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp [Real.volume_Icc])
      exact (isInvertibleYoung_expYoung.youngInvENN_lt_top
        (ENNReal.inv_lt_top.2 (ENNReal.rpow_pos hμ_pos hμ_top))).ne h1
    · rw [ENNReal.rpow_eq_zero_iff] at h2
      rcases h2 with ⟨h2, _⟩ | ⟨_, h2neg⟩
      · have h2' : ∫⁻ t in Ioo (0 : ℝ) (1 / 2), ν (Icc 0 t) ^ (2 : ℝ) = 0 := by
          simpa [w, show (2 : ℝ) / (2 - 1) = 2 by norm_num] using h2
        rw [lintegral_eq_zero_iff' (by measurability)] at h2'
        have hae_pos : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) (1 / 2)),
            0 < ν (Icc 0 t) ^ (2 : ℝ) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          exact ENNReal.rpow_pos
            (by simp only [ν, Real.volume_Icc]; exact ENNReal.ofReal_pos.2 (by linarith [ht.1]))
            (by simp [ν, Real.volume_Icc])
        have hae_bot : ∀ᵐ _ ∂volume.restrict (Ioo (0 : ℝ) (1 / 2)), False :=
          h2'.mp (hae_pos.mono fun _ hpos h0 ↦ hpos.ne' h0)
        rw [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ,
          Real.volume_Ioo] at hae_bot
        norm_num at hae_bot
      · norm_num at h2neg
  · rw [poincareConst_of_one_lt (by norm_num : (1 : ℝ) < 2),
      poincareTildeConst_of_one_lt (by norm_num : (1 : ℝ) < 2)]
    have h_factor_le : ∀ m : ℝ≥0∞, 0 < m → m ≤ ENNReal.ofReal (Real.exp (-20)) →
        (youngInvENN expYoung (m ^ (1 / 2 : ℝ))⁻¹)⁻¹ ^ 2 ≤
          ENNReal.ofReal (1 / 2) * (youngInvENN expYoung m⁻¹)⁻¹ := by
      intro m hm0 hm_le
      have hm_top : m ≠ ⊤ := (hm_le.trans_lt ENNReal.ofReal_lt_top).ne
      lift m to ℝ≥0 using hm_top with r hr
      have hr0 : 0 < (r : ℝ) := NNReal.coe_pos.2 (ENNReal.coe_pos.1 hm0)
      have hr_le : (r : ℝ) ≤ Real.exp (-20) := (ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).1
        (by simpa only [ENNReal.ofReal_coe_nnreal] using hm_le)
      let u : ℝ := (r : ℝ) ^ (-(1 / 2 : ℝ))
      have hu_pos : 0 < u := Real.rpow_pos_of_pos hr0 _
      have hu2 : u ^ 2 = (r : ℝ)⁻¹ := by
        dsimp only [u]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le,
          show (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
      have hu_ge : 100 < u := by
        have h1 : Real.exp 10 ≤ u := by
          dsimp only [u]
          calc Real.exp 10 = (Real.exp (-20)) ^ (-(1 / 2 : ℝ)) := by
                rw [← Real.exp_mul]; norm_num
            _ ≤ (r : ℝ) ^ (-(1 / 2 : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos hr0 hr_le (by norm_num)
        have h2 : (100 : ℝ) < Real.exp 10 := by
          have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 10 by norm_num) 5
          simp [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        linarith
      have hminv : (((r : ℝ≥0∞)⁻¹ : ℝ≥0∞)) = ENNReal.ofReal (u ^ 2) := by
        rw [hu2, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_inv_of_pos hr0]
      have hmhinv : (((r : ℝ≥0∞) ^ (1 / 2 : ℝ))⁻¹ : ℝ≥0∞) = ENNReal.ofReal u := by
        dsimp only [u]
        rw [← ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_rpow_of_nonneg hr0.le (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hr0 _), ← Real.rpow_neg hr0.le]
      rw [hminv, hmhinv, youngInvENN_expYoung_ofReal (sq_nonneg u),
        youngInvENN_expYoung_ofReal hu_pos.le,
        ← ENNReal.ofReal_inv_of_pos (Real.log_pos (by linarith)),
        ← ENNReal.ofReal_inv_of_pos (Real.log_pos (by nlinarith)),
        ← ENNReal.ofReal_pow (inv_nonneg.2 (Real.log_nonneg (by linarith))),
        ← ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num)
          (inv_nonneg.2 (Real.log_nonneg (by nlinarith))))]
      have hlog_u : 4 ≤ Real.log (1 + u) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        have hexp_quarter : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
          have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
            linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
          rw [Real.exp_neg] at h1
          have h2 : (Real.exp (1 / 4 : ℝ))⁻¹⁻¹ ≤ (3 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
          rw [inv_inv] at h2
          linarith
        have hexp4 : Real.exp 4 ≤ 100 := by
          calc Real.exp 4 = Real.exp ((16 : ℕ) * (1 / 4 : ℝ)) := by norm_num
            _ = (Real.exp (1 / 4 : ℝ)) ^ 16 := Real.exp_nat_mul (1 / 4) 16
            _ ≤ (4 / 3 : ℝ) ^ 16 := pow_le_pow_left₀ (Real.exp_nonneg _) hexp_quarter 16
            _ ≤ 100 := by norm_num
        linarith
      have hlog_u2 : Real.log (1 + u ^ 2) ≤ 2 * Real.log (1 + u) := by
        calc Real.log (1 + u ^ 2) ≤ Real.log ((1 + u) ^ 2) :=
              Real.log_le_log (by positivity) (by nlinarith)
          _ = 2 * Real.log (1 + u) := by
              rw [Real.log_pow]; ring
      have hlog_pos1 : 0 < Real.log (1 + u) := by linarith
      have hlog_pos2 : 0 < Real.log (1 + u ^ 2) := Real.log_pos (by nlinarith)
      have hprod : 2 * Real.log (1 + u ^ 2) ≤ (Real.log (1 + u)) ^ 2 := by nlinarith
      calc (Real.log (1 + u))⁻¹ ^ 2
          = ((Real.log (1 + u)) ^ 2)⁻¹ := inv_pow _ 2
        _ ≤ (2 * Real.log (1 + u ^ 2))⁻¹ :=
            inv_anti₀ (mul_pos zero_lt_two hlog_pos2) hprod
        _ = 1 / 2 * (Real.log (1 + u ^ 2))⁻¹ := by ring
    have hL_le : poincareLeftConst expYoung μ ν w 2 0 1 ≤
        ENNReal.ofReal (1 / 2) * poincareTildeLeftConst expYoung μ ν w 2 0 1 := by
      rw [poincareLeftConst_def, poincareTildeLeftConst_def, volume_Icc_zero_one, inv_one,
        one_mul, one_mul]
      refine iSup₂_le fun x hx ↦ ?_
      have hm0 : 0 < μ (Icc x 1) := by
        simp only [μ, smul_apply, smul_eq_mul, Real.volume_Icc]
        exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
          (ENNReal.ofReal_pos.2 (by linarith [hx.2])).ne'
      have hm_le : μ (Icc x 1) ≤ ENNReal.ofReal (Real.exp (-20)) := by
        simp only [μ, smul_apply, smul_eq_mul, Real.volume_Icc]
        calc ENNReal.ofReal (Real.exp (-20)) * ENNReal.ofReal (1 - x)
            ≤ ENNReal.ofReal (Real.exp (-20)) * 1 :=
              mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_one.2 (by linarith [hx.1])) zero_le
          _ = ENNReal.ofReal (Real.exp (-20)) := mul_one _
      calc (youngInvENN expYoung ((μ (Icc x 1)) ^ (1 / 2 : ℝ))⁻¹)⁻¹ ^ 2 *
              (∫⁻ t in Ioo 0 x,
                ν (Icc 0 t) ^ ((2 : ℝ) / (2 - 1)) * w t ^ ((1 : ℝ) - 2 / (2 - 1))) ^
                ((1 : ℝ) / (2 / (2 - 1)))
          ≤ (ENNReal.ofReal (1 / 2) * (youngInvENN expYoung (μ (Icc x 1))⁻¹)⁻¹) *
              (∫⁻ t in Ioo 0 x,
                ν (Icc 0 t) ^ ((2 : ℝ) / (2 - 1)) * w t ^ ((1 : ℝ) - 2 / (2 - 1))) ^
                ((1 : ℝ) / (2 / (2 - 1))) :=
            mul_le_mul_of_nonneg_right (h_factor_le _ hm0 hm_le) zero_le
        _ = ENNReal.ofReal (1 / 2) *
              ((youngInvENN expYoung (μ (Icc x 1))⁻¹)⁻¹ *
                (∫⁻ t in Ioo 0 x,
                  ν (Icc 0 t) ^ ((2 : ℝ) / (2 - 1)) * w t ^ ((1 : ℝ) - 2 / (2 - 1))) ^
                  ((1 : ℝ) / (2 / (2 - 1)))) := by ring
        _ ≤ ENNReal.ofReal (1 / 2) *
              ⨆ x ∈ Ioo (0 : ℝ) 1, (youngInvENN expYoung (μ (Icc x 1))⁻¹)⁻¹ *
                (∫⁻ t in Ioo 0 x,
                  ν (Icc 0 t) ^ ((2 : ℝ) / (2 - 1)) * w t ^ ((1 : ℝ) - 2 / (2 - 1))) ^
                  ((1 : ℝ) / (2 / (2 - 1))) :=
            mul_le_mul_of_nonneg_left (le_iSup₂ (f := fun x (_ : x ∈ Ioo (0 : ℝ) 1) ↦
              (youngInvENN expYoung (μ (Icc x 1))⁻¹)⁻¹ *
                (∫⁻ t in Ioo 0 x,
                  ν (Icc 0 t) ^ ((2 : ℝ) / (2 - 1)) * w t ^ ((1 : ℝ) - 2 / (2 - 1))) ^
                  ((1 : ℝ) / (2 / (2 - 1)))) x hx) zero_le
    have hR_le : poincareRightConst expYoung μ ν w 2 0 1 ≤
        ENNReal.ofReal (1 / 2) * poincareTildeRightConst expYoung μ ν w 2 0 1 := by
      rw [poincareRightConst_def, poincareTildeRightConst_def, volume_Icc_zero_one, inv_one,
        one_mul, one_mul]
      refine iSup₂_le fun x hx ↦ ?_
      have hm0 : 0 < μ (Icc 0 x) := by
        simp only [μ, smul_apply, smul_eq_mul, Real.volume_Icc]
        exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
          (ENNReal.ofReal_pos.2 (by linarith [hx.1])).ne'
      have hm_le : μ (Icc 0 x) ≤ ENNReal.ofReal (Real.exp (-20)) := by
        simp only [μ, smul_apply, smul_eq_mul, Real.volume_Icc]
        calc ENNReal.ofReal (Real.exp (-20)) * ENNReal.ofReal (x - 0)
            ≤ ENNReal.ofReal (Real.exp (-20)) * 1 :=
              mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_one.2 (by linarith [hx.2])) zero_le
          _ = ENNReal.ofReal (Real.exp (-20)) := mul_one _
      calc (youngInvENN expYoung ((μ (Icc 0 x)) ^ (1 / 2 : ℝ))⁻¹)⁻¹ ^ 2 *
              (∫⁻ t in Ioo x 1,
                ν (Icc t 1) ^ ((2 : ℝ) / (2 - 1)) * w t ^ ((1 : ℝ) - 2 / (2 - 1))) ^
                ((1 : ℝ) / (2 / (2 - 1)))
          ≤ (ENNReal.ofReal (1 / 2) * (youngInvENN expYoung (μ (Icc 0 x))⁻¹)⁻¹) *
              (∫⁻ t in Ioo x 1,
                ν (Icc t 1) ^ ((2 : ℝ) / (2 - 1)) * w t ^ ((1 : ℝ) - 2 / (2 - 1))) ^
                ((1 : ℝ) / (2 / (2 - 1))) :=
            mul_le_mul_of_nonneg_right (h_factor_le _ hm0 hm_le) zero_le
        _ = ENNReal.ofReal (1 / 2) *
              ((youngInvENN expYoung (μ (Icc 0 x))⁻¹)⁻¹ *
                (∫⁻ t in Ioo x 1,
                  ν (Icc t 1) ^ ((2 : ℝ) / (2 - 1)) * w t ^ ((1 : ℝ) - 2 / (2 - 1))) ^
                  ((1 : ℝ) / (2 / (2 - 1)))) := by ring
        _ ≤ ENNReal.ofReal (1 / 2) *
              ⨆ x ∈ Ioo (0 : ℝ) 1, (youngInvENN expYoung (μ (Icc 0 x))⁻¹)⁻¹ *
                (∫⁻ t in Ioo x 1,
                  ν (Icc t 1) ^ ((2 : ℝ) / (2 - 1)) * w t ^ ((1 : ℝ) - 2 / (2 - 1))) ^
                  ((1 : ℝ) / (2 / (2 - 1))) :=
            mul_le_mul_of_nonneg_left (le_iSup₂ (f := fun x (_ : x ∈ Ioo (0 : ℝ) 1) ↦
              (youngInvENN expYoung (μ (Icc 0 x))⁻¹)⁻¹ *
                (∫⁻ t in Ioo x 1,
                  ν (Icc t 1) ^ ((2 : ℝ) / (2 - 1)) * w t ^ ((1 : ℝ) - 2 / (2 - 1))) ^
                  ((1 : ℝ) / (2 / (2 - 1)))) x hx) zero_le
    have h_sum_le :
        poincareLeftConst expYoung μ ν w 2 0 1 + poincareRightConst expYoung μ ν w 2 0 1 ≤
          ENNReal.ofReal (1 / 2) *
            (poincareTildeLeftConst expYoung μ ν w 2 0 1 +
              poincareTildeRightConst expYoung μ ν w 2 0 1) := by
      rw [mul_add]; exact add_le_add hL_le hR_le
    have h_tilde_pos :
        0 < poincareTildeLeftConst expYoung μ ν w 2 0 1 +
          poincareTildeRightConst expYoung μ ν w 2 0 1 := by
      rw [pos_iff_ne_zero]
      intro hzero
      have hL0 : poincareTildeLeftConst expYoung μ ν w 2 0 1 = 0 := (add_eq_zero.1 hzero).1
      rw [poincareTildeLeftConst_def, volume_Icc_zero_one, inv_one, one_mul] at hL0
      have hhalf := (le_iSup₂ (f := fun x (_ : x ∈ Ioo (0 : ℝ) 1) ↦
        (youngInvENN expYoung (μ (Icc x 1))⁻¹)⁻¹ *
          (∫⁻ t in Ioo 0 x, ν (Icc 0 t) ^ (2 / (2 - 1)) * w t ^ (1 - 2 / (2 - 1))) ^
            (1 / (2 / (2 - 1)))) (1 / 2 : ℝ) (by norm_num)).trans_eq hL0
      rw [nonpos_iff_eq_zero, mul_eq_zero] at hhalf
      rcases hhalf with h1 | h2
      · rw [ENNReal.inv_eq_zero] at h1
        have hμ_pos : 0 < μ (Icc (1 / 2 : ℝ) 1) := by
          simp only [μ, smul_apply, smul_eq_mul, Real.volume_Icc]
          exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
            (ENNReal.ofReal_pos.2 (by norm_num)).ne'
        have hμ_top : μ (Icc (1 / 2 : ℝ) 1) ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp [Real.volume_Icc])
        exact (isInvertibleYoung_expYoung.youngInvENN_lt_top
          (ENNReal.inv_lt_top.2 hμ_pos)).ne h1
      · rw [ENNReal.rpow_eq_zero_iff] at h2
        rcases h2 with ⟨h2, _⟩ | ⟨_, h2neg⟩
        · have h2' : ∫⁻ t in Ioo (0 : ℝ) (1 / 2), ν (Icc 0 t) ^ (2 : ℝ) = 0 := by
            simpa [w, show (2 : ℝ) / (2 - 1) = 2 by norm_num] using h2
          rw [lintegral_eq_zero_iff' (by measurability)] at h2'
          have hae_pos : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) (1 / 2)),
              0 < ν (Icc 0 t) ^ (2 : ℝ) := by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            exact ENNReal.rpow_pos
              (by simp only [ν, Real.volume_Icc]; exact ENNReal.ofReal_pos.2 (by linarith [ht.1]))
              (by simp [ν, Real.volume_Icc])
          have hae_bot : ∀ᵐ _ ∂volume.restrict (Ioo (0 : ℝ) (1 / 2)), False :=
            h2'.mp (hae_pos.mono fun _ hpos h0 ↦ hpos.ne' h0)
          rw [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ,
            Real.volume_Ioo] at hae_bot
          norm_num at hae_bot
        · norm_num at h2neg
    have h_inv_le_one : ∀ m : ℝ≥0∞, 0 < m → m ≤ ENNReal.ofReal (1 / 3) →
        (youngInvENN expYoung m⁻¹)⁻¹ ≤ 1 := by
      intro m _hm0 hm_le
      have h1 : expYoung 1 ≤ m⁻¹ := by
        rw [expYoung_apply, NNReal.coe_one]
        have hexp1 : Real.exp 1 ≤ 4 := by
          have hq : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
            have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
              linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
            rw [Real.exp_neg] at h1
            have h2 : (Real.exp (1 / 4 : ℝ))⁻¹⁻¹ ≤ (3 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
            rw [inv_inv] at h2
            linarith
          calc Real.exp 1 = Real.exp ((4 : ℕ) * (1 / 4 : ℝ)) := by norm_num
            _ = (Real.exp (1 / 4 : ℝ)) ^ 4 := Real.exp_nat_mul (1 / 4) 4
            _ ≤ (4 / 3 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_nonneg _) hq 4
            _ ≤ 4 := by norm_num
        have hm_inv : ENNReal.ofReal 3 ≤ m⁻¹ := by
          have : (ENNReal.ofReal (1 / 3))⁻¹ ≤ m⁻¹ := ENNReal.inv_le_inv.2 hm_le
          have hinv : (ENNReal.ofReal (1 / 3))⁻¹ = ENNReal.ofReal 3 := by
            rw [← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
            congr 1; norm_num
          rwa [hinv] at this
        exact (ENNReal.ofReal_le_ofReal (by linarith)).trans hm_inv
      have hy1 : (1 : ℝ≥0∞) ≤ youngInvENN expYoung m⁻¹ := by
        have := monotone_youngInvENN expYoung h1
        rwa [isInvertibleYoung_expYoung.youngInvENN_apply] at this
      exact ENNReal.inv_le_one.2 hy1
    have h_tilde_lt_top :
        poincareTildeLeftConst expYoung μ ν w 2 0 1 +
          poincareTildeRightConst expYoung μ ν w 2 0 1 < ⊤ := by
      have hexp20_le : Real.exp (-20) ≤ 1 / 3 := by
        have h1 : (3 : ℝ) ≤ Real.exp 20 := by linarith [Real.add_one_le_exp (20 : ℝ)]
        calc Real.exp (-20) = (Real.exp 20)⁻¹ := Real.exp_neg 20
          _ ≤ 3⁻¹ := inv_anti₀ (by norm_num) h1
          _ = 1 / 3 := by norm_num
      have h1_le : poincareTildeLeftConst expYoung μ ν w 2 0 1 ≤ 1 := by
        rw [poincareTildeLeftConst_def, volume_Icc_zero_one, inv_one, one_mul]
        refine iSup₂_le fun x hx ↦ ?_
        have hq : (2 : ℝ) / (2 - 1) = 2 := by norm_num
        rw [hq]
        have hm0 : 0 < μ (Icc x 1) := by
          simp only [μ, smul_apply, smul_eq_mul, Real.volume_Icc]
          exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
            (ENNReal.ofReal_pos.2 (by linarith [hx.2])).ne'
        have hm_le : μ (Icc x 1) ≤ ENNReal.ofReal (1 / 3) := by
          simp only [μ, smul_apply, smul_eq_mul, Real.volume_Icc]
          calc ENNReal.ofReal (Real.exp (-20)) * ENNReal.ofReal (1 - x)
              ≤ ENNReal.ofReal (1 / 3) * 1 :=
                mul_le_mul' (ENNReal.ofReal_le_ofReal hexp20_le)
                  (ENNReal.ofReal_le_one.2 (by linarith [hx.1]))
            _ = ENNReal.ofReal (1 / 3) := mul_one _
        have hint_le :
            (∫⁻ t in Ioo 0 x, ν (Icc 0 t) ^ (2 : ℝ) * w t ^ ((1 : ℝ) - 2)) ^ (1 / 2 : ℝ) ≤ 1 := by
          have hint1 : ∫⁻ t in Ioo 0 x, ν (Icc 0 t) ^ (2 : ℝ) * w t ^ ((1 : ℝ) - 2) ≤ 1 := by
            calc ∫⁻ t in Ioo 0 x, ν (Icc 0 t) ^ (2 : ℝ) * w t ^ ((1 : ℝ) - 2)
                ≤ ∫⁻ _ in Ioo 0 x, (1 : ℝ≥0∞) := by
                  refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
                  simp only [ν, w, Real.volume_Icc, ENNReal.one_rpow, mul_one]
                  exact ENNReal.rpow_le_one
                    (ENNReal.ofReal_le_one.2 (by linarith [ht.2, hx.2])) (by norm_num)
              _ = volume (Ioo 0 x) := by simp
              _ ≤ 1 := by
                  rw [Real.volume_Ioo]
                  exact ENNReal.ofReal_le_one.2 (by linarith [hx.2])
          exact ENNReal.rpow_le_one hint1 (by norm_num)
        calc (youngInvENN expYoung (μ (Icc x 1))⁻¹)⁻¹ *
              (∫⁻ t in Ioo 0 x, ν (Icc 0 t) ^ (2 : ℝ) * w t ^ ((1 : ℝ) - 2)) ^ (1 / 2 : ℝ)
            ≤ 1 * 1 := mul_le_mul' (h_inv_le_one _ hm0 hm_le) hint_le
          _ = 1 := mul_one _
      have h2_le : poincareTildeRightConst expYoung μ ν w 2 0 1 ≤ 1 := by
        rw [poincareTildeRightConst_def, volume_Icc_zero_one, inv_one, one_mul]
        refine iSup₂_le fun x hx ↦ ?_
        have hq : (2 : ℝ) / (2 - 1) = 2 := by norm_num
        rw [hq]
        have hm0 : 0 < μ (Icc 0 x) := by
          simp only [μ, smul_apply, smul_eq_mul, Real.volume_Icc]
          exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
            (ENNReal.ofReal_pos.2 (by linarith [hx.1])).ne'
        have hm_le : μ (Icc 0 x) ≤ ENNReal.ofReal (1 / 3) := by
          simp only [μ, smul_apply, smul_eq_mul, Real.volume_Icc]
          calc ENNReal.ofReal (Real.exp (-20)) * ENNReal.ofReal (x - 0)
              ≤ ENNReal.ofReal (1 / 3) * 1 :=
                mul_le_mul' (ENNReal.ofReal_le_ofReal hexp20_le)
                  (ENNReal.ofReal_le_one.2 (by linarith [hx.2]))
            _ = ENNReal.ofReal (1 / 3) := mul_one _
        have hint_le :
            (∫⁻ t in Ioo x 1, ν (Icc t 1) ^ (2 : ℝ) * w t ^ ((1 : ℝ) - 2)) ^ (1 / 2 : ℝ) ≤ 1 := by
          have hint1 : ∫⁻ t in Ioo x 1, ν (Icc t 1) ^ (2 : ℝ) * w t ^ ((1 : ℝ) - 2) ≤ 1 := by
            calc ∫⁻ t in Ioo x 1, ν (Icc t 1) ^ (2 : ℝ) * w t ^ ((1 : ℝ) - 2)
                ≤ ∫⁻ _ in Ioo x 1, (1 : ℝ≥0∞) := by
                  refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
                  simp only [ν, w, Real.volume_Icc, ENNReal.one_rpow, mul_one]
                  exact ENNReal.rpow_le_one
                    (ENNReal.ofReal_le_one.2 (by linarith [ht.1, hx.1])) (by norm_num)
              _ = volume (Ioo x 1) := by simp
              _ ≤ 1 := by
                  rw [Real.volume_Ioo]
                  exact ENNReal.ofReal_le_one.2 (by linarith [hx.1])
          exact ENNReal.rpow_le_one hint1 (by norm_num)
        calc (youngInvENN expYoung (μ (Icc 0 x))⁻¹)⁻¹ *
              (∫⁻ t in Ioo x 1, ν (Icc t 1) ^ (2 : ℝ) * w t ^ ((1 : ℝ) - 2)) ^ (1 / 2 : ℝ)
            ≤ 1 * 1 := mul_le_mul' (h_inv_le_one _ hm0 hm_le) hint_le
          _ = 1 := mul_one _
      calc poincareTildeLeftConst expYoung μ ν w 2 0 1 +
            poincareTildeRightConst expYoung μ ν w 2 0 1
          ≤ 1 + 1 := add_le_add h1_le h2_le
        _ = 2 := by norm_num
        _ < ⊤ := ENNReal.ofNat_lt_top
    calc poincareLeftConst expYoung μ ν w 2 0 1 + poincareRightConst expYoung μ ν w 2 0 1
        ≤ ENNReal.ofReal (1 / 2) *
            (poincareTildeLeftConst expYoung μ ν w 2 0 1 +
              poincareTildeRightConst expYoung μ ν w 2 0 1) := h_sum_le
      _ < 1 * (poincareTildeLeftConst expYoung μ ν w 2 0 1 +
            poincareTildeRightConst expYoung μ ν w 2 0 1) :=
          ENNReal.mul_lt_mul_left h_tilde_pos.ne' h_tilde_lt_top.ne
            (ENNReal.ofReal_lt_one.2 (by norm_num))
      _ = poincareTildeLeftConst expYoung μ ν w 2 0 1 +
            poincareTildeRightConst expYoung μ ν w 2 0 1 := one_mul _

end Remark1Counterexample

section PoincareOneCounterexamples

private lemma kernel_half_norm_powerYoung_two :
    eLuxemburgNorm (powerYoung 2) (oneDimPoincareKernel volume 0 1 (1 / 2))
      (volume.restrict (Icc 0 1)) = ENNReal.ofReal (1 / 2) := by
  have hΦ := isYoungFunction_powerYoung (p := 2) (by norm_num)
  have hm := aestronglyMeasurable_oneDimPoincareKernel volume 0 1 (1 / 2)
    (volume.restrict (Icc 0 1))
  rw [eLuxemburgNorm_powerYoung (by norm_num) hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (ENNReal.ofReal_pos.2 (by norm_num)).ne' ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal (by norm_num)]
  have hne_half : ∀ᵐ y ∂volume.restrict (Icc (0 : ℝ) 1), y ≠ (1 / 2 : ℝ) := by
    rw [ae_iff]; simp [measure_singleton]
  have hae : ∀ᵐ y ∂volume.restrict (Icc (0 : ℝ) 1),
      ‖oneDimPoincareKernel volume 0 1 (1 / 2) y‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (1 / 4) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne_half] with y hy hy_ne
    rcases lt_or_gt_of_ne hy_ne with hlt | hgt
    · rw [oneDimPoincareKernel_of_lt hy.1 hlt, eNorm_neg, measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by norm_num), Real.eNorm_eq_ofReal (by norm_num), ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (by norm_num)]
      norm_num
    · rw [oneDimPoincareKernel_of_gt hgt hy.2, measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by norm_num), Real.eNorm_eq_ofReal (by norm_num), ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (by norm_num)]
      norm_num
  rw [lintegral_congr_ae hae, lintegral_const, Measure.restrict_apply_univ, volume_Icc_zero_one,
    mul_one]
  have hsq : ENNReal.ofReal (1 / 4) = ENNReal.ofReal (1 / 2) ^ (2 : ℝ) := by
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by norm_num)]
    norm_num
  rw [hsq, ← ENNReal.rpow_mul]
  norm_num

private lemma poincareConstOne_powerYoung_two_unit_le_one :
    poincareConstOne (powerYoung 2) volume volume (fun _ ↦ (1 : ℝ≥0∞)) 0 1 ≤ 1 := by
  have hΦ := isInvertibleYoung_powerYoung (p := 2) (by norm_num)
  rw [poincareConstOne_def, volume_Icc_zero_one, inv_one, one_mul]
  refine iSup₂_le fun x hx ↦ ?_
  rw [div_one]
  have hae : ∀ᵐ y ∂volume.restrict (Icc (0 : ℝ) 1),
      ‖oneDimPoincareKernel volume 0 1 x y‖₊ ≤ ‖(1 : ℝ)‖₊ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y _
    rw [← ENNReal.coe_le_coe, ← eNorm_eq_nnNorm, ← eNorm_eq_nnNorm]
    calc ‖oneDimPoincareKernel volume 0 1 x y‖ₑ
        ≤ volume (Icc 0 x) + volume (Icc x 1) :=
          enorm_oneDimPoincareKernel_le (Ioo_subset_Icc_self hx) (by simp [Real.volume_Icc])
      _ = ENNReal.ofReal (x - 0) + ENNReal.ofReal (1 - x) := by
          rw [Real.volume_Icc, Real.volume_Icc]
      _ = ENNReal.ofReal ((x - 0) + (1 - x)) :=
          (ENNReal.ofReal_add (by linarith [hx.1]) (by linarith [hx.2])).symm
      _ = ‖(1 : ℝ)‖ₑ := by ring_nf; simp
  refine (eLuxemburgNorm_mono_ae hΦ.isYoungFunction.monotone hae).trans ?_
  rw [eLuxemburgNorm_const_one hΦ, Measure.restrict_apply_univ, volume_Icc_zero_one, inv_one,
    youngInvENN_powerYoung (by norm_num), ENNReal.one_rpow, inv_one]

private lemma poincareConstOne_powerYoung_two_unit_pos :
    0 < poincareConstOne (powerYoung 2) volume volume (fun _ ↦ (1 : ℝ≥0∞)) 0 1 := by
  rw [poincareConstOne_def, volume_Icc_zero_one, inv_one, one_mul]
  refine lt_of_lt_of_le ?_ (le_iSup₂ (f := fun x (_ : x ∈ Ioo (0 : ℝ) 1) ↦
    eLuxemburgNorm (powerYoung 2) (oneDimPoincareKernel volume 0 1 x)
      (volume.restrict (Icc 0 1)) / (1 : ℝ≥0∞)) (1 / 2 : ℝ) (by norm_num))
  rw [div_one, kernel_half_norm_powerYoung_two, ENNReal.ofReal_pos]
  norm_num

private lemma holdsTwoDimPoincare_sharp_snd_one :
    let Φ : ℝ≥0 → ℝ≥0∞ := powerYoung 2
    let K₁ := poincareConstOne Φ volume volume (fun _ ↦ 1) 0 1
    HoldsTwoDimPoincare Φ volume volume volume volume (fun _ ↦ 1) (fun _ ↦ 1)
      1 1 1 0 1 0 1 K₁ (ENNReal.ofReal (1 / 2) * K₁) := by
  intro Φ K₁
  rw [holdsTwoDimPoincare_def]
  intro Klip f hf
  have hΦ := isInvertibleYoung_powerYoung (p := 2) (by norm_num)
  have hsub := isSubmultiplicativeYoung_powerYoung (p := 2) (by norm_num)
  have hK₁_top : K₁ ≠ ⊤ :=
    (poincareConstOne_powerYoung_two_unit_le_one.trans_lt ENNReal.one_lt_top).ne
  let ρ : Measure ℝ := volume.restrict (Icc 0 1)
  let ρo : Measure ℝ := volume.restrict (Ioo 0 1)
  have hρ_univ : ρ univ = 1 := by rw [Measure.restrict_apply_univ, volume_Icc_zero_one]
  have hwd : ρo.withDensity (fun _ : ℝ ↦ (1 : ℝ≥0∞)) = ρo := by simp [ρo]
  let fAvg1 : ℝ × ℝ → ℝ := fun p ↦ (volume.real (Icc (0 : ℝ) 1))⁻¹ * ∫ y₁ in Icc 0 1, f (y₁, p.2)
  let favg : ℝ := rectAverage volume volume 0 1 0 1 f
  have hf_aem : AEStronglyMeasurable f (ρ.prod ρ) := by
    rw [prod_restrict_boxSet]
    exact hf.continuousOn.aestronglyMeasurable (measurableSet_boxSet 0 1 0 1)
  have hfAvg1_cont : ContinuousOn fAvg1 (boxSet 0 1 0 1) := by
    have h1 : ContinuousOn
        (fun x₂ : ℝ ↦ (volume.real (Icc (0 : ℝ) 1))⁻¹ * ∫ y₁ in Icc 0 1, f (y₁, x₂)) (Icc 0 1) := by
      refine continuousOn_const.mul (Metric.continuousOn_iff.2 fun x₂ hx₂ ε hε ↦ ?_)
      refine ⟨ε / ((Klip : ℝ) + 1), div_pos hε (by positivity), fun x₂' hx₂' hdist ↦ ?_⟩
      have hint1 : IntegrableOn (fun y₁ ↦ f (y₁, x₂')) (Icc (0 : ℝ) 1) volume :=
        (hf.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          fun y₁ (hy₁ : y₁ ∈ Icc (0 : ℝ) 1) ↦
            mem_boxSet.2 ⟨hy₁.1, hy₁.2, hx₂'.1, hx₂'.2⟩).integrableOn_compact
          isCompact_Icc
      have hint2 : IntegrableOn (fun y₁ ↦ f (y₁, x₂)) (Icc (0 : ℝ) 1) volume :=
        (hf.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          fun y₁ (hy₁ : y₁ ∈ Icc (0 : ℝ) 1) ↦
            mem_boxSet.2 ⟨hy₁.1, hy₁.2, hx₂.1, hx₂.2⟩).integrableOn_compact
          isCompact_Icc
      rw [Real.dist_eq, ← integral_sub hint1 hint2]
      have hpt : ∀ y₁ ∈ Icc (0 : ℝ) 1, ‖f (y₁, x₂') - f (y₁, x₂)‖ ≤ (Klip : ℝ) * dist x₂' x₂ := by
        intro y₁ hy₁
        have hd := hf.dist_le_mul (y₁, x₂') (mem_boxSet.2 ⟨hy₁.1, hy₁.2, hx₂'.1, hx₂'.2⟩)
          (y₁, x₂) (mem_boxSet.2 ⟨hy₁.1, hy₁.2, hx₂.1, hx₂.2⟩)
        simpa [Prod.dist_eq, Real.dist_eq] using hd
      have hnorm := norm_setIntegral_le_of_norm_le_const (C := (Klip : ℝ) * dist x₂' x₂)
        (measure_Icc_lt_top (μ := volume)) hpt
      rw [Real.norm_eq_abs, measureReal_def, volume_Icc_zero_one, ENNReal.toReal_one, mul_one]
        at hnorm
      have hlt : ((Klip : ℝ) + 1) * dist x₂' x₂ < ε := by
        rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).1 hdist
      nlinarith [dist_nonneg (x := x₂') (y := x₂)]
    exact h1.comp continuousOn_snd fun _ hp ↦ (mem_boxSet.1 hp).2.2
  have hfAvg1_aem : AEStronglyMeasurable fAvg1 (ρ.prod ρ) := by
    rw [prod_restrict_boxSet]
    exact hfAvg1_cont.aestronglyMeasurable (measurableSet_boxSet 0 1 0 1)
  have h_tri : eLuxemburgNorm Φ (fun p ↦ f p - favg) (ρ.prod ρ) ≤
      eLuxemburgNorm Φ (fun p ↦ f p - fAvg1 p) (ρ.prod ρ) +
        eLuxemburgNorm Φ (fun p ↦ fAvg1 p - favg) (ρ.prod ρ) := by
    have heq : (fun p : ℝ × ℝ ↦ f p - favg) =
        (fun p ↦ f p - fAvg1 p) + (fun p ↦ fAvg1 p - favg) := by
      ext p; dsimp only [Pi.add_apply]; ring
    rw [heq]
    exact eLuxemburgNorm_add_le hΦ.isYoungFunction (hf_aem.sub hfAvg1_aem)
      (hfAvg1_aem.sub aestronglyMeasurable_const)
  have hS : eLuxemburgNorm Φ (fun p ↦ f p - fAvg1 p) (ρ.prod ρ) ≤
      K₁ * eMixedOrliczNorm (powerYoung 1) Φ (partialDerivX1 f) (ρo.withDensity fun _ ↦ 1) ρ := by
    refine (box_eLuxemburgNorm_le_repeated hΦ.isYoungFunction hsub (hf_aem.sub hfAvg1_aem)).trans ?_
    have hpa1 := aestronglyMeasurable_partialDerivX1_of_lipschitzOn (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) ≤ 1) hf (fun _ ↦ 1) volume
    rw [eMixedOrliczNorm_def, repeated_norm_lp_phi_eq le_rfl Φ hpa1,
      ← eLuxemburgNormENN_const_mul hΦ.isYoungFunction]
    · refine eLuxemburgNormENN_mono_ae hΦ.isYoungFunction ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x₂ hx₂
      have hlip_x₂ : LipschitzOnWith Klip (fun x₁ ↦ f (x₁, x₂)) (Icc 0 1) :=
        LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₁' hx₁' ↦ by
          have hd := hf.dist_le_mul (x₁, x₂) (mem_boxSet.2 ⟨hx₁.1, hx₁.2, hx₂.1, hx₂.2⟩)
            (x₁', x₂) (mem_boxSet.2 ⟨hx₁'.1, hx₁'.2, hx₂.1, hx₂.2⟩)
          simpa [Prod.dist_eq] using hd
      have h1d := poincare_of_one_le_lipschitzOn (μ := volume) (ν := volume) hΦ hsub le_rfl
        (convexOn_powerYoung_rpow_inv le_rfl (by norm_num)) (by norm_num : (0 : ℝ) < 1)
        (by simp) (by simp) (by simp)
        aemeasurable_const (ae_of_all _ fun _ ↦ ENNReal.one_ne_top)
        (by rw [poincareConst_one]; exact hK₁_top) hlip_x₂
      simpa only [fAvg1, Pi.sub_apply, ↓reduceIte, one_mul, poincareConst_one,
        partialDerivX1_apply] using h1d
    · have h1 := aemeasurable_eLuxemburgNorm_prod_left (isYoungFunction_powerYoung le_rfl) hpa1
      refine h1.congr ?_
      filter_upwards [hpa1.prodMk_right] with y hpy
      exact eLuxemburgNorm_powerYoung le_rfl hpy
  let H : ℝ × ℝ → ℝ := fun q ↦
    f (q.2, q.1) - (volume.real (Icc (0 : ℝ) 1))⁻¹ * ∫ y₂ in Icc 0 1, f (q.2, y₂)
  let g : ℝ → ℝ := fun x₂ ↦ ∫ y₁ in Icc 0 1, H (x₂, y₁)
  have hH_cont : ContinuousOn H (boxSet 0 1 0 1) := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ ↦ f (q.2, q.1)) (boxSet 0 1 0 1) :=
      hf.continuousOn.comp continuous_swap.continuousOn fun q hq ↦ by
        have hq' := mem_boxSet.1 hq
        exact mem_boxSet.2 ⟨hq'.2.2.1, hq'.2.2.2, hq'.1, hq'.2.1⟩
    have h2 : ContinuousOn
        (fun q : ℝ × ℝ ↦ (volume.real (Icc (0 : ℝ) 1))⁻¹ * ∫ y₂ in Icc 0 1, f (q.2, y₂))
        (boxSet 0 1 0 1) := by
      have havg_cont : ContinuousOn
          (fun y₁ : ℝ ↦ (volume.real (Icc (0 : ℝ) 1))⁻¹ * ∫ y₂ in Icc 0 1, f (y₁, y₂))
          (Icc 0 1) := by
        refine continuousOn_const.mul (Metric.continuousOn_iff.2 fun y₁ hy₁ ε hε ↦ ?_)
        refine ⟨ε / ((Klip : ℝ) + 1), div_pos hε (by positivity), fun y₁' hy₁' hdist ↦ ?_⟩
        have hint1 : IntegrableOn (fun y₂ ↦ f (y₁', y₂)) (Icc (0 : ℝ) 1) volume :=
          (hf.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
            fun y₂ (hy₂ : y₂ ∈ Icc (0 : ℝ) 1) ↦
              mem_boxSet.2 ⟨hy₁'.1, hy₁'.2, hy₂.1, hy₂.2⟩).integrableOn_compact
            isCompact_Icc
        have hint2 : IntegrableOn (fun y₂ ↦ f (y₁, y₂)) (Icc (0 : ℝ) 1) volume :=
          (hf.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
            fun y₂ (hy₂ : y₂ ∈ Icc (0 : ℝ) 1) ↦
              mem_boxSet.2 ⟨hy₁.1, hy₁.2, hy₂.1, hy₂.2⟩).integrableOn_compact
            isCompact_Icc
        rw [Real.dist_eq, ← integral_sub hint1 hint2]
        have hpt : ∀ y₂ ∈ Icc (0 : ℝ) 1, ‖f (y₁', y₂) - f (y₁, y₂)‖ ≤ (Klip : ℝ) * dist y₁' y₁ := by
          intro y₂ hy₂
          have hd := hf.dist_le_mul (y₁', y₂) (mem_boxSet.2 ⟨hy₁'.1, hy₁'.2, hy₂.1, hy₂.2⟩)
            (y₁, y₂) (mem_boxSet.2 ⟨hy₁.1, hy₁.2, hy₂.1, hy₂.2⟩)
          simpa [Prod.dist_eq, Real.dist_eq] using hd
        have hnorm := norm_setIntegral_le_of_norm_le_const (C := (Klip : ℝ) * dist y₁' y₁)
          (measure_Icc_lt_top (μ := volume)) hpt
        rw [Real.norm_eq_abs, measureReal_def, volume_Icc_zero_one, ENNReal.toReal_one, mul_one]
          at hnorm
        have hlt : ((Klip : ℝ) + 1) * dist y₁' y₁ < ε := by
          rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).1 hdist
        nlinarith [dist_nonneg (x := y₁') (y := y₁)]
      exact havg_cont.comp continuousOn_snd fun _ hq ↦ (mem_boxSet.1 hq).2.2
    exact h1.sub h2
  have hH_aem : AEStronglyMeasurable H (ρ.prod ρ) := by
    rw [prod_restrict_boxSet]
    exact hH_cont.aestronglyMeasurable (measurableSet_boxSet 0 1 0 1)
  have hg_aem : AEStronglyMeasurable g ρ := by
    have hcont : ContinuousOn g (Icc 0 1) := by
      refine Metric.continuousOn_iff.2 fun x₂ hx₂ ε hε ↦ ?_
      refine ⟨ε / (2 * (Klip : ℝ) + 1), div_pos hε (by positivity), fun x₂' hx₂' hdist ↦ ?_⟩
      have hint1 : IntegrableOn (fun y₁ ↦ H (x₂', y₁)) (Icc (0 : ℝ) 1) volume :=
        (hH_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun y₁ (hy₁ : y₁ ∈ Icc (0 : ℝ) 1) ↦
            mem_boxSet.2 ⟨hx₂'.1, hx₂'.2, hy₁.1, hy₁.2⟩).integrableOn_compact
          isCompact_Icc
      have hint2 : IntegrableOn (fun y₁ ↦ H (x₂, y₁)) (Icc (0 : ℝ) 1) volume :=
        (hH_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun y₁ (hy₁ : y₁ ∈ Icc (0 : ℝ) 1) ↦
            mem_boxSet.2 ⟨hx₂.1, hx₂.2, hy₁.1, hy₁.2⟩).integrableOn_compact
          isCompact_Icc
      rw [Real.dist_eq, ← integral_sub hint1 hint2]
      have hpt : ∀ y₁ ∈ Icc (0 : ℝ) 1,
          ‖H (x₂', y₁) - H (x₂, y₁)‖ ≤ (2 * (Klip : ℝ)) * dist x₂' x₂ := by
        intro y₁ hy₁
        dsimp only [H]
        have heq :
            (f (y₁, x₂') - (volume.real (Icc (0 : ℝ) 1))⁻¹ * ∫ y₂ in Icc 0 1, f (y₁, y₂)) -
            (f (y₁, x₂) - (volume.real (Icc (0 : ℝ) 1))⁻¹ * ∫ y₂ in Icc 0 1, f (y₁, y₂)) =
            f (y₁, x₂') - f (y₁, x₂) := by ring
        rw [heq]
        have hd := hf.dist_le_mul (y₁, x₂') (mem_boxSet.2 ⟨hy₁.1, hy₁.2, hx₂'.1, hx₂'.2⟩)
          (y₁, x₂) (mem_boxSet.2 ⟨hy₁.1, hy₁.2, hx₂.1, hx₂.2⟩)
        rw [Prod.dist_eq] at hd
        dsimp only at hd
        rw [Real.dist_eq, Real.dist_eq, sub_self, abs_zero, max_eq_right dist_nonneg] at hd
        rw [Real.norm_eq_abs]
        nlinarith [dist_nonneg (x := x₂') (y := x₂), Klip.coe_nonneg]
      have hnorm := norm_setIntegral_le_of_norm_le_const (C := (2 * (Klip : ℝ)) * dist x₂' x₂)
        (measure_Icc_lt_top (μ := volume)) hpt
      rw [Real.norm_eq_abs, measureReal_def, volume_Icc_zero_one, ENNReal.toReal_one, mul_one]
        at hnorm
      have hlt : (2 * (Klip : ℝ) + 1) * dist x₂' x₂ < ε := by
        rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).1 hdist
      nlinarith [dist_nonneg (x := x₂') (y := x₂)]
    exact hcont.aestronglyMeasurable measurableSet_Icc
  have hf_int_box : IntegrableOn f (boxSet 0 1 0 1) (volume.prod volume) := by
    rw [boxSet_def] at hf ⊢
    exact hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hfavg_it := rectAverage_eq_iterated (ν₁ := volume) (ν₂ := volume)
    (by simp) (by simp) hf_int_box
  have hae_fg : (fun p : ℝ × ℝ ↦ fAvg1 p - favg) =ᵐ[ρ.prod ρ] fun p ↦ g p.2 := by
    have hmem : ∀ᵐ p ∂(ρ.prod ρ), p ∈ boxSet 0 1 0 1 := by
      rw [prod_restrict_boxSet]; exact ae_restrict_mem (measurableSet_boxSet 0 1 0 1)
    refine hmem.mono fun p hp ↦ ?_
    have hx₂ : p.2 ∈ Icc 0 1 := (mem_boxSet.1 hp).2.2
    have h1 : IntegrableOn (fun y₁ ↦ f (y₁, p.2)) (Icc (0 : ℝ) 1) volume :=
      (hf.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun y₁ (hy₁ : y₁ ∈ Icc (0 : ℝ) 1) ↦
          mem_boxSet.2 ⟨hy₁.1, hy₁.2, hx₂.1, hx₂.2⟩).integrableOn_compact
        isCompact_Icc
    have h2 : IntegrableOn
        (fun y₁ ↦ (volume.real (Icc (0 : ℝ) 1))⁻¹ * ∫ y₂ in Icc 0 1, f (y₁, y₂))
        (Icc (0 : ℝ) 1) volume := by
      have hcont2 : ContinuousOn
          (fun y₁ : ℝ ↦ (volume.real (Icc (0 : ℝ) 1))⁻¹ * ∫ y₂ in Icc 0 1, f (y₁, y₂))
          (Icc (0 : ℝ) 1) := by
        refine continuousOn_const.mul (Metric.continuousOn_iff.2 fun y₁ hy₁ ε hε ↦ ?_)
        refine ⟨ε / ((Klip : ℝ) + 1), div_pos hε (by positivity), fun y₁' hy₁' hdist ↦ ?_⟩
        have ha : IntegrableOn (fun y₂ ↦ f (y₁', y₂)) (Icc (0 : ℝ) 1) volume :=
          (hf.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
            fun y₂ (hy₂ : y₂ ∈ Icc (0 : ℝ) 1) ↦
              mem_boxSet.2 ⟨hy₁'.1, hy₁'.2, hy₂.1, hy₂.2⟩).integrableOn_compact
            isCompact_Icc
        have hb : IntegrableOn (fun y₂ ↦ f (y₁, y₂)) (Icc (0 : ℝ) 1) volume :=
          (hf.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
            fun y₂ (hy₂ : y₂ ∈ Icc (0 : ℝ) 1) ↦
              mem_boxSet.2 ⟨hy₁.1, hy₁.2, hy₂.1, hy₂.2⟩).integrableOn_compact
            isCompact_Icc
        rw [Real.dist_eq, ← integral_sub ha hb]
        have hpt : ∀ y₂ ∈ Icc (0 : ℝ) 1, ‖f (y₁', y₂) - f (y₁, y₂)‖ ≤ (Klip : ℝ) * dist y₁' y₁ := by
          intro y₂ hy₂
          have hd := hf.dist_le_mul (y₁', y₂) (mem_boxSet.2 ⟨hy₁'.1, hy₁'.2, hy₂.1, hy₂.2⟩)
            (y₁, y₂) (mem_boxSet.2 ⟨hy₁.1, hy₁.2, hy₂.1, hy₂.2⟩)
          simpa [Prod.dist_eq, Real.dist_eq] using hd
        have hnorm := norm_setIntegral_le_of_norm_le_const (C := (Klip : ℝ) * dist y₁' y₁)
          (measure_Icc_lt_top (μ := volume)) hpt
        rw [Real.norm_eq_abs, measureReal_def, volume_Icc_zero_one, ENNReal.toReal_one, mul_one]
          at hnorm
        have hlt : ((Klip : ℝ) + 1) * dist y₁' y₁ < ε := by
          rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).1 hdist
        nlinarith [dist_nonneg (x := y₁') (y := y₁)]
      exact hcont2.integrableOn_compact isCompact_Icc
    dsimp only [fAvg1, favg, g, H]
    rw [hfavg_it]
    simp only [measureReal_def, volume_Icc_zero_one, ENNReal.toReal_one, inv_one, one_mul] at h2 ⊢
    rw [← integral_sub h1 h2]
  have hT : eLuxemburgNorm Φ (fun p ↦ fAvg1 p - favg) (ρ.prod ρ) ≤
      twoDimSecondTermFactor Φ volume volume 1 0 1 * (ENNReal.ofReal (1 / 2) * K₁) *
        eMixedOrliczNormSwap (powerYoung 1) (powerYoung 1) (partialDerivX2 f)
          ρ (ρo.withDensity fun _ ↦ 1) := by
    rw [eLuxemburgNorm_congr_ae hae_fg]
    refine (box_eLuxemburgNorm_snd_only hΦ hsub hg_aem).2.trans ?_
    rw [volume_Icc_zero_one, inv_one, youngInvENN_powerYoung (by norm_num),
      ENNReal.one_rpow, inv_one, one_mul]
    have h_sharp := generalized_minkowski_sharp (μ := ρ) (ν := ρ) hΦ.isYoungFunction hH_aem
    have h_int : ∫⁻ y₁, eLuxemburgNorm Φ (fun x₂ ↦ H (x₂, y₁)) ρ ∂ρ ≤
        K₁ * eMixedOrliczNormSwap (powerYoung 1) (powerYoung 1) (partialDerivX2 f)
          ρ (ρo.withDensity fun _ ↦ 1) := by
      have hpa2 := aestronglyMeasurable_partialDerivX2_of_lipschitzOn (by norm_num : (0 : ℝ) ≤ 1)
        (by norm_num : (0 : ℝ) < 1) hf volume (fun _ ↦ 1)
      rw [repeated_norm_swap_lp_eq le_rfl le_rfl hpa2]
      simp only [ENNReal.rpow_one, div_self one_ne_zero]
      rw [← lintegral_const_mul' _ _ hK₁_top]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y₁ hy₁
      have hlip_y₁ : LipschitzOnWith Klip (fun x₂ ↦ f (y₁, x₂)) (Icc 0 1) :=
        LipschitzOnWith.of_dist_le_mul fun x₂ hx₂ x₂' hx₂' ↦ by
          have hd := hf.dist_le_mul (y₁, x₂) (mem_boxSet.2 ⟨hy₁.1, hy₁.2, hx₂.1, hx₂.2⟩)
            (y₁, x₂') (mem_boxSet.2 ⟨hy₁.1, hy₁.2, hx₂'.1, hx₂'.2⟩)
          simpa [Prod.dist_eq] using hd
      have h1d := poincare_of_one_le_lipschitzOn (μ := volume) (ν := volume) hΦ hsub le_rfl
        (convexOn_powerYoung_rpow_inv le_rfl (by norm_num)) (by norm_num : (0 : ℝ) < 1)
        (by simp) (by simp) (by simp)
        aemeasurable_const (ae_of_all _ fun _ ↦ ENNReal.one_ne_top)
        (by rw [poincareConst_one]; exact hK₁_top) hlip_y₁
      simpa only [H, ↓reduceIte, one_mul, poincareConst_one, partialDerivX2_apply] using h1d
    have hfac_eq :
        twoDimSecondTermFactor Φ volume volume 1 0 1 * (ENNReal.ofReal (1 / 2) * K₁) = K₁ := by
      rw [twoDimSecondTermFactor_def]
      dsimp only [Φ]
      rw [volume_Icc_zero_one, inv_one, youngInvENN_powerYoung (by norm_num),
        ENNReal.one_rpow, inv_one, div_self one_ne_zero, ENNReal.rpow_one, div_one, mul_one,
        ← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rw [hfac_eq]
    exact h_sharp.trans h_int
  exact h_tri.trans (add_le_add hS hT)

private lemma holdsTwoDimPoincare_of_ae_unit_fst {w₁ : ℝ → ℝ≥0∞}
    (hw₁_ae : w₁ =ᵐ[volume.restrict (Ioo 0 1)] fun _ ↦ 1) :
    let K := poincareConstOne (powerYoung 2) volume volume (fun _ ↦ 1) 0 1
    HoldsTwoDimPoincare (powerYoung 2) volume volume volume volume w₁ (fun _ ↦ 1)
      1 1 1 0 1 0 1 K (ENNReal.ofReal (1 / 2) * K) := by
  intro K
  have hwd_eq : (volume.restrict (Ioo 0 1)).withDensity w₁ =
      (volume.restrict (Ioo 0 1)).withDensity (fun _ ↦ 1) :=
    withDensity_congr_ae hw₁_ae
  rw [holdsTwoDimPoincare_def]
  intro Klip f hf
  have h0 := (holdsTwoDimPoincare_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).1
    holdsTwoDimPoincare_sharp_snd_one Klip f hf
  simpa only [hwd_eq] using h0

/-- **Counterexample to Theorem 1's optimal constant equality `C₂ = K_{1,Φ}` at `p₂ = 1`
(`main.tex:105`)**: on `[0, 1] × [0, 1]` with `Φ = powerYoung 2`, unit Lebesgue measures, unit
weights, and `p₁ = p₂ = s₁ = 1`, the best constant `sInf {C₂ | ∃ C₁, HoldsTwoDimPoincare ...}`
is strictly smaller than `poincareConstOne Φ volume volume (fun _ ↦ 1) 0 1` (`≤ (1/2) K_{1,Φ}`). -/
theorem bestConst2_at_one_lt_poincareConstOne :
    0 < poincareConstOne (powerYoung 2) volume volume (fun _ ↦ 1) 0 1 ∧
      poincareConstOne (powerYoung 2) volume volume (fun _ ↦ 1) 0 1 < ⊤ ∧
      sInf {C₂ : ℝ≥0∞ | ∃ C₁, HoldsTwoDimPoincare (powerYoung 2) volume volume volume volume
        (fun _ ↦ 1) (fun _ ↦ 1) 1 1 1 0 1 0 1 C₁ C₂} <
        poincareConstOne (powerYoung 2) volume volume (fun _ ↦ 1) 0 1 := by
  set K := poincareConstOne (powerYoung 2) volume volume (fun _ ↦ 1) 0 1
  have hK_pos : 0 < K := poincareConstOne_powerYoung_two_unit_pos
  have hK_top : K < ⊤ := poincareConstOne_powerYoung_two_unit_le_one.trans_lt ENNReal.one_lt_top
  refine ⟨hK_pos, hK_top, ?_⟩
  have hle : sInf {C₂ : ℝ≥0∞ | ∃ C₁, HoldsTwoDimPoincare (powerYoung 2) volume volume volume volume
      (fun _ ↦ 1) (fun _ ↦ 1) 1 1 1 0 1 0 1 C₁ C₂} ≤
      ENNReal.ofReal (1 / 2) * K :=
    sInf_le ⟨K, holdsTwoDimPoincare_sharp_snd_one⟩
  exact hle.trans_lt (by
    simpa only [one_mul] using
      ENNReal.mul_lt_mul_left hK_pos.ne' hK_top.ne (ENNReal.ofReal_lt_one.2 (by norm_num)))

/-- **Counterexample to Theorem 1's optimal constant equality `C₁ = K_{1,Φ}` at `p₁ = 1`
(`main.tex:105`)**: perturbing the measurable weight `w₁` at the single point `x = 1/2`
(`w₁(1/2) = 1/100`, `w₁(x) = 1` elsewhere) leaves `(volume.restrict (Ioo 0 1)).withDensity w₁`
unchanged while inflating the pointwise constant `K_{1,Φ}` above `50`, so
`sInf {C₁ | ∃ C₂, HoldsTwoDimPoincare ...} ≤ 1 < 50 ≤ poincareConstOne Φ μ₁ ν₁ w₁ 0 1`. -/
theorem bestConst1_at_one_lt_poincareConstOne :
    let w₁ : ℝ → ℝ≥0∞ := fun x ↦ if x = 1 / 2 then ENNReal.ofReal (1 / 100) else 1
    Measurable w₁ ∧
      sInf {C₁ : ℝ≥0∞ | ∃ C₂, HoldsTwoDimPoincare (powerYoung 2) volume volume volume volume
        w₁ (fun _ ↦ 1) 1 1 1 0 1 0 1 C₁ C₂} ≤ 1 ∧
      50 ≤ poincareConstOne (powerYoung 2) volume volume w₁ 0 1 ∧
      sInf {C₁ : ℝ≥0∞ | ∃ C₂, HoldsTwoDimPoincare (powerYoung 2) volume volume volume volume
        w₁ (fun _ ↦ 1) 1 1 1 0 1 0 1 C₁ C₂} <
        poincareConstOne (powerYoung 2) volume volume w₁ 0 1 := by
  intro w₁
  have hw₁_meas : Measurable w₁ :=
    Measurable.ite (measurableSet_singleton _) measurable_const measurable_const
  have hw₁_ae : w₁ =ᵐ[volume.restrict (Ioo 0 1)] fun _ ↦ 1 := by
    have hne : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), x ≠ (1 / 2 : ℝ) := by
      rw [ae_iff]; simp [measure_singleton]
    exact hne.mono fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hx
  set K := poincareConstOne (powerYoung 2) volume volume (fun _ ↦ 1) 0 1
  have hsInf_le1 :
      sInf {C₁ : ℝ≥0∞ | ∃ C₂, HoldsTwoDimPoincare (powerYoung 2) volume volume volume volume
        w₁ (fun _ ↦ 1) 1 1 1 0 1 0 1 C₁ C₂} ≤ 1 :=
    (sInf_le (s := {C₁ : ℝ≥0∞ | ∃ C₂,
      HoldsTwoDimPoincare (powerYoung 2) volume volume volume volume
        w₁ (fun _ ↦ 1) 1 1 1 0 1 0 1 C₁ C₂})
      ⟨ENNReal.ofReal (1 / 2) * K, holdsTwoDimPoincare_of_ae_unit_fst hw₁_ae⟩).trans
      poincareConstOne_powerYoung_two_unit_le_one
  have hK_ge50 : 50 ≤ poincareConstOne (powerYoung 2) volume volume w₁ 0 1 := by
    rw [poincareConstOne_def, volume_Icc_zero_one, inv_one, one_mul]
    refine le_trans ?_ (le_iSup₂ (f := fun x (_ : x ∈ Ioo (0 : ℝ) 1) ↦
      eLuxemburgNorm (powerYoung 2) (oneDimPoincareKernel volume 0 1 x)
        (volume.restrict (Icc 0 1)) / w₁ x) (1 / 2 : ℝ) (by norm_num))
    have hw_half : w₁ (1 / 2) = ENNReal.ofReal (1 / 100) :=
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    rw [hw_half, kernel_half_norm_powerYoung_two, div_eq_mul_inv,
      ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  exact ⟨hw₁_meas, hsInf_le1, hK_ge50, hsInf_le1.trans_lt (lt_of_lt_of_le (by norm_num) hK_ge50)⟩

/-- **Counterexample to pointwise `K_{1,Φ} = \widetilde{K}_{1,Φ} < ∞` in Theorem 2 (`main.tex:30-42,
127`)**: for the measurable weight `w₁(x) = if x = 1/2 then 0 else 1` on `[0, 1] × [0, 1]`,
`HoldsTwoDimPoincare` holds with finite constants `C₁, C₂ < ∞` and `poincareConstOneEss < ∞`,
whereas the pointwise supremum `poincareTildeConst Φ μ₁ ν₁ w₁ 1 0 1 = ⊤`. -/
theorem two_dim_necessity_pointwise_constOne_unsound :
    let w₁ : ℝ → ℝ≥0∞ := fun x ↦ if x = 1 / 2 then 0 else 1
    let K := poincareConstOne (powerYoung 2) volume volume (fun _ ↦ 1) 0 1
    Measurable w₁ ∧ K ≠ ⊤ ∧
      HoldsTwoDimPoincare (powerYoung 2) volume volume volume volume w₁ (fun _ ↦ 1)
        1 1 1 0 1 0 1 K (ENNReal.ofReal (1 / 2) * K) ∧
      poincareConstOneEss (powerYoung 2) volume volume w₁ 0 1 < ⊤ ∧
      poincareTildeConst (powerYoung 2) volume volume w₁ 1 0 1 = ⊤ := by
  intro w₁ K
  have hΦ := isInvertibleYoung_powerYoung (p := 2) (by norm_num)
  have hw₁_meas : Measurable w₁ :=
    Measurable.ite (measurableSet_singleton _) measurable_const measurable_const
  have hw₁_ae : w₁ =ᵐ[volume.restrict (Ioo 0 1)] fun _ ↦ 1 := by
    have hne : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), x ≠ (1 / 2 : ℝ) := by
      rw [ae_iff]; simp [measure_singleton]
    exact hne.mono fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hx
  have hK_top : K ≠ ⊤ :=
    (poincareConstOne_powerYoung_two_unit_le_one.trans_lt ENNReal.one_lt_top).ne
  have hholds := holdsTwoDimPoincare_of_ae_unit_fst hw₁_ae
  have hess_lt : poincareConstOneEss (powerYoung 2) volume volume w₁ 0 1 < ⊤ :=
    two_dim_necessity_first_var_one_ess hΦ le_rfl le_rfl (by norm_num : (0 : ℝ) < 1)
      (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc])
      (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc])
      (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc])
      (by simp [Real.volume_Icc]) hw₁_meas.aemeasurable hK_top hholds
  have hpt_top : poincareTildeConst (powerYoung 2) volume volume w₁ 1 0 1 = ⊤ := by
    rw [poincareTildeConst_one, poincareConstOne_def, volume_Icc_zero_one, inv_one, one_mul,
      eq_top_iff]
    refine le_trans ?_ (le_iSup₂ (f := fun x (_ : x ∈ Ioo (0 : ℝ) 1) ↦
      eLuxemburgNorm (powerYoung 2) (oneDimPoincareKernel volume 0 1 x)
        (volume.restrict (Icc 0 1)) / w₁ x) (1 / 2 : ℝ) (by norm_num))
    have hw_half : w₁ (1 / 2) = 0 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    rw [hw_half, kernel_half_norm_powerYoung_two, ENNReal.div_zero (by positivity)]
  exact ⟨hw₁_meas, hK_top, hholds, hess_lt, hpt_top⟩

end PoincareOneCounterexamples

end Papers.arxiv_2409_19102
