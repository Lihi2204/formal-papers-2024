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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Non-Degenerate Two-Dimensional Product-Space Witnesses

This module constructs concrete, non-degenerate instances of the main theorems in
Lucas Yong, *"Weighted Orlicz-Poincaré inequalities in product spaces"* (`arXiv:2409.19102`,
`main.tex`), verifying that all hypotheses of
`Papers.«arxiv-2409.19102».two_dim_sufficiency`,
`Papers.«arxiv-2409.19102».two_dim_bestConst1_le`,
`Papers.«arxiv-2409.19102».two_dim_bestConst2_le`, and
`Papers.«arxiv-2409.19102».two_dim_necessity` hold jointly on genuine two-dimensional product
domains with non-constant functions and non-homogeneous Young functions:

* `Papers.«arxiv-2409.19102».witness_two_dim_mixed_exponents`: on `[0, 1] × [0, 2]` with
  Lebesgue measures, unit weights, `Φ = powerYoung 2`, mixed exponents `(p₁, p₂, s₁) = (1, 2, 2)`,
  and `f(x₁, x₂) = 2 x₁ + 3 x₂`, all hypotheses of `two_dim_sufficiency` and `two_dim_necessity`
  hold jointly, and `0 < LHS ≤ RHS < ⊤`.
* `Papers.«arxiv-2409.19102».witness_two_dim_quarticPlusQuad`: on `[0, 1] × [0, 2]` with the
  non-homogeneous submultiplicative Young function `quarticPlusQuadYoung` (`t ↦ t⁴ + t²`),
  `(p₁, p₂, s₁) = (2, 2, 2)`, and `f(x₁, x₂) = 2 x₁ + 3 x₂`, all hypotheses of
  `two_dim_sufficiency`, `two_dim_bestConst1_le`, and `two_dim_bestConst2_le` hold jointly.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.19102`, Section 1):
* Theorem 1 (`\label{thm:two_dim_sufficiency}`, L92–110): instantiated in
  `Papers.«arxiv-2409.19102».witness_two_dim_mixed_exponents` and
  `Papers.«arxiv-2409.19102».witness_two_dim_quarticPlusQuad`.
* Equation (1) (`\label{eq:two_dim_poincare}`, L121–125) and Theorem 2
  (`\label{thm:two_dim_necessity}`, L129–139): instantiated in
  `Papers.«arxiv-2409.19102».witness_two_dim_mixed_exponents`.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2409_19102

/-- The non-homogeneous Young function `Φ(t) = t⁴ + t²` on `ℝ≥0`, which is invertible,
submultiplicative, and satisfies `t ↦ Φ(t^{1/2}) = t² + t` convex on `[0, ∞)`. -/
def quarticPlusQuadYoung (t : ℝ≥0) : ℝ≥0∞ := powerYoung 4 t + powerYoung 2 t

/-- Definitional unfolding of `Papers.«arxiv-2409.19102».quarticPlusQuadYoung`. -/
theorem quarticPlusQuadYoung_def (t : ℝ≥0) :
    quarticPlusQuadYoung t = powerYoung 4 t + powerYoung 2 t := (rfl)

section WitnessHelpers

private lemma volume_Icc_le_length {a b s t : ℝ} (hs : a ≤ s) (ht : t ≤ b) :
    volume (Icc s t) ≤ ENNReal.ofReal (b - a) := by
  rcases le_or_gt s t with hst | hst
  · rw [Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · simp [Icc_eq_empty_of_lt hst]

private lemma isInvertibleYoung_quarticPlusQuadYoung :
    IsInvertibleYoung quarticPlusQuadYoung := by
  have h4 := isInvertibleYoung_powerYoung (p := 4) (by norm_num)
  have h2 := isInvertibleYoung_powerYoung (p := 2) (by norm_num)
  refine isInvertibleYoung_iff.2 ⟨isYoungFunction_iff.2 ⟨by simp [quarticPlusQuadYoung_def], ?_, ?_,
      ⟨⟨1, zero_lt_one, by simp [quarticPlusQuadYoung_def]⟩,
        ⟨1, by simp [quarticPlusQuadYoung_def]⟩⟩⟩, ?_, ?_⟩
  · intro a b t₁ t₂ ht
    have c4 := h4.isYoungFunction.convex_le (a := a) (b := b) ht
    have c2 := h2.isYoungFunction.convex_le (a := a) (b := b) ht
    simp only [quarticPlusQuadYoung_def]
    calc powerYoung 4 (t₁ * a + t₂ * b) + powerYoung 2 (t₁ * a + t₂ * b)
        ≤ ((t₁ : ℝ≥0∞) * powerYoung 4 a + (t₂ : ℝ≥0∞) * powerYoung 4 b) +
            ((t₁ : ℝ≥0∞) * powerYoung 2 a + (t₂ : ℝ≥0∞) * powerYoung 2 b) := add_le_add c4 c2
      _ = (t₁ : ℝ≥0∞) * (powerYoung 4 a + powerYoung 2 a) +
            (t₂ : ℝ≥0∞) * (powerYoung 4 b + powerYoung 2 b) := by ring
  · intro x
    exact (h4.isYoungFunction.continuousWithinAt_Iic x).add
      (h2.isYoungFunction.continuousWithinAt_Iic x)
  · intro t; exact ENNReal.add_lt_top.2 ⟨h4.lt_top t, h2.lt_top t⟩
  · intro t ht; exact lt_of_lt_of_le (h4.pos_of_pos ht) le_self_add

private lemma isSubmultiplicativeYoung_quarticPlusQuadYoung :
    IsSubmultiplicativeYoung quarticPlusQuadYoung := isSubmultiplicativeYoung_iff.2 fun s t ↦ by
  simp only [quarticPlusQuadYoung_def, powerYoung_apply, ENNReal.coe_mul,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  calc (s : ℝ≥0∞) ^ (4 : ℝ) * (t : ℝ≥0∞) ^ (4 : ℝ) +
        (s : ℝ≥0∞) ^ (2 : ℝ) * (t : ℝ≥0∞) ^ (2 : ℝ)
      ≤ ((s : ℝ≥0∞) ^ (4 : ℝ) * (t : ℝ≥0∞) ^ (4 : ℝ) +
          (s : ℝ≥0∞) ^ (4 : ℝ) * (t : ℝ≥0∞) ^ (2 : ℝ)) +
          ((s : ℝ≥0∞) ^ (2 : ℝ) * (t : ℝ≥0∞) ^ (4 : ℝ) +
          (s : ℝ≥0∞) ^ (2 : ℝ) * (t : ℝ≥0∞) ^ (2 : ℝ)) :=
        add_le_add le_self_add le_add_self
    _ = ((s : ℝ≥0∞) ^ (4 : ℝ) + (s : ℝ≥0∞) ^ (2 : ℝ)) *
          ((t : ℝ≥0∞) ^ (4 : ℝ) + (t : ℝ≥0∞) ^ (2 : ℝ)) := by ring

private lemma poincareConst_powerYoung_two_one_lt_top {a b : ℝ} (hab : a < b) :
    poincareConst (powerYoung 2) volume volume (fun _ ↦ 1) 1 a b ≠ ⊤ := by
  rw [poincareConst_one, poincareConstOne_def]
  have hba0 : 0 < b - a := sub_pos.2 hab
  have hvol_pos : 0 < volume (Icc a b) := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.2 hba0
  have hvol_top : volume (Icc a b) ≠ ⊤ := by simp [Real.volume_Icc]
  have hker_le : ∀ x ∈ Ioo a b,
      eLuxemburgNorm (powerYoung 2) (oneDimPoincareKernel volume a b x)
        (volume.restrict (Icc a b)) ≤
      ENNReal.ofReal (2 * (b - a)) * volume (Icc a b) ^ (1 / 2 : ℝ) := by
    intro x hx
    have hae : ∀ᵐ y ∂(volume.restrict (Icc a b)),
        ‖oneDimPoincareKernel volume a b x y‖₊ ≤ ‖2 * (b - a)‖₊ := by
      refine ae_of_all _ fun y ↦ ?_
      rw [← ENNReal.coe_le_coe, ← eNorm_eq_nnNorm, ← eNorm_eq_nnNorm]
      calc ‖oneDimPoincareKernel volume a b x y‖ₑ
          ≤ volume (Icc a x) + volume (Icc x b) :=
            enorm_oneDimPoincareKernel_le (Ioo_subset_Icc_self hx) hvol_top
        _ ≤ volume (Icc a b) + volume (Icc a b) :=
            add_le_add (measure_mono (Icc_subset_Icc_right hx.2.le))
              (measure_mono (Icc_subset_Icc_left hx.1.le))
        _ = ENNReal.ofReal (2 * (b - a)) := by
            rw [Real.volume_Icc, ← two_mul, ← ENNReal.ofReal_ofNat 2,
              ← ENNReal.ofReal_mul (by norm_num)]
        _ = ‖2 * (b - a)‖ₑ := by
            rw [Real.eNorm_eq_ofReal (by positivity)]
    have hmono : eLuxemburgNorm (powerYoung 2) (oneDimPoincareKernel volume a b x)
        (volume.restrict (Icc a b)) ≤
        eLuxemburgNorm (powerYoung 2) (fun _ : ℝ ↦ 2 * (b - a)) (volume.restrict (Icc a b)) :=
      eLuxemburgNorm_mono_ae (isYoungFunction_powerYoung (p := 2) (by norm_num)).monotone hae
    refine hmono.trans_eq ?_
    rw [eLuxemburgNorm_powerYoung (by norm_num : (1 : ℝ) ≤ 2) aestronglyMeasurable_const,
      eLpNorm_const' (c := 2 * (b - a)) (p := ENNReal.ofReal 2)
        (ENNReal.ofReal_pos.2 (by norm_num)).ne' ENNReal.ofReal_ne_top,
      Measure.restrict_apply_univ, Real.eNorm_eq_ofReal (by positivity),
      ENNReal.toReal_ofReal (by norm_num)]
  have hbound :
      (⨆ x ∈ Ioo a b,
        eLuxemburgNorm (powerYoung 2) (oneDimPoincareKernel volume a b x)
          (volume.restrict (Icc a b)) / 1) ≤
      ENNReal.ofReal (2 * (b - a)) * volume (Icc a b) ^ (1 / 2 : ℝ) := by
    refine iSup₂_le fun x hx ↦ ?_
    simpa only [div_one] using hker_le x hx
  have htop : (volume (Icc a b))⁻¹ *
      (⨆ x ∈ Ioo a b,
        eLuxemburgNorm (powerYoung 2) (oneDimPoincareKernel volume a b x)
          (volume.restrict (Icc a b)) / 1) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 hvol_pos)
      (hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hvol_top)))
  exact htop.ne

private lemma poincareConst_powerYoung_two_two_lt_top {a b : ℝ} (hab : a < b) :
    poincareConst (powerYoung 2) volume volume (fun _ ↦ 1) 2 a b ≠ ⊤ := by
  rw [poincareConst_powerYoung_eq_tilde (by norm_num) volume volume (fun _ ↦ 1) 2 a b,
    poincareTildeConst_of_one_lt (by norm_num : (1 : ℝ) < 2),
    poincareTildeLeftConst_def, poincareTildeRightConst_def]
  have hba0 : 0 < b - a := sub_pos.2 hab
  have hvol_pos : 0 < volume (Icc a b) := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.2 hba0
  have hq : (2 : ℝ) / (2 - 1) = 2 := by norm_num
  have h1_lt :
      (volume (Icc a b))⁻¹ *
        (⨆ x ∈ Ioo a b, (youngInvENN (powerYoung 2) (volume (Icc x b))⁻¹)⁻¹ *
          (∫⁻ t in Ioo a x,
            volume (Icc a t) ^ (2 : ℝ) * (1 : ℝ≥0∞) ^ ((1 : ℝ) - 2)) ^ (1 / 2 : ℝ)) < ⊤ := by
    refine ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 hvol_pos) ?_
    have hsup :
        (⨆ x ∈ Ioo a b, (youngInvENN (powerYoung 2) (volume (Icc x b))⁻¹)⁻¹ *
          (∫⁻ t in Ioo a x,
            volume (Icc a t) ^ (2 : ℝ) * (1 : ℝ≥0∞) ^ ((1 : ℝ) - 2)) ^ (1 / 2 : ℝ)) ≤
        ENNReal.ofReal (b - a) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal (b - a) ^ (2 : ℝ) * ENNReal.ofReal (b - a)) ^ (1 / 2 : ℝ) := by
      refine iSup₂_le fun x hx ↦ ?_
      rw [youngInvENN_powerYoung (by norm_num), ENNReal.inv_rpow, inv_inv]
      refine mul_le_mul'
        (ENNReal.rpow_le_rpow (volume_Icc_le_length hx.1.le le_rfl) (by norm_num)) ?_
      refine ENNReal.rpow_le_rpow ?_ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      calc ∫⁻ t in Ioo a x, volume (Icc a t) ^ (2 : ℝ) * (1 : ℝ≥0∞) ^ ((1 : ℝ) - 2)
          ≤ ∫⁻ _ in Ioo a x, ENNReal.ofReal (b - a) ^ (2 : ℝ) := by
            refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
            simp only [ENNReal.one_rpow, mul_one]
            exact ENNReal.rpow_le_rpow
              (volume_Icc_le_length le_rfl (ht.2.le.trans hx.2.le)) (by norm_num)
        _ = ENNReal.ofReal (b - a) ^ (2 : ℝ) * volume (Ioo a x) := by
            rw [lintegral_const, Measure.restrict_apply_univ]
        _ ≤ ENNReal.ofReal (b - a) ^ (2 : ℝ) * ENNReal.ofReal (b - a) := by
            refine mul_le_mul_of_nonneg_left ?_ zero_le
            rw [Real.volume_Ioo]
            exact ENNReal.ofReal_le_ofReal (by linarith [hx.2])
    exact hsup.trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
        (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
          ENNReal.ofReal_lt_top).ne))
  have h2_lt :
      (volume (Icc a b))⁻¹ *
        (⨆ x ∈ Ioo a b, (youngInvENN (powerYoung 2) (volume (Icc a x))⁻¹)⁻¹ *
          (∫⁻ t in Ioo x b,
            volume (Icc t b) ^ (2 : ℝ) * (1 : ℝ≥0∞) ^ ((1 : ℝ) - 2)) ^ (1 / 2 : ℝ)) < ⊤ := by
    refine ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 hvol_pos) ?_
    have hsup :
        (⨆ x ∈ Ioo a b, (youngInvENN (powerYoung 2) (volume (Icc a x))⁻¹)⁻¹ *
          (∫⁻ t in Ioo x b,
            volume (Icc t b) ^ (2 : ℝ) * (1 : ℝ≥0∞) ^ ((1 : ℝ) - 2)) ^ (1 / 2 : ℝ)) ≤
        ENNReal.ofReal (b - a) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal (b - a) ^ (2 : ℝ) * ENNReal.ofReal (b - a)) ^ (1 / 2 : ℝ) := by
      refine iSup₂_le fun x hx ↦ ?_
      rw [youngInvENN_powerYoung (by norm_num), ENNReal.inv_rpow, inv_inv]
      refine mul_le_mul'
        (ENNReal.rpow_le_rpow (volume_Icc_le_length le_rfl hx.2.le) (by norm_num)) ?_
      refine ENNReal.rpow_le_rpow ?_ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      calc ∫⁻ t in Ioo x b, volume (Icc t b) ^ (2 : ℝ) * (1 : ℝ≥0∞) ^ ((1 : ℝ) - 2)
          ≤ ∫⁻ _ in Ioo x b, ENNReal.ofReal (b - a) ^ (2 : ℝ) := by
            refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
            simp only [ENNReal.one_rpow, mul_one]
            exact ENNReal.rpow_le_rpow
              (volume_Icc_le_length (hx.1.le.trans ht.1.le) le_rfl) (by norm_num)
        _ = ENNReal.ofReal (b - a) ^ (2 : ℝ) * volume (Ioo x b) := by
            rw [lintegral_const, Measure.restrict_apply_univ]
        _ ≤ ENNReal.ofReal (b - a) ^ (2 : ℝ) * ENNReal.ofReal (b - a) := by
            refine mul_le_mul_of_nonneg_left ?_ zero_le
            rw [Real.volume_Ioo]
            exact ENNReal.ofReal_le_ofReal (by linarith [hx.1])
    exact hsup.trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
        (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
          ENNReal.ofReal_lt_top).ne))
  simp only [hq, one_div]
  exact (ENNReal.add_lt_top.2 ⟨by simpa [one_div] using h1_lt,
    by simpa [one_div] using h2_lt⟩).ne

private lemma inv_youngInvENN_quarticPlusQuad_le {y : ℝ≥0∞} (hy0 : 0 < y) (hy : y ≠ ⊤) :
    (youngInvENN quarticPlusQuadYoung y)⁻¹ ≤
      max ((2 * y⁻¹) ^ (1 / 2 : ℝ)) ((2 * y⁻¹) ^ (1 / 4 : ℝ)) := by
  have hq := isInvertibleYoung_quarticPlusQuadYoung
  have hy_pos : 0 < y.toReal := ENNReal.toReal_pos hy0.ne' hy
  rcases le_or_gt y 2 with hy2 | hy2
  · have hy_le1 : y.toReal / 2 ≤ 1 := by
      have : y.toReal ≤ 2 := ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using hy2)
      linarith
    let u : ℝ := (y.toReal / 2) ^ (1 / 2 : ℝ)
    have hu_nn : 0 ≤ u := by positivity
    have hu_pos : 0 < u := by positivity
    have hu_le1 : u ≤ 1 := Real.rpow_le_one (by positivity) hy_le1 (by norm_num)
    have hu2 : u ^ (2 : ℝ) = y.toReal / 2 := by
      dsimp only [u]; rw [← Real.rpow_mul (by positivity)]; norm_num
    have hle : quarticPlusQuadYoung (Real.toNNReal u) ≤ y := by
      rw [quarticPlusQuadYoung_def, powerYoung_apply, powerYoung_apply,
        ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hu_nn,
        ENNReal.ofReal_rpow_of_nonneg hu_nn (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg hu_nn (by norm_num)]
      have h4le2 : u ^ (4 : ℝ) ≤ u ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hu_pos hu_le1 (by norm_num)
      calc ENNReal.ofReal (u ^ (4 : ℝ)) + ENNReal.ofReal (u ^ (2 : ℝ))
          ≤ ENNReal.ofReal (u ^ (2 : ℝ)) + ENNReal.ofReal (u ^ (2 : ℝ)) :=
            add_le_add_left (ENNReal.ofReal_le_ofReal h4le2) _
        _ = ENNReal.ofReal (y.toReal / 2 + y.toReal / 2) := by
            rw [hu2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        _ = y := by
            rw [show y.toReal / 2 + y.toReal / 2 = y.toReal by ring, ENNReal.ofReal_toReal hy]
    have hinv_ge : ENNReal.ofReal u ≤ youngInvENN quarticPlusQuadYoung y := by
      have h1 := monotone_youngInvENN quarticPlusQuadYoung hle
      rwa [hq.youngInvENN_apply, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hu_nn] at h1
    have hrec : (youngInvENN quarticPlusQuadYoung y)⁻¹ ≤ (2 * y⁻¹) ^ (1 / 2 : ℝ) := by
      have h1 := ENNReal.inv_le_inv.2 hinv_ge
      have heq : (ENNReal.ofReal u)⁻¹ = (2 * y⁻¹) ^ (1 / 2 : ℝ) := by
        dsimp only [u]
        rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ← ENNReal.inv_rpow, ← ENNReal.ofReal_inv_of_pos (by positivity),
          show (y.toReal / 2)⁻¹ = 2 * y.toReal⁻¹ by ring,
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat 2,
          ENNReal.ofReal_inv_of_pos hy_pos, ENNReal.ofReal_toReal hy]
      rwa [heq] at h1
    exact hrec.trans (le_max_left _ _)
  · have hy_real : 2 < y.toReal := by
      have h1 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
      rw [h1] at hy2
      exact (ENNReal.ofReal_lt_iff_lt_toReal (by norm_num) hy).1 hy2
    let u : ℝ := (y.toReal / 2) ^ (1 / 4 : ℝ)
    have hu_nn : 0 ≤ u := by positivity
    have hu_pos : 0 < u := by positivity
    have hu_ge1 : 1 ≤ u := Real.one_le_rpow (by linarith) (by norm_num)
    have hu4 : u ^ (4 : ℝ) = y.toReal / 2 := by
      dsimp only [u]; rw [← Real.rpow_mul (by positivity)]; norm_num
    have hle : quarticPlusQuadYoung (Real.toNNReal u) ≤ y := by
      rw [quarticPlusQuadYoung_def, powerYoung_apply, powerYoung_apply,
        ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hu_nn,
        ENNReal.ofReal_rpow_of_nonneg hu_nn (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg hu_nn (by norm_num)]
      have h2le4 : u ^ (2 : ℝ) ≤ u ^ (4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hu_ge1 (by norm_num)
      calc ENNReal.ofReal (u ^ (4 : ℝ)) + ENNReal.ofReal (u ^ (2 : ℝ))
          ≤ ENNReal.ofReal (u ^ (4 : ℝ)) + ENNReal.ofReal (u ^ (4 : ℝ)) :=
            add_le_add_right (ENNReal.ofReal_le_ofReal h2le4) _
        _ = ENNReal.ofReal (y.toReal / 2 + y.toReal / 2) := by
            rw [hu4, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        _ = y := by
            rw [show y.toReal / 2 + y.toReal / 2 = y.toReal by ring, ENNReal.ofReal_toReal hy]
    have hinv_ge : ENNReal.ofReal u ≤ youngInvENN quarticPlusQuadYoung y := by
      have h1 := monotone_youngInvENN quarticPlusQuadYoung hle
      rwa [hq.youngInvENN_apply, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hu_nn] at h1
    have hrec : (youngInvENN quarticPlusQuadYoung y)⁻¹ ≤ (2 * y⁻¹) ^ (1 / 4 : ℝ) := by
      have h1 := ENNReal.inv_le_inv.2 hinv_ge
      have heq : (ENNReal.ofReal u)⁻¹ = (2 * y⁻¹) ^ (1 / 4 : ℝ) := by
        dsimp only [u]
        rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 4),
          ← ENNReal.inv_rpow, ← ENNReal.ofReal_inv_of_pos (by positivity),
          show (y.toReal / 2)⁻¹ = 2 * y.toReal⁻¹ by ring,
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat 2,
          ENNReal.ofReal_inv_of_pos hy_pos, ENNReal.ofReal_toReal hy]
      rwa [heq] at h1
    exact hrec.trans (le_max_right _ _)

private lemma poincareConst_quarticPlusQuad_two_lt_top {a b : ℝ} (hab : a < b) :
    poincareConst quarticPlusQuadYoung volume volume (fun _ ↦ 1) 2 a b ≠ ⊤ := by
  rw [poincareConst_of_one_lt (by norm_num : (1 : ℝ) < 2),
    poincareLeftConst_def, poincareRightConst_def]
  have hba0 : 0 < b - a := sub_pos.2 hab
  have hvol_pos : 0 < volume (Icc a b) := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.2 hba0
  have hq : (2 : ℝ) / (2 - 1) = 2 := by norm_num
  let B : ℝ≥0∞ := max ((2 * ENNReal.ofReal (b - a) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ))
    ((2 * ENNReal.ofReal (b - a) ^ (1 / 2 : ℝ)) ^ (1 / 4 : ℝ))
  have hB_top : B ≠ ⊤ := by
    refine max_ne_top ?_ ?_
    · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top))
    · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top))
  have h_fac : ∀ m : ℝ≥0∞, 0 < m → m ≤ ENNReal.ofReal (b - a) →
      (youngInvENN quarticPlusQuadYoung ((m ^ (1 / 2 : ℝ))⁻¹))⁻¹ ≤ B := by
    intro m hm0 hm_le
    have hm_top : m ≠ ⊤ := (hm_le.trans_lt ENNReal.ofReal_lt_top).ne
    have hm_half0 : 0 < (m ^ (1 / 2 : ℝ))⁻¹ :=
      ENNReal.inv_pos.2 (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hm_top)
    have hm_half_top : (m ^ (1 / 2 : ℝ))⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.2 (ENNReal.rpow_pos hm0 hm_top).ne'
    refine (inv_youngInvENN_quarticPlusQuad_le hm_half0 hm_half_top).trans ?_
    rw [inv_inv]
    exact max_le_max
      (ENNReal.rpow_le_rpow
        (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hm_le (by norm_num)) zero_le)
        (by norm_num))
      (ENNReal.rpow_le_rpow
        (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hm_le (by norm_num)) zero_le)
        (by norm_num))
  let Ibound : ℝ≥0∞ := (ENNReal.ofReal (b - a) ^ (2 : ℝ) * ENNReal.ofReal (b - a)) ^ (1 / 2 : ℝ)
  have hI_top : Ibound ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top)
  have h1_lt :
      (volume (Icc a b))⁻¹ *
        (⨆ x ∈ Ioo a b,
          (youngInvENN quarticPlusQuadYoung ((volume (Icc x b)) ^ (1 / 2 : ℝ))⁻¹)⁻¹ ^ 2 *
          (∫⁻ t in Ioo a x,
            volume (Icc a t) ^ (2 : ℝ) * (1 : ℝ≥0∞) ^ ((1 : ℝ) - 2)) ^ (1 / 2 : ℝ)) < ⊤ := by
    refine ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 hvol_pos) ?_
    have hsup :
        (⨆ x ∈ Ioo a b,
          (youngInvENN quarticPlusQuadYoung ((volume (Icc x b)) ^ (1 / 2 : ℝ))⁻¹)⁻¹ ^ 2 *
          (∫⁻ t in Ioo a x,
            volume (Icc a t) ^ (2 : ℝ) * (1 : ℝ≥0∞) ^ ((1 : ℝ) - 2)) ^ (1 / 2 : ℝ)) ≤
        B ^ 2 * Ibound := by
      refine iSup₂_le fun x hx ↦ ?_
      have hm0 : 0 < volume (Icc x b) := by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.2 (by linarith [hx.2])
      refine mul_le_mul'
        (pow_le_pow_left' (h_fac _ hm0 (volume_Icc_le_length hx.1.le le_rfl)) 2) ?_
      refine ENNReal.rpow_le_rpow ?_ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      calc ∫⁻ t in Ioo a x, volume (Icc a t) ^ (2 : ℝ) * (1 : ℝ≥0∞) ^ ((1 : ℝ) - 2)
          ≤ ∫⁻ _ in Ioo a x, ENNReal.ofReal (b - a) ^ (2 : ℝ) := by
            refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
            simp only [ENNReal.one_rpow, mul_one]
            exact ENNReal.rpow_le_rpow
              (volume_Icc_le_length le_rfl (ht.2.le.trans hx.2.le)) (by norm_num)
        _ = ENNReal.ofReal (b - a) ^ (2 : ℝ) * volume (Ioo a x) := by
            rw [lintegral_const, Measure.restrict_apply_univ]
        _ ≤ ENNReal.ofReal (b - a) ^ (2 : ℝ) * ENNReal.ofReal (b - a) := by
            refine mul_le_mul_of_nonneg_left ?_ zero_le
            rw [Real.volume_Ioo]
            exact ENNReal.ofReal_le_ofReal (by linarith [hx.2])
    exact hsup.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top hB_top.lt_top) hI_top.lt_top)
  have h2_lt :
      (volume (Icc a b))⁻¹ *
        (⨆ x ∈ Ioo a b,
          (youngInvENN quarticPlusQuadYoung ((volume (Icc a x)) ^ (1 / 2 : ℝ))⁻¹)⁻¹ ^ 2 *
          (∫⁻ t in Ioo x b,
            volume (Icc t b) ^ (2 : ℝ) * (1 : ℝ≥0∞) ^ ((1 : ℝ) - 2)) ^ (1 / 2 : ℝ)) < ⊤ := by
    refine ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 hvol_pos) ?_
    have hsup :
        (⨆ x ∈ Ioo a b,
          (youngInvENN quarticPlusQuadYoung ((volume (Icc a x)) ^ (1 / 2 : ℝ))⁻¹)⁻¹ ^ 2 *
          (∫⁻ t in Ioo x b,
            volume (Icc t b) ^ (2 : ℝ) * (1 : ℝ≥0∞) ^ ((1 : ℝ) - 2)) ^ (1 / 2 : ℝ)) ≤
        B ^ 2 * Ibound := by
      refine iSup₂_le fun x hx ↦ ?_
      have hm0 : 0 < volume (Icc a x) := by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.2 (by linarith [hx.1])
      refine mul_le_mul'
        (pow_le_pow_left' (h_fac _ hm0 (volume_Icc_le_length le_rfl hx.2.le)) 2) ?_
      refine ENNReal.rpow_le_rpow ?_ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      calc ∫⁻ t in Ioo x b, volume (Icc t b) ^ (2 : ℝ) * (1 : ℝ≥0∞) ^ ((1 : ℝ) - 2)
          ≤ ∫⁻ _ in Ioo x b, ENNReal.ofReal (b - a) ^ (2 : ℝ) := by
            refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
            simp only [ENNReal.one_rpow, mul_one]
            exact ENNReal.rpow_le_rpow
              (volume_Icc_le_length (hx.1.le.trans ht.1.le) le_rfl) (by norm_num)
        _ = ENNReal.ofReal (b - a) ^ (2 : ℝ) * volume (Ioo x b) := by
            rw [lintegral_const, Measure.restrict_apply_univ]
        _ ≤ ENNReal.ofReal (b - a) ^ (2 : ℝ) * ENNReal.ofReal (b - a) := by
            refine mul_le_mul_of_nonneg_left ?_ zero_le
            rw [Real.volume_Ioo]
            exact ENNReal.ofReal_le_ofReal (by linarith [hx.1])
    exact hsup.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top hB_top.lt_top) hI_top.lt_top)
  simp only [hq, one_div]
  exact (ENNReal.add_lt_top.2 ⟨by simpa [one_div] using h1_lt,
    by simpa [one_div] using h2_lt⟩).ne

private lemma convexOn_quarticPlusQuad_sqrt :
    ConvexOn ℝ (Ici (0 : ℝ))
      (fun t : ℝ ↦ (quarticPlusQuadYoung (Real.toNNReal (t ^ (1 / 2 : ℝ)))).toReal) := by
  have h4 := convexOn_powerYoung_rpow_inv (p := 2) (q := 4) (by norm_num) (by norm_num)
  have h2 := convexOn_powerYoung_rpow_inv (p := 2) (q := 2) (by norm_num) le_rfl
  have heq : (fun t : ℝ ↦ (quarticPlusQuadYoung (Real.toNNReal (t ^ (1 / 2 : ℝ)))).toReal) =
      (fun t : ℝ ↦ (powerYoung 4 (Real.toNNReal (t ^ (1 / 2 : ℝ)))).toReal +
        (powerYoung 2 (Real.toNNReal (t ^ (1 / 2 : ℝ)))).toReal) := by
    ext t
    rw [quarticPlusQuadYoung_def,
      ENNReal.toReal_add ((isInvertibleYoung_powerYoung (p := 4) (by norm_num)).lt_top _).ne
        ((isInvertibleYoung_powerYoung (p := 2) (by norm_num)).lt_top _).ne]
  rw [heq]
  exact h4.add h2

private lemma linear2d_lipschitzWith :
    LipschitzWith 5 (fun p : ℝ × ℝ ↦ 2 * p.1 + 3 * p.2) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [Real.dist_eq, Prod.dist_eq]
  have h1 : |p.1 - q.1| ≤ max (dist p.1 q.1) (dist p.2 q.2) := by
    rw [← Real.dist_eq]; exact le_max_left _ _
  have h2 : |p.2 - q.2| ≤ max (dist p.1 q.1) (dist p.2 q.2) := by
    rw [← Real.dist_eq]; exact le_max_right _ _
  calc |2 * p.1 + 3 * p.2 - (2 * q.1 + 3 * q.2)|
      = |2 * (p.1 - q.1) + 3 * (p.2 - q.2)| := by ring_nf
    _ ≤ |2 * (p.1 - q.1)| + |3 * (p.2 - q.2)| := abs_add_le _ _
    _ = 2 * |p.1 - q.1| + 3 * |p.2 - q.2| := by
        rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num),
          abs_of_pos (show (0 : ℝ) < 3 by norm_num)]
    _ ≤ 2 * max (dist p.1 q.1) (dist p.2 q.2) + 3 * max (dist p.1 q.1) (dist p.2 q.2) := by
        gcongr
    _ = (5 : ℝ≥0) * max (dist p.1 q.1) (dist p.2 q.2) := by norm_num; ring

private lemma linear2d_rectAverage :
    rectAverage volume volume 0 1 0 2 (fun p : ℝ × ℝ ↦ 2 * p.1 + 3 * p.2) = 4 := by
  have hν₁ : volume (Icc (0 : ℝ) 1) ≠ ⊤ := by simp [Real.volume_Icc]
  have hν₂ : volume (Icc (0 : ℝ) 2) ≠ ⊤ := by simp [Real.volume_Icc]
  have hf_int : IntegrableOn (fun p : ℝ × ℝ ↦ 2 * p.1 + 3 * p.2) (boxSet 0 1 0 2)
      (volume.prod volume) := by
    rw [boxSet_def]
    exact (by fun_prop : Continuous fun p : ℝ × ℝ ↦ 2 * p.1 + 3 * p.2).continuousOn
      |>.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [rectAverage_eq_iterated hν₁ hν₂ hf_int]
  have hinner : ∀ y₁ : ℝ, ∫ y₂ in Icc (0 : ℝ) 2, (2 * y₁ + 3 * y₂) = 4 * y₁ + 6 := by
    intro y₁
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul (3 : ℝ) (fun y₂ : ℝ ↦ y₂),
      intervalIntegral.integral_const, smul_eq_mul, integral_id]
    norm_num; ring
  have houter : ∫ y₁ in Icc (0 : ℝ) 1, ((ENNReal.ofReal 2).toReal⁻¹ *
      ∫ y₂ in Icc (0 : ℝ) 2, (2 * y₁ + 3 * y₂)) = 4 := by
    simp_rw [hinner]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
    have heq : (fun y₁ : ℝ ↦ (2 : ℝ)⁻¹ * (4 * y₁ + 6)) = fun y₁ ↦ 2 * y₁ + 3 := by
      ext y₁; ring
    rw [heq, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul (2 : ℝ) (fun y₁ : ℝ ↦ y₁),
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hv1 : (volume.real (Icc (0 : ℝ) 1))⁻¹ = 1 := by
    simp [measureReal_def, Real.volume_Icc]
  have hv2 : (volume.real (Icc (0 : ℝ) 2))⁻¹ = (ENNReal.ofReal 2).toReal⁻¹ := by
    simp [measureReal_def, Real.volume_Icc]
  rw [hv1, one_mul, hv2, houter]

end WitnessHelpers

section MainWitnesses

/-- **Non-degenerate mixed-exponent 2D witness (`[0, 1] × [0, 2]`, `(p₁, p₂, s₁) = (1, 2, 2)`)**:
verifies that all hypotheses of `two_dim_sufficiency` and `two_dim_necessity` hold jointly for
`Φ = powerYoung 2`, Lebesgue measures `μᵢ = νᵢ = volume`, unit weights `wᵢ = 1`, and the
non-constant affine function `f(x₁, x₂) = 2 x₁ + 3 x₂`, with `0 < LHS ≤ RHS < ⊤` and
`poincareTildeConst < ⊤` in both variables. -/
theorem witness_two_dim_mixed_exponents :
    let Φ : ℝ≥0 → ℝ≥0∞ := powerYoung 2
    let μ₁ : Measure ℝ := volume
    let μ₂ : Measure ℝ := volume
    let ν₁ : Measure ℝ := volume
    let ν₂ : Measure ℝ := volume
    let w₁ : ℝ → ℝ≥0∞ := fun _ ↦ 1
    let w₂ : ℝ → ℝ≥0∞ := fun _ ↦ 1
    let f : ℝ × ℝ → ℝ := fun p ↦ 2 * p.1 + 3 * p.2
    let lhs := eLuxemburgNorm Φ (fun p : ℝ × ℝ ↦ f p - rectAverage ν₁ ν₂ 0 1 0 2 f)
      ((μ₁.restrict (Icc 0 1)).prod (μ₂.restrict (Icc 0 2)))
    let rhs := twoDimSufficiencyConst Φ μ₁ ν₁ w₁ 1 0 1 *
        eMixedOrliczNorm (powerYoung 1) Φ (partialDerivX1 f)
          ((volume.restrict (Ioo 0 1)).withDensity w₁) (μ₂.restrict (Icc 0 2)) +
      twoDimSecondTermFactor Φ μ₁ ν₁ 2 0 1 *
        twoDimSufficiencyConst Φ μ₂ ν₂ w₂ 2 0 2 *
        eMixedOrliczNormSwap (powerYoung 2) (powerYoung 2) (partialDerivX2 f)
          (ν₁.restrict (Icc 0 1)) ((volume.restrict (Ioo 0 2)).withDensity w₂)
    0 < lhs ∧ lhs ≤ rhs ∧ rhs < ⊤ ∧
      poincareConstOneEss Φ μ₁ ν₁ w₁ 0 1 < ⊤ ∧
      poincareTildeConst Φ μ₁ ν₁ w₁ 1 0 1 < ⊤ ∧
      poincareTildeConst Φ μ₂ ν₂ w₂ 2 0 2 < ⊤ := by
  intro Φ μ₁ μ₂ ν₁ ν₂ w₁ w₂ f lhs rhs
  have hΦ := isInvertibleYoung_powerYoung (p := 2) (by norm_num)
  have hsub := isSubmultiplicativeYoung_powerYoung (p := 2) (by norm_num)
  have hconv₁ := convexOn_powerYoung_rpow_inv (p := 1) (q := 2) le_rfl (by norm_num)
  have hconv₂ := convexOn_powerYoung_rpow_inv (p := 2) (q := 2) (by norm_num) le_rfl
  have hμ₁ : μ₁ (Icc (0 : ℝ) 1) ≠ ⊤ := by simp [μ₁, Real.volume_Icc]
  have hμ₂ : μ₂ (Icc (0 : ℝ) 2) ≠ ⊤ := by simp [μ₂, Real.volume_Icc]
  have hν₁0 : 0 < ν₁ (Icc (0 : ℝ) 1) := by
    simp only [ν₁, Real.volume_Icc]; exact ENNReal.ofReal_pos.2 (by norm_num)
  have hν₁ : ν₁ (Icc (0 : ℝ) 1) ≠ ⊤ := by simp [ν₁, Real.volume_Icc]
  have hν₂0 : 0 < ν₂ (Icc (0 : ℝ) 2) := by
    simp only [ν₂, Real.volume_Icc]; exact ENNReal.ofReal_pos.2 (by norm_num)
  have hν₂ : ν₂ (Icc (0 : ℝ) 2) ≠ ⊤ := by simp [ν₂, Real.volume_Icc]
  have hK₁ : poincareConst Φ μ₁ ν₁ w₁ 1 0 1 ≠ ⊤ :=
    poincareConst_powerYoung_two_one_lt_top (by norm_num)
  have hK₂ : poincareConst Φ μ₂ ν₂ w₂ 2 0 2 ≠ ⊤ :=
    poincareConst_powerYoung_two_two_lt_top (by norm_num)
  have hsuff : lhs ≤ rhs :=
    two_dim_sufficiency hΦ hsub le_rfl (by norm_num) (by norm_num) hconv₁ hconv₂
      (by norm_num) (by norm_num) hμ₁ hμ₂ hν₁0 hν₁ hν₂0 hν₂
      aemeasurable_const (ae_of_all _ fun _ ↦ ENNReal.one_ne_top)
      aemeasurable_const (ae_of_all _ fun _ ↦ ENNReal.one_ne_top)
      hK₁ hK₂ linear2d_lipschitzWith.lipschitzOnWith
  have hC₁_top : twoDimSufficiencyConst Φ μ₁ ν₁ w₁ 1 0 1 ≠ ⊤ := by
    rw [twoDimSufficiencyConst_one, ← poincareConst_one]; exact hK₁
  have hC₂_top : twoDimSufficiencyConst Φ μ₂ ν₂ w₂ 2 0 2 ≠ ⊤ := by
    rw [twoDimSufficiencyConst_of_one_lt (by norm_num : (1 : ℝ) < 2)]
    exact ENNReal.mul_ne_top (poincareC0_lt_top hΦ).ne hK₂
  have hholds : HoldsTwoDimPoincare Φ μ₁ μ₂ ν₁ ν₂ w₁ w₂ 1 2 2 0 1 0 2
      (twoDimSufficiencyConst Φ μ₁ ν₁ w₁ 1 0 1)
      (twoDimSufficiencyConst Φ μ₂ ν₂ w₂ 2 0 2) :=
    (holdsTwoDimPoincare_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2 fun Klip g hg ↦
      two_dim_sufficiency (s₁ := 2) hΦ hsub le_rfl (by norm_num) (by norm_num) hconv₁ hconv₂
        (by norm_num) (by norm_num) hμ₁ hμ₂ hν₁0 hν₁ hν₂0 hν₂
        aemeasurable_const (ae_of_all _ fun _ ↦ ENNReal.one_ne_top)
        aemeasurable_const (ae_of_all _ fun _ ↦ ENNReal.one_ne_top)
        hK₁ hK₂ hg
  have hnec := two_dim_necessity (p₁ := 1) (p₂ := 2) (s₁ := 2) hΦ le_rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hν₁0 hμ₁ hν₂0 hμ₂ hν₁0 hν₁ hν₂0 hν₂
    aemeasurable_const aemeasurable_const hC₁_top hC₂_top hholds
  have hnec₁_ess : poincareConstOneEss Φ μ₁ ν₁ w₁ 0 1 < ⊤ := by
    simpa only [↓reduceIte] using hnec.1
  have hnec₂ : poincareTildeConst Φ μ₂ ν₂ w₂ 2 0 2 < ⊤ := by
    simpa only [show ¬((2 : ℝ) = 1) by norm_num, ↓reduceIte] using hnec.2
  have hlhs_pos : 0 < lhs := by
    rw [pos_iff_ne_zero]
    intro hzero
    have hcont : Continuous fun p : ℝ × ℝ ↦ f p - rectAverage ν₁ ν₂ 0 1 0 2 f := by
      dsimp only [f]; fun_prop
    have hae : ∀ᵐ p ∂((μ₁.restrict (Icc 0 1)).prod (μ₂.restrict (Icc 0 2))),
        ‖f p - rectAverage ν₁ ν₂ 0 1 0 2 f‖ = 0 :=
      (eLuxemburgNorm_eq_zero_iff hΦ.isYoungFunction hcont.aestronglyMeasurable).1 hzero
    have hae0 : (fun p : ℝ × ℝ ↦ f p - rectAverage ν₁ ν₂ 0 1 0 2 f) =ᵐ[(μ₁.restrict (Icc 0 1)).prod
        (μ₂.restrict (Icc 0 2))] 0 :=
      hae.mono fun p hp ↦ norm_eq_zero.1 hp
    rw [linear2d_rectAverage] at hae0
    have hae_box : ∀ᵐ p ∂((volume.prod volume).restrict (boxSet 0 1 0 2)),
        (2 * p.1 + 3 * p.2 - 4 : ℝ) = 0 := by
      rw [← prod_restrict_boxSet]
      exact hae0
    let U : Set (ℝ × ℝ) :=
      {p : ℝ × ℝ | (0 : ℝ) < 2 * p.1 + 3 * p.2 - 4} ∩ (Ioo 0 1 ×ˢ Ioo 0 2)
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_Ioo.prod isOpen_Ioo)
    have hU_ne : U.Nonempty :=
      ⟨((1 / 2 : ℝ), (3 / 2 : ℝ)), ⟨by norm_num, ⟨⟨by norm_num, by norm_num⟩,
        ⟨by norm_num, by norm_num⟩⟩⟩⟩
    have hU_sub : U ⊆ boxSet 0 1 0 2 := by
      rintro p ⟨_, hp1, hp2⟩
      rw [boxSet_def]
      exact ⟨Ioo_subset_Icc_self hp1, Ioo_subset_Icc_self hp2⟩
    have hae_U : ∀ᵐ p ∂(volume.prod volume).restrict U, (2 * p.1 + 3 * p.2 - 4 : ℝ) = 0 :=
      ae_restrict_of_ae_restrict_of_subset hU_sub hae_box
    have hbot : ∀ᵐ _ ∂(volume.prod volume).restrict U, False := by
      filter_upwards [ae_restrict_mem hU_open.measurableSet, hae_U] with p hpU hp0
      have hp_pos : (0 : ℝ) < 2 * p.1 + 3 * p.2 - 4 := hpU.1
      linarith
    rw [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hbot
    exact (hU_open.measure_pos (volume.prod volume) hU_ne).ne' hbot
  have hrhs_lt : rhs < ⊤ := by
    have hdx1 : partialDerivX1 f = fun _ ↦ 2 := by
      ext p
      rw [partialDerivX1_apply]
      exact ((hasDerivAt_id p.1).const_mul 2 |>.add_const (3 * p.2)).deriv.trans (by ring)
    have hdx2 : partialDerivX2 f = fun _ ↦ 3 := by
      ext p
      rw [partialDerivX2_apply]
      exact ((hasDerivAt_id p.2).const_mul 3 |>.const_add (2 * p.1)).deriv.trans (by ring)
    have hm1_top : eMixedOrliczNorm (powerYoung 1) Φ (partialDerivX1 f)
        ((volume.restrict (Ioo 0 1)).withDensity w₁) (μ₂.restrict (Icc 0 2)) ≠ ⊤ := by
      rw [hdx1, repeated_norm_lp_phi_eq le_rfl Φ aemeasurable_const.aestronglyMeasurable]
      have hwd : (volume.restrict (Ioo (0 : ℝ) 1)).withDensity w₁ = volume.restrict (Ioo 0 1) := by
        simp [w₁]
      rw [hwd]
      have hconst : (fun _ : ℝ ↦ eLpNorm (fun _ : ℝ ↦ (2 : ℝ)) (ENNReal.ofReal 1)
          (volume.restrict (Ioo 0 1))) =
          fun _ : ℝ ↦ (2 * volume (Ioo (0 : ℝ) 1)) * ‖(1 : ℝ)‖ₑ := by
        ext _
        rw [eLpNorm_const' (c := (2 : ℝ)) (p := ENNReal.ofReal 1)
          (ENNReal.ofReal_pos.2 (by norm_num)).ne' ENNReal.ofReal_ne_top,
          Real.eNorm_eq_ofReal (by norm_num), ENNReal.ofReal_ofNat 2, ENNReal.ofReal_one]
        simp
      rw [hconst, eLuxemburgNormENN_const_mul hΦ.isYoungFunction _ aemeasurable_const,
        eLuxemburgNormENN_enorm_eq]
      have h1_lt : eLuxemburgNorm (powerYoung 2) (fun _ : ℝ ↦ (1 : ℝ))
          (μ₂.restrict (Icc 0 2)) < ⊤ := by
        rw [eLuxemburgNorm_powerYoung (by norm_num) aestronglyMeasurable_const,
          eLpNorm_const' (c := (1 : ℝ)) (p := ENNReal.ofReal 2)
            (ENNReal.ofReal_pos.2 (by norm_num)).ne' ENNReal.ofReal_ne_top]
        exact ENNReal.mul_lt_top eNorm_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) (by simp [μ₂, Real.volume_Icc]))
      exact ENNReal.mul_ne_top
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (by simp [Real.volume_Ioo])) h1_lt.ne
    have hm2_top : eMixedOrliczNormSwap (powerYoung 2) (powerYoung 2) (partialDerivX2 f)
        (ν₁.restrict (Icc 0 1)) ((volume.restrict (Ioo 0 2)).withDensity w₂) ≠ ⊤ := by
      rw [hdx2, repeated_norm_swap_lp_eq (by norm_num) (by norm_num)
        aemeasurable_const.aestronglyMeasurable]
      have hwd : (volume.restrict (Ioo (0 : ℝ) 2)).withDensity w₂ = volume.restrict (Ioo 0 2) := by
        simp [w₂]
      rw [hwd, lintegral_const, Measure.restrict_apply_univ,
        eLpNorm_const' (c := (3 : ℝ)) (p := ENNReal.ofReal 2)
          (ENNReal.ofReal_pos.2 (by norm_num)).ne' ENNReal.ofReal_ne_top]
      exact ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
          (ENNReal.mul_ne_top eNorm_ne_top
            (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simp [Real.volume_Ioo]))))
          (by simp [ν₁, Real.volume_Icc]))
    have hfac_top : twoDimSecondTermFactor Φ μ₁ ν₁ 2 0 1 ≠ ⊤ := by
      rw [twoDimSecondTermFactor_def]
      exact ENNReal.div_ne_top
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
          (ENNReal.inv_ne_top.2
            (hΦ.youngInvENN_pos (pos_iff_ne_zero.2 (ENNReal.inv_ne_zero.2 hμ₁))).ne'))
        (ENNReal.rpow_pos hν₁0 hν₁).ne'
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top hC₁_top.lt_top hm1_top.lt_top,
      ENNReal.mul_lt_top (ENNReal.mul_lt_top hfac_top.lt_top hC₂_top.lt_top) hm2_top.lt_top⟩
  exact ⟨hlhs_pos, hsuff, hrhs_lt, hnec₁_ess,
    (poincareTildeConst_le_poincareConst_paper hΦ hsub μ₁ ν₁ w₁ 1 0 1).trans_lt hK₁.lt_top, hnec₂⟩

/-- **Non-homogeneous Young function 2D witness (`quarticPlusQuadYoung`, `[0, 1] × [0, 2]`)**:
verifies that `two_dim_sufficiency`, `two_dim_bestConst1_le`, `two_dim_bestConst2_le`, and
`two_dim_necessity_of_one_lt` apply jointly to the non-power submultiplicative Young function
`quarticPlusQuadYoung t = t⁴ + t²` with `(p₁, p₂, s₁) = (2, 2, 2)` and
`f(x₁, x₂) = 2 x₁ + 3 x₂`. -/
theorem witness_two_dim_quarticPlusQuad :
    let Φ : ℝ≥0 → ℝ≥0∞ := quarticPlusQuadYoung
    let μ₁ : Measure ℝ := volume
    let μ₂ : Measure ℝ := volume
    let ν₁ : Measure ℝ := volume
    let ν₂ : Measure ℝ := volume
    let w₁ : ℝ → ℝ≥0∞ := fun _ ↦ 1
    let w₂ : ℝ → ℝ≥0∞ := fun _ ↦ 1
    let f : ℝ × ℝ → ℝ := fun p ↦ 2 * p.1 + 3 * p.2
    let C₁ := twoDimSufficiencyConst Φ μ₁ ν₁ w₁ 2 0 1
    let C₂ := twoDimSufficiencyConst Φ μ₂ ν₂ w₂ 2 0 2
    C₁ ≠ ⊤ ∧ C₂ ≠ ⊤ ∧
      HoldsTwoDimPoincare Φ μ₁ μ₂ ν₁ ν₂ w₁ w₂ 2 2 2 0 1 0 2 C₁ C₂ ∧
      eLuxemburgNorm Φ (fun p : ℝ × ℝ ↦ f p - rectAverage ν₁ ν₂ 0 1 0 2 f)
        ((μ₁.restrict (Icc 0 1)).prod (μ₂.restrict (Icc 0 2))) ≤
        C₁ * eMixedOrliczNorm (powerYoung 2) Φ (partialDerivX1 f)
          ((volume.restrict (Ioo 0 1)).withDensity w₁) (μ₂.restrict (Icc 0 2)) +
        twoDimSecondTermFactor Φ μ₁ ν₁ 2 0 1 * C₂ *
          eMixedOrliczNormSwap (powerYoung 2) (powerYoung 2) (partialDerivX2 f)
            (ν₁.restrict (Icc 0 1)) ((volume.restrict (Ioo 0 2)).withDensity w₂) ∧
      poincareTildeConst Φ μ₁ ν₁ w₁ 2 0 1 < ⊤ ∧
      poincareTildeConst Φ μ₂ ν₂ w₂ 2 0 2 < ⊤ := by
  intro Φ μ₁ μ₂ ν₁ ν₂ w₁ w₂ f C₁ C₂
  have hΦ := isInvertibleYoung_quarticPlusQuadYoung
  have hsub := isSubmultiplicativeYoung_quarticPlusQuadYoung
  have hμ₁ : μ₁ (Icc (0 : ℝ) 1) ≠ ⊤ := by simp [μ₁, Real.volume_Icc]
  have hμ₂ : μ₂ (Icc (0 : ℝ) 2) ≠ ⊤ := by simp [μ₂, Real.volume_Icc]
  have hν₁0 : 0 < ν₁ (Icc (0 : ℝ) 1) := by
    simp only [ν₁, Real.volume_Icc]; exact ENNReal.ofReal_pos.2 (by norm_num)
  have hν₁ : ν₁ (Icc (0 : ℝ) 1) ≠ ⊤ := by simp [ν₁, Real.volume_Icc]
  have hν₂0 : 0 < ν₂ (Icc (0 : ℝ) 2) := by
    simp only [ν₂, Real.volume_Icc]; exact ENNReal.ofReal_pos.2 (by norm_num)
  have hν₂ : ν₂ (Icc (0 : ℝ) 2) ≠ ⊤ := by simp [ν₂, Real.volume_Icc]
  have hK₁ : poincareConst Φ μ₁ ν₁ w₁ 2 0 1 ≠ ⊤ :=
    poincareConst_quarticPlusQuad_two_lt_top (by norm_num)
  have hK₂ : poincareConst Φ μ₂ ν₂ w₂ 2 0 2 ≠ ⊤ :=
    poincareConst_quarticPlusQuad_two_lt_top (by norm_num)
  have hC₁ : C₁ ≠ ⊤ := by
    dsimp only [C₁]
    rw [twoDimSufficiencyConst_of_one_lt (by norm_num : (1 : ℝ) < 2)]
    exact ENNReal.mul_ne_top (poincareC0_lt_top hΦ).ne hK₁
  have hC₂ : C₂ ≠ ⊤ := by
    dsimp only [C₂]
    rw [twoDimSufficiencyConst_of_one_lt (by norm_num : (1 : ℝ) < 2)]
    exact ENNReal.mul_ne_top (poincareC0_lt_top hΦ).ne hK₂
  have hholds : HoldsTwoDimPoincare Φ μ₁ μ₂ ν₁ ν₂ w₁ w₂ 2 2 2 0 1 0 2 C₁ C₂ :=
    (holdsTwoDimPoincare_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2 fun Klip g hg ↦
      two_dim_sufficiency (s₁ := 2) hΦ hsub (by norm_num) (by norm_num)
        (by norm_num) convexOn_quarticPlusQuad_sqrt convexOn_quarticPlusQuad_sqrt
        (by norm_num) (by norm_num) hμ₁ hμ₂ hν₁0 hν₁ hν₂0 hν₂
        aemeasurable_const (ae_of_all _ fun _ ↦ ENNReal.one_ne_top)
        aemeasurable_const (ae_of_all _ fun _ ↦ ENNReal.one_ne_top)
        hK₁ hK₂ hg
  have hnec := two_dim_necessity_of_one_lt (p₁ := 2) (p₂ := 2) (s₁ := 2) hΦ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hν₁0 hμ₁ hν₂0 hμ₂
    hν₁0 hν₁ hν₂0 hν₂ aemeasurable_const aemeasurable_const hC₁ hC₂ hholds
  exact ⟨hC₁, hC₂, hholds, (holdsTwoDimPoincare_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).1 hholds
    5 f linear2d_lipschitzWith.lipschitzOnWith, hnec.1, hnec.2⟩

end MainWitnesses

end Papers.arxiv_2409_19102
