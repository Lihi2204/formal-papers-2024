module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li, Shengbo Zhao, "Omega Theorems
   for Logarithmic Derivatives of Zeta and L-functions Near the 1-line", arXiv:2404.17250,
   https://arxiv.org/abs/2404.17250. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Rectangular Residue Shift and Contour Edge Bounds for Perron Integrals

This module provides the rectangular contour-shift identity and horizontal/vertical edge
estimates for `w ↦ g(w) * Y₀^w / w` on `[σ₁ - σ, c'] × [-Y₀, Y₀]` used in Section 2 of Zhonghua Li
and Shengbo Zhao, *Omega Theorems for Logarithmic Derivatives of Zeta and $L$-Functions Near the
$1$-Line* (`arXiv:2404.17250v1`).

## Main declarations

- `norm_rect_contour_shift_edges_le`: upper bound on the horizontal and left-vertical contour
  edges when `‖g(x + u*I)‖ ≤ B / (σ + x - σ₀)`.
- `rect_contour_shift_simple_pole`: Cauchy residue shift of `w ↦ g(w) * Y₀^w / w` from
  `Re w = b` to `Re w = a` across the simple pole at `w = 0`.

## Source correspondence

- `PNMLB.tex` (`arXiv:2404.17250v1`), Section 2, equations `\eqref{residue}`, `\eqref{tom}`,
  `\eqref{jerry}` (lines 266–285).

## Formalization Notes

None.
-/

public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology

namespace Papers.arxiv_2404_17250

/-- Horizontal and left-vertical contour-integral bounds for shifting `w ↦ g(w) * Y₀^w / w`
from `Re w = c' = 1 - σ + 1 / log Y₀` to `Re w = σ₁ - σ` on `[-Y₀, Y₀]` when
`‖g(x + u*I)‖ ≤ B / (σ + x - σ₀)`. -/
theorem norm_rect_contour_shift_edges_le {g : ℂ → ℂ} {Y₀ σ σ₀ σ₁ B : ℝ}
    (hY₀ : 3 ≤ Y₀) (hσ₀_pos : 0 < σ₀) (hσ₀_lt1 : σ₀ < σ₁) (hσ₁_lt : σ₁ < σ) (hσ_lt1 : σ < 1)
    (hB : 0 < B)
    (hg_cont : ContinuousOn g (Set.Icc (σ₁ - σ) (1 - σ + 1 / Real.log Y₀) ×ℂ Set.Icc (-Y₀) Y₀))
    (hg_bd : ∀ x u : ℝ, x ∈ Set.Icc (σ₁ - σ) (1 - σ + 1 / Real.log Y₀) →
      u ∈ Set.Icc (-Y₀) Y₀ → ‖g ((x : ℂ) + (u : ℂ) * I)‖ ≤ B / (σ + x - σ₀)) :
    let c' : ℝ := 1 - σ + 1 / Real.log Y₀
    let F : ℂ → ℂ := fun w ↦ g w * (Y₀ : ℂ) ^ w / w
    ‖((2 * π : ℝ) : ℂ)⁻¹ *
      ((∫ x in (σ₁ - σ)..c', F ((x : ℂ) + (Y₀ : ℂ) * I)) -
       (∫ x in (σ₁ - σ)..c', F ((x : ℂ) + ((-Y₀ : ℝ) : ℂ) * I)) +
       I * ∫ u in (-Y₀)..Y₀, F (((σ₁ - σ : ℝ) : ℂ) + (u : ℂ) * I))‖ ≤
      (4 * Real.exp 1 / π) * (B / (σ₁ - σ₀)) * Y₀ ^ (σ₁ - σ) *
        Real.log (Y₀ / (σ - σ₁)) := by
  intro c' F
  have hY₀_pos : 0 < Y₀ := by linarith
  have hlogY₀_ge1 : 1 ≤ Real.log Y₀ := by
    have h1 := Real.log_le_log (Real.exp_pos 1)
      (le_trans (by linarith [Real.exp_one_lt_d9]) hY₀)
    rwa [Real.log_exp] at h1
  have hlogY₀_pos : 0 < Real.log Y₀ := by linarith
  have hlo_lt_hi : σ₁ - σ < c' := by dsimp only [c']; linarith [one_div_pos.mpr hlogY₀_pos]
  have ha_neg : σ₁ - σ < 0 := sub_neg.mpr hσ₁_lt
  have hσ₁_sub_pos : 0 < σ₁ - σ₀ := sub_pos.mpr hσ₀_lt1
  have hσ_sub_σ₁ : 0 < σ - σ₁ := sub_pos.mpr hσ₁_lt
  have hratio_ge3 : 3 ≤ Y₀ / (σ - σ₁) := by
    rw [le_div_iff₀ hσ_sub_σ₁]; nlinarith
  have hlog_ratio_ge1 : 1 ≤ Real.log (Y₀ / (σ - σ₁)) := by
    have h1 := Real.log_le_log (Real.exp_pos 1)
      (le_trans (by linarith [Real.exp_one_lt_d9]) hratio_ge3)
    rwa [Real.log_exp] at h1
  have hmem_rect : ∀ x u : ℝ, x ∈ Set.Icc (σ₁ - σ) c' → u ∈ Set.Icc (-Y₀) Y₀ →
      ((x : ℂ) + (u : ℂ) * I) ∈ Set.Icc (σ₁ - σ) (1 - σ + 1 / Real.log Y₀) ×ℂ Set.Icc (-Y₀) Y₀ := by
    intro x u hx hu
    rw [Complex.mem_reProdIm]
    exact ⟨by dsimp only [c'] at hx; simpa using hx, by simpa using hu⟩
  have hhoriz : ∀ sgn : ℝ, |sgn| = 1 →
      ‖∫ x in (σ₁ - σ)..c', F ((x : ℂ) + ((sgn * Y₀ : ℝ) : ℂ) * I)‖ ≤
        (Real.exp 1 * B / (σ₁ - σ₀)) * Y₀ ^ (σ₁ - σ) := by
    intro sgn hsgn
    have hmaj : IntervalIntegrable (fun x : ℝ ↦ (B / (σ₁ - σ₀)) * (Y₀ ^ x / Y₀)) volume
        (σ₁ - σ) c' := by
      refine (ContinuousOn.intervalIntegrable fun x _ ↦ ?_).const_mul _
      exact ((Real.continuousAt_const_rpow hY₀_pos.ne').div_const Y₀).continuousWithinAt
    have hpt : ∀ x ∈ Set.Icc (σ₁ - σ) c',
        ‖F ((x : ℂ) + ((sgn * Y₀ : ℝ) : ℂ) * I)‖ ≤ (B / (σ₁ - σ₀)) * (Y₀ ^ x / Y₀) := by
      intro x hx
      have hx_im : |sgn * Y₀| = Y₀ := by
        rw [abs_mul, hsgn, one_mul, abs_of_pos hY₀_pos]
      have hw_ge : Y₀ ≤ ‖(x : ℂ) + ((sgn * Y₀ : ℝ) : ℂ) * I‖ := by
        have h1 := Complex.abs_im_le_norm ((x : ℂ) + ((sgn * Y₀ : ℝ) : ℂ) * I)
        simpa [hx_im] using h1
      have hg_x := hg_bd x (sgn * Y₀) hx (abs_le.mp (by rw [hx_im]))
      have hden_ge : σ₁ - σ₀ ≤ σ + x - σ₀ := by linarith [hx.1]
      dsimp only [F]
      rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hY₀_pos]
      have hre : ((x : ℂ) + ((sgn * Y₀ : ℝ) : ℂ) * I).re = x := by simp
      rw [hre]
      have hYx_nn : 0 ≤ Y₀ ^ x := Real.rpow_nonneg hY₀_pos.le x
      have hnum_nn : 0 ≤ (B / (σ₁ - σ₀)) * Y₀ ^ x :=
        mul_nonneg (div_nonneg hB.le hσ₁_sub_pos.le) hYx_nn
      calc ‖g ((x : ℂ) + ((sgn * Y₀ : ℝ) : ℂ) * I)‖ * Y₀ ^ x /
              ‖(x : ℂ) + ((sgn * Y₀ : ℝ) : ℂ) * I‖
          ≤ (B / (σ + x - σ₀)) * Y₀ ^ x / Y₀ :=
            div_le_div₀ (mul_nonneg (div_nonneg hB.le (by linarith [hx.1])) hYx_nn)
              (mul_le_mul_of_nonneg_right hg_x hYx_nn) hY₀_pos hw_ge
        _ ≤ (B / (σ₁ - σ₀)) * Y₀ ^ x / Y₀ :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_left hB.le hσ₁_sub_pos hden_ge) hYx_nn)
              hY₀_pos.le
        _ = (B / (σ₁ - σ₀)) * (Y₀ ^ x / Y₀) := by ring
    have hint_rpow : ∫ x in (σ₁ - σ)..c', Y₀ ^ x = (Y₀ ^ c' - Y₀ ^ (σ₁ - σ)) / Real.log Y₀ := by
      have hd : ∀ x ∈ Set.uIcc (σ₁ - σ) c',
          HasDerivAt (fun u : ℝ ↦ Y₀ ^ u / Real.log Y₀) (Y₀ ^ x) x := fun x _ ↦ by
        refine (((hasDerivAt_id x).const_rpow hY₀_pos).div_const (Real.log Y₀)).congr_deriv ?_
        simp only [id_eq, mul_one]
        field_simp [hlogY₀_pos.ne']
      have hint_c : IntervalIntegrable (fun x : ℝ ↦ Y₀ ^ x) volume (σ₁ - σ) c' :=
        ContinuousOn.intervalIntegrable fun x _ ↦
          (Real.continuousAt_const_rpow hY₀_pos.ne').continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_c, sub_div]
    calc ‖∫ x in (σ₁ - σ)..c', F ((x : ℂ) + ((sgn * Y₀ : ℝ) : ℂ) * I)‖
        ≤ ∫ x in (σ₁ - σ)..c', ‖F ((x : ℂ) + ((sgn * Y₀ : ℝ) : ℂ) * I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hlo_lt_hi.le
      _ ≤ ∫ x in (σ₁ - σ)..c', (B / (σ₁ - σ₀)) * (Y₀ ^ x / Y₀) :=
          intervalIntegral.integral_mono_on hlo_lt_hi.le
            (by
              refine (ContinuousOn.intervalIntegrable fun x hx ↦ ?_).norm
              rw [Set.uIcc_of_le hlo_lt_hi.le] at hx
              have hw_ne : (x : ℂ) + ((sgn * Y₀ : ℝ) : ℂ) * I ≠ 0 := fun h0 ↦ by
                have him : sgn * Y₀ = 0 := by simpa using congrArg Complex.im h0
                rcases mul_eq_zero.mp him with rfl | rfl <;> simp_all
              have hu_mem : sgn * Y₀ ∈ Set.Icc (-Y₀) Y₀ :=
                abs_le.mp (by rw [abs_mul, hsgn, one_mul, abs_of_pos hY₀_pos])
              dsimp only [F]
              have hg_comp : ContinuousWithinAt
                  (fun x' : ℝ ↦ g ((x' : ℂ) + ((sgn * Y₀ : ℝ) : ℂ) * I))
                  (Set.uIcc (σ₁ - σ) c') x :=
                (hg_cont _ (hmem_rect x (sgn * Y₀) hx hu_mem)).comp
                  (g := g) (f := fun x' : ℝ ↦ (x' : ℂ) + ((sgn * Y₀ : ℝ) : ℂ) * I)
                  (continuous_ofReal.add continuous_const).continuousWithinAt
                  (fun x' hx' ↦ hmem_rect x' (sgn * Y₀)
                    (by rwa [Set.uIcc_of_le hlo_lt_hi.le] at hx') hu_mem)
              exact ContinuousWithinAt.div
                (ContinuousWithinAt.mul hg_comp
                  (((Differentiable.const_cpow differentiable_id
                    (Or.inl (ofReal_ne_zero.mpr hY₀_pos.ne'))).continuous.comp
                    (continuous_ofReal.add continuous_const)).continuousWithinAt))
                (continuous_ofReal.add continuous_const).continuousWithinAt hw_ne)
            hmaj hpt
      _ = (B / (σ₁ - σ₀)) * ((∫ x in (σ₁ - σ)..c', Y₀ ^ x) / Y₀) := by
          simp_rw [div_eq_mul_inv, ← mul_assoc]
          rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
      _ ≤ (B / (σ₁ - σ₀)) * ((Y₀ ^ c' / Real.log Y₀) / Y₀) := by
          rw [hint_rpow]
          have : 0 ≤ Y₀ ^ (σ₁ - σ) := Real.rpow_nonneg hY₀_pos.le _
          gcongr; linarith
      _ ≤ (Real.exp 1 * B / (σ₁ - σ₀)) * Y₀ ^ (σ₁ - σ) := by
          have hYc' : Y₀ ^ c' / Y₀ = Real.exp 1 * Y₀ ^ (-σ) := by
            dsimp only [c']
            rw [show 1 - σ + 1 / Real.log Y₀ = 1 + (-σ) + 1 / Real.log Y₀ by ring,
              Real.rpow_add hY₀_pos, Real.rpow_add hY₀_pos, Real.rpow_one]
            have hY_inv : Y₀ ^ (1 / Real.log Y₀) = Real.exp 1 := by
              rw [Real.rpow_def_of_pos hY₀_pos, mul_one_div_cancel hlogY₀_pos.ne']
            rw [hY_inv]
            field_simp [hY₀_pos.ne']
          have hYσ : Y₀ ^ (-σ) ≤ Y₀ ^ (σ₁ - σ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          calc (B / (σ₁ - σ₀)) * ((Y₀ ^ c' / Real.log Y₀) / Y₀)
              = (B / (σ₁ - σ₀)) * ((Y₀ ^ c' / Y₀) / Real.log Y₀) := by ring
            _ ≤ (B / (σ₁ - σ₀)) * ((Real.exp 1 * Y₀ ^ (-σ)) / 1) := by
                rw [hYc']; gcongr
            _ = (B / (σ₁ - σ₀)) * (Real.exp 1 * Y₀ ^ (-σ)) := by rw [div_one]
            _ ≤ (Real.exp 1 * B / (σ₁ - σ₀)) * Y₀ ^ (σ₁ - σ) := by
                have hpref_nn : 0 ≤ B / (σ₁ - σ₀) := div_nonneg hB.le hσ₁_sub_pos.le
                have hexp_nn : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
                calc (B / (σ₁ - σ₀)) * (Real.exp 1 * Y₀ ^ (-σ))
                    ≤ (B / (σ₁ - σ₀)) * (Real.exp 1 * Y₀ ^ (σ₁ - σ)) := by gcongr
                  _ = (Real.exp 1 * B / (σ₁ - σ₀)) * Y₀ ^ (σ₁ - σ) := by ring
  have hvert :
      ‖∫ u in (-Y₀)..Y₀, F (((σ₁ - σ : ℝ) : ℂ) + (u : ℂ) * I)‖ ≤
        (4 * B / (σ₁ - σ₀)) * Y₀ ^ (σ₁ - σ) * Real.log (Y₀ / (σ - σ₁)) := by
    set a : ℝ := σ - σ₁
    have ha_pos : 0 < a := hσ_sub_σ₁
    have ha_lt1 : a < 1 := by dsimp only [a]; linarith
    have ha2_pos : ∀ u : ℝ, 0 < a ^ 2 + u ^ 2 := fun u ↦
      add_pos_of_pos_of_nonneg (sq_pos_of_pos ha_pos) (sq_nonneg u)
    have hpt : ∀ u ∈ Set.Icc (-Y₀) Y₀,
        ‖F (((σ₁ - σ : ℝ) : ℂ) + (u : ℂ) * I)‖ ≤
          (B / (σ₁ - σ₀)) * Y₀ ^ (σ₁ - σ) * (1 / Real.sqrt (a ^ 2 + u ^ 2)) := by
      intro u hu
      have hg_u := hg_bd (σ₁ - σ) u ⟨le_rfl, hlo_lt_hi.le⟩ hu
      have hre_eq : σ + (σ₁ - σ) - σ₀ = σ₁ - σ₀ := by ring
      rw [hre_eq] at hg_u
      have hnorm_w : Real.sqrt (a ^ 2 + u ^ 2) ≤ ‖((σ₁ - σ : ℝ) : ℂ) + (u : ℂ) * I‖ := by
        rw [Complex.norm_def, Complex.normSq_apply]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, add_im, mul_im, zero_add]
        refine Real.sqrt_le_sqrt ?_
        have : (σ₁ - σ) ^ 2 = a ^ 2 := by dsimp only [a]; ring
        linarith
      dsimp only [F]
      rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hY₀_pos]
      have hre : (((σ₁ - σ : ℝ) : ℂ) + (u : ℂ) * I).re = σ₁ - σ := by simp
      rw [hre]
      calc ‖g (((σ₁ - σ : ℝ) : ℂ) + (u : ℂ) * I)‖ * Y₀ ^ (σ₁ - σ) /
              ‖((σ₁ - σ : ℝ) : ℂ) + (u : ℂ) * I‖
          ≤ (B / (σ₁ - σ₀)) * Y₀ ^ (σ₁ - σ) / Real.sqrt (a ^ 2 + u ^ 2) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hg_u (by positivity))
              (Real.sqrt_pos.mpr (ha2_pos u)) hnorm_w
        _ = (B / (σ₁ - σ₀)) * Y₀ ^ (σ₁ - σ) * (1 / Real.sqrt (a ^ 2 + u ^ 2)) := by ring
    have hint_sqrt : ∫ u in (-Y₀)..Y₀, (1 / Real.sqrt (a ^ 2 + u ^ 2)) ≤ 4 * Real.log (Y₀ / a) := by
      have hmaj_piece : ∀ u ∈ Set.Icc (-Y₀) Y₀,
          1 / Real.sqrt (a ^ 2 + u ^ 2) ≤ if |u| ≤ a then 1 / a else 1 / |u| := by
        intro u _
        split_ifs with hle
        · exact one_div_le_one_div_of_le ha_pos
            ((Real.sqrt_sq ha_pos.le).symm.le.trans
              (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u])))
        · push Not at hle
          exact one_div_le_one_div_of_le (ha_pos.trans hle)
            ((Real.sqrt_sq_eq_abs u).symm.le.trans
              (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a])))
      have hcont_lhs : IntervalIntegrable
          (fun u : ℝ ↦ 1 / Real.sqrt (a ^ 2 + u ^ 2)) volume (-Y₀) Y₀ :=
        ContinuousOn.intervalIntegrable fun u _ ↦
          ((continuousAt_const (y := (1 : ℝ))).div
            ((continuousAt_const.add (continuousAt_id.pow 2)).sqrt)
            (Real.sqrt_pos.mpr (ha2_pos u)).ne').continuousWithinAt
      have h_eq_inv_abs : ∀ u : ℝ, a ≤ |u| → (if |u| ≤ a then 1 / a else 1 / |u|) = 1 / |u| := by
        intro u hle
        split_ifs with h1
        · have : |u| = a := le_antisymm h1 hle; rw [this]
        · rfl
      have hsub_1 : (-Y₀ : ℝ) ≤ -a := by linarith
      have hsub_2 : (-a : ℝ) ≤ a := by linarith
      have hsub_3 : a ≤ Y₀ := by linarith
      have h1_piece : IntervalIntegrable (fun u : ℝ ↦ if |u| ≤ a then 1 / a else 1 / |u|)
          volume (-Y₀) (-a) :=
        (ContinuousOn.intervalIntegrable fun u hu ↦ by
          rw [Set.uIcc_of_le hsub_1] at hu
          refine ((continuousAt_const (y := (1 : ℝ))).div continuousAt_id.abs ?_).continuousWithinAt
          simp only [id_eq, abs_ne_zero]; linarith [hu.2]).congr fun u hu ↦ by
          rw [Set.uIoc_of_le hsub_1] at hu
          exact (h_eq_inv_abs u (by rw [abs_of_neg (by linarith [hu.2])]; linarith [hu.2])).symm
      have h2_piece : IntervalIntegrable (fun u : ℝ ↦ if |u| ≤ a then 1 / a else 1 / |u|)
          volume (-a) a :=
        (intervalIntegrable_const (c := 1 / a)).congr fun u hu ↦ by
          rw [Set.uIoc_of_le hsub_2] at hu
          simp [abs_le.mpr ⟨hu.1.le, hu.2⟩]
      have h3_piece : IntervalIntegrable (fun u : ℝ ↦ if |u| ≤ a then 1 / a else 1 / |u|)
          volume a Y₀ :=
        (ContinuousOn.intervalIntegrable fun u hu ↦ by
          rw [Set.uIcc_of_le hsub_3] at hu
          refine ((continuousAt_const (y := (1 : ℝ))).div continuousAt_id.abs ?_).continuousWithinAt
          simp only [id_eq, abs_ne_zero]; linarith [hu.1]).congr fun u hu ↦ by
          rw [Set.uIoc_of_le hsub_3] at hu
          exact (h_eq_inv_abs u (by rw [abs_of_pos (by linarith [hu.1])]; linarith [hu.1])).symm
      have hpiece_int : IntervalIntegrable (fun u : ℝ ↦ if |u| ≤ a then 1 / a else 1 / |u|)
          volume (-Y₀) Y₀ :=
        (h1_piece.trans h2_piece).trans h3_piece
      have h1_int :
          ∫ u in (-Y₀)..(-a), (if |u| ≤ a then 1 / a else 1 / |u|) = Real.log (Y₀ / a) := by
        have hcongr : ∫ u in (-Y₀)..(-a), (if |u| ≤ a then 1 / a else 1 / |u|) =
            ∫ u in (-Y₀)..(-a), (-u)⁻¹ := by
          refine intervalIntegral.integral_congr fun u hu ↦ ?_
          rw [Set.uIcc_of_le hsub_1] at hu
          have huneg : u < 0 := by linarith [hu.2]
          rw [h_eq_inv_abs u (by rw [abs_of_neg huneg]; linarith [hu.2]), abs_of_neg huneg, one_div]
        rw [hcongr]
        have hd : ∀ u ∈ Set.uIcc (-Y₀) (-a), HasDerivAt (fun x : ℝ ↦ -Real.log (-x)) (-u)⁻¹ u := by
          intro u hu; rw [Set.uIcc_of_le hsub_1] at hu
          have h1 := ((Real.hasDerivAt_log (by linarith [hu.2] : -u ≠ 0)).comp u
            (hasDerivAt_neg u)).neg
          refine h1.congr_deriv ?_
          field_simp [show -u ≠ 0 by linarith [hu.2]]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (ContinuousOn.intervalIntegrable fun u hu ↦ by
            rw [Set.uIcc_of_le hsub_1] at hu
            refine (continuousAt_id.neg.inv₀ ?_).continuousWithinAt
            simp only [Pi.neg_apply, id_eq]; linarith [hu.2])]
        simp only [neg_neg]
        rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← Real.log_div hY₀_pos.ne' ha_pos.ne']
      have h2_int : ∫ u in (-a)..a, (if |u| ≤ a then 1 / a else 1 / |u|) = 2 := by
        have hcongr : ∫ u in (-a)..a, (if |u| ≤ a then 1 / a else 1 / |u|) =
            ∫ _u in (-a)..a, (1 / a) := by
          refine intervalIntegral.integral_congr fun u hu ↦ ?_
          rw [Set.uIcc_of_le hsub_2] at hu
          simp [abs_le.mpr ⟨hu.1, hu.2⟩]
        rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
        field_simp [ha_pos.ne']; ring
      have h3_int : ∫ u in a..Y₀, (if |u| ≤ a then 1 / a else 1 / |u|) = Real.log (Y₀ / a) := by
        have hcongr : ∫ u in a..Y₀, (if |u| ≤ a then 1 / a else 1 / |u|) =
            ∫ u in a..Y₀, u⁻¹ := by
          refine intervalIntegral.integral_congr fun u hu ↦ ?_
          rw [Set.uIcc_of_le hsub_3] at hu
          have hupos : 0 < u := by linarith [hu.1]
          rw [h_eq_inv_abs u (by rw [abs_of_pos hupos]; linarith [hu.1]), abs_of_pos hupos, one_div]
        rw [hcongr]
        have hd : ∀ u ∈ Set.uIcc a Y₀, HasDerivAt Real.log u⁻¹ u := fun u hu ↦ by
          rw [Set.uIcc_of_le hsub_3] at hu; exact Real.hasDerivAt_log (by linarith [hu.1])
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (ContinuousOn.intervalIntegrable fun u hu ↦ by
            rw [Set.uIcc_of_le hsub_3] at hu
            refine (continuousAt_id.inv₀ ?_).continuousWithinAt
            simp only [id_eq]; linarith [hu.1])]
        rw [← Real.log_div hY₀_pos.ne' ha_pos.ne']
      have hsplit_int : ∫ u in (-Y₀)..Y₀, (if |u| ≤ a then 1 / a else 1 / |u|) =
          2 * Real.log (Y₀ / a) + 2 := by
        have h12 := intervalIntegral.integral_add_adjacent_intervals h1_piece h2_piece
        have h123 :=
          intervalIntegral.integral_add_adjacent_intervals (h1_piece.trans h2_piece) h3_piece
        linarith
      calc ∫ u in (-Y₀)..Y₀, (1 / Real.sqrt (a ^ 2 + u ^ 2))
          ≤ ∫ u in (-Y₀)..Y₀, (if |u| ≤ a then 1 / a else 1 / |u|) :=
            intervalIntegral.integral_mono_on (by linarith) hcont_lhs hpiece_int hmaj_piece
        _ = 2 * Real.log (Y₀ / a) + 2 := hsplit_int
        _ ≤ 4 * Real.log (Y₀ / a) := by linarith [hlog_ratio_ge1]
    have hcont_F : IntervalIntegrable
        (fun u : ℝ ↦ F (((σ₁ - σ : ℝ) : ℂ) + (u : ℂ) * I)) volume (-Y₀) Y₀ := by
      refine ContinuousOn.intervalIntegrable fun u hu ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at hu
      have hw_ne : ((σ₁ - σ : ℝ) : ℂ) + (u : ℂ) * I ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this; linarith
      have hg_comp : ContinuousWithinAt (fun u' : ℝ ↦ g (((σ₁ - σ : ℝ) : ℂ) + (u' : ℂ) * I))
          (Set.uIcc (-Y₀) Y₀) u :=
        (hg_cont _ (hmem_rect (σ₁ - σ) u ⟨le_rfl, hlo_lt_hi.le⟩ hu)).comp
          (g := g) (f := fun u' : ℝ ↦ ((σ₁ - σ : ℝ) : ℂ) + (u' : ℂ) * I)
          (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousWithinAt
          (fun u' hu' ↦ hmem_rect (σ₁ - σ) u' ⟨le_rfl, hlo_lt_hi.le⟩
            (by rwa [Set.uIcc_of_le (by linarith)] at hu'))
      dsimp only [F]
      exact ContinuousWithinAt.div
        (ContinuousWithinAt.mul hg_comp
          (((Differentiable.const_cpow differentiable_id
            (Or.inl (ofReal_ne_zero.mpr hY₀_pos.ne'))).continuous.comp
            (continuous_const.add (continuous_ofReal.mul continuous_const))).continuousWithinAt))
        (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousWithinAt hw_ne
    calc ‖∫ u in (-Y₀)..Y₀, F (((σ₁ - σ : ℝ) : ℂ) + (u : ℂ) * I)‖
        ≤ ∫ u in (-Y₀)..Y₀, ‖F (((σ₁ - σ : ℝ) : ℂ) + (u : ℂ) * I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ ∫ u in (-Y₀)..Y₀,
            (B / (σ₁ - σ₀)) * Y₀ ^ (σ₁ - σ) * (1 / Real.sqrt (a ^ 2 + u ^ 2)) :=
          intervalIntegral.integral_mono_on (by linarith) hcont_F.norm
            ((ContinuousOn.intervalIntegrable fun u _ ↦
              ((continuousAt_const (y := (1 : ℝ))).div
                ((continuousAt_const.add (continuousAt_id.pow 2)).sqrt)
                (Real.sqrt_pos.mpr (ha2_pos u)).ne').continuousWithinAt).const_mul
              ((B / (σ₁ - σ₀)) * Y₀ ^ (σ₁ - σ))) hpt
      _ = (B / (σ₁ - σ₀)) * Y₀ ^ (σ₁ - σ) * ∫ u in (-Y₀)..Y₀, (1 / Real.sqrt (a ^ 2 + u ^ 2)) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (B / (σ₁ - σ₀)) * Y₀ ^ (σ₁ - σ) * (4 * Real.log (Y₀ / a)) := by gcongr
      _ = (4 * B / (σ₁ - σ₀)) * Y₀ ^ (σ₁ - σ) * Real.log (Y₀ / (σ - σ₁)) := by ring
  have hbot := hhoriz (-1) (by norm_num)
  have htop := hhoriz 1 (by norm_num)
  simp only [neg_one_mul, one_mul] at hbot htop
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hsum_norm :
      ‖(∫ x in (σ₁ - σ)..c', F ((x : ℂ) + (Y₀ : ℂ) * I)) -
       (∫ x in (σ₁ - σ)..c', F ((x : ℂ) + ((-Y₀ : ℝ) : ℂ) * I)) +
       I * ∫ u in (-Y₀)..Y₀, F (((σ₁ - σ : ℝ) : ℂ) + (u : ℂ) * I)‖ ≤
      (2 * Real.exp 1 + 4) * (B / (σ₁ - σ₀)) * Y₀ ^ (σ₁ - σ) * Real.log (Y₀ / (σ - σ₁)) := by
    have hbot' : (Real.exp 1 * B / (σ₁ - σ₀)) * Y₀ ^ (σ₁ - σ) ≤
        (Real.exp 1 * B / (σ₁ - σ₀)) * Y₀ ^ (σ₁ - σ) * Real.log (Y₀ / (σ - σ₁)) := by
      calc (Real.exp 1 * B / (σ₁ - σ₀)) * Y₀ ^ (σ₁ - σ)
          = ((Real.exp 1 * B / (σ₁ - σ₀)) * Y₀ ^ (σ₁ - σ)) * 1 := (mul_one _).symm
        _ ≤ ((Real.exp 1 * B / (σ₁ - σ₀)) * Y₀ ^ (σ₁ - σ)) * Real.log (Y₀ / (σ - σ₁)) := by
            gcongr
    calc ‖(∫ x in (σ₁ - σ)..c', F ((x : ℂ) + (Y₀ : ℂ) * I)) -
            (∫ x in (σ₁ - σ)..c', F ((x : ℂ) + ((-Y₀ : ℝ) : ℂ) * I)) +
            I * ∫ u in (-Y₀)..Y₀, F (((σ₁ - σ : ℝ) : ℂ) + (u : ℂ) * I)‖
        ≤ ‖(∫ x in (σ₁ - σ)..c', F ((x : ℂ) + (Y₀ : ℂ) * I)) -
            (∫ x in (σ₁ - σ)..c', F ((x : ℂ) + ((-Y₀ : ℝ) : ℂ) * I))‖ +
          ‖I * ∫ u in (-Y₀)..Y₀, F (((σ₁ - σ : ℝ) : ℂ) + (u : ℂ) * I)‖ := norm_add_le _ _
      _ ≤ (‖∫ x in (σ₁ - σ)..c', F ((x : ℂ) + (Y₀ : ℂ) * I)‖ +
            ‖∫ x in (σ₁ - σ)..c', F ((x : ℂ) + ((-Y₀ : ℝ) : ℂ) * I)‖) +
          ‖∫ u in (-Y₀)..Y₀, F (((σ₁ - σ : ℝ) : ℂ) + (u : ℂ) * I)‖ := by
          have hsub := norm_sub_le
            (∫ x in (σ₁ - σ)..c', F ((x : ℂ) + (Y₀ : ℂ) * I))
            (∫ x in (σ₁ - σ)..c', F ((x : ℂ) + ((-Y₀ : ℝ) : ℂ) * I))
          rw [norm_mul, Complex.norm_I, one_mul]
          linarith
      _ ≤ (Real.exp 1 * B / (σ₁ - σ₀)) * Y₀ ^ (σ₁ - σ) +
            (Real.exp 1 * B / (σ₁ - σ₀)) * Y₀ ^ (σ₁ - σ) +
            (4 * B / (σ₁ - σ₀)) * Y₀ ^ (σ₁ - σ) * Real.log (Y₀ / (σ - σ₁)) := by
          linarith [hbot, htop, hvert]
      _ ≤ (Real.exp 1 * B / (σ₁ - σ₀)) * Y₀ ^ (σ₁ - σ) * Real.log (Y₀ / (σ - σ₁)) +
            (Real.exp 1 * B / (σ₁ - σ₀)) * Y₀ ^ (σ₁ - σ) * Real.log (Y₀ / (σ - σ₁)) +
            (4 * B / (σ₁ - σ₀)) * Y₀ ^ (σ₁ - σ) * Real.log (Y₀ / (σ - σ₁)) := by linarith
      _ = (2 * Real.exp 1 + 4) * (B / (σ₁ - σ₀)) * Y₀ ^ (σ₁ - σ) *
            Real.log (Y₀ / (σ - σ₁)) := by ring
  have hconst : (2 * π)⁻¹ * (2 * Real.exp 1 + 4) ≤ 4 * Real.exp 1 / π := by
    have h1 : 2 * Real.exp 1 + 4 ≤ 8 * Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : (2 * π)⁻¹ * (2 * Real.exp 1 + 4) ≤ (2 * π)⁻¹ * (8 * Real.exp 1) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    calc (2 * π)⁻¹ * (2 * Real.exp 1 + 4) ≤ (2 * π)⁻¹ * (8 * Real.exp 1) := h2
      _ = 4 * Real.exp 1 / π := by field_simp [Real.pi_ne_zero]; ring
  calc (2 * π)⁻¹ *
        ‖(∫ x in (σ₁ - σ)..c', F ((x : ℂ) + (Y₀ : ℂ) * I)) -
         (∫ x in (σ₁ - σ)..c', F ((x : ℂ) + ((-Y₀ : ℝ) : ℂ) * I)) +
         I * ∫ u in (-Y₀)..Y₀, F (((σ₁ - σ : ℝ) : ℂ) + (u : ℂ) * I)‖
      ≤ (2 * π)⁻¹ * ((2 * Real.exp 1 + 4) * (B / (σ₁ - σ₀)) * Y₀ ^ (σ₁ - σ) *
          Real.log (Y₀ / (σ - σ₁))) := by gcongr
    _ = ((2 * π)⁻¹ * (2 * Real.exp 1 + 4)) * ((B / (σ₁ - σ₀)) * Y₀ ^ (σ₁ - σ) *
          Real.log (Y₀ / (σ - σ₁))) := by ring
    _ ≤ (4 * Real.exp 1 / π) * ((B / (σ₁ - σ₀)) * Y₀ ^ (σ₁ - σ) *
          Real.log (Y₀ / (σ - σ₁))) := by
        exact mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = (4 * Real.exp 1 / π) * (B / (σ₁ - σ₀)) * Y₀ ^ (σ₁ - σ) *
          Real.log (Y₀ / (σ - σ₁)) := by ring

/-- Rectangular residue shift for `w ↦ g(w) * Y₀^w / w` on `[a, b] × [-Y₀, Y₀]` when
`g` is analytic on an open neighborhood of the closed rectangle. -/
theorem rect_contour_shift_simple_pole {g : ℂ → ℂ} {Y₀ a b : ℝ}
    (hY₀ : 0 < Y₀) (ha : a < 0) (hb : 0 < b)
    (U : Set ℂ) (hU_open : IsOpen U)
    (hRect_sub : Complex.Rectangle ((a : ℂ) - (Y₀ : ℂ) * I) ((b : ℂ) + (Y₀ : ℂ) * I) ⊆ U)
    (hg : DifferentiableOn ℂ g U) :
    let F : ℂ → ℂ := fun w ↦ g w * (Y₀ : ℂ) ^ w / w
    ((2 * π : ℝ) : ℂ)⁻¹ * (∫ u in (-Y₀)..Y₀, F ((b : ℂ) + (u : ℂ) * I)) =
      g 0 +
      (2 * (π : ℂ) * I)⁻¹ *
        ((∫ x in a..b, F ((x : ℂ) + (Y₀ : ℂ) * I)) -
         (∫ x in a..b, F ((x : ℂ) + ((-Y₀ : ℝ) : ℂ) * I)) +
         I * ∫ u in (-Y₀)..Y₀, F ((a : ℂ) + (u : ℂ) * I)) := by
  intro F
  set z_bl : ℂ := (a : ℂ) - (Y₀ : ℂ) * I
  set w_tr : ℂ := (b : ℂ) + (Y₀ : ℂ) * I
  have hzw : z_bl.re = a ∧ z_bl.im = -Y₀ ∧ w_tr.re = b ∧ w_tr.im = Y₀ := by simp [z_bl, w_tr]
  obtain ⟨hz_re, hz_im, hw_re, hw_im⟩ := hzw
  have hF_diff : DifferentiableOn ℂ F (U \ (↑({0} : Finset ℂ) : Set ℂ)) := fun w ⟨hwU, hw0⟩ ↦ by
    have hw_ne : w ≠ 0 := by simpa using hw0
    dsimp only [F]
    exact DifferentiableWithinAt.div
      (DifferentiableWithinAt.mul ((hg w hwU).mono Set.sdiff_subset)
        ((Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
          (Or.inl (ofReal_ne_zero.mpr hY₀.ne'))).differentiableAt.differentiableWithinAt))
      differentiableAt_id.differentiableWithinAt hw_ne
  have hfront_off : ∀ w ∈ frontier (Complex.Rectangle z_bl w_tr),
      w ∉ (↑({0} : Finset ℂ) : Set ℂ) := by
    intro w hw hmem
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hmem; subst hmem
    rw [Complex.frontier_rectangle z_bl w_tr, hz_re, hw_re, hz_im, hw_im,
      Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hw
    simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_Icc, zero_re, zero_im] at hw
    rcases hw with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith
  have h0_mem : (0 : ℂ) ∈ U := hRect_sub (by
    rw [Complex.Rectangle, Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im,
      Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
    simp [ha.le, hb.le, hY₀.le])
  have hmer_F : ∀ w ∈ U, MeromorphicAt F w := fun w hw ↦
    (((hg.analyticAt (hU_open.mem_nhds hw)).meromorphicAt.mul
      ((Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
        (Or.inl (ofReal_ne_zero.mpr hY₀.ne'))).analyticAt w).meromorphicAt).div
      analyticAt_id.meromorphicAt)
  have hres0 : TauCeti.Contour.residue F 0 = g 0 := by
    refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (hmer_F 0 h0_mem) ?_
    have hcont : ContinuousAt (fun w : ℂ ↦ g w * (Y₀ : ℂ) ^ w) 0 :=
      ((hg.analyticAt (hU_open.mem_nhds h0_mem)).continuousAt).mul
        ((Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
          (Or.inl (ofReal_ne_zero.mpr hY₀.ne'))).continuous.continuousAt)
    have hlim : Tendsto (fun w : ℂ ↦ g w * (Y₀ : ℂ) ^ w) (𝓝[≠] 0) (𝓝 (g 0)) := by
      have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
      simpa using h
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w (hw0 : w ≠ 0)
    dsimp only [F]; rw [sub_zero, mul_div_cancel₀ _ hw0]
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous
    hU_open hF_diff (fun s _ hsU ↦ hmer_F s hsU)
    (Complex.isPiecewiseC1On_rectBoundary z_bl w_tr)
    (fun t _ ↦ hRect_sub (Complex.rectBoundary_mem_rectangle t)) (by simp)
    (fun t _ ↦ hfront_off _ (Complex.rectBoundary_mem_frontier t))
    (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub)
  have hsum_res : ∑ s ∈ ({0} : Finset ℂ),
      TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 s *
        TauCeti.Contour.residue F s = g 0 := by
    rw [Finset.sum_singleton,
      TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
        rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
        simp only [zero_re, zero_im, Set.mem_Ioo]
        exact ⟨⟨ha, hb⟩, ⟨by linarith, hY₀⟩⟩), one_mul, hres0]
  have hrect_int := Complex.integral_rectBoundary (hF_diff.continuousOn.mono fun w hw ↦
    ⟨hRect_sub ((Complex.isClosed_rectangle z_bl w_tr).frontier_subset hw), hfront_off w hw⟩)
  rw [hz_re, hw_re, hz_im, hw_im] at hrect_int
  rw [hrect_int, hsum_res] at hres
  have h2piI_ne : (2 * (π : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hI_right : I * (∫ u in (-Y₀)..Y₀, F ((b : ℂ) + (u : ℂ) * I)) =
      2 * (π : ℂ) * I * g 0 +
      ((∫ x in a..b, F ((x : ℂ) + (Y₀ : ℂ) * I)) -
       (∫ x in a..b, F ((x : ℂ) + ((-Y₀ : ℝ) : ℂ) * I)) +
       I * ∫ u in (-Y₀)..Y₀, F ((a : ℂ) + (u : ℂ) * I)) := by
    have hres' :
        (∫ x in a..b, F ((x : ℂ) + ((-Y₀ : ℝ) : ℂ) * I)) -
        (∫ x in a..b, F ((x : ℂ) + (Y₀ : ℂ) * I)) +
        I * (∫ u in (-Y₀)..Y₀, F ((b : ℂ) + (u : ℂ) * I)) -
        I * (∫ u in (-Y₀)..Y₀, F ((a : ℂ) + (u : ℂ) * I)) =
        2 * (π : ℂ) * I * g 0 := by
      simpa only [smul_eq_mul, ofReal_neg] using hres
    linear_combination hres'
  have hmul := congrArg (fun z ↦ (2 * (π : ℂ) * I)⁻¹ * z) hI_right
  have hlhs : (2 * (π : ℂ) * I)⁻¹ * (I * ∫ u in (-Y₀)..Y₀, F ((b : ℂ) + (u : ℂ) * I)) =
      ((2 * π : ℝ) : ℂ)⁻¹ * ∫ u in (-Y₀)..Y₀, F ((b : ℂ) + (u : ℂ) * I) := by
    push_cast; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [hlhs, mul_add, ← mul_assoc, inv_mul_cancel₀ h2piI_ne, one_mul] at hmul
  exact hmul

end Papers.arxiv_2404_17250
