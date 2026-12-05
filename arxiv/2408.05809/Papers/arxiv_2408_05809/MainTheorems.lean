/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nisha Bohra, Gopal Datt, Ritesh Pal,
   "Lappan's five-point theorem for {\phi}-Normal Harmonic Mappings", arXiv:2408.05809,
   https://arxiv.org/abs/2408.05809. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05809.Defs

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# Sound Main Results for Bohra–Datt–Pal (`arXiv:2408.05809`)

This module proves the valid rescaling normality criterion of Bohra, Datt, and Pal
(*Lappan's five-point theorem for $\varphi$-Normal Harmonic Mappings*, `arXiv:2408.05809`,
`main.tex:212-217`, `main.tex:398-421`), together with an explicit non-vacuity
witness showing that all standing and convexity hypotheses hold jointly. Note that the Zalcman,
five-point, and four-point claims (`\label{T M: Zalcman}`, and
`\label{T: four point}`) are false as stated and are refuted in
`Papers.arxiv_2408_05809.Counterexamples`.

## Main declarations

* `Papers.arxiv_2408_05809.theorem_1_4`: rescaling normality criterion (`\label{T: new Z}`,
  `main.tex:212-217`), proved directly via `ConvexOn.slope_mono_adjacent` at
  `w = 2 * ‖zseq n‖ - 1` without assuming differentiability of `φ`, using
  `Complex.exists_subseq_marty_harmonic_entire_of_eventually`.
* `Papers.arxiv_2408_05809.theorem_1_4_nonvacuity`: explicit concrete non-vacuity witness
  `(φ(r) = (1 - r)⁻², f(z) = z, z_n = 1 - 1/(n + 2))` satisfying all hypotheses of `theorem_1_4`
  and verifying its conclusion.

## Source correspondence

* `main.tex:212-217`, `main.tex:398-421`: `theorem_1_4`.

## Formalization Notes

* `main.tex:416-418` writes `\psi'(|z_n|)` as if `\varphi` were differentiable and writes
  `\leq 1` in `main.tex:419` instead of `\leq 2 M`; the proof here avoids differentiability of
  `\varphi` via `ConvexOn.slope_mono_adjacent` and carries the sharp constant `2 * M`.
-/

public section

open Filter InnerProductSpace Metric Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2408_05809

/-- If `φ : [0, 1) → (0, ∞)` is increasing with `1 / φ` convex and `φ(r)(1 - r) → ∞` as
`r → 1⁻`, and `f` is `φ`-normal on `unitDisc`, then for any sequence `zseq n ∈ unitDisc` with
`‖zseq n‖ → 1`, the rescaled sequence `z ↦ f (zseq n + z / φ ‖zseq n‖)` is a harmonic normal
family on `ℂ`. -/
theorem theorem_1_4 {f : ℂ → ℂ} {φ : ℝ → ℝ}
    (hφ_pos : ∀ r ∈ Set.Ico (0 : ℝ) 1, 0 < φ r)
    (hφ_mono : MonotoneOn φ (Set.Ico (0 : ℝ) 1))
    (hφ_conv : ConvexOn ℝ (Set.Ico (0 : ℝ) 1) (fun r ↦ (φ r)⁻¹))
    (hφ_lim : Filter.Tendsto (fun r : ℝ ↦ φ r * (1 - r)) (𝓝[<] 1) Filter.atTop)
    (hf_norm : IsPhiNormalHarmonicMapping φ f)
    {zseq : ℕ → ℂ} (hz_mem : ∀ n, zseq n ∈ unitDisc)
    (hz_lim : Filter.Tendsto (fun n ↦ ‖zseq n‖) Filter.atTop (𝓝 1)) :
    Complex.IsHarmonicNormalFamilyOn (fun n z ↦ f (zseq n + z / (φ ‖zseq n‖ : ℂ))) Set.univ := by
  obtain ⟨hf_harm, M, hM_raw⟩ := (isPhiNormalHarmonicMapping_iff_mul hφ_pos).mp hf_norm
  have hM0 : 0 ≤ M := by
    have h0 := hM_raw 0 zero_mem_unitDisc
    have hφ0 : 0 < φ ‖(0 : ℂ)‖ := hφ_pos ‖(0 : ℂ)‖ ⟨norm_nonneg _, by simp⟩
    have hf0 : 0 ≤ Complex.harmonicSphericalDeriv f 0 :=
      Complex.harmonicSphericalDeriv_nonneg f 0
    nlinarith
  have hdisc_ball : HarmonicOnNhd f (Metric.ball (0 : ℂ) 1) := by
    simpa only [unitDisc_def] using hf_harm
  obtain ⟨h, g, hh_an, hg_an, _, hdecomp⟩ :=
    Complex.exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hdisc_ball
  refine Complex.exists_subseq_marty_harmonic_entire_of_eventually fun R hR ↦ ⟨2 * M, ?_⟩
  let ψ : ℝ → ℝ := fun r ↦ (φ r)⁻¹
  have hψ_lim : Filter.Tendsto (fun r : ℝ ↦ ψ r / (1 - r)) (𝓝[<] 1) (𝓝 0) := by
    have hinv := Filter.Tendsto.inv_tendsto_atTop hφ_lim
    refine hinv.congr' ?_
    filter_upwards with r
    dsimp only [ψ]
    rw [Pi.inv_apply, mul_inv, div_eq_mul_inv]
  have hz_lt : Filter.Tendsto (fun n ↦ ‖zseq n‖) Filter.atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz_lim, Eventually.of_forall fun n ↦ mem_unitDisc_iff.mp (hz_mem n)⟩
  have hw_lt : Filter.Tendsto (fun n ↦ 2 * ‖zseq n‖ - 1) Filter.atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
    · have h2 : Filter.Tendsto (fun n ↦ 2 * ‖zseq n‖ - 1) Filter.atTop (𝓝 (2 * (1 : ℝ) - 1)) :=
        (tendsto_const_nhds.mul hz_lim).sub tendsto_const_nhds
      norm_num at h2
      exact h2
    · have hx : ‖zseq n‖ < 1 := mem_unitDisc_iff.mp (hz_mem n)
      rw [Set.mem_Iio]
      linarith
  have hev_half : ∀ᶠ n in Filter.atTop, (1 / 2 : ℝ) ≤ ‖zseq n‖ :=
    hz_lim.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hev_x : ∀ᶠ n in Filter.atTop, ψ ‖zseq n‖ / (1 - ‖zseq n‖) ≤ 1 / (2 * R) :=
    (hψ_lim.comp hz_lt).eventually (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * R)))
  have hev_w : ∀ᶠ n in Filter.atTop,
      ψ (2 * ‖zseq n‖ - 1) / (1 - (2 * ‖zseq n‖ - 1)) ≤ 1 / (4 * R) :=
    (hψ_lim.comp hw_lt).eventually (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / (4 * R)))
  filter_upwards [hev_half, hev_x, hev_w] with n hx_half hx_ratio hw_ratio
  set x : ℝ := ‖zseq n‖
  set w : ℝ := 2 * x - 1
  have hx_lt1 : x < 1 := mem_unitDisc_iff.mp (hz_mem n)
  have hx_nn : 0 ≤ x := norm_nonneg _
  have hx_mem : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx_nn, hx_lt1⟩
  have hw_mem : w ∈ Set.Ico (0 : ℝ) 1 := ⟨by dsimp [w]; linarith, by dsimp [w]; linarith⟩
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx_lt1
  have hφx_pos : 0 < φ x := hφ_pos x hx_mem
  have hψx_pos : 0 < ψ x := inv_pos.mpr hφx_pos
  have hR_step : R * ψ x ≤ (1 - x) / 2 := by
    have h1 : ψ x ≤ (1 - x) / (2 * R) := by
      have hmul := mul_le_mul_of_nonneg_right hx_ratio h1x_pos.le
      rw [div_mul_cancel₀ _ h1x_pos.ne'] at hmul
      calc ψ x ≤ 1 / (2 * R) * (1 - x) := hmul
        _ = (1 - x) / (2 * R) := by ring
    have h2 : R * ((1 - x) / (2 * R)) = (1 - x) / 2 := by
      field_simp [hR.ne']
    linarith [mul_le_mul_of_nonneg_left h1 hR.le]
  set uR : ℝ := x + R * ψ x
  have huR_lt1 : uR < 1 := by dsimp [uR]; linarith
  have huR_mem : uR ∈ Set.Ico (0 : ℝ) 1 := ⟨by dsimp [uR]; positivity, huR_lt1⟩
  have hwx : w < x := by dsimp [w]; linarith
  have hxuR : x < uR := by dsimp [uR]; nlinarith
  have hslope := hφ_conv.slope_mono_adjacent hw_mem huR_mem hwx hxuR
  have hxw_eq : x - w = 1 - x := by dsimp [w]; ring
  have huRx_eq : uR - x = R * ψ x := by dsimp [uR]; ring
  have h1w_eq : 1 - w = 2 * (1 - x) := by dsimp [w]; ring
  have hψw_le : R * (ψ w / (1 - x)) ≤ 1 / 2 := by
    have hw_eq2 : ψ w / (1 - w) = ψ w / (2 * (1 - x)) := by rw [h1w_eq]
    rw [hw_eq2] at hw_ratio
    have h4 : 2 * R * (ψ w / (2 * (1 - x))) ≤ 2 * R * (1 / (4 * R)) :=
      mul_le_mul_of_nonneg_left hw_ratio (by positivity)
    have hlhs : 2 * R * (ψ w / (2 * (1 - x))) = R * (ψ w / (1 - x)) := by
      field_simp [h1x_pos.ne']
    have hrhs : 2 * R * (1 / (4 * R)) = 1 / 2 := by
      field_simp [hR.ne']
      ring
    linarith
  have hψuR_ge : ψ x / 2 ≤ ψ uR := by
    have huRx_pos : 0 < uR - x := sub_pos.mpr hxuR
    have hmul := mul_le_mul_of_nonneg_left hslope huRx_pos.le
    rw [mul_div_cancel₀ _ huRx_pos.ne'] at hmul
    rw [hxw_eq, huRx_eq] at hmul
    have hψx_neg : -ψ w ≤ ψ x - ψ w := by linarith
    have hdiv_ge : -(ψ w / (1 - x)) ≤ (ψ x - ψ w) / (1 - x) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right hψx_neg h1x_pos.le
    have hmul2 : -(R * (ψ w / (1 - x))) * ψ x ≤ R * ψ x * ((ψ x - ψ w) / (1 - x)) := by
      have h3 := mul_le_mul_of_nonneg_left hdiv_ge (by positivity : 0 ≤ R * ψ x)
      linarith
    have hmul3 : -(1 / 2 : ℝ) * ψ x ≤ -(R * (ψ w / (1 - x))) * ψ x := by
      nlinarith [hψx_pos]
    linarith
  have hmaps : MapsTo (fun z : ℂ ↦ zseq n + z / (φ x : ℂ)) (Metric.ball 0 R)
      (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz ⊢
    have hdiv_norm : ‖z / (φ x : ℂ)‖ < R * ψ x := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hφx_pos]
      dsimp [ψ]
      rw [div_eq_mul_inv]
      exact mul_lt_mul_of_pos_right hz (inv_pos.mpr hφx_pos)
    calc
      ‖zseq n + z / (φ x : ℂ)‖ ≤ ‖zseq n‖ + ‖z / (φ x : ℂ)‖ := norm_add_le _ _
      _ < x + R * ψ x := by linarith
      _ = uR := rfl
      _ < 1 := huR_lt1
  let σ : ℂ → ℂ := fun z ↦ zseq n + z / (φ x : ℂ)
  have hσ_diff : Differentiable ℂ σ :=
    (differentiable_const (zseq n)).add (differentiable_id.div_const (φ x : ℂ))
  have hσ_an : AnalyticOnNhd ℂ σ (Metric.ball (0 : ℂ) R) := fun z _ ↦ hσ_diff.analyticAt z
  have hh_comp : AnalyticOnNhd ℂ (h ∘ σ) (Metric.ball (0 : ℂ) R) :=
    hh_an.comp hσ_an hmaps
  have hg_comp : AnalyticOnNhd ℂ (g ∘ σ) (Metric.ball (0 : ℂ) R) :=
    hg_an.comp hσ_an hmaps
  have hF_harm : HarmonicOnNhd (fun z ↦ f (σ z)) (Metric.ball (0 : ℂ) R) := by
    have hsum : HarmonicOnNhd (fun z ↦ (h ∘ σ) z + conj ((g ∘ σ) z)) (Metric.ball (0 : ℂ) R) :=
      Complex.harmonicOnNhd_add_conj_of_analyticOnNhd hh_comp hg_comp
    intro z hz
    refine (harmonicAt_congr_nhds ?_).mp (hsum z hz)
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    exact (hdecomp (σ w) (hmaps hw)).symm
  refine ⟨hF_harm, fun z hz ↦ ?_⟩
  have hζ_mem : σ z ∈ Metric.ball (0 : ℂ) 1 := hmaps hz
  have hζ_disc : σ z ∈ unitDisc := by simpa [unitDisc_def] using hζ_mem
  have hζ_diff : DifferentiableAt ℝ f (σ z) :=
    (hdisc_ball (σ z) hζ_mem).1.differentiableAt two_ne_zero
  have hσ_eq : (fun w ↦ f (zseq n + w / (φ x : ℂ))) =
      fun w ↦ f (zseq n + ((φ x : ℂ)⁻¹) * w) := by
    funext w
    rw [div_eq_inv_mul]
  have hscale : Complex.harmonicSphericalDeriv (fun w ↦ f (zseq n + w / (φ x : ℂ))) z =
      (φ x)⁻¹ * Complex.harmonicSphericalDeriv f (σ z) := by
    rw [hσ_eq]
    have hcomp := Complex.harmonicSphericalDeriv_comp_affine (f := f) (z₀ := zseq n)
      ((φ x : ℂ)⁻¹) (ζ := z) (by simpa only [σ, div_eq_inv_mul] using hζ_diff)
    have hnorm_inv : ‖((φ x : ℂ)⁻¹)‖ = (φ x)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hφx_pos]
    simpa only [σ, div_eq_inv_mul, hnorm_inv] using hcomp
  have hφ_le : φ ‖σ z‖ ≤ φ uR := by
    refine hφ_mono ⟨norm_nonneg _, mem_ball_zero_iff.mp hζ_mem⟩ huR_mem ?_
    have hdiv_norm : ‖z / (φ x : ℂ)‖ ≤ R * ψ x := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hφx_pos]
      dsimp [ψ]
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hz).le (inv_pos.mpr hφx_pos).le
    calc
      ‖σ z‖ ≤ ‖zseq n‖ + ‖z / (φ x : ℂ)‖ := norm_add_le _ _
      _ ≤ x + R * ψ x := by linarith
      _ = uR := rfl
  have hψ_uR_pos : 0 < ψ uR := inv_pos.mpr (hφ_pos uR huR_mem)
  have hratio_le : φ ‖σ z‖ / φ x ≤ 2 := by
    have hle1 : φ ‖σ z‖ / φ x ≤ φ uR / φ x := div_le_div_of_nonneg_right hφ_le hφx_pos.le
    have heq2 : φ uR / φ x = ψ x / ψ uR := by
      dsimp [ψ]
      have hφ_uR_pos : 0 < φ uR := hφ_pos uR huR_mem
      field_simp [hφx_pos.ne', hφ_uR_pos.ne']
    have hle2 : ψ x / ψ uR ≤ 2 := (div_le_iff₀ hψ_uR_pos).mpr (by linarith)
    exact hle1.trans (heq2.le.trans hle2)
  have hbd_f : Complex.harmonicSphericalDeriv f (σ z) ≤ M * φ ‖σ z‖ := hM_raw (σ z) hζ_disc
  calc
    Complex.harmonicSphericalDeriv (fun w ↦ f (zseq n + w / (φ x : ℂ))) z
        = (φ x)⁻¹ * Complex.harmonicSphericalDeriv f (σ z) := hscale
    _ ≤ (φ x)⁻¹ * (M * φ ‖σ z‖) := mul_le_mul_of_nonneg_left hbd_f (inv_nonneg.mpr hφx_pos.le)
    _ = M * (φ ‖σ z‖ / φ x) := by ring
    _ ≤ M * 2 := mul_le_mul_of_nonneg_left hratio_le hM0
    _ = 2 * M := by ring

/-- Concrete non-vacuity witness showing that `φ(r) = ((1 - r)^2)⁻¹`, `f(z) = z`, and
`z_n = 1 - 1 / (n + 2)` satisfy every rescaling-normality hypothesis and verify the conclusion. -/
theorem theorem_1_4_nonvacuity :
    let φ : ℝ → ℝ := fun r ↦ ((1 - r) ^ 2)⁻¹
    let f : ℂ → ℂ := id
    let zseq : ℕ → ℂ := fun n ↦ ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ)
    (∀ r ∈ Set.Ico (0 : ℝ) 1, 0 < φ r) ∧
      MonotoneOn φ (Set.Ico (0 : ℝ) 1) ∧
      ConvexOn ℝ (Set.Ico (0 : ℝ) 1) (fun r ↦ (φ r)⁻¹) ∧
      Filter.Tendsto (fun r : ℝ ↦ φ r * (1 - r)) (𝓝[<] 1) Filter.atTop ∧
      IsPhiNormalHarmonicMapping φ f ∧
      (∀ n, zseq n ∈ unitDisc) ∧
      Filter.Tendsto (fun n ↦ ‖zseq n‖) Filter.atTop (𝓝 1) ∧
      Complex.IsHarmonicNormalFamilyOn (fun n z ↦ f (zseq n + z / (φ ‖zseq n‖ : ℂ))) Set.univ := by
  intro φ f zseq
  have hφ_pos : ∀ r ∈ Set.Ico (0 : ℝ) 1, 0 < φ r := fun r hr ↦ by
    have h1 : 0 < 1 - r := sub_pos.mpr hr.2
    dsimp [φ]
    positivity
  have hφ_mono : MonotoneOn φ (Set.Ico (0 : ℝ) 1) := fun r₁ hr₁ r₂ hr₂ hle ↦ by
    dsimp [φ]
    have h1r₂ : 0 < 1 - r₂ := sub_pos.mpr hr₂.2
    have hsq : (1 - r₂) ^ 2 ≤ (1 - r₁) ^ 2 := by nlinarith [hr₁.1, hr₂.1, hr₁.2, hr₂.2]
    exact inv_anti₀ (by positivity) hsq
  have hφ_conv : ConvexOn ℝ (Set.Ico (0 : ℝ) 1) (fun r ↦ (φ r)⁻¹) := by
    refine ⟨convex_Ico 0 1, fun r₁ _ r₂ _ a b ha hb hab ↦ ?_⟩
    have hsimp (r : ℝ) : (φ r)⁻¹ = (1 - r) ^ 2 := inv_inv ((1 - r) ^ 2)
    simp only [hsimp, smul_eq_mul]
    have hdiff :
        a * (1 - r₁) ^ 2 + b * (1 - r₂) ^ 2 - (1 - (a * r₁ + b * r₂)) ^ 2 =
          a * b * (r₁ - r₂) ^ 2 := by
      have hb_eq : b = 1 - a := by linarith
      rw [hb_eq]
      ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (r₁ - r₂))]
  have hφ_lim : Filter.Tendsto (fun r : ℝ ↦ φ r * (1 - r)) (𝓝[<] 1) Filter.atTop := by
    have h1 : Filter.Tendsto (fun r : ℝ ↦ (1 - r)⁻¹) (𝓝[<] 1) Filter.atTop := by
      refine Filter.Tendsto.inv_tendsto_nhdsGT_zero ?_
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_of_mem self_mem_nhdsWithin fun r hr ↦ sub_pos.mpr hr⟩
      have hc : Filter.Tendsto (fun r : ℝ ↦ 1 - r) (𝓝 1) (𝓝 (1 - 1 : ℝ)) :=
        tendsto_const_nhds.sub tendsto_id
      simpa using hc.mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr (ne_of_gt hr)
    dsimp [φ]
    field_simp [h1r]
  have hf_norm : IsPhiNormalHarmonicMapping φ f := by
    rw [isPhiNormalHarmonicMapping_iff_mul hφ_pos]
    refine ⟨fun z _ ↦ analyticAt_id.harmonicAt, 1, fun z hz ↦ ?_⟩
    have hfz : Complex.harmonicSphericalDeriv f z ≤ 1 := by
      rw [Complex.harmonicSphericalDeriv_eq_sphericalDeriv differentiableAt_id,
        Complex.sphericalDeriv_complex_eq, deriv_id]
      have hden : (1 : ℝ) ≤ 1 + ‖z‖ ^ 2 := by linarith [sq_nonneg ‖z‖]
      simpa [f] using div_le_one_of_le₀ hden (by positivity)
    have hφz : 1 ≤ φ ‖z‖ := by
      dsimp [φ]
      have h1z : 0 < (1 - ‖z‖) ^ 2 := pow_pos (sub_pos.mpr (mem_unitDisc_iff.mp hz)) 2
      have hle : (1 - ‖z‖) ^ 2 ≤ 1 := by nlinarith [norm_nonneg z, mem_unitDisc_iff.mp hz]
      exact (one_le_inv₀ h1z).mpr hle
    linarith
  have hz_mem : ∀ n, zseq n ∈ unitDisc := fun n ↦ by
    rw [mem_unitDisc_iff]
    dsimp [zseq]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    · have hp : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    · have hn : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith
      have hd : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ hn (by positivity)
      linarith
  have hz_lim : Filter.Tendsto (fun n ↦ ‖zseq n‖) Filter.atTop (𝓝 1) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) Filter.atTop (𝓝 1) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) := by
        refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp
          (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
        dsimp [Function.comp]
        push_cast
        ring_nf
      simpa using tendsto_const_nhds.sub h0
    refine h1.congr fun n ↦ ?_
    dsimp [zseq]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    have hn : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith
    have hd : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ hn (by positivity)
    linarith
  exact ⟨hφ_pos, hφ_mono, hφ_conv, hφ_lim, hf_norm, hz_mem, hz_lim,
    theorem_1_4 hφ_pos hφ_mono hφ_conv hφ_lim hf_norm hz_mem hz_lim⟩

end Papers.arxiv_2408_05809
