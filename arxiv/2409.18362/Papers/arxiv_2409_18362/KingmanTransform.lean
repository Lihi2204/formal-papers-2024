module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinlong Du, Harsha Honnappa, "Renewal
   Processes Represented as Doubly Stochastic Poisson Processes", arXiv:2409.18362,
   https://arxiv.org/abs/2409.18362v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Kingman's Laplace–Stieltjes Transform, Analytic Regularity, and Transform Inversion

This module defines Kingman's Laplace–Stieltjes transform `kingmanLST` appearing in Xinlong Du and
Harsha Honnappa, *Renewal Processes Represented as Doubly Stochastic Poisson Processes*
(`arXiv:2409.18362v1`, Sections 2, 4.1, and 5), establishes its positivity, bounds, high-frequency
asymptotics, negative-argument continuation under an exponential-moment hypothesis, derivatives on
`[0, ∞)` and at `0`, and the Section 5 algebraic inversion formula recovering the Laplace–Stieltjes
transform of the off-time distribution `G`.

## Main declarations

* `Papers.arxiv_2409_18362.kingmanLST`, `kingmanLST_def`, `kingmanLST_zero`, `kingmanLST_pos`,
  `kingmanLST_le_one`, `kingmanLST_dirac_zero`, `kingmanLST_eq_div_integral_exp`,
  `tendsto_kingmanLST_mul_atTop`, `exists_pos_kingmanLST_window`,
  `exists_pos_kingmanLST_pos_of_integrable_exp`.
* `Papers.arxiv_2409_18362.kingman_phiG_inversion`, `hasDerivWithinAt_kingmanLST_zero`,
  `hasDerivAt_kingmanLST_of_pos`, `hasDerivAt_kingmanLST_zero_of_integrable_exp`,
  `hasDerivWithinAt_phiG_inversion`, `deriv_phiG_inversion_zero`.

## Source correspondence

* Section 2 of `main.tex` (exponential-moment neighborhood
  `[-h, ∞)`): `exists_pos_kingmanLST_window`, `exists_pos_kingmanLST_pos_of_integrable_exp`.
* Section 4.1 of `main.tex`:
  `kingmanLST`, `kingmanLST_eq_div_integral_exp`, `tendsto_kingmanLST_mul_atTop`.
* Section 5 of `main.tex`:
  `kingman_phiG_inversion`, `hasDerivWithinAt_kingmanLST_zero`, `hasDerivAt_kingmanLST_of_pos`,
  `hasDerivAt_kingmanLST_zero_of_integrable_exp`, `hasDerivWithinAt_phiG_inversion`,
  `deriv_phiG_inversion_zero`, `kingmanLST_dirac_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_18362

/-! ### Kingman's Laplace–Stieltjes transform -/

section KingmanLST

/-- Kingman's Laplace–Stieltjes transform associated with on-state Poisson rate `lam`, switch-off
rate `k`, and off-time distribution `G` on `ℝ≥0`, evaluated at `θ : ℝ`. -/
def kingmanLST (lam k : ℝ) (G : Measure ℝ≥0) (θ : ℝ) : ℝ :=
  lam / (lam + θ + k * ∫ z : ℝ≥0, (1 - Real.exp (-θ * (z : ℝ))) ∂G)

/-- Defining formula for `kingmanLST`. -/
theorem kingmanLST_def (lam k : ℝ) (G : Measure ℝ≥0) (θ : ℝ) :
    kingmanLST lam k G θ =
      lam / (lam + θ + k * ∫ z : ℝ≥0, (1 - Real.exp (-θ * (z : ℝ))) ∂G) := by rfl

/-- Evaluation of `kingmanLST` at `θ = 0` for any nonzero `lam`. -/
@[simp, grind =]
theorem kingmanLST_zero {lam : ℝ} (hlam : lam ≠ 0) (k : ℝ) (G : Measure ℝ≥0) :
    kingmanLST lam k G 0 = 1 := by
  simp [kingmanLST_def, hlam]

/-- When `G = Measure.dirac 0`, `kingmanLST` reduces to the exponential Laplace–Stieltjes
transform `lam / (lam + θ)`. -/
@[simp, grind =]
theorem kingmanLST_dirac_zero (lam k θ : ℝ) :
    kingmanLST lam k (Measure.dirac 0) θ = lam / (lam + θ) := by
  simp [kingmanLST_def]

private lemma integrable_exp_neg_mul_nnreal_of_nonneg {G : Measure ℝ≥0} [IsFiniteMeasure G]
    {θ : ℝ} (hθ : 0 ≤ θ) :
    Integrable (fun z : ℝ≥0 ↦ Real.exp (-θ * (z : ℝ))) G := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ) z.coe_nonneg

private lemma integrable_one_sub_exp_neg_mul_nnreal_of_nonneg {G : Measure ℝ≥0}
    [IsFiniteMeasure G] {θ : ℝ} (hθ : 0 ≤ θ) :
    Integrable (fun z : ℝ≥0 ↦ 1 - Real.exp (-θ * (z : ℝ))) G :=
  (integrable_const (1 : ℝ)).sub (integrable_exp_neg_mul_nnreal_of_nonneg hθ)

private lemma isFiniteMeasure_of_integrable_exp_nnreal {G : Measure ℝ≥0} {h : ℝ} (hh : 0 ≤ h)
    (hG : Integrable (fun z : ℝ≥0 ↦ Real.exp (h * (z : ℝ))) G) :
    IsFiniteMeasure G := by
  have h1 : Integrable (fun _ : ℝ≥0 ↦ (1 : ℝ)) G := by
    refine hG.mono' aestronglyMeasurable_const (ae_of_all _ fun z ↦ ?_)
    rw [norm_one]
    exact Real.one_le_exp (mul_nonneg hh z.coe_nonneg)
  exact (integrable_const_iff_isFiniteMeasure one_ne_zero).mp h1

private lemma integrable_exp_neg_mul_nnreal_of_le {G : Measure ℝ≥0} {h θ : ℝ}
    (hG : Integrable (fun z : ℝ≥0 ↦ Real.exp (h * (z : ℝ))) G) (hθ : -h ≤ θ) :
    Integrable (fun z : ℝ≥0 ↦ Real.exp (-θ * (z : ℝ))) G := by
  refine hG.mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le.mp hθ) z.coe_nonneg)

private lemma integrable_one_sub_exp_neg_mul_nnreal_of_le {G : Measure ℝ≥0} {h θ : ℝ} (hh : 0 ≤ h)
    (hG : Integrable (fun z : ℝ≥0 ↦ Real.exp (h * (z : ℝ))) G) (hθ : -h ≤ θ) :
    Integrable (fun z : ℝ≥0 ↦ 1 - Real.exp (-θ * (z : ℝ))) G := by
  have hfin : IsFiniteMeasure G := isFiniteMeasure_of_integrable_exp_nnreal hh hG
  exact (integrable_const (1 : ℝ)).sub (integrable_exp_neg_mul_nnreal_of_le hG hθ)

private lemma integral_one_sub_exp_neg_mul_nnreal_nonneg {G : Measure ℝ≥0} {θ : ℝ} (hθ : 0 ≤ θ) :
    0 ≤ ∫ z : ℝ≥0, (1 - Real.exp (-θ * (z : ℝ))) ∂G := by
  refine integral_nonneg fun z ↦ sub_nonneg.mpr ?_
  rw [Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ) z.coe_nonneg

private lemma kingmanLST_denom_pos_of_nonneg {lam k : ℝ} (hlam : 0 < lam) (hk : 0 ≤ k)
    (G : Measure ℝ≥0) {θ : ℝ} (hθ : 0 ≤ θ) :
    0 < lam + θ + k * ∫ z : ℝ≥0, (1 - Real.exp (-θ * (z : ℝ))) ∂G := by
  have hi : 0 ≤ ∫ z : ℝ≥0, (1 - Real.exp (-θ * (z : ℝ))) ∂G :=
    integral_one_sub_exp_neg_mul_nnreal_nonneg hθ
  linarith [mul_nonneg hk hi]

/-- For `0 < lam`, `0 ≤ k`, `0 ≤ θ`, and any measure `G`, `kingmanLST lam k G θ` is strictly
positive. -/
theorem kingmanLST_pos {lam k : ℝ} (hlam : 0 < lam) (hk : 0 ≤ k) {G : Measure ℝ≥0}
    {θ : ℝ} (hθ : 0 ≤ θ) :
    0 < kingmanLST lam k G θ := by
  rw [kingmanLST_def]
  exact div_pos hlam (kingmanLST_denom_pos_of_nonneg hlam hk G hθ)

/-- For `0 ≤ lam`, `0 ≤ k`, `0 ≤ θ`, and any measure `G`, `kingmanLST lam k G θ ≤ 1`. -/
theorem kingmanLST_le_one {lam k : ℝ} (hlam : 0 ≤ lam) (hk : 0 ≤ k) {G : Measure ℝ≥0}
    {θ : ℝ} (hθ : 0 ≤ θ) :
    kingmanLST lam k G θ ≤ 1 := by
  rw [kingmanLST_def]
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp
  · have hden : 0 < lam + θ + k * ∫ z : ℝ≥0, (1 - Real.exp (-θ * (z : ℝ))) ∂G :=
      kingmanLST_denom_pos_of_nonneg hlam_pos hk G hθ
    rw [div_le_one hden]
    have hi : 0 ≤ ∫ z : ℝ≥0, (1 - Real.exp (-θ * (z : ℝ))) ∂G :=
      integral_one_sub_exp_neg_mul_nnreal_nonneg hθ
    linarith [mul_nonneg hk hi]

/-- Rewriting `kingmanLST` in terms of `∫ exp (-θ z) dG` whenever `exp (-θ z)` is
`G`-integrable. -/
theorem kingmanLST_eq_div_integral_exp_of_integrable (lam k : ℝ) {G : Measure ℝ≥0}
    [IsProbabilityMeasure G] {θ : ℝ}
    (hG : Integrable (fun z : ℝ≥0 ↦ Real.exp (-θ * (z : ℝ))) G) :
    kingmanLST lam k G θ =
      lam / (lam + k + θ - k * ∫ z : ℝ≥0, Real.exp (-θ * (z : ℝ)) ∂G) := by
  rw [kingmanLST_def, integral_sub (integrable_const (1 : ℝ)) hG, integral_const, probReal_univ,
    smul_eq_mul, mul_one]
  ring_nf

/-- Rewriting `kingmanLST` in terms of the Laplace–Stieltjes transform `∫ exp (-θ z) dG` for a
probability measure `G` and `0 ≤ θ`. -/
theorem kingmanLST_eq_div_integral_exp (lam k : ℝ) {G : Measure ℝ≥0} [IsProbabilityMeasure G]
    {θ : ℝ} (hθ : 0 ≤ θ) :
    kingmanLST lam k G θ =
      lam / (lam + k + θ - k * ∫ z : ℝ≥0, Real.exp (-θ * (z : ℝ)) ∂G) :=
  kingmanLST_eq_div_integral_exp_of_integrable lam k (integrable_exp_neg_mul_nnreal_of_nonneg hθ)

/-- Asymptotic high-frequency limit: `θ * kingmanLST lam k G θ → lam` as `θ → ∞` for any finite
measure `G`. -/
theorem tendsto_kingmanLST_mul_atTop (lam k : ℝ) (G : Measure ℝ≥0) [IsFiniteMeasure G] :
    Tendsto (fun θ ↦ θ * kingmanLST lam k G θ) atTop (𝓝 lam) := by
  let B : ℝ := |lam| + |k| * G.real univ
  have hbound : ∀ θ : ℝ, 0 ≤ θ →
      |lam + k * ∫ z : ℝ≥0, (1 - Real.exp (-θ * (z : ℝ))) ∂G| ≤ B := by
    intro θ hθ
    have hi_nonneg : 0 ≤ ∫ z : ℝ≥0, (1 - Real.exp (-θ * (z : ℝ))) ∂G :=
      integral_one_sub_exp_neg_mul_nnreal_nonneg hθ
    have hi_le : ∫ z : ℝ≥0, (1 - Real.exp (-θ * (z : ℝ))) ∂G ≤ G.real univ := by
      have hle1 : ∫ z : ℝ≥0, (1 - Real.exp (-θ * (z : ℝ))) ∂G ≤ ∫ _ : ℝ≥0, (1 : ℝ) ∂G := by
        refine integral_mono (integrable_one_sub_exp_neg_mul_nnreal_of_nonneg hθ)
          (integrable_const 1) fun z ↦ ?_
        linarith [Real.exp_pos (-θ * (z : ℝ))]
      simpa [integral_const] using hle1
    have hi_abs : |∫ z : ℝ≥0, (1 - Real.exp (-θ * (z : ℝ))) ∂G| ≤ G.real univ := by
      rwa [abs_of_nonneg hi_nonneg]
    calc |lam + k * ∫ z : ℝ≥0, (1 - Real.exp (-θ * (z : ℝ))) ∂G|
        ≤ |lam| + |k * ∫ z : ℝ≥0, (1 - Real.exp (-θ * (z : ℝ))) ∂G| := abs_add_le _ _
      _ = |lam| + |k| * |∫ z : ℝ≥0, (1 - Real.exp (-θ * (z : ℝ))) ∂G| := by rw [abs_mul]
      _ ≤ |lam| + |k| * G.real univ := by gcongr
  have hratio_tendsto :
      Tendsto (fun θ ↦ (lam + k * ∫ z : ℝ≥0, (1 - Real.exp (-θ * (z : ℝ))) ∂G) / θ)
        atTop (𝓝 0) := by
    have hinv : Tendsto (fun θ : ℝ ↦ B / θ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hinv_neg : Tendsto (fun θ : ℝ ↦ (-B) / θ) atTop (𝓝 0) := by
      simpa [neg_div, neg_zero] using hinv.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv_neg hinv ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with θ hθ
      have hb := abs_le.mp (hbound θ hθ.le)
      exact div_le_div_of_nonneg_right hb.1 hθ.le
    · filter_upwards [eventually_gt_atTop 0] with θ hθ
      have hb := abs_le.mp (hbound θ hθ.le)
      exact div_le_div_of_nonneg_right hb.2 hθ.le
  have hden_tendsto :
      Tendsto (fun θ ↦ (lam + k * ∫ z : ℝ≥0, (1 - Real.exp (-θ * (z : ℝ))) ∂G) / θ + 1)
        atTop (𝓝 (0 + 1)) :=
    hratio_tendsto.add tendsto_const_nhds
  have hdiv_tendsto :
      Tendsto (fun θ ↦ lam / ((lam + k * ∫ z : ℝ≥0, (1 - Real.exp (-θ * (z : ℝ))) ∂G) / θ + 1))
        atTop (𝓝 (lam / (0 + 1))) :=
    tendsto_const_nhds.div hden_tendsto (by norm_num)
  rw [zero_add, div_one] at hdiv_tendsto
  refine hdiv_tendsto.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 B)] with θ hθ
  have hθ_pos : 0 < θ := lt_of_le_of_lt (le_max_left 0 B) hθ
  have hB_lt : B < θ := lt_of_le_of_lt (le_max_right 0 B) hθ
  have hden_ne : lam + θ + k * ∫ z : ℝ≥0, (1 - Real.exp (-θ * (z : ℝ))) ∂G ≠ 0 := by
    have hb := abs_le.mp (hbound θ hθ_pos.le)
    linarith
  rw [kingmanLST_def]
  field_simp
  ring

/-- Refined negative-argument regularity window: when `0 < h` and `Real.exp (h * z)` is
`G`-integrable, there exists `0 < h₀ ≤ h` with `h₀ < lam + k` such that both the denominator and
`kingmanLST lam k G θ` remain strictly positive on `[-h₀, ∞)`. -/
theorem exists_pos_kingmanLST_window {lam k h : ℝ} (hlam : 0 < lam) (hk : 0 ≤ k)
    (hh : 0 < h) {G : Measure ℝ≥0} (hG : Integrable (fun z : ℝ≥0 ↦ Real.exp (h * (z : ℝ))) G) :
    ∃ h₀ > 0, h₀ ≤ h ∧ h₀ < lam + k ∧
      ∀ θ ∈ Set.Ici (-h₀),
        0 < lam + θ + k * ∫ z : ℝ≥0, (1 - Real.exp (-θ * (z : ℝ))) ∂G ∧
        0 < kingmanLST lam k G θ := by
  let I : ℝ → ℝ := fun θ ↦ ∫ z : ℝ≥0, (1 - Real.exp (-θ * (z : ℝ))) ∂G
  let D : ℝ → ℝ := fun θ ↦ lam + θ + k * I θ
  have hfin : IsFiniteMeasure G := isFiniteMeasure_of_integrable_exp_nnreal hh.le hG
  have hB_int : Integrable (fun z : ℝ≥0 ↦ Real.exp (h * (z : ℝ)) + 1) G :=
    hG.add (integrable_const 1)
  have hI_cont : ContinuousAt I 0 := by
    refine continuousAt_of_dominated (bound := fun z : ℝ≥0 ↦ Real.exp (h * (z : ℝ)) + 1) ?_ ?_
      hB_int ?_
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hh] with θ _
      exact (by fun_prop :
        Measurable fun z : ℝ≥0 ↦ 1 - Real.exp (-θ * (z : ℝ))).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hh] with θ hθ
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hθ
      refine ae_of_all _ fun z ↦ ?_
      rcases le_or_gt 0 θ with h0 | h0
      · have hle : 0 ≤ 1 - Real.exp (-θ * (z : ℝ)) := by
          rw [sub_nonneg, Real.exp_le_one_iff]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h0) z.coe_nonneg
        rw [Real.norm_of_nonneg hle]
        have hexp : 1 - Real.exp (-θ * (z : ℝ)) ≤ 1 := by linarith [Real.exp_pos (-θ * (z : ℝ))]
        linarith [Real.exp_pos (h * (z : ℝ))]
      · have hle_h : -θ ≤ h := by linarith [(abs_lt.mp hθ).1]
        have h1 : 1 ≤ Real.exp (-θ * (z : ℝ)) :=
          Real.one_le_exp (mul_nonneg (neg_nonneg.mpr h0.le) z.coe_nonneg)
        rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr h1), neg_sub]
        have h2 : Real.exp (-θ * (z : ℝ)) ≤ Real.exp (h * (z : ℝ)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle_h z.coe_nonneg)
        linarith
    · refine ae_of_all _ fun z ↦ ?_
      have hc : Continuous fun θ : ℝ ↦ 1 - Real.exp (-θ * (z : ℝ)) := by fun_prop
      exact hc.continuousAt
  have hD_cont : ContinuousAt D 0 :=
    (continuousAt_const.add continuousAt_id).add (continuousAt_const.mul hI_cont)
  have hD0 : D 0 = lam := by simp [D, I]
  have hpos_nhds : ∀ᶠ θ in 𝓝 (0 : ℝ), 0 < D θ :=
    hD_cont.tendsto.eventually (lt_mem_nhds (hD0 ▸ hlam))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hpos_nhds
  let h₀ : ℝ := min (δ / 2) (min h ((lam + k) / 2))
  have hlk_pos : 0 < lam + k := add_pos_of_pos_of_nonneg hlam hk
  have hh₀_pos : 0 < h₀ := lt_min (half_pos hδ_pos) (lt_min hh (half_pos hlk_pos))
  have hh₀_h : h₀ ≤ h := (min_le_right _ _).trans (min_le_left _ _)
  have hh₀_lk : h₀ < lam + k :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hlk_pos)
  have hh₀_ball : -h₀ ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_pos hh₀_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hD_neg : 0 < D (-h₀) := hδ hh₀_ball
  refine ⟨h₀, hh₀_pos, hh₀_h, hh₀_lk, fun θ hθ ↦ ?_⟩
  have hθ_ge : -h₀ ≤ θ := hθ
  have hI_mono : I (-h₀) ≤ I θ := by
    refine integral_mono
      (integrable_one_sub_exp_neg_mul_nnreal_of_le hh.le hG (by linarith [hh₀_h]))
      (integrable_one_sub_exp_neg_mul_nnreal_of_le hh.le hG (by linarith [hh₀_h, hθ_ge]))
      fun z ↦ ?_
    have hle : -θ * (z : ℝ) ≤ -(-h₀) * (z : ℝ) :=
      mul_le_mul_of_nonneg_right (neg_le_neg hθ_ge) z.coe_nonneg
    linarith [Real.exp_le_exp.mpr hle]
  have hD_ge : D (-h₀) ≤ D θ := by
    dsimp only [D]
    linarith [mul_le_mul_of_nonneg_left hI_mono hk]
  have hD_pos : 0 < D θ := hD_neg.trans_le hD_ge
  refine ⟨hD_pos, ?_⟩
  rw [kingmanLST_def]
  exact div_pos hlam hD_pos

/-- Negative-argument extension: when `0 < h` and `Real.exp (h * z)` is `G`-integrable, there
exists `h₀ > 0` such that both the denominator of `kingmanLST lam k G θ` and `kingmanLST lam k G θ`
itself remain strictly positive on `Set.Ici (-h₀)`. -/
theorem exists_pos_kingmanLST_pos_of_integrable_exp {lam k h : ℝ} (hlam : 0 < lam) (hk : 0 ≤ k)
    (hh : 0 < h) {G : Measure ℝ≥0} (hG : Integrable (fun z : ℝ≥0 ↦ Real.exp (h * (z : ℝ))) G) :
    ∃ h₀ > 0, ∀ θ ∈ Set.Ici (-h₀),
      0 < lam + θ + k * ∫ z : ℝ≥0, (1 - Real.exp (-θ * (z : ℝ))) ∂G ∧
      0 < kingmanLST lam k G θ := by
  obtain ⟨h₀, hh₀, -, -, hprop⟩ := exists_pos_kingmanLST_window hlam hk hh hG
  exact ⟨h₀, hh₀, hprop⟩

end KingmanLST

/-! ### Transform inversion and derivatives -/

section InversionAndDerivatives

/-- Algebraic inversion of Kingman's LST formula solving for `∫ exp (-θ z) dG` in terms of
`kingmanLST lam k G θ` for `θ ≥ 0`. -/
theorem kingman_phiG_inversion {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G] {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫ z : ℝ≥0, Real.exp (-θ * (z : ℝ)) ∂G =
      1 + (lam + θ) / k - lam / (k * kingmanLST lam k G θ) := by
  have hF_pos : 0 < kingmanLST lam k G θ := kingmanLST_pos hlam hk.le hθ
  have hden_pos : 0 < lam + k + θ - k * ∫ z : ℝ≥0, Real.exp (-θ * (z : ℝ)) ∂G := by
    have hle : ∫ z : ℝ≥0, Real.exp (-θ * (z : ℝ)) ∂G ≤ 1 := by
      have hle1 : ∫ z : ℝ≥0, Real.exp (-θ * (z : ℝ)) ∂G ≤ ∫ _ : ℝ≥0, (1 : ℝ) ∂G :=
        integral_mono (integrable_exp_neg_mul_nnreal_of_nonneg hθ) (integrable_const 1) fun z ↦ by
          rw [Real.exp_le_one_iff]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ) z.coe_nonneg
      simpa [integral_const] using hle1
    nlinarith
  rw [kingmanLST_eq_div_integral_exp lam k hθ]
  have hk_ne : k ≠ 0 := hk.ne'
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hden_ne : lam + k + θ - k * ∫ z : ℝ≥0, Real.exp (-θ * (z : ℝ)) ∂G ≠ 0 := hden_pos.ne'
  field_simp
  ring

private lemma hasDerivWithinAt_integral_one_sub_exp_zero {G : Measure ℝ≥0}
    (hG_int : Integrable (fun z : ℝ≥0 ↦ (z : ℝ)) G) :
    HasDerivWithinAt (fun θ : ℝ ↦ ∫ z : ℝ≥0, (1 - Real.exp (-θ * (z : ℝ))) ∂G)
      (∫ z : ℝ≥0, (z : ℝ) ∂G) (Set.Ici 0) 0 := by
  have hdiff_set : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by
    ext x
    simp [lt_iff_le_and_ne, ne_comm]
  rw [hasDerivWithinAt_iff_tendsto_slope, hdiff_set]
  have hsl : ∀ θ ∈ Set.Ioi (0 : ℝ),
      slope (fun t : ℝ ↦ ∫ z : ℝ≥0, (1 - Real.exp (-t * (z : ℝ))) ∂G) 0 θ =
        ∫ z : ℝ≥0, θ⁻¹ * (1 - Real.exp (-θ * (z : ℝ))) ∂G := by
    intro θ _
    rw [slope_def_field]
    simp only [zero_mul, neg_zero, Real.exp_zero, sub_self, integral_zero, sub_zero,
      div_eq_inv_mul, integral_const_mul]
  have h_tend : Tendsto (fun θ : ℝ ↦ ∫ z : ℝ≥0, θ⁻¹ * (1 - Real.exp (-θ * (z : ℝ))) ∂G)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ z : ℝ≥0, (z : ℝ) ∂G)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z : ℝ≥0 ↦ (z : ℝ)) ?_ ?_
      hG_int ?_
    · exact Eventually.of_forall fun θ ↦ (by fun_prop :
        Measurable fun z : ℝ≥0 ↦ θ⁻¹ * (1 - Real.exp (-θ * (z : ℝ)))).aestronglyMeasurable
    · filter_upwards [eventually_mem_nhdsWithin] with θ (hθ : 0 < θ)
      refine ae_of_all _ fun z ↦ ?_
      have hnonneg : 0 ≤ θ⁻¹ * (1 - Real.exp (-θ * (z : ℝ))) := by
        refine mul_nonneg (inv_nonneg.mpr hθ.le) (sub_nonneg.mpr ?_)
        rw [Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ.le) z.coe_nonneg
      rw [Real.norm_of_nonneg hnonneg]
      have hle : 1 - Real.exp (-θ * (z : ℝ)) ≤ θ * (z : ℝ) := by
        linarith [Real.add_one_le_exp (-θ * (z : ℝ))]
      calc θ⁻¹ * (1 - Real.exp (-θ * (z : ℝ)))
          ≤ θ⁻¹ * (θ * (z : ℝ)) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hθ.le)
        _ = (z : ℝ) := by field_simp
    · refine ae_of_all _ fun z ↦ ?_
      have hderiv : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t * (z : ℝ))) (z : ℝ) 0 := by
        have hlin : HasDerivAt (fun t : ℝ ↦ -t * (z : ℝ)) (-(z : ℝ)) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).neg).mul_const (z : ℝ)
        simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hlin.exp)
      have hsl_pt := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
        (nhdsWithin_mono 0 (fun _ hx ↦ ne_of_gt hx : Set.Ioi (0 : ℝ) ⊆ {0}ᶜ))
      refine hsl_pt.congr' ?_
      filter_upwards [eventually_mem_nhdsWithin] with θ (_ : 0 < θ)
      simp [slope_def_field, div_eq_inv_mul]
  refine h_tend.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with θ hθ
  exact (hsl θ hθ).symm

/-- Right-hand derivative of `kingmanLST lam k G` at `θ = 0` when `G` is a measure with
finite first moment: `(kingmanLST lam k G)'₊(0) = -(1 + k * ∫ z, z dG) / lam`. -/
theorem hasDerivWithinAt_kingmanLST_zero {lam : ℝ} (hlam : lam ≠ 0) (k : ℝ)
    {G : Measure ℝ≥0} (hG_int : Integrable (fun z : ℝ≥0 ↦ (z : ℝ)) G) :
    HasDerivWithinAt (kingmanLST lam k G) (-(1 + k * ∫ z : ℝ≥0, (z : ℝ) ∂G) / lam)
      (Set.Ici 0) 0 := by
  have hI := hasDerivWithinAt_integral_one_sub_exp_zero hG_int
  have hden : HasDerivWithinAt
      (fun θ : ℝ ↦ lam + θ + k * ∫ z : ℝ≥0, (1 - Real.exp (-θ * (z : ℝ))) ∂G)
      (1 + k * ∫ z : ℝ≥0, (z : ℝ) ∂G) (Set.Ici 0) 0 := by
    have h1 := (hasDerivWithinAt_const 0 (Set.Ici 0) lam).fun_add
      (hasDerivWithinAt_id 0 (Set.Ici 0))
    simpa using h1.fun_add (hI.const_mul k)
  have hden0 : lam + (0 : ℝ) + k * ∫ z : ℝ≥0, (1 - Real.exp (-(0 : ℝ) * (z : ℝ))) ∂G ≠ 0 := by
    simpa using hlam
  have hdiv := (hasDerivWithinAt_const 0 (Set.Ici 0) lam).fun_div hden hden0
  have hfun : kingmanLST lam k G =
      fun θ ↦ lam / (lam + θ + k * ∫ z : ℝ≥0, (1 - Real.exp (-θ * (z : ℝ))) ∂G) := rfl
  rw [hfun]
  convert hdiv using 1
  simp only [zero_mul, neg_zero, Real.exp_zero, sub_self, integral_zero, mul_zero, add_zero]
  field_simp
  ring

private lemma hasDerivAt_kingmanLST_of_dominated {lam k θ : ℝ} {G : Measure ℝ≥0}
    {r : ℝ} (hr : 0 < r)
    (hF_int : Integrable (fun z : ℝ≥0 ↦ 1 - Real.exp (-θ * (z : ℝ))) G)
    {bound : ℝ≥0 → ℝ} (hbound_int : Integrable bound G)
    (h_bound : ∀ᵐ (z : ℝ≥0) ∂G, ∀ t ∈ Metric.ball θ r,
      ‖(z : ℝ) * Real.exp (-t * (z : ℝ))‖ ≤ bound z)
    (hden_ne : lam + θ + k * ∫ z : ℝ≥0, (1 - Real.exp (-θ * (z : ℝ))) ∂G ≠ 0) :
    HasDerivAt (kingmanLST lam k G)
      (-lam * (1 + k * ∫ z : ℝ≥0, (z : ℝ) * Real.exp (-θ * (z : ℝ)) ∂G) /
        (lam + θ + k * ∫ z : ℝ≥0, (1 - Real.exp (-θ * (z : ℝ))) ∂G) ^ 2) θ := by
  let F : ℝ → ℝ≥0 → ℝ := fun t z ↦ 1 - Real.exp (-t * (z : ℝ))
  let F' : ℝ → ℝ≥0 → ℝ := fun t z ↦ (z : ℝ) * Real.exp (-t * (z : ℝ))
  have hs : Metric.ball θ r ∈ 𝓝 θ := Metric.ball_mem_nhds θ hr
  have hF_meas : ∀ᶠ t in 𝓝 θ, AEStronglyMeasurable (F t) G :=
    Eventually.of_forall fun t ↦ (by fun_prop : Measurable (F t)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' θ) G :=
    (by fun_prop : Measurable (F' θ)).aestronglyMeasurable
  have h_diff : ∀ᵐ (z : ℝ≥0) ∂G, ∀ t ∈ Metric.ball θ r, HasDerivAt (F · z) (F' t z) t := by
    refine ae_of_all _ fun z t _ ↦ ?_
    have hlin : HasDerivAt (fun u : ℝ ↦ -u * (z : ℝ)) (-(z : ℝ)) t := by
      simpa using ((hasDerivAt_id t).neg).mul_const (z : ℝ)
    simpa [F, F', mul_comm, neg_mul] using (hasDerivAt_const t (1 : ℝ)).fun_sub (hlin.exp)
  have hI := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas h_bound
    hbound_int h_diff).2
  have hden : HasDerivAt
      (fun t : ℝ ↦ lam + t + k * ∫ z : ℝ≥0, (1 - Real.exp (-t * (z : ℝ))) ∂G)
      (1 + k * ∫ z : ℝ≥0, (z : ℝ) * Real.exp (-θ * (z : ℝ)) ∂G) θ := by
    have h1 := (hasDerivAt_const θ lam).fun_add (hasDerivAt_id θ)
    simpa [F, F'] using h1.fun_add (hI.const_mul k)
  have hdiv := (hasDerivAt_const θ lam).fun_div hden hden_ne
  have hfun : kingmanLST lam k G =
      fun t ↦ lam / (lam + t + k * ∫ z : ℝ≥0, (1 - Real.exp (-t * (z : ℝ))) ∂G) := rfl
  rw [hfun]
  convert hdiv using 1
  ring

/-- Two-sided derivative of `kingmanLST lam k G` at any strictly positive `θ > 0` for any finite
measure `G` (no moment hypothesis on `G` is required). -/
theorem hasDerivAt_kingmanLST_of_pos {lam k : ℝ} (hlam : 0 < lam) (hk : 0 ≤ k)
    {G : Measure ℝ≥0} [IsFiniteMeasure G] {θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt (kingmanLST lam k G)
      (-(kingmanLST lam k G θ) ^ 2 *
        (1 + k * ∫ z : ℝ≥0, (z : ℝ) * Real.exp (-θ * (z : ℝ)) ∂G) / lam) θ := by
  have h_bound : ∀ᵐ (z : ℝ≥0) ∂G, ∀ t ∈ Metric.ball θ (θ / 2),
      ‖(z : ℝ) * Real.exp (-t * (z : ℝ))‖ ≤ 2 / θ := by
    refine ae_of_all _ fun z t ht ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    have ht_gt : θ / 2 < t := by linarith
    rw [Real.norm_of_nonneg (mul_nonneg z.coe_nonneg (Real.exp_pos _).le)]
    have hexp_le : Real.exp (-t * (z : ℝ)) ≤ Real.exp (-(θ / 2) * (z : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) z.coe_nonneg)
    have hprod_le : (θ / 2) * (z : ℝ) * Real.exp (-(θ / 2) * (z : ℝ)) ≤ 1 := by
      have h1 : (θ / 2) * (z : ℝ) ≤ Real.exp ((θ / 2) * (z : ℝ)) := by
        linarith [Real.add_one_le_exp ((θ / 2) * (z : ℝ))]
      calc (θ / 2) * (z : ℝ) * Real.exp (-(θ / 2) * (z : ℝ))
          ≤ Real.exp ((θ / 2) * (z : ℝ)) * Real.exp (-(θ / 2) * (z : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; convert Real.exp_zero using 2; ring
    calc (z : ℝ) * Real.exp (-t * (z : ℝ))
        ≤ (z : ℝ) * Real.exp (-(θ / 2) * (z : ℝ)) := mul_le_mul_of_nonneg_left hexp_le z.coe_nonneg
      _ = (2 / θ) * ((θ / 2) * (z : ℝ) * Real.exp (-(θ / 2) * (z : ℝ))) := by field_simp
      _ ≤ (2 / θ) * 1 := mul_le_mul_of_nonneg_left hprod_le (div_nonneg zero_le_two hθ.le)
      _ = 2 / θ := mul_one _
  have hden_ne : lam + θ + k * ∫ z : ℝ≥0, (1 - Real.exp (-θ * (z : ℝ))) ∂G ≠ 0 :=
    (kingmanLST_denom_pos_of_nonneg hlam hk G hθ.le).ne'
  have hd := hasDerivAt_kingmanLST_of_dominated (k := k) (half_pos hθ)
    (integrable_one_sub_exp_neg_mul_nnreal_of_nonneg hθ.le) (integrable_const (2 / θ))
    h_bound hden_ne
  convert hd using 1
  rw [kingmanLST_def]
  have hlam_ne : lam ≠ 0 := hlam.ne'
  field_simp

/-- Two-sided derivative of `kingmanLST lam k G` at `θ = 0` when `G` has a positive exponential
moment at `h > 0`. -/
theorem hasDerivAt_kingmanLST_zero_of_integrable_exp {lam : ℝ} (hlam : lam ≠ 0) (k : ℝ)
    {h : ℝ} (hh : 0 < h) {G : Measure ℝ≥0}
    (hG_exp : Integrable (fun z : ℝ≥0 ↦ Real.exp (h * (z : ℝ))) G) :
    HasDerivAt (kingmanLST lam k G) (-(1 + k * ∫ z : ℝ≥0, (z : ℝ) ∂G) / lam) 0 := by
  have hfin : IsFiniteMeasure G := isFiniteMeasure_of_integrable_exp_nnreal hh.le hG_exp
  have h_bound : ∀ᵐ (z : ℝ≥0) ∂G, ∀ t ∈ Metric.ball (0 : ℝ) (h / 2),
      ‖(z : ℝ) * Real.exp (-t * (z : ℝ))‖ ≤ (2 / h) * Real.exp (h * (z : ℝ)) := by
    refine ae_of_all _ fun z t ht ↦ ?_
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at ht
    rw [Real.norm_of_nonneg (mul_nonneg z.coe_nonneg (Real.exp_pos _).le)]
    have hneg_t : -t ≤ h / 2 := by linarith
    have hexp_le : Real.exp (-t * (z : ℝ)) ≤ Real.exp ((h / 2) * (z : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hneg_t z.coe_nonneg)
    have h1 : (h / 2) * (z : ℝ) ≤ Real.exp ((h / 2) * (z : ℝ)) := by
      linarith [Real.add_one_le_exp ((h / 2) * (z : ℝ))]
    have hprod_le : (h / 2) * (z : ℝ) * Real.exp ((h / 2) * (z : ℝ)) ≤
        Real.exp (h * (z : ℝ)) := by
      calc (h / 2) * (z : ℝ) * Real.exp ((h / 2) * (z : ℝ))
          ≤ Real.exp ((h / 2) * (z : ℝ)) * Real.exp ((h / 2) * (z : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp (h * (z : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    calc (z : ℝ) * Real.exp (-t * (z : ℝ))
        ≤ (z : ℝ) * Real.exp ((h / 2) * (z : ℝ)) := mul_le_mul_of_nonneg_left hexp_le z.coe_nonneg
      _ = (2 / h) * ((h / 2) * (z : ℝ) * Real.exp ((h / 2) * (z : ℝ))) := by field_simp
      _ ≤ (2 / h) * Real.exp (h * (z : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod_le (div_nonneg zero_le_two hh.le)
  have hF0 : Integrable (fun z : ℝ≥0 ↦ 1 - Real.exp (-(0 : ℝ) * (z : ℝ))) G := by
    simp
  have hden0 : lam + (0 : ℝ) + k * ∫ z : ℝ≥0, (1 - Real.exp (-(0 : ℝ) * (z : ℝ))) ∂G ≠ 0 := by
    simpa using hlam
  have hd := hasDerivAt_kingmanLST_of_dominated (k := k) (half_pos hh) hF0
    (hG_exp.const_mul (2 / h)) h_bound hden0
  convert hd using 1
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, sub_self, integral_zero, mul_zero,
    add_zero]
  field_simp

/-- Differentiation of the Section 5 inversion identity on `[0, ∞)`: any right-hand derivative
`f'` of `kingmanLST lam k G` at `θ ∈ [0, ∞)` yields the derivative
`1 / k - (-lam * f') / (k * F(θ)^2)` of `θ ↦ ∫ exp (-θ z) dG`. -/
theorem hasDerivWithinAt_phiG_inversion {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G] {θ f' : ℝ} (hθ : 0 ≤ θ)
    (hf' : HasDerivWithinAt (kingmanLST lam k G) f' (Set.Ici 0) θ) :
    HasDerivWithinAt (fun t : ℝ ↦ ∫ z : ℝ≥0, Real.exp (-t * (z : ℝ)) ∂G)
      (1 / k - (-lam * f') / (k * kingmanLST lam k G θ ^ 2)) (Set.Ici 0) θ := by
  have heq : Set.EqOn (fun t : ℝ ↦ ∫ z : ℝ≥0, Real.exp (-t * (z : ℝ)) ∂G)
      (fun t : ℝ ↦ 1 + (lam + t) / k - lam / (k * kingmanLST lam k G t)) (Set.Ici 0) := fun t ht ↦
    kingman_phiG_inversion hlam hk ht
  have h1 : HasDerivWithinAt (fun t : ℝ ↦ 1 + (lam + t) / k) (1 / k) (Set.Ici 0) θ := by
    have hlin : HasDerivWithinAt (fun t : ℝ ↦ (lam + t) / k) (1 / k) (Set.Ici 0) θ := by
      simpa using ((hasDerivWithinAt_const θ (Set.Ici 0) lam).fun_add
        (hasDerivWithinAt_id θ (Set.Ici 0))).div_const k
    simpa using (hasDerivWithinAt_const θ (Set.Ici 0) (1 : ℝ)).fun_add hlin
  have hF_ne : k * kingmanLST lam k G θ ≠ 0 :=
    mul_ne_zero hk.ne' (kingmanLST_pos hlam hk.le hθ).ne'
  have h2 : HasDerivWithinAt (fun t : ℝ ↦ lam / (k * kingmanLST lam k G t))
      (-lam * (k * f') / (k * kingmanLST lam k G θ) ^ 2) (Set.Ici 0) θ := by
    have hdiv := (hasDerivWithinAt_const θ (Set.Ici 0) lam).fun_div (hf'.const_mul k) hF_ne
    simpa [zero_mul, zero_sub] using hdiv
  have hsub := h1.fun_sub h2
  refine (hsub.congr heq (heq hθ)).congr_deriv ?_
  have hF0 : kingmanLST lam k G θ ≠ 0 := (kingmanLST_pos hlam hk.le hθ).ne'
  have hk0 : k ≠ 0 := hk.ne'
  field_simp

/-- Section 5 derivative identity at `0`: when `G` has finite first moment, the right-hand
derivative of `φ_G` at `0` satisfies `φ_G'(0) = 1 / k + lam * φ_F'(0) / k`. -/
theorem deriv_phiG_inversion_zero {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G]
    (hG_int : Integrable (fun z : ℝ≥0 ↦ (z : ℝ)) G) :
    derivWithin (fun θ : ℝ ↦ ∫ z : ℝ≥0, Real.exp (-θ * (z : ℝ)) ∂G) (Set.Ici 0) 0 =
      1 / k + lam * derivWithin (kingmanLST lam k G) (Set.Ici 0) 0 / k := by
  have hf := hasDerivWithinAt_kingmanLST_zero hlam.ne' k hG_int
  have hphi := hasDerivWithinAt_phiG_inversion hlam hk le_rfl hf
  have hu : UniqueDiffWithinAt ℝ (Set.Ici (0 : ℝ)) 0 := uniqueDiffWithinAt_Ici 0
  rw [hphi.derivWithin hu, hf.derivWithin hu, kingmanLST_zero hlam.ne']
  ring

end InversionAndDerivatives

end Papers.arxiv_2409_18362

end

end
