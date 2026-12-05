module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa Malaguti, Elisa Sovrano, "Wavefronts
   for a degenerate reaction-diffusion system with application to bacterial growth models",
   arXiv:2407.10218 (v1), https://arxiv.org/abs/2407.10218, DOI:
   https://doi.org/10.1016/j.jde.2025.113593. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10218.Defs
public import Papers.arxiv_2407_10218.PreliminaryProperties
public import Papers.arxiv_2407_10218.NutrientHalfLine
public import Papers.arxiv_2407_10218.BacteriaShooting

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Existence of Semi-Wavefronts on the Negative Half-Line

Formalizes under standard Lean axioms the exponential comparison bounds (`r:sigma12`), the lower
bound on `β(0)` (`prop-2`, `rem-b0`), and the Schauder fixed-point existence proof (`prop-ex1`) for
semi-wavefronts of the degenerate bacterial-growth system on `(-∞, 0]` at every wave speed `c > 0`
and every prescribed nutrient value `η₀ ∈ (0, c / (c + σ₂))`.

## Main declarations

* `Papers.«arxiv-2407.10218».semiWavefront_Iic_exp_bounds`: exponential comparison bounds and
  derivative estimate at `0` for semi-wavefronts on `(-∞, 0]` (`r:sigma12`, `eq-bound-n`,
  `eq-eta0`).
* `Papers.«arxiv-2407.10218».semiWavefront_beta0_lower_bound`: lower bound
  `1 - η₀ (c + σ₂) / c < β₀ < 1` (`prop-2`).
* `Papers.«arxiv-2407.10218».exists_semiWavefront_Iic_with_eta0`: existence of a semi-wavefront
  on `(-∞, 0]` with prescribed `η(0) = η₀ ∈ (0, c / (c + σ₂))` via Schauder's fixed-point theorem.
* `Papers.«arxiv-2407.10218».exists_semiWavefront_Iic`: Proposition `prop-ex1`, existence of a
  semi-wavefront on `(-∞, 0]` for every `c > 0` with `η' > 0` and `β' < 0`.

## Source correspondence

* `MS_2024_final.tex` (`arXiv:2407.10218v1`, Section 3.1):
  `r:sigma12` (`eq-bound-n`, `eq-sigma`, `eq-eta0`), `prop-2`, `rem-b0`, `eq-op`, and `prop-ex1`.
-/

public section

namespace Papers.arxiv_2407_10218

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction NNReal

section AZeroBounds

/-- Exponential comparison bounds and derivative estimate at `0` for any semi-wavefront on
`(-∞, 0]` with `0 < β 0` (`r:sigma12`, `eq-bound-n`, `eq-eta0`). -/
theorem semiWavefront_Iic_exp_bounds {D c : ℝ} (hD : 0 < D) (hc : 0 < c) {η β : ℝ → ℝ}
    (hsw : IsSemiWavefrontNeg D c (Iic 0) η β) (hβ0 : 0 < β 0) :
    (∀ ξ ≤ 0, η 0 * Real.exp (sigmaTwo c * ξ) ≤ η ξ ∧
      η ξ ≤ η 0 * Real.exp (sigmaRate c (β 0) * ξ)) ∧
    η 0 * sigmaRate c (β 0) ≤ derivWithin η (Iic 0) 0 ∧
    derivWithin η (Iic 0) 0 ≤ η 0 * sigmaTwo c := by
  obtain ⟨_, _, _, hβ_anti, hode, _, hlbc⟩ := isSemiWavefrontNeg_iff.mp hsw
  have hβ_pos : ∀ ξ ≤ 0, 0 < β ξ := fun ξ hξ ↦ lt_of_lt_of_le hβ0 (hβ_anti hξ le_rfl hξ)
  have hprops := semiWavefront_Iic_props hD hc hsw hβ_pos
  have hη0_pos : 0 < η 0 := hprops.2.2.2.1
  have hβ0_lt1 : β 0 < 1 := hprops.2.2.2.2.2.2
  have hβ_bd : ∀ ξ ≤ 0, β 0 ≤ β ξ ∧ β ξ ≤ 1 := fun ξ hξ ↦ by
    refine ⟨hβ_anti hξ le_rfl hξ, ?_⟩
    rcases eq_or_lt_of_le hξ with rfl | hlt
    · exact hβ0_lt1.le
    · exact (hprops.2.2.1 ξ hlt).2.2.2.1.le
  have hbds := nutrient_negHalfLine_bounds hc hβ0 hβ0_lt1.le hη0_pos hβ_bd hode rfl
    (hasLeftBC_iff.mp hlbc).1
  refine ⟨fun ξ hξ ↦ ?_, hbds.2.2.1, ?_⟩
  · simpa [sigmaTwo_eq_sigmaRate_one] using hbds.2.1 ξ hξ
  · simpa [sigmaTwo_eq_sigmaRate_one] using hbds.2.2.2.1

/-- Strict negativity of the left derivative `β'(0⁻) < 0` for any semi-wavefront on `(-∞, 0]`
with `0 < β 0`. -/
theorem semiWavefront_derivWithin_beta_neg {D c : ℝ} (hD : 0 < D) (hc : 0 < c) {η β : ℝ → ℝ}
    (hsw : IsSemiWavefrontNeg D c (Iic 0) η β) (hβ0 : 0 < β 0) :
    derivWithin β (Iic 0) 0 < 0 := by
  obtain ⟨_, _, _, hβ_anti, hode, _, _⟩ := isSemiWavefrontNeg_iff.mp hsw
  have hβ_pos : ∀ ξ ≤ 0, 0 < β ξ := fun ξ hξ ↦ lt_of_lt_of_le hβ0 (hβ_anti hξ le_rfl hξ)
  have hprops := semiWavefront_Iic_props hD hc hsw hβ_pos
  have hfi := semiWavefront_first_integral_Iic hD hc hsw hβ_pos
  have hβ_C2 := semiWavefront_contDiffOn_two_Iic hD hc hsw hβ_pos
  have hη_C2 := (isNutrientODE_iff.mp hode).1
  have hdβ0_le : derivWithin β (Iic 0) 0 ≤ 0 := by
    have hd := (hβ_C2.differentiableOn (by norm_num) 0 le_rfl).hasDerivWithinAt
    have hslope : Tendsto (slope β 0) (𝓝[<] (0 : ℝ)) (𝓝 (derivWithin β (Iic 0) 0)) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
        (nhdsWithin_mono (0 : ℝ) fun s (hs : s ∈ Iio (0 : ℝ)) ↦ ⟨hs.le, hs.ne⟩)
    exact le_of_tendsto hslope (Filter.Eventually.mono self_mem_nhdsWithin fun s hs ↦ by
      rw [slope_def_field, sub_zero]
      exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hβ_anti hs.le le_rfl hs.le)) hs.le)
  refine lt_of_le_of_ne hdβ0_le fun hd0 ↦ ?_
  let Λ : ℝ → ℝ := fun s ↦ c * (1 - β s) - derivWithin η (Iic 0) s - c * η s
  have hΛ0 : Λ 0 = 0 := by dsimp [Λ]; have h2 := hfi.2; rw [hd0] at h2; linarith
  have hη'_C1 := hη_C2.derivWithin (uniqueDiffOn_Iic 0) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hdΛ0 : HasDerivWithinAt Λ (-(η 0 * β 0)) (Iic 0) 0 := by
    have h1 := ((hβ_C2.differentiableOn (by norm_num) 0 le_rfl).hasDerivWithinAt.const_sub 1
      |>.const_mul c)
    have h2 := (hη'_C1.differentiableOn one_ne_zero 0 le_rfl).hasDerivWithinAt
    have h3 := ((hη_C2.differentiableOn (by norm_num) 0 le_rfl).hasDerivWithinAt.const_mul c)
    refine ((h1.sub h2).sub h3).congr_deriv ?_
    have hode0 := (isNutrientODE_iff.mp hode).2 0 le_rfl
    rw [hd0]; linarith
  have hslope : Tendsto (slope Λ 0) (𝓝[<] (0 : ℝ)) (𝓝 (-(η 0 * β 0))) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hdΛ0).mono_left
      (nhdsWithin_mono (0 : ℝ) fun s (hs : s ∈ Iio (0 : ℝ)) ↦ ⟨hs.le, hs.ne⟩)
  have hneg_ev : ∀ᶠ s in 𝓝[<] (0 : ℝ), slope Λ 0 s < 0 :=
    hslope (Iio_mem_nhds (neg_neg_of_pos (mul_pos hprops.2.2.2.1 hβ0)))
  obtain ⟨s, hs_sl, hs_lt⟩ := (hneg_ev.and self_mem_nhdsWithin).exists
  have hs_sl' : (Λ s - Λ 0) / (s - 0) < 0 := by rwa [slope_def_field] at hs_sl
  rw [hΛ0, sub_zero, sub_zero] at hs_sl'
  have hΛs_pos : 0 < Λ s := by
    have hmul := mul_pos_of_neg_of_neg hs_sl' hs_lt
    rwa [div_mul_cancel₀ _ hs_lt.ne] at hmul
  have hΛs_eq : Λ s = D * η s * β s * deriv β s := by
    dsimp [Λ]; rw [(nutrientODE_interior hode hs_lt).1]; linarith [hfi.1 s hs_lt]
  have hΛs_neg : Λ s < 0 := by
    rw [hΛs_eq]
    exact mul_neg_of_pos_of_neg (mul_pos (mul_pos hD (hprops.2.2.1 s hs_lt).1) (hβ_pos s hs_lt.le))
      (hprops.2.2.1 s hs_lt).2.2.2.2.2
  linarith

/-- Lower bound `1 - η₀ (c + σ₂) / c < β₀ < 1` for a semi-wavefront on `(-∞, 0]` with
`0 < β 0` and `η 0 ∈ (0, 1)` (`prop-2`). -/
theorem semiWavefront_beta0_lower_bound {D c : ℝ} (hD : 0 < D) (hc : 0 < c) {η β : ℝ → ℝ}
    (hsw : IsSemiWavefrontNeg D c (Iic 0) η β) (hβ0 : 0 < β 0) (_hη0 : η 0 ∈ Ioo 0 1) :
    1 - η 0 * (c + sigmaTwo c) / c < β 0 ∧ β 0 < 1 := by
  obtain ⟨_, _, _, hβ_anti, _, _, _⟩ := isSemiWavefrontNeg_iff.mp hsw
  have hβ_pos : ∀ ξ ≤ 0, 0 < β ξ := fun ξ hξ ↦ lt_of_lt_of_le hβ0 (hβ_anti hξ le_rfl hξ)
  have hprops := semiWavefront_Iic_props hD hc hsw hβ_pos
  have hfi := (semiWavefront_first_integral_Iic hD hc hsw hβ_pos).2
  have hexp := semiWavefront_Iic_exp_bounds hD hc hsw hβ0
  have hη0_pos : 0 < η 0 := hprops.2.2.2.1
  have hβ0_lt1 : β 0 < 1 := hprops.2.2.2.2.2.2
  have hdβ0_neg : derivWithin β (Iic 0) 0 < 0 := semiWavefront_derivWithin_beta_neg hD hc hsw hβ0
  have hterm_neg : D * η 0 * β 0 * derivWithin β (Iic 0) 0 < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (mul_pos hD hη0_pos) hβ0) hdβ0_neg
  have h1 : c * (1 - β 0) < derivWithin η (Iic 0) 0 + c * η 0 := by linarith
  have h2 : derivWithin η (Iic 0) 0 + c * η 0 ≤ η 0 * (c + sigmaTwo c) := by
    nlinarith [hexp.2.2]
  have h3 : 1 - β 0 < η 0 * (c + sigmaTwo c) / c := (lt_div_iff₀ hc).mpr (by nlinarith)
  exact ⟨by linarith, hβ0_lt1⟩

end AZeroBounds

section SchauderExistence

/-- Maximum-principle Lipschitz stability in sup-norm for `β ↦ η` on `(-∞, 0]`:
`|η₁ ξ - η₂ ξ| ≤ (η₀ / m) * sup_{s ≤ 0} |β₁ s - β₂ s|`. -/
private theorem nutrient_sup_lipschitz {c m M η₀ B : ℝ} (hc : 0 < c) (hm : 0 < m) (hmM : m ≤ M)
    (hη₀ : 0 < η₀) (hB : 0 ≤ B) {β₁ β₂ η₁ η₂ : ℝ → ℝ}
    (hβ₁ : ∀ ξ ≤ 0, m ≤ β₁ ξ ∧ β₁ ξ ≤ M) (hβ₂ : ∀ ξ ≤ 0, m ≤ β₂ ξ ∧ β₂ ξ ≤ M)
    (hdiff_β : ∀ ξ ≤ 0, |β₁ ξ - β₂ ξ| ≤ B)
    (hη₁ : IsNutrientODE c (Iic 0) η₁ β₁) (hη₁0 : η₁ 0 = η₀) (hη₁_bot : Tendsto η₁ atBot (𝓝 0))
    (hη₂ : IsNutrientODE c (Iic 0) η₂ β₂) (hη₂0 : η₂ 0 = η₀) (hη₂_bot : Tendsto η₂ atBot (𝓝 0)) :
    ∀ ξ ≤ 0, |η₁ ξ - η₂ ξ| ≤ (η₀ / m) * B := by
  have hb₁ := nutrient_negHalfLine_bounds hc hm hmM hη₀ hβ₁ hη₁ hη₁0 hη₁_bot
  have hb₂ := nutrient_negHalfLine_bounds hc hm hmM hη₀ hβ₂ hη₂ hη₂0 hη₂_bot
  have hνm_pos : 0 < sigmaRate c m := sigmaRate_pos hc hm
  have hη₁_le : ∀ ξ ≤ 0, η₁ ξ ≤ η₀ := fun ξ hξ ↦ by
    have hle := (hb₁.2.1 ξ hξ).2
    have hexp : Real.exp (sigmaRate c m * ξ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hνm_pos.le hξ)
    nlinarith
  have hη₂_le : ∀ ξ ≤ 0, η₂ ξ ≤ η₀ := fun ξ hξ ↦ by
    have hle := (hb₂.2.1 ξ hξ).2
    have hexp : Real.exp (sigmaRate c m * ξ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hνm_pos.le hξ)
    nlinarith
  have hone_side : ∀ {u₁ u₂ b₁ b₂ : ℝ → ℝ},
      (∀ ξ ≤ 0, m ≤ b₂ ξ) → (∀ ξ ≤ 0, |b₁ ξ - b₂ ξ| ≤ B) →
      (∀ ξ ≤ 0, 0 < u₁ ξ ∧ u₁ ξ ≤ η₀) →
      IsNutrientODE c (Iic 0) u₁ b₁ → IsNutrientODE c (Iic 0) u₂ b₂ →
      u₁ 0 = η₀ → u₂ 0 = η₀ → Tendsto u₁ atBot (𝓝 0) → Tendsto u₂ atBot (𝓝 0) →
      ∀ ξ ≤ 0, u₁ ξ - u₂ ξ ≤ (η₀ / m) * B := by
    intro u₁ u₂ b₁ b₂ hb₂m hdb hu₁ hu₁_ode hu₂_ode hu₁0 hu₂0 hu₁b hu₂b ξ hξ
    by_contra! hgt
    set C : ℝ := (η₀ / m) * B
    set ε : ℝ := (u₁ ξ - u₂ ξ - C) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr hgt)
    have hC_nn : 0 ≤ C := mul_nonneg (div_nonneg hη₀.le hm.le) hB
    let w : ℝ → ℝ := fun s ↦ u₁ s - u₂ s
    have hw_bot : Tendsto w atBot (𝓝 0) := by simpa using hu₁b.sub hu₂b
    obtain ⟨R, hR⟩ := eventually_atBot.mp (Metric.tendsto_nhds.mp hw_bot (C + ε) (by linarith))
    set a : ℝ := min (R - 1) (ξ - 1)
    have ha_lt_ξ : a < ξ := (min_le_right _ _).trans_lt (by linarith)
    have ha_le0 : a ≤ 0 := ha_lt_ξ.le.trans hξ
    have hw_cont : ContinuousOn w (Icc a 0) :=
      ((isNutrientODE_iff.mp hu₁_ode).1.continuousOn.sub
        (isNutrientODE_iff.mp hu₂_ode).1.continuousOn).mono fun _ hs ↦ hs.2
    obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ha_le0) hw_cont
    have hws₀_gt : C + ε < w s₀ := by
      have hle := hmax ⟨ha_lt_ξ.le, hξ⟩
      dsimp [w, C, ε] at hle ⊢; linarith
    have hs₀_ne_a : s₀ ≠ a := by
      rintro rfl
      have h1 : |w a - 0| < C + ε := hR a (by linarith [min_le_left (R - 1) (ξ - 1)])
      rw [sub_zero] at h1; linarith [(abs_lt.mp h1).2]
    have hs₀_ne_0 : s₀ ≠ 0 := by
      rintro rfl
      have : w 0 = 0 := by dsimp [w]; linarith
      linarith
    have hs₀_Ioo : s₀ ∈ Ioo a 0 :=
      ⟨lt_of_le_of_ne hs₀.1 hs₀_ne_a.symm, lt_of_le_of_ne hs₀.2 hs₀_ne_0⟩
    have hlocal : IsLocalMax w s₀ :=
      hmax.isLocalMax (Icc_mem_nhds hs₀_Ioo.1 hs₀_Ioo.2)
    have hdu₁ := ((isNutrientODE_iff.mp hu₁_ode).1.differentiableOn (by norm_num) s₀
      hs₀_Ioo.2.le).differentiableAt
      (Filter.mem_of_superset (Iio_mem_nhds hs₀_Ioo.2) Iio_subset_Iic_self)
    have hdu₂ := ((isNutrientODE_iff.mp hu₂_ode).1.differentiableOn (by norm_num) s₀
      hs₀_Ioo.2.le).differentiableAt
      (Filter.mem_of_superset (Iio_mem_nhds hs₀_Ioo.2) Iio_subset_Iic_self)
    have hdw0 : deriv w s₀ = 0 := hlocal.deriv_eq_zero
    have hdw_eq : deriv w s₀ = deriv u₁ s₀ - deriv u₂ s₀ := deriv_sub hdu₁ hdu₂
    have hd2_le : deriv (deriv w) s₀ ≤ 0 := by
      have hC2w : ContDiffOn ℝ 2 w (Iio 0) :=
        ((isNutrientODE_iff.mp hu₁_ode).1.sub (isNutrientODE_iff.mp hu₂_ode).1).mono
          Iio_subset_Iic_self
      have hC1dw : ContDiffOn ℝ 1 (deriv w) (Iio 0) :=
        hC2w.deriv_of_isOpen isOpen_Iio (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
      have hd_cont : ContinuousAt (deriv (deriv w)) s₀ :=
        (hC1dw.deriv_of_isOpen isOpen_Iio
          (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn.continuousAt
          (isOpen_Iio.mem_nhds hs₀_Ioo.2)
      by_contra! hd2_pos
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hd_cont (deriv (deriv w) s₀ / 2)
        (half_pos hd2_pos)
      set r := min (δ / 2) (min (s₀ - a) (-s₀) / 2)
      have hr : 0 < r := lt_min (half_pos hδ) (half_pos (lt_min (sub_pos.mpr hs₀_Ioo.1)
        (neg_pos.mpr hs₀_Ioo.2)))
      have hsub : Icc s₀ (s₀ + r) ⊆ Iio 0 := fun t ht ↦ by
        have hle_r : r ≤ -s₀ / 2 :=
          (min_le_right _ _).trans (by linarith [min_le_right (s₀ - a) (-s₀)])
        change t < 0
        linarith [ht.2, hle_r, hs₀_Ioo.2]
      have hd_mono : StrictMonoOn (deriv w) (Icc s₀ (s₀ + r)) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc s₀ (s₀ + r)) (hC1dw.continuousOn.mono hsub) ?_
        rw [interior_Icc]; intro t ht
        have hdist : dist t s₀ < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
          have : r ≤ δ / 2 := min_le_left _ _
          linarith [ht.2]
        have h1 := hball hdist
        rw [Real.dist_eq] at h1
        linarith [(abs_lt.mp h1).1]
      have hw_mono : StrictMonoOn w (Icc s₀ (s₀ + r)) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc s₀ (s₀ + r))
          (hC2w.continuousOn.mono hsub) ?_
        rw [interior_Icc]; intro t ht
        have := hd_mono (left_mem_Icc.mpr (by linarith : s₀ ≤ s₀ + r)) ⟨ht.1.le, ht.2.le⟩ ht.1
        linarith
      have hlt := hw_mono (left_mem_Icc.mpr (by linarith : s₀ ≤ s₀ + r))
        (right_mem_Icc.mpr (by linarith : s₀ ≤ s₀ + r)) (by linarith)
      have hmem_Icc : s₀ + r ∈ Icc a 0 :=
        ⟨by linarith [hs₀_Ioo.1], (hsub (right_mem_Icc.mpr (by linarith : s₀ ≤ s₀ + r))).le⟩
      have hmax_r : w (s₀ + r) ≤ w s₀ := hmax hmem_Icc
      linarith
    have hd2_w : deriv (deriv w) s₀ = deriv (deriv u₁) s₀ - deriv (deriv u₂) s₀ := by
      have hd_ev : deriv w =ᶠ[𝓝 s₀] fun t ↦ deriv u₁ t - deriv u₂ t :=
        Filter.mem_of_superset (Iio_mem_nhds hs₀_Ioo.2) fun t ht ↦ by
          have ht1 := ((isNutrientODE_iff.mp hu₁_ode).1.differentiableOn (by norm_num) t
            ht.le).differentiableAt (Filter.mem_of_superset (Iio_mem_nhds ht) Iio_subset_Iic_self)
          have ht2 := ((isNutrientODE_iff.mp hu₂_ode).1.differentiableOn (by norm_num) t
            ht.le).differentiableAt (Filter.mem_of_superset (Iio_mem_nhds ht) Iio_subset_Iic_self)
          exact deriv_sub ht1 ht2
      have hC1_1 := ((isNutrientODE_iff.mp hu₁_ode).1.mono Iio_subset_Iic_self).deriv_of_isOpen
        isOpen_Iio (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
      have hC1_2 := ((isNutrientODE_iff.mp hu₂_ode).1.mono Iio_subset_Iic_self).deriv_of_isOpen
        isOpen_Iio (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
      exact hd_ev.deriv_eq.trans (deriv_sub
        ((hC1_1.differentiableOn one_ne_zero s₀ hs₀_Ioo.2).differentiableAt
          (isOpen_Iio.mem_nhds hs₀_Ioo.2))
        ((hC1_2.differentiableOn one_ne_zero s₀ hs₀_Ioo.2).differentiableAt
          (isOpen_Iio.mem_nhds hs₀_Ioo.2)))
    have hode1 := (nutrientODE_interior hu₁_ode hs₀_Ioo.2).2.2
    have hode2 := (nutrientODE_interior hu₂_ode hs₀_Ioo.2).2.2
    have hd_eq_u : deriv u₁ s₀ = deriv u₂ s₀ := by linarith
    have hcomb : deriv (deriv w) s₀ = b₂ s₀ * w s₀ + (b₁ s₀ - b₂ s₀) * u₁ s₀ := by
      dsimp [w]; linear_combination hd2_w + hode1 - hode2 - c * hd_eq_u
    have hterm1 : m * (C + ε) < b₂ s₀ * w s₀ := by
      have h1 : m * (C + ε) < m * w s₀ := mul_lt_mul_of_pos_left hws₀_gt hm
      have h2 : m * w s₀ ≤ b₂ s₀ * w s₀ :=
        mul_le_mul_of_nonneg_right (hb₂m s₀ hs₀_Ioo.2.le) (by linarith)
      linarith
    have hterm2 : -(B * η₀) ≤ (b₁ s₀ - b₂ s₀) * u₁ s₀ := by
      have h1 := (abs_le.mp (hdb s₀ hs₀_Ioo.2.le)).1
      have h2 := hu₁ s₀ hs₀_Ioo.2.le
      nlinarith
    have hmC : m * C = η₀ * B := by dsimp [C]; field_simp [hm.ne']
    nlinarith
  intro ξ hξ
  rw [abs_le]
  constructor
  · have h := hone_side (fun s hs ↦ (hβ₁ s hs).1)
      (fun s hs ↦ by rw [abs_sub_comm]; exact hdiff_β s hs)
      (fun s hs ↦ ⟨hb₂.1 s hs, hη₂_le s hs⟩) hη₂ hη₁ hη₂0 hη₁0 hη₂_bot hη₁_bot ξ hξ
    linarith
  · exact hone_side (fun s hs ↦ (hβ₂ s hs).1) hdiff_β
      (fun s hs ↦ ⟨hb₁.1 s hs, hη₁_le s hs⟩) hη₁ hη₂ hη₁0 hη₂0 hη₁_bot hη₂_bot ξ hξ

/-- Uniform Lipschitz bound on the derivative `β ↦ η'` on `(-∞, 0]`:
`|η₁' ξ - η₂' ξ| ≤ ((M * (η₀ / m) + η₀) / c) * sup_{s ≤ 0} |β₁ s - β₂ s|`. -/
private theorem nutrient_deriv_sup_lipschitz {c m M η₀ B : ℝ} (hc : 0 < c) (hm : 0 < m)
    (hmM : m ≤ M) (hη₀ : 0 < η₀) (hB : 0 ≤ B) {β₁ β₂ η₁ η₂ : ℝ → ℝ}
    (hβ₁ : ∀ ξ ≤ 0, m ≤ β₁ ξ ∧ β₁ ξ ≤ M) (hβ₂ : ∀ ξ ≤ 0, m ≤ β₂ ξ ∧ β₂ ξ ≤ M)
    (hdiff_β : ∀ ξ ≤ 0, |β₁ ξ - β₂ ξ| ≤ B)
    (hη₁ : IsNutrientODE c (Iic 0) η₁ β₁) (hη₁0 : η₁ 0 = η₀) (hη₁_bot : Tendsto η₁ atBot (𝓝 0))
    (hη₂ : IsNutrientODE c (Iic 0) η₂ β₂) (hη₂0 : η₂ 0 = η₀) (hη₂_bot : Tendsto η₂ atBot (𝓝 0)) :
    ∀ ξ ≤ 0, |derivWithin η₁ (Iic 0) ξ - derivWithin η₂ (Iic 0) ξ| ≤
      ((M * (η₀ / m) + η₀) / c) * B := by
  have hsup := nutrient_sup_lipschitz hc hm hmM hη₀ hB hβ₁ hβ₂ hdiff_β hη₁ hη₁0 hη₁_bot
    hη₂ hη₂0 hη₂_bot
  have hb₁ := nutrient_negHalfLine_bounds hc hm hmM hη₀ hβ₁ hη₁ hη₁0 hη₁_bot
  have hb₂ := nutrient_negHalfLine_bounds hc hm hmM hη₀ hβ₂ hη₂ hη₂0 hη₂_bot
  have hC2₁ := (isNutrientODE_iff.mp hη₁).1
  have hC2₂ := (isNutrientODE_iff.mp hη₂).1
  have hνm_pos : 0 < sigmaRate c m := sigmaRate_pos hc hm
  have hη₁_le : ∀ ξ ≤ 0, η₁ ξ ≤ η₀ := fun ξ hξ ↦ by
    have hle := (hb₁.2.1 ξ hξ).2
    have hexp : Real.exp (sigmaRate c m * ξ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hνm_pos.le hξ)
    nlinarith
  set K : ℝ := (M * (η₀ / m) + η₀) * B
  have hK_nn : 0 ≤ K :=
    mul_nonneg (add_nonneg (mul_nonneg (hm.le.trans hmM) (div_nonneg hη₀.le hm.le)) hη₀.le) hB
  let d : ℝ → ℝ := fun ξ ↦ derivWithin η₁ (Iic 0) ξ - derivWithin η₂ (Iic 0) ξ
  let E : ℝ → ℝ := fun ξ ↦ Real.exp (c * ξ) * d ξ
  have hd_C1 : ContDiffOn ℝ 1 d (Iic 0) :=
    (hC2₁.derivWithin (uniqueDiffOn_Iic 0) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).sub
      (hC2₂.derivWithin (uniqueDiffOn_Iic 0) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
  have hE_deriv : ∀ s < 0, HasDerivAt E
      (Real.exp (c * s) * (β₂ s * (η₁ s - η₂ s) + (β₁ s - β₂ s) * η₁ s)) s := fun s hs ↦ by
    have h1 : HasDerivAt (fun t ↦ Real.exp (c * t)) (c * Real.exp (c * s)) s :=
      (((hasDerivAt_id s).const_mul c).exp).congr_deriv (by simp only [id_eq]; ring)
    have h2 : HasDerivAt d (derivWithin (derivWithin η₁ (Iic 0)) (Iic 0) s -
        derivWithin (derivWithin η₂ (Iic 0)) (Iic 0) s) s := by
      have h21 := ((hC2₁.derivWithin (uniqueDiffOn_Iic 0)
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn
        one_ne_zero s hs.le).hasDerivWithinAt.hasDerivAt
        (Filter.mem_of_superset (Iio_mem_nhds hs) Iio_subset_Iic_self)
      have h22 := ((hC2₂.derivWithin (uniqueDiffOn_Iic 0)
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn
        one_ne_zero s hs.le).hasDerivWithinAt.hasDerivAt
        (Filter.mem_of_superset (Iio_mem_nhds hs) Iio_subset_Iic_self)
      exact h21.sub h22
    refine (h1.mul h2).congr_deriv ?_
    have ho1 := (isNutrientODE_iff.mp hη₁).2 s hs.le
    have ho2 := (isNutrientODE_iff.mp hη₂).2 s hs.le
    dsimp [d]; linear_combination Real.exp (c * s) * (ho1 - ho2)
  have hE_lip : ∀ a ξ : ℝ, a ≤ ξ → ξ ≤ 0 →
      |E ξ - E a| ≤ (K / c) * (Real.exp (c * ξ) - Real.exp (c * a)) := by
    intro a ξ haξ hξ0
    let G₁ : ℝ → ℝ := fun s ↦ (K / c) * Real.exp (c * s) - E s
    let G₂ : ℝ → ℝ := fun s ↦ (K / c) * Real.exp (c * s) + E s
    have hE_cont : ContinuousOn E (Icc a ξ) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        hd_C1.continuousOn).mono fun _ hs ↦ hs.2.trans hξ0
    have hexp_cont : ContinuousOn (fun s ↦ (K / c) * Real.exp (c * s)) (Icc a ξ) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.const_mul _
    have hbd_rhs : ∀ s < 0, |β₂ s * (η₁ s - η₂ s) + (β₁ s - β₂ s) * η₁ s| ≤ K := fun s hs ↦ by
      have h1 : |β₂ s * (η₁ s - η₂ s)| ≤ M * ((η₀ / m) * B) := by
        rw [abs_mul, abs_of_pos (hm.trans_le (hβ₂ s hs.le).1)]
        exact mul_le_mul (hβ₂ s hs.le).2 (hsup s hs.le) (abs_nonneg _) (hm.le.trans hmM)
      have h2 : |(β₁ s - β₂ s) * η₁ s| ≤ B * η₀ := by
        rw [abs_mul, abs_of_pos (hb₁.1 s hs.le)]
        exact mul_le_mul (hdiff_β s hs.le) (hη₁_le s hs.le) (hb₁.1 s hs.le).le hB
      exact (abs_add_le _ _).trans (by dsimp [K]; linarith)
    have hG₁_mono : MonotoneOn G₁ (Icc a ξ) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a ξ) (hexp_cont.sub hE_cont) ?_ ?_
      · rw [interior_Icc]; intro s hs
        have hd1 : HasDerivAt (fun t ↦ (K / c) * Real.exp (c * t)) (K * Real.exp (c * s)) s :=
          ((((hasDerivAt_id s).const_mul c).exp).const_mul _).congr_deriv
            (by simp only [id_eq]; field_simp [hc.ne'])
        exact (hd1.sub (hE_deriv s (hs.2.trans_le hξ0))).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]; intro s hs
        have hd1 : HasDerivAt (fun t ↦ (K / c) * Real.exp (c * t)) (K * Real.exp (c * s)) s :=
          ((((hasDerivAt_id s).const_mul c).exp).const_mul _).congr_deriv
            (by simp only [id_eq]; field_simp [hc.ne'])
        have hsub_d : HasDerivAt G₁
            (K * Real.exp (c * s) -
              Real.exp (c * s) * (β₂ s * (η₁ s - η₂ s) + (β₁ s - β₂ s) * η₁ s)) s :=
          hd1.sub (hE_deriv s (hs.2.trans_le hξ0))
        change 0 ≤ deriv G₁ s
        rw [hsub_d.deriv]
        have hle := (abs_le.mp (hbd_rhs s (hs.2.trans_le hξ0))).2
        nlinarith [Real.exp_pos (c * s)]
    have hG₂_mono : MonotoneOn G₂ (Icc a ξ) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a ξ) (hexp_cont.add hE_cont) ?_ ?_
      · rw [interior_Icc]; intro s hs
        have hd1 : HasDerivAt (fun t ↦ (K / c) * Real.exp (c * t)) (K * Real.exp (c * s)) s :=
          ((((hasDerivAt_id s).const_mul c).exp).const_mul _).congr_deriv
            (by simp only [id_eq]; field_simp [hc.ne'])
        exact (hd1.add (hE_deriv s (hs.2.trans_le hξ0))).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]; intro s hs
        have hd1 : HasDerivAt (fun t ↦ (K / c) * Real.exp (c * t)) (K * Real.exp (c * s)) s :=
          ((((hasDerivAt_id s).const_mul c).exp).const_mul _).congr_deriv
            (by simp only [id_eq]; field_simp [hc.ne'])
        have hadd_d : HasDerivAt G₂
            (K * Real.exp (c * s) +
              Real.exp (c * s) * (β₂ s * (η₁ s - η₂ s) + (β₁ s - β₂ s) * η₁ s)) s :=
          hd1.add (hE_deriv s (hs.2.trans_le hξ0))
        change 0 ≤ deriv G₂ s
        rw [hadd_d.deriv]
        have hle := (abs_le.mp (hbd_rhs s (hs.2.trans_le hξ0))).1
        nlinarith [Real.exp_pos (c * s)]
    have h1 := hG₁_mono (left_mem_Icc.mpr haξ) (right_mem_Icc.mpr haξ) haξ
    have h2 := hG₂_mono (left_mem_Icc.mpr haξ) (right_mem_Icc.mpr haξ) haξ
    dsimp [G₁, G₂] at h1 h2
    rw [abs_le]; constructor <;> linarith
  have hE_bot : Tendsto E atBot (𝓝 0) := by
    have hd_bot : Tendsto (fun s ↦ deriv η₁ s - deriv η₂ s) atBot (𝓝 0) := by
      simpa using hb₁.2.2.2.2.1.sub hb₂.2.2.2.2.1
    have hprod := (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot hc tendsto_id)).mul hd_bot
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [Iio_mem_atBot (0 : ℝ)] with s hs
    simp [E, d, (nutrientODE_interior hη₁ hs).1, (nutrientODE_interior hη₂ hs).1]
  intro ξ hξ
  have hlhs : Tendsto (fun a ↦ |E ξ - E a|) atBot (𝓝 |E ξ|) := by
    simpa using (tendsto_const_nhds.sub hE_bot).abs
  have hrhs : Tendsto (fun a ↦ (K / c) * (Real.exp (c * ξ) - Real.exp (c * a))) atBot
      (𝓝 ((K / c) * Real.exp (c * ξ))) := by
    simpa using (tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atBot hc tendsto_id))).const_mul (K / c)
  have hle := le_of_tendsto_of_tendsto hlhs hrhs
    (Filter.Eventually.mono (Iic_mem_atBot ξ) fun a ha ↦ hE_lip a ξ ha hξ)
  rw [show |E ξ| = Real.exp (c * ξ) * |d ξ| by
    dsimp [E]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]] at hle
  have hdiv : |d ξ| ≤ K / c := by
    nlinarith [Real.exp_pos (c * ξ)]
  dsimp [K] at hdiv
  linarith [show (M * (η₀ / m) + η₀) * B / c = (M * (η₀ / m) + η₀) / c * B by ring]

/-- Existence of a semi-wavefront on `(-∞, 0]` for every `c > 0` and prescribed
`η₀ ∈ (0, c / (c + σ₂))`, proved via Schauder's fixed-point theorem in `Iic 0 →ᵇ ℝ` (`prop-ex1`). -/
theorem exists_semiWavefront_Iic_with_eta0 {D c η₀ : ℝ} (hD : 0 < D) (hc : 0 < c)
    (hη₀ : η₀ ∈ Ioo 0 (c / (c + sigmaTwo c))) :
    ∃ η β : ℝ → ℝ,
      IsSemiWavefrontNeg D c (Iic 0) η β ∧
      η 0 = η₀ ∧
      kappaThreshold c η₀ < β 0 ∧
      β 0 < 1 ∧
      (∀ ξ ≤ 0, 0 < derivWithin η (Iic 0) ξ) ∧
      (∀ ξ ≤ 0, derivWithin β (Iic 0) ξ < 0) := by
  set κ : ℝ := kappaThreshold c η₀
  have hσ₂_pos : 0 < sigmaTwo c := sigmaTwo_pos hc
  have hη₀_mul : η₀ * (c + sigmaTwo c) < c := (lt_div_iff₀ (add_pos hc hσ₂_pos)).mp hη₀.2
  have hη₀_lt1 : η₀ < 1 := by
    have h1 : η₀ * c < c := by nlinarith [hη₀.1]
    nlinarith
  have hκ_pos : 0 < κ := by
    dsimp [κ]; rw [kappaThreshold_def, sub_pos, div_lt_one hc]; exact hη₀_mul
  have hκ_lt1 : κ < 1 := by
    dsimp [κ]; rw [kappaThreshold_def]
    linarith [div_pos (mul_pos hη₀.1 (add_pos hc hσ₂_pos)) hc]
  have hνκ_pos : 0 < sigmaRate c κ := sigmaRate_pos hc hκ_pos
  set C_tail : ℝ := η₀ / (c * sigmaRate c κ)
  have hC_tail_pos : 0 < C_tail := div_pos hη₀.1 (mul_pos hc hνκ_pos)
  -- Banach space `E = Iic 0 →ᵇ ℝ` and closed convex subset `B = {f | κ ≤ f ≤ 1}`.
  let E := Iic (0 : ℝ) →ᵇ ℝ
  have heval_cont : ∀ x : Iic (0 : ℝ), Continuous (fun f : E ↦ f x) := fun x ↦
    (LipschitzWith.of_dist_le_mul (K := 1) fun f g ↦ by
      simpa using BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := g) x).continuous
  let B : Set E := {f : E | ∀ x : Iic (0 : ℝ), κ ≤ f x ∧ f x ≤ 1}
  have hB_closed : IsClosed B := by
    have hEq : B = ⋂ x : Iic (0 : ℝ), (fun f : E ↦ f x) ⁻¹' Icc κ 1 := by
      ext f; simp [B, mem_Icc]
    rw [hEq]
    exact isClosed_iInter fun x ↦ isClosed_Icc.preimage (heval_cont x)
  have hB_conv : Convex ℝ B := by
    intro f hf g hg a b ha hb hab x
    have hf' := hf x; have hg' := hg x
    change κ ≤ a * f x + b * g x ∧ a * f x + b * g x ≤ 1
    constructor <;> nlinarith
  let oneE : E := BoundedContinuousFunction.const (Iic (0 : ℝ)) (1 : ℝ)
  have hB_ne : B.Nonempty := ⟨oneE, fun _ ↦ ⟨hκ_lt1.le, le_rfl⟩⟩
  -- Extend `f : E` to `ℝ → ℝ` by clamping at `0`.
  let extFn : E → ℝ → ℝ := fun f ξ ↦ f ⟨min ξ 0, min_le_right _ _⟩
  have hext_eq : ∀ (f : E) (ξ : ℝ) (hξ : ξ ≤ 0), extFn f ξ = f ⟨ξ, hξ⟩ := fun f ξ hξ ↦ by
    dsimp [extFn]; congr 1; exact Subtype.ext (min_eq_left hξ)
  have hext_cont : ∀ f : E, ContinuousOn (extFn f) (Iic 0) := fun f ↦ by
    have hc_min : Continuous (fun ξ : ℝ ↦ (⟨min ξ 0, min_le_right _ _⟩ : Iic (0 : ℝ))) :=
      Continuous.subtype_mk (continuous_id.min continuous_const) _
    exact (f.continuous.comp hc_min).continuousOn
  have hext_bd : ∀ {f : E}, f ∈ B → ∀ ξ ≤ 0, κ ≤ extFn f ξ ∧ extFn f ξ ≤ 1 := by
    intro f hf ξ hξ
    rw [hext_eq f ξ hξ]; exact hf ⟨ξ, hξ⟩
  -- Associated nutrient and bacteria shooting profiles for `f ∈ B`.
  let ηOf : ∀ f : E, f ∈ B → ℝ → ℝ := fun f hf ↦
    nutrientProfile c κ 1 η₀ hc hκ_pos hκ_lt1.le ⟨hη₀.1, hη₀_lt1⟩ (extFn f) (hext_cont f)
      (hext_bd hf)
  have hηOf_spec : ∀ (f : E) (hf : f ∈ B),
      IsNutrientODE c (Iic 0) (ηOf f hf) (extFn f) ∧
        ηOf f hf 0 = η₀ ∧
        Tendsto (ηOf f hf) atBot (𝓝 0) ∧
        Tendsto (deriv (ηOf f hf)) atBot (𝓝 0) ∧
        (∀ ξ ≤ 0, 0 < ηOf f hf ξ) ∧
        (∀ ξ < 0, 0 < deriv (ηOf f hf) ξ) ∧
        0 < derivWithin (ηOf f hf) (Iic 0) 0 ∧
        (∀ ξ ≤ 0, η₀ * Real.exp (sigmaRate c 1 * ξ) ≤ ηOf f hf ξ ∧
          ηOf f hf ξ ≤ η₀ * Real.exp (sigmaRate c κ * ξ)) ∧
        η₀ * sigmaRate c κ ≤ derivWithin (ηOf f hf) (Iic 0) 0 ∧
        derivWithin (ηOf f hf) (Iic 0) 0 ≤ η₀ * sigmaRate c 1 :=
    fun f hf ↦ nutrientProfile_spec hc hκ_pos hκ_lt1.le ⟨hη₀.1, hη₀_lt1⟩ (hext_cont f) (hext_bd hf)
  have hshoot : ∀ (f : E) (hf : f ∈ B),
      ∃ y₀ ∈ Ioo κ 1, ∃ y : ℝ → ℝ,
        IsBacteriaIVPSol D c (ηOf f hf) y₀ (Iic 0) y ∧
        Tendsto y atBot (𝓝 1) ∧
        (∀ ξ ≤ 0, κ < y ξ ∧ y ξ < 1) ∧
        (∀ ξ < 0, deriv y ξ < 0) ∧
        (∀ ξ ≤ 0, derivWithin y (Iic 0) ξ < 0) ∧
        (∀ ξ ≤ 0, 1 - y ξ ≤ C_tail * Real.exp (sigmaRate c κ * ξ)) ∧
        (∀ y₀' : ℝ, ∀ y' : ℝ → ℝ,
          IsBacteriaIVPSol D c (ηOf f hf) y₀' (Iic 0) y' →
          Tendsto y' atBot (𝓝 1) → y₀' = y₀ ∧ EqOn y' y (Iic 0)) := fun f hf ↦ by
    have hs := hηOf_spec f hf
    exact exists_unique_bacteriaIVP_shooting hD hc hη₀ (hext_bd hf) hs.1 hs.2.1 hs.2.2.1
  -- Define the Schauder operator `T : E → E`.
  classical
  let T : E → E := fun f ↦
    if hf : f ∈ B then
      let y := (hshoot f hf).choose_spec.2.choose
      have hy := (hshoot f hf).choose_spec.2.choose_spec
      BoundedContinuousFunction.mkOfBound
        ⟨fun x : Iic (0 : ℝ) ↦ y x.1,
          (isBacteriaIVPSol_iff.mp hy.1).2.2.1.comp_continuous continuous_subtype_val
            fun x ↦ x.2⟩ 1
        (fun x y' ↦ by
          rw [Real.dist_eq]
          change |y x.1 - y y'.1| ≤ 1
          have hx := hy.2.2.1 x.1 x.2
          have hy' := hy.2.2.1 y'.1 y'.2
          rw [abs_le]; constructor <;> linarith)
    else oneE
  have hT_spec : ∀ (f : E) (hf : f ∈ B),
      ∃ y₀ ∈ Ioo κ 1,
        IsBacteriaIVPSol D c (ηOf f hf) y₀ (Iic 0) (extFn (T f)) ∧
        Tendsto (extFn (T f)) atBot (𝓝 1) ∧
        (∀ ξ ≤ 0, κ < extFn (T f) ξ ∧ extFn (T f) ξ < 1) ∧
        (∀ ξ < 0, deriv (extFn (T f)) ξ < 0) ∧
        (∀ ξ ≤ 0, derivWithin (extFn (T f)) (Iic 0) ξ < 0) ∧
        (∀ ξ ≤ 0, 1 - extFn (T f) ξ ≤ C_tail * Real.exp (sigmaRate c κ * ξ)) ∧
        (∀ y₀' : ℝ, ∀ y' : ℝ → ℝ,
          IsBacteriaIVPSol D c (ηOf f hf) y₀' (Iic 0) y' →
          Tendsto y' atBot (𝓝 1) → y₀' = y₀ ∧ EqOn y' (extFn (T f)) (Iic 0)) := by
    intro f hf
    set y₀ := (hshoot f hf).choose
    have hy₀ := (hshoot f hf).choose_spec.1
    set y := (hshoot f hf).choose_spec.2.choose
    have hy := (hshoot f hf).choose_spec.2.choose_spec
    have hEq : EqOn (extFn (T f)) y (Iic 0) := fun ξ hξ ↦ by
      rw [hext_eq (T f) ξ hξ]
      simp only [T, hf, ↓reduceDIte]
      rfl
    refine ⟨y₀, hy₀, ?_, ?_, fun ξ hξ ↦ hEq hξ ▸ hy.2.2.1 ξ hξ, ?_, ?_,
      fun ξ hξ ↦ hEq hξ ▸ hy.2.2.2.2.2.1 ξ hξ, fun y₀' y' hy' hbot' ↦ ?_⟩
    · rw [isBacteriaIVPSol_iff]
      have hs := isBacteriaIVPSol_iff.mp hy.1
      refine ⟨le_rfl, Subset.rfl, hs.2.2.1.congr hEq, (hEq le_rfl).trans hs.2.2.2.1,
        fun ξ hξ ↦ (hEq hξ).symm ▸ hs.2.2.2.2.1 ξ hξ, fun ξ hξ ↦ ?_⟩
      rw [hEq hξ]
      exact (hs.2.2.2.2.2 ξ hξ).congr hEq (hEq hξ)
    · exact hy.2.1.congr' (Filter.Eventually.mono (Iic_mem_atBot (0 : ℝ)) fun ξ hξ ↦ (hEq hξ).symm)
    · intro ξ hξ
      have hev : extFn (T f) =ᶠ[𝓝 ξ] y :=
        Filter.mem_of_superset (Iio_mem_nhds hξ) fun s hs ↦ hEq hs.le
      rw [hev.deriv_eq]; exact hy.2.2.2.1 ξ hξ
    · intro ξ hξ
      rw [derivWithin_congr hEq (hEq hξ)]; exact hy.2.2.2.2.1 ξ hξ
    · obtain ⟨h1, h2⟩ := hy.2.2.2.2.2.2 y₀' y' hy' hbot'
      exact ⟨h1, fun ξ hξ ↦ (h2 hξ).trans (hEq hξ).symm⟩
  -- Step 1: `B` is invariant for `T`.
  have hT_maps : MapsTo T B B := fun f hf x ↦ by
    obtain ⟨_, _, _, _, hbd, _, _, _, _⟩ := hT_spec f hf
    have h := hbd x.1 x.2
    rw [hext_eq (T f) x.1 x.2] at h
    exact ⟨h.1.le, h.2.le⟩
  -- Step 2: Uniform derivative bound on `[-R, 0]` for `T '' B` and relative compactness.
  have hT_deriv_bound : ∀ f ∈ B, ∀ ξ ≤ 0,
      |derivWithin (extFn (T f)) (Iic 0) ξ| ≤
        (sigmaTwo c + c) / (D * κ * Real.exp (sigmaTwo c * ξ)) := by
    intro f hf ξ hξ
    obtain ⟨_, _, hsol, _, hbd, _, hdneg, _, _⟩ := hT_spec f hf
    have hηs := hηOf_spec f hf
    have hd_eq : derivWithin (extFn (T f)) (Iic 0) ξ =
        (c * (1 - extFn (T f) ξ) - derivWithin (ηOf f hf) (Iic 0) ξ - c * ηOf f hf ξ) /
          (D * ηOf f hf ξ * extFn (T f) ξ) :=
      ((isBacteriaIVPSol_iff.mp hsol).2.2.2.2.2 ξ hξ).derivWithin (uniqueDiffOn_Iic 0 ξ hξ)
    rw [abs_of_neg (hdneg ξ hξ), hd_eq]
    have hη_pos : 0 < ηOf f hf ξ := hηs.2.2.2.2.1 ξ hξ
    have hy_gt : κ < extFn (T f) ξ := (hbd ξ hξ).1
    have hy_lt : extFn (T f) ξ < 1 := (hbd ξ hξ).2
    have hden_pos : 0 < D * ηOf f hf ξ * extFn (T f) ξ :=
      mul_pos (mul_pos hD hη_pos) (hκ_pos.trans hy_gt)
    -- `η' + c η` is increasing on `(-∞, 0]`, so `≤ η'(0) + c η₀ ≤ η₀ (σ₂ + c)`.
    have hF_le : derivWithin (ηOf f hf) (Iic 0) ξ + c * ηOf f hf ξ ≤ η₀ * (sigmaTwo c + c) := by
      let F : ℝ → ℝ := fun s ↦ derivWithin (ηOf f hf) (Iic 0) s + c * ηOf f hf s
      have hη'_C1 := (isNutrientODE_iff.mp hηs.1).1.derivWithin (uniqueDiffOn_Iic 0)
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
      have hF_mono : MonotoneOn F (Iic 0) := monotoneOn_of_deriv_nonneg (convex_Iic 0)
        (hη'_C1.continuousOn.add ((isNutrientODE_iff.mp hηs.1).1.continuousOn.const_mul c))
        (by rw [interior_Iic]; intro s hs
            have h1 := (hη'_C1.differentiableOn one_ne_zero s hs.le).differentiableAt
              (Filter.mem_of_superset (Iio_mem_nhds hs) Iio_subset_Iic_self)
            have h2 := ((isNutrientODE_iff.mp hηs.1).1.differentiableOn (by norm_num) s
              hs.le).differentiableAt
              (Filter.mem_of_superset (Iio_mem_nhds hs) Iio_subset_Iic_self)
            exact (h1.add (h2.const_mul c)).differentiableWithinAt)
        (by rw [interior_Iic]; intro s hs
            have h1 := (hη'_C1.differentiableOn one_ne_zero s hs.le).hasDerivWithinAt.hasDerivAt
              (Filter.mem_of_superset (Iio_mem_nhds hs) Iio_subset_Iic_self)
            have h2 := (((isNutrientODE_iff.mp hηs.1).1.differentiableOn (by norm_num) s
              hs.le).hasDerivWithinAt.hasDerivAt
              (Filter.mem_of_superset (Iio_mem_nhds hs) Iio_subset_Iic_self)).const_mul c
            have hadd : HasDerivAt F (ηOf f hf s * extFn f s) s :=
              (h1.add h2).congr_deriv (by linarith [(isNutrientODE_iff.mp hηs.1).2 s hs.le])
            change 0 ≤ deriv F s
            rw [hadd.deriv]
            exact mul_nonneg (hηs.2.2.2.2.1 s hs.le).le (hκ_pos.le.trans (hext_bd hf s hs.le).1))
      have hle0 : F ξ ≤ F 0 := hF_mono hξ le_rfl hξ
      have hd0 : derivWithin (ηOf f hf) (Iic 0) 0 ≤ η₀ * sigmaTwo c := by
        simpa [sigmaTwo_eq_sigmaRate_one] using hηs.2.2.2.2.2.2.2.2.2
      dsimp [F] at hle0; rw [hηs.2.1] at hle0; linarith
    have hη_lo : η₀ * Real.exp (sigmaTwo c * ξ) ≤ ηOf f hf ξ := by
      simpa [sigmaTwo_eq_sigmaRate_one] using (hηs.2.2.2.2.2.2.2.1 ξ hξ).1
    have hnum_le : -(c * (1 - extFn (T f) ξ) - derivWithin (ηOf f hf) (Iic 0) ξ -
        c * ηOf f hf ξ) ≤ η₀ * (sigmaTwo c + c) := by nlinarith
    have hden_ge : D * (η₀ * Real.exp (sigmaTwo c * ξ)) * κ ≤
        D * ηOf f hf ξ * extFn (T f) ξ := by
      have h1 : D * (η₀ * Real.exp (sigmaTwo c * ξ)) ≤ D * ηOf f hf ξ :=
        mul_le_mul_of_nonneg_left hη_lo hD.le
      exact mul_le_mul h1 hy_gt.le hκ_pos.le (mul_nonneg hD.le hη_pos.le)
    rw [← neg_div]
    calc (-(c * (1 - extFn (T f) ξ) - derivWithin (ηOf f hf) (Iic 0) ξ - c * ηOf f hf ξ)) /
            (D * ηOf f hf ξ * extFn (T f) ξ)
        ≤ (η₀ * (sigmaTwo c + c)) / (D * (η₀ * Real.exp (sigmaTwo c * ξ)) * κ) :=
          div_le_div₀ (mul_nonneg hη₀.1.le (add_nonneg hσ₂_pos.le hc.le)) hnum_le
            (mul_pos (mul_pos hD (mul_pos hη₀.1 (Real.exp_pos _))) hκ_pos) hden_ge
      _ = (sigmaTwo c + c) / (D * κ * Real.exp (sigmaTwo c * ξ)) := by
          field_simp [hη₀.1.ne', hD.ne', hκ_pos.ne', (Real.exp_pos _).ne']
  have hT_compact : IsCompact (closure (T '' B)) := by
    refine isCompact_iff_totallyBounded_isComplete.mpr ⟨TotallyBounded.closure ?_,
      isClosed_closure.isComplete⟩
    rw [Metric.totallyBounded_iff]
    intro ε hε
    -- Choose `R > 0` so the tail `1 - y(ξ) < ε / 4` on `(-∞, -R]`.
    have htail_lim :
        Tendsto (fun R : ℝ ↦ C_tail * Real.exp (sigmaRate c κ * (-R))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atBot hνκ_pos tendsto_neg_atTop_atBot)).const_mul C_tail
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (htail_lim (Iio_mem_nhds (by positivity : 0 < ε / 4)))
    set R : ℝ := max R₀ 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hR_tail : C_tail * Real.exp (sigmaRate c κ * (-R)) < ε / 4 := hR₀ R (le_max_left _ _)
    -- Restrict `T '' B` to `Icc (-R) 0 →ᵇ ℝ` and apply Arzelà–Ascoli.
    let res : E → (Icc (-R) 0 →ᵇ ℝ) := fun g ↦
      BoundedContinuousFunction.mkOfBound
        ⟨fun x : Icc (-R) 0 ↦ g ⟨x.1, x.2.2⟩,
          g.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)⟩
        (2 * ‖g‖) (fun x y ↦ by
          calc dist (g ⟨x.1, x.2.2⟩) (g ⟨y.1, y.2.2⟩)
              ≤ ‖g ⟨x.1, x.2.2⟩‖ + ‖g ⟨y.1, y.2.2⟩‖ := dist_le_norm_add_norm _ _
            _ ≤ ‖g‖ + ‖g‖ := add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _)
            _ = 2 * ‖g‖ := by ring)
    set M_R : ℝ := (sigmaTwo c + c) / (D * κ * Real.exp (sigmaTwo c * (-R)))
    have hM_R_pos : 0 < M_R :=
      div_pos (add_pos hσ₂_pos hc) (mul_pos (mul_pos hD hκ_pos) (Real.exp_pos _))
    have hres_lip : ∀ g ∈ res '' (T '' B), LipschitzWith (Real.toNNReal M_R) g := by
      rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [Real.coe_toNNReal M_R hM_R_pos.le]
      change |T f ⟨x.1, x.2.2⟩ - T f ⟨y.1, y.2.2⟩| ≤ M_R * |x.1 - y.1|
      rw [← hext_eq (T f) x.1 x.2.2, ← hext_eq (T f) y.1 y.2.2]
      wlog hxy : x.1 ≤ y.1 generalizing x y
      · rw [abs_sub_comm, abs_sub_comm x.1]; exact this y x (le_of_not_ge hxy)
      rcases eq_or_lt_of_le hxy with hEq | hlt
      · simp [hEq]
      · obtain ⟨_, _, hsol, _, _, _, _, _, _⟩ := hT_spec f hf
        obtain ⟨s, hs, hMVT⟩ := exists_hasDerivAt_eq_slope (extFn (T f))
          (fun t ↦ derivWithin (extFn (T f)) (Iic 0) t) hlt
          ((isBacteriaIVPSol_iff.mp hsol).2.2.1.mono fun _ ht ↦ ht.2.trans y.2.2)
          (fun t ht ↦ ((isBacteriaIVPSol_iff.mp hsol).2.2.2.2.2 t (ht.2.le.trans y.2.2)).hasDerivAt
            (Filter.mem_of_superset (Iio_mem_nhds (ht.2.trans_le y.2.2)) Iio_subset_Iic_self)
            |>.congr_deriv (((isBacteriaIVPSol_iff.mp hsol).2.2.2.2.2 t
              (ht.2.le.trans y.2.2)).derivWithin (uniqueDiffOn_Iic 0 t (ht.2.le.trans y.2.2))).symm)
        have hbd_s := hT_deriv_bound f hf s (hs.2.le.trans y.2.2)
        have hexp_le : Real.exp (sigmaTwo c * (-R)) ≤ Real.exp (sigmaTwo c * s) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (x.2.1.trans hs.1.le) hσ₂_pos.le)
        have hM_ge : (sigmaTwo c + c) / (D * κ * Real.exp (sigmaTwo c * s)) ≤ M_R :=
          div_le_div_of_nonneg_left (add_pos hσ₂_pos hc).le
            (mul_pos (mul_pos hD hκ_pos) (Real.exp_pos _))
            (mul_le_mul_of_nonneg_left hexp_le (mul_pos hD hκ_pos).le)
        have hslope_bd : |extFn (T f) y.1 - extFn (T f) x.1| / (y.1 - x.1) ≤ M_R := by
          rw [← abs_of_pos (sub_pos.mpr hlt), ← abs_div, ← hMVT]
          exact hbd_s.trans hM_ge
        rw [abs_sub_comm, abs_sub_comm x.1, abs_of_pos (sub_pos.mpr hlt)]
        exact (div_le_iff₀ (sub_pos.mpr hlt)).mp hslope_bd
    have hres_AA : IsCompact (closure (res '' (T '' B))) := by
      refine BoundedContinuousFunction.arzela_ascoli (Icc κ 1) isCompact_Icc (res '' (T '' B)) ?_ ?_
      · rintro _ x ⟨g, ⟨f, hf, rfl⟩, rfl⟩
        exact hT_maps hf ⟨x.1, x.2.2⟩
      · intro x
        refine Metric.equicontinuousAt_iff.mpr fun δ hδ ↦ ⟨δ / (M_R + 1), by positivity,
          fun y hy g ↦ ?_⟩
        have h1 := (hres_lip g.1 g.2).dist_le_mul y x
        rw [Real.coe_toNNReal M_R hM_R_pos.le] at h1
        have h2 : M_R * dist y x < M_R * (δ / (M_R + 1)) := mul_lt_mul_of_pos_left hy hM_R_pos
        have h3 : M_R * (δ / (M_R + 1)) ≤ δ := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
        rw [dist_comm]; linarith
    have hres_tb : TotallyBounded (res '' (T '' B)) :=
      hres_AA.totallyBounded.subset subset_closure
    obtain ⟨F_res, hF_fin, hF_cov⟩ :=
      Metric.totallyBounded_iff.mp hres_tb (ε / 4) (by positivity)
    let F_hit : Set (Icc (-R) 0 →ᵇ ℝ) := {u ∈ F_res | ∃ g ∈ T '' B, res g ∈ Metric.ball u (ε / 4)}
    have hpick : ∀ u ∈ F_hit, ∃ g ∈ T '' B, res g ∈ Metric.ball u (ε / 4) := fun _ hu ↦ hu.2
    choose pick hpick_mem hpick_ball using hpick
    let F : Set E := {g | ∃ u, ∃ hu : u ∈ F_hit, pick u hu = g}
    refine ⟨F, ?_, ?_⟩
    · have himg : F = (fun p : F_hit ↦ pick p.1 p.2) '' univ := by
        ext g; simp [F]
      rw [himg]
      have hF_hit_fin : F_hit.Finite := hF_fin.subset (fun _ hu ↦ hu.1)
      have : Finite F_hit := hF_hit_fin.to_subtype
      exact Set.toFinite _
    · intro g hg
      obtain ⟨u, hu_F, hdist_u⟩ := mem_iUnion₂.mp (hF_cov (mem_image_of_mem res hg))
      have hu_hit : u ∈ F_hit := ⟨hu_F, g, hg, hdist_u⟩
      refine mem_iUnion₂.mpr ⟨pick u hu_hit, ⟨u, hu_hit, rfl⟩, ?_⟩
      rw [Metric.mem_ball]
      refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hε).le).mpr fun x ↦ ?_)
        (half_lt_self hε)
      rcases le_or_gt (-R) x.1 with hge | hlt
      · have h1 := BoundedContinuousFunction.dist_coe_le_dist (f := res g)
          (g := res (pick u hu_hit)) ⟨x.1, hge, x.2⟩
        have h2 : dist (res g) (res (pick u hu_hit)) < ε / 2 := by
          have ht := dist_triangle_right (res g) (res (pick u hu_hit)) u
          have ha : dist (res g) u < ε / 4 := Metric.mem_ball.mp hdist_u
          have hb : dist (res (pick u hu_hit)) u < ε / 4 := Metric.mem_ball.mp (hpick_ball u hu_hit)
          linarith
        exact h1.trans h2.le
      · obtain ⟨f₁, hf₁, rfl⟩ := hg
        obtain ⟨f₂, hf₂, hpick_f₂⟩ := hpick_mem u hu_hit
        obtain ⟨_, _, _, _, hbd₁, _, _, htail₁, _⟩ := hT_spec f₁ hf₁
        obtain ⟨_, _, _, _, hbd₂, _, _, htail₂, _⟩ := hT_spec f₂ hf₂
        have ht1 : 1 - T f₁ x < ε / 4 := by
          rw [← hext_eq (T f₁) x.1 x.2]
          exact (htail₁ x.1 x.2).trans_lt ((mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlt.le hνκ_pos.le))
            hC_tail_pos.le).trans_lt hR_tail)
        have ht2 : 1 - T f₂ x < ε / 4 := by
          rw [← hext_eq (T f₂) x.1 x.2]
          exact (htail₂ x.1 x.2).trans_lt ((mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlt.le hνκ_pos.le))
            hC_tail_pos.le).trans_lt hR_tail)
        have hlt1 : T f₁ x < 1 := by rw [← hext_eq (T f₁) x.1 x.2]; exact (hbd₁ x.1 x.2).2
        have hlt2 : T f₂ x < 1 := by rw [← hext_eq (T f₂) x.1 x.2]; exact (hbd₂ x.1 x.2).2
        rw [← hpick_f₂, Real.dist_eq, abs_le]; constructor <;> linarith
  -- Step 3: Continuity of `T` on `B`.
  have hT_cont : ContinuousOn T B := by
    rw [Metric.continuousOn_iff]
    intro f hf ε hε
    by_contra! hbad
    have hseq : ∀ n : ℕ, ∃ fn ∈ B, dist fn f < 1 / ((n : ℝ) + 1) ∧ ε ≤ dist (T fn) (T f) :=
      fun n ↦ hbad (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
    choose fn hfn_B hfn_dist hfn_far using hseq
    have hfn_lim : Tendsto fn atTop (𝓝 f) :=
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
        (fun n ↦ (hfn_dist n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    obtain ⟨g, _, φ, hφ, hg_lim⟩ := hT_compact.tendsto_subseq
      (fun n ↦ subset_closure (mem_image_of_mem T (hfn_B n)))
    have hφ_lim : Tendsto (fn ∘ φ) atTop (𝓝 f) := hfn_lim.comp hφ.tendsto_atTop
    have hη_lim : ∀ ξ ≤ 0, Tendsto (fun k ↦ ηOf (fn (φ k)) (hfn_B (φ k)) ξ) atTop
        (𝓝 (ηOf f hf ξ)) := fun ξ hξ ↦ by
      refine tendsto_iff_dist_tendsto_zero.mpr
        (squeeze_zero (g := fun k ↦ (η₀ / κ) * dist (fn (φ k)) f) (fun _ ↦ dist_nonneg)
          (fun k ↦ ?_) ?_)
      · rw [Real.dist_eq]
        have hs1 := hηOf_spec (fn (φ k)) (hfn_B (φ k))
        have hs2 := hηOf_spec f hf
        exact nutrient_sup_lipschitz hc hκ_pos hκ_lt1.le hη₀.1 dist_nonneg
          (hext_bd (hfn_B (φ k))) (hext_bd hf)
          (fun s hs ↦ by
            rw [hext_eq _ s hs, hext_eq _ s hs, ← Real.dist_eq]
            exact BoundedContinuousFunction.dist_coe_le_dist (f := fn (φ k)) (g := f) ⟨s, hs⟩)
          hs1.1 hs1.2.1 hs1.2.2.1 hs2.1 hs2.2.1 hs2.2.2.1 ξ hξ
      · have h0 : Tendsto (fun k ↦ (η₀ / κ) * dist (fn (φ k)) f) atTop (𝓝 ((η₀ / κ) * 0)) :=
          (tendsto_iff_dist_tendsto_zero.mp hφ_lim).const_mul (η₀ / κ)
        rwa [mul_zero] at h0
    have hη'_lim : ∀ ξ ≤ 0, Tendsto (fun k ↦ derivWithin (ηOf (fn (φ k)) (hfn_B (φ k))) (Iic 0) ξ)
        atTop (𝓝 (derivWithin (ηOf f hf) (Iic 0) ξ)) := fun ξ hξ ↦ by
      refine tendsto_iff_dist_tendsto_zero.mpr
        (squeeze_zero (g := fun k ↦ ((1 * (η₀ / κ) + η₀) / c) * dist (fn (φ k)) f)
          (fun _ ↦ dist_nonneg) (fun k ↦ ?_) ?_)
      · rw [Real.dist_eq]
        have hs1 := hηOf_spec (fn (φ k)) (hfn_B (φ k))
        have hs2 := hηOf_spec f hf
        exact nutrient_deriv_sup_lipschitz hc hκ_pos hκ_lt1.le hη₀.1 dist_nonneg
          (hext_bd (hfn_B (φ k))) (hext_bd hf)
          (fun s hs ↦ by
            rw [hext_eq _ s hs, hext_eq _ s hs, ← Real.dist_eq]
            exact BoundedContinuousFunction.dist_coe_le_dist (f := fn (φ k)) (g := f) ⟨s, hs⟩)
          hs1.1 hs1.2.1 hs1.2.2.1 hs2.1 hs2.2.1 hs2.2.2.1 ξ hξ
      · have h0 : Tendsto (fun k ↦ ((1 * (η₀ / κ) + η₀) / c) * dist (fn (φ k)) f) atTop
            (𝓝 (((1 * (η₀ / κ) + η₀) / c) * 0)) :=
          (tendsto_iff_dist_tendsto_zero.mp hφ_lim).const_mul ((1 * (η₀ / κ) + η₀) / c)
        rwa [mul_zero] at h0
    -- Show `g` satisfies the same bacteria shooting IVP with `ηOf f hf` and `g(-∞) = 1`.
    have hg_eval : ∀ ξ ≤ 0, Tendsto (fun k ↦ extFn (T (fn (φ k))) ξ) atTop (𝓝 (extFn g ξ)) :=
      fun ξ hξ ↦ by
        simp_rw [hext_eq _ ξ hξ]
        exact (heval_cont ⟨ξ, hξ⟩).continuousAt.tendsto.comp hg_lim
    have hg_bd : ∀ ξ ≤ 0, κ ≤ extFn g ξ ∧ extFn g ξ ≤ 1 := fun ξ hξ ↦
      ⟨ge_of_tendsto (hg_eval ξ hξ) (Eventually.of_forall fun k ↦
          ((hT_spec _ (hfn_B (φ k))).choose_spec.2.2.2.1 ξ hξ).1.le),
       le_of_tendsto (hg_eval ξ hξ) (Eventually.of_forall fun k ↦
          ((hT_spec _ (hfn_B (φ k))).choose_spec.2.2.2.1 ξ hξ).2.le)⟩
    have hg_tail : ∀ ξ ≤ 0, 1 - extFn g ξ ≤ C_tail * Real.exp (sigmaRate c κ * ξ) := fun ξ hξ ↦
      le_of_tendsto (tendsto_const_nhds.sub (hg_eval ξ hξ)) (Eventually.of_forall fun k ↦
        (hT_spec _ (hfn_B (φ k))).choose_spec.2.2.2.2.2.2.1 ξ hξ)
    have hg_bot : Tendsto (extFn g) atBot (𝓝 1) := by
      refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero'
        (g := fun ξ ↦ C_tail * Real.exp (sigmaRate c κ * ξ))
        (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ ?_)
      · filter_upwards [Iic_mem_atBot (0 : ℝ)] with ξ hξ
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hg_bd ξ hξ).2)]
        linarith [hg_tail ξ hξ]
      · simpa using (Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atBot hνκ_pos tendsto_id)).const_mul C_tail
    -- Pass to the limit in the integral form of the bacteria ODE on `[a, 0]`.
    let rhs : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ := fun η y s ↦
      (c * (1 - y s) - derivWithin η (Iic 0) s - c * η s) / (D * η s * y s)
    have hrhs_cont : ∀ (hη : ContDiffOn ℝ 2 (ηOf f hf) (Iic 0)),
        ContinuousOn (rhs (ηOf f hf) (extFn g)) (Iic 0) := fun hη ↦ by
      have hη'_c :=
        (hη.derivWithin (uniqueDiffOn_Iic 0) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn
      refine ContinuousOn.div
        (((continuousOn_const.sub (hext_cont g)).const_mul c |>.sub hη'_c).sub
          (hη.continuousOn.const_mul c))
        ((hη.continuousOn.const_mul D).mul (hext_cont g)) fun s hs ↦
        (mul_pos (mul_pos hD ((hηOf_spec f hf).2.2.2.2.1 s hs))
          (hκ_pos.trans_le (hg_bd s hs).1)).ne'
    have hg_int : ∀ a ≤ 0,
        extFn g 0 - extFn g a = ∫ s in a..0, rhs (ηOf f hf) (extFn g) s := fun a ha ↦ by
      have hfk_int : ∀ k : ℕ, extFn (T (fn (φ k))) 0 - extFn (T (fn (φ k))) a =
          ∫ s in a..0, rhs (ηOf (fn (φ k)) (hfn_B (φ k))) (extFn (T (fn (φ k)))) s := fun k ↦ by
        obtain ⟨_, _, hsolk, _, _, _, _, _, _⟩ := hT_spec (fn (φ k)) (hfn_B (φ k))
        have hηk := hηOf_spec (fn (φ k)) (hfn_B (φ k))
        have hηk_C2 := (isNutrientODE_iff.mp hηk.1).1
        have hηk'_c := (hηk_C2.derivWithin (uniqueDiffOn_Iic 0)
          (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn
        have hcontk : ContinuousOn (rhs (ηOf (fn (φ k)) (hfn_B (φ k))) (extFn (T (fn (φ k)))))
            (uIcc a 0) := by
          rw [uIcc_of_le ha]
          exact (ContinuousOn.div
            (((continuousOn_const.sub (hext_cont _)).const_mul c |>.sub hηk'_c).sub
              (hηk_C2.continuousOn.const_mul c))
            ((hηk_C2.continuousOn.const_mul D).mul (hext_cont _)) fun s hs ↦
              (mul_pos (mul_pos hD (hηk.2.2.2.2.1 s hs))
                (hκ_pos.trans_le (hext_bd (hT_maps (hfn_B (φ k))) s hs).1)).ne').mono
            fun _ hs ↦ hs.2
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha
          ((isBacteriaIVPSol_iff.mp hsolk).2.2.1.mono fun _ hs ↦ hs.2)
          (fun s hs ↦ ((isBacteriaIVPSol_iff.mp hsolk).2.2.2.2.2 s hs.2.le).hasDerivAt
            (Filter.mem_of_superset (Iio_mem_nhds hs.2) Iio_subset_Iic_self))
          hcontk.intervalIntegrable).symm
      have hlhs_lim : Tendsto (fun k ↦ extFn (T (fn (φ k))) 0 - extFn (T (fn (φ k))) a) atTop
          (𝓝 (extFn g 0 - extFn g a)) := (hg_eval 0 le_rfl).sub (hg_eval a ha)
      have hrhs_lim : Tendsto
          (fun k ↦ ∫ s in a..0, rhs (ηOf (fn (φ k)) (hfn_B (φ k))) (extFn (T (fn (φ k)))) s)
          atTop (𝓝 (∫ s in a..0, rhs (ηOf f hf) (extFn g) s)) := by
        set mη : ℝ := η₀ * Real.exp (sigmaTwo c * a)
        have hmη : 0 < mη := mul_pos hη₀.1 (Real.exp_pos _)
        set M_bd : ℝ := (c + η₀ * (sigmaTwo c + c)) / (D * mη * κ)
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (fun _ ↦ M_bd) ?_ ?_ intervalIntegrable_const ?_
        · refine Eventually.of_forall fun k ↦ ?_
          have hηk := hηOf_spec (fn (φ k)) (hfn_B (φ k))
          have hηk_C2 := (isNutrientODE_iff.mp hηk.1).1
          have hηk'_c := (hηk_C2.derivWithin (uniqueDiffOn_Iic 0)
            (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn
          have hcontk : ContinuousOn (rhs (ηOf (fn (φ k)) (hfn_B (φ k))) (extFn (T (fn (φ k)))))
              (uIcc a 0) := by
            rw [uIcc_of_le ha]
            exact (ContinuousOn.div
              (((continuousOn_const.sub (hext_cont _)).const_mul c |>.sub hηk'_c).sub
                (hηk_C2.continuousOn.const_mul c))
              ((hηk_C2.continuousOn.const_mul D).mul (hext_cont _)) fun s hs ↦
                (mul_pos (mul_pos hD (hηk.2.2.2.2.1 s hs))
                  (hκ_pos.trans_le (hext_bd (hT_maps (hfn_B (φ k))) s hs).1)).ne').mono
              fun _ hs ↦ hs.2
          exact (hcontk.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
        · refine Eventually.of_forall fun k ↦ ae_of_all _ fun s hs ↦ ?_
          rw [uIoc_of_le ha] at hs
          have hbd_k := hT_deriv_bound (fn (φ k)) (hfn_B (φ k)) s hs.2
          obtain ⟨_, _, hsolk, _, _, _, _, _, _⟩ := hT_spec (fn (φ k)) (hfn_B (φ k))
          have hd_eq : derivWithin (extFn (T (fn (φ k)))) (Iic 0) s =
              rhs (ηOf (fn (φ k)) (hfn_B (φ k))) (extFn (T (fn (φ k)))) s :=
            ((isBacteriaIVPSol_iff.mp hsolk).2.2.2.2.2 s hs.2).derivWithin
              (uniqueDiffOn_Iic 0 s hs.2)
          rw [Real.norm_eq_abs, ← hd_eq]
          have hexp_le : Real.exp (sigmaTwo c * a) ≤ Real.exp (sigmaTwo c * s) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.1.le hσ₂_pos.le)
          have h1 : (sigmaTwo c + c) / (D * κ * Real.exp (sigmaTwo c * s)) ≤
              (sigmaTwo c + c) / (D * κ * Real.exp (sigmaTwo c * a)) :=
            div_le_div_of_nonneg_left (add_pos hσ₂_pos hc).le
              (mul_pos (mul_pos hD hκ_pos) (Real.exp_pos _))
              (mul_le_mul_of_nonneg_left hexp_le (mul_pos hD hκ_pos).le)
          have h2 : (sigmaTwo c + c) / (D * κ * Real.exp (sigmaTwo c * a)) ≤ M_bd := by
            dsimp [M_bd, mη]
            have hEq : (sigmaTwo c + c) / (D * κ * Real.exp (sigmaTwo c * a)) =
                (η₀ * (sigmaTwo c + c)) / (D * (η₀ * Real.exp (sigmaTwo c * a)) * κ) := by
              field_simp [hη₀.1.ne', hD.ne', hκ_pos.ne', (Real.exp_pos _).ne']
            rw [hEq]
            exact div_le_div_of_nonneg_right (by linarith)
              (mul_pos (mul_pos hD (mul_pos hη₀.1 (Real.exp_pos _))) hκ_pos).le
          exact hbd_k.trans (h1.trans h2)
        · refine ae_of_all _ fun s hs ↦ ?_
          rw [uIoc_of_le ha] at hs
          dsimp [rhs]
          exact (((tendsto_const_nhds.sub (hg_eval s hs.2)).const_mul c).sub
            (hη'_lim s hs.2) |>.sub ((hη_lim s hs.2).const_mul c)).div
            (((hη_lim s hs.2).const_mul D).mul (hg_eval s hs.2))
            (mul_pos (mul_pos hD ((hηOf_spec f hf).2.2.2.2.1 s hs.2))
              (hκ_pos.trans_le (hg_bd s hs.2).1)).ne'
      exact tendsto_nhds_unique (hlhs_lim.congr fun k ↦ hfk_int k) hrhs_lim
    have hg_sol : IsBacteriaIVPSol D c (ηOf f hf) (extFn g 0) (Iic 0) (extFn g) := by
      rw [isBacteriaIVPSol_iff]
      have hηC2 := (isNutrientODE_iff.mp (hηOf_spec f hf).1).1
      refine ⟨le_rfl, Subset.rfl, hext_cont g, rfl, fun ξ hξ ↦ hκ_pos.trans_le (hg_bd ξ hξ).1,
        fun ξ hξ ↦ ?_⟩
      have hrc := hrhs_cont hηC2
      have hFTC : HasDerivWithinAt (fun x ↦ ∫ s in (0 : ℝ)..x, rhs (ηOf f hf) (extFn g) s)
          (rhs (ηOf f hf) (extFn g) ξ) (Iic 0) ξ := by
        have hI : IntervalIntegrable (rhs (ηOf f hf) (extFn g)) volume 0 ξ :=
          (hrc.mono (by rw [uIcc_of_ge hξ]; exact fun _ ht ↦ ht.2)).intervalIntegrable
        rcases eq_or_lt_of_le hξ with rfl | hlt
        · have hsm : StronglyMeasurableAtFilter (rhs (ηOf f hf) (extFn g)) (𝓝[≤] (0 : ℝ)) volume :=
            hrc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Iic 0
          exact intervalIntegral.integral_hasDerivWithinAt_right hI hsm (hrc 0 le_rfl)
        · have hnhds : Iic (0 : ℝ) ∈ 𝓝 ξ :=
            Filter.mem_of_superset (Iio_mem_nhds hlt) Iio_subset_Iic_self
          have hsm : StronglyMeasurableAtFilter (rhs (ηOf f hf) (extFn g)) (𝓝 ξ) volume := by
            have h1 := (hrc.mono Iio_subset_Iic_self).stronglyMeasurableAtFilter_nhdsWithin
              (μ := volume) measurableSet_Iio ξ
            rwa [nhdsWithin_eq_nhds.mpr (isOpen_Iio.mem_nhds hlt)] at h1
          exact (intervalIntegral.integral_hasDerivAt_right hI hsm
            (hrc.continuousAt hnhds)).hasDerivWithinAt
      have hEq_g : EqOn (fun x ↦ extFn g 0 + ∫ s in (0 : ℝ)..x, rhs (ηOf f hf) (extFn g) s)
          (extFn g) (Iic 0) := fun x hx ↦ by
        dsimp only
        rw [intervalIntegral.integral_symm]
        linarith [hg_int x hx]
      exact (hFTC.const_add (extFn g 0)).congr (fun x hx ↦ (hEq_g hx).symm) (hEq_g hξ).symm
    obtain ⟨_, _, _, _, _, _, _, _, huniq⟩ := hT_spec f hf
    have hg_eq_Tf : g = T f := by
      ext ⟨ξ, hξ⟩
      have h2 := (huniq (extFn g 0) (extFn g) hg_sol hg_bot).2 hξ
      rwa [hext_eq g ξ hξ, hext_eq (T f) ξ hξ] at h2
    rw [hg_eq_Tf] at hg_lim
    have hge : ε ≤ dist (T f) (T f) :=
      ge_of_tendsto (hg_lim.dist tendsto_const_nhds) (Eventually.of_forall fun k ↦ hfn_far (φ k))
    rw [dist_self] at hge; linarith
  -- Apply Schauder's fixed-point theorem!
  obtain ⟨βE, hβE_B, hfix⟩ :=
    TauCeti.schauderFixedPoint_closedConvex_continuousOn hB_closed hB_conv hB_ne hT_cont hT_maps
      hT_compact
  obtain ⟨y₀, hy₀_Ioo, hsol, hbot, hbd, hderiv_neg, hdneg, _, _⟩ := hT_spec βE hβE_B
  rw [hfix] at hsol hbot hbd hderiv_neg hdneg
  have hηs := hηOf_spec βE hβE_B
  have hη_strictMono : StrictMonoOn (ηOf βE hβE_B) (Iic 0) :=
    strictMonoOn_of_deriv_pos (convex_Iic 0) (isNutrientODE_iff.mp hηs.1).1.continuousOn
      (by rw [interior_Iic]; exact hηs.2.2.2.2.2.1)
  have hβ_strictAnti : StrictAntiOn (extFn βE) (Iic 0) :=
    strictAntiOn_of_deriv_neg (convex_Iic 0) (isBacteriaIVPSol_iff.mp hsol).2.2.1
      (by rw [interior_Iic]; exact hderiv_neg)
  have hβ_C1 : ContDiffOn ℝ 1 (extFn βE) (Iic 0) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Iic 0)]
    refine ⟨fun ξ hξ ↦ ((isBacteriaIVPSol_iff.mp hsol).2.2.2.2.2 ξ hξ).differentiableWithinAt, ?_⟩
    have hηC2 := (isNutrientODE_iff.mp hηs.1).1
    have hη'_c :=
      (hηC2.derivWithin (uniqueDiffOn_Iic 0) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn
    have hcont_rhs : ContinuousOn
        (fun ξ ↦ (c * (1 - extFn βE ξ) - derivWithin (ηOf βE hβE_B) (Iic 0) ξ -
          c * ηOf βE hβE_B ξ) / (D * ηOf βE hβE_B ξ * extFn βE ξ)) (Iic 0) :=
      ContinuousOn.div
        (((continuousOn_const.sub (hext_cont βE)).const_mul c |>.sub hη'_c).sub
          (hηC2.continuousOn.const_mul c))
        ((hηC2.continuousOn.const_mul D).mul (hext_cont βE)) fun s hs ↦
        (mul_pos (mul_pos hD (hηs.2.2.2.2.1 s hs)) (hκ_pos.trans (hbd s hs).1)).ne'
    exact hcont_rhs.congr fun ξ hξ ↦
      ((isBacteriaIVPSol_iff.mp hsol).2.2.2.2.2 ξ hξ).derivWithin (uniqueDiffOn_Iic 0 ξ hξ)
  have hsw : IsSemiWavefrontNeg D c (Iic 0) (ηOf βE hβE_B) (extFn βE) := by
    refine semiWavefront_of_first_integral_Iic
      (nonConstantOn_iff.mpr
        ⟨-1, by norm_num, 0, le_rfl, (hη_strictMono (by norm_num) le_rfl (by norm_num)).ne⟩)
      (nonConstantOn_iff.mpr
        ⟨-1, by norm_num, 0, le_rfl, (hβ_strictAnti (by norm_num) le_rfl (by norm_num)).ne'⟩)
      hη_strictMono.monotoneOn hβ_strictAnti.antitoneOn hηs.1 hβ_C1
      (hasLeftBC_iff.mpr ⟨hηs.2.2.1, hbot⟩)
      fun ξ hξ ↦ ?_
    have hmem : Iic (0 : ℝ) ∈ 𝓝 ξ := Filter.mem_of_superset (Iio_mem_nhds hξ) Iio_subset_Iic_self
    have hdβ : deriv (extFn βE) ξ =
        (c * (1 - extFn βE ξ) - derivWithin (ηOf βE hβE_B) (Iic 0) ξ - c * ηOf βE hβE_B ξ) /
          (D * ηOf βE hβE_B ξ * extFn βE ξ) :=
      (((isBacteriaIVPSol_iff.mp hsol).2.2.2.2.2 ξ hξ.le).hasDerivAt hmem).deriv
    have hdη : derivWithin (ηOf βE hβE_B) (Iic 0) ξ = deriv (ηOf βE hβE_B) ξ :=
      (nutrientODE_interior hηs.1 hξ).1
    have hden : D * ηOf βE hβE_B ξ * extFn βE ξ ≠ 0 :=
      (mul_pos (mul_pos hD (hηs.2.2.2.2.1 ξ hξ.le)) (hκ_pos.trans (hbd ξ hξ.le).1)).ne'
    rw [hdβ, hdη, mul_div_cancel₀ _ hden]; ring
  refine ⟨ηOf βE hβE_B, extFn βE, hsw, hηs.2.1, (hbd 0 le_rfl).1, (hbd 0 le_rfl).2,
    fun ξ hξ ↦ ?_, hdneg⟩
  rcases eq_or_lt_of_le hξ with rfl | hlt
  · exact hηs.2.2.2.2.2.2.1
  · rw [(nutrientODE_interior hηs.1 hlt).1]; exact hηs.2.2.2.2.2.1 ξ hlt

/-- Proposition `prop-ex1`: for every wave speed `c > 0`, there exists a semi-wavefront `(η, β)`
on `(-∞, 0]` with `η'(ξ) > 0` and `β'(ξ) < 0` for all `ξ ≤ 0`. -/
theorem exists_semiWavefront_Iic {D c : ℝ} (hD : 0 < D) (hc : 0 < c) :
    ∃ η β : ℝ → ℝ,
      IsSemiWavefrontNeg D c (Iic 0) η β ∧
      0 < β 0 ∧
      (∀ ξ ≤ 0, 0 < derivWithin η (Iic 0) ξ) ∧
      (∀ ξ ≤ 0, derivWithin β (Iic 0) ξ < 0) := by
  have hσ₂ : 0 < sigmaTwo c := sigmaTwo_pos hc
  set η₀ : ℝ := c / (2 * (c + sigmaTwo c))
  have hη₀ : η₀ ∈ Ioo 0 (c / (c + sigmaTwo c)) := by
    refine ⟨div_pos hc (mul_pos two_pos (add_pos hc hσ₂)), ?_⟩
    dsimp [η₀]
    rw [div_lt_div_iff₀ (mul_pos two_pos (add_pos hc hσ₂)) (add_pos hc hσ₂)]
    nlinarith
  obtain ⟨η, β, hsw, _, hκβ, _, hη', hβ'⟩ := exists_semiWavefront_Iic_with_eta0 hD hc hη₀
  have hκ_pos : 0 < kappaThreshold c η₀ := by
    rw [kappaThreshold_def, sub_pos, div_lt_one hc]
    exact (lt_div_iff₀ (add_pos hc hσ₂)).mp hη₀.2
  exact ⟨η, β, hsw, hκ_pos.trans hκβ, hη', hβ'⟩

end SchauderExistence

end Papers.arxiv_2407_10218
