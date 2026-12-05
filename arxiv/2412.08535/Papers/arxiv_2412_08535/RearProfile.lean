module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José A. Carrillo, Tommaso Lorenzi, and
   Fiona R. Macfarlane, "Spatial segregation across travelling fronts in individual-based and
   continuum models for the growth of heterogeneous cell populations", arXiv:2412.08535v2 (source
   dated 2025-04-03), https://arxiv.org/abs/2412.08535v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_08535.PhasePlane

import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spatial Rear Travelling-Wave Profile via Time-of-Flight Inversion

Construction under standard Lean axioms of the phase-plane time-of-flight integral
`rearTimeOfFlight` and the spatial rear pressure profile `rearPressure` on `ℝ`, proving strict
antitonicity on `(-∞, 0]`, global continuity, far-field convergence to `pbar` as `z → -∞`,
classical satisfaction of `-c p' - μ₁ (p p')' = α₁ G(p) p` on `(-∞, 0)`, and left interface
derivative limits at `0`.

## Main declarations

- `rearTimeOfFlight`: integral `∫ u in p₀..q, u / rearFlux α₁ μ₁ pbar G c u`, with
  `hasDerivAt_rearTimeOfFlight`, `strictMonoOn_rearTimeOfFlight`,
  `tendsto_rearTimeOfFlight_pbar`, and `existsUnique_rearTimeOfFlight_eq`.
- `rearPressure`: spatial rear profile on `ℝ`, with `strictAntiOn_rearPressure`,
  `tendsto_rearPressure_atBot`, `continuous_rearPressure`, `hasDerivAt_rearPressure`,
  `hasDerivAt_rearPressure_flux`, `rearPressure_ode`, `tendsto_deriv_rearPressure_left`, and
  `hasDerivWithinAt_rearPressure_Iic_zero_of_shootingDefect_eq_zero`.

## Source correspondence

Corresponds to `ArxivVersion.tex` (`arXiv:2412.08535v2`):
- Section 3 (`\label{sec:section4}`,
  Step 1 of `\label{th:theo1}`).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Real Set Topology
open scoped intervalIntegral

namespace Papers.arxiv_2412_08535

/-! ### 1. Phase-Plane Time-of-Flight Integral `rearTimeOfFlight` -/

/-- Phase-plane time-of-flight integral `∫ u in p₀..q, u / rearFlux α₁ μ₁ pbar G c u`, mapping
pressure values `q ∈ [p₀, pbar)` to the negated spatial coordinate `-z ≥ 0`. -/
noncomputable def rearTimeOfFlight (α₁ μ₁ pbar : ℝ) (G : ℝ → ℝ) (c p₀ q : ℝ) : ℝ :=
  ∫ u in p₀..q, u / rearFlux α₁ μ₁ pbar G c u

/-- Defining equality for `rearTimeOfFlight`. -/
theorem rearTimeOfFlight_def (α₁ μ₁ pbar : ℝ) (G : ℝ → ℝ) (c p₀ q : ℝ) :
    rearTimeOfFlight α₁ μ₁ pbar G c p₀ q = ∫ u in p₀..q, u / rearFlux α₁ μ₁ pbar G c u := by rfl

@[simp, grind =]
theorem rearTimeOfFlight_self (α₁ μ₁ pbar : ℝ) (G : ℝ → ℝ) (c p₀ : ℝ) :
    rearTimeOfFlight α₁ μ₁ pbar G c p₀ p₀ = 0 := by simp [rearTimeOfFlight_def]

section GrowthHelpers

variable {pbar : ℝ} {G : ℝ → ℝ}

private lemma G_strictAntiOn_Ici (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0) : StrictAntiOn G (Ici 0) :=
  strictAntiOn_of_deriv_neg (convex_Ici 0) hG_diff.continuousOn fun p hp ↦ by
    have hp_pos : 0 < p := by simpa [interior_Ici] using hp
    rw [((hG_diff p hp_pos.le).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hp_pos)).deriv]
    exact hG_deriv p hp_pos.le

private lemma G_pos_of_lt_pbar (hpbar : 0 < pbar) (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0) (hG_pbar : G pbar = 0)
    {p : ℝ} (hp0 : 0 ≤ p) (hp_lt : p < pbar) : 0 < G p := by
  rw [← hG_pbar]; exact G_strictAntiOn_Ici hG_diff hG_deriv hp0 hpbar.le hp_lt

end GrowthHelpers

section TimeOfFlightProperties

variable {α₁ μ₁ pbar c : ℝ} {G : ℝ → ℝ} {p₀ : ℝ}

private lemma continuousOn_div_rearFlux (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar)
    (hc : 0 < c) (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0) (hG_pbar : G pbar = 0) :
    ContinuousOn (fun u ↦ u / rearFlux α₁ μ₁ pbar G c u) (Ioo 0 pbar) :=
  continuousOn_id.div
    ((continuousOn_rearFlux hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar).mono Ioo_subset_Ioc_self)
    fun _ hu ↦ (rearFlux_pos hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hu).ne'

private lemma hasDerivAt_rearTimeOfFlight_of_mem_Ioo (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁)
    (hpbar : 0 < pbar) (hc : 0 < c) (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0) (hG_pbar : G pbar = 0)
    (hp₀ : p₀ ∈ Ioo 0 pbar) {q : ℝ} (hq : q ∈ Ioo 0 pbar) :
    HasDerivAt (rearTimeOfFlight α₁ μ₁ pbar G c p₀) (q / rearFlux α₁ μ₁ pbar G c q) q := by
  have hcont := continuousOn_div_rearFlux hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar
  have hint : IntervalIntegrable (fun u ↦ u / rearFlux α₁ μ₁ pbar G c u) volume p₀ q :=
    (hcont.mono (Icc_subset_Ioo (lt_min hp₀.1 hq.1) (max_lt hp₀.2 hq.2))).intervalIntegrable
  exact intervalIntegral.integral_hasDerivAt_right hint
    (hcont.stronglyMeasurableAtFilter isOpen_Ioo q hq)
    ((hcont q hq).continuousAt (Ioo_mem_nhds hq.1 hq.2))

/-- Derivative of `rearTimeOfFlight α₁ μ₁ pbar G c p₀` on `(p₀, pbar)`. -/
theorem hasDerivAt_rearTimeOfFlight (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar) (hc : 0 < c)
    (hG_diff : DifferentiableOn ℝ G (Ici 0)) (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0)
    (hG_pbar : G pbar = 0) (hp₀ : p₀ ∈ Ioo 0 pbar) {q : ℝ} (hq : q ∈ Ioo p₀ pbar) :
    HasDerivAt (rearTimeOfFlight α₁ μ₁ pbar G c p₀) (q / rearFlux α₁ μ₁ pbar G c q) q :=
  hasDerivAt_rearTimeOfFlight_of_mem_Ioo hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀
    ⟨hp₀.1.trans hq.1, hq.2⟩

/-- Right derivative of `rearTimeOfFlight α₁ μ₁ pbar G c p₀` at `p₀`. -/
theorem hasDerivWithinAt_rearTimeOfFlight_right (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar)
    (hc : 0 < c) (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0)
    (hG_pbar : G pbar = 0) (hp₀ : p₀ ∈ Ioo 0 pbar) :
    HasDerivWithinAt (rearTimeOfFlight α₁ μ₁ pbar G c p₀)
      (p₀ / rearFlux α₁ μ₁ pbar G c p₀) (Ici p₀) p₀ :=
  (hasDerivAt_rearTimeOfFlight_of_mem_Ioo hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar
    hp₀ hp₀).hasDerivWithinAt

/-- Continuity of `rearTimeOfFlight α₁ μ₁ pbar G c p₀` on `[p₀, pbar)`. -/
theorem continuousOn_rearTimeOfFlight (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar)
    (hc : 0 < c) (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0)
    (hG_pbar : G pbar = 0) (hp₀ : p₀ ∈ Ioo 0 pbar) :
    ContinuousOn (rearTimeOfFlight α₁ μ₁ pbar G c p₀) (Ico p₀ pbar) := fun _ hq ↦
  (hasDerivAt_rearTimeOfFlight_of_mem_Ioo hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀
    ⟨hp₀.1.trans_le hq.1, hq.2⟩).continuousAt.continuousWithinAt

/-- Strict monotonicity of `rearTimeOfFlight α₁ μ₁ pbar G c p₀` on `[p₀, pbar)`. -/
theorem strictMonoOn_rearTimeOfFlight (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar)
    (hc : 0 < c) (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0)
    (hG_pbar : G pbar = 0) (hp₀ : p₀ ∈ Ioo 0 pbar) :
    StrictMonoOn (rearTimeOfFlight α₁ μ₁ pbar G c p₀) (Ico p₀ pbar) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico p₀ pbar)
    (continuousOn_rearTimeOfFlight hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀) fun q hq ↦ ?_
  have hq_oo : q ∈ Ioo p₀ pbar := by simpa [interior_Ico] using hq
  rw [(hasDerivAt_rearTimeOfFlight hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀ hq_oo).deriv]
  exact div_pos (hp₀.1.trans hq_oo.1)
    (rearFlux_pos hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar ⟨hp₀.1.trans hq_oo.1, hq_oo.2⟩)

/-- Nonnegativity of `rearTimeOfFlight α₁ μ₁ pbar G c p₀` on `[p₀, pbar)`. -/
theorem rearTimeOfFlight_nonneg (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar) (hc : 0 < c)
    (hG_diff : DifferentiableOn ℝ G (Ici 0)) (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0)
    (hG_pbar : G pbar = 0) (hp₀ : p₀ ∈ Ioo 0 pbar) {q : ℝ} (hq : q ∈ Ico p₀ pbar) :
    0 ≤ rearTimeOfFlight α₁ μ₁ pbar G c p₀ q := by
  rcases eq_or_lt_of_le hq.1 with rfl | hlt
  · simp
  · rw [← rearTimeOfFlight_self α₁ μ₁ pbar G c p₀]
    exact (strictMonoOn_rearTimeOfFlight hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀
      ⟨le_rfl, hp₀.2⟩ hq hlt).le

/-- Logarithmic divergence `rearTimeOfFlight α₁ μ₁ pbar G c p₀ q → +∞` as `q → pbar⁻`. -/
theorem tendsto_rearTimeOfFlight_pbar (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar)
    (hc : 0 < c) (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0)
    (hG_pbar : G pbar = 0) (hp₀ : p₀ ∈ Ioo 0 pbar) :
    Tendsto (rearTimeOfFlight α₁ μ₁ pbar G c p₀) (𝓝[<] pbar) atTop := by
  obtain ⟨C₁, hC₁, hlin⟩ := rearFlux_le_linear hα₁ hμ₁ hpbar hG_diff hG_deriv hG_pbar
  have hcoef_pos : 0 < p₀ / √C₁ := div_pos hp₀.1 (sqrt_pos.mpr hC₁)
  have hbound : ∀ q ∈ Ioo p₀ pbar,
      (p₀ / √C₁) * (-Real.log (pbar - q) + Real.log (pbar - p₀)) ≤
        rearTimeOfFlight α₁ μ₁ pbar G c p₀ q := fun q hq ↦ by
    have hcont_inv : ContinuousOn (fun u ↦ (pbar - u)⁻¹) (uIcc p₀ q) :=
      ContinuousOn.inv₀ (f := fun u ↦ pbar - u) (continuousOn_const.sub continuousOn_id)
        fun u hu ↦ sub_ne_zero.mpr (by rw [uIcc_of_le hq.1.le] at hu; linarith [hu.2, hq.2])
    have hlog_int : ∫ u in p₀..q, (pbar - u)⁻¹ = -Real.log (pbar - q) + Real.log (pbar - p₀) := by
      have hd : ∀ u ∈ uIcc p₀ q,
          HasDerivAt (fun t ↦ -Real.log (pbar - t)) ((pbar - u)⁻¹) u := fun u hu ↦ by
        rw [uIcc_of_le hq.1.le] at hu
        have hsub : HasDerivAt (fun t ↦ pbar - t) (-1) u := by
          simpa using (hasDerivAt_id u).const_sub pbar
        convert (hsub.log (show pbar - u ≠ 0 by linarith [hu.2, hq.2])).neg using 1
        rw [neg_div, neg_neg, one_div]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont_inv.intervalIntegrable]; ring
    have hint_rhs : IntervalIntegrable (fun u ↦ u / rearFlux α₁ μ₁ pbar G c u) volume p₀ q :=
      ((continuousOn_div_rearFlux hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar).mono
        (by rw [uIcc_of_le hq.1.le]; exact Icc_subset_Ioo hp₀.1 hq.2)).intervalIntegrable
    calc (p₀ / √C₁) * (-Real.log (pbar - q) + Real.log (pbar - p₀))
        = ∫ u in p₀..q, (p₀ / √C₁) * (pbar - u)⁻¹ := by
          rw [← hlog_int, intervalIntegral.integral_const_mul]
      _ ≤ ∫ u in p₀..q, u / rearFlux α₁ μ₁ pbar G c u := by
          refine intervalIntegral.integral_mono_on hq.1.le
            (hcont_inv.const_mul _).intervalIntegrable hint_rhs fun u hu ↦ ?_
          have hu_oo : u ∈ Ioo 0 pbar := ⟨hp₀.1.trans_le hu.1, hu.2.trans_lt hq.2⟩
          have hrf_pos := rearFlux_pos hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hu_oo
          calc (p₀ / √C₁) * (pbar - u)⁻¹
              = p₀ / (√C₁ * (pbar - u)) := by rw [← div_eq_mul_inv, div_div]
            _ ≤ p₀ / rearFlux α₁ μ₁ pbar G c u :=
                div_le_div_of_nonneg_left hp₀.1.le hrf_pos (hlin c hc u ⟨hu_oo.1, hu_oo.2.le⟩)
            _ ≤ u / rearFlux α₁ μ₁ pbar G c u := div_le_div_of_nonneg_right hu.1 hrf_pos.le
  have hsub_tendsto : Tendsto (fun q ↦ pbar - q) (𝓝[<] pbar) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (tendsto_const_nhds (x := pbar)).sub
            (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Iio pbar) (a := pbar))),
       eventually_of_mem self_mem_nhdsWithin fun _ hq ↦ sub_pos.mpr hq⟩
  have hneg_log : Tendsto (fun q ↦ -Real.log (pbar - q)) (𝓝[<] pbar) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hsub_tendsto)
  exact tendsto_atTop_mono' _ (eventually_of_mem (Ioo_mem_nhdsLT hp₀.2) hbound)
    (Tendsto.const_mul_atTop hcoef_pos (tendsto_atTop_add_const_right _ _ hneg_log))

/-- Unique inversion of `rearTimeOfFlight α₁ μ₁ pbar G c p₀` on `[p₀, pbar)` for every `s ≥ 0`. -/
theorem existsUnique_rearTimeOfFlight_eq (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar)
    (hc : 0 < c) (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0)
    (hG_pbar : G pbar = 0) (hp₀ : p₀ ∈ Ioo 0 pbar) {s : ℝ} (hs : 0 ≤ s) :
    ∃! q, q ∈ Ico p₀ pbar ∧ rearTimeOfFlight α₁ μ₁ pbar G c p₀ q = s := by
  have hmono := strictMonoOn_rearTimeOfFlight hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀
  have hcont := continuousOn_rearTimeOfFlight hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀
  have htend := tendsto_rearTimeOfFlight_pbar hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀
  obtain ⟨a, ha_lt, ha_sub⟩ :=
    mem_nhdsLT_iff_exists_Ioo_subset.mp (htend.eventually (eventually_gt_atTop s))
  let b : ℝ := (max p₀ a + pbar) / 2
  have hb_oo : b ∈ Ioo p₀ pbar :=
    ⟨by dsimp [b]; linarith [le_max_left p₀ a, max_lt hp₀.2 ha_lt],
     by dsimp [b]; linarith [max_lt hp₀.2 ha_lt]⟩
  have hb_gt : s < rearTimeOfFlight α₁ μ₁ pbar G c p₀ b :=
    ha_sub ⟨by dsimp [b]; linarith [le_max_right p₀ a, max_lt hp₀.2 ha_lt], hb_oo.2⟩
  obtain ⟨q, hq_Icc, hq_eq⟩ := intermediate_value_Icc hb_oo.1.le
    (hcont.mono (Icc_subset_Ico_right hb_oo.2)) ⟨by simpa using hs, hb_gt.le⟩
  refine ⟨q, ⟨⟨hq_Icc.1, hq_Icc.2.trans_lt hb_oo.2⟩, hq_eq⟩, fun q' ⟨hq'_mem, hq'_eq⟩ ↦ ?_⟩
  exact hmono.injOn hq'_mem ⟨hq_Icc.1, hq_Icc.2.trans_lt hb_oo.2⟩ (hq'_eq.trans hq_eq.symm)

end TimeOfFlightProperties

/-! ### 2. Spatial Rear Pressure Profile `rearPressure` -/

/-- Spatial rear pressure profile on `ℝ`: for `z < 0`, selects the unique `q ∈ [p₀, pbar)` solving
`rearTimeOfFlight α₁ μ₁ pbar G c p₀ q = -z` when it exists, and takes the constant value `p₀`
otherwise (in particular for all `z ≥ 0`). -/
noncomputable def rearPressure (α₁ μ₁ pbar : ℝ) (G : ℝ → ℝ) (c p₀ z : ℝ) : ℝ :=
  @dite _ (z < 0 ∧ ∃ q : ℝ, q ∈ Ico p₀ pbar ∧ rearTimeOfFlight α₁ μ₁ pbar G c p₀ q = -z)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h.2) (fun _ ↦ p₀)

/-- Defining equality for `rearPressure`. -/
theorem rearPressure_def (α₁ μ₁ pbar : ℝ) (G : ℝ → ℝ) (c p₀ z : ℝ) :
    rearPressure α₁ μ₁ pbar G c p₀ z =
      @dite _ (z < 0 ∧ ∃ q : ℝ, q ∈ Ico p₀ pbar ∧ rearTimeOfFlight α₁ μ₁ pbar G c p₀ q = -z)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h.2) (fun _ ↦ p₀) := by rfl

/-- On `[0, ∞)`, `rearPressure α₁ μ₁ pbar G c p₀` takes the constant value `p₀` unconditionally. -/
theorem rearPressure_of_nonneg {α₁ μ₁ pbar : ℝ} {G : ℝ → ℝ} {c p₀ z : ℝ} (hz : 0 ≤ z) :
    rearPressure α₁ μ₁ pbar G c p₀ z = p₀ := by
  rw [rearPressure_def, dite_eq_right fun h ↦ not_lt_of_ge hz h.1]

@[simp, grind =]
theorem rearPressure_zero (α₁ μ₁ pbar : ℝ) (G : ℝ → ℝ) (c p₀ : ℝ) :
    rearPressure α₁ μ₁ pbar G c p₀ 0 = p₀ := rearPressure_of_nonneg le_rfl

section RearPressureProperties

variable {α₁ μ₁ pbar c : ℝ} {G : ℝ → ℝ} {p₀ : ℝ}

/-- For `z ≤ 0`, `rearPressure α₁ μ₁ pbar G c p₀ z` lies in `[p₀, pbar)`. -/
theorem rearPressure_mem_Ico (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar) (hc : 0 < c)
    (hG_diff : DifferentiableOn ℝ G (Ici 0)) (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0)
    (hG_pbar : G pbar = 0) (hp₀ : p₀ ∈ Ioo 0 pbar) {z : ℝ} (hz : z ≤ 0) :
    rearPressure α₁ μ₁ pbar G c p₀ z ∈ Ico p₀ pbar := by
  rcases eq_or_lt_of_le hz with rfl | hlt
  · simp [hp₀.2]
  · obtain ⟨q, hq, _⟩ := existsUnique_rearTimeOfFlight_eq hα₁ hμ₁ hpbar hc hG_diff hG_deriv
      hG_pbar hp₀ (neg_nonneg.mpr hlt.le)
    have hex : z < 0 ∧ ∃ q, q ∈ Ico p₀ pbar ∧ rearTimeOfFlight α₁ μ₁ pbar G c p₀ q = -z :=
      ⟨hlt, q, hq⟩
    rw [rearPressure_def, dite_eq_left hex]; exact (Classical.choose_spec hex.2).1

/-- Inversion identity `rearTimeOfFlight ... (rearPressure ... z) = -z` for all `z ≤ 0`. -/
theorem rearTimeOfFlight_rearPressure (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar)
    (hc : 0 < c) (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0)
    (hG_pbar : G pbar = 0) (hp₀ : p₀ ∈ Ioo 0 pbar) {z : ℝ} (hz : z ≤ 0) :
    rearTimeOfFlight α₁ μ₁ pbar G c p₀ (rearPressure α₁ μ₁ pbar G c p₀ z) = -z := by
  rcases eq_or_lt_of_le hz with rfl | hlt
  · simp
  · obtain ⟨q, hq, _⟩ := existsUnique_rearTimeOfFlight_eq hα₁ hμ₁ hpbar hc hG_diff hG_deriv
      hG_pbar hp₀ (neg_nonneg.mpr hlt.le)
    have hex : z < 0 ∧ ∃ q, q ∈ Ico p₀ pbar ∧ rearTimeOfFlight α₁ μ₁ pbar G c p₀ q = -z :=
      ⟨hlt, q, hq⟩
    rw [rearPressure_def, dite_eq_left hex]; exact (Classical.choose_spec hex.2).2

/-- For `z < 0`, `rearPressure α₁ μ₁ pbar G c p₀ z` lies strictly in `(p₀, pbar)`. -/
theorem rearPressure_mem_Ioo (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar) (hc : 0 < c)
    (hG_diff : DifferentiableOn ℝ G (Ici 0)) (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0)
    (hG_pbar : G pbar = 0) (hp₀ : p₀ ∈ Ioo 0 pbar) {z : ℝ} (hz : z < 0) :
    rearPressure α₁ μ₁ pbar G c p₀ z ∈ Ioo p₀ pbar := by
  have hmem := rearPressure_mem_Ico hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀ hz.le
  refine ⟨lt_of_le_of_ne hmem.1 fun heq ↦ ?_, hmem.2⟩
  have htof := rearTimeOfFlight_rearPressure hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀ hz.le
  rw [← heq, rearTimeOfFlight_self] at htof; linarith

/-- Strict antitonicity of `rearPressure α₁ μ₁ pbar G c p₀` on `(-∞, 0]`. -/
theorem strictAntiOn_rearPressure (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar) (hc : 0 < c)
    (hG_diff : DifferentiableOn ℝ G (Ici 0)) (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0)
    (hG_pbar : G pbar = 0) (hp₀ : p₀ ∈ Ioo 0 pbar) :
    StrictAntiOn (rearPressure α₁ μ₁ pbar G c p₀) (Iic 0) := fun _ hz₁ _ hz₂ hlt ↦ by
  by_contra hnot; push Not at hnot
  have hmono := (strictMonoOn_rearTimeOfFlight hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar
    hp₀).monotoneOn
    (rearPressure_mem_Ico hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀ hz₁)
    (rearPressure_mem_Ico hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀ hz₂) hnot
  rw [rearTimeOfFlight_rearPressure hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀ hz₁,
    rearTimeOfFlight_rearPressure hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀ hz₂] at hmono
  linarith

/-- Far-field asymptotic limit `rearPressure α₁ μ₁ pbar G c p₀ z → pbar` as `z → -∞`. -/
theorem tendsto_rearPressure_atBot (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar) (hc : 0 < c)
    (hG_diff : DifferentiableOn ℝ G (Ici 0)) (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0)
    (hG_pbar : G pbar = 0) (hp₀ : p₀ ∈ Ioo 0 pbar) :
    Tendsto (rearPressure α₁ μ₁ pbar G c p₀) atBot (𝓝 pbar) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · let q : ℝ := max p₀ a
    have hq : q ∈ Ico p₀ pbar := ⟨le_max_left _ _, max_lt hp₀.2 ha⟩
    let M : ℝ := rearTimeOfFlight α₁ μ₁ pbar G c p₀ q
    have hM_nn := rearTimeOfFlight_nonneg hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀ hq
    filter_upwards [eventually_lt_atBot (-M)] with z hz
    have hz_le : z ≤ 0 := by linarith
    have hpz := rearPressure_mem_Ico hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀ hz_le
    have htof := rearTimeOfFlight_rearPressure hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀ hz_le
    refine (le_max_right p₀ a).trans_lt (lt_of_not_ge fun hle ↦ ?_)
    have hm := (strictMonoOn_rearTimeOfFlight hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar
      hp₀).monotoneOn hpz hq hle
    linarith
  · filter_upwards [eventually_le_atBot (0 : ℝ)] with z hz
    exact (rearPressure_mem_Ico hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀ hz).2.trans hb

/-- Global continuity of `rearPressure α₁ μ₁ pbar G c p₀` on `ℝ`. -/
theorem continuous_rearPressure (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar) (hc : 0 < c)
    (hG_diff : DifferentiableOn ℝ G (Ici 0)) (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0)
    (hG_pbar : G pbar = 0) (hp₀ : p₀ ∈ Ioo 0 pbar) :
    Continuous (rearPressure α₁ μ₁ pbar G c p₀) := by
  let p := rearPressure α₁ μ₁ pbar G c p₀
  let T := rearTimeOfFlight α₁ μ₁ pbar G c p₀
  have hmono_T := strictMonoOn_rearTimeOfFlight hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀
  have hcont_Iic : ContinuousOn p (Iic 0) := fun z₀ hz₀ ↦ by
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · by_cases hap₀ : a < p₀
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact hap₀.trans_le
          (rearPressure_mem_Ico hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀ hz).1
      · push Not at hap₀
        have hpz₀ := rearPressure_mem_Ico hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀ hz₀
        have ha_mem : a ∈ Ico p₀ pbar := ⟨hap₀, ha.trans hpz₀.2⟩
        have hTa_lt : T a < -z₀ := by
          rw [← rearTimeOfFlight_rearPressure hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀ hz₀]
          exact hmono_T ha_mem hpz₀ ha
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds (show z₀ < -T a by linarith))] with z hz_le hz_lt
        rw [mem_Iio] at hz_lt
        have hpz := rearPressure_mem_Ico hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀ hz_le
        have htof : T (p z) = -z :=
          rearTimeOfFlight_rearPressure hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀ hz_le
        exact lt_of_not_ge fun hle ↦ by linarith [hmono_T.monotoneOn hpz ha_mem hle]
    · have hpz₀ := rearPressure_mem_Ico hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀ hz₀
      let q : ℝ := min b ((p z₀ + pbar) / 2)
      have hq_gt : p z₀ < q := lt_min hb (by linarith [hpz₀.2])
      have hq_mem : q ∈ Ico p₀ pbar :=
        ⟨hpz₀.1.trans hq_gt.le, (min_le_right _ _).trans_lt (by linarith [hpz₀.2])⟩
      have hTq_gt : -z₀ < T q := by
        rw [← rearTimeOfFlight_rearPressure hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀ hz₀]
        exact hmono_T hpz₀ hq_mem hq_gt
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioi_mem_nhds (show -T q < z₀ by linarith))] with z hz_le hz_gt
      rw [mem_Ioi] at hz_gt
      have hpz := rearPressure_mem_Ico hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀ hz_le
      have htof : T (p z) = -z :=
        rearTimeOfFlight_rearPressure hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀ hz_le
      have hpz_lt_q : p z < q := lt_of_not_ge fun hge ↦ by
        linarith [hmono_T.monotoneOn hq_mem hpz hge]
      exact hpz_lt_q.trans_le (min_le_left _ _)
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact (hcont_Iic x hx.le).continuousAt (Iic_mem_nhds hx)
  · rw [ContinuousAt, tendsto_def]; intro s hs
    filter_upwards [mem_nhdsWithin_iff_eventually.mp (hcont_Iic 0 le_rfl hs)] with z hz
    rcases le_or_gt z 0 with hle | hgt
    · exact hz hle
    · change rearPressure α₁ μ₁ pbar G c p₀ z ∈ s
      rw [rearPressure_of_nonneg hgt.le, ← rearPressure_zero α₁ μ₁ pbar G c p₀]
      exact mem_of_mem_nhds hs
  · exact continuousAt_const.congr (eventually_of_mem (Ioi_mem_nhds hx) fun z hz ↦
      (rearPressure_of_nonneg hz.le).symm)

/-- Interior derivative of `rearPressure` on `(-∞, 0)`: `p'(z) = -rearFlux c (p(z)) / p(z)`. -/
theorem hasDerivAt_rearPressure (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar) (hc : 0 < c)
    (hG_diff : DifferentiableOn ℝ G (Ici 0)) (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0)
    (hG_pbar : G pbar = 0) (hp₀ : p₀ ∈ Ioo 0 pbar) {z : ℝ} (hz : z < 0) :
    HasDerivAt (rearPressure α₁ μ₁ pbar G c p₀)
      (-rearFlux α₁ μ₁ pbar G c (rearPressure α₁ μ₁ pbar G c p₀ z) /
        rearPressure α₁ μ₁ pbar G c p₀ z) z := by
  let p := rearPressure α₁ μ₁ pbar G c p₀
  let F := fun q ↦ -rearTimeOfFlight α₁ μ₁ pbar G c p₀ q
  have hpz := rearPressure_mem_Ioo hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀ hz
  have hpz_pos : 0 < p z := hp₀.1.trans hpz.1
  have hrf_pos := rearFlux_pos hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar ⟨hpz_pos, hpz.2⟩
  have hF_deriv := (hasDerivAt_rearTimeOfFlight hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar
    hp₀ hpz).neg
  have hne : -(p z / rearFlux α₁ μ₁ pbar G c (p z)) ≠ 0 :=
    neg_ne_zero.mpr (div_pos hpz_pos hrf_pos).ne'
  have hcat : ContinuousAt p z :=
    (continuous_rearPressure hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀).continuousAt
  have hinv : ∀ᶠ y in 𝓝 z, F (p y) = y := by
    filter_upwards [Iio_mem_nhds hz] with y hy
    dsimp [F, p]
    rw [rearTimeOfFlight_rearPressure hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀ hy.le, neg_neg]
  convert HasDerivAt.of_local_left_inverse hcat hF_deriv hne hinv using 1
  rw [inv_neg, inv_div, neg_div]

/-- Derivative of the nonlinear diffusive flux `y ↦ p y * deriv p y` on `(-∞, 0)`. -/
theorem hasDerivAt_rearPressure_flux (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar)
    (hc : 0 < c) (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0)
    (hG_pbar : G pbar = 0) (hp₀ : p₀ ∈ Ioo 0 pbar) {z : ℝ} (hz : z < 0) :
    let p := rearPressure α₁ μ₁ pbar G c p₀
    HasDerivAt (fun y ↦ p y * deriv p y)
      (-(c / μ₁) * deriv p z - (α₁ / μ₁) * G (p z) * p z) z := by
  intro p
  have hpz_oo := rearPressure_mem_Ioo hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀ hz
  have hpz_0 : p z ∈ Ioo 0 pbar := ⟨hp₀.1.trans hpz_oo.1, hpz_oo.2⟩
  have hrf_pos := rearFlux_pos hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hpz_0
  have hdp_z := hasDerivAt_rearPressure hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀ hz
  have hrf_d := hasDerivAt_rearFlux hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hpz_0
  have hcomp : HasDerivAt (fun y ↦ -rearFlux α₁ μ₁ pbar G c (p y))
      (-((c / μ₁ - (α₁ / μ₁) * (p z) ^ 2 * G (p z) / rearFlux α₁ μ₁ pbar G c (p z)) *
        deriv p z)) z := (hrf_d.comp z hdp_z.differentiableAt.hasDerivAt).neg
  have hev : (fun y ↦ -rearFlux α₁ μ₁ pbar G c (p y)) =ᶠ[𝓝 z] fun y ↦ p y * deriv p y := by
    filter_upwards [Iio_mem_nhds hz] with y hy
    have hpy_pos : 0 < p y := hp₀.1.trans
      (rearPressure_mem_Ioo hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀ hy).1
    change -rearFlux α₁ μ₁ pbar G c (p y) = p y * deriv p y
    rw [(hasDerivAt_rearPressure hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀ hy).deriv,
      mul_div_cancel₀ _ hpy_pos.ne']
  refine (hcomp.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hpz_ne : p z ≠ 0 := hpz_0.1.ne'
  have hrf_ne : rearFlux α₁ μ₁ pbar G c (p z) ≠ 0 := hrf_pos.ne'
  calc -((c / μ₁ - (α₁ / μ₁) * p z ^ 2 * G (p z) / rearFlux α₁ μ₁ pbar G c (p z)) * deriv p z)
      = -(c / μ₁) * deriv p z +
          ((α₁ / μ₁) * p z ^ 2 * G (p z) / rearFlux α₁ μ₁ pbar G c (p z)) *
            (-rearFlux α₁ μ₁ pbar G c (p z) / p z) := by
          conv_lhs => rw [sub_mul, neg_sub]
          rw [hdp_z.deriv]; ring
    _ = -(c / μ₁) * deriv p z - (α₁ / μ₁) * G (p z) * p z := by field_simp; ring

/-- `rearPressure` solves the rear travelling-wave ODE `-c p' - μ₁ (p p')' = α₁ G(p) p`
on `(-∞, 0)`. -/
theorem rearPressure_ode (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar) (hc : 0 < c)
    (hG_diff : DifferentiableOn ℝ G (Ici 0)) (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0)
    (hG_pbar : G pbar = 0) (hp₀ : p₀ ∈ Ioo 0 pbar) {z : ℝ} (hz : z < 0) :
    let p := rearPressure α₁ μ₁ pbar G c p₀
    DifferentiableAt ℝ p z ∧
      DifferentiableAt ℝ (fun y ↦ p y * deriv p y) z ∧
      -c * deriv p z - μ₁ * deriv (fun y ↦ p y * deriv p y) z = α₁ * G (p z) * p z := by
  intro p
  have hdp := hasDerivAt_rearPressure hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀ hz
  have hdflux := hasDerivAt_rearPressure_flux hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀ hz
  refine ⟨hdp.differentiableAt, hdflux.differentiableAt, ?_⟩
  rw [hdflux.deriv]; have hμ_ne : μ₁ ≠ 0 := hμ₁.ne'; field_simp; ring

/-- Left derivative limit `deriv (rearPressure ... p₀) z → -rearFlux c p₀ / p₀` as `z → 0⁻`. -/
theorem tendsto_deriv_rearPressure_left (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar)
    (hc : 0 < c) (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0)
    (hG_pbar : G pbar = 0) (hp₀ : p₀ ∈ Ioo 0 pbar) :
    Tendsto (deriv (rearPressure α₁ μ₁ pbar G c p₀)) (𝓝[<] 0)
      (𝓝 (-rearFlux α₁ μ₁ pbar G c p₀ / p₀)) := by
  let p := rearPressure α₁ μ₁ pbar G c p₀
  have hp_tend : Tendsto p (𝓝[<] 0) (𝓝[Ioc 0 pbar] p₀) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_of_mem self_mem_nhdsWithin fun z hz ↦ ?_⟩
    · have hc0 := (continuous_rearPressure hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar
        hp₀).continuousAt (x := 0)
      rw [ContinuousAt, rearPressure_zero] at hc0
      exact hc0.mono_left nhdsWithin_le_nhds
    · have hm := rearPressure_mem_Ioo hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀ hz
      exact ⟨hp₀.1.trans hm.1, hm.2.le⟩
  have hrf_tend := ((continuousOn_rearFlux hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar) p₀
    ⟨hp₀.1, hp₀.2.le⟩).tendsto.comp hp_tend
  refine (hrf_tend.neg.div (hp_tend.mono_right nhdsWithin_le_nhds) hp₀.1.ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (hasDerivAt_rearPressure hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀ hz).deriv.symm

/-- Left derivative of `rearPressure` on `(-∞, 0]` at `0`. -/
theorem hasDerivWithinAt_rearPressure_Iic_zero (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar)
    (hc : 0 < c) (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0)
    (hG_pbar : G pbar = 0) (hp₀ : p₀ ∈ Ioo 0 pbar) :
    HasDerivWithinAt (rearPressure α₁ μ₁ pbar G c p₀)
      (-rearFlux α₁ μ₁ pbar G c p₀ / p₀) (Iic 0) 0 :=
  hasDerivWithinAt_Iic_of_tendsto_deriv
    (fun _ hy ↦ (hasDerivAt_rearPressure hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar
      hp₀ hy).differentiableAt.differentiableWithinAt)
    (continuous_rearPressure hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar
      hp₀).continuousAt.continuousWithinAt
    self_mem_nhdsWithin
    (tendsto_deriv_rearPressure_left hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀)

/-- When `shootingDefect α₁ μ₁ pbar G c p₀ = 0`, `deriv (rearPressure ... p₀) z → -c / μ₁`
as `z → 0⁻`. -/
theorem tendsto_deriv_rearPressure_left_of_shootingDefect_eq_zero (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁)
    (hpbar : 0 < pbar) (hc : 0 < c) (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0) (hG_pbar : G pbar = 0)
    (hp₀ : p₀ ∈ Ioo 0 pbar) (hdef : shootingDefect α₁ μ₁ pbar G c p₀ = 0) :
    Tendsto (deriv (rearPressure α₁ μ₁ pbar G c p₀)) (𝓝[<] 0) (𝓝 (-c / μ₁)) := by
  rw [shootingDefect_def] at hdef
  have hval : -rearFlux α₁ μ₁ pbar G c p₀ / p₀ = -c / μ₁ := by
    rw [show rearFlux α₁ μ₁ pbar G c p₀ = (c / μ₁) * p₀ by linarith]
    have hp0_ne : p₀ ≠ 0 := hp₀.1.ne'; field_simp
  rw [← hval]; exact tendsto_deriv_rearPressure_left hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀

/-- When `shootingDefect α₁ μ₁ pbar G c p₀ = 0`, `rearPressure` has left derivative `-c / μ₁`
on `(-∞, 0]` at `0`. -/
theorem hasDerivWithinAt_rearPressure_Iic_zero_of_shootingDefect_eq_zero (hα₁ : 0 < α₁)
    (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar) (hc : 0 < c) (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0) (hG_pbar : G pbar = 0)
    (hp₀ : p₀ ∈ Ioo 0 pbar) (hdef : shootingDefect α₁ μ₁ pbar G c p₀ = 0) :
    HasDerivWithinAt (rearPressure α₁ μ₁ pbar G c p₀) (-c / μ₁) (Iic 0) 0 := by
  rw [shootingDefect_def] at hdef
  have hval : -rearFlux α₁ μ₁ pbar G c p₀ / p₀ = -c / μ₁ := by
    rw [show rearFlux α₁ μ₁ pbar G c p₀ = (c / μ₁) * p₀ by linarith]
    have hp0_ne : p₀ ≠ 0 := hp₀.1.ne'; field_simp
  rw [← hval]
  exact hasDerivWithinAt_rearPressure_Iic_zero hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀

end RearPressureProperties

end Papers.arxiv_2412_08535
