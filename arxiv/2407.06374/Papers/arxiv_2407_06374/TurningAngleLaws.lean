module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Balcerek, Adrian Pacheco-Pozo,
   Agnieszka Wyłomanska, Krzysztof Burnecki, Diego Krapf, "Two-dimensional Brownian motion with
   dependent components: turning angle analysis", arXiv:2407.06374 (v1),
   https://arxiv.org/abs/2407.06374, DOI: https://doi.org/10.1063/5.0227369. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06374.TurningAngles

import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Probability.Density

/-!
# Probabilistic Laws of Turning Angles for Correlated Two-Dimensional Brownian Motion

Formalizes the distributional results of Section 3.2 (`\label{ssec:turning_angles}`, equations
(14)–(18)) of Balcerek, Pacheco-Pozo, Wyłomanska, Burnecki, and Krapf (`arXiv:2407.06374v1`) under
standard Lean axioms:
1. **Pre-modulo difference law (`diffDensity`, eqs. (15)–(16))**: if `A₁, A₂` are independent with
   polar-angle law `polarAnglePDF D₁ D₂ ρ`, then `-A₁` has law `negPolarAnglePDF D₁ D₂ ρ` and
   `A₂ - A₁` has convolution law `diffDensity D₁ D₂ ρ`; in particular,
   `α_{t+1}^Δ - α_t^Δ` has law `diffDensity D₁ D₂ ρ` (`hasLaw_unitIncrementPolarAngle_sub`),
   establishing normalization of `diffDensity` on `(-2π, 2π)`.
2. **Folded turning-angle laws (`turningAnglePDF`, eqs. (14) and (17))**: pushing the difference
   law forward through `modPi` yields `hasLaw_modTurningAngle` for
   `ϕ̂_t ≡ α_{t+1}^Δ - α_t^Δ (mod π)`, while pushing forward through the piecewise folding map
   (`eq:angle_diff`) and using evenness of `diffDensity` yields `hasLaw_unitTurningAngle` for the
   true geometric turning angle `ϕ_t`. Consequently, `ϕ_t` and `ϕ̂_t` are identically distributed
   (`map_unitTurningAngle_eq_modTurningAngle`), admit Lebesgue density `turningAnglePDF`
   (`hasPDF_unitTurningAngle`, `pdf_unitTurningAngle_eq`), and normalize to `1` on `(0, π)`
   (`integral_turningAnglePDF_eq_one`).
3. **Isotropic uniformity, stationarity, and frame rotation invariance (eq. (18))**: for
   `D₁ = D₂ = D > 0` and `ρ = 0`, `unitTurningAngle` is uniformly distributed on `(0, π)`
   (`hasLaw_unitTurningAngle_isotropic`); in general, its distribution is stationary in `t`
   (`map_unitTurningAngle_eq`) and invariant under arbitrary planar frame rotations `planarRot ϑ`
   (`hasLaw_unitTurningAngle_planarRot`).

## Main declarations
- `hasLaw_neg_polarAngle`, `conv_polarAnglePDF_negPolarAnglePDF`, `hasLaw_sub_of_hasLaw_polarAngle`
- `hasLaw_incrementPolarAngle_sub`, `hasLaw_unitIncrementPolarAngle_sub`,
  `hasPDF_unitIncrementPolarAngle_sub`, `pdf_unitIncrementPolarAngle_sub_eq`
- `lintegral_diffDensity_eq_one`, `integrable_diffDensity`, `integral_diffDensity_eq_one`,
  `setIntegral_diffDensity_Ioo_eq_one`
- `map_modPi_withDensity_diffDensity`, `hasLaw_modTurningAngle`, `hasLaw_unitTurningAngle`,
  `map_unitTurningAngle_eq_modTurningAngle`
- `hasPDF_unitTurningAngle`, `pdf_unitTurningAngle_eq`, `hasPDF_modTurningAngle`,
  `pdf_modTurningAngle_eq`
- `turningAnglePDF_nonneg`, `lintegral_turningAnglePDF_eq_one`, `integrable_turningAnglePDF`,
  `integral_turningAnglePDF_eq_one`, `setIntegral_turningAngleExplicit_Ioo_eq_one`
- `hasLaw_unitTurningAngle_isotropic`, `hasLaw_modTurningAngle_isotropic`,
  `map_unitTurningAngle_eq`, `hasLaw_unitTurningAngle_planarRot`,
  `map_unitTurningAngle_planarRot`

## Source correspondence
Corresponds to `_2025-01-29_article_revised_nored.tex`,
Section 3.2 (`\label{ssec:turning_angles}`, eqs. (14)–(18), lines 298–390) and Section 5
(line 504).

## Formalization Notes
None (uses the corrected convolution `diffDensity` from `TurningAngles.lean`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2407_06374

/-! ### 1. Pre-Modulo Polar-Angle Difference Law (`diffDensity`, eqs. (15)–(16)) -/

section DifferenceLaw

private lemma isProbabilityMeasure_withDensity_polarAnglePDF {D₁ D₂ ρ : ℝ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    IsProbabilityMeasure
      (volume.withDensity (fun θ ↦ ENNReal.ofReal (polarAnglePDF D₁ D₂ ρ θ))) :=
  ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      lintegral_polarAnglePDF_eq_one hD₁ hD₂ hρ]⟩

private lemma conv_withDensity_measurable_eq {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (ν : Measure ℝ) [SFinite ν] :
    (volume.withDensity f) ∗ ν = volume.withDensity fun z ↦ ∫⁻ y, f (z - y) ∂ν := by
  ext s hs
  rw [Measure.conv, Measure.map_apply (by fun_prop) hs,
    Measure.prod_apply_symm (measurable_add hs), withDensity_apply _ hs]
  have hslice : ∀ y : ℝ,
      (volume.withDensity f) ((fun x ↦ (x, y)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s)) =
        ∫⁻ z in s, f (z - y) ∂volume := by
    intro y
    have hpre : ((fun x : ℝ ↦ (x, y)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s)) =
        (· + y) ⁻¹' s := rfl
    rw [hpre, withDensity_apply _ (hs.preimage (measurable_add_const y)),
      ← lintegral_indicator (hs.preimage (measurable_add_const y))]
    have hind : ((· + y) ⁻¹' s).indicator f =
        fun x ↦ s.indicator (fun z ↦ f (z - y)) (x + y) := by
      ext x
      by_cases hx : x + y ∈ s <;> simp [Set.indicator, hx]
    rw [hind, lintegral_add_right_eq_self (fun z ↦ s.indicator (fun w ↦ f (w - y)) z) y,
      lintegral_indicator hs]
  simp_rw [hslice]
  have hmeas : Measurable (Function.uncurry fun (y : ℝ) (z : ℝ) ↦ f (z - y)) :=
    hf.comp (measurable_snd.sub measurable_fst)
  exact lintegral_lintegral_swap hmeas.aemeasurable

private lemma map_neg_withDensity_ofReal {f : ℝ → ℝ} (hf : Measurable f) :
    (volume.withDensity (fun θ ↦ ENNReal.ofReal (f θ))).map (fun x : ℝ ↦ -x) =
      volume.withDensity (fun θ ↦ ENNReal.ofReal (f (-θ))) := by
  have hmeas : Measurable fun θ ↦ ENNReal.ofReal (f θ) := ENNReal.measurable_ofReal.comp hf
  have hmeas_neg : Measurable fun θ ↦ ENNReal.ofReal (f (-θ)) := hmeas.comp measurable_neg
  ext s hs
  rw [Measure.map_apply measurable_neg hs, withDensity_apply _ (hs.preimage measurable_neg),
    withDensity_apply _ hs, ← lintegral_indicator (hs.preimage measurable_neg),
    ← lintegral_indicator hs]
  have hind : ((fun x : ℝ ↦ -x) ⁻¹' s).indicator (fun θ ↦ ENNReal.ofReal (f θ)) =
      fun x ↦ s.indicator (fun θ ↦ ENNReal.ofReal (f (-θ))) (-x) := by
    ext x
    by_cases hx : -x ∈ s <;> simp [hx]
  rw [hind]
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp
    (hmeas_neg.indicator hs)

private lemma isProbabilityMeasure_withDensity_negPolarAnglePDF {D₁ D₂ ρ : ℝ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    IsProbabilityMeasure
      (volume.withDensity (fun θ ↦ ENNReal.ofReal (negPolarAnglePDF D₁ D₂ ρ θ))) := by
  have : IsProbabilityMeasure
      (volume.withDensity (fun θ ↦ ENNReal.ofReal (polarAnglePDF D₁ D₂ ρ θ))) :=
    isProbabilityMeasure_withDensity_polarAnglePDF hD₁ hD₂ hρ
  have hmap :
      volume.withDensity (fun θ ↦ ENNReal.ofReal (negPolarAnglePDF D₁ D₂ ρ θ)) =
        (volume.withDensity (fun θ ↦ ENNReal.ofReal (polarAnglePDF D₁ D₂ ρ θ))).map
          (fun x : ℝ ↦ -x) := by
    rw [negPolarAnglePDF_def, map_neg_withDensity_ofReal (measurable_polarAnglePDF hD₁ hD₂ hρ)]
  refine ⟨?_⟩
  rw [hmap, Measure.map_apply measurable_neg MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-- If `A` has polar-angle density `polarAnglePDF D₁ D₂ ρ`, then `-A` has reflected density
`negPolarAnglePDF D₁ D₂ ρ` supported on `(-2π, 0)` (Section 3.2, line 354). -/
theorem hasLaw_neg_polarAngle {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {A : Ω → ℝ} {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    (hA : HasLaw A (volume.withDensity (fun θ ↦ ENNReal.ofReal (polarAnglePDF D₁ D₂ ρ θ))) P) :
    HasLaw (-A) (volume.withDensity (fun θ ↦ ENNReal.ofReal (negPolarAnglePDF D₁ D₂ ρ θ))) P where
  aemeasurable := measurable_neg.comp_aemeasurable hA.aemeasurable
  map_eq := by
    have hcomp : (-A) = (fun x : ℝ ↦ -x) ∘ A := rfl
    rw [hcomp, ← measurable_neg.aemeasurable.map_map_of_aemeasurable hA.aemeasurable, hA.map_eq,
      map_neg_withDensity_ofReal (measurable_polarAnglePDF hD₁ hD₂ hρ), negPolarAnglePDF_def]

/-- Additive convolution of the polar-angle law `polarAnglePDF` with its reflection
`negPolarAnglePDF` equals the Lebesgue measure with density `diffDensity D₁ D₂ ρ`. -/
theorem conv_polarAnglePDF_negPolarAnglePDF {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    (volume.withDensity (fun θ ↦ ENNReal.ofReal (polarAnglePDF D₁ D₂ ρ θ))) ∗
        (volume.withDensity (fun θ ↦ ENNReal.ofReal (negPolarAnglePDF D₁ D₂ ρ θ))) =
      volume.withDensity (fun θ ↦ ENNReal.ofReal (diffDensity D₁ D₂ ρ θ)) := by
  have : IsProbabilityMeasure
      (volume.withDensity (fun θ ↦ ENNReal.ofReal (polarAnglePDF D₁ D₂ ρ θ))) :=
    isProbabilityMeasure_withDensity_polarAnglePDF hD₁ hD₂ hρ
  have : IsProbabilityMeasure
      (volume.withDensity (fun θ ↦ ENNReal.ofReal (negPolarAnglePDF D₁ D₂ ρ θ))) :=
    isProbabilityMeasure_withDensity_negPolarAnglePDF hD₁ hD₂ hρ
  have hp_meas : Measurable fun θ ↦ ENNReal.ofReal (polarAnglePDF D₁ D₂ ρ θ) :=
    ENNReal.measurable_ofReal.comp (measurable_polarAnglePDF hD₁ hD₂ hρ)
  have hq_meas : Measurable fun θ ↦ ENNReal.ofReal (negPolarAnglePDF D₁ D₂ ρ θ) :=
    ENNReal.measurable_ofReal.comp (measurable_negPolarAnglePDF hD₁ hD₂ hρ)
  rw [conv_withDensity_measurable_eq hp_meas
    (volume.withDensity (fun θ ↦ ENNReal.ofReal (negPolarAnglePDF D₁ D₂ ρ θ)))]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  have hg_meas : Measurable fun y ↦ ENNReal.ofReal (polarAnglePDF D₁ D₂ ρ (z - y)) :=
    hp_meas.comp (measurable_const.sub measurable_id)
  rw [lintegral_withDensity_eq_lintegral_mul volume hq_meas hg_meas]
  have hmul_eq :
      (∫⁻ y, ((fun θ ↦ ENNReal.ofReal (negPolarAnglePDF D₁ D₂ ρ θ)) *
          fun y ↦ ENNReal.ofReal (polarAnglePDF D₁ D₂ ρ (z - y))) y ∂volume) =
        ∫⁻ y, ENNReal.ofReal
          (polarAnglePDF D₁ D₂ ρ (z - y) * negPolarAnglePDF D₁ D₂ ρ y) ∂volume := by
    refine lintegral_congr fun y ↦ ?_
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (negPolarAnglePDF_nonneg hD₁ hD₂ hρ y), mul_comm]
  rw [hmul_eq]
  have hmp_sub : MeasurePreserving (fun x : ℝ ↦ z - x) volume volume := by
    simpa [Function.comp_def, sub_eq_add_neg, add_comm] using
      (Measure.measurePreserving_neg (volume : Measure ℝ)).comp
        (measurePreserving_add_left volume (-z))
  have hmeas_prod : Measurable fun x : ℝ ↦
      ENNReal.ofReal (polarAnglePDF D₁ D₂ ρ x * negPolarAnglePDF D₁ D₂ ρ (z - x)) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_polarAnglePDF hD₁ hD₂ hρ).mul
        ((measurable_negPolarAnglePDF hD₁ hD₂ hρ).comp (measurable_const.sub measurable_id)))
  have hsub_lint :
      (∫⁻ y, ENNReal.ofReal (polarAnglePDF D₁ D₂ ρ (z - y) * negPolarAnglePDF D₁ D₂ ρ y) ∂volume) =
        ∫⁻ x, ENNReal.ofReal
          (polarAnglePDF D₁ D₂ ρ x * negPolarAnglePDF D₁ D₂ ρ (z - x)) ∂volume := by
    have hcomp :
        (fun y ↦ ENNReal.ofReal
          (polarAnglePDF D₁ D₂ ρ (z - y) * negPolarAnglePDF D₁ D₂ ρ y)) =
        fun y ↦ ENNReal.ofReal
          (polarAnglePDF D₁ D₂ ρ (z - y) * negPolarAnglePDF D₁ D₂ ρ (z - (z - y))) := by
      ext y
      rw [sub_sub_cancel]
    rw [hcomp]
    exact hmp_sub.lintegral_comp hmeas_prod
  rw [hsub_lint]
  let I : Set ℝ := Set.Ioo (max 0 z) (min (2 * Real.pi) (2 * Real.pi + z))
  let F : ℝ → ℝ := fun x ↦ polarAngleExplicit D₁ D₂ ρ x * polarAngleExplicit D₁ D₂ ρ (x - z)
  have hF_cont : Continuous F :=
    (continuous_polarAngleExplicit hD₁ hD₂ hρ).mul
      ((continuous_polarAngleExplicit hD₁ hD₂ hρ).comp (continuous_id.sub continuous_const))
  have hind_eq : I.indicator F =
      fun x ↦ polarAnglePDF D₁ D₂ ρ x * negPolarAnglePDF D₁ D₂ ρ (z - x) := by
    ext x
    have hmem_iff : x ∈ I ↔
        x ∈ Set.Ioo 0 (2 * Real.pi) ∧ z - x ∈ Set.Ioo (-2 * Real.pi) 0 := by
      simp only [I, Set.mem_Ioo, max_lt_iff, lt_min_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
        exact ⟨⟨h1, h3⟩, ⟨by linarith, by linarith⟩⟩
      · rintro ⟨⟨h1, h3⟩, ⟨h4, h2⟩⟩
        exact ⟨⟨h1, by linarith⟩, ⟨h3, by linarith⟩⟩
    by_cases hx : x ∈ I
    · obtain ⟨hx1, hx2⟩ := hmem_iff.mp hx
      rw [Set.indicator_of_mem hx, polarAnglePDF_of_mem hx1, negPolarAnglePDF_of_mem hx2,
        negPolarAngleExplicit_def]
      simp only [F]
      congr 2
      ring
    · rw [Set.indicator_of_notMem hx]
      by_cases hx1 : x ∈ Set.Ioo 0 (2 * Real.pi)
      · have hx2 : z - x ∉ Set.Ioo (-2 * Real.pi) 0 := fun h ↦ hx (hmem_iff.mpr ⟨hx1, h⟩)
        rw [negPolarAnglePDF_of_notMem hx2, mul_zero]
      · rw [polarAnglePDF_of_notMem hx1, zero_mul]
  have hint_prod : Integrable
      (fun x : ℝ ↦ polarAnglePDF D₁ D₂ ρ x * negPolarAnglePDF D₁ D₂ ρ (z - x)) volume := by
    rw [← hind_eq]
    exact (hF_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).integrable_indicator
      measurableSet_Ioo
  have hnn_prod : ∀ x : ℝ,
      0 ≤ polarAnglePDF D₁ D₂ ρ x * negPolarAnglePDF D₁ D₂ ρ (z - x) := fun x ↦
    mul_nonneg (polarAnglePDF_nonneg hD₁ hD₂ hρ x) (negPolarAnglePDF_nonneg hD₁ hD₂ hρ (z - x))
  rw [← ofReal_integral_eq_lintegral_ofReal hint_prod (Filter.Eventually.of_forall hnn_prod),
    ← diffDensity_eq_full_convolution]

/-- If `A₁, A₂` are independent random variables with polar-angle density `polarAnglePDF D₁ D₂ ρ`,
then their difference `A₂ - A₁` has convolution density `diffDensity D₁ D₂ ρ` (eqs. (15)–(16)). -/
theorem hasLaw_sub_of_hasLaw_polarAngle {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {A₁ A₂ : Ω → ℝ} {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    (hA₁ : HasLaw A₁ (volume.withDensity (fun θ ↦ ENNReal.ofReal (polarAnglePDF D₁ D₂ ρ θ))) P)
    (hA₂ : HasLaw A₂ (volume.withDensity (fun θ ↦ ENNReal.ofReal (polarAnglePDF D₁ D₂ ρ θ))) P)
    (hind : IndepFun A₁ A₂ P) :
    HasLaw (A₂ - A₁) (volume.withDensity (fun θ ↦ ENNReal.ofReal (diffDensity D₁ D₂ ρ θ))) P := by
  have : IsProbabilityMeasure
      (volume.withDensity (fun θ ↦ ENNReal.ofReal (polarAnglePDF D₁ D₂ ρ θ))) :=
    isProbabilityMeasure_withDensity_polarAnglePDF hD₁ hD₂ hρ
  have : IsProbabilityMeasure P := ⟨by
    rw [← Set.preimage_univ (f := A₁),
      ← Measure.map_apply_of_aemeasurable hA₁.aemeasurable MeasurableSet.univ,
      hA₁.map_eq, measure_univ]⟩
  have hnegA₁ : HasLaw (-A₁)
      (volume.withDensity (fun θ ↦ ENNReal.ofReal (negPolarAnglePDF D₁ D₂ ρ θ))) P :=
    hasLaw_neg_polarAngle hD₁ hD₂ hρ hA₁
  have hind' : IndepFun A₂ (-A₁) P := hind.symm.comp measurable_id measurable_neg
  refine { aemeasurable := hA₂.aemeasurable.sub hA₁.aemeasurable, map_eq := ?_ }
  rw [sub_eq_add_neg, hind'.map_add_eq_map_conv_map₀ hA₂.aemeasurable hnegA₁.aemeasurable,
    hA₂.map_eq, hnegA₁.map_eq, conv_polarAnglePDF_negPolarAnglePDF hD₁ hD₂ hρ]

section CorrelatedBMDifference

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ}

/-- Law of the lag-`δ` increment angle difference `α_{t+δ}^δ - α_t^δ` for `δ > 0`
(Section 3.2, line 337). -/
theorem hasLaw_incrementPolarAngle_sub (hW : IsIndepPreBrownian W P) {D₁ D₂ ρ : ℝ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (t : ℝ≥0) {δ : ℝ≥0}
    (hδ : 0 < δ) :
    HasLaw (incrementPolarAngle (correlatedBM D₁ D₂ ρ W) δ (t + δ) -
        incrementPolarAngle (correlatedBM D₁ D₂ ρ W) δ t)
      (volume.withDensity (fun θ ↦ ENNReal.ofReal (diffDensity D₁ D₂ ρ θ))) P :=
  hasLaw_sub_of_hasLaw_polarAngle hD₁ hD₂ hρ
    (hasLaw_incrementPolarAngle hW hD₁ hD₂ hρ t hδ)
    (hasLaw_incrementPolarAngle hW hD₁ hD₂ hρ (t + δ) hδ)
    (indepFun_incrementPolarAngle_of_le hW D₁ D₂ ρ (le_refl δ))

/-- Law of the consecutive unit-step increment polar-angle difference `α_{t+1}^Δ - α_t^Δ`
(eqs. (15)–(16), line 337). -/
theorem hasLaw_unitIncrementPolarAngle_sub (hW : IsIndepPreBrownian W P) {D₁ D₂ ρ : ℝ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (t : ℝ≥0) :
    HasLaw (unitIncrementPolarAngle (correlatedBM D₁ D₂ ρ W) (t + 1) -
        unitIncrementPolarAngle (correlatedBM D₁ D₂ ρ W) t)
      (volume.withDensity (fun θ ↦ ENNReal.ofReal (diffDensity D₁ D₂ ρ θ))) P := by
  have heq : unitIncrementPolarAngle (correlatedBM D₁ D₂ ρ W) (t + 1) -
      unitIncrementPolarAngle (correlatedBM D₁ D₂ ρ W) t =
      incrementPolarAngle (correlatedBM D₁ D₂ ρ W) 1 (t + 1) -
        incrementPolarAngle (correlatedBM D₁ D₂ ρ W) 1 t := by
    ext ω
    simp
  rw [heq]
  exact hasLaw_incrementPolarAngle_sub hW hD₁ hD₂ hρ t zero_lt_one

/-- `α_{t+1}^Δ - α_t^Δ` admits a Lebesgue probability density function. -/
theorem hasPDF_unitIncrementPolarAngle_sub (hW : IsIndepPreBrownian W P) {D₁ D₂ ρ : ℝ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (t : ℝ≥0) :
    HasPDF (unitIncrementPolarAngle (correlatedBM D₁ D₂ ρ W) (t + 1) -
        unitIncrementPolarAngle (correlatedBM D₁ D₂ ρ W) t) P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (ENNReal.measurable_ofReal.comp (measurable_diffDensity hD₁ hD₂ hρ)).aemeasurable
    (hasLaw_unitIncrementPolarAngle_sub hW hD₁ hD₂ hρ t)

/-- Almost-everywhere identification of the Lebesgue PDF of `α_{t+1}^Δ - α_t^Δ` with
`ENNReal.ofReal ∘ diffDensity D₁ D₂ ρ`. -/
theorem pdf_unitIncrementPolarAngle_sub_eq (hW : IsIndepPreBrownian W P) {D₁ D₂ ρ : ℝ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (t : ℝ≥0) :
    pdf (unitIncrementPolarAngle (correlatedBM D₁ D₂ ρ W) (t + 1) -
        unitIncrementPolarAngle (correlatedBM D₁ D₂ ρ W) t) P volume =ᵐ[volume]
      fun θ ↦ ENNReal.ofReal (diffDensity D₁ D₂ ρ θ) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (ENNReal.measurable_ofReal.comp (measurable_diffDensity hD₁ hD₂ hρ)).aemeasurable
    (hasLaw_unitIncrementPolarAngle_sub hW hD₁ hD₂ hρ t)

end CorrelatedBMDifference

/-- Extended-real normalization of `diffDensity`: `∫⁻ θ, ENNReal.ofReal (g_{ϕ̂}(θ)) = 1`. -/
theorem lintegral_diffDensity_eq_one {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    ∫⁻ θ : ℝ, ENNReal.ofReal (diffDensity D₁ D₂ ρ θ) ∂volume = 1 := by
  let μ := volume.withDensity (fun θ ↦ ENNReal.ofReal (polarAnglePDF D₁ D₂ ρ θ))
  let ν := volume.withDensity (fun θ ↦ ENNReal.ofReal (negPolarAnglePDF D₁ D₂ ρ θ))
  have : IsProbabilityMeasure μ := isProbabilityMeasure_withDensity_polarAnglePDF hD₁ hD₂ hρ
  have : IsProbabilityMeasure ν := isProbabilityMeasure_withDensity_negPolarAnglePDF hD₁ hD₂ hρ
  have hconv : (μ ∗ ν) Set.univ = 1 := measure_univ
  rw [conv_polarAnglePDF_negPolarAnglePDF hD₁ hD₂ hρ, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ] at hconv
  exact hconv

/-- Bochner integrability of `diffDensity D₁ D₂ ρ` on `ℝ`. -/
theorem integrable_diffDensity {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) : Integrable (diffDensity D₁ D₂ ρ) volume := by
  have hfin : IsFiniteMeasure
      (volume.withDensity (fun θ ↦ ENNReal.ofReal (diffDensity D₁ D₂ ρ θ))) :=
    ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        lintegral_diffDensity_eq_one hD₁ hD₂ hρ]
      exact ENNReal.one_lt_top⟩
  exact TauCeti.Probability.integrable_of_eq_withDensity rfl
    (measurable_diffDensity hD₁ hD₂ hρ).aemeasurable
    (Filter.Eventually.of_forall (diffDensity_nonneg hD₁ hD₂ hρ))

/-- Bochner normalization of `diffDensity`: `∫ θ, diffDensity D₁ D₂ ρ θ = 1`. -/
theorem integral_diffDensity_eq_one {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    ∫ θ : ℝ, diffDensity D₁ D₂ ρ θ ∂volume = 1 := by
  have hof : ENNReal.ofReal (∫ θ : ℝ, diffDensity D₁ D₂ ρ θ ∂volume) = 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_diffDensity hD₁ hD₂ hρ)
        (Filter.Eventually.of_forall (diffDensity_nonneg hD₁ hD₂ hρ)),
      lintegral_diffDensity_eq_one hD₁ hD₂ hρ]
  have hnn : 0 ≤ ∫ θ : ℝ, diffDensity D₁ D₂ ρ θ ∂volume :=
    integral_nonneg (diffDensity_nonneg hD₁ hD₂ hρ)
  have h1 := congrArg ENNReal.toReal hof
  simpa [ENNReal.toReal_ofReal hnn] using h1

/-- Normalization of `diffDensity` on `(-2π, 2π)`:
`∫ θ in Set.Ioo (-2 * π) (2 * π), diffDensity D₁ D₂ ρ θ = 1`. -/
theorem setIntegral_diffDensity_Ioo_eq_one {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    ∫ θ in Set.Ioo (-2 * Real.pi) (2 * Real.pi), diffDensity D₁ D₂ ρ θ ∂volume = 1 := by
  have hind : (Set.Ioo (-2 * Real.pi) (2 * Real.pi)).indicator (diffDensity D₁ D₂ ρ) =
      diffDensity D₁ D₂ ρ := by
    ext θ
    by_cases hθ : θ ∈ Set.Ioo (-2 * Real.pi) (2 * Real.pi)
    · exact Set.indicator_of_mem hθ _
    · rw [Set.indicator_of_notMem hθ, diffDensity_eq_zero_of_notMem hθ]
  rw [← integral_indicator measurableSet_Ioo, hind]
  exact integral_diffDensity_eq_one hD₁ hD₂ hρ

end DifferenceLaw

/-! ### 2. Pushforward Identities and Laws of `modTurningAngle` and `unitTurningAngle` -/

section FoldedTurningAngleLaws

private lemma setLIntegral_Ioo_four_split {g : ℝ → ℝ≥0∞} {s : Set ℝ} (hs : MeasurableSet s) :
    (∫⁻ x in s ∩ Set.Ioo (-2 * Real.pi) (2 * Real.pi), g x ∂volume) =
      (∫⁻ x in s ∩ Set.Ioo (-2 * Real.pi) (-Real.pi), g x ∂volume) +
      (∫⁻ x in s ∩ Set.Ioo (-Real.pi) 0, g x ∂volume) +
      (∫⁻ x in s ∩ Set.Ioo 0 Real.pi, g x ∂volume) +
      (∫⁻ x in s ∩ Set.Ioo Real.pi (2 * Real.pi), g x ∂volume) := by
  let N : Set ℝ := {-Real.pi, 0, Real.pi}
  have hN_count : N.Countable :=
    ((Set.finite_singleton Real.pi).insert 0).insert (-Real.pi) |>.countable
  have hN_null : volume N = 0 := hN_count.measure_zero volume
  have hdiff : (s ∩ Set.Ioo (-2 * Real.pi) (2 * Real.pi)) \ N =
      ((s ∩ Set.Ioo (-2 * Real.pi) (-Real.pi)) ∪ (s ∩ Set.Ioo (-Real.pi) 0)) ∪
        ((s ∩ Set.Ioo 0 Real.pi) ∪ (s ∩ Set.Ioo Real.pi (2 * Real.pi))) := by
    ext x
    simp only [N, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or, Set.mem_union]
    constructor
    · rintro ⟨⟨hxs, hlo, hhi⟩, h1, h2, h3⟩
      rcases lt_or_gt_of_ne h2 with hneg | hpos
      · rcases lt_or_gt_of_ne h1 with h1' | h1'
        · exact Or.inl (Or.inl ⟨hxs, hlo, h1'⟩)
        · exact Or.inl (Or.inr ⟨hxs, h1', hneg⟩)
      · rcases lt_or_gt_of_ne h3 with h3' | h3'
        · exact Or.inr (Or.inl ⟨hxs, hpos, h3'⟩)
        · exact Or.inr (Or.inr ⟨hxs, h3', hhi⟩)
    · rintro ((⟨hxs, h1, h2⟩ | ⟨hxs, h1, h2⟩) | (⟨hxs, h1, h2⟩ | ⟨hxs, h1, h2⟩))
      · exact ⟨⟨hxs, h1, by linarith [Real.pi_pos]⟩, h2.ne, by linarith [Real.pi_pos],
          by linarith [Real.pi_pos]⟩
      · exact ⟨⟨hxs, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, h1.ne', h2.ne,
          by linarith [Real.pi_pos]⟩
      · exact ⟨⟨hxs, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
          by linarith [Real.pi_pos], h1.ne', h2.ne⟩
      · exact ⟨⟨hxs, by linarith [Real.pi_pos], h2⟩, by linarith [Real.pi_pos],
          by linarith [Real.pi_pos], h1.ne'⟩
  have hae : s ∩ Set.Ioo (-2 * Real.pi) (2 * Real.pi) =ᵐ[volume]
      ((s ∩ Set.Ioo (-2 * Real.pi) (-Real.pi)) ∪ (s ∩ Set.Ioo (-Real.pi) 0)) ∪
        ((s ∩ Set.Ioo 0 Real.pi) ∪ (s ∩ Set.Ioo Real.pi (2 * Real.pi))) := by
    rw [← hdiff]
    exact (sdiff_null_ae_eq_self hN_null).symm
  have hd12 : Disjoint (s ∩ Set.Ioo (-2 * Real.pi) (-Real.pi)) (s ∩ Set.Ioo (-Real.pi) 0) :=
    Set.disjoint_iff.mpr fun x ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ lt_asymm h1.2 h2.1
  have hd34 : Disjoint (s ∩ Set.Ioo 0 Real.pi) (s ∩ Set.Ioo Real.pi (2 * Real.pi)) :=
    Set.disjoint_iff.mpr fun x ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ lt_asymm h1.2 h2.1
  have hd1234 : Disjoint
      ((s ∩ Set.Ioo (-2 * Real.pi) (-Real.pi)) ∪ (s ∩ Set.Ioo (-Real.pi) 0))
      ((s ∩ Set.Ioo 0 Real.pi) ∪ (s ∩ Set.Ioo Real.pi (2 * Real.pi))) := by
    refine Set.disjoint_iff.mpr fun x ⟨hL, hR⟩ ↦ ?_
    have hxneg : x < 0 := by
      rcases hL with ⟨_, h⟩ | ⟨_, h⟩
      · linarith [h.2, Real.pi_pos]
      · exact h.2
    have hxpos : 0 < x := by
      rcases hR with ⟨_, h⟩ | ⟨_, h⟩
      · exact h.1
      · linarith [h.1, Real.pi_pos]
    exact lt_asymm hxneg hxpos
  have hm2 : MeasurableSet (s ∩ Set.Ioo (-Real.pi) 0) := hs.inter measurableSet_Ioo
  have hm3 : MeasurableSet (s ∩ Set.Ioo 0 Real.pi) := hs.inter measurableSet_Ioo
  have hm4 : MeasurableSet (s ∩ Set.Ioo Real.pi (2 * Real.pi)) := hs.inter measurableSet_Ioo
  rw [setLIntegral_congr hae,
    lintegral_union (hm3.union hm4) hd1234,
    lintegral_union hm2 hd12,
    lintegral_union hm4 hd34]
  simp only [add_assoc]

private lemma setLIntegral_preimage_inter_eq {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    {φ T Tinv : ℝ → ℝ} {I s : Set ℝ} (hs : MeasurableSet s)
    (hT : MeasurePreserving T volume volume) (hTinv_meas : Measurable Tinv)
    (hleft : ∀ x, Tinv (T x) = x)
    (hpreI : T ⁻¹' Set.Ioo 0 Real.pi = I)
    (hφ : Set.EqOn φ T I) :
    (∫⁻ x in φ ⁻¹' s ∩ I, g x ∂volume) =
      ∫⁻ θ in s ∩ Set.Ioo 0 Real.pi, g (Tinv θ) ∂volume := by
  have hset : φ ⁻¹' s ∩ I = T ⁻¹' (s ∩ Set.Ioo 0 Real.pi) := by
    ext x
    constructor
    · rintro ⟨hxs, hxI⟩
      have hTI : x ∈ T ⁻¹' Set.Ioo 0 Real.pi := hpreI.symm ▸ hxI
      have hφs : φ x ∈ s := hxs
      rw [hφ hxI] at hφs
      exact ⟨hφs, hTI⟩
    · rintro ⟨hTs, hTI⟩
      have hxI : x ∈ I := hpreI ▸ hTI
      have hφs : φ x ∈ s := by rwa [hφ hxI]
      exact ⟨hφs, hxI⟩
  have hs₀ : MeasurableSet (s ∩ Set.Ioo 0 Real.pi) := hs.inter measurableSet_Ioo
  rw [hset, ← lintegral_indicator (hs₀.preimage hT.measurable)]
  let h : ℝ → ℝ≥0∞ := (s ∩ Set.Ioo 0 Real.pi).indicator (fun θ ↦ g (Tinv θ))
  have hh_meas : Measurable h := (hg.comp hTinv_meas).indicator hs₀
  have hind : (T ⁻¹' (s ∩ Set.Ioo 0 Real.pi)).indicator g = fun x ↦ h (T x) := by
    ext x
    by_cases hx : T x ∈ s ∩ Set.Ioo 0 Real.pi
    · have hxpre : x ∈ T ⁻¹' (s ∩ Set.Ioo 0 Real.pi) := hx
      rw [Set.indicator_of_mem hxpre, show h (T x) = _ from Set.indicator_of_mem hx _, hleft x]
    · have hxpre : x ∉ T ⁻¹' (s ∩ Set.Ioo 0 Real.pi) := hx
      rw [Set.indicator_of_notMem hxpre, show h (T x) = _ from Set.indicator_of_notMem hx _]
  rw [hind, hT.lintegral_comp hh_meas, lintegral_indicator hs₀]

/-- Pushing the pre-modulo difference law `diffDensity D₁ D₂ ρ` forward under `modPi` yields the
folded turning-angle law `turningAnglePDF D₁ D₂ ρ` on `(0, π)` (eq. (17), `eq:angle_mod_final`). -/
theorem map_modPi_withDensity_diffDensity {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    Measure.map modPi
        (volume.withDensity (fun θ ↦ ENNReal.ofReal (diffDensity D₁ D₂ ρ θ))) =
      volume.withDensity (fun θ ↦ ENNReal.ofReal (turningAnglePDF D₁ D₂ ρ θ)) := by
  let g : ℝ → ℝ≥0∞ := fun θ ↦ ENNReal.ofReal (diffDensity D₁ D₂ ρ θ)
  have hg : Measurable g := ENNReal.measurable_ofReal.comp (measurable_diffDensity hD₁ hD₂ hρ)
  ext s hs
  have hpre_meas : MeasurableSet (modPi ⁻¹' s) := hs.preimage measurable_modPi
  rw [Measure.map_apply measurable_modPi hs, withDensity_apply _ hpre_meas,
    withDensity_apply _ hs]
  have hsupp : (∫⁻ x in modPi ⁻¹' s, g x ∂volume) =
      ∫⁻ x in modPi ⁻¹' s ∩ Set.Ioo (-2 * Real.pi) (2 * Real.pi), g x ∂volume := by
    rw [← lintegral_indicator hpre_meas,
      ← lintegral_indicator (hpre_meas.inter measurableSet_Ioo)]
    refine lintegral_congr fun x ↦ ?_
    by_cases hxs : x ∈ modPi ⁻¹' s
    · by_cases hxI : x ∈ Set.Ioo (-2 * Real.pi) (2 * Real.pi)
      · rw [Set.indicator_of_mem hxs, Set.indicator_of_mem (Set.mem_inter hxs hxI)]
      · have hnot : x ∉ modPi ⁻¹' s ∩ Set.Ioo (-2 * Real.pi) (2 * Real.pi) := fun h ↦ hxI h.2
        rw [Set.indicator_of_mem hxs, Set.indicator_of_notMem hnot]
        simp [g, diffDensity_eq_zero_of_notMem hxI]
    · have hnot : x ∉ modPi ⁻¹' s ∩ Set.Ioo (-2 * Real.pi) (2 * Real.pi) := fun h ↦ hxs h.1
      rw [Set.indicator_of_notMem hxs, Set.indicator_of_notMem hnot]
  rw [hsupp, setLIntegral_Ioo_four_split hpre_meas]
  have hb1 :
      (∫⁻ x in modPi ⁻¹' s ∩ Set.Ioo (-2 * Real.pi) (-Real.pi), g x ∂volume) =
        ∫⁻ θ in s ∩ Set.Ioo 0 Real.pi, g (θ - 2 * Real.pi) ∂volume :=
    setLIntegral_preimage_inter_eq hg hs (measurePreserving_add_right volume (2 * Real.pi))
      (measurable_sub_const _) (fun x ↦ add_sub_cancel_right x _)
      (by ext x; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;>
        intro ⟨h1, h2⟩ <;> constructor <;> linarith)
      (fun x hx ↦ modPi_of_mem_Ico_neg_two_pi_neg_pi (Set.Ioo_subset_Ico_self hx))
  have hb2 :
      (∫⁻ x in modPi ⁻¹' s ∩ Set.Ioo (-Real.pi) 0, g x ∂volume) =
        ∫⁻ θ in s ∩ Set.Ioo 0 Real.pi, g (θ - Real.pi) ∂volume :=
    setLIntegral_preimage_inter_eq hg hs (measurePreserving_add_right volume Real.pi)
      (measurable_sub_const _) (fun x ↦ add_sub_cancel_right x _)
      (by ext x; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;>
        intro ⟨h1, h2⟩ <;> constructor <;> linarith)
      (fun x hx ↦ modPi_of_mem_Ico_neg_pi_zero (Set.Ioo_subset_Ico_self hx))
  have hb3 :
      (∫⁻ x in modPi ⁻¹' s ∩ Set.Ioo 0 Real.pi, g x ∂volume) =
        ∫⁻ θ in s ∩ Set.Ioo 0 Real.pi, g θ ∂volume :=
    setLIntegral_preimage_inter_eq hg hs (MeasurePreserving.id volume)
      measurable_id (fun _ ↦ rfl) rfl
      (fun x hx ↦ modPi_of_mem_Ico (Set.Ioo_subset_Ico_self hx))
  have hb4 :
      (∫⁻ x in modPi ⁻¹' s ∩ Set.Ioo Real.pi (2 * Real.pi), g x ∂volume) =
        ∫⁻ θ in s ∩ Set.Ioo 0 Real.pi, g (θ + Real.pi) ∂volume :=
    setLIntegral_preimage_inter_eq hg hs (measurePreserving_sub_right volume Real.pi)
      (measurable_add_const _) (fun x ↦ sub_add_cancel x _)
      (by ext x; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;>
        intro ⟨h1, h2⟩ <;> constructor <;> linarith)
      (fun x hx ↦ modPi_of_mem_Ico_pi_two_pi (Set.Ioo_subset_Ico_self hx))
  rw [hb1, hb2, hb3, hb4]
  have hs₀ : MeasurableSet (s ∩ Set.Ioo 0 Real.pi) := hs.inter measurableSet_Ioo
  have hm_sub2 : Measurable fun θ ↦ g (θ - 2 * Real.pi) := hg.comp (measurable_sub_const _)
  have hm_sub1 : Measurable fun θ ↦ g (θ - Real.pi) := hg.comp (measurable_sub_const _)
  have hm12 : Measurable fun θ ↦ g (θ - 2 * Real.pi) + g (θ - Real.pi) := hm_sub2.add hm_sub1
  have hm123 : Measurable fun θ ↦ g (θ - 2 * Real.pi) + g (θ - Real.pi) + g θ := hm12.add hg
  rw [← lintegral_add_left hm_sub2, ← lintegral_add_left hm12, ← lintegral_add_left hm123,
    ← lintegral_indicator hs₀, ← lintegral_indicator hs]
  refine lintegral_congr fun θ ↦ ?_
  by_cases hθ : θ ∈ Set.Ioo 0 Real.pi
  · by_cases hsθ : θ ∈ s
    · have hmem : θ ∈ s ∩ Set.Ioo 0 Real.pi := ⟨hsθ, hθ⟩
      simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hsθ, g,
        turningAnglePDF_of_mem hθ, turningAngleExplicit_def]
      rw [← ENNReal.ofReal_add (diffDensity_nonneg hD₁ hD₂ hρ _) (diffDensity_nonneg hD₁ hD₂ hρ _),
        ← ENNReal.ofReal_add
          (add_nonneg (diffDensity_nonneg hD₁ hD₂ hρ _) (diffDensity_nonneg hD₁ hD₂ hρ _))
          (diffDensity_nonneg hD₁ hD₂ hρ _),
        ← ENNReal.ofReal_add
          (add_nonneg (add_nonneg (diffDensity_nonneg hD₁ hD₂ hρ _)
            (diffDensity_nonneg hD₁ hD₂ hρ _)) (diffDensity_nonneg hD₁ hD₂ hρ _))
          (diffDensity_nonneg hD₁ hD₂ hρ _)]
      congr 1
      ring
    · have hnot : θ ∉ s ∩ Set.Ioo 0 Real.pi := fun h ↦ hsθ h.1
      simp [hnot, hsθ]
  · have hnot : θ ∉ s ∩ Set.Ioo 0 Real.pi := fun h ↦ hθ h.2
    by_cases hsθ : θ ∈ s <;> simp [hnot, hsθ, turningAnglePDF_of_notMem hθ]

private def foldTurningAngle (d : ℝ) : ℝ :=
  if d < -Real.pi then d + 2 * Real.pi
  else if d < 0 then -d
  else if d ≤ Real.pi then d
  else 2 * Real.pi - d

private lemma measurable_foldTurningAngle : Measurable foldTurningAngle := by
  change Measurable fun d : ℝ ↦
    if d < -Real.pi then d + 2 * Real.pi
    else if d < 0 then -d
    else if d ≤ Real.pi then d
    else 2 * Real.pi - d
  exact Measurable.ite measurableSet_Iio (measurable_id.add_const _)
    (Measurable.ite measurableSet_Iio measurable_neg
      (Measurable.ite measurableSet_Iic measurable_id (measurable_const.sub measurable_id)))

private lemma turningAngle_eq_foldTurningAngle {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    turningAngle u v = foldTurningAngle (polarAngle v - polarAngle u) := by
  set d := polarAngle v - polarAngle u
  have hd_lo : -2 * Real.pi < d := by
    linarith [polarAngle_nonneg v, polarAngle_lt_two_pi u]
  have hd_hi : d < 2 * Real.pi := by
    linarith [polarAngle_lt_two_pi v, polarAngle_nonneg u]
  rw [foldTurningAngle]
  split_ifs with h1 h2 h3
  · rw [(turningAngle_eq_piecewise hu hv).2.2 ⟨hd_lo, h1⟩, add_comm]
  · have hIcc : d ∈ Set.Icc (-Real.pi) Real.pi :=
      ⟨not_lt.mp h1, le_of_lt (lt_trans h2 Real.pi_pos)⟩
    rw [(turningAngle_eq_piecewise hu hv).1 hIcc, abs_of_neg h2]
  · have hIcc : d ∈ Set.Icc (-Real.pi) Real.pi := ⟨not_lt.mp h1, h3⟩
    rw [(turningAngle_eq_piecewise hu hv).1 hIcc, abs_of_nonneg (not_lt.mp h2)]
  · rw [(turningAngle_eq_piecewise hu hv).2.1 ⟨not_le.mp h3, hd_hi⟩]

private lemma map_foldTurningAngle_withDensity_diffDensity {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁)
    (hD₂ : 0 < D₂) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    Measure.map foldTurningAngle
        (volume.withDensity (fun θ ↦ ENNReal.ofReal (diffDensity D₁ D₂ ρ θ))) =
      volume.withDensity (fun θ ↦ ENNReal.ofReal (turningAnglePDF D₁ D₂ ρ θ)) := by
  let g : ℝ → ℝ≥0∞ := fun θ ↦ ENNReal.ofReal (diffDensity D₁ D₂ ρ θ)
  have hg : Measurable g := ENNReal.measurable_ofReal.comp (measurable_diffDensity hD₁ hD₂ hρ)
  ext s hs
  have hpre_meas : MeasurableSet (foldTurningAngle ⁻¹' s) :=
    hs.preimage measurable_foldTurningAngle
  rw [Measure.map_apply measurable_foldTurningAngle hs,
    withDensity_apply _ hpre_meas, withDensity_apply _ hs]
  have hsupp : (∫⁻ x in foldTurningAngle ⁻¹' s, g x ∂volume) =
      ∫⁻ x in foldTurningAngle ⁻¹' s ∩ Set.Ioo (-2 * Real.pi) (2 * Real.pi), g x ∂volume := by
    rw [← lintegral_indicator hpre_meas,
      ← lintegral_indicator (hpre_meas.inter measurableSet_Ioo)]
    refine lintegral_congr fun x ↦ ?_
    by_cases hxs : x ∈ foldTurningAngle ⁻¹' s
    · by_cases hxI : x ∈ Set.Ioo (-2 * Real.pi) (2 * Real.pi)
      · rw [Set.indicator_of_mem hxs, Set.indicator_of_mem (Set.mem_inter hxs hxI)]
      · have hnot : x ∉ foldTurningAngle ⁻¹' s ∩ Set.Ioo (-2 * Real.pi) (2 * Real.pi) :=
          fun h ↦ hxI h.2
        rw [Set.indicator_of_mem hxs, Set.indicator_of_notMem hnot]
        simp [g, diffDensity_eq_zero_of_notMem hxI]
    · have hnot : x ∉ foldTurningAngle ⁻¹' s ∩ Set.Ioo (-2 * Real.pi) (2 * Real.pi) :=
        fun h ↦ hxs h.1
      rw [Set.indicator_of_notMem hxs, Set.indicator_of_notMem hnot]
  rw [hsupp, setLIntegral_Ioo_four_split hpre_meas]
  have hb1 :
      (∫⁻ x in foldTurningAngle ⁻¹' s ∩ Set.Ioo (-2 * Real.pi) (-Real.pi), g x ∂volume) =
        ∫⁻ θ in s ∩ Set.Ioo 0 Real.pi, g (θ - 2 * Real.pi) ∂volume :=
    setLIntegral_preimage_inter_eq hg hs (measurePreserving_add_right volume (2 * Real.pi))
      (measurable_sub_const _) (fun x ↦ add_sub_cancel_right x _)
      (by ext x; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;>
        intro ⟨h1, h2⟩ <;> constructor <;> linarith)
      (fun x hx ↦ by simp [foldTurningAngle, hx.2])
  have hb2 :
      (∫⁻ x in foldTurningAngle ⁻¹' s ∩ Set.Ioo (-Real.pi) 0, g x ∂volume) =
        ∫⁻ θ in s ∩ Set.Ioo 0 Real.pi, g (-θ) ∂volume :=
    setLIntegral_preimage_inter_eq hg hs (Measure.measurePreserving_neg (volume : Measure ℝ))
      measurable_neg neg_neg
      (by ext x; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;>
        intro ⟨h1, h2⟩ <;> constructor <;> linarith)
      (fun x hx ↦ by
        have hnot : ¬ (x < -Real.pi) := not_lt.mpr hx.1.le
        simp [foldTurningAngle, hnot, hx.2])
  have hb3 :
      (∫⁻ x in foldTurningAngle ⁻¹' s ∩ Set.Ioo 0 Real.pi, g x ∂volume) =
        ∫⁻ θ in s ∩ Set.Ioo 0 Real.pi, g θ ∂volume :=
    setLIntegral_preimage_inter_eq hg hs (MeasurePreserving.id volume)
      measurable_id (fun _ ↦ rfl) rfl
      (fun x hx ↦ by
        have h1 : ¬ (x < -Real.pi) := by linarith [hx.1, Real.pi_pos]
        have h2 : ¬ (x < 0) := not_lt.mpr hx.1.le
        simp [foldTurningAngle, h1, h2, hx.2.le])
  have hmp4 : MeasurePreserving (fun x : ℝ ↦ 2 * Real.pi - x) volume volume := by
    have heq : (fun x : ℝ ↦ 2 * Real.pi - x) =
        (fun y : ℝ ↦ -y) ∘ (fun x : ℝ ↦ x + (-2 * Real.pi)) := by
      ext x
      simp only [Function.comp_apply]
      ring
    rw [heq]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).comp
      (measurePreserving_add_right volume (-2 * Real.pi))
  have hb4 :
      (∫⁻ x in foldTurningAngle ⁻¹' s ∩ Set.Ioo Real.pi (2 * Real.pi), g x ∂volume) =
        ∫⁻ θ in s ∩ Set.Ioo 0 Real.pi, g (2 * Real.pi - θ) ∂volume :=
    setLIntegral_preimage_inter_eq hg hs hmp4
      (measurable_const.sub measurable_id) (fun x ↦ sub_sub_cancel (2 * Real.pi) x)
      (by ext x; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;>
        intro ⟨h1, h2⟩ <;> constructor <;> linarith)
      (fun x hx ↦ by
        have h1 : ¬ (x < -Real.pi) := by linarith [hx.1, Real.pi_pos]
        have h2 : ¬ (x < 0) := by linarith [hx.1, Real.pi_pos]
        have h3 : ¬ (x ≤ Real.pi) := not_le.mpr hx.1
        simp [foldTurningAngle, h1, h2, h3])
  rw [hb1, hb2, hb3, hb4]
  have hs₀ : MeasurableSet (s ∩ Set.Ioo 0 Real.pi) := hs.inter measurableSet_Ioo
  have hm_sub2 : Measurable fun θ ↦ g (θ - 2 * Real.pi) := hg.comp (measurable_sub_const _)
  have hm_neg : Measurable fun θ ↦ g (-θ) := hg.comp measurable_neg
  have hm12 : Measurable fun θ ↦ g (θ - 2 * Real.pi) + g (-θ) := hm_sub2.add hm_neg
  have hm123 : Measurable fun θ ↦ g (θ - 2 * Real.pi) + g (-θ) + g θ := hm12.add hg
  rw [← lintegral_add_left hm_sub2, ← lintegral_add_left hm12, ← lintegral_add_left hm123,
    ← lintegral_indicator hs₀, ← lintegral_indicator hs]
  refine lintegral_congr fun θ ↦ ?_
  by_cases hθ : θ ∈ Set.Ioo 0 Real.pi
  · by_cases hsθ : θ ∈ s
    · have hmem : θ ∈ s ∩ Set.Ioo 0 Real.pi := ⟨hsθ, hθ⟩
      have hneg1 : diffDensity D₁ D₂ ρ (-θ) = diffDensity D₁ D₂ ρ θ :=
        diffDensity_neg D₁ D₂ ρ θ
      have hneg2 : diffDensity D₁ D₂ ρ (2 * Real.pi - θ) =
          diffDensity D₁ D₂ ρ (θ - 2 * Real.pi) := by
        rw [← diffDensity_neg D₁ D₂ ρ (2 * Real.pi - θ)]
        congr 1
        ring
      have hsum :
          diffDensity D₁ D₂ ρ (θ - 2 * Real.pi) + diffDensity D₁ D₂ ρ (-θ) +
            diffDensity D₁ D₂ ρ θ + diffDensity D₁ D₂ ρ (2 * Real.pi - θ) =
          turningAngleExplicit D₁ D₂ ρ θ := by
        rw [hneg1, hneg2]
        have h0 : diffDensity D₁ D₂ ρ θ =
            ∫ x in Set.Ioo θ (2 * Real.pi),
              polarAngleExplicit D₁ D₂ ρ x * polarAngleExplicit D₁ D₂ ρ (x - θ) := by
          rw [diffDensity_def, max_eq_right hθ.1.le, min_eq_left (by linarith [hθ.1])]
        have h3 : diffDensity D₁ D₂ ρ (θ - 2 * Real.pi) =
            ∫ x in Set.Ioo 0 θ,
              polarAngleExplicit D₁ D₂ ρ x * polarAngleExplicit D₁ D₂ ρ (x - θ) := by
          rw [diffDensity_def, max_eq_left (by linarith [hθ.2, Real.pi_pos]),
            min_eq_right (by linarith [hθ.2, Real.pi_pos])]
          have hmin : 2 * Real.pi + (θ - 2 * Real.pi) = θ := by ring
          rw [hmin]
          refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
          congr 1
          have hper := polarAngleExplicit_add_two_pi D₁ D₂ ρ (x - θ)
          rw [show x - θ + 2 * Real.pi = x - (θ - 2 * Real.pi) by ring] at hper
          exact hper
        have hf_cont : Continuous fun x : ℝ ↦
            polarAngleExplicit D₁ D₂ ρ x * polarAngleExplicit D₁ D₂ ρ (x - θ) :=
          (continuous_polarAngleExplicit hD₁ hD₂ hρ).mul
            ((continuous_polarAngleExplicit hD₁ hD₂ hρ).comp (continuous_id.sub continuous_const))
        have hsplit : (∫ x in Set.Ioo 0 (2 * Real.pi),
              polarAngleExplicit D₁ D₂ ρ x * polarAngleExplicit D₁ D₂ ρ (x - θ)) =
            (∫ x in Set.Ioo 0 θ,
              polarAngleExplicit D₁ D₂ ρ x * polarAngleExplicit D₁ D₂ ρ (x - θ)) +
            (∫ x in Set.Ioo θ (2 * Real.pi),
              polarAngleExplicit D₁ D₂ ρ x * polarAngleExplicit D₁ D₂ ρ (x - θ)) := by
          rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le (by linarith [hθ.1, hθ.2, Real.pi_pos]),
            ← intervalIntegral.integral_of_le hθ.1.le,
            ← intervalIntegral.integral_of_le (by linarith [hθ.2, Real.pi_pos]),
            intervalIntegral.integral_add_adjacent_intervals
              (hf_cont.intervalIntegrable 0 θ) (hf_cont.intervalIntegrable θ (2 * Real.pi))]
        rw [turningAngleExplicit_eq_two_mul_integral hD₁ hD₂ hρ hθ, h0, h3, hsplit]
        ring
      simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hsθ, g,
        turningAnglePDF_of_mem hθ]
      rw [← ENNReal.ofReal_add (diffDensity_nonneg hD₁ hD₂ hρ _) (diffDensity_nonneg hD₁ hD₂ hρ _),
        ← ENNReal.ofReal_add
          (add_nonneg (diffDensity_nonneg hD₁ hD₂ hρ _) (diffDensity_nonneg hD₁ hD₂ hρ _))
          (diffDensity_nonneg hD₁ hD₂ hρ _),
        ← ENNReal.ofReal_add
          (add_nonneg (add_nonneg (diffDensity_nonneg hD₁ hD₂ hρ _)
            (diffDensity_nonneg hD₁ hD₂ hρ _)) (diffDensity_nonneg hD₁ hD₂ hρ _))
          (diffDensity_nonneg hD₁ hD₂ hρ _),
        hsum]
    · have hnot : θ ∉ s ∩ Set.Ioo 0 Real.pi := fun h ↦ hsθ h.1
      simp [hnot, hsθ]
  · have hnot : θ ∉ s ∩ Set.Ioo 0 Real.pi := fun h ↦ hθ h.2
    by_cases hsθ : θ ∈ s <;> simp [hnot, hsθ, turningAnglePDF_of_notMem hθ]

section CorrelatedBMLaws

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ}

/-- Law of the auxiliary modulo-`π` turning angle `ϕ̂_t ≡ α_{t+1}^Δ - α_t^Δ (mod π)`
(eqs. (14) and (17), `eq:angle_mod_final`). -/
theorem hasLaw_modTurningAngle (hW : IsIndepPreBrownian W P) {D₁ D₂ ρ : ℝ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (t : ℝ≥0) :
    HasLaw (modTurningAngle (correlatedBM D₁ D₂ ρ W) t)
      (volume.withDensity (fun θ ↦ ENNReal.ofReal (turningAnglePDF D₁ D₂ ρ θ))) P := by
  have hdiff := hasLaw_unitIncrementPolarAngle_sub hW hD₁ hD₂ hρ t
  have hcomp : modTurningAngle (correlatedBM D₁ D₂ ρ W) t =
      modPi ∘ (unitIncrementPolarAngle (correlatedBM D₁ D₂ ρ W) (t + 1) -
        unitIncrementPolarAngle (correlatedBM D₁ D₂ ρ W) t) := by
    ext ω
    simp [modTurningAngle_apply]
  rw [hcomp]
  refine { aemeasurable := measurable_modPi.comp_aemeasurable hdiff.aemeasurable, map_eq := ?_ }
  rw [← measurable_modPi.aemeasurable.map_map_of_aemeasurable hdiff.aemeasurable,
    hdiff.map_eq, map_modPi_withDensity_diffDensity hD₁ hD₂ hρ]

private lemma ae_unitIncrement_ne_zero (hW : IsIndepPreBrownian W P) {D₁ D₂ ρ : ℝ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, unitIncrement (correlatedBM D₁ D₂ ρ W) t ω ≠ 0 := by
  have hlaw : HasLaw (unitIncrement (correlatedBM D₁ D₂ ρ W) t)
      (multivariateGaussian 0 (timeCovMatrix D₁ D₂ ρ 1)) P := by
    simpa [unitIncrement_def] using hasLaw_bmIncrement hW hD₁ hD₂ hρ t 1
  have hpd : (timeCovMatrix D₁ D₂ ρ 1).PosDef :=
    posDef_timeCovMatrix hD₁ hD₂ hρ zero_lt_one
  have hzero : P ((unitIncrement (correlatedBM D₁ D₂ ρ W) t) ⁻¹'
      ({0} : Set (EuclideanSpace ℝ (Fin 2)))) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton 0),
      hlaw.map_eq, TauCeti.Probability.multivariateGaussian_eq_withDensity hpd 0,
      withDensity_apply _ (measurableSet_singleton 0),
      setLIntegral_measure_zero _ _ (measure_singleton 0)]
  rw [ae_iff]
  convert hzero using 2
  ext ω
  simp

/-- Law of the unit-step geometric turning angle `ϕ_t` between consecutive increments `Δ¹ R(t)`
and `Δ¹ R(t + 1)` (eq. (17), `eq:angle_mod_final`): has density `turningAnglePDF D₁ D₂ ρ` on
`(0, π)`, independent of `t`. -/
theorem hasLaw_unitTurningAngle (hW : IsIndepPreBrownian W P) {D₁ D₂ ρ : ℝ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (t : ℝ≥0) :
    HasLaw (unitTurningAngle (correlatedBM D₁ D₂ ρ W) t)
      (volume.withDensity (fun θ ↦ ENNReal.ofReal (turningAnglePDF D₁ D₂ ρ θ))) P := by
  have hdiff := hasLaw_unitIncrementPolarAngle_sub hW hD₁ hD₂ hρ t
  have hfold_law :
      HasLaw (foldTurningAngle ∘
          (unitIncrementPolarAngle (correlatedBM D₁ D₂ ρ W) (t + 1) -
            unitIncrementPolarAngle (correlatedBM D₁ D₂ ρ W) t))
        (volume.withDensity (fun θ ↦ ENNReal.ofReal (turningAnglePDF D₁ D₂ ρ θ))) P :=
    { aemeasurable := measurable_foldTurningAngle.comp_aemeasurable hdiff.aemeasurable
      map_eq := by
        rw [← measurable_foldTurningAngle.aemeasurable.map_map_of_aemeasurable hdiff.aemeasurable,
          hdiff.map_eq, map_foldTurningAngle_withDensity_diffDensity hD₁ hD₂ hρ] }
  have hae :
      unitTurningAngle (correlatedBM D₁ D₂ ρ W) t =ᵐ[P]
        foldTurningAngle ∘
          (unitIncrementPolarAngle (correlatedBM D₁ D₂ ρ W) (t + 1) -
            unitIncrementPolarAngle (correlatedBM D₁ D₂ ρ W) t) := by
    filter_upwards [ae_unitIncrement_ne_zero hW hD₁ hD₂ hρ t,
      ae_unitIncrement_ne_zero hW hD₁ hD₂ hρ (t + 1)] with ω h0 h1
    rw [Function.comp_apply, Pi.sub_apply, unitTurningAngle_apply,
      unitIncrementPolarAngle_apply, unitIncrementPolarAngle_apply]
    exact turningAngle_eq_foldTurningAngle h0 h1
  exact hfold_law.congr hae

/-- Equality in distribution between the geometric turning angle `ϕ_t` and the modulo-`π`
turning angle `ϕ̂_t` (Section 3.2, line 321: "`ϕ̂` has the same distribution as `ϕ`"). -/
theorem map_unitTurningAngle_eq_modTurningAngle (hW : IsIndepPreBrownian W P) {D₁ D₂ ρ : ℝ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (t : ℝ≥0) :
    P.map (unitTurningAngle (correlatedBM D₁ D₂ ρ W) t) =
      P.map (modTurningAngle (correlatedBM D₁ D₂ ρ W) t) := by
  rw [(hasLaw_unitTurningAngle hW hD₁ hD₂ hρ t).map_eq,
    (hasLaw_modTurningAngle hW hD₁ hD₂ hρ t).map_eq]

/-- `unitTurningAngle (correlatedBM D₁ D₂ ρ W) t` has a Lebesgue PDF. -/
theorem hasPDF_unitTurningAngle (hW : IsIndepPreBrownian W P) {D₁ D₂ ρ : ℝ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (t : ℝ≥0) :
    HasPDF (unitTurningAngle (correlatedBM D₁ D₂ ρ W) t) P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (ENNReal.measurable_ofReal.comp (measurable_turningAnglePDF hD₁ hD₂ hρ)).aemeasurable
    (hasLaw_unitTurningAngle hW hD₁ hD₂ hρ t)

/-- Almost-everywhere identification of the Lebesgue PDF of `unitTurningAngle` with
`ENNReal.ofReal ∘ turningAnglePDF D₁ D₂ ρ`. -/
theorem pdf_unitTurningAngle_eq (hW : IsIndepPreBrownian W P) {D₁ D₂ ρ : ℝ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (t : ℝ≥0) :
    pdf (unitTurningAngle (correlatedBM D₁ D₂ ρ W) t) P volume =ᵐ[volume]
      fun θ ↦ ENNReal.ofReal (turningAnglePDF D₁ D₂ ρ θ) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (ENNReal.measurable_ofReal.comp (measurable_turningAnglePDF hD₁ hD₂ hρ)).aemeasurable
    (hasLaw_unitTurningAngle hW hD₁ hD₂ hρ t)

/-- `modTurningAngle (correlatedBM D₁ D₂ ρ W) t` has a Lebesgue PDF. -/
theorem hasPDF_modTurningAngle (hW : IsIndepPreBrownian W P) {D₁ D₂ ρ : ℝ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (t : ℝ≥0) :
    HasPDF (modTurningAngle (correlatedBM D₁ D₂ ρ W) t) P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (ENNReal.measurable_ofReal.comp (measurable_turningAnglePDF hD₁ hD₂ hρ)).aemeasurable
    (hasLaw_modTurningAngle hW hD₁ hD₂ hρ t)

/-- Almost-everywhere identification of the Lebesgue PDF of `modTurningAngle` with
`ENNReal.ofReal ∘ turningAnglePDF D₁ D₂ ρ`. -/
theorem pdf_modTurningAngle_eq (hW : IsIndepPreBrownian W P) {D₁ D₂ ρ : ℝ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (t : ℝ≥0) :
    pdf (modTurningAngle (correlatedBM D₁ D₂ ρ W) t) P volume =ᵐ[volume]
      fun θ ↦ ENNReal.ofReal (turningAnglePDF D₁ D₂ ρ θ) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (ENNReal.measurable_ofReal.comp (measurable_turningAnglePDF hD₁ hD₂ hρ)).aemeasurable
    (hasLaw_modTurningAngle hW hD₁ hD₂ hρ t)

end CorrelatedBMLaws

/-- Nonnegativity of `turningAnglePDF`. -/
theorem turningAnglePDF_nonneg {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (θ : ℝ) : 0 ≤ turningAnglePDF D₁ D₂ ρ θ := by
  by_cases hθ : θ ∈ Set.Ioo 0 Real.pi
  · rw [turningAnglePDF_of_mem hθ, turningAngleExplicit_def]
    exact add_nonneg
      (add_nonneg (add_nonneg (diffDensity_nonneg hD₁ hD₂ hρ _) (diffDensity_nonneg hD₁ hD₂ hρ _))
        (diffDensity_nonneg hD₁ hD₂ hρ _))
      (diffDensity_nonneg hD₁ hD₂ hρ _)
  · rw [turningAnglePDF_of_notMem hθ]

/-- Extended-real normalization of `turningAnglePDF`: `∫⁻ θ, ENNReal.ofReal (p_{ϕ̂}(θ)) = 1`. -/
theorem lintegral_turningAnglePDF_eq_one {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    ∫⁻ θ : ℝ, ENNReal.ofReal (turningAnglePDF D₁ D₂ ρ θ) ∂volume = 1 := by
  have h1 : (volume.withDensity (fun θ ↦ ENNReal.ofReal (diffDensity D₁ D₂ ρ θ))) Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      lintegral_diffDensity_eq_one hD₁ hD₂ hρ]
  have h2 : (volume.withDensity (fun θ ↦ ENNReal.ofReal (turningAnglePDF D₁ D₂ ρ θ))) Set.univ =
      1 := by
    rw [← map_modPi_withDensity_diffDensity hD₁ hD₂ hρ,
      Measure.map_apply measurable_modPi MeasurableSet.univ, Set.preimage_univ, h1]
  simpa [withDensity_apply _ MeasurableSet.univ] using h2

/-- Bochner integrability of `turningAnglePDF D₁ D₂ ρ` on `ℝ`. -/
theorem integrable_turningAnglePDF {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) : Integrable (turningAnglePDF D₁ D₂ ρ) volume := by
  have hfin : IsFiniteMeasure
      (volume.withDensity (fun θ ↦ ENNReal.ofReal (turningAnglePDF D₁ D₂ ρ θ))) :=
    ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        lintegral_turningAnglePDF_eq_one hD₁ hD₂ hρ]
      exact ENNReal.one_lt_top⟩
  exact TauCeti.Probability.integrable_of_eq_withDensity rfl
    (measurable_turningAnglePDF hD₁ hD₂ hρ).aemeasurable
    (Filter.Eventually.of_forall (turningAnglePDF_nonneg hD₁ hD₂ hρ))

/-- Bochner normalization of `turningAnglePDF`: `∫ θ, turningAnglePDF D₁ D₂ ρ θ = 1`. -/
theorem integral_turningAnglePDF_eq_one {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    ∫ θ : ℝ, turningAnglePDF D₁ D₂ ρ θ ∂volume = 1 := by
  have hof : ENNReal.ofReal (∫ θ : ℝ, turningAnglePDF D₁ D₂ ρ θ ∂volume) = 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_turningAnglePDF hD₁ hD₂ hρ)
        (Filter.Eventually.of_forall (turningAnglePDF_nonneg hD₁ hD₂ hρ)),
      lintegral_turningAnglePDF_eq_one hD₁ hD₂ hρ]
  have hnn : 0 ≤ ∫ θ : ℝ, turningAnglePDF D₁ D₂ ρ θ ∂volume :=
    integral_nonneg (turningAnglePDF_nonneg hD₁ hD₂ hρ)
  have h1 := congrArg ENNReal.toReal hof
  simpa [ENNReal.toReal_ofReal hnn] using h1

/-- Normalization of `turningAngleExplicit` on `(0, π)`:
`∫ θ in Set.Ioo 0 π, turningAngleExplicit D₁ D₂ ρ θ = 1`. -/
theorem setIntegral_turningAngleExplicit_Ioo_eq_one {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    ∫ θ in Set.Ioo 0 Real.pi, turningAngleExplicit D₁ D₂ ρ θ ∂volume = 1 := by
  have hind : (Set.Ioo 0 Real.pi).indicator (turningAngleExplicit D₁ D₂ ρ) =
      turningAnglePDF D₁ D₂ ρ := by
    ext θ
    by_cases hθ : θ ∈ Set.Ioo 0 Real.pi
    · simp [hθ, turningAnglePDF_of_mem]
    · simp [hθ, turningAnglePDF_of_notMem]
  rw [← integral_indicator measurableSet_Ioo, hind]
  exact integral_turningAnglePDF_eq_one hD₁ hD₂ hρ

end FoldedTurningAngleLaws

/-! ### 3. Isotropic Uniform Law, Stationarity, and Frame Rotation Invariance -/

section IsotropicAndInvariance

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ}

private lemma withDensity_turningAnglePDF_isotropic {D : ℝ} (hD : 0 < D) :
    volume.withDensity (fun θ ↦ ENNReal.ofReal (turningAnglePDF D D 0 θ)) =
      (ENNReal.ofReal Real.pi)⁻¹ • volume.restrict (Set.Ioo 0 Real.pi) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hof : ENNReal.ofReal (1 / Real.pi) = (ENNReal.ofReal Real.pi)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos hpi]
  refine Measure.ext fun s hs ↦ ?_
  rw [withDensity_apply _ hs, smul_apply, Measure.restrict_apply hs, smul_eq_mul,
    ← lintegral_indicator hs]
  have hind : s.indicator (fun θ ↦ ENNReal.ofReal (turningAnglePDF D D 0 θ)) =
      (s ∩ Set.Ioo 0 Real.pi).indicator (fun _ ↦ (ENNReal.ofReal Real.pi)⁻¹) := by
    ext θ
    by_cases hsθ : θ ∈ s
    · by_cases hθ : θ ∈ Set.Ioo 0 Real.pi
      · have hmem : θ ∈ s ∩ Set.Ioo 0 Real.pi := ⟨hsθ, hθ⟩
        rw [Set.indicator_of_mem hsθ, Set.indicator_of_mem hmem,
          turningAnglePDF_of_mem hθ, turningAngleExplicit_isotropic hD hθ, hof]
      · have hnot : θ ∉ s ∩ Set.Ioo 0 Real.pi := fun h ↦ hθ h.2
        rw [Set.indicator_of_mem hsθ, Set.indicator_of_notMem hnot,
          turningAnglePDF_of_notMem hθ, ENNReal.ofReal_zero]
    · have hnot : θ ∉ s ∩ Set.Ioo 0 Real.pi := fun h ↦ hsθ h.1
      rw [Set.indicator_of_notMem hsθ, Set.indicator_of_notMem hnot]
  rw [hind, lintegral_indicator (hs.inter measurableSet_Ioo), setLIntegral_const, mul_comm]

/-- Isotropic uniform turning-angle law (Section 3.2, line 389): when `D₁ = D₂ = D > 0` and
`ρ = 0`, `unitTurningAngle (correlatedBM D D 0 W) t` is uniformly distributed on `(0, π)`. -/
theorem hasLaw_unitTurningAngle_isotropic (hW : IsIndepPreBrownian W P)
    {D : ℝ} (hD : 0 < D) (t : ℝ≥0) :
    HasLaw (unitTurningAngle (correlatedBM D D 0 W) t)
      ((ENNReal.ofReal Real.pi)⁻¹ • volume.restrict (Set.Ioo 0 Real.pi)) P := by
  have hρ0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h := hasLaw_unitTurningAngle hW hD hD hρ0 t
  rwa [withDensity_turningAnglePDF_isotropic hD] at h

/-- Isotropic uniform law for `modTurningAngle (correlatedBM D D 0 W) t` on `(0, π)`. -/
theorem hasLaw_modTurningAngle_isotropic (hW : IsIndepPreBrownian W P)
    {D : ℝ} (hD : 0 < D) (t : ℝ≥0) :
    HasLaw (modTurningAngle (correlatedBM D D 0 W) t)
      ((ENNReal.ofReal Real.pi)⁻¹ • volume.restrict (Set.Ioo 0 Real.pi)) P := by
  have hρ0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h := hasLaw_modTurningAngle hW hD hD hρ0 t
  rwa [withDensity_turningAnglePDF_isotropic hD] at h

/-- Stationarity (time-independence) of the unit-step turning-angle distribution
(Section 3.2, line 334): `ϕ_t` and `ϕ_s` are identically distributed for all `s, t ≥ 0`. -/
theorem map_unitTurningAngle_eq (hW : IsIndepPreBrownian W P) {D₁ D₂ ρ : ℝ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (t s : ℝ≥0) :
    P.map (unitTurningAngle (correlatedBM D₁ D₂ ρ W) t) =
      P.map (unitTurningAngle (correlatedBM D₁ D₂ ρ W) s) := by
  rw [(hasLaw_unitTurningAngle hW hD₁ hD₂ hρ t).map_eq,
    (hasLaw_unitTurningAngle hW hD₁ hD₂ hρ s).map_eq]

/-- Frame-rotation invariance of the turning-angle law (Section 3.2, line 298; Section 5, line 504):
rotating the coordinate system by any angle `ϑ` leaves the law of `unitTurningAngle` equal to
`turningAnglePDF D₁ D₂ ρ` (in contrast to the cross-covariance `rotate_frame_crosscovariance`). -/
theorem hasLaw_unitTurningAngle_planarRot (hW : IsIndepPreBrownian W P) {D₁ D₂ ρ : ℝ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (ϑ : ℝ) (t : ℝ≥0) :
    HasLaw
      (unitTurningAngle (fun s ω ↦ EuclideanGeometry.planarRot ϑ (correlatedBM D₁ D₂ ρ W s ω)) t)
      (volume.withDensity (fun θ ↦ ENNReal.ofReal (turningAnglePDF D₁ D₂ ρ θ))) P := by
  have heq : unitTurningAngle
      (fun s ω ↦ EuclideanGeometry.planarRot ϑ (correlatedBM D₁ D₂ ρ W s ω)) t =
      unitTurningAngle (correlatedBM D₁ D₂ ρ W) t := by
    ext ω
    exact unitTurningAngle_planarRot ϑ (correlatedBM D₁ D₂ ρ W) t ω
  rw [heq]
  exact hasLaw_unitTurningAngle hW hD₁ hD₂ hρ t

/-- Distributional equality of `unitTurningAngle` before and after a planar frame rotation
by angle `ϑ`. -/
theorem map_unitTurningAngle_planarRot (hW : IsIndepPreBrownian W P) {D₁ D₂ ρ : ℝ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (ϑ : ℝ) (t : ℝ≥0) :
    P.map (unitTurningAngle
        (fun s ω ↦ EuclideanGeometry.planarRot ϑ (correlatedBM D₁ D₂ ρ W s ω)) t) =
      P.map (unitTurningAngle (correlatedBM D₁ D₂ ρ W) t) := by
  rw [(hasLaw_unitTurningAngle_planarRot hW hD₁ hD₂ hρ ϑ t).map_eq,
    (hasLaw_unitTurningAngle hW hD₁ hD₂ hρ t).map_eq]

end IsotropicAndInvariance

end Papers.arxiv_2407_06374
