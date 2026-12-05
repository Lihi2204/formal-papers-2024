module

/- Source paper attribution (adapted work):
Authors: Michael Evans.
Title: The Concept of Statistical Evidence: Historical Roots and Current Developments.
Source: https://arxiv.org/abs/2406.05843v1 (arXiv:2406.05843v1, source dated 2024-06-09).
Copyright © 2024 Michael Evans.
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
Disclaimer: provided as-is without warranties (CC BY 4.0 Section 5).
Adaptation: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: no endorsement by the original author or arXiv is implied. -/

public import PaperLib.Statistics.Sufficiency.CochranSampleMean
public import TauCeti.Probability.Distributions.FoldedNormal.Basic

import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# P-Values, Confidence Regions, and the Location Normal Model

Formalization of Section 3 (introduction) and Section 3.1 of Michael Evans,
*The Concept of Statistical Evidence: Historical Roots and Current Developments*
(`Evansarticle.tex`, lines 200–353, `arXiv:2406.05843`),
developing parametric p-values, uniform null calibration under atomless single-distribution
models, confidence regions with unconditional universal frequentist coverage, two-stage sampling
error inflation, and the location normal model including large-sample concentration versus
scientific significance.

## Main declarations

- **Parametric p-values**:
  `Papers.arxiv_2406_05843.pValue`,
  `Papers.arxiv_2406_05843.pValue_def`,
  `Papers.arxiv_2406_05843.pValue_nonneg`,
  `Papers.arxiv_2406_05843.bddAbove_pValue_image`,
  `Papers.arxiv_2406_05843.pValue_le_one`,
  `Papers.arxiv_2406_05843.pValue_mem_Icc`,
  `Papers.arxiv_2406_05843.le_pValue_of_eq`,
  `Papers.arxiv_2406_05843.pValue_antitone_in_stat`,
  `Papers.arxiv_2406_05843.measurable_pValue`,
  `Papers.arxiv_2406_05843.pValue_eq_of_forall_eq`,
  `Papers.arxiv_2406_05843.pValue_eq_of_map_eq`,
  `Papers.arxiv_2406_05843.pValue_id`,
  `Papers.arxiv_2406_05843.pValue_id_eq_map`.
- **Uniform(0, 1) calibration under continuous single null laws**:
  `Papers.arxiv_2406_05843.measureReal_Ici_eq_one_sub_cdf`,
  `Papers.arxiv_2406_05843.map_measureReal_Ici_eq_volume_restrict`,
  `Papers.arxiv_2406_05843.hasLaw_measureReal_Ici_uniform`,
  `Papers.arxiv_2406_05843.hasLaw_survival_comp_uniform`,
  `Papers.arxiv_2406_05843.hasLaw_pValue_uniform_of_map_eq`,
  `Papers.arxiv_2406_05843.measureReal_le_eq_of_hasLaw_uniform`,
  `Papers.arxiv_2406_05843.measureReal_lt_eq_of_hasLaw_uniform`,
  `Papers.arxiv_2406_05843.measureReal_one_sub_le_eq_of_hasLaw_uniform`,
  `Papers.arxiv_2406_05843.measureReal_le_eq_one_sub_le_of_uniform`,
  `Papers.arxiv_2406_05843.measureReal_survival_comp_le_eq_one_sub_le`,
  `Papers.arxiv_2406_05843.measureReal_pValue_le_eq_one_sub_le`.
- **Confidence regions and universal coverage**:
  `Papers.arxiv_2406_05843.confidenceRegion`,
  `Papers.arxiv_2406_05843.confidenceRegion_def`,
  `Papers.arxiv_2406_05843.mem_confidenceRegion_iff`,
  `Papers.arxiv_2406_05843.confidenceRegion_anti`,
  `Papers.arxiv_2406_05843.confidenceRegion_eq_empty_of_one_le`,
  `Papers.arxiv_2406_05843.measurableSet_mem_confidenceRegion`,
  `Papers.arxiv_2406_05843.measureReal_survival_le`,
  `Papers.arxiv_2406_05843.measureReal_mem_confidenceRegion_ge`.
- **Two-stage sampling error inflation**:
  `Papers.arxiv_2406_05843.measureReal_twoStage_gt`.
- **Examples 1 & 2 (location normal model)**:
  `Papers.arxiv_2406_05843.iidNormalSample`,
  `Papers.arxiv_2406_05843.iidNormalSample_def`,
  `Papers.arxiv_2406_05843.instIsProbabilityMeasureIidNormalSample`,
  `Papers.arxiv_2406_05843.locationNormalStat`,
  `Papers.arxiv_2406_05843.locationNormalStat_def`,
  `Papers.arxiv_2406_05843.locationNormalStat_apply`,
  `Papers.arxiv_2406_05843.locationNormalStat_nonneg`,
  `Papers.arxiv_2406_05843.measurable_locationNormalStat`,
  `Papers.arxiv_2406_05843.hasLaw_locationNormalStat_abs_gaussian`,
  `Papers.arxiv_2406_05843.hasLaw_locationNormalStat_foldedNormal`,
  `Papers.arxiv_2406_05843.measureReal_Ici_gaussianReal_map_abs`,
  `Papers.arxiv_2406_05843.pValue_locationNormal`,
  `Papers.arxiv_2406_05843.hasLaw_pValue_locationNormal`,
  `Papers.arxiv_2406_05843.measureReal_pValue_locationNormal_lt_eq`,
  `Papers.arxiv_2406_05843.measureReal_mem_confidenceRegion_locationNormal`,
  `Papers.arxiv_2406_05843.tendsto_measureReal_abs_sampleMean_sub_lt`,
  `Papers.arxiv_2406_05843.tendsto_measureReal_abs_sampleMean_sub_lt_of_dist_lt`,
  `Papers.arxiv_2406_05843.tendsto_measureReal_pValue_locationNormal_lt_one`,
  `Papers.arxiv_2406_05843.tendsto_sampleMean_lt_and_pValue_lt_one`,
  `Papers.arxiv_2406_05843.twoStage_locationNormal_inflation`.

## Source correspondence

Corresponds to `Evansarticle.tex`:

- Section 3 intro (`lines 200–220`): parametric sampling family `P`, interest parameter `Ψ`,
  and fiber `Ψ⁻¹{ψ₀}`.
- Example 1 (`lines 221–234`): `iidNormalSample`.
- Section 3.1 p-value (`lines 236–258`): `pValue` and its API (`pValue_def` through
  `pValue_id_eq_map`).
- Example 2 (`lines 260–270`): `locationNormalStat`, `hasLaw_locationNormalStat_abs_gaussian`,
  `hasLaw_locationNormalStat_foldedNormal`, `measureReal_Ici_gaussianReal_map_abs`,
  `pValue_locationNormal`.
- Uniformity on `(0, 1)` (`lines 281–287`): `hasLaw_measureReal_Ici_uniform`,
  `hasLaw_survival_comp_uniform`, `hasLaw_pValue_uniform_of_map_eq`,
  `measureReal_le_eq_one_sub_le_of_uniform`,
  `measureReal_survival_comp_le_eq_one_sub_le`, `hasLaw_pValue_locationNormal`.
- Statistical vs. scientific significance (`lines 287–310`, where line 288 cites Example 2 as
  "Example 3"): `tendsto_measureReal_abs_sampleMean_sub_lt`,
  `tendsto_measureReal_abs_sampleMean_sub_lt_of_dist_lt`,
  `tendsto_measureReal_pValue_locationNormal_lt_one`,
  `tendsto_sampleMean_lt_and_pValue_lt_one`.
- Two-stage sampling / p-hacking (`lines 312–330`): `measureReal_twoStage_gt`,
  `twoStage_locationNormal_inflation`.
- Confidence regions (`lines 339–352`): `confidenceRegion`, `measureReal_survival_le`,
  `measureReal_mem_confidenceRegion_ge`, `measureReal_mem_confidenceRegion_locationNormal`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2406_05843

/-! ### 1. Parametric Sampling Families and P-Values -/

section PValue

variable {Θ Λ X : Type*} [MeasurableSpace X]

/-- The p-value associated with a parametric sampling family `P : Θ → Measure X`, parameter of
interest `Ψ : Θ → Λ`, and test statistic family `T : Λ → X → ℝ` for testing the null hypothesis
`Ψ θ = ψ₀` at observation `x : X`:
`sup { (P θ).real {y | T ψ₀ x ≤ T ψ₀ y} | Ψ θ = ψ₀ }`. -/
def pValue (P : Θ → Measure X) (Ψ : Θ → Λ) (T : Λ → X → ℝ) (ψ₀ : Λ) (x : X) : ℝ :=
  sSup ((fun θ ↦ (P θ).real {y | T ψ₀ x ≤ T ψ₀ y}) '' {θ | Ψ θ = ψ₀})

/-- Definitional unfolding of `Papers.arxiv_2406_05843.pValue`. -/
theorem pValue_def (P : Θ → Measure X) (Ψ : Θ → Λ) (T : Λ → X → ℝ) (ψ₀ : Λ) (x : X) :
    pValue P Ψ T ψ₀ x =
      sSup ((fun θ ↦ (P θ).real {y | T ψ₀ x ≤ T ψ₀ y}) '' {θ | Ψ θ = ψ₀}) :=
  rfl

/-- Every p-value is nonnegative. -/
theorem pValue_nonneg (P : Θ → Measure X) (Ψ : Θ → Λ) (T : Λ → X → ℝ) (ψ₀ : Λ) (x : X) :
    0 ≤ pValue P Ψ T ψ₀ x :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ measureReal_nonneg

/-- For a family of probability measures, the fiber of tail probabilities defining `pValue` is
bounded above by `1`. -/
theorem bddAbove_pValue_image (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (Ψ : Θ → Λ) (T : Λ → X → ℝ) (ψ₀ : Λ) (x : X) :
    BddAbove ((fun θ ↦ (P θ).real {y | T ψ₀ x ≤ T ψ₀ y}) '' {θ | Ψ θ = ψ₀}) :=
  ⟨1, fun _ ⟨_, _, hr⟩ ↦ hr ▸ measureReal_le_one⟩

/-- For a family of probability measures, every p-value is at most `1`. -/
theorem pValue_le_one (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (Ψ : Θ → Λ) (T : Λ → X → ℝ) (ψ₀ : Λ) (x : X) :
    pValue P Ψ T ψ₀ x ≤ 1 :=
  Real.sSup_le (fun _ ⟨_, _, hr⟩ ↦ hr ▸ measureReal_le_one) zero_le_one

/-- For a family of probability measures, every p-value lies in `[0, 1]`. -/
theorem pValue_mem_Icc (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (Ψ : Θ → Λ) (T : Λ → X → ℝ) (ψ₀ : Λ) (x : X) :
    pValue P Ψ T ψ₀ x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨pValue_nonneg P Ψ T ψ₀ x, pValue_le_one P Ψ T ψ₀ x⟩

/-- Any parameter `θ` in the null fiber `Ψ θ = ψ₀` has tail probability at most `pValue`. -/
theorem le_pValue_of_eq (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (Ψ : Θ → Λ) (T : Λ → X → ℝ) {θ : Θ} {ψ₀ : Λ} (hθ : Ψ θ = ψ₀) (x : X) :
    (P θ).real {y | T ψ₀ x ≤ T ψ₀ y} ≤ pValue P Ψ T ψ₀ x :=
  le_csSup (bddAbove_pValue_image P Ψ T ψ₀ x) ⟨θ, hθ, rfl⟩

private def nullTailSup (P : Θ → Measure X) (Ψ : Θ → Λ) (T : Λ → X → ℝ) (ψ₀ : Λ)
    (t : ℝ) : ℝ :=
  sSup ((fun θ ↦ (P θ).real {y | t ≤ T ψ₀ y}) '' {θ | Ψ θ = ψ₀})

private lemma antitone_nullTailSup (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (Ψ : Θ → Λ) (T : Λ → X → ℝ) (ψ₀ : Λ) :
    Antitone (nullTailSup P Ψ T ψ₀) := by
  intro t₁ t₂ hle
  refine Real.sSup_le ?_ (Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ measureReal_nonneg)
  rintro _ ⟨θ, hθ, rfl⟩
  exact (measureReal_mono fun _ hy ↦ hle.trans hy).trans
    (le_csSup ⟨1, fun _ ⟨_, _, hr⟩ ↦ hr ▸ measureReal_le_one⟩ ⟨θ, hθ, rfl⟩)

/-- The p-value is antitone in the observed value of the test statistic `T ψ₀`. -/
theorem pValue_antitone_in_stat (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (Ψ : Θ → Λ) (T : Λ → X → ℝ) (ψ₀ : Λ) {x₁ x₂ : X} (hle : T ψ₀ x₁ ≤ T ψ₀ x₂) :
    pValue P Ψ T ψ₀ x₂ ≤ pValue P Ψ T ψ₀ x₁ :=
  antitone_nullTailSup P Ψ T ψ₀ hle

/-- If `T ψ₀` is measurable, then `pValue P Ψ T ψ₀` is Borel measurable, being the composition of
an antitone function on `ℝ` with `T ψ₀`. -/
@[fun_prop]
theorem measurable_pValue (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (Ψ : Θ → Λ) (T : Λ → X → ℝ) (ψ₀ : Λ) (hT : Measurable (T ψ₀)) :
    Measurable (pValue P Ψ T ψ₀) := by
  have heq : pValue P Ψ T ψ₀ = nullTailSup P Ψ T ψ₀ ∘ T ψ₀ := rfl
  rw [heq]
  exact (antitone_nullTailSup P Ψ T ψ₀).measurable.comp hT

/-- Single-distribution specialization when every parameter `θ` in the null fiber `Ψ θ = ψ₀`
assigns the same tail probability to `{y | T ψ₀ x ≤ T ψ₀ y}` as `θ₀`. -/
theorem pValue_eq_of_forall_eq (P : Θ → Measure X) (Ψ : Θ → Λ) (T : Λ → X → ℝ)
    {θ₀ : Θ} {ψ₀ : Λ} (hθ₀ : Ψ θ₀ = ψ₀) (x : X)
    (hconst : ∀ θ, Ψ θ = ψ₀ →
      (P θ).real {y | T ψ₀ x ≤ T ψ₀ y} = (P θ₀).real {y | T ψ₀ x ≤ T ψ₀ y}) :
    pValue P Ψ T ψ₀ x = (P θ₀).real {y | T ψ₀ x ≤ T ψ₀ y} := by
  have him :
      (fun θ ↦ (P θ).real {y | T ψ₀ x ≤ T ψ₀ y}) '' {θ | Ψ θ = ψ₀} =
        {(P θ₀).real {y | T ψ₀ x ≤ T ψ₀ y}} := by
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      exact hconst θ hθ
    · rintro rfl
      exact ⟨θ₀, hθ₀, rfl⟩
  rw [pValue_def, him, csSup_singleton]

/-- Single-distribution specialization in pushforward form: if `T ψ₀` is measurable and has the
same pushforward law `(P θ).map (T ψ₀) = (P θ₀).map (T ψ₀)` for every `θ` with `Ψ θ = ψ₀`, then
`pValue P Ψ T ψ₀ x = ((P θ₀).map (T ψ₀)).real (Set.Ici (T ψ₀ x))`. -/
theorem pValue_eq_of_map_eq (P : Θ → Measure X) (Ψ : Θ → Λ) (T : Λ → X → ℝ)
    {θ₀ : Θ} {ψ₀ : Λ} (hθ₀ : Ψ θ₀ = ψ₀) (hT : Measurable (T ψ₀))
    (hconst : ∀ θ, Ψ θ = ψ₀ → (P θ).map (T ψ₀) = (P θ₀).map (T ψ₀)) (x : X) :
    pValue P Ψ T ψ₀ x = ((P θ₀).map (T ψ₀)).real (Set.Ici (T ψ₀ x)) := by
  have htail (θ : Θ) :
      (P θ).real {y | T ψ₀ x ≤ T ψ₀ y} = ((P θ).map (T ψ₀)).real (Set.Ici (T ψ₀ x)) := by
    rw [map_measureReal_apply hT measurableSet_Ici]
    rfl
  rw [pValue_eq_of_forall_eq P Ψ T hθ₀ x (fun θ hθ ↦ by rw [htail θ, htail θ₀, hconst θ hθ]),
    htail θ₀]

/-- When `Ψ = id`, the null fiber at `θ₀` is a singleton `{θ₀}`, so `pValue` reduces directly to
the single tail probability under `P θ₀`. -/
theorem pValue_id (P : Θ → Measure X) (T : Θ → X → ℝ) (θ₀ : Θ) (x : X) :
    pValue P id T θ₀ x = (P θ₀).real {y | T θ₀ x ≤ T θ₀ y} :=
  pValue_eq_of_forall_eq P id T rfl x fun _ hθ ↦ by subst hθ; rfl

/-- Pushforward form of `Papers.arxiv_2406_05843.pValue_id` when `T θ₀` is
measurable. -/
theorem pValue_id_eq_map (P : Θ → Measure X) (T : Θ → X → ℝ) {θ₀ : Θ}
    (hT : Measurable (T θ₀)) (x : X) :
    pValue P id T θ₀ x = ((P θ₀).map (T θ₀)).real (Set.Ici (T θ₀ x)) :=
  pValue_eq_of_map_eq P id T rfl hT (fun _ hθ ↦ by subst hθ; rfl) x

end PValue

/-! ### 2. Uniform(0, 1) Calibration Under a Continuous Single Null Distribution -/

section UniformCalibration

/-- For any atomless probability measure `ν` on `ℝ`, the survival probability `ν.real (Set.Ici t)`
equals `1 - cdf ν t` everywhere on `ℝ`. -/
theorem measureReal_Ici_eq_one_sub_cdf (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (t : ℝ) :
    ν.real (Set.Ici t) = 1 - cdf ν t := by
  rw [← Set.compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio,
    measureReal_congr (Iio_ae_eq_Iic (a := t)), ← cdf_eq_real]

private lemma map_one_sub_volume_restrict_Icc :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun s : ℝ ↦ 1 - s) =
      volume.restrict (Set.Icc (0 : ℝ) 1) := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs,
    Measure.restrict_apply (measurable_const_sub 1 hs),
    Measure.restrict_apply hs]
  have hpre : (fun y : ℝ ↦ 1 - y) ⁻¹' s ∩ Set.Icc 0 1 =
      (fun y : ℝ ↦ 1 - y) ⁻¹' (s ∩ Set.Icc 0 1) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc]
    constructor
    · rintro ⟨hys, hy0, hy1⟩
      exact ⟨hys, by linarith, by linarith⟩
    · rintro ⟨hys, hy0, hy1⟩
      exact ⟨hys, by linarith, by linarith⟩
  rw [hpre]
  exact (volume.measurePreserving_sub_left 1).measure_preimage
    (hs.inter measurableSet_Icc).nullMeasurableSet

/-- Pushing an atomless real probability measure `ν` forward by its survival function
`t ↦ ν.real (Set.Ici t)` yields `volume.restrict (Set.Icc 0 1)` (`Unif(0, 1)`). -/
theorem map_measureReal_Ici_eq_volume_restrict (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] :
    ν.map (fun t : ℝ ↦ ν.real (Set.Ici t)) = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  have hcomp : (fun t : ℝ ↦ ν.real (Set.Ici t)) = (fun s : ℝ ↦ 1 - s) ∘ cdf ν := by
    funext t
    exact measureReal_Ici_eq_one_sub_cdf ν t
  rw [hcomp, ← Measure.map_map (by fun_prop) (cdf ν).mono.measurable,
    Measure.cdf_map_eq_volume_restrict ν, map_one_sub_volume_restrict_Icc]

/-- `HasLaw` form of `map_measureReal_Ici_eq_volume_restrict`: under an atomless probability law
`ν` on `ℝ`, the survival probability `t ↦ ν.real (Set.Ici t)` is uniformly distributed on
`[0, 1]`. -/
theorem hasLaw_measureReal_Ici_uniform (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] :
    HasLaw (fun t : ℝ ↦ ν.real (Set.Ici t)) (volume.restrict (Set.Icc (0 : ℝ) 1)) ν := by
  have hanti : Antitone (fun t : ℝ ↦ ν.real (Set.Ici t)) :=
    fun _ _ hle ↦ measureReal_mono (Set.Ici_subset_Ici.mpr hle)
  exact ⟨hanti.measurable.aemeasurable, map_measureReal_Ici_eq_volume_restrict ν⟩

/-- Under a probability measure `P₀` on `X` and a measurable statistic `T₀ : X → ℝ` whose
pushforward `P₀.map T₀` is atomless, `x ↦ (P₀.map T₀).real (Set.Ici (T₀ x))` has law
`volume.restrict (Set.Icc 0 1)` (`Unif(0, 1)`). -/
theorem hasLaw_survival_comp_uniform {X : Type*} [MeasurableSpace X] (P₀ : Measure X)
    [IsProbabilityMeasure P₀] {T₀ : X → ℝ} (hT₀ : Measurable T₀)
    [NullSingletonClass (P₀.map T₀)] :
    HasLaw (fun x : X ↦ (P₀.map T₀).real (Set.Ici (T₀ x)))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) P₀ :=
  (hasLaw_measureReal_Ici_uniform (P₀.map T₀)).fun_comp ⟨hT₀.aemeasurable, rfl⟩

/-- When a measurable statistic `T ψ₀` has a single atomless pushforward distribution across the
null fiber `Ψ⁻¹{ψ₀}`, the p-value `pValue P Ψ T ψ₀` has law `volume.restrict (Set.Icc 0 1)`
under `P θ₀` for any `θ₀` with `Ψ θ₀ = ψ₀`. -/
theorem hasLaw_pValue_uniform_of_map_eq {Θ Λ X : Type*} [MeasurableSpace X]
    (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (Ψ : Θ → Λ) (T : Λ → X → ℝ) {θ₀ : Θ} {ψ₀ : Λ} (hθ₀ : Ψ θ₀ = ψ₀)
    (hT : Measurable (T ψ₀))
    (hconst : ∀ θ, Ψ θ = ψ₀ → (P θ).map (T ψ₀) = (P θ₀).map (T ψ₀))
    [NullSingletonClass ((P θ₀).map (T ψ₀))] :
    HasLaw (pValue P Ψ T ψ₀) (volume.restrict (Set.Icc (0 : ℝ) 1)) (P θ₀) := by
  have heq :
      pValue P Ψ T ψ₀ = fun x ↦ ((P θ₀).map (T ψ₀)).real (Set.Ici (T ψ₀ x)) := by
    funext x
    exact pValue_eq_of_map_eq P Ψ T hθ₀ hT hconst x
  rw [heq]
  exact hasLaw_survival_comp_uniform (P θ₀) hT

/-- Any random variable with law `volume.restrict (Set.Icc 0 1)` satisfies
`P.real {x | p x ≤ α} = α` for every `α ∈ [0, 1]`. -/
theorem measureReal_le_eq_of_hasLaw_uniform {X : Type*} [MeasurableSpace X] {P : Measure X}
    {p : X → ℝ} (hp : HasLaw p (volume.restrict (Set.Icc (0 : ℝ) 1)) P)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    P.real {x | p x ≤ α} = α := by
  have hpre : {x | p x ≤ α} = p ⁻¹' Set.Iic α := rfl
  have hIic : Set.Iic α ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 α := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun ⟨htα, h0, _⟩ ↦ ⟨h0, htα⟩, fun ⟨h0, htα⟩ ↦ ⟨htα, h0, htα.trans hα.2⟩⟩
  rw [hpre, ← map_measureReal_apply_of_aemeasurable hp.aemeasurable measurableSet_Iic, hp.map_eq,
    measureReal_def, Measure.restrict_apply measurableSet_Iic, ← measureReal_def, hIic,
    Real.volume_real_Icc_of_le hα.1, sub_zero]

/-- Any random variable with law `volume.restrict (Set.Icc 0 1)` satisfies
`P.real {x | p x < α} = α` for every `α ∈ [0, 1]`. -/
theorem measureReal_lt_eq_of_hasLaw_uniform {X : Type*} [MeasurableSpace X] {P : Measure X}
    {p : X → ℝ} (hp : HasLaw p (volume.restrict (Set.Icc (0 : ℝ) 1)) P)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    P.real {x | p x < α} = α := by
  have hpre : {x | p x < α} = p ⁻¹' Set.Iio α := rfl
  have hIio : Set.Iio α ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 α := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    exact ⟨fun ⟨htα, h0, _⟩ ↦ ⟨h0, htα⟩, fun ⟨h0, htα⟩ ↦ ⟨htα, h0, htα.le.trans hα.2⟩⟩
  rw [hpre, ← map_measureReal_apply_of_aemeasurable hp.aemeasurable measurableSet_Iio, hp.map_eq,
    measureReal_def, Measure.restrict_apply measurableSet_Iio, ← measureReal_def, hIio,
    Real.volume_real_Ico_of_le hα.1, sub_zero]

/-- Any random variable with law `volume.restrict (Set.Icc 0 1)` satisfies
`P.real {x | 1 - α ≤ p x} = α` for every `α ∈ [0, 1]`. -/
theorem measureReal_one_sub_le_eq_of_hasLaw_uniform {X : Type*} [MeasurableSpace X] {P : Measure X}
    {p : X → ℝ} (hp : HasLaw p (volume.restrict (Set.Icc (0 : ℝ) 1)) P)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    P.real {x | 1 - α ≤ p x} = α := by
  have hpre : {x | 1 - α ≤ p x} = p ⁻¹' Set.Ici (1 - α) := rfl
  have h1α : 1 - α ≤ 1 := sub_le_self 1 hα.1
  have hIci : Set.Ici (1 - α) ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (1 - α) 1 := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
    exact ⟨fun ⟨ht, _, h1⟩ ↦ ⟨ht, h1⟩, fun ⟨ht, h1⟩ ↦ ⟨ht, (sub_nonneg.mpr hα.2).trans ht, h1⟩⟩
  rw [hpre, ← map_measureReal_apply_of_aemeasurable hp.aemeasurable measurableSet_Ici, hp.map_eq,
    measureReal_def, Measure.restrict_apply measurableSet_Ici, ← measureReal_def, hIci,
    Real.volume_real_Icc_of_le h1α]
  ring

/-- A uniformly distributed p-value on `[0, 1]` assigns equal probability to `{x | p x ≤ α}`
and `{x | 1 - α ≤ p x}` for every `α ∈ [0, 1]`. -/
theorem measureReal_le_eq_one_sub_le_of_uniform {X : Type*} [MeasurableSpace X]
    {P : Measure X} {p : X → ℝ} (hp : HasLaw p (volume.restrict (Set.Icc (0 : ℝ) 1)) P)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    P.real {x | p x ≤ α} = P.real {x | 1 - α ≤ p x} :=
  (measureReal_le_eq_of_hasLaw_uniform hp hα).trans
    (measureReal_one_sub_le_eq_of_hasLaw_uniform hp hα).symm

/-- For a measurable statistic `T₀` with atomless pushforward under a probability measure `P₀`, the
survival p-value `p x = (P₀.map T₀).real (Set.Ici (T₀ x))` satisfies
`P₀.real {x | p x ≤ α} = P₀.real {x | 1 - α ≤ p x}` for every `α ∈ [0, 1]`. -/
theorem measureReal_survival_comp_le_eq_one_sub_le {X : Type*} [MeasurableSpace X]
    (P₀ : Measure X) [IsProbabilityMeasure P₀] {T₀ : X → ℝ} (hT₀ : Measurable T₀)
    [NullSingletonClass (P₀.map T₀)] {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    P₀.real {x | (P₀.map T₀).real (Set.Ici (T₀ x)) ≤ α} =
      P₀.real {x | 1 - α ≤ (P₀.map T₀).real (Set.Ici (T₀ x))} :=
  measureReal_le_eq_one_sub_le_of_uniform (hasLaw_survival_comp_uniform P₀ hT₀) hα

/-- Under a single atomless null distribution for `T ψ₀` across `Ψ⁻¹{ψ₀}`, the p-value assigns
equal probabilities to `{x | pValue P Ψ T ψ₀ x ≤ α}` and `{x | 1 - α ≤ pValue P Ψ T ψ₀ x}` for
every `α ∈ [0, 1]`. -/
theorem measureReal_pValue_le_eq_one_sub_le {Θ Λ X : Type*} [MeasurableSpace X]
    (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (Ψ : Θ → Λ) (T : Λ → X → ℝ) {θ₀ : Θ} {ψ₀ : Λ} (hθ₀ : Ψ θ₀ = ψ₀)
    (hT : Measurable (T ψ₀))
    (hconst : ∀ θ, Ψ θ = ψ₀ → (P θ).map (T ψ₀) = (P θ₀).map (T ψ₀))
    [NullSingletonClass ((P θ₀).map (T ψ₀))] {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (P θ₀).real {x | pValue P Ψ T ψ₀ x ≤ α} =
      (P θ₀).real {x | 1 - α ≤ pValue P Ψ T ψ₀ x} :=
  measureReal_le_eq_one_sub_le_of_uniform
    (hasLaw_pValue_uniform_of_map_eq P Ψ T hθ₀ hT hconst) hα

end UniformCalibration

/-! ### 3. Confidence Regions and Universal Coverage -/

section ConfidenceRegions

variable {Θ Λ X : Type*} [MeasurableSpace X]

/-- The `(1 - α)`-confidence region obtained by inverting a family of p-values:
`confidenceRegion P Ψ T α x = {ψ₀ : Λ | α < pValue P Ψ T ψ₀ x}`. -/
def confidenceRegion (P : Θ → Measure X) (Ψ : Θ → Λ) (T : Λ → X → ℝ) (α : ℝ) (x : X) :
    Set Λ :=
  {ψ₀ : Λ | α < pValue P Ψ T ψ₀ x}

/-- Definitional unfolding of `Papers.arxiv_2406_05843.confidenceRegion`. -/
theorem confidenceRegion_def (P : Θ → Measure X) (Ψ : Θ → Λ) (T : Λ → X → ℝ) (α : ℝ) (x : X) :
    confidenceRegion P Ψ T α x = {ψ₀ : Λ | α < pValue P Ψ T ψ₀ x} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2406_05843.confidenceRegion`. -/
@[simp, grind =]
theorem mem_confidenceRegion_iff {P : Θ → Measure X} {Ψ : Θ → Λ} {T : Λ → X → ℝ}
    {α : ℝ} {x : X} {ψ₀ : Λ} :
    ψ₀ ∈ confidenceRegion P Ψ T α x ↔ α < pValue P Ψ T ψ₀ x :=
  Iff.rfl

/-- Antitonicity of `confidenceRegion` in the cutoff level `α`. -/
theorem confidenceRegion_anti (P : Θ → Measure X) (Ψ : Θ → Λ) (T : Λ → X → ℝ)
    {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (x : X) :
    confidenceRegion P Ψ T α₂ x ⊆ confidenceRegion P Ψ T α₁ x :=
  fun _ hψ ↦ lt_of_le_of_lt hα (mem_confidenceRegion_iff.mp hψ)

/-- For any cutoff `α ≥ 1` under a probability sampling family, the confidence region is empty. -/
theorem confidenceRegion_eq_empty_of_one_le (P : Θ → Measure X)
    [∀ θ, IsProbabilityMeasure (P θ)] (Ψ : Θ → Λ) (T : Λ → X → ℝ)
    {α : ℝ} (hα : 1 ≤ α) (x : X) :
    confidenceRegion P Ψ T α x = ∅ :=
  Set.eq_empty_of_forall_notMem fun ψ₀ hψ ↦
    not_lt_of_ge ((pValue_le_one P Ψ T ψ₀ x).trans hα) (mem_confidenceRegion_iff.mp hψ)

/-- Measurability of the coverage event `{x | ψ₀ ∈ confidenceRegion P Ψ T α x}` whenever `T ψ₀`
is measurable. -/
theorem measurableSet_mem_confidenceRegion (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (Ψ : Θ → Λ) (T : Λ → X → ℝ) {ψ₀ : Λ} (hT : Measurable (T ψ₀)) (α : ℝ) :
    MeasurableSet {x : X | ψ₀ ∈ confidenceRegion P Ψ T α x} :=
  measurableSet_lt measurable_const (measurable_pValue P Ψ T ψ₀ hT)

/-- **Universal survival super-uniformity** without atomlessness: for every probability measure
`μ` on `ℝ` and every `α ≥ 0`, `μ.real {y : ℝ | μ.real (Set.Ici y) ≤ α} ≤ α`. -/
theorem measureReal_survival_le (μ : Measure ℝ) [IsProbabilityMeasure μ] {α : ℝ}
    (hα : 0 ≤ α) :
    μ.real {y : ℝ | μ.real (Set.Ici y) ≤ α} ≤ α := by
  let S : Set ℝ := {y : ℝ | μ.real (Set.Ici y) ≤ α}
  change μ.real S ≤ α
  have hupper : ∀ ⦃y z : ℝ⦄, y ∈ S → y ≤ z → z ∈ S := fun y z hy hyz ↦
    (measureReal_mono (Set.Ici_subset_Ici.mpr hyz)).trans hy
  by_cases hSne : S.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hSne, measureReal_empty]
    exact hα
  by_cases hα1 : 1 ≤ α
  · exact measureReal_le_one.trans hα1
  have hα_lt : α < 1 := lt_of_not_ge hα1
  have hbdd : BddBelow S := by
    obtain ⟨a, ha⟩ := eventually_atBot.mp
      ((tendsto_cdf_atBot μ).eventually (eventually_lt_nhds (sub_pos.mpr hα_lt)))
    refine ⟨a, fun z hz ↦ ?_⟩
    by_contra hza
    have ha_mem : a ∈ S := hupper hz (not_le.mp hza).le
    have hcdf : cdf μ a < 1 - α := ha a le_rfl
    have hIio : μ.real (Set.Iio a) ≤ cdf μ a := by
      rw [cdf_eq_real]
      exact measureReal_mono Set.Iio_subset_Iic_self
    have hIci : 1 - cdf μ a ≤ μ.real (Set.Ici a) := by
      rw [← Set.compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]
      linarith
    have ha_le : μ.real (Set.Ici a) ≤ α := ha_mem
    linarith
  let q : ℝ := sInf S
  by_cases hq : q ∈ S
  · have hSq : S = Set.Ici q := by
      ext y
      exact ⟨fun hy ↦ csInf_le hbdd hy, fun hy ↦ hupper hq hy⟩
    rw [hSq]
    exact hq
  · have hSq : S = Set.Ioi q := by
      ext y
      constructor
      · intro hy
        refine lt_of_le_of_ne (csInf_le hbdd hy) ?_
        rintro rfl
        exact hq hy
      · intro hy
        obtain ⟨z, hz, hzy⟩ := exists_lt_of_csInf_lt hSne hy
        exact hupper hz hzy.le
    have hIoi : Set.Ioi q = ⋃ n : ℕ, Set.Ici (q + 1 / ((n : ℝ) + 1)) := by
      ext y
      simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ici]
      constructor
      · intro hy
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hy)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    let A : ℕ → Set ℝ := fun n ↦ Set.Ici (q + 1 / ((n : ℝ) + 1))
    have hA_mono : Monotone A := by
      intro m n hmn y hy
      have hdiv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)
      exact le_trans (by linarith) hy
    have htend_en : Tendsto (fun n : ℕ ↦ μ (A n)) atTop (𝓝 (μ (⋃ n : ℕ, A n))) :=
      tendsto_measure_iUnion_atTop hA_mono
    have htend : Tendsto (fun n : ℕ ↦ μ.real (A n)) atTop (𝓝 (μ.real (⋃ n : ℕ, A n))) :=
      (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp htend_en
    have hbound : ∀ n : ℕ, μ.real (A n) ≤ α := by
      intro n
      have hmem : q + 1 / ((n : ℝ) + 1) ∈ S := by
        rw [hSq]
        exact lt_add_of_pos_right q (by positivity)
      exact hmem
    rw [hSq, hIoi]
    exact le_of_tendsto htend (Eventually.of_forall hbound)

/-- **Universal coverage of p-value confidence regions**: for every sampling family of
probability measures `P : Θ → Measure X`, parameter `θ : Θ`, test statistic `T` measurable at
`Ψ θ`, and cutoff `α ≥ 0`, the region `confidenceRegion P Ψ T α` covers `Ψ θ` with probability at
least `1 - α` under `P θ` (with no atomlessness assumption). -/
theorem measureReal_mem_confidenceRegion_ge (P : Θ → Measure X)
    [∀ θ, IsProbabilityMeasure (P θ)] (Ψ : Θ → Λ) (T : Λ → X → ℝ) (θ : Θ)
    (hT : Measurable (T (Ψ θ))) {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ (P θ).real {x : X | Ψ θ ∈ confidenceRegion P Ψ T α x} := by
  let μ : Measure ℝ := (P θ).map (T (Ψ θ))
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  have hcompl :
      {x : X | Ψ θ ∈ confidenceRegion P Ψ T α x}ᶜ =
        {x : X | pValue P Ψ T (Ψ θ) x ≤ α} := by
    ext x
    simp [confidenceRegion_def, not_lt]
  have hsub :
      {x : X | pValue P Ψ T (Ψ θ) x ≤ α} ⊆
        T (Ψ θ) ⁻¹' {y : ℝ | μ.real (Set.Ici y) ≤ α} := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx ⊢
    have hle : μ.real (Set.Ici (T (Ψ θ) x)) ≤ pValue P Ψ T (Ψ θ) x := by
      have heq : μ.real (Set.Ici (T (Ψ θ) x)) = (P θ).real {y | T (Ψ θ) x ≤ T (Ψ θ) y} := by
        rw [map_measureReal_apply hT measurableSet_Ici]
        rfl
      rw [heq]
      exact le_pValue_of_eq P Ψ T rfl x
    exact hle.trans hx
  have hmeas_cov : MeasurableSet {x : X | Ψ θ ∈ confidenceRegion P Ψ T α x} :=
    measurableSet_mem_confidenceRegion P Ψ T hT α
  have hanti_surv : Antitone (fun y : ℝ ↦ μ.real (Set.Ici y)) :=
    fun _ _ hyz ↦ measureReal_mono (Set.Ici_subset_Ici.mpr hyz)
  have hmeas_surv : MeasurableSet {y : ℝ | μ.real (Set.Ici y) ≤ α} :=
    measurableSet_le hanti_surv.measurable measurable_const
  have hle_α :
      (P θ).real {x : X | pValue P Ψ T (Ψ θ) x ≤ α} ≤ α := by
    calc
      (P θ).real {x : X | pValue P Ψ T (Ψ θ) x ≤ α}
          ≤ (P θ).real (T (Ψ θ) ⁻¹' {y : ℝ | μ.real (Set.Ici y) ≤ α}) :=
        measureReal_mono hsub
      _ = μ.real {y : ℝ | μ.real (Set.Ici y) ≤ α} :=
        (map_measureReal_apply hT hmeas_surv).symm
      _ ≤ α := measureReal_survival_le μ hα
  calc
    1 - α ≤ 1 - (P θ).real {x : X | pValue P Ψ T (Ψ θ) x ≤ α} := by linarith
    _ = 1 - (P θ).real ({x : X | Ψ θ ∈ confidenceRegion P Ψ T α x}ᶜ) := by rw [hcompl]
    _ = (P θ).real {x : X | Ψ θ ∈ confidenceRegion P Ψ T α x} := by
      rw [probReal_compl_eq_one_sub hmeas_cov]
      ring

end ConfidenceRegions

/-! ### 4. Two-Stage Sampling and P-Hacking Error Inflation -/

section TwoStageSampling

/-- **Two-stage sampling error inflation**: if a measurable stage-1 rejection event `A` has
probability `α` under a finite measure `P` and the stage-2 discovery event `Aᶜ ∩ B` has positive
probability, then the combined rejection probability satisfies
`P.real (A ∪ B) = P.real A + P.real (Aᶜ ∩ B)` and strictly exceeds `α`. -/
theorem measureReal_twoStage_gt {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsFiniteMeasure P] {A B : Set X} (hA : MeasurableSet A)
    {α : ℝ} (hPA : P.real A = α) (hPB : 0 < P.real (Aᶜ ∩ B)) :
    P.real (A ∪ B) = P.real A + P.real (Aᶜ ∩ B) ∧ α < P.real (A ∪ B) := by
  have hunion_eq : A ∪ B = A ∪ (Aᶜ ∩ B) := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
    tauto
  have hunion : P.real (A ∪ B) = P.real A + P.real (Aᶜ ∩ B) := by
    rw [hunion_eq]
    exact measureReal_union' (disjoint_compl_right.mono_right Set.inter_subset_left) hA
  exact ⟨hunion, by linarith⟩

end TwoStageSampling

/-! ### 5. Examples 1 & 2: Location Normal Model and Concentration -/

section LocationNormal

/-- The i.i.d. `n`-sample location normal sampling measure with mean `μ` and standard deviation
parameter `σ₀` (with variance `(σ₀ ^ 2).toNNReal`). -/
def iidNormalSample (n : ℕ) (μ σ₀ : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ gaussianReal μ (σ₀ ^ 2).toNNReal

/-- Definitional unfolding of `Papers.arxiv_2406_05843.iidNormalSample`. -/
theorem iidNormalSample_def (n : ℕ) (μ σ₀ : ℝ) :
    iidNormalSample n μ σ₀ = Measure.pi fun _ : Fin n ↦ gaussianReal μ (σ₀ ^ 2).toNNReal :=
  rfl

/-- Every `iidNormalSample n μ σ₀` is a probability measure. -/
instance instIsProbabilityMeasureIidNormalSample (n : ℕ) (μ σ₀ : ℝ) :
    IsProbabilityMeasure (iidNormalSample n μ σ₀) := by
  rw [iidNormalSample_def]
  infer_instance

/-- The location normal test statistic `T_{μ₀}(x) = √n * |sampleMean x - μ₀| / σ₀`. -/
def locationNormalStat (n : ℕ) (σ₀ μ₀ : ℝ) (x : Fin n → ℝ) : ℝ :=
  √(n : ℝ) * |sampleMean x - μ₀| / σ₀

/-- Definitional unfolding of `Papers.arxiv_2406_05843.locationNormalStat`. -/
theorem locationNormalStat_def (n : ℕ) (σ₀ μ₀ : ℝ) :
    locationNormalStat n σ₀ μ₀ = fun x ↦ √(n : ℝ) * |sampleMean x - μ₀| / σ₀ :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2406_05843.locationNormalStat`. -/
@[simp, grind =]
theorem locationNormalStat_apply (n : ℕ) (σ₀ μ₀ : ℝ) (x : Fin n → ℝ) :
    locationNormalStat n σ₀ μ₀ x = √(n : ℝ) * |sampleMean x - μ₀| / σ₀ :=
  rfl

/-- Nonnegativity of `locationNormalStat` when `0 ≤ σ₀`. -/
theorem locationNormalStat_nonneg {σ₀ : ℝ} (hσ : 0 ≤ σ₀) (n : ℕ) (μ₀ : ℝ) (x : Fin n → ℝ) :
    0 ≤ locationNormalStat n σ₀ μ₀ x := by
  rw [locationNormalStat_apply]
  positivity

/-- Measurability of `locationNormalStat n σ₀ μ₀`. -/
@[fun_prop]
theorem measurable_locationNormalStat (n : ℕ) (σ₀ μ₀ : ℝ) :
    Measurable (locationNormalStat n σ₀ μ₀) := by
  have hm : Measurable (sampleMean : (Fin n → ℝ) → ℝ) := by
    rw [sampleMean_def]
    fun_prop
  rw [locationNormalStat_def]
  fun_prop

private lemma hasLaw_sampleMean_iidNormalSample {n : ℕ} (hn : 0 < n) (μ : ℝ)
    {σ₀ : ℝ} (hσ : 0 < σ₀) :
    HasLaw (sampleMean : (Fin n → ℝ) → ℝ)
      (gaussianReal μ (σ₀ ^ 2 / n).toNNReal) (iidNormalSample n μ σ₀) := by
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hpi : iidNormalSample n μ σ₀ =
      Measure.pi fun _ : Fin n ↦ gaussianReal μ ⟨σ₀ ^ 2, sq_nonneg σ₀⟩ := by
    rw [iidNormalSample_def]
    congr 1
    funext _
    congr 1
    exact Real.toNNReal_of_nonneg (sq_nonneg σ₀)
  have hvar : (σ₀ ^ 2 / (n : ℝ)).toNNReal = ⟨σ₀ ^ 2 / n, by positivity⟩ :=
    Real.toNNReal_of_nonneg (by positivity)
  rw [hpi, hvar]
  simpa [Fintype.card_fin] using hasLaw_sampleMean_pi_gaussianReal (ι := Fin n) μ hσ

private lemma hasLaw_zStat_locationNormal {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ : 0 < σ₀) (μ₀ : ℝ) :
    HasLaw (fun x : Fin n → ℝ ↦ (√(n : ℝ) / σ₀) * (sampleMean x - μ₀))
      (gaussianReal 0 1) (iidNormalSample n μ₀ σ₀) := by
  have hmean := hasLaw_sampleMean_iidNormalSample hn μ₀ hσ
  let v : ℝ≥0 := (σ₀ ^ 2 / n).toNNReal
  have hmap :
      (gaussianReal μ₀ v).map (fun m : ℝ ↦ (√(n : ℝ) / σ₀) * (m - μ₀)) = gaussianReal 0 1 := by
    have hlin : (fun m : ℝ ↦ (√(n : ℝ) / σ₀) * (m - μ₀)) =
        fun m ↦ -(√(n : ℝ) / σ₀) * μ₀ + (√(n : ℝ) / σ₀) * m := by
      funext m
      ring
    rw [hlin, TauCeti.Probability.gaussianReal_map_const_add_const_mul μ₀ v
      (-(√(n : ℝ) / σ₀) * μ₀) (√(n : ℝ) / σ₀)]
    refine congrArg₂ gaussianReal (by ring) ?_
    apply NNReal.coe_injective
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hv : (v : ℝ) = σ₀ ^ 2 / n := Real.coe_toNNReal _ (by positivity)
    change (√(n : ℝ) / σ₀) ^ 2 * (v : ℝ) = 1
    rw [hv, div_pow, Real.sq_sqrt hn_pos.le]
    field_simp [hσ.ne', hn_pos.ne']
  exact (HasLaw.mk (by fun_prop) hmap).fun_comp hmean

/-- Under `iidNormalSample n μ₀ σ₀` (`0 < n`, `0 < σ₀`), the location normal test statistic
`locationNormalStat n σ₀ μ₀` has the folded standard normal distribution
`(gaussianReal 0 1).map (|·|)`. -/
theorem hasLaw_locationNormalStat_abs_gaussian {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ : 0 < σ₀)
    (μ₀ : ℝ) :
    HasLaw (locationNormalStat n σ₀ μ₀) ((gaussianReal 0 1).map (|·|))
      (iidNormalSample n μ₀ σ₀) := by
  have heq :
      locationNormalStat n σ₀ μ₀ =
        fun x ↦ |(√(n : ℝ) / σ₀) * (sampleMean x - μ₀)| := by
    funext x
    rw [locationNormalStat_apply, abs_mul, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hσ.le)]
    ring
  rw [heq]
  exact (HasLaw.mk continuous_abs.measurable.aemeasurable rfl).fun_comp
    (hasLaw_zStat_locationNormal hn hσ μ₀)

/-- Under `iidNormalSample n μ₀ σ₀` (`0 < n`, `0 < σ₀`), the location normal test statistic
`locationNormalStat n σ₀ μ₀` has law `foldedNormalMeasure 0 1`. -/
theorem hasLaw_locationNormalStat_foldedNormal {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ : 0 < σ₀)
    (μ₀ : ℝ) :
    HasLaw (locationNormalStat n σ₀ μ₀) (TauCeti.Probability.foldedNormalMeasure 0 1)
      (iidNormalSample n μ₀ σ₀) := by
  have hfold : (gaussianReal (0 : ℝ) 1).map (|·|) =
      TauCeti.Probability.foldedNormalMeasure 0 1 := by
    simpa using TauCeti.Probability.gaussianReal_map_abs_eq_foldedNormalMeasure (0 : ℝ) one_ne_zero
  rw [← hfold]
  exact hasLaw_locationNormalStat_abs_gaussian hn hσ μ₀

/-- For `0 ≤ t`, the survival probability of the folded standard normal law at `t` equals
`2 * (1 - cdf (gaussianReal 0 1) t)`. -/
theorem measureReal_Ici_gaussianReal_map_abs {t : ℝ} (ht : 0 ≤ t) :
    ((gaussianReal 0 1).map (|·|)).real (Set.Ici t) = 2 * (1 - cdf (gaussianReal 0 1) t) := by
  have hfold : (gaussianReal (0 : ℝ) 1).map (|·|) =
      TauCeti.Probability.foldedNormalMeasure 0 1 := by
    simpa using TauCeti.Probability.gaussianReal_map_abs_eq_foldedNormalMeasure (0 : ℝ) one_ne_zero
  have _ : NullSingletonClass ((gaussianReal (0 : ℝ) 1).map (|·|)) := by
    rw [hfold]
    infer_instance
  have _ : NullSingletonClass (gaussianReal (0 : ℝ) 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  rw [measureReal_Ici_eq_one_sub_cdf, Measure.cdf_map_abs_of_nonneg (gaussianReal 0 1) ht,
    measureReal_congr (Iio_ae_eq_Iic (a := -t)), ← cdf_eq_real,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  ring

/-- **Exact location normal p-value formula**: for `0 < n` and `0 < σ₀`,
`pValue (fun μ ↦ iidNormalSample n μ σ₀) id (locationNormalStat n σ₀) μ₀ x` equals
`2 * (1 - cdf (gaussianReal 0 1) (√(n : ℝ) * |sampleMean x - μ₀| / σ₀))`. -/
theorem pValue_locationNormal {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ : 0 < σ₀)
    (μ₀ : ℝ) (x : Fin n → ℝ) :
    pValue (fun μ ↦ iidNormalSample n μ σ₀) id (locationNormalStat n σ₀) μ₀ x =
      2 * (1 - cdf (gaussianReal 0 1) (√(n : ℝ) * |sampleMean x - μ₀| / σ₀)) := by
  rw [pValue_id_eq_map _ _ (measurable_locationNormalStat n σ₀ μ₀),
    (hasLaw_locationNormalStat_abs_gaussian hn hσ μ₀).map_eq,
    measureReal_Ici_gaussianReal_map_abs (locationNormalStat_nonneg hσ.le n μ₀ x),
    locationNormalStat_apply]

/-- Under `H₀ : μ = μ₀` (`0 < n`, `0 < σ₀`), the location normal p-value has the uniform
distribution on `[0, 1]`. -/
theorem hasLaw_pValue_locationNormal {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ : 0 < σ₀) (μ₀ : ℝ) :
    HasLaw (pValue (fun μ ↦ iidNormalSample n μ σ₀) id (locationNormalStat n σ₀) μ₀)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (iidNormalSample n μ₀ σ₀) := by
  have hmap : (iidNormalSample n μ₀ σ₀).map (locationNormalStat n σ₀ μ₀) =
      TauCeti.Probability.foldedNormalMeasure 0 1 :=
    (hasLaw_locationNormalStat_foldedNormal hn hσ μ₀).map_eq
  have _ : NullSingletonClass ((iidNormalSample n μ₀ σ₀).map (locationNormalStat n σ₀ μ₀)) := by
    rw [hmap]
    infer_instance
  exact hasLaw_pValue_uniform_of_map_eq (fun μ ↦ iidNormalSample n μ σ₀) id
    (locationNormalStat n σ₀) rfl (measurable_locationNormalStat n σ₀ μ₀)
    (fun _ hμ ↦ by subst hμ; rfl)

/-- Under the exact null `μ = μ₀` (`0 < n`, `0 < σ₀`), the location normal p-value falls below
any level `α ∈ [0, 1]` with probability `α`. -/
theorem measureReal_pValue_locationNormal_lt_eq {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ : 0 < σ₀)
    (μ₀ : ℝ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (iidNormalSample n μ₀ σ₀).real
        {x | pValue (fun μ ↦ iidNormalSample n μ σ₀) id (locationNormalStat n σ₀) μ₀ x < α} =
      α :=
  measureReal_lt_eq_of_hasLaw_uniform (hasLaw_pValue_locationNormal hn hσ μ₀) hα

/-- Coverage of the location normal `(1 - α)`-confidence region for every `α ≥ 0`. -/
theorem measureReal_mem_confidenceRegion_locationNormal (n : ℕ) (σ₀ μ₀ : ℝ)
    {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ (iidNormalSample n μ₀ σ₀).real
      {x | μ₀ ∈ confidenceRegion (fun μ ↦ iidNormalSample n μ σ₀) id
        (locationNormalStat n σ₀) α x} :=
  measureReal_mem_confidenceRegion_ge (fun μ ↦ iidNormalSample n μ σ₀) id
    (locationNormalStat n σ₀) μ₀ (measurable_locationNormalStat n σ₀ μ₀) hα

/-- **Large-`n` concentration of the sample mean**: for any `μ₀`, `σ₀ > 0`, and `δ > 0`, the
probability under `iidNormalSample n μ₀ σ₀` that `|sampleMean x - μ₀| < δ` converges to `1` as
`n → ∞`. -/
theorem tendsto_measureReal_abs_sampleMean_sub_lt (μ₀ : ℝ) {σ₀ : ℝ} (hσ : 0 < σ₀)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (iidNormalSample n μ₀ σ₀).real {x | |sampleMean x - μ₀| < δ})
      atTop (𝓝 1) := by
  have hsqrt : Tendsto (fun n : ℕ ↦ √(n : ℝ) * δ / σ₀) atTop atTop :=
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const hδ).atTop_div_const
      hσ
  have hcdf_lim :
      Tendsto (fun n : ℕ ↦ 2 * cdf (gaussianReal 0 1) (√(n : ℝ) * δ / σ₀) - 1)
        atTop (𝓝 1) := by
    have h1 := (((tendsto_cdf_atTop (gaussianReal 0 1)).comp hsqrt).const_mul 2).sub_const 1
    simpa only [Function.comp_apply, mul_one, show (2 : ℝ) - 1 = 1 by norm_num] using h1
  refine hcdf_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hmean := hasLaw_sampleMean_iidNormalSample hn μ₀ hσ
  have hpre :
      {x : Fin n → ℝ | |sampleMean x - μ₀| < δ} =
        sampleMean ⁻¹' Set.Ioo (μ₀ - δ) (μ₀ + δ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioo, abs_sub_lt_iff]
    constructor <;> intro h <;> constructor <;> linarith
  let v : ℝ≥0 := (σ₀ ^ 2 / n).toNNReal
  have hv_coe : (v : ℝ) = σ₀ ^ 2 / n := Real.coe_toNNReal _ (by positivity)
  have hv0 : v ≠ 0 := by
    rw [← NNReal.coe_ne_zero, hv_coe]
    positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_div : √(σ₀ ^ 2 / n) = σ₀ / √(n : ℝ) := by
    rw [Real.sqrt_div (sq_nonneg σ₀), Real.sqrt_sq hσ.le]
  have hr_eq : (μ₀ + δ - μ₀) / √(v : ℝ) = √(n : ℝ) * δ / σ₀ := by
    rw [hv_coe, hsqrt_div]
    field_simp [hσ.ne', (Real.sqrt_pos.mpr hn_pos).ne']
    ring
  have hl_eq : (μ₀ - δ - μ₀) / √(v : ℝ) = -(√(n : ℝ) * δ / σ₀) := by
    rw [hv_coe, hsqrt_div]
    field_simp [hσ.ne', (Real.sqrt_pos.mpr hn_pos).ne']
    ring
  rw [hpre, ← map_measureReal_apply_of_aemeasurable hmean.aemeasurable measurableSet_Ioo,
    hmean.map_eq,
    TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one μ₀ hv0
      (by linarith) Subset.rfl Set.Ioo_subset_Icc_self,
    hr_eq, hl_eq, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  ring

/-- Concentration of `sampleMean` inside `(μ₀ - δ, μ₀ + δ)` whenever the true mean `μ` satisfies
`|μ - μ₀| < δ` and `0 < σ₀`. -/
theorem tendsto_measureReal_abs_sampleMean_sub_lt_of_dist_lt {μ μ₀ σ₀ δ : ℝ}
    (hσ : 0 < σ₀) (hδ : |μ - μ₀| < δ) :
    Tendsto (fun n : ℕ ↦ (iidNormalSample n μ σ₀).real {x | |sampleMean x - μ₀| < δ})
      atTop (𝓝 1) := by
  have hε : 0 < δ - |μ - μ₀| := sub_pos.mpr hδ
  have hconc := tendsto_measureReal_abs_sampleMean_sub_lt μ hσ hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hconc tendsto_const_nhds ?_ ?_
  · intro n
    refine measureReal_mono fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have htri : |sampleMean x - μ₀| ≤ |sampleMean x - μ| + |μ - μ₀| := by
      calc
        |sampleMean x - μ₀| = |(sampleMean x - μ) + (μ - μ₀)| := by ring_nf
        _ ≤ |sampleMean x - μ| + |μ - μ₀| := abs_add_le _ _
    linarith
  · intro n
    exact measureReal_le_one

/-- **Statistical vs. scientific significance (rejection probability)**: if `μ ≠ μ₀` (even when
`|μ - μ₀| < δ` is scientifically negligible) and `0 < σ₀`, then for every cutoff `α ∈ (0, 1)` the
probability under `iidNormalSample n μ σ₀` of rejecting `H₀ : μ = μ₀` converges to `1` as
`n → ∞`. -/
theorem tendsto_measureReal_pValue_locationNormal_lt_one {μ μ₀ σ₀ α : ℝ}
    (hσ : 0 < σ₀) (hμ : μ ≠ μ₀) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ (iidNormalSample n μ σ₀).real
        {x | pValue (fun m ↦ iidNormalSample n m σ₀) id (locationNormalStat n σ₀) μ₀ x < α})
      atTop (𝓝 1) := by
  have hr : 0 < |μ - μ₀| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr hμ))
  have hconc := tendsto_measureReal_abs_sampleMean_sub_lt μ hσ hr
  obtain ⟨C, hC⟩ := eventually_atTop.mp
    ((tendsto_cdf_atTop (gaussianReal 0 1)).eventually
      (eventually_gt_nhds (show (1 - α / 2) < 1 by linarith [hα.1])))
  have hsqrt : Tendsto (fun n : ℕ ↦ √(n : ℝ) * (|μ - μ₀| / 2) / σ₀) atTop atTop :=
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const hr).atTop_div_const
      hσ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsqrt.eventually (eventually_ge_atTop C))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hconc tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one ((le_max_right N 1).trans hn)
  have hnN : N ≤ n := (le_max_left N 1).trans hn
  refine measureReal_mono fun x hx ↦ ?_
  simp only [Set.mem_ofPred_eq] at hx ⊢
  have hdist : |μ - μ₀| / 2 < |sampleMean x - μ₀| := by
    have htri : |μ - μ₀| ≤ |sampleMean x - μ₀| + |sampleMean x - μ| := by
      calc
        |μ - μ₀| = |(sampleMean x - μ₀) - (sampleMean x - μ)| := by ring_nf
        _ ≤ |sampleMean x - μ₀| + |sampleMean x - μ| := abs_sub _ _
    linarith
  have hstat : C ≤ √(n : ℝ) * |sampleMean x - μ₀| / σ₀ := by
    calc
      C ≤ √(n : ℝ) * (|μ - μ₀| / 2) / σ₀ := hN n hnN
      _ ≤ √(n : ℝ) * |sampleMean x - μ₀| / σ₀ := by
        gcongr
  rw [pValue_locationNormal hn_pos hσ μ₀ x]
  linarith [hC _ hstat]

/-- **Simultaneous concentration within scientific accuracy and p-value rejection**: when the true
mean `μ` differs from `μ₀` by less than the scientific significance threshold `δ`
(`μ ≠ μ₀` and `|μ - μ₀| < δ`), for every `α ∈ (0, 1)` the probability under
`iidNormalSample n μ σ₀` that simultaneously `|sampleMean x - μ₀| < δ` (data confirm `H₀` is
effectively true) and `pValue ... μ₀ x < α` (the p-value rejects `H₀`) converges to `1` as
`n → ∞`. -/
theorem tendsto_sampleMean_lt_and_pValue_lt_one
    {μ μ₀ σ₀ δ α : ℝ} (hσ : 0 < σ₀) (hμ : μ ≠ μ₀) (hδ : |μ - μ₀| < δ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ (iidNormalSample n μ σ₀).real
        {x | |sampleMean x - μ₀| < δ ∧
          pValue (fun m ↦ iidNormalSample n m σ₀) id (locationNormalStat n σ₀) μ₀ x < α})
      atTop (𝓝 1) := by
  have hm1 := tendsto_measureReal_abs_sampleMean_sub_lt_of_dist_lt hσ hδ
  have hm2 := tendsto_measureReal_pValue_locationNormal_lt_one (μ₀ := μ₀) hσ hμ hα
  have hm_sum : Tendsto (fun n : ℕ ↦
      (iidNormalSample n μ σ₀).real {x : Fin n → ℝ | |sampleMean x - μ₀| < δ} +
        (iidNormalSample n μ σ₀).real
          {x : Fin n → ℝ | pValue (fun m ↦ iidNormalSample n m σ₀) id
            (locationNormalStat n σ₀) μ₀ x < α} - 1)
      atTop (𝓝 1) := by
    have hadd := (hm1.add hm2).sub_const 1
    simpa only [show (1 : ℝ) + 1 - 1 = 1 by norm_num] using hadd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hm_sum tendsto_const_nhds ?_
    (fun _ ↦ measureReal_le_one)
  intro n
  have h1 :
      {x : Fin n → ℝ | |sampleMean x - μ₀| < δ} ∩
          {x : Fin n → ℝ | pValue (fun m ↦ iidNormalSample n m σ₀) id
            (locationNormalStat n σ₀) μ₀ x < α} =
        {x : Fin n → ℝ | |sampleMean x - μ₀| < δ ∧
          pValue (fun m ↦ iidNormalSample n m σ₀) id (locationNormalStat n σ₀) μ₀ x < α} := rfl
  have hp_meas :
      Measurable (pValue (fun m ↦ iidNormalSample n m σ₀) id (locationNormalStat n σ₀) μ₀) :=
    measurable_pValue _ _ _ _ (measurable_locationNormalStat n σ₀ μ₀)
  have hle := measureReal_union_add_inter (μ := iidNormalSample n μ σ₀)
    (s := {x : Fin n → ℝ | |sampleMean x - μ₀| < δ})
    (t := {x : Fin n → ℝ | pValue (fun m ↦ iidNormalSample n m σ₀) id
      (locationNormalStat n σ₀) μ₀ x < α})
    (measurableSet_lt hp_meas measurable_const)
  have hunion : (iidNormalSample n μ σ₀).real
      ({x : Fin n → ℝ | |sampleMean x - μ₀| < δ} ∪
        {x : Fin n → ℝ | pValue (fun m ↦ iidNormalSample n m σ₀) id
          (locationNormalStat n σ₀) μ₀ x < α}) ≤ 1 := measureReal_le_one
  rw [h1] at hle
  linarith

/-- **Two-stage location normal p-hacking error inflation**: for any sample sizes `n₁, n₂ > 0`,
scale `σ₀ > 0`, null mean `μ₀`, and significance level `α ∈ (0, 1)`, let `A` be the stage-1
rejection event (`pValue ≤ α` on the first `n₁` observations) and `B` the stage-2 rejection event
(`pValue ≤ α` on all `n₁ + n₂` observations). Then under `H₀ : μ = μ₀`, stage-1 error equals
`α`, the extra stage-2 rejection event `Aᶜ ∩ B` has strictly positive probability, and the combined
two-stage error satisfies
`(iidNormalSample (n₁ + n₂) μ₀ σ₀).real (A ∪ B) =`
`α + (iidNormalSample (n₁ + n₂) μ₀ σ₀).real (Aᶜ ∩ B)` and strictly exceeds `α`. -/
theorem twoStage_locationNormal_inflation {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    {σ₀ : ℝ} (hσ : 0 < σ₀) (μ₀ : ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let P := iidNormalSample (n₁ + n₂) μ₀ σ₀
    let prefixSamp : (Fin (n₁ + n₂) → ℝ) → Fin n₁ → ℝ := fun x i ↦ x (Fin.castAdd n₂ i)
    let A : Set (Fin (n₁ + n₂) → ℝ) :=
      {x | pValue (fun m ↦ iidNormalSample n₁ m σ₀) id (locationNormalStat n₁ σ₀) μ₀
        (prefixSamp x) ≤ α}
    let B : Set (Fin (n₁ + n₂) → ℝ) :=
      {x | pValue (fun m ↦ iidNormalSample (n₁ + n₂) m σ₀) id
        (locationNormalStat (n₁ + n₂) σ₀) μ₀ x ≤ α}
    P.real A = α ∧ 0 < P.real (Aᶜ ∩ B) ∧
      P.real (A ∪ B) = P.real A + P.real (Aᶜ ∩ B) ∧ α < P.real (A ∪ B) := by
  intro P prefixSamp A B
  let ν := gaussianReal μ₀ (σ₀ ^ 2).toNNReal
  have hpref_meas : Measurable prefixSamp := Measurable.of_eval fun i ↦ measurable_pi_apply _
  have hpref_map : P.map prefixSamp = iidNormalSample n₁ μ₀ σ₀ := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply hpref_meas (MeasurableSet.univ_pi hs)]
    have hpre : prefixSamp ⁻¹' Set.univ.pi s =
        Set.univ.pi (Fin.addCases s fun _ : Fin n₂ ↦ Set.univ) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, prefixSamp]
      refine ⟨fun h k ↦ ?_, fun h i ↦ ?_⟩
      · obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
        · simpa using h i
        · simp
      · simpa using h (Fin.castAdd n₂ i)
    dsimp only [P]
    rw [hpre, iidNormalSample_def, Measure.pi_pi]
    have hprod :
        (∏ k : Fin (n₁ + n₂), ν (Fin.addCases s (fun _ : Fin n₂ ↦ Set.univ) k)) =
          ∏ i : Fin n₁, ν (s i) := by
      rw [Fin.prod_univ_add]
      simp [ν]
    exact hprod
  have hp1_law : HasLaw
      (fun x ↦ pValue (fun m ↦ iidNormalSample n₁ m σ₀) id
        (locationNormalStat n₁ σ₀) μ₀ (prefixSamp x))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) P :=
    (hasLaw_pValue_locationNormal hn₁ hσ μ₀).fun_comp ⟨hpref_meas.aemeasurable, hpref_map⟩
  have hPA : P.real A = α :=
    measureReal_le_eq_of_hasLaw_uniform hp1_law ⟨hα.1.le, hα.2.le⟩
  have hA_meas : MeasurableSet A :=
    (measurableSet_le ((measurable_pValue _ _ _ _
      (measurable_locationNormalStat n₁ σ₀ μ₀)).comp hpref_meas) measurable_const)
  have _ : NullSingletonClass (gaussianReal (0 : ℝ) 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  let q : ℝ := (gaussianReal 0 1).quantile (1 - α / 2)
  have hq_mem : 1 - α / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hcdf_q : cdf (gaussianReal 0 1) q = 1 - α / 2 :=
    Measure.cdf_quantile_of_noAtoms (gaussianReal 0 1) hq_mem.1 hq_mem.2
  have hq_pos : 0 < q := by
    have h0 : cdf (gaussianReal 0 1) 0 < cdf (gaussianReal 0 1) q := by
      rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero, hcdf_q]
      linarith [hα.2]
    exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt.mp h0
  let ε : ℝ := q * σ₀ / (2 * √(n₁ : ℝ))
  have _ : Nonempty (Fin n₁) := ⟨⟨0, hn₁⟩⟩
  have _ : Nonempty (Fin n₂) := ⟨⟨0, hn₂⟩⟩
  have hn1_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
  have hn2_pos : (0 : ℝ) < n₂ := Nat.cast_pos.mpr hn₂
  have hn_nat_pos : 0 < n₁ + n₂ := Nat.add_pos_left hn₁ n₂
  have hn_pos : (0 : ℝ) < n₁ + n₂ := add_pos hn1_pos hn2_pos
  have hε_pos : 0 < ε := by positivity
  let M : ℝ := μ₀ + (n₁ + n₂ : ℝ) * (q * σ₀ / √(n₁ + n₂ : ℝ) + ε) / n₂
  let box : Fin (n₁ + n₂) → Set ℝ :=
    Fin.addCases (fun _ : Fin n₁ ↦ Set.Ioo (μ₀ - ε) (μ₀ + ε))
      (fun _ : Fin n₂ ↦ Set.Ioi M)
  have hbox_sub : Set.univ.pi box ⊆ Aᶜ ∩ B := by
    intro x hx
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left] at hx
    have hx1 : ∀ i : Fin n₁, x (Fin.castAdd n₂ i) ∈ Set.Ioo (μ₀ - ε) (μ₀ + ε) := fun i ↦ by
      simpa [box] using hx (Fin.castAdd n₂ i)
    have hx2 : ∀ j : Fin n₂, M < x (Fin.natAdd n₁ j) := fun j ↦ by
      simpa [box] using hx (Fin.natAdd n₁ j)
    have hsum1 : |∑ i : Fin n₁, (x (Fin.castAdd n₂ i) - μ₀)| < n₁ * ε := by
      have hbd : ∀ i ∈ (Finset.univ : Finset (Fin n₁)), |x (Fin.castAdd n₂ i) - μ₀| < ε :=
        fun i _ ↦ abs_sub_lt_iff.mpr ⟨by linarith [(hx1 i).2], by linarith [(hx1 i).1]⟩
      calc
        |∑ i : Fin n₁, (x (Fin.castAdd n₂ i) - μ₀)|
            ≤ ∑ i : Fin n₁, |x (Fin.castAdd n₂ i) - μ₀| := Finset.abs_sum_le_sum_abs _ _
        _ < ∑ _i : Fin n₁, ε := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hbd
        _ = n₁ * ε := by simp
    have hm1_lt : |sampleMean (prefixSamp x) - μ₀| < ε := by
      have hm_eq : sampleMean (prefixSamp x) - μ₀ =
          (∑ i : Fin n₁, (x (Fin.castAdd n₂ i) - μ₀)) / n₁ := by
        rw [sampleMean_apply, Fintype.card_fin, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_div,
          mul_div_cancel_left₀ _ hn1_pos.ne']
      rw [hm_eq, abs_div, abs_of_pos hn1_pos]
      exact (div_lt_iff₀ hn1_pos).mpr (by linarith)
    have hnotA : x ∉ A := by
      simp only [A, Set.mem_ofPred_eq, not_le, pValue_locationNormal hn₁ hσ μ₀]
      have hstat1 : √(n₁ : ℝ) * |sampleMean (prefixSamp x) - μ₀| / σ₀ < q := by
        calc
          √(n₁ : ℝ) * |sampleMean (prefixSamp x) - μ₀| / σ₀
              < √(n₁ : ℝ) * ε / σ₀ := by gcongr
          _ = q / 2 := by
            dsimp [ε]
            field_simp [hσ.ne', (Real.sqrt_pos.mpr hn1_pos).ne']
          _ < q := half_lt_self hq_pos
      have hcdf_lt :=
        TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hstat1
      rw [hcdf_q] at hcdf_lt
      linarith
    have hsum2 : (n₁ + n₂ : ℝ) * (q * σ₀ / √(n₁ + n₂ : ℝ) + ε) <
        ∑ j : Fin n₂, (x (Fin.natAdd n₁ j) - μ₀) := by
      have hconst2 : (n₁ + n₂ : ℝ) * (q * σ₀ / √(n₁ + n₂ : ℝ) + ε) =
          ∑ _j : Fin n₂, (M - μ₀) := by
        simp only [M, add_sub_cancel_left, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp [hn2_pos.ne']
      rw [hconst2]
      exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ sub_lt_sub_right (hx2 j) μ₀
    have hm2_gt : q * σ₀ / √(n₁ + n₂ : ℝ) < sampleMean x - μ₀ := by
      have hsum_all : ∑ k : Fin (n₁ + n₂), (x k - μ₀) =
          (∑ i : Fin n₁, (x (Fin.castAdd n₂ i) - μ₀)) +
            (∑ j : Fin n₂, (x (Fin.natAdd n₁ j) - μ₀)) := Fin.sum_univ_add _
      have h1_ge : -(n₁ * ε) ≤ ∑ i : Fin n₁, (x (Fin.castAdd n₂ i) - μ₀) :=
        (abs_lt.mp hsum1).1.le
      have hn1_le : (n₁ : ℝ) * ε ≤ (n₁ + n₂ : ℝ) * ε := by nlinarith [hε_pos]
      have hsum_gt : (n₁ + n₂ : ℝ) * (q * σ₀ / √(n₁ + n₂ : ℝ)) <
          ∑ k : Fin (n₁ + n₂), (x k - μ₀) := by
        rw [hsum_all]
        nlinarith [hsum2, h1_ge, hn1_le]
      have hm_eq : sampleMean x - μ₀ =
          (∑ k : Fin (n₁ + n₂), (x k - μ₀)) / (n₁ + n₂ : ℝ) := by
        rw [sampleMean_apply, Fintype.card_fin, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, sub_div,
          mul_div_cancel_left₀ _ hn_pos.ne']
      rw [hm_eq, lt_div_iff₀ hn_pos]
      linarith
    have hinB : x ∈ B := by
      simp only [B, Set.mem_ofPred_eq, pValue_locationNormal hn_nat_pos hσ μ₀]
      have hstat2 : q ≤ √((n₁ + n₂ : ℕ) : ℝ) * |sampleMean x - μ₀| / σ₀ := by
        have hpos_diff : 0 ≤ sampleMean x - μ₀ :=
          (by positivity : 0 ≤ q * σ₀ / √(n₁ + n₂ : ℝ)).trans hm2_gt.le
        have hmul : q * σ₀ < √(n₁ + n₂ : ℝ) * (sampleMean x - μ₀) := by
          rw [div_lt_iff₀ (Real.sqrt_pos.mpr hn_pos)] at hm2_gt
          linarith
        have hdiv : q < √(n₁ + n₂ : ℝ) * (sampleMean x - μ₀) / σ₀ :=
          (lt_div_iff₀ hσ).mpr hmul
        rw [Nat.cast_add, abs_of_nonneg hpos_diff]
        exact hdiv.le
      have hcdf_le :=
        (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hstat2
      rw [hcdf_q] at hcdf_le
      linarith
    exact ⟨hnotA, hinB⟩
  have hv0 : (σ₀ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (pow_pos hσ 2)).ne'
  have hν_pos : ∀ k : Fin (n₁ + n₂), 0 < ν.real (box k) := by
    intro k
    refine Fin.addCases (fun _ : Fin n₁ ↦ ?_) (fun _ : Fin n₂ ↦ ?_) k
    · simpa [box] using TauCeti.Probability.measureReal_gaussianReal_pos μ₀ hv0
        (l := ((μ₀ - ε : ℝ) : EReal)) (r := ((μ₀ + ε : ℝ) : EReal))
        (EReal.coe_lt_coe_iff.mpr (by linarith))
        (by rw [EReal.preimage_coe_Ioo])
    · simpa [box] using TauCeti.Probability.measureReal_gaussianReal_pos μ₀ hv0
        (l := (M : EReal)) (r := ⊤) (EReal.coe_lt_top M)
        (fun y hy ↦ by simpa [Set.mem_Ioi] using hy.1)
  have hbox_pos : 0 < P.real (Set.univ.pi box) := by
    have hpi : P (Set.univ.pi box) = ∏ k : Fin (n₁ + n₂), ν (box k) := by
      rw [show P = iidNormalSample (n₁ + n₂) μ₀ σ₀ from rfl, iidNormalSample_def]
      exact Measure.pi_pi _ _
    have hpi_real : P.real (Set.univ.pi box) = ∏ k : Fin (n₁ + n₂), ν.real (box k) := by
      simp only [measureReal_def, hpi, ENNReal.toReal_prod]
    rw [hpi_real]
    exact Finset.prod_pos fun k _ ↦ hν_pos k
  have hPB : 0 < P.real (Aᶜ ∩ B) := hbox_pos.trans_le (measureReal_mono hbox_sub)
  have htwo := measureReal_twoStage_gt P hA_meas hPA hPB
  exact ⟨hPA, hPB, htwo.1, htwo.2⟩

end LocationNormal

end Papers.arxiv_2406_05843

end
