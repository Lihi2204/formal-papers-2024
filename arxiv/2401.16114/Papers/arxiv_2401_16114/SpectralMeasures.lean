module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Agliari, Domenico Luongo, Alberto
   Fachechi, "A spectral approach to Hebbian-like neural networks", arXiv:2401.16114,
   https://arxiv.org/abs/2401.16114, DOI: https://doi.org/10.1016/j.amc.2024.128689. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import PaperLib.Probability.SpikedSampleCovariance.MarchenkoPastur
public import Papers.arxiv_2401_16114.Defs

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Integrals.SqrtQuadratic
import TauCeti.Probability.Distributions.MarchenkoPastur.Moments

/-!
# Limiting Spectral Measures, Explicit Densities, and Marchenko–Pastur Moments

This module formalizes the thermodynamic-limit spectral distributions, explicit Lebesgue bulk
densities, setting specializations, infinite-dreaming-time projector limits, and cubic and inverse
Marchenko–Pastur moments of Elena Agliari, Alberto Fachechi, and Domenico Luongo, *A spectral
approach to Hebbian-like neural networks* (`arXiv:2401.16114v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_16114.mpBulkEdgeMinus`, `Papers.arxiv_2401_16114.mpBulkEdgePlus`,
  `Papers.arxiv_2401_16114.shiftedMPMeasure`, `Papers.arxiv_2401_16114.shiftedMPDensity`,
  `Papers.arxiv_2401_16114.shiftedMPMeasure_eq_withDensity`
* `Papers.arxiv_2401_16114.limitingHebbianMeasure`,
  `Papers.arxiv_2401_16114.limitingHebbianProbMeasure`,
  `Papers.arxiv_2401_16114.limitingHebbianMeasure_compl_Icc_eq_zero`,
  `Papers.arxiv_2401_16114.support_limitingHebbianMeasure_subset_Icc`,
  `Papers.arxiv_2401_16114.map_mul_marchenkoPasturMeasure_inv`
* `Papers.arxiv_2401_16114.dreamingBulkEdgeMinus`,
  `Papers.arxiv_2401_16114.dreamingBulkEdgePlus`,
  `Papers.arxiv_2401_16114.dreamingBulkMeasure`,
  `Papers.arxiv_2401_16114.limitingDreamingMeasure`,
  `Papers.arxiv_2401_16114.limitingDreamingProbMeasure`,
  `Papers.arxiv_2401_16114.limitingDreamingMeasure_eq_peak_add_bulk`,
  `Papers.arxiv_2401_16114.dreamingBulkDensity`,
  `Papers.arxiv_2401_16114.dreamingBulkMeasure_eq_withDensity`,
  `Papers.arxiv_2401_16114.map_eigenvalueStreamInv_limitingDreamingMeasure`
* `Papers.arxiv_2401_16114.basicLimitingMeasure`,
  `Papers.arxiv_2401_16114.supervisedLimitingMeasure`,
  `Papers.arxiv_2401_16114.unsupervisedLimitingMeasure`,
  `Papers.arxiv_2401_16114.projectorSpectrumMeasure`,
  `Papers.arxiv_2401_16114.tendsto_basicLimitingProbMeasure_atTop`,
  `Papers.arxiv_2401_16114.tendsto_supervisedLimitingProbMeasure_one_atTop`,
  `Papers.arxiv_2401_16114.tendsto_unsupervisedLimitingProbMeasure_one_atTop`
* `Papers.arxiv_2401_16114.integrable_cube_marchenkoPasturMeasure`,
  `Papers.arxiv_2401_16114.integral_cube_marchenkoPasturMeasure`,
  `Papers.arxiv_2401_16114.integrable_inv_marchenkoPasturMeasure`,
  `Papers.arxiv_2401_16114.integral_inv_marchenkoPasturMeasure`

## Source correspondence

* `AFL_RMT_2023_AMC.tex` (`arXiv:2401.16114v1`):
  * `\label{thm:1}`, `\label{eq:pm}` (lines 229–260) and Appendix A
    (lines 659–708): `mpBulkEdgeMinus`, `mpBulkEdgePlus`, `shiftedMPMeasure`, `shiftedMPDensity`,
    `shiftedMPMeasure_eq_withDensity`, `limitingHebbianMeasure`, `limitingHebbianProbMeasure`,
    `limitingHebbianMeasure_compl_Icc_eq_zero`, `support_limitingHebbianMeasure_subset_Icc`,
    `map_mul_marchenkoPasturMeasure_inv`, `dreamingBulkEdgeMinus`, `dreamingBulkEdgePlus`,
    `dreamingBulkMeasure`, `limitingDreamingMeasure`, `limitingDreamingProbMeasure`,
    `limitingDreamingMeasure_eq_peak_add_bulk`, `dreamingBulkDensity`,
    `dreamingBulkMeasure_eq_withDensity`, `map_eigenvalueStreamInv_limitingDreamingMeasure`.
  * Remark 3 (lines 264–267) and Appendix A (lines 667, 685, 702): `basicLimitingMeasure`,
    `supervisedLimitingMeasure`, `unsupervisedLimitingMeasure`, `projectorSpectrumMeasure`,
    `supervisedLimitingMeasure_one_zero`, `unsupervisedLimitingMeasure_one_zero`,
    `tendsto_basicLimitingProbMeasure_atTop`, `tendsto_supervisedLimitingProbMeasure_one_atTop`,
    `tendsto_unsupervisedLimitingProbMeasure_one_atTop`.
  * Section 4 moment identities (lines 497–505): `integrable_cube_marchenkoPasturMeasure`,
    `integral_cube_marchenkoPasturMeasure`, `integrable_inv_marchenkoPasturMeasure`,
    `integral_inv_marchenkoPasturMeasure`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_16114

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

private lemma isProbabilityMeasure_map_of_measurable {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma isProbabilityMeasure_convex_add {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (ENNReal.ofReal (1 - α) • μ + ENNReal.ofReal α • ν) :=
  ⟨by rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hα1) hα0, sub_add_cancel,
    ENNReal.ofReal_one]⟩

private lemma integral_convex_add {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (f : BoundedContinuousFunction ℝ ℝ) :
    ∫ y, f y ∂(ENNReal.ofReal (1 - α) • μ + ENNReal.ofReal α • ν) =
      (1 - α) * ∫ y, f y ∂μ + α * ∫ y, f y ∂ν := by
  rw [integral_add_measure ((f.integrable (μ := μ)).smul_measure ENNReal.ofReal_ne_top)
      ((f.integrable (μ := ν)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hα1), ENNReal.toReal_ofReal hα0]

private lemma map_withDensity_of_monotoneOn {s t : Set ℝ} (hs : MeasurableSet s)
    (ht : MeasurableSet t) {ρ ρ' f f' : ℝ → ℝ} (ht_eq : f '' s = t)
    (hsupp : ∀ x ∉ s, ρ x = 0) (hsupp' : ∀ y ∉ t, ρ' y = 0)
    (hf_meas : Measurable f) (hf' : ∀ x ∈ s, HasDerivWithinAt f (f' x) s x)
    (hf'_nonneg : ∀ x ∈ s, 0 ≤ f' x) (hf_mono : MonotoneOn f s)
    (hjac : ∀ x ∈ s, f' x * ρ' (f x) = ρ x) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))).map f =
      volume.withDensity (fun y ↦ ENNReal.ofReal (ρ' y)) := by
  ext A hA
  rw [Measure.map_apply hf_meas hA, withDensity_apply _ (hf_meas hA), withDensity_apply _ hA,
    ← lintegral_indicator (hf_meas hA), ← lintegral_indicator hA]
  have hL : ∫⁻ x, (f ⁻¹' A).indicator (fun x ↦ ENNReal.ofReal (ρ x)) x =
      ∫⁻ x in s, (f ⁻¹' A).indicator (fun x ↦ ENNReal.ofReal (ρ x)) x := by
    rw [← lintegral_indicator hs]; refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ s <;> simp [hx, hsupp x]
  have hR : ∫⁻ y, A.indicator (fun y ↦ ENNReal.ofReal (ρ' y)) y =
      ∫⁻ y in f '' s, A.indicator (fun y ↦ ENNReal.ofReal (ρ' y)) y := by
    rw [ht_eq, ← lintegral_indicator ht]; refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ t <;> simp [hy, hsupp' y]
  rw [hL, hR, lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hs hf' hf_mono]
  refine setLIntegral_congr_fun hs fun x hx ↦ ?_
  by_cases hxA : f x ∈ A
  · simp [Set.mem_preimage, hxA, ← ENNReal.ofReal_mul (hf'_nonneg x hx), hjac x hx]
  · simp [Set.mem_preimage, hxA]

private lemma marchenkoPasturMeasure_eq_withDensity_of_le_one {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) :
    marchenkoPasturMeasure α =
      volume.withDensity (fun x ↦ ENNReal.ofReal (marchenkoPasturDensity α x)) := by
  rw [marchenkoPasturMeasure_of_pos hα0,
    max_eq_left (sub_nonpos.mpr ((one_le_inv₀ hα0).mpr hα1))]; simp

/-! ### Shifted Marchenko–Pastur and Hebbian (`t = 0`) limiting spectral measures -/

/-- Lower spectral edge `λ^0_- = σ^2 (1 - √α)^2 + δ` of the shifted Marchenko–Pastur bulk. -/
noncomputable def mpBulkEdgeMinus (α σSq δ : ℝ) : ℝ := σSq * (1 - Real.sqrt α) ^ 2 + δ

theorem mpBulkEdgeMinus_def (α σSq δ : ℝ) :
    mpBulkEdgeMinus α σSq δ = σSq * (1 - Real.sqrt α) ^ 2 + δ := by rfl

/-- Upper spectral edge `λ^0_+ = σ^2 (1 + √α)^2 + δ` of the shifted Marchenko–Pastur bulk. -/
noncomputable def mpBulkEdgePlus (α σSq δ : ℝ) : ℝ := σSq * (1 + Real.sqrt α) ^ 2 + δ

theorem mpBulkEdgePlus_def (α σSq δ : ℝ) :
    mpBulkEdgePlus α σSq δ = σSq * (1 + Real.sqrt α) ^ 2 + δ := by rfl

/-- Expression of `mpBulkEdgeMinus` in terms of `ProbabilityTheory.marchenkoPasturLowerEdge`. -/
theorem mpBulkEdgeMinus_eq_lowerEdge (α σSq δ : ℝ) :
    mpBulkEdgeMinus α σSq δ = σSq * marchenkoPasturLowerEdge α + δ := by
  rw [mpBulkEdgeMinus_def, marchenkoPasturLowerEdge_def]

/-- Expression of `mpBulkEdgePlus` in terms of `ProbabilityTheory.marchenkoPasturUpperEdge`. -/
theorem mpBulkEdgePlus_eq_upperEdge (α σSq δ : ℝ) :
    mpBulkEdgePlus α σSq δ = σSq * marchenkoPasturUpperEdge α + δ := by
  rw [mpBulkEdgePlus_def, marchenkoPasturUpperEdge_def]

/-- Nonnegativity of `mpBulkEdgeMinus α σSq δ` when `0 ≤ σSq` and `0 ≤ δ`. -/
theorem mpBulkEdgeMinus_nonneg (α : ℝ) {σSq δ : ℝ} (hσ : 0 ≤ σSq) (hδ : 0 ≤ δ) :
    0 ≤ mpBulkEdgeMinus α σSq δ := by rw [mpBulkEdgeMinus_def]; positivity

/-- Ordering `mpBulkEdgeMinus α σSq δ ≤ mpBulkEdgePlus α σSq δ` for `0 ≤ σSq`. -/
theorem mpBulkEdgeMinus_le_mpBulkEdgePlus (α : ℝ) {σSq : ℝ} (hσ : 0 ≤ σSq) (δ : ℝ) :
    mpBulkEdgeMinus α σSq δ ≤ mpBulkEdgePlus α σSq δ := by
  rw [mpBulkEdgeMinus_eq_lowerEdge, mpBulkEdgePlus_eq_upperEdge]
  exact add_le_add_left
    (mul_le_mul_of_nonneg_left (marchenkoPasturLowerEdge_le_marchenkoPasturUpperEdge α) hσ) δ

/-- Strict ordering `mpBulkEdgeMinus α σSq δ < mpBulkEdgePlus α σSq δ` for `0 < α` and `0 < σSq`. -/
theorem mpBulkEdgeMinus_lt_mpBulkEdgePlus {α σSq : ℝ} (hα : 0 < α) (hσ : 0 < σSq) (δ : ℝ) :
    mpBulkEdgeMinus α σSq δ < mpBulkEdgePlus α σSq δ := by
  rw [mpBulkEdgeMinus_eq_lowerEdge, mpBulkEdgePlus_eq_upperEdge]
  exact add_lt_add_left
    (mul_lt_mul_of_pos_left (marchenkoPasturLowerEdge_lt_marchenkoPasturUpperEdge_iff.mpr hα) hσ) δ

/-- Shifted and scaled Marchenko–Pastur bulk measure obtained by pushing forward
`ProbabilityTheory.marchenkoPasturMeasure α` along `x ↦ σSq * x + δ`. -/
noncomputable def shiftedMPMeasure (α σSq δ : ℝ) : Measure ℝ :=
  (ProbabilityTheory.marchenkoPasturMeasure α).map (fun x ↦ σSq * x + δ)

theorem shiftedMPMeasure_def (α σSq δ : ℝ) :
    shiftedMPMeasure α σSq δ =
      (ProbabilityTheory.marchenkoPasturMeasure α).map (fun x ↦ σSq * x + δ) := by rfl

@[simp] theorem shiftedMPMeasure_one_zero (α : ℝ) :
    shiftedMPMeasure α 1 0 = ProbabilityTheory.marchenkoPasturMeasure α := by
  simp [shiftedMPMeasure_def]

/-- `shiftedMPMeasure α σSq δ` is a probability measure for every `0 ≤ α`. -/
theorem isProbabilityMeasure_shiftedMPMeasure {α : ℝ} (hα : 0 ≤ α) (σSq δ : ℝ) :
    IsProbabilityMeasure (shiftedMPMeasure α σSq δ) := by
  have := isProbabilityMeasure_marchenkoPasturMeasure hα
  exact isProbabilityMeasure_map_of_measurable (by fun_prop)

/-- Explicit Lebesgue bulk density `(1 / (2 π σ^2)) √((λ^0_+ - λ)(λ - λ^0_-)) / (α (λ - δ))` of the
shifted Marchenko–Pastur distribution on `(λ^0_-, λ^0_+)`. -/
noncomputable def shiftedMPDensity (α σSq δ lam : ℝ) : ℝ :=
  if lam ∈ Set.Ioo (mpBulkEdgeMinus α σSq δ) (mpBulkEdgePlus α σSq δ) then
    (1 / (2 * Real.pi * σSq)) *
      (Real.sqrt ((mpBulkEdgePlus α σSq δ - lam) * (lam - mpBulkEdgeMinus α σSq δ)) /
        (α * (lam - δ)))
  else 0

theorem shiftedMPDensity_def (α σSq δ lam : ℝ) :
    shiftedMPDensity α σSq δ lam =
      if lam ∈ Set.Ioo (mpBulkEdgeMinus α σSq δ) (mpBulkEdgePlus α σSq δ) then
        (1 / (2 * Real.pi * σSq)) *
          (Real.sqrt ((mpBulkEdgePlus α σSq δ - lam) * (lam - mpBulkEdgeMinus α σSq δ)) /
            (α * (lam - δ)))
      else 0 := by rfl

/-- Nonnegativity of `shiftedMPDensity` when `0 < α` and `0 < σSq`. -/
theorem shiftedMPDensity_nonneg {α σSq : ℝ} (hα : 0 < α) (hσ : 0 < σSq) (δ lam : ℝ) :
    0 ≤ shiftedMPDensity α σSq δ lam := by
  rw [shiftedMPDensity_def]; split_ifs with hlam
  · have h1 : δ ≤ mpBulkEdgeMinus α σSq δ := by
      rw [mpBulkEdgeMinus_def]; nlinarith [sq_nonneg (1 - Real.sqrt α)]
    have hsub : 0 < lam - δ := by linarith [hlam.1]
    positivity
  · exact le_rfl

/-- For `0 < α ≤ 1` and `0 < σSq`, `shiftedMPMeasure α σSq δ` has Lebesgue density
`shiftedMPDensity α σSq δ`. -/
theorem shiftedMPMeasure_eq_withDensity {α σSq : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hσ : 0 < σSq) (δ : ℝ) :
    shiftedMPMeasure α σSq δ =
      volume.withDensity (fun lam ↦ ENNReal.ofReal (shiftedMPDensity α σSq δ lam)) := by
  rw [shiftedMPMeasure_def, marchenkoPasturMeasure_eq_withDensity_of_le_one hα0 hα1]
  have himg : (fun x : ℝ ↦ σSq * x + δ) ''
      Ioo (marchenkoPasturLowerEdge α) (marchenkoPasturUpperEdge α) =
      Ioo (mpBulkEdgeMinus α σSq δ) (mpBulkEdgePlus α σSq δ) := by
    ext y; simp only [mem_image, mem_Ioo, mpBulkEdgeMinus_eq_lowerEdge, mpBulkEdgePlus_eq_upperEdge]
    refine ⟨fun ⟨x, ⟨hxa, hxb⟩, hxy⟩ ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨hy1, hy2⟩ ↦ ?_⟩
    exact ⟨(y - δ) / σSq, ⟨(lt_div_iff₀ hσ).mpr (by linarith), (div_lt_iff₀ hσ).mpr (by linarith)⟩,
      by field_simp [hσ.ne']; ring⟩
  refine map_withDensity_of_monotoneOn measurableSet_Ioo measurableSet_Ioo himg
    (fun _ hx ↦ marchenkoPasturDensity_of_notMem_Ioo hx)
    (fun y hy ↦ by simp [shiftedMPDensity_def, hy]) (by fun_prop)
    (fun x _ ↦ (((hasDerivAt_id x).const_mul σSq).add_const δ).congr_deriv
      (by ring) |>.hasDerivWithinAt)
    (fun _ _ ↦ hσ.le) (fun _ _ _ _ hxy ↦ by nlinarith) (fun x hx ↦ ?_)
  have hfx : σSq * x + δ ∈ Ioo (mpBulkEdgeMinus α σSq δ) (mpBulkEdgePlus α σSq δ) :=
    himg ▸ mem_image_of_mem _ hx
  have hx_pos : 0 < x := (marchenkoPasturLowerEdge_nonneg α).trans_lt hx.1
  rw [marchenkoPasturDensity_of_mem_Ioo hα0 hx, shiftedMPDensity_def,
    ite_eq_left_iff.mpr fun hnot ↦ absurd hfx hnot]
  have hrad : (mpBulkEdgePlus α σSq δ - (σSq * x + δ)) *
      ((σSq * x + δ) - mpBulkEdgeMinus α σSq δ) =
      σSq ^ 2 * ((x - marchenkoPasturLowerEdge α) * (marchenkoPasturUpperEdge α - x)) := by
    rw [mpBulkEdgeMinus_eq_lowerEdge, mpBulkEdgePlus_eq_upperEdge]; ring
  rw [hrad, Real.sqrt_mul (sq_nonneg σSq), Real.sqrt_sq hσ.le]
  field_simp [hσ.ne', hα0.ne', hx_pos.ne', Real.pi_ne_zero]; ring

/-- Limiting Hebbian (`t = 0`) spectral distribution
`(1 - α) δ_{λ^0_peak} + α shiftedMPMeasure α σSq δ`. -/
noncomputable def limitingHebbianMeasure (α σSq δ lamPeak : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - α) • Measure.dirac lamPeak + ENNReal.ofReal α • shiftedMPMeasure α σSq δ

theorem limitingHebbianMeasure_def (α σSq δ lamPeak : ℝ) :
    limitingHebbianMeasure α σSq δ lamPeak =
      ENNReal.ofReal (1 - α) • Measure.dirac lamPeak +
        ENNReal.ofReal α • shiftedMPMeasure α σSq δ := by rfl

/-- `limitingHebbianMeasure α σSq δ lamPeak` is a probability measure whenever `0 ≤ α ≤ 1`. -/
theorem isProbabilityMeasure_limitingHebbianMeasure {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (σSq δ lamPeak : ℝ) : IsProbabilityMeasure (limitingHebbianMeasure α σSq δ lamPeak) := by
  have := isProbabilityMeasure_shiftedMPMeasure hα0 σSq δ
  exact isProbabilityMeasure_convex_add hα0 hα1 _ _

/-- `ProbabilityMeasure ℝ` wrapper around `limitingHebbianMeasure` for `0 ≤ α ≤ 1`. -/
noncomputable def limitingHebbianProbMeasure {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (σSq δ lamPeak : ℝ) : ProbabilityMeasure ℝ :=
  ⟨limitingHebbianMeasure α σSq δ lamPeak,
    isProbabilityMeasure_limitingHebbianMeasure hα0 hα1 σSq δ lamPeak⟩

@[simp] theorem limitingHebbianProbMeasure_toMeasure {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (σSq δ lamPeak : ℝ) :
    (limitingHebbianProbMeasure hα0 hα1 σSq δ lamPeak : Measure ℝ) =
      limitingHebbianMeasure α σSq δ lamPeak := by rfl

/-- Under `0 ≤ σSq`, `0 ≤ δ`, and `0 ≤ lamPeak`, `limitingHebbianMeasure α σSq δ lamPeak` assigns
zero mass outside `[0, max lamPeak (mpBulkEdgePlus α σSq δ)]`. -/
theorem limitingHebbianMeasure_compl_Icc_eq_zero (α : ℝ) {σSq δ lamPeak : ℝ}
    (hσ : 0 ≤ σSq) (hδ : 0 ≤ δ) (hlam : 0 ≤ lamPeak) :
    limitingHebbianMeasure α σSq δ lamPeak
      (Set.Icc 0 (max lamPeak (mpBulkEdgePlus α σSq δ)))ᶜ = 0 := by
  set K := Set.Icc (0 : ℝ) (max lamPeak (mpBulkEdgePlus α σSq δ))
  have hK : MeasurableSet Kᶜ := isClosed_Icc.measurableSet.compl
  rw [limitingHebbianMeasure_def, add_apply, smul_apply, smul_apply]
  have hdirac : Measure.dirac lamPeak Kᶜ = 0 := by
    rw [Measure.dirac_apply' _ hK, indicator_of_notMem]; simp [K, hlam]
  have hbulk : shiftedMPMeasure α σSq δ Kᶜ = 0 := by
    rw [shiftedMPMeasure_def,
      Measure.map_apply (by fun_prop : Measurable fun x : ℝ ↦ σSq * x + δ) hK]
    refine measure_mono_null ?_ (marchenkoPasturMeasure_compl_Icc_eq_zero α)
    intro x hx hmem
    exact hx ⟨by nlinarith [hmem.1],
      le_trans (by rw [mpBulkEdgePlus_eq_upperEdge]; nlinarith [hmem.2]) (le_max_right _ _)⟩
  simp [hdirac, hbulk]

/-- Topological support containment of `limitingHebbianMeasure α σSq δ lamPeak` inside
`[0, max lamPeak (mpBulkEdgePlus α σSq δ)]` for `0 ≤ σSq`, `0 ≤ δ`, and `0 ≤ lamPeak`. -/
theorem support_limitingHebbianMeasure_subset_Icc (α : ℝ) {σSq δ lamPeak : ℝ}
    (hσ : 0 ≤ σSq) (hδ : 0 ≤ δ) (hlam : 0 ≤ lamPeak) :
    (limitingHebbianMeasure α σSq δ lamPeak).support ⊆
      Set.Icc 0 (max lamPeak (mpBulkEdgePlus α σSq δ)) :=
  Measure.support_subset_of_isClosed isClosed_Icc
    (mem_ae_iff.mpr (limitingHebbianMeasure_compl_Icc_eq_zero α hσ hδ hlam))

/-- Pushforward identity `(marchenkoPasturMeasure α⁻¹).map (fun u ↦ α * u) =
limitingHebbianMeasure α 1 0 0` for `0 < α ≤ 1`, connecting the sample-covariance aspect ratio
`α⁻¹ = N / P` to the `N × N` Hebbian limiting spectrum. -/
theorem map_mul_marchenkoPasturMeasure_inv {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (ProbabilityTheory.marchenkoPasturMeasure α⁻¹).map (fun u ↦ α * u) =
      limitingHebbianMeasure α 1 0 0 := by
  have hinv_pos : 0 < α⁻¹ := inv_pos.mpr hα0
  have hmeas : Measurable fun u : ℝ ↦ α * u := by fun_prop
  rw [marchenkoPasturMeasure_of_pos hinv_pos, Measure.map_add _ _ hmeas,
    Measure.map_smul _ hmeas.aemeasurable, Measure.map_dirac' hmeas, inv_inv,
    max_eq_right (sub_nonneg.mpr hα1), mul_zero, limitingHebbianMeasure_def,
    shiftedMPMeasure_one_zero, marchenkoPasturMeasure_eq_withDensity_of_le_one hα0 hα1]
  congr 1
  have hsmul : ENNReal.ofReal α •
      volume.withDensity (fun x ↦ ENNReal.ofReal (marchenkoPasturDensity α x)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (α * marchenkoPasturDensity α x)) := by
    rw [← withDensity_smul _ (measurable_marchenkoPasturDensity α).ennreal_ofReal]
    congr 1; ext x; rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul hα0.le]
  rw [hsmul]
  have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
  have hedge_lo : α * marchenkoPasturLowerEdge α⁻¹ = marchenkoPasturLowerEdge α := by
    rw [marchenkoPasturLowerEdge_def, marchenkoPasturLowerEdge_def, Real.sqrt_inv]
    calc α * (1 - (Real.sqrt α)⁻¹) ^ 2
        = (Real.sqrt α * (1 - (Real.sqrt α)⁻¹)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hα0.le]
      _ = (Real.sqrt α - 1) ^ 2 := by congr 1; field_simp [hsqrt_pos.ne']
      _ = (1 - Real.sqrt α) ^ 2 := by ring
  have hedge_hi : α * marchenkoPasturUpperEdge α⁻¹ = marchenkoPasturUpperEdge α := by
    rw [marchenkoPasturUpperEdge_def, marchenkoPasturUpperEdge_def, Real.sqrt_inv]
    calc α * (1 + (Real.sqrt α)⁻¹) ^ 2
        = (Real.sqrt α * (1 + (Real.sqrt α)⁻¹)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hα0.le]
      _ = (Real.sqrt α + 1) ^ 2 := by congr 1; field_simp [hsqrt_pos.ne']
      _ = (1 + Real.sqrt α) ^ 2 := by ring
  have himg : (fun u : ℝ ↦ α * u) ''
      Ioo (marchenkoPasturLowerEdge α⁻¹) (marchenkoPasturUpperEdge α⁻¹) =
      Ioo (marchenkoPasturLowerEdge α) (marchenkoPasturUpperEdge α) := by
    ext x; simp only [mem_image, mem_Ioo]
    refine ⟨fun ⟨u, ⟨hu1, hu2⟩, hux⟩ ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨hx1, hx2⟩ ↦ ?_⟩
    exact ⟨x / α, ⟨(lt_div_iff₀ hα0).mpr (by linarith), (div_lt_iff₀ hα0).mpr (by linarith)⟩,
      mul_div_cancel₀ x hα0.ne'⟩
  refine map_withDensity_of_monotoneOn measurableSet_Ioo measurableSet_Ioo himg
    (fun _ hu ↦ marchenkoPasturDensity_of_notMem_Ioo hu)
    (fun _ hx ↦ by simp [marchenkoPasturDensity_of_notMem_Ioo hx]) hmeas
    (fun u _ ↦ ((hasDerivAt_id u).const_mul α).congr_deriv (mul_one α) |>.hasDerivWithinAt)
    (fun _ _ ↦ hα0.le) (fun _ _ _ _ huv ↦ mul_le_mul_of_nonneg_left huv hα0.le) (fun u hu ↦ ?_)
  have hfu : α * u ∈ Ioo (marchenkoPasturLowerEdge α) (marchenkoPasturUpperEdge α) :=
    himg ▸ mem_image_of_mem _ hu
  have hu_pos : 0 < u := (marchenkoPasturLowerEdge_nonneg α⁻¹).trans_lt hu.1
  rw [marchenkoPasturDensity_of_mem_Ioo hinv_pos hu, marchenkoPasturDensity_of_mem_Ioo hα0 hfu]
  have hrad : (α * u - marchenkoPasturLowerEdge α) * (marchenkoPasturUpperEdge α - α * u) =
      α ^ 2 * ((u - marchenkoPasturLowerEdge α⁻¹) * (marchenkoPasturUpperEdge α⁻¹ - u)) := by
    rw [← hedge_lo, ← hedge_hi]; ring
  rw [hrad, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα0.le]
  field_simp [hα0.ne', hu_pos.ne', Real.pi_ne_zero]

/-! ### Dreaming (`t ≥ 0`) limiting spectral measure and bulk density -/

/-- Borel measurability of `eigenvalueStream t` for all `t : ℝ`. -/
@[fun_prop] theorem measurable_eigenvalueStream (t : ℝ) : Measurable (eigenvalueStream t) := by
  rw [funext (eigenvalueStream_def t)]; fun_prop

/-- Borel measurability of `eigenvalueStreamInv t` for all `t : ℝ`. -/
@[fun_prop] theorem measurable_eigenvalueStreamInv (t : ℝ) :
    Measurable (eigenvalueStreamInv t) := by
  rw [funext (eigenvalueStreamInv_def t)]; fun_prop

/-- Lower spectral edge `λ_- = (1 + t) λ^0_- / (1 + t λ^0_-)` of the dreaming bulk. -/
noncomputable def dreamingBulkEdgeMinus (α σSq δ t : ℝ) : ℝ :=
  eigenvalueStream t (mpBulkEdgeMinus α σSq δ)

theorem dreamingBulkEdgeMinus_def (α σSq δ t : ℝ) :
    dreamingBulkEdgeMinus α σSq δ t = eigenvalueStream t (mpBulkEdgeMinus α σSq δ) := by rfl

@[simp] theorem dreamingBulkEdgeMinus_zero (α σSq δ : ℝ) :
    dreamingBulkEdgeMinus α σSq δ 0 = mpBulkEdgeMinus α σSq δ := by simp [dreamingBulkEdgeMinus_def]

/-- Upper spectral edge `λ_+ = (1 + t) λ^0_+ / (1 + t λ^0_+)` of the dreaming bulk. -/
noncomputable def dreamingBulkEdgePlus (α σSq δ t : ℝ) : ℝ :=
  eigenvalueStream t (mpBulkEdgePlus α σSq δ)

theorem dreamingBulkEdgePlus_def (α σSq δ t : ℝ) :
    dreamingBulkEdgePlus α σSq δ t = eigenvalueStream t (mpBulkEdgePlus α σSq δ) := by rfl

@[simp] theorem dreamingBulkEdgePlus_zero (α σSq δ : ℝ) :
    dreamingBulkEdgePlus α σSq δ 0 = mpBulkEdgePlus α σSq δ := by simp [dreamingBulkEdgePlus_def]

/-- Continuous bulk component of the dreaming spectral distribution, obtained by pushing forward
`shiftedMPMeasure α σSq δ` along `eigenvalueStream t`. -/
noncomputable def dreamingBulkMeasure (α σSq δ t : ℝ) : Measure ℝ :=
  (shiftedMPMeasure α σSq δ).map (eigenvalueStream t)

theorem dreamingBulkMeasure_def (α σSq δ t : ℝ) :
    dreamingBulkMeasure α σSq δ t = (shiftedMPMeasure α σSq δ).map (eigenvalueStream t) := by rfl

@[simp] theorem dreamingBulkMeasure_zero (α σSq δ : ℝ) :
    dreamingBulkMeasure α σSq δ 0 = shiftedMPMeasure α σSq δ := by
  rw [dreamingBulkMeasure_def, show eigenvalueStream 0 = id from funext eigenvalueStream_zero_left,
    Measure.map_id]

/-- `dreamingBulkMeasure α σSq δ t` is a probability measure for `0 ≤ α`. -/
theorem isProbabilityMeasure_dreamingBulkMeasure {α : ℝ} (hα : 0 ≤ α) (σSq δ t : ℝ) :
    IsProbabilityMeasure (dreamingBulkMeasure α σSq δ t) := by
  have := isProbabilityMeasure_shiftedMPMeasure hα σSq δ
  exact isProbabilityMeasure_map_of_measurable (measurable_eigenvalueStream t)

/-- Limiting spectral distribution `μ^t` of the dreaming coupling matrix `J(t)`, obtained by
pushing forward `limitingHebbianMeasure α σSq δ lamPeak` along `eigenvalueStream t`. -/
noncomputable def limitingDreamingMeasure (α σSq δ lamPeak t : ℝ) : Measure ℝ :=
  (limitingHebbianMeasure α σSq δ lamPeak).map (eigenvalueStream t)

theorem limitingDreamingMeasure_def (α σSq δ lamPeak t : ℝ) :
    limitingDreamingMeasure α σSq δ lamPeak t =
      (limitingHebbianMeasure α σSq δ lamPeak).map (eigenvalueStream t) := by rfl

@[simp] theorem limitingDreamingMeasure_zero (α σSq δ lamPeak : ℝ) :
    limitingDreamingMeasure α σSq δ lamPeak 0 = limitingHebbianMeasure α σSq δ lamPeak := by
  rw [limitingDreamingMeasure_def,
    show eigenvalueStream 0 = id from funext eigenvalueStream_zero_left, Measure.map_id]

/-- `limitingDreamingMeasure α σSq δ lamPeak t` is a probability measure for `0 ≤ α ≤ 1`. -/
theorem isProbabilityMeasure_limitingDreamingMeasure {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (σSq δ lamPeak t : ℝ) : IsProbabilityMeasure (limitingDreamingMeasure α σSq δ lamPeak t) := by
  have := isProbabilityMeasure_limitingHebbianMeasure hα0 hα1 σSq δ lamPeak
  exact isProbabilityMeasure_map_of_measurable (measurable_eigenvalueStream t)

/-- `ProbabilityMeasure ℝ` wrapper around `limitingDreamingMeasure` for `0 ≤ α ≤ 1`. -/
noncomputable def limitingDreamingProbMeasure {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (σSq δ lamPeak t : ℝ) : ProbabilityMeasure ℝ :=
  ⟨limitingDreamingMeasure α σSq δ lamPeak t,
    isProbabilityMeasure_limitingDreamingMeasure hα0 hα1 σSq δ lamPeak t⟩

@[simp] theorem limitingDreamingProbMeasure_toMeasure {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (σSq δ lamPeak t : ℝ) :
    (limitingDreamingProbMeasure hα0 hα1 σSq δ lamPeak t : Measure ℝ) =
      limitingDreamingMeasure α σSq δ lamPeak t := by rfl

/-- Decomposition of `limitingDreamingMeasure` into its streamed Dirac peak of weight `1 - α` at
`eigenvalueStream t lamPeak` and its streamed bulk `dreamingBulkMeasure` of weight `α`. -/
theorem limitingDreamingMeasure_eq_peak_add_bulk (α σSq δ lamPeak t : ℝ) :
    limitingDreamingMeasure α σSq δ lamPeak t =
      ENNReal.ofReal (1 - α) • Measure.dirac (eigenvalueStream t lamPeak) +
        ENNReal.ofReal α • dreamingBulkMeasure α σSq δ t := by
  have hmeas := measurable_eigenvalueStream t
  rw [limitingDreamingMeasure_def, limitingHebbianMeasure_def, Measure.map_add _ _ hmeas,
    Measure.map_smul _ hmeas.aemeasurable, Measure.map_smul _ hmeas.aemeasurable,
    Measure.map_dirac' hmeas, dreamingBulkMeasure_def]

/-- Inverse-stream pushforward identity `dμ^t(λ) = dμ^0[λ / (1 + t(1 - λ))]`: pushing forward
`limitingDreamingMeasure α σSq δ lamPeak t` along `eigenvalueStreamInv t` recovers
`limitingHebbianMeasure α σSq δ lamPeak` whenever `0 ≤ σSq`, `0 ≤ δ`, `0 ≤ lamPeak`, and
`0 ≤ t`. -/
theorem map_eigenvalueStreamInv_limitingDreamingMeasure (α : ℝ) {σSq δ lamPeak t : ℝ}
    (hσ : 0 ≤ σSq) (hδ : 0 ≤ δ) (hlam : 0 ≤ lamPeak) (ht : 0 ≤ t) :
    (limitingDreamingMeasure α σSq δ lamPeak t).map (eigenvalueStreamInv t) =
      limitingHebbianMeasure α σSq δ lamPeak := by
  rw [limitingDreamingMeasure_def,
    Measure.map_map (measurable_eigenvalueStreamInv t) (measurable_eigenvalueStream t)]
  have hae : (eigenvalueStreamInv t ∘ eigenvalueStream t) =ᵐ[
      limitingHebbianMeasure α σSq δ lamPeak] id := by
    filter_upwards [ae_iff.mpr (limitingHebbianMeasure_compl_Icc_eq_zero α hσ hδ hlam)] with x hx
    exact eigenvalueStreamInv_eigenvalueStream (by linarith) (by nlinarith [hx.1])
  rw [Measure.map_congr hae, Measure.map_id]

/-- Explicit Lebesgue bulk density of the dreaming coupling matrix `J(t)` on `(λ_-, λ_+)`. -/
noncomputable def dreamingBulkDensity (α σSq δ t lam : ℝ) : ℝ :=
  if lam ∈ Set.Ioo (dreamingBulkEdgeMinus α σSq δ t) (dreamingBulkEdgePlus α σSq δ t) then
    ((1 + t) / (2 * Real.pi * σSq)) *
      (Real.sqrt ((1 + t * mpBulkEdgeMinus α σSq δ) * (1 + t * mpBulkEdgePlus α σSq δ)) /
        (1 + t * (1 - lam)) ^ 2) *
      (Real.sqrt ((dreamingBulkEdgePlus α σSq δ t - lam) *
          (lam - dreamingBulkEdgeMinus α σSq δ t)) /
        (α * ((1 + t * δ) * lam - (1 + t) * δ)))
  else 0

theorem dreamingBulkDensity_def (α σSq δ t lam : ℝ) :
    dreamingBulkDensity α σSq δ t lam =
      if lam ∈ Set.Ioo (dreamingBulkEdgeMinus α σSq δ t) (dreamingBulkEdgePlus α σSq δ t) then
        ((1 + t) / (2 * Real.pi * σSq)) *
          (Real.sqrt ((1 + t * mpBulkEdgeMinus α σSq δ) * (1 + t * mpBulkEdgePlus α σSq δ)) /
            (1 + t * (1 - lam)) ^ 2) *
          (Real.sqrt ((dreamingBulkEdgePlus α σSq δ t - lam) *
              (lam - dreamingBulkEdgeMinus α σSq δ t)) /
            (α * ((1 + t * δ) * lam - (1 + t) * δ)))
      else 0 := by rfl

private lemma eigenvalueStream_sub {t x y : ℝ} (hx : 1 + t * x ≠ 0) (hy : 1 + t * y ≠ 0) :
    eigenvalueStream t y - eigenvalueStream t x =
      (1 + t) * (y - x) / ((1 + t * x) * (1 + t * y)) := by
  rw [eigenvalueStream_def, eigenvalueStream_def]; field_simp [hx, hy]; ring

private lemma eigenvalueStreamInv_sub {t u v : ℝ} (hu : 1 + t * (1 - u) ≠ 0)
    (hv : 1 + t * (1 - v) ≠ 0) :
    eigenvalueStreamInv t v - eigenvalueStreamInv t u =
      (1 + t) * (v - u) / ((1 + t * (1 - u)) * (1 + t * (1 - v))) := by
  rw [eigenvalueStreamInv_def, eigenvalueStreamInv_def]; field_simp [hu, hv]; ring

private lemma hasDerivAt_eigenvalueStream {t x : ℝ} (hx : 1 + t * x ≠ 0) :
    HasDerivAt (eigenvalueStream t) ((1 + t) / (1 + t * x) ^ 2) x := by
  rw [funext (eigenvalueStream_def t)]
  have hnum : HasDerivAt (fun z : ℝ ↦ (1 + t) * z) (1 + t) x :=
    ((hasDerivAt_id x).const_mul (1 + t)).congr_deriv (mul_one _)
  have hden : HasDerivAt (fun z : ℝ ↦ 1 + t * z) t x :=
    (((hasDerivAt_id x).const_mul t).const_add 1).congr_deriv (by ring)
  exact (hnum.div hden hx).congr_deriv (by ring)

/-- For `0 < α ≤ 1`, `0 < σSq`, `0 ≤ δ`, and `0 ≤ t`, `dreamingBulkMeasure α σSq δ t` has
explicit Lebesgue density `dreamingBulkDensity α σSq δ t`. -/
theorem dreamingBulkMeasure_eq_withDensity {α σSq δ t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hσ : 0 < σSq) (hδ : 0 ≤ δ) (ht : 0 ≤ t) :
    dreamingBulkMeasure α σSq δ t =
      volume.withDensity (fun lam ↦ ENNReal.ofReal (dreamingBulkDensity α σSq δ t lam)) := by
  rw [dreamingBulkMeasure_def, shiftedMPMeasure_eq_withDensity hα0 hα1 hσ δ]
  set xMinus := mpBulkEdgeMinus α σSq δ
  set xPlus := mpBulkEdgePlus α σSq δ
  have hxMinus_ge_δ : δ ≤ xMinus := by
    dsimp only [xMinus]; rw [mpBulkEdgeMinus_def]; nlinarith [sq_nonneg (1 - Real.sqrt α)]
  have hxLt : xMinus < xPlus := mpBulkEdgeMinus_lt_mpBulkEdgePlus hα0 hσ δ
  have ht1 : 0 < 1 + t := by linarith
  have hdenMinus : 0 < 1 + t * xMinus := by nlinarith
  have hdenPlus : 0 < 1 + t * xPlus := by nlinarith
  have h1_stream : ∀ z : ℝ, 1 + t * z ≠ 0 →
      1 + t * (1 - eigenvalueStream t z) = (1 + t) / (1 + t * z) := fun z hz ↦ by
    rw [eigenvalueStream_def]; field_simp [hz]; ring
  have himg : eigenvalueStream t '' Ioo xMinus xPlus =
      Ioo (dreamingBulkEdgeMinus α σSq δ t) (dreamingBulkEdgePlus α σSq δ t) := by
    ext lam; simp only [mem_image, mem_Ioo, dreamingBulkEdgeMinus_def, dreamingBulkEdgePlus_def]
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      have hdx : 0 < 1 + t * x := by nlinarith
      exact ⟨sub_pos.mp ((eigenvalueStream_sub hdenMinus.ne' hdx.ne').symm ▸
          div_pos (mul_pos ht1 (sub_pos.mpr hx1)) (mul_pos hdenMinus hdx)),
        sub_pos.mp ((eigenvalueStream_sub hdx.ne' hdenPlus.ne').symm ▸
          div_pos (mul_pos ht1 (sub_pos.mpr hx2)) (mul_pos hdx hdenPlus))⟩
    · rintro ⟨hlam1, hlam2⟩
      have h1_plus_pos : 0 < 1 + t * (1 - eigenvalueStream t xPlus) :=
        (h1_stream xPlus hdenPlus.ne').symm ▸ div_pos ht1 hdenPlus
      have h1_minus_pos : 0 < 1 + t * (1 - eigenvalueStream t xMinus) :=
        (h1_stream xMinus hdenMinus.ne').symm ▸ div_pos ht1 hdenMinus
      have h1_lam : 0 < 1 + t * (1 - lam) := by nlinarith
      refine ⟨eigenvalueStreamInv t lam, ⟨?_, ?_⟩,
        eigenvalueStream_eigenvalueStreamInv ht1.ne' h1_lam.ne'⟩
      · rw [← eigenvalueStreamInv_eigenvalueStream ht1.ne' hdenMinus.ne', ← sub_pos,
          eigenvalueStreamInv_sub h1_minus_pos.ne' h1_lam.ne']
        exact div_pos (mul_pos ht1 (sub_pos.mpr hlam1)) (mul_pos h1_minus_pos h1_lam)
      · rw [← eigenvalueStreamInv_eigenvalueStream ht1.ne' hdenPlus.ne', ← sub_pos,
          eigenvalueStreamInv_sub h1_lam.ne' h1_plus_pos.ne']
        exact div_pos (mul_pos ht1 (sub_pos.mpr hlam2)) (mul_pos h1_lam h1_plus_pos)
  refine map_withDensity_of_monotoneOn measurableSet_Ioo measurableSet_Ioo himg
    (fun _ hx ↦ by simp [shiftedMPDensity_def, xMinus, xPlus, hx])
    (fun _ hlam ↦ by simp [dreamingBulkDensity_def, hlam]) (measurable_eigenvalueStream t)
    (fun x hx ↦ (hasDerivAt_eigenvalueStream (by nlinarith [hx.1])).hasDerivWithinAt)
    (fun _ _ ↦ div_nonneg ht1.le (sq_nonneg _))
    (fun x hx y hy hxy ↦ by
      have hdx : 0 < 1 + t * x := by nlinarith [hx.1]
      have hdy : 0 < 1 + t * y := by nlinarith [hy.1]
      exact sub_nonneg.mp ((eigenvalueStream_sub hdx.ne' hdy.ne').symm ▸
        div_nonneg (mul_nonneg ht1.le (sub_nonneg.mpr hxy)) (mul_pos hdx hdy).le))
    (fun x hx ↦ ?_)
  have hfx : eigenvalueStream t x ∈
      Ioo (dreamingBulkEdgeMinus α σSq δ t) (dreamingBulkEdgePlus α σSq δ t) :=
    himg ▸ mem_image_of_mem _ hx
  have hdx : 0 < 1 + t * x := by nlinarith [hx.1]
  have hx_sub_δ : 0 < x - δ := by linarith [hx.1]
  rw [shiftedMPDensity_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hx hnot,
    dreamingBulkDensity_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hfx hnot]
  have hsub_plus : dreamingBulkEdgePlus α σSq δ t - eigenvalueStream t x =
      (1 + t) * (xPlus - x) / ((1 + t * x) * (1 + t * xPlus)) :=
    dreamingBulkEdgePlus_def α σSq δ t ▸ eigenvalueStream_sub hdx.ne' hdenPlus.ne'
  have hsub_minus : eigenvalueStream t x - dreamingBulkEdgeMinus α σSq δ t =
      (1 + t) * (x - xMinus) / ((1 + t * xMinus) * (1 + t * x)) :=
    dreamingBulkEdgeMinus_def α σSq δ t ▸ eigenvalueStream_sub hdenMinus.ne' hdx.ne'
  have hlin_den : (1 + t * δ) * eigenvalueStream t x - (1 + t) * δ =
      (1 + t) * (x - δ) / (1 + t * x) := by
    rw [eigenvalueStream_def]; field_simp [hdx.ne']; ring
  have hprod_rad : (dreamingBulkEdgePlus α σSq δ t - eigenvalueStream t x) *
      (eigenvalueStream t x - dreamingBulkEdgeMinus α σSq δ t) =
      ((1 + t) ^ 2 / ((1 + t * x) ^ 2 * ((1 + t * xMinus) * (1 + t * xPlus)))) *
        ((xPlus - x) * (x - xMinus)) := by
    rw [hsub_plus, hsub_minus]; field_simp [hdx.ne', hdenMinus.ne', hdenPlus.ne']
  have hcoef_nonneg : 0 ≤ (1 + t) ^ 2 /
      ((1 + t * x) ^ 2 * ((1 + t * xMinus) * (1 + t * xPlus))) := by positivity
  have hsqrt_prod : Real.sqrt ((dreamingBulkEdgePlus α σSq δ t - eigenvalueStream t x) *
      (eigenvalueStream t x - dreamingBulkEdgeMinus α σSq δ t)) =
      ((1 + t) / ((1 + t * x) * Real.sqrt ((1 + t * xMinus) * (1 + t * xPlus)))) *
        Real.sqrt ((xPlus - x) * (x - xMinus)) := by
    rw [hprod_rad, Real.sqrt_mul hcoef_nonneg, Real.sqrt_div (sq_nonneg (1 + t)),
      Real.sqrt_mul (sq_nonneg (1 + t * x)), Real.sqrt_sq ht1.le, Real.sqrt_sq hdx.le]
  have hsqrt_den_pos : 0 < Real.sqrt ((1 + t * xMinus) * (1 + t * xPlus)) :=
    Real.sqrt_pos.mpr (mul_pos hdenMinus hdenPlus)
  rw [h1_stream x hdx.ne', hlin_den, hsqrt_prod]
  dsimp only [xMinus, xPlus] at hsqrt_den_pos ⊢
  field_simp [ht1.ne', hdx.ne', hσ.ne', hα0.ne', hx_sub_δ.ne', hsqrt_den_pos.ne', Real.pi_ne_zero]

/-! ### Setting specializations and infinite-dreaming-time projector limit -/

/-- Limiting spectral measure in the basic storing setting (`σ^2 = 1`, `δ = 0`, `λ^0_peak = 0`). -/
noncomputable def basicLimitingMeasure (α t : ℝ) : Measure ℝ := limitingDreamingMeasure α 1 0 0 t

theorem basicLimitingMeasure_def (α t : ℝ) :
    basicLimitingMeasure α t = limitingDreamingMeasure α 1 0 0 t := by rfl

@[simp] theorem basicLimitingMeasure_zero (α : ℝ) :
    basicLimitingMeasure α 0 = limitingHebbianMeasure α 1 0 0 := by simp [basicLimitingMeasure_def]

/-- `ProbabilityMeasure ℝ` wrapper for `basicLimitingMeasure` (`0 ≤ α ≤ 1`). -/
noncomputable def basicLimitingProbMeasure {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (t : ℝ) :
    ProbabilityMeasure ℝ := limitingDreamingProbMeasure hα0 hα1 1 0 0 t

@[simp] theorem basicLimitingProbMeasure_toMeasure {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (t : ℝ) :
    (basicLimitingProbMeasure hα0 hα1 t : Measure ℝ) = basicLimitingMeasure α t := by rfl

/-- Limiting spectral measure in the supervised storing setting (`σ^2 = r^2`, `δ = 0`,
`λ^0_peak = 0`). -/
noncomputable def supervisedLimitingMeasure (α r t : ℝ) : Measure ℝ :=
  limitingDreamingMeasure α (r ^ 2) 0 0 t

theorem supervisedLimitingMeasure_def (α r t : ℝ) :
    supervisedLimitingMeasure α r t = limitingDreamingMeasure α (r ^ 2) 0 0 t := by rfl

/-- `ProbabilityMeasure ℝ` wrapper for `supervisedLimitingMeasure` (`0 ≤ α ≤ 1`). -/
noncomputable def supervisedLimitingProbMeasure {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (r t : ℝ) :
    ProbabilityMeasure ℝ := limitingDreamingProbMeasure hα0 hα1 (r ^ 2) 0 0 t

@[simp] theorem supervisedLimitingProbMeasure_toMeasure {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (r t : ℝ) :
    (supervisedLimitingProbMeasure hα0 hα1 r t : Measure ℝ) =
      supervisedLimitingMeasure α r t := by rfl

/-- Limiting spectral measure in the unsupervised storing setting (`σ^2 = r^2`,
`δ = λ^0_peak = α (1 - r^2)`). -/
noncomputable def unsupervisedLimitingMeasure (α r t : ℝ) : Measure ℝ :=
  limitingDreamingMeasure α (r ^ 2) (α * (1 - r ^ 2)) (α * (1 - r ^ 2)) t

theorem unsupervisedLimitingMeasure_def (α r t : ℝ) :
    unsupervisedLimitingMeasure α r t =
      limitingDreamingMeasure α (r ^ 2) (α * (1 - r ^ 2)) (α * (1 - r ^ 2)) t := by rfl

/-- `ProbabilityMeasure ℝ` wrapper for `unsupervisedLimitingMeasure` (`0 ≤ α ≤ 1`). -/
noncomputable def unsupervisedLimitingProbMeasure {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (r t : ℝ) :
    ProbabilityMeasure ℝ :=
  limitingDreamingProbMeasure hα0 hα1 (r ^ 2) (α * (1 - r ^ 2)) (α * (1 - r ^ 2)) t

@[simp] theorem unsupervisedLimitingProbMeasure_toMeasure {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (r t : ℝ) :
    (unsupervisedLimitingProbMeasure hα0 hα1 r t : Measure ℝ) =
      unsupervisedLimitingMeasure α r t := by rfl

@[simp] theorem supervisedLimitingMeasure_one (α t : ℝ) :
    supervisedLimitingMeasure α 1 t = basicLimitingMeasure α t := by
  simp [supervisedLimitingMeasure_def, basicLimitingMeasure_def]

@[simp] theorem unsupervisedLimitingMeasure_one (α t : ℝ) :
    unsupervisedLimitingMeasure α 1 t = basicLimitingMeasure α t := by
  simp [unsupervisedLimitingMeasure_def, basicLimitingMeasure_def]

/-- At `t = 0` and `r = 1`, `supervisedLimitingMeasure` reduces to `basicLimitingMeasure α 0`. -/
theorem supervisedLimitingMeasure_one_zero (α : ℝ) :
    supervisedLimitingMeasure α 1 0 = basicLimitingMeasure α 0 := supervisedLimitingMeasure_one α 0

/-- At `t = 0` and `r = 1`, `unsupervisedLimitingMeasure` reduces to `basicLimitingMeasure α 0`. -/
theorem unsupervisedLimitingMeasure_one_zero (α : ℝ) :
    unsupervisedLimitingMeasure α 1 0 = basicLimitingMeasure α 0 :=
  unsupervisedLimitingMeasure_one α 0

@[simp] theorem supervisedLimitingProbMeasure_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (t : ℝ) :
    supervisedLimitingProbMeasure hα0 hα1 1 t = basicLimitingProbMeasure hα0 hα1 t :=
  Subtype.ext (supervisedLimitingMeasure_one α t)

@[simp] theorem unsupervisedLimitingProbMeasure_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (t : ℝ) :
    unsupervisedLimitingProbMeasure hα0 hα1 1 t = basicLimitingProbMeasure hα0 hα1 t :=
  Subtype.ext (unsupervisedLimitingMeasure_one α t)

/-- Limiting spectral measure `(1 - α) δ_0 + α δ_1` of the Kanter–Sompolinsky projector network. -/
noncomputable def projectorSpectrumMeasure (α : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - α) • Measure.dirac 0 + ENNReal.ofReal α • Measure.dirac 1

theorem projectorSpectrumMeasure_def (α : ℝ) :
    projectorSpectrumMeasure α =
      ENNReal.ofReal (1 - α) • Measure.dirac 0 + ENNReal.ofReal α • Measure.dirac 1 := by rfl

/-- `projectorSpectrumMeasure α` is a probability measure for `0 ≤ α ≤ 1`. -/
theorem isProbabilityMeasure_projectorSpectrumMeasure {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsProbabilityMeasure (projectorSpectrumMeasure α) :=
  isProbabilityMeasure_convex_add hα0 hα1 _ _

/-- `ProbabilityMeasure ℝ` wrapper for `projectorSpectrumMeasure` (`0 ≤ α ≤ 1`). -/
noncomputable def projectorSpectrumProbMeasure {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ProbabilityMeasure ℝ :=
  ⟨projectorSpectrumMeasure α, isProbabilityMeasure_projectorSpectrumMeasure hα0 hα1⟩

@[simp] theorem projectorSpectrumProbMeasure_toMeasure {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (projectorSpectrumProbMeasure hα0 hα1 : Measure ℝ) = projectorSpectrumMeasure α := by rfl

private lemma tendsto_eigenvalueStream_atTop {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t : ℝ ↦ eigenvalueStream t x) atTop (𝓝 1) := by
  have hden_atTop : Tendsto (fun t : ℝ ↦ 1 + t * x) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 (Tendsto.atTop_mul_const hx tendsto_id)
  have hlim : Tendsto (fun t : ℝ ↦ 1 + (x - 1) * (1 + t * x)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hden_atTop))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hpos : 0 < 1 + t * x := by positivity
  rw [eigenvalueStream_def]; field_simp [hpos.ne']; ring

/-- Weak convergence of `basicLimitingProbMeasure` to the two-atom projector spectrum
`(1 - α) δ_0 + α δ_1` as dreaming time `t → ∞` (`0 ≤ α ≤ 1`). -/
theorem tendsto_basicLimitingProbMeasure_atTop {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    Tendsto (fun t : ℝ ↦ basicLimitingProbMeasure hα0 hα1 t) atTop
      (𝓝 (projectorSpectrumProbMeasure hα0 hα1)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have := isProbabilityMeasure_marchenkoPasturMeasure hα0
  have hint_proj : ∫ y, f y ∂(projectorSpectrumProbMeasure hα0 hα1 : Measure ℝ) =
      (1 - α) * f 0 + α * f 1 := by
    rw [projectorSpectrumProbMeasure_toMeasure, projectorSpectrumMeasure_def,
      integral_convex_add hα0 hα1, integral_dirac, integral_dirac]
  have hint_basic : ∀ t : ℝ, ∫ y, f y ∂(basicLimitingProbMeasure hα0 hα1 t : Measure ℝ) =
      (1 - α) * f 0 + α * ∫ x, f (eigenvalueStream t x) ∂marchenkoPasturMeasure α := fun t ↦ by
    have := isProbabilityMeasure_dreamingBulkMeasure hα0 1 0 t
    rw [basicLimitingProbMeasure_toMeasure, basicLimitingMeasure_def,
      limitingDreamingMeasure_eq_peak_add_bulk, eigenvalueStream_zero_right,
      integral_convex_add hα0 hα1, integral_dirac, dreamingBulkMeasure_def,
      shiftedMPMeasure_one_zero,
      integral_map (measurable_eigenvalueStream t).aemeasurable f.continuous.aestronglyMeasurable]
  simp_rw [hint_proj, hint_basic]
  have hae_pos : ∀ᵐ x ∂marchenkoPasturMeasure α, 0 < x := by
    have h0 : ∀ᵐ x ∂marchenkoPasturMeasure α, x ≠ 0 :=
      ae_iff.mpr (by simpa using marchenkoPasturMeasure_singleton_zero_eq_zero hα1)
    filter_upwards [ae_mem_Icc_marchenkoPasturMeasure α, h0] with x hx hx0
    exact lt_of_le_of_ne hx.1 hx0.symm
  have hbulk_lim : Tendsto (fun t : ℝ ↦ ∫ x, f (eigenvalueStream t x) ∂marchenkoPasturMeasure α)
      atTop (𝓝 (f 1)) := by
    have hconst : ∫ _ : ℝ, f 1 ∂marchenkoPasturMeasure α = f 1 := by simp
    rw [← hconst]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖)
      (Filter.Eventually.of_forall fun t ↦
        (f.continuous.measurable.comp (measurable_eigenvalueStream t)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun _ ↦ ae_of_all _ fun _ ↦ f.norm_coe_le_norm _)
      (integrable_const ‖f‖) ?_
    filter_upwards [hae_pos] with x hx
    exact f.continuous.continuousAt.tendsto.comp (tendsto_eigenvalueStream_atTop hx)
  exact tendsto_const_nhds.add (tendsto_const_nhds.mul hbulk_lim)

/-- Weak convergence of `supervisedLimitingProbMeasure` at `r = 1` to `projectorSpectrumProbMeasure`
as `t → ∞` (`0 ≤ α ≤ 1`). -/
theorem tendsto_supervisedLimitingProbMeasure_one_atTop {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    Tendsto (fun t : ℝ ↦ supervisedLimitingProbMeasure hα0 hα1 1 t) atTop
      (𝓝 (projectorSpectrumProbMeasure hα0 hα1)) := by
  simp_rw [supervisedLimitingProbMeasure_one]
  exact tendsto_basicLimitingProbMeasure_atTop hα0 hα1

/-- Weak convergence of `unsupervisedLimitingProbMeasure` at `r = 1` to
`projectorSpectrumProbMeasure` as `t → ∞` (`0 ≤ α ≤ 1`). -/
theorem tendsto_unsupervisedLimitingProbMeasure_one_atTop {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    Tendsto (fun t : ℝ ↦ unsupervisedLimitingProbMeasure hα0 hα1 1 t) atTop
      (𝓝 (projectorSpectrumProbMeasure hα0 hα1)) := by
  simp_rw [unsupervisedLimitingProbMeasure_one]
  exact tendsto_basicLimitingProbMeasure_atTop hα0 hα1

/-! ### Marchenko–Pastur cubic and inverse moments -/

/-- Integrability of `x ↦ x ^ 3` under `ProbabilityTheory.marchenkoPasturMeasure α`. -/
theorem integrable_cube_marchenkoPasturMeasure (α : ℝ) :
    Integrable (fun x ↦ x ^ 3) (ProbabilityTheory.marchenkoPasturMeasure α) := by
  rcases lt_or_ge α 0 with hneg | hα
  · rw [marchenkoPasturMeasure_of_neg hneg]; exact integrable_zero_measure
  · exact marchenkoPasturMeasure_eq_marchenkoPastur hα ▸
      TauCeti.Probability.integrable_pow_marchenkoPastur ⟨α, hα⟩ 3

/-- Third moment `∫ x^3 d(marchenkoPasturMeasure α) = α^2 + 3 α + 1` for `0 ≤ α`. -/
theorem integral_cube_marchenkoPasturMeasure {α : ℝ} (hα : 0 ≤ α) :
    ∫ x, x ^ 3 ∂ProbabilityTheory.marchenkoPasturMeasure α = α ^ 2 + 3 * α + 1 := by
  let y : ℝ≥0 := ⟨α, hα⟩
  change ∫ x, x ^ 3 ∂ProbabilityTheory.marchenkoPasturMeasure y = (y : ℝ) ^ 2 + 3 * (y : ℝ) + 1
  rw [marchenkoPasturMeasure_coe_nnreal, TauCeti.Probability.integral_pow_three_marchenkoPastur]
  ring

private lemma integral_sqrt_mul_sub_mul_sub_div_sq {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∫ x in a..b, Real.sqrt ((x - a) * (b - x)) / x ^ 2 =
      Real.pi * ((a + b) / (2 * Real.sqrt (a * b)) - 1) := by
  have hb : 0 < b := ha.trans hab
  let h : ℝ → ℝ := fun x ↦ Real.sqrt ((x - a) * (b - x)) * x⁻¹
  let h' : ℝ → ℝ := fun x ↦
    ((a + b) / 2) * (1 / (x * Real.sqrt ((x - a) * (b - x)))) -
      1 / Real.sqrt ((x - a) * (b - x)) - Real.sqrt ((x - a) * (b - x)) / x ^ 2
  have hcont : ContinuousOn h (Icc a b) :=
    ContinuousOn.mul (by fun_prop) (continuousOn_inv₀.mono fun _ (hx : _ ∈ Icc a b) ↦
      (ha.trans_le hx.1).ne')
  have hderiv : ∀ x ∈ Ioo a b, HasDerivAt h (h' x) x := fun x hx ↦ by
    have hx_pos : 0 < x := ha.trans hx.1
    have hrad_pos : 0 < Real.sqrt ((x - a) * (b - x)) :=
      Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
    refine ((TauCeti.hasDerivAt_sqrt_mul_sub_mul_sub hx).mul
      (hasDerivAt_inv hx_pos.ne')).congr_deriv ?_
    dsimp only [h']; field_simp [hx_pos.ne', hrad_pos.ne']; ring
  have hint1 := TauCeti.intervalIntegrable_one_div_mul_sqrt_mul_sub_mul_sub ha hb
  have hint2 := TauCeti.intervalIntegrable_one_div_sqrt_mul_sub_mul_sub (a := a) (b := b)
  have hint3 : IntervalIntegrable (fun x ↦ Real.sqrt ((x - a) * (b - x)) / x ^ 2) volume a b :=
    (ContinuousOn.div (s := Icc a b) (by fun_prop) (by fun_prop) fun _ hx ↦
      pow_ne_zero 2 (ha.trans_le hx.1).ne').intervalIntegrable_of_Icc hab.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hcont hderiv
    (((hint1.const_mul ((a + b) / 2)).sub hint2).sub hint3)
  simp only [h, sub_self, mul_zero, zero_mul, Real.sqrt_zero] at hftc
  have hsplit : ∫ x in a..b, h' x =
      ((a + b) / 2) * (∫ x in a..b, 1 / (x * Real.sqrt ((x - a) * (b - x)))) -
        (∫ x in a..b, 1 / Real.sqrt ((x - a) * (b - x))) -
        ∫ x in a..b, Real.sqrt ((x - a) * (b - x)) / x ^ 2 := by
    dsimp only [h']
    rw [intervalIntegral.integral_sub ((hint1.const_mul ((a + b) / 2)).sub hint2) hint3,
      intervalIntegral.integral_sub (hint1.const_mul ((a + b) / 2)) hint2,
      intervalIntegral.integral_const_mul]
  rw [hsplit, TauCeti.integral_one_div_mul_sqrt_mul_sub_mul_sub ha hab,
    TauCeti.integral_one_div_sqrt_mul_sub_mul_sub hab] at hftc
  have hsqrt_ab : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
  linarith [show ((a + b) / 2) * (Real.pi / Real.sqrt (a * b)) - Real.pi =
    Real.pi * ((a + b) / (2 * Real.sqrt (a * b)) - 1) by field_simp [hsqrt_ab.ne']]

/-- Integrability of `x ↦ x⁻¹` under `ProbabilityTheory.marchenkoPasturMeasure α` whenever
`α < 1` (so the Marchenko–Pastur support stays bounded away from `0`). -/
theorem integrable_inv_marchenkoPasturMeasure {α : ℝ} (hα1 : α < 1) :
    Integrable (fun x ↦ x⁻¹) (ProbabilityTheory.marchenkoPasturMeasure α) := by
  rcases lt_trichotomy α 0 with hneg | rfl | hpos
  · rw [marchenkoPasturMeasure_of_neg hneg]; exact integrable_zero_measure
  · rw [marchenkoPasturMeasure_zero]; exact integrable_dirac (by simp)
  · rw [marchenkoPasturMeasure_eq_withDensity_of_le_one hpos hα1.le,
      integrable_withDensity_iff (measurable_marchenkoPasturDensity α).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hsqrt_lt : Real.sqrt α < 1 := by simpa using Real.sqrt_lt_sqrt hpos.le hα1
    have ha : 0 < marchenkoPasturLowerEdge α := by
      rw [marchenkoPasturLowerEdge_def]; exact sq_pos_of_pos (sub_pos.mpr hsqrt_lt)
    refine ((integrable_marchenkoPasturDensity α).const_mul (marchenkoPasturLowerEdge α)⁻¹).mono'
      (Measurable.mul measurable_inv
        (measurable_marchenkoPasturDensity α).ennreal_ofReal.ennreal_toReal).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [ENNReal.toReal_ofReal (marchenkoPasturDensity_nonneg α x)]
    by_cases hx : x ∈ Ioo (marchenkoPasturLowerEdge α) (marchenkoPasturUpperEdge α)
    · have hx_pos : 0 < x := ha.trans hx.1
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hx_pos.le)
        (marchenkoPasturDensity_nonneg α x))]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ ha hx.1.le) (marchenkoPasturDensity_nonneg α x)
    · simp [marchenkoPasturDensity_of_notMem_Ioo hx]

/-- First inverse moment `∫ x⁻¹ d(marchenkoPasturMeasure α) = (1 - α)⁻¹` for `0 ≤ α < 1`. -/
theorem integral_inv_marchenkoPasturMeasure {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∫ x, x⁻¹ ∂ProbabilityTheory.marchenkoPasturMeasure α = (1 - α)⁻¹ := by
  rcases hα0.eq_or_lt with rfl | hpos
  · simp
  · rw [marchenkoPasturMeasure_eq_withDensity_of_le_one hpos hα1.le,
      integral_withDensity_eq_integral_toReal_smul
        (measurable_marchenkoPasturDensity α).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    set a := marchenkoPasturLowerEdge α
    set b := marchenkoPasturUpperEdge α
    have hsqrt_lt : Real.sqrt α < 1 := by simpa using Real.sqrt_lt_sqrt hpos.le hα1
    have ha : 0 < a := by
      dsimp only [a]; rw [marchenkoPasturLowerEdge_def]; exact sq_pos_of_pos (sub_pos.mpr hsqrt_lt)
    have hab : a < b := marchenkoPasturLowerEdge_lt_marchenkoPasturUpperEdge_iff.mpr hpos
    have hsupp : ∫ x, (ENNReal.ofReal (marchenkoPasturDensity α x)).toReal • x⁻¹ =
        ∫ x in Ioo a b, (2 * Real.pi * α)⁻¹ * (Real.sqrt ((x - a) * (b - x)) / x ^ 2) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have hx' : x ∉ Ioo (marchenkoPasturLowerEdge α) (marchenkoPasturUpperEdge α) := hx
        simp [marchenkoPasturDensity_of_notMem_Ioo hx']]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have hx_pos : 0 < x := ha.trans hx.1
      rw [ENNReal.toReal_ofReal (marchenkoPasturDensity_nonneg α x),
        marchenkoPasturDensity_of_mem_Ioo hpos hx, smul_eq_mul]
      dsimp only [a, b]; field_simp [Real.pi_ne_zero, hpos.ne', hx_pos.ne']
    rw [hsupp, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hab.le, integral_sqrt_mul_sub_mul_sub_div_sq ha hab]
    have hsum : a + b = 2 * (1 + α) := by
      linarith [marchenkoPasturLowerEdge_add_marchenkoPasturUpperEdge_div_two hpos.le]
    have hprod : Real.sqrt (a * b) = 1 - α := by
      rw [sqrt_marchenkoPasturLowerEdge_mul_marchenkoPasturUpperEdge hpos.le,
        abs_of_pos (sub_pos.mpr hα1)]
    have hsub : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
    rw [hsum, hprod]; field_simp [Real.pi_ne_zero, hpos.ne', hsub]; ring

end Papers.arxiv_2401_16114
