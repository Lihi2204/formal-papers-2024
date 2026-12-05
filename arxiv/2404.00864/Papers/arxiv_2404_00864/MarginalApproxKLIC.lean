module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Reinhard Hansen, Chen Tong,
   "Convolution-t Distributions", arXiv:2404.00864 (v1), https://arxiv.org/abs/2404.00864v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.RiskMeasure
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_2404_00864.CharFunInversion
public import Papers.arxiv_2404_00864.LikelihoodDefs
public import Papers.arxiv_2404_00864.MarginalMoments
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.Monotone
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.Distributions.MultivariateT.Marginal
import TauCeti.Probability.Distributions.StudentT.Cdf
import TauCeti.Probability.Distributions.StudentT.Moments
import TauCeti.Probability.Quantile.Map

/-!
# Moment-Matched Student-$t$ Marginal Approximations, Tail Risk, and KLIC

This module formalizes Section 2.2.1 (`(eq:Std-t-density-fit-1)`, Value-at-Risk, and Expected
Shortfall) and Section 5 (`sec:Approximating`, `(eq:Std-t-density-fit)`, four-moment matching,
and the Kullback–Leibler Information Criterion) of Hansen and Tong (2024, `arXiv:2404.00864v1`)
under standard Lean axioms.

* `(eq:Std-t-density-fit-1)` & `(eq:Std-t-density-fit)` (`Convolt.tex` L534–540, L1275–1281):
  `locationScaleTMeasure`, `locationScaleTPDFReal`, `stdLocationScaleTPDFReal`, `momentMatchedNu`,
  `momentMatchedScaleSq`, `momentMatchedTMeasure`, `momentMatchedTPDFReal_eq_fit1`,
  `momentMatchedTPDFReal_eq_stdFit`, `momentMatchedTMeasure_moments_match`,
  `stdConvTBaseMeasure_marginal_moments_match`.
* VaR, repaired Expected Shortfall & `Convolt.tex` line 546 counterexamples:
  `valueAtRisk_locationScaleTMeasure`, `neg_expectedShortfall_map_neg`,
  `expectedShortfall_locationScaleTMeasure_eq`, `sourceESLine546`,
  `sourceESLine546_counterexample_scale_zero_mean`, `sourceESLine546_counterexample_nonzero_mean`.
* Marginal density positivity & KLIC (`Convolt.tex` L1285–1294): `convTMarginalPDFReal_pos`,
  `klic`, `klic_eq_neg_toReal_klDiv`, `klic_nonpos`, `klic_eq_zero_iff`,
  `integrable_llr_convTMarginal_locationScaleT`, `klic_convTMarginal_locationScaleT`.
-/

public section
noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2404_00864

open TauCeti.Probability

/-! ### 1. Univariate Location-Scale Student-$t$ Laws and Moment-Matched Parameters -/

section LocationScaleT

/-- Univariate location-scale Student-$t$ law of $Y = \mu + \sigma T_\nu$ ($T_\nu \sim t_\nu$). -/
def locationScaleTMeasure (μ σ ν : ℝ) : Measure ℝ :=
  (studentTMeasure ν).map fun t => μ + σ * t

theorem locationScaleTMeasure_def (μ σ ν : ℝ) :
    locationScaleTMeasure μ σ ν = (studentTMeasure ν).map fun t => μ + σ * t := by rfl

/-- Real density of the univariate location-scale Student-$t$ distribution with location `μ`,
squared scale `σSq = σ ^ 2`, and degrees of freedom `ν`, guarded by `0 < ν ∧ 0 < σSq`. -/
def locationScaleTPDFReal (μ σSq ν y : ℝ) : ℝ :=
  if 0 < ν ∧ 0 < σSq then
    (Real.Gamma ((ν + 1) / 2) / Real.Gamma (ν / 2)) * (ν * π * σSq) ^ (-(1 / 2 : ℝ)) *
      (1 + (y - μ) ^ 2 / (ν * σSq)) ^ (-((ν + 1) / 2))
  else 0

theorem locationScaleTPDFReal_def (μ σSq ν y : ℝ) : locationScaleTPDFReal μ σSq ν y =
    if 0 < ν ∧ 0 < σSq then
      (Real.Gamma ((ν + 1) / 2) / Real.Gamma (ν / 2)) * (ν * π * σSq) ^ (-(1 / 2 : ℝ)) *
        (1 + (y - μ) ^ 2 / (ν * σSq)) ^ (-((ν + 1) / 2))
    else 0 := by rfl

/-- Explicit location-scale Student-$t$ density formula when `0 < σSq` and `0 < ν`. -/
theorem locationScaleTPDFReal_of_pos (μ : ℝ) {σSq ν : ℝ} (hσSq : 0 < σSq) (hν : 0 < ν) (y : ℝ) :
    locationScaleTPDFReal μ σSq ν y =
      (Real.Gamma ((ν + 1) / 2) / Real.Gamma (ν / 2)) * (ν * π * σSq) ^ (-(1 / 2 : ℝ)) *
        (1 + (y - μ) ^ 2 / (ν * σSq)) ^ (-((ν + 1) / 2)) := by
  rw [locationScaleTPDFReal_def, ite_eq_left_iff.mpr fun h => absurd ⟨hν, hσSq⟩ h]

/-- Rescaling identity `f_{μ, σ^2, ν}(y) = σ⁻¹ f_{t_ν}((y - μ) / σ)` for `0 < σ`, `0 < ν`. -/
theorem locationScaleTPDFReal_eq_inv_mul_studentTPDFReal (μ : ℝ) {σ ν : ℝ} (hσ : 0 < σ)
    (hν : 0 < ν) (y : ℝ) :
    locationScaleTPDFReal μ (σ ^ 2) ν y = σ⁻¹ * studentTPDFReal ν ((y - μ) / σ) := by
  have hνπ : 0 < ν * π := mul_pos hν pi_pos
  rw [locationScaleTPDFReal_of_pos μ (sq_pos_of_pos hσ) hν y,
    studentTPDFReal_of_pos hν ((y - μ) / σ)]
  have hscale : (ν * π * σ ^ 2) ^ (-(1 / 2 : ℝ)) = (√(ν * π) * σ)⁻¹ := by
    rw [rpow_neg (by positivity), ← sqrt_eq_rpow, sqrt_mul hνπ.le, sqrt_sq hσ.le]
  rw [hscale, show (y - μ) ^ 2 / (ν * σ ^ 2) = ((y - μ) / σ) ^ 2 / ν by
    field_simp [hσ.ne', hν.ne']]
  field_simp [(Real.Gamma_pos_of_pos (half_pos hν)).ne', (sqrt_pos.mpr hνπ).ne', hσ.ne']

/-- Nonnegativity of `locationScaleTPDFReal` for all real arguments. -/
theorem locationScaleTPDFReal_nonneg (μ σSq ν y : ℝ) : 0 ≤ locationScaleTPDFReal μ σSq ν y := by
  rw [locationScaleTPDFReal_def]; split_ifs with h
  · have := Real.Gamma_pos_of_pos (by linarith [h.1] : 0 < (ν + 1) / 2)
    have := Real.Gamma_pos_of_pos (half_pos h.1)
    have := mul_pos (mul_pos h.1 pi_pos) h.2; have := mul_pos h.1 h.2; positivity
  · exact le_rfl

/-- Strict positivity of `locationScaleTPDFReal` when `0 < σSq` and `0 < ν`. -/
theorem locationScaleTPDFReal_pos (μ : ℝ) {σSq ν : ℝ} (hσSq : 0 < σSq) (hν : 0 < ν) (y : ℝ) :
    0 < locationScaleTPDFReal μ σSq ν y := by
  rw [locationScaleTPDFReal_of_pos μ hσSq hν y]
  have hG := div_pos (Real.Gamma_pos_of_pos (by linarith : 0 < (ν + 1) / 2))
    (Real.Gamma_pos_of_pos (half_pos hν))
  have h1 : 0 < ν * π * σSq := mul_pos (mul_pos hν pi_pos) hσSq
  have h2 : 0 < 1 + (y - μ) ^ 2 / (ν * σSq) := by have := mul_pos hν hσSq; positivity
  exact mul_pos (mul_pos hG (rpow_pos_of_pos h1 _)) (rpow_pos_of_pos h2 _)

/-- Continuity of `y ↦ locationScaleTPDFReal μ σSq ν y`. -/
theorem continuous_locationScaleTPDFReal (μ σSq ν : ℝ) :
    Continuous (locationScaleTPDFReal μ σSq ν) := by
  by_cases h : 0 < ν ∧ 0 < σSq
  · rw [funext (locationScaleTPDFReal_of_pos μ h.2 h.1)]
    refine Continuous.mul continuous_const
      (Continuous.rpow_const (by fun_prop) fun y => Or.inl ?_)
    have := mul_pos h.1 h.2; positivity
  · rw [show locationScaleTPDFReal μ σSq ν = fun _ => 0 from
      funext fun y => by simp [locationScaleTPDFReal_def, h]]; exact continuous_const

@[fun_prop]
theorem measurable_locationScaleTPDFReal (μ σSq ν : ℝ) :
    Measurable (locationScaleTPDFReal μ σSq ν) :=
  (continuous_locationScaleTPDFReal μ σSq ν).measurable

/-- `locationScaleTMeasure μ σ ν` is a probability measure whenever `0 < ν`. -/
theorem isProbabilityMeasure_locationScaleTMeasure (μ σ : ℝ) {ν : ℝ} (hν : 0 < ν) :
    IsProbabilityMeasure (locationScaleTMeasure μ σ ν) := by
  have := isProbabilityMeasure_studentTMeasure hν; rw [locationScaleTMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- Lebesgue density representation of `locationScaleTMeasure μ σ ν` for `0 < σ`, `0 < ν`. -/
theorem locationScaleTMeasure_eq_withDensity (μ : ℝ) {σ ν : ℝ} (hσ : 0 < σ) (hν : 0 < ν) :
    locationScaleTMeasure μ σ ν =
      volume.withDensity fun y => ENNReal.ofReal (locationScaleTPDFReal μ (σ ^ 2) ν y) := by
  rw [locationScaleTMeasure_def, studentTMeasure_def, map_affine_withDensity_volume _ hσ.ne']
  congr 1; ext y; rw [affineDensity_apply, abs_of_pos hσ, studentTPDF_eq_ofReal,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hσ.le),
    locationScaleTPDFReal_eq_inv_mul_studentTPDFReal μ hσ hν y]

/-- Variance-standardized Student-$t$ density with mean `μ`, variance `variance`, and `ν > 2`. -/
def stdLocationScaleTPDFReal (μ variance ν y : ℝ) : ℝ :=
  locationScaleTPDFReal μ (variance * ((ν - 2) / ν)) ν y

theorem stdLocationScaleTPDFReal_def (μ variance ν y : ℝ) :
    stdLocationScaleTPDFReal μ variance ν y =
      locationScaleTPDFReal μ (variance * ((ν - 2) / ν)) ν y := by rfl

/-- Explicit standardized Student-$t$ density formula when `0 < variance` and `2 < ν`. -/
theorem stdLocationScaleTPDFReal_of_pos (μ : ℝ) {variance ν : ℝ} (hvar : 0 < variance)
    (hν : 2 < ν) (y : ℝ) : stdLocationScaleTPDFReal μ variance ν y =
      (Real.Gamma ((ν + 1) / 2) / Real.Gamma (ν / 2)) *
        ((ν - 2) * π * variance) ^ (-(1 / 2 : ℝ)) *
        (1 + (y - μ) ^ 2 / ((ν - 2) * variance)) ^ (-((ν + 1) / 2)) := by
  have hν0 : 0 < ν := by linarith
  have hσSq : 0 < variance * ((ν - 2) / ν) := mul_pos hvar (div_pos (by linarith) hν0)
  rw [stdLocationScaleTPDFReal_def, locationScaleTPDFReal_of_pos μ hσSq hν0 y,
    show ν * π * (variance * ((ν - 2) / ν)) = (ν - 2) * π * variance by field_simp [hν0.ne'],
    show ν * (variance * ((ν - 2) / ν)) = (ν - 2) * variance by field_simp [hν0.ne']]

end LocationScaleT

section MomentMatching

private lemma sum_eBlock_norm_sq {κ : Type*} [Fintype κ] [DecidableEq κ] {ι : κ → Type*}
    [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)] (β : EuclideanSpace ℝ ((k : κ) × ι k)) :
    ∑ k : κ, ‖(eBlock (ι := ι) k)ᵀ.toEuclideanLin β‖ ^ 2 = ‖β‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, toEuclideanLin_transpose_eBlock, Real.norm_eq_abs, sq_abs]
  exact (Fintype.sum_sigma fun p : (k : κ) × ι k => β.ofLp p ^ 2).symm

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]

/-- Nonnegativity of the marginal variance `convTMarginalScaleSq`. -/
theorem convTMarginalScaleSq_nonneg (ν : κ → ℝ) (β : EuclideanSpace ℝ ((k : κ) × ι k)) :
    0 ≤ convTMarginalScaleSq ι ν β := by
  rw [convTMarginalScaleSq_def]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Positivity of `convTMarginalScaleSq ι ν β` when `∀ k, 2 < ν k` iff `β ≠ 0`. -/
theorem convTMarginalScaleSq_pos_iff {ν : κ → ℝ} (hν : ∀ k, 2 < ν k)
    (β : EuclideanSpace ℝ ((k : κ) × ι k)) : 0 < convTMarginalScaleSq ι ν β ↔ β ≠ 0 := by
  refine ⟨fun hpos hβ => ?_, fun hβ => ?_⟩
  · subst hβ; simp [convTMarginalScaleSq_def, convTClusterScale_def, map_zero] at hpos
  have hnorm : 0 < ∑ k : κ, ‖(eBlock (ι := ι) k)ᵀ.toEuclideanLin β‖ ^ 2 := by
    rw [sum_eBlock_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hβ)
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnorm.ne'
  rw [convTMarginalScaleSq_def]
  refine Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨k₀, Finset.mem_univ k₀, ?_⟩
  rw [convTClusterScale_sq ι hν β k₀]
  exact mul_pos (div_pos (by linarith [hν k₀]) (by linarith [hν k₀]))
    (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hk₀))

/-- Strict positivity of excess kurtosis `κ_{Y_1}` when `∀ k, 4 < ν k` and `ω'ω ≠ 0`. -/
theorem convTMarginalExcessKurtosis_pos {ν : κ → ℝ} (hν : ∀ k, 4 < ν k)
    {β : EuclideanSpace ℝ ((k : κ) × ι k)} (hω : convTMarginalScaleSq ι ν β ≠ 0) :
    0 < convTMarginalExcessKurtosis ι ν β := by
  have hω' := hω; rw [convTMarginalScaleSq_def] at hω'
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hω'
  have hc₀ : convTClusterScale ι ν β k₀ ≠ 0 := fun h0 => hk₀ (by simp [h0])
  rw [convTMarginalExcessKurtosis_def]
  refine Finset.sum_pos' (fun k _ => mul_nonneg (div_nonneg (by positivity) (sq_nonneg _))
    (div_nonneg (by norm_num) (by linarith [hν k]))) ⟨k₀, Finset.mem_univ k₀, ?_⟩
  exact mul_pos (div_pos (pow_pos (lt_of_le_of_ne (convTClusterScale_nonneg ι ν β k₀)
    (Ne.symm hc₀)) 4) (sq_pos_of_ne_zero hω)) (div_pos (by norm_num) (by linarith [hν k₀]))

/-- Moment-matched degrees-of-freedom parameter `ν_⋆ = 4 + 6 / κ_{Y_1}`. -/
def momentMatchedNu (ν : κ → ℝ) (β : EuclideanSpace ℝ ((k : κ) × ι k)) : ℝ :=
  4 + 6 / convTMarginalExcessKurtosis ι ν β

theorem momentMatchedNu_def (ν : κ → ℝ) (β : EuclideanSpace ℝ ((k : κ) × ι k)) :
    momentMatchedNu ι ν β = 4 + 6 / convTMarginalExcessKurtosis ι ν β := by rfl

/-- When `∀ k, 4 < ν k` and `convTMarginalScaleSq ι ν β ≠ 0`, `4 < momentMatchedNu ι ν β`. -/
theorem four_lt_momentMatchedNu {ν : κ → ℝ} (hν : ∀ k, 4 < ν k)
    {β : EuclideanSpace ℝ ((k : κ) × ι k)} (hω : convTMarginalScaleSq ι ν β ≠ 0) :
    4 < momentMatchedNu ι ν β := by
  rw [momentMatchedNu_def]
  linarith [div_pos (show (0 : ℝ) < 6 by norm_num) (convTMarginalExcessKurtosis_pos ι hν hω)]

/-- Moment-matched squared scale parameter `σ_⋆^2 = (ω'ω) * ((ν_⋆ - 2) / ν_⋆)`. -/
def momentMatchedScaleSq (ν : κ → ℝ) (β : EuclideanSpace ℝ ((k : κ) × ι k)) : ℝ :=
  convTMarginalScaleSq ι ν β * ((momentMatchedNu ι ν β - 2) / momentMatchedNu ι ν β)

theorem momentMatchedScaleSq_def (ν : κ → ℝ) (β : EuclideanSpace ℝ ((k : κ) × ι k)) :
    momentMatchedScaleSq ι ν β =
      convTMarginalScaleSq ι ν β * ((momentMatchedNu ι ν β - 2) / momentMatchedNu ι ν β) := by rfl

/-- Strict positivity of `momentMatchedScaleSq ι ν β` when `∀ k, 4 < ν k` and `ω'ω ≠ 0`. -/
theorem momentMatchedScaleSq_pos {ν : κ → ℝ} (hν : ∀ k, 4 < ν k)
    {β : EuclideanSpace ℝ ((k : κ) × ι k)} (hω : convTMarginalScaleSq ι ν β ≠ 0) :
    0 < momentMatchedScaleSq ι ν β := by
  have hνs := four_lt_momentMatchedNu ι hν hω; rw [momentMatchedScaleSq_def]
  exact mul_pos (lt_of_le_of_ne (convTMarginalScaleSq_nonneg ι ν β) (Ne.symm hω))
    (div_pos (by linarith) (by linarith))

/-- Four-moment-matched Student-$t$ probability measure approximating $Y_1 = \mu + \beta' X$. -/
def momentMatchedTMeasure (μ : ℝ) (ν : κ → ℝ) (β : EuclideanSpace ℝ ((k : κ) × ι k)) :
    Measure ℝ := locationScaleTMeasure μ √(momentMatchedScaleSq ι ν β) (momentMatchedNu ι ν β)

theorem momentMatchedTMeasure_def (μ : ℝ) (ν : κ → ℝ) (β : EuclideanSpace ℝ ((k : κ) × ι k)) :
    momentMatchedTMeasure ι μ ν β =
      locationScaleTMeasure μ √(momentMatchedScaleSq ι ν β) (momentMatchedNu ι ν β) := by rfl

/-- Four-moment-matched univariate Student-$t$ real density `f_{Y_1}^⋆(y)`. -/
def momentMatchedTPDFReal (μ : ℝ) (ν : κ → ℝ) (β : EuclideanSpace ℝ ((k : κ) × ι k))
    (y : ℝ) : ℝ := locationScaleTPDFReal μ (momentMatchedScaleSq ι ν β) (momentMatchedNu ι ν β) y

theorem momentMatchedTPDFReal_def (μ : ℝ) (ν : κ → ℝ) (β : EuclideanSpace ℝ ((k : κ) × ι k))
    (y : ℝ) : momentMatchedTPDFReal ι μ ν β y =
      locationScaleTPDFReal μ (momentMatchedScaleSq ι ν β) (momentMatchedNu ι ν β) y := by rfl

/-- Explicit location-scale density formula for $f_{Y_1}^\star(y)$. -/
theorem momentMatchedTPDFReal_eq_fit1 (μ : ℝ) {ν : κ → ℝ} (hν : ∀ k, 4 < ν k)
    {β : EuclideanSpace ℝ ((k : κ) × ι k)} (hω : convTMarginalScaleSq ι ν β ≠ 0) (y : ℝ) :
    let νs := momentMatchedNu ι ν β; let σSq := momentMatchedScaleSq ι ν β
    momentMatchedTPDFReal ι μ ν β y =
      (Real.Gamma ((νs + 1) / 2) / Real.Gamma (νs / 2)) * (νs * π * σSq) ^ (-(1 / 2 : ℝ)) *
        (1 + (y - μ) ^ 2 / (νs * σSq)) ^ (-((νs + 1) / 2)) :=
  locationScaleTPDFReal_of_pos μ (momentMatchedScaleSq_pos ι hν hω)
    (by linarith [four_lt_momentMatchedNu ι hν hω]) y

/-- Variance-standardized Student-$t$ density representation of $f_{Y_1}^\star(y)$ in terms of
$\omega'\omega$ and $\nu_\star - 2$. -/
theorem momentMatchedTPDFReal_eq_stdFit (μ : ℝ) {ν : κ → ℝ} (hν : ∀ k, 4 < ν k)
    {β : EuclideanSpace ℝ ((k : κ) × ι k)} (hω : convTMarginalScaleSq ι ν β ≠ 0) (y : ℝ) :
    let νs := momentMatchedNu ι ν β
    momentMatchedTPDFReal ι μ ν β y =
      stdLocationScaleTPDFReal μ (convTMarginalScaleSq ι ν β) νs y ∧
    momentMatchedTPDFReal ι μ ν β y =
      (Real.Gamma ((νs + 1) / 2) / Real.Gamma (νs / 2)) *
        ((νs - 2) * π * convTMarginalScaleSq ι ν β) ^ (-(1 / 2 : ℝ)) *
        (1 + (y - μ) ^ 2 / ((νs - 2) * convTMarginalScaleSq ι ν β)) ^ (-((νs + 1) / 2)) := by
  intro νs; have hvar := lt_of_le_of_ne (convTMarginalScaleSq_nonneg ι ν β) (Ne.symm hω)
  exact ⟨rfl, stdLocationScaleTPDFReal_of_pos μ hvar
    (by linarith [four_lt_momentMatchedNu ι hν hω]) y⟩

private lemma unit_eBlock_norm_one :
    ‖(eBlock (ι := fun _ : Unit => Unit) ())ᵀ.toEuclideanLin
      (EuclideanSpace.single (⟨(), ()⟩ : (_ : Unit) × Unit) (1 : ℝ))‖ = 1 := by
  let b₁ : EuclideanSpace ℝ ((_ : Unit) × Unit) := EuclideanSpace.single ⟨(), ()⟩ 1
  change ‖(eBlock (ι := fun _ : Unit => Unit) ())ᵀ.toEuclideanLin b₁‖ = 1
  rw [toEuclideanLin_transpose_eBlock (ι := fun _ : Unit => Unit),
    show WithLp.toLp 2 (fun i : Unit => b₁ ⟨(), i⟩) = EuclideanSpace.single () (1 : ℝ) from by
      ext ⟨⟩; simp [b₁],
    PiLp.norm_single, norm_one]

private lemma studentTMeasure_eq_map_unit_convTBaseMeasure {r : ℝ} (hr : 0 < r) :
    let ι₁ : Unit → Type := fun _ => Unit
    let b₁ : EuclideanSpace ℝ ((_ : Unit) × Unit) := EuclideanSpace.single ⟨(), ()⟩ 1
    (convTBaseMeasure ι₁ (fun _ => (r : WithTop ℝ))).map (fun x => (0 : ℝ) + ⟪b₁, x⟫) =
      studentTMeasure r := by
  intro ι₁ b₁
  have hr_wt : ∀ _ : Unit, (0 : WithTop ℝ) < (r : WithTop ℝ) := fun _ => WithTop.coe_pos.mpr hr
  have := isProbabilityMeasure_convTBaseMeasure ι₁ hr_wt
  have : IsProbabilityMeasure
      ((convTBaseMeasure ι₁ (fun _ => (r : WithTop ℝ))).map (fun x => (0 : ℝ) + ⟪b₁, x⟫)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have := isProbabilityMeasure_studentTMeasure hr; apply Measure.ext_of_charFun; funext s
  rw [charFun_map_const_add_inner_convTBaseMeasure ι₁ 0 b₁ hr_wt s,
    charFun_studentTMeasure_eq_hurstCF hr s]
  dsimp only [ι₁, b₁]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.prod_singleton,
    unit_eBlock_norm_one, one_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero]

private lemma centralMoment_four_studentTMeasure {r : ℝ} (hr : 4 < r) :
    centralMoment id 4 (studentTMeasure r) = 3 * r ^ 2 / ((r - 2) * (r - 4)) := by
  let ι₁ : Unit → Type := fun _ => Unit
  let b₁ : EuclideanSpace ℝ ((_ : Unit) × Unit) := EuclideanSpace.single ⟨(), ()⟩ 1
  have hkurt := convoTKurtosis_convTBaseMeasure ι₁ 0 b₁ (ν := fun _ => r) (fun _ => hr)
  dsimp only at hkurt; rw [studentTMeasure_eq_map_unit_convTBaseMeasure (by linarith)] at hkurt
  have hsq : convTClusterScale ι₁ (fun _ => r) b₁ () ^ 2 = r / (r - 2) := by
    rw [convTClusterScale_sq ι₁ (fun _ => by linarith) b₁ ()]
    dsimp only [ι₁, b₁]; rw [unit_eBlock_norm_one, one_pow, mul_one]
  have h4 : convTClusterScale ι₁ (fun _ => r) b₁ () ^ 4 = (r / (r - 2)) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq]
  rw [hkurt.2.2.1, show convTMarginalScaleSq ι₁ (fun _ => r) b₁ = r / (r - 2) by
    simp [convTMarginalScaleSq_def, hsq]]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, h4]
  have : r - 2 ≠ 0 := by linarith
  have : r - 4 ≠ 0 := by linarith
  field_simp; ring

omit [DecidableEq κ] in
/-- Third central moment of $Y_1 = \mu + \beta' X$ under `convTBaseMeasure` vanishes by symmetry
whenever `4 < ν k` for all `k`. -/
theorem centralMoment_three_map_const_add_inner_convTBaseMeasure (μ : ℝ)
    (β : EuclideanSpace ℝ ((k : κ) × ι k)) {ν : κ → ℝ} (hν : ∀ k, 4 < ν k) :
    centralMoment id 3
      ((convTBaseMeasure ι (fun k => (ν k : WithTop ℝ))).map (fun x => μ + ⟪β, x⟫)) = 0 := by
  classical
  have hν0 : ∀ k, (0 : WithTop ℝ) < (ν k : WithTop ℝ) := fun k =>
    WithTop.coe_pos.mpr (by linarith [hν k])
  have := isProbabilityMeasure_convTBaseMeasure ι hν0
  let P := convTBaseMeasure ι (fun k => (ν k : WithTop ℝ))
  let μ₀Y := P.map fun x => (0 : ℝ) + ⟪β, x⟫
  have : IsProbabilityMeasure μ₀Y :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hsymm : μ₀Y.map (fun z : ℝ => -z) = μ₀Y := by
    have : IsProbabilityMeasure (μ₀Y.map fun z : ℝ => -z) :=
      (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).2 inferInstance
    apply Measure.ext_of_charFun; funext s
    rw [show (fun z : ℝ => -z) = fun z : ℝ => 0 + (-1 : ℝ) * z from funext fun z => by ring,
      charFun_map_affine]
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, neg_one_mul]
    rw [charFun_map_const_add_inner_convTBaseMeasure ι 0 β hν0 (-s),
      charFun_map_const_add_inner_convTBaseMeasure ι 0 β hν0 s]; simp [mul_neg, hurstCF_neg]
  have hmean₀ : ∫ z : ℝ, z ∂μ₀Y = 0 := (convoTKurtosis_convTBaseMeasure ι 0 β hν).1
  have hm3₀ : centralMoment id 3 μ₀Y = 0 := by
    rw [centralMoment]; simp only [Pi.pow_apply, Pi.sub_apply, id_eq, hmean₀, sub_zero]
    have hneg : ∫ z : ℝ, z ^ 3 ∂μ₀Y = ∫ z : ℝ, z ^ 3 ∂(μ₀Y.map fun z => -z) := by rw [hsymm]
    have hp3 : AEStronglyMeasurable (fun z : ℝ => z ^ 3) (μ₀Y.map fun z => -z) :=
      (continuous_pow 3).measurable.aestronglyMeasurable
    rw [integral_map measurable_neg.aemeasurable hp3,
      show (fun z : ℝ => (-z) ^ 3) = fun x : ℝ => -(x ^ 3) from funext fun z => by ring,
      integral_neg] at hneg; linarith
  have hshift : P.map (fun x => μ + ⟪β, x⟫) = μ₀Y.map (fun z => μ + 1 * z) := by
    dsimp only [μ₀Y]; rw [Measure.map_map (by fun_prop) (by fun_prop)]; congr 1; funext x; simp
  have hint₀ : Integrable (id : ℝ → ℝ) μ₀Y :=
    (memLp_id_map_const_add_inner_convTBaseMeasure ι 0 β hν).integrable (by norm_num)
  rw [hshift, centralMoment_id_map_affine hint₀ 3, hm3₀, mul_zero]

/-- Four-moment matching: for $\nu_k > 4$ and $\omega'\omega \ne 0$,
`momentMatchedTMeasure ι μ ν β` matches the mean, variance, third central moment (`0`), fourth
central moment, and excess kurtosis of $Y_1 = \mu + \beta' X$ under `convTBaseMeasure`. -/
theorem momentMatchedTMeasure_moments_match (μ : ℝ) {ν : κ → ℝ} (hν : ∀ k, 4 < ν k)
    {β : EuclideanSpace ℝ ((k : κ) × ι k)} (hω : convTMarginalScaleSq ι ν β ≠ 0) :
    let μY := (convTBaseMeasure ι (fun k => (ν k : WithTop ℝ))).map (fun x => μ + ⟪β, x⟫)
    let μStar := momentMatchedTMeasure ι μ ν β
    (∫ y, y ∂μStar = μ ∧ ∫ y, y ∂μStar = ∫ y, y ∂μY) ∧
      (Var[id; μStar] = convTMarginalScaleSq ι ν β ∧ Var[id; μStar] = Var[id; μY]) ∧
      (centralMoment id 3 μStar = 0 ∧ centralMoment id 3 μStar = centralMoment id 3 μY) ∧
      (centralMoment id 4 μStar = centralMoment id 4 μY) ∧
      (centralMoment id 4 μStar / (Var[id; μStar]) ^ 2 - 3 = convTMarginalExcessKurtosis ι ν β ∧
        centralMoment id 4 μStar / (Var[id; μStar]) ^ 2 - 3 =
          centralMoment id 4 μY / (Var[id; μY]) ^ 2 - 3) := by
  intro μY μStar
  have hY := convoTKurtosis_convTBaseMeasure ι μ β hν
  have hY3 := centralMoment_three_map_const_add_inner_convTBaseMeasure ι μ β hν
  let νs := momentMatchedNu ι ν β; let σSq := momentMatchedScaleSq ι ν β; let σ := √σSq
  have hνs4 : 4 < νs := four_lt_momentMatchedNu ι hν hω
  have hνs0 : 0 < νs := by linarith
  have hσ_sq : σ ^ 2 = σSq := sq_sqrt (momentMatchedScaleSq_pos ι hν hω).le
  have := isProbabilityMeasure_studentTMeasure hνs0
  have hint_t : Integrable (id : ℝ → ℝ) (studentTMeasure νs) :=
    (integrable_id_studentTMeasure_iff hνs0).mpr (by linarith)
  have hStar_eq : μStar = (studentTMeasure νs).map (fun t => μ + σ * t) := rfl
  have hmean : ∫ y, y ∂μStar = μ := by
    rw [hStar_eq]; simpa [integral_id_studentTMeasure] using
      (integral_id_map_affine (a := μ) (b := σ) hint_t)
  have hvar : Var[id; μStar] = convTMarginalScaleSq ι ν β := by
    rw [hStar_eq, variance_id_map_affine, hσ_sq, variance_id_studentTMeasure (by linarith)]
    dsimp only [σSq, νs]; rw [momentMatchedScaleSq_def]
    have : momentMatchedNu ι ν β ≠ 0 := by linarith
    have : momentMatchedNu ι ν β - 2 ≠ 0 := by linarith
    field_simp
  have hm3_t : centralMoment id 3 (studentTMeasure νs) = 0 := by
    rw [← studentTMeasure_eq_map_unit_convTBaseMeasure hνs0]
    exact centralMoment_three_map_const_add_inner_convTBaseMeasure
      (fun _ => Unit) 0 _ fun _ => hνs4
  have hm3 : centralMoment id 3 μStar = 0 := by
    rw [hStar_eq, centralMoment_id_map_affine hint_t 3, hm3_t, mul_zero]
  have hκ_pos : 0 < convTMarginalExcessKurtosis ι ν β := convTMarginalExcessKurtosis_pos ι hν hω
  have hm4 : centralMoment id 4 μStar = centralMoment id 4 μY := by
    rw [hStar_eq, centralMoment_id_map_affine hint_t 4, centralMoment_four_studentTMeasure hνs4,
      show σ ^ 4 = σSq ^ 2 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hσ_sq]]
    have hY_kur := hY.2.2.2 hω
    have hY4 : centralMoment id 4 μY =
        (convTMarginalExcessKurtosis ι ν β + 3) * (convTMarginalScaleSq ι ν β) ^ 2 := by
      rw [hY.2.1] at hY_kur
      linarith [div_mul_cancel₀ (centralMoment id 4 μY) (pow_ne_zero 2 hω),
        congrArg (· * (convTMarginalScaleSq ι ν β) ^ 2) hY_kur]
    rw [hY4]; dsimp only [σSq, νs]; rw [momentMatchedScaleSq_def, momentMatchedNu_def]
    have : 4 + 6 / convTMarginalExcessKurtosis ι ν β ≠ 0 := by positivity
    have : 4 + 6 / convTMarginalExcessKurtosis ι ν β - 2 ≠ 0 := by
      linarith [div_pos (show (0 : ℝ) < 6 by norm_num) hκ_pos]
    have : 4 + 6 / convTMarginalExcessKurtosis ι ν β - 4 ≠ 0 := by
      linarith [div_pos (show (0 : ℝ) < 6 by norm_num) hκ_pos]
    field_simp [hκ_pos.ne']; ring
  have hkur : centralMoment id 4 μStar / (Var[id; μStar]) ^ 2 - 3 =
      convTMarginalExcessKurtosis ι ν β := by rw [hm4, hvar, ← hY.2.1]; exact hY.2.2.2 hω
  exact ⟨⟨hmean, hmean.trans hY.1.symm⟩, ⟨hvar, hvar.trans hY.2.1.symm⟩,
    ⟨hm3, hm3.trans hY3.symm⟩, hm4, ⟨hkur, by rw [hm4, hvar, hY.2.1]⟩⟩

/-- Blockwise rescaled coefficient vector $\tilde{\beta}_k = \sqrt{(\nu_k - 2)/\nu_k}\,\beta_k$
reducing `stdConvTBaseMeasure` marginals to `convTBaseMeasure`. -/
def stdRescaledBeta (ν : κ → ℝ) (β : EuclideanSpace ℝ ((k : κ) × ι k)) :
    EuclideanSpace ℝ ((k : κ) × ι k) := WithLp.toLp 2 fun p => √((ν p.1 - 2) / ν p.1) * β p

omit [Fintype κ] [DecidableEq κ] [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)] in
theorem stdRescaledBeta_def (ν : κ → ℝ) (β : EuclideanSpace ℝ ((k : κ) × ι k)) :
    stdRescaledBeta ι ν β = WithLp.toLp 2 fun p => √((ν p.1 - 2) / ν p.1) * β p := by rfl

/-- Standardized marginal specialization: for $X \sim \mathrm{CT}^{\mathrm{std}}(0, I_n)$ with
$\nu_k > 4$, $Y_1 = \mu + \beta' X$ reduces via `stdRescaledBeta` to `convTBaseMeasure` with
marginal variance $\omega'\omega = \sum_k \beta_k' \beta_k = \|\beta\|^2$. -/
theorem stdConvTBaseMeasure_marginal_moments_match (μ : ℝ) {ν : κ → ℝ} (hν : ∀ k, 4 < ν k)
    {β : EuclideanSpace ℝ ((k : κ) × ι k)} (hβ : β ≠ 0) :
    let βStd := stdRescaledBeta ι ν β
    let μY := (stdConvTBaseMeasure ι (fun k => (ν k : WithTop ℝ))).map (fun x => μ + ⟪β, x⟫)
    let μStar := momentMatchedTMeasure ι μ ν βStd
    convTMarginalScaleSq ι ν βStd = ∑ k : κ, ‖(eBlock (ι := ι) k)ᵀ.toEuclideanLin β‖ ^ 2 ∧
      convTMarginalScaleSq ι ν βStd = ‖β‖ ^ 2 ∧
      μY = (convTBaseMeasure ι (fun k => (ν k : WithTop ℝ))).map (fun x => μ + ⟪βStd, x⟫) ∧
      (∫ y, y ∂μStar = ∫ y, y ∂μY) ∧
      (Var[id; μStar] = ‖β‖ ^ 2 ∧ Var[id; μStar] = Var[id; μY]) ∧
      (centralMoment id 3 μStar = 0 ∧ centralMoment id 3 μStar = centralMoment id 3 μY) ∧
      (centralMoment id 4 μStar = centralMoment id 4 μY) := by
  intro βStd μY μStar
  have hν2 : ∀ k, 2 < ν k := fun k => by linarith [hν k]
  have hblock_norm (k : κ) : ‖(eBlock (ι := ι) k)ᵀ.toEuclideanLin βStd‖ ^ 2 =
      ((ν k - 2) / ν k) * ‖(eBlock (ι := ι) k)ᵀ.toEuclideanLin β‖ ^ 2 := by
    have hc : 0 ≤ (ν k - 2) / ν k := div_nonneg (by linarith [hν k]) (by linarith [hν k])
    have hsmul : (eBlock (ι := ι) k)ᵀ.toEuclideanLin βStd =
        √((ν k - 2) / ν k) • (eBlock (ι := ι) k)ᵀ.toEuclideanLin β := by
      rw [toEuclideanLin_transpose_eBlock, toEuclideanLin_transpose_eBlock]
      ext i; simp [βStd, stdRescaledBeta_def]
    rw [hsmul, norm_smul, Real.norm_of_nonneg (sqrt_nonneg _), mul_pow, sq_sqrt hc]
  have hscale_sum :
      convTMarginalScaleSq ι ν βStd = ∑ k : κ, ‖(eBlock (ι := ι) k)ᵀ.toEuclideanLin β‖ ^ 2 := by
    rw [convTMarginalScaleSq_def]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [convTClusterScale_sq ι hν2 βStd k, hblock_norm k]
    have : ν k ≠ 0 := by linarith [hν k]
    have : ν k - 2 ≠ 0 := by linarith [hν k]
    field_simp
  have hω_eq : convTMarginalScaleSq ι ν βStd = ‖β‖ ^ 2 := hscale_sum.trans (sum_eBlock_norm_sq β)
  have hω_ne : convTMarginalScaleSq ι ν βStd ≠ 0 := by
    rw [hω_eq]; exact (sq_pos_of_pos (norm_pos_iff.mpr hβ)).ne'
  have hlaw : μY =
      (convTBaseMeasure ι (fun k => (ν k : WithTop ℝ))).map (fun x => μ + ⟪βStd, x⟫) := by
    have hstd := stdConvTMeasure_eq_convTMeasure ι (0 : EuclideanSpace ℝ ((k : κ) × ι k))
      (1 : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (fun k => WithTop.coe_lt_coe.mpr (hν2 k))
    have hbase_id : stdConvTMeasure ι (0 : EuclideanSpace ℝ ((k : κ) × ι k)) 1
        (fun k => (ν k : WithTop ℝ)) = stdConvTBaseMeasure ι (fun k => (ν k : WithTop ℝ)) := by
      rw [stdConvTMeasure_def]; simp [Matrix.toLpLin_one]
    rw [hbase_id, one_mul] at hstd; dsimp only [μY]
    rw [hstd, convTMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; funext x; simp only [Function.comp_apply, zero_add]; congr 1
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, βStd, stdRescaledBeta_def]
    refine Finset.sum_congr rfl fun ⟨k, i⟩ _ => ?_; rw [Finset.sum_eq_single ⟨k, i⟩]
    · simp only [Matrix.blockDiagonal'_apply_eq, stdScaleFactor_coe, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one]; ring
    · rintro ⟨k', i'⟩ _ hne
      by_cases hk : k' = k
      · subst hk; simp [Matrix.blockDiagonal'_apply_eq,
          Matrix.one_apply_ne (fun h : i = i' => hne (by subst h; rfl))]
      · simp [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hk)]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hm := momentMatchedTMeasure_moments_match ι μ hν hω_ne; dsimp only at hm; rw [← hlaw] at hm
  exact ⟨hscale_sum, hω_eq, hlaw, hm.1.2, ⟨hm.2.1.1.trans hω_eq, hm.2.1.2⟩, hm.2.2.1, hm.2.2.2.1⟩

end MomentMatching

/-! ### 2. Value-at-Risk, Repaired Expected Shortfall, and Counterexamples -/

section TailRiskAndNotes

/-- Value-at-Risk of `locationScaleTMeasure μ σ ν` on `ProbabilityTheory.valueAtRisk` for `0 < σ`,
`0 < ν`, and `α ∈ Ioo 0 1`. -/
theorem valueAtRisk_locationScaleTMeasure (μ : ℝ) {σ ν α : ℝ} (hσ : 0 < σ) (hν : 0 < ν)
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    valueAtRisk (locationScaleTMeasure μ σ ν) α = (locationScaleTMeasure μ σ ν).quantile α ∧
      valueAtRisk (locationScaleTMeasure μ σ ν) α = μ + σ * (studentTMeasure ν).quantile α := by
  have := isProbabilityMeasure_studentTMeasure hν; refine ⟨valueAtRisk_apply _ _, ?_⟩
  rw [valueAtRisk_apply, locationScaleTMeasure_def, quantile_map_affine_pos hσ hα.1 hα.2]

/-- General bridge between left-tail quantile Expected Shortfall `α⁻¹ * ∫_{0}^{α} F⁻¹(u) du` and
upper-tail `ProbabilityTheory.expectedShortfall` on `μ.map Neg.neg` at level `1 - α`. -/
theorem neg_expectedShortfall_map_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    -expectedShortfall (μ.map Neg.neg) (1 - α) = α⁻¹ * ∫ u in Ioo 0 α, μ.quantile u := by
  have h1α0 : 0 < 1 - α := sub_pos.mpr hα.2
  have hneg_aff : (Neg.neg : ℝ → ℝ) = fun x : ℝ => 0 + (-1 : ℝ) * x := funext fun x => by ring
  have hq_neg : ∀ u ∈ Ioo (1 - α) 1, (μ.map Neg.neg).quantile u = -μ.upperQuantile (1 - u) := by
    intro u hu
    have h := quantile_map_affine_neg (μ := μ) (a := 0) (b := -1) (by norm_num)
      (lt_trans h1α0 hu.1) hu.2
    rw [← hneg_aff] at h; linarith
  have hae_uq : μ.upperQuantile =ᵐ[volume.restrict (Ioo 0 α)] μ.quantile := by
    let D := {v ∈ Ioo (0 : ℝ) 1 | ¬ContinuousWithinAt μ.quantile (Ioo (0 : ℝ) 1 ∩ Ioi v) v}
    have hD_null : volume D = 0 :=
      (Measure.monotoneOn_quantile μ).countable_not_continuousWithinAt_Ioi.measure_zero volume
    have hD_ae : ∀ᵐ v ∂volume.restrict (Ioo 0 α), v ∉ D := by
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
      exact measure_mono_null (fun v hv => not_not.mp hv.1) hD_null
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hD_ae] with v hv hvD
    have hv01 : v ∈ Ioo (0 : ℝ) 1 := ⟨hv.1, lt_trans hv.2 hα.2⟩
    have hci : ContinuousWithinAt μ.quantile (Ioo (0 : ℝ) 1 ∩ Ioi v) v := by
      by_contra hnc; exact hvD ⟨hv01, hnc⟩
    refine Measure.upperQuantile_eq_quantile_of_continuousWithinAt μ
      (hci.mono_of_mem_nhdsWithin ?_)
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hv01), self_mem_nhdsWithin]
      with w hw1 hw2 using ⟨hw1, hw2⟩
  rw [expectedShortfall_apply]; have hsub : 1 - (1 - α) = α := by ring
  have hint_neg : ∫ u in Ioo (1 - α) 1, (μ.map Neg.neg).quantile u =
      -∫ v in Ioo 0 α, μ.upperQuantile v := by
    calc ∫ u in Ioo (1 - α) 1, (μ.map Neg.neg).quantile u
        = ∫ u in Ioc (1 - α) 1, -μ.upperQuantile (1 - u) :=
          (setIntegral_congr_fun measurableSet_Ioo hq_neg).trans
            (setIntegral_congr_set Ioo_ae_eq_Ioc)
      _ = -∫ u in (1 - α)..1, μ.upperQuantile (1 - u) := by
          rw [← intervalIntegral.integral_of_le (sub_le_self 1 hα.1.le),
            intervalIntegral.integral_neg]
      _ = -∫ v in (0 : ℝ)..α, μ.upperQuantile v := by
          rw [intervalIntegral.integral_comp_sub_left (f := μ.upperQuantile) 1, sub_self, hsub]
      _ = -∫ v in Ioo 0 α, μ.upperQuantile v := by
          rw [intervalIntegral.integral_of_le hα.1.le, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  rw [hsub, hint_neg, integral_congr_ae hae_uq]; ring

private lemma integral_Iic_mul_studentTPDFReal {ν : ℝ} (hν : 1 < ν) (z : ℝ) :
    ∫ t in Iic z, t * studentTPDFReal ν t = -((ν + z ^ 2) / (ν - 1)) * studentTPDFReal ν z := by
  have hν0 : 0 < ν := by linarith
  have hν1 : 0 < ν - 1 := by linarith
  let c : ℝ := Real.Gamma ((ν + 1) / 2) / (√(ν * π) * Real.Gamma (ν / 2))
  let G : ℝ → ℝ := fun t => -(ν / (ν - 1)) * c * (1 + t ^ 2 / ν) ^ (-((ν - 1) / 2))
  have hG_eq (t : ℝ) : G t = -((ν + t ^ 2) / (ν - 1)) * studentTPDFReal ν t := by
    have hrpow : (1 + t ^ 2 / ν) ^ (-((ν - 1) / 2)) =
        (1 + t ^ 2 / ν) * (1 + t ^ 2 / ν) ^ (-((ν + 1) / 2)) := by
      rw [show -((ν - 1) / 2) = 1 + -((ν + 1) / 2) by ring, rpow_add (by positivity), rpow_one]
    dsimp only [G, c]; rw [hrpow, studentTPDFReal_of_pos hν0 t]; field_simp [hν0.ne', hν1.ne']
  have hderiv : ∀ t ∈ Iic z, HasDerivAt G (t * studentTPDFReal ν t) t := by
    intro t _
    have hquad : HasDerivAt (fun s : ℝ => 1 + s ^ 2 / ν) (2 * t / ν) t := by
      simpa using ((hasDerivAt_pow 2 t).div_const ν).const_add 1
    have hbase : 1 + t ^ 2 / ν ≠ 0 := by positivity
    refine ((hquad.rpow_const (p := -((ν - 1) / 2)) (Or.inl hbase)).const_mul
      (-(ν / (ν - 1)) * c)).congr_deriv ?_
    rw [show -((ν - 1) / 2) - 1 = -((ν + 1) / 2) by ring, studentTPDFReal_of_pos hν0 t]
    dsimp only [c]; field_simp [hν0.ne', hν1.ne']
  have hint_full : Integrable (fun t : ℝ => t * studentTPDFReal ν t) := by
    have hid := (integrable_id_studentTMeasure_iff hν0).mpr hν
    rw [integrable_studentTMeasure_iff] at hid
    exact hid.congr (Filter.Eventually.of_forall fun t => by simp [smul_eq_mul, mul_comm])
  have htend : Tendsto G atBot (𝓝 0) := by
    have hsq : Tendsto (fun t : ℝ => t ^ 2) atBot atTop :=
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_neg_atBot_atTop).congr
        fun t => by simp
    have hrpow0 : Tendsto (fun t : ℝ => (1 + t ^ 2 / ν) ^ (-((ν - 1) / 2))) atBot (𝓝 0) :=
      (tendsto_rpow_neg_atTop (half_pos hν1)).comp
        (tendsto_const_nhds.add_atTop (hsq.atTop_div_const hν0))
    simpa [G, mul_zero] using hrpow0.const_mul (-(ν / (ν - 1)) * c)
  rw [integral_Iic_of_hasDerivAt_of_tendsto' hderiv hint_full.integrableOn htend,
    sub_zero, hG_eq z]

private lemma setIntegral_quantile_studentTMeasure {ν α : ℝ} (hν : 1 < ν)
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    let z := (studentTMeasure ν).quantile α
    ∫ u in Ioo 0 α, (studentTMeasure ν).quantile u =
      -((ν + z ^ 2) / (ν - 1)) * studentTPDFReal ν z := by
  intro z; have hν0 : 0 < ν := by linarith
  let μ₀ := studentTMeasure ν; have := isProbabilityMeasure_studentTMeasure hν0
  have hstrict := Measure.strictMonoOn_quantile μ₀ (continuous_cdf_studentTMeasure hν0)
  let g : ℝ → ℝ := (Iic z).indicator id
  have hsub : Ioc (0 : ℝ) α ⊆ Ioo (0 : ℝ) 1 := fun u hu => ⟨hu.1, lt_of_le_of_lt hu.2 hα.2⟩
  have hq_int : ∫ u in Ioo 0 α, μ₀.quantile u = ∫ t in Iic z, t ∂μ₀ := by
    calc ∫ u in Ioo 0 α, μ₀.quantile u
        = ∫ u, (Ioc 0 α).indicator μ₀.quantile u :=
          (setIntegral_congr_set Ioo_ae_eq_Ioc).trans (integral_indicator measurableSet_Ioc).symm
      _ = ∫ u in Ioo (0 : ℝ) 1, g (μ₀.quantile u) := by
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun u (hu : u ∉ Ioo 0 1) =>
            indicator_of_notMem (fun hm => hu (hsub hm)) _]
          refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
          have hiff : μ₀.quantile u ≤ z ↔ u ≤ α := hstrict.le_iff_le hu hα
          by_cases huα : u ≤ α
          · simp [g, show u ∈ Ioc 0 α from ⟨hu.1, huα⟩, hiff.mpr huα]
          · simp [g, show u ∉ Ioc 0 α from fun hm => huα hm.2,
              show ¬μ₀.quantile u ≤ z from fun hle => huα (hiff.mp hle)]
      _ = ∫ t, g t ∂μ₀ := by
          rw [← integral_map (Measure.measurable_quantile μ₀).aemeasurable
            (measurable_id.indicator measurableSet_Iic).aestronglyMeasurable,
            Measure.map_quantile_volume_Ioo μ₀]
      _ = ∫ t in Iic z, t ∂μ₀ := integral_indicator measurableSet_Iic
  have hdens : ∫ t in Iic z, t ∂μ₀ = ∫ t in Iic z, t * studentTPDFReal ν t := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic]
    dsimp only [μ₀]; rw [integral_studentTMeasure_eq]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => by
      by_cases ht : t ∈ Iic z <;> simp [ht, smul_eq_mul, mul_comm])
  rw [hq_int, hdens, integral_Iic_mul_studentTPDFReal hν z]

/-- Repaired left-tail Expected Shortfall identity for `locationScaleTMeasure μ σ ν` (`1 < ν`,
`0 < σ`, `α ∈ Ioo 0 1`) in both standardized Student-$t$ and location-scale density forms. -/
theorem expectedShortfall_locationScaleTMeasure_eq (μ : ℝ) {σ ν α : ℝ} (hσ : 0 < σ)
    (hν : 1 < ν) (hα : α ∈ Ioo (0 : ℝ) 1) :
    let μStar := locationScaleTMeasure μ σ ν; let q := μStar.quantile α
    let z := (studentTMeasure ν).quantile α
    (q - μ) / σ = z ∧
      α⁻¹ * ∫ u in Ioo 0 α, μStar.quantile u = -expectedShortfall (μStar.map Neg.neg) (1 - α) ∧
      -expectedShortfall (μStar.map Neg.neg) (1 - α) =
        μ - σ * ((ν + z ^ 2) / (α * (ν - 1))) * studentTPDFReal ν z ∧
      -expectedShortfall (μStar.map Neg.neg) (1 - α) =
        μ - σ ^ 2 * ((ν + ((q - μ) / σ) ^ 2) / (α * (ν - 1))) *
          locationScaleTPDFReal μ (σ ^ 2) ν q := by
  intro μStar q z; have hν0 : 0 < ν := by linarith
  have := isProbabilityMeasure_studentTMeasure hν0
  have := isProbabilityMeasure_locationScaleTMeasure μ σ hν0
  have hqz : q = μ + σ * z := by
    dsimp only [q, z, μStar]; rw [locationScaleTMeasure_def, quantile_map_affine_pos hσ hα.1 hα.2]
  have hz_eq : (q - μ) / σ = z := by rw [hqz, add_sub_cancel_left, mul_div_cancel_left₀ _ hσ.ne']
  have hbridge := (neg_expectedShortfall_map_neg μStar hα).symm
  have hq_int : IntegrableOn (studentTMeasure ν).quantile (Ioo 0 α) :=
    ((Measure.integrableOn_quantile_iff _).mpr
      ((integrable_id_studentTMeasure_iff hν0).mpr hν)).mono_set
      fun u hu => ⟨hu.1, lt_trans hu.2 hα.2⟩
  have hconst_int : IntegrableOn (fun _ : ℝ => μ) (Ioo 0 α) := by
    rw [integrableOn_const_iff]; right; rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  have haff_int : ∫ u in Ioo 0 α, μStar.quantile u =
      α * μ + σ * ∫ u in Ioo 0 α, (studentTMeasure ν).quantile u := by
    have hc : ∫ u in Ioo 0 α, μStar.quantile u =
        ∫ u in Ioo 0 α, (μ + σ * (studentTMeasure ν).quantile u) :=
      setIntegral_congr_fun measurableSet_Ioo fun u hu => by
        dsimp only [μStar]; rw [locationScaleTMeasure_def,
          quantile_map_affine_pos hσ hu.1 (lt_trans hu.2 hα.2)]
    rw [hc, integral_add hconst_int (hq_int.const_mul σ), setIntegral_const, Real.volume_real_Ioo,
      sub_zero, max_eq_left hα.1.le, smul_eq_mul, integral_const_mul]
  have hstd_es : -expectedShortfall (μStar.map Neg.neg) (1 - α) =
      μ - σ * ((ν + z ^ 2) / (α * (ν - 1))) * studentTPDFReal ν z := by
    rw [← hbridge, haff_int, setIntegral_quantile_studentTMeasure hν hα]
    have : α ≠ 0 := hα.1.ne'; have : ν - 1 ≠ 0 := by linarith
    field_simp; ring
  have hloc_es : -expectedShortfall (μStar.map Neg.neg) (1 - α) =
      μ - σ ^ 2 * ((ν + ((q - μ) / σ) ^ 2) / (α * (ν - 1))) *
        locationScaleTPDFReal μ (σ ^ 2) ν q := by
    rw [hstd_es, hz_eq, locationScaleTPDFReal_eq_inv_mul_studentTPDFReal μ hσ hν0 q, hz_eq]
    field_simp [hσ.ne']
  exact ⟨hz_eq, hbridge, hstd_es, hloc_es⟩

/-- Unrepaired Expected Shortfall formula conflating the location-scale quantile and density with
standard Student-$t$ quantities. -/
def sourceESLine546 (μ σ ν α : ℝ) : ℝ :=
  let q := (locationScaleTMeasure μ σ ν).quantile α
  μ - σ * ((ν + q ^ 2) / (α * (ν - 1))) * locationScaleTPDFReal μ (σ ^ 2) ν q

theorem sourceESLine546_def (μ σ ν α : ℝ) : sourceESLine546 μ σ ν α =
    let q := (locationScaleTMeasure μ σ ν).quantile α
    μ - σ * ((ν + q ^ 2) / (α * (ν - 1))) * locationScaleTPDFReal μ (σ ^ 2) ν q := by rfl

private lemma sourceESLine546_one_half_eq (μ σ ν : ℝ) (hσ : 0 < σ) (hν : 1 < ν) :
    sourceESLine546 μ σ ν (1 / 2) =
      μ - (2 * (ν + μ ^ 2) / (ν - 1)) * studentTPDFReal ν 0 ∧
    -expectedShortfall ((locationScaleTMeasure μ σ ν).map Neg.neg) (1 - 1 / 2) =
      μ - σ * (2 * ν / (ν - 1)) * studentTPDFReal ν 0 := by
  have hν0 : 0 < ν := by linarith
  have hν1 : ν - 1 ≠ 0 := by linarith
  have hα : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let μ₀ := studentTMeasure ν; have := isProbabilityMeasure_studentTMeasure hν0
  have hz0 : μ₀.quantile (1 / 2 : ℝ) = 0 := by
    have hcdf_neg := Measure.cdf_neg_of_measure_singleton_eq_zero
      (studentTMeasure_absolutelyContinuous ν (by simp) : μ₀ {-(0 : ℝ)} = 0)
    rw [show μ₀.neg = μ₀ from studentTMeasure_map_neg ν, neg_zero] at hcdf_neg
    exact Measure.quantile_eq_of_cdf_eq μ₀ ((strictMono_cdf_studentTMeasure hν0).strictMonoOn _)
      (by linarith : cdf μ₀ 0 = 1 / 2) hα
  have hq : (locationScaleTMeasure μ σ ν).quantile (1 / 2 : ℝ) = μ := by
    rw [locationScaleTMeasure_def, quantile_map_affine_pos hσ hα.1 hα.2]
    dsimp only [μ₀] at hz0; rw [hz0]; ring
  have hes := (expectedShortfall_locationScaleTMeasure_eq μ hσ hν hα).2.2.1
  dsimp only [μ₀] at hz0; refine ⟨?_, by rw [hes, hz0]; field_simp; ring⟩
  rw [sourceESLine546_def]; dsimp only
  rw [hq, locationScaleTPDFReal_eq_inv_mul_studentTPDFReal μ hσ hν0 μ]
  simp only [sub_self, zero_div]; field_simp [hσ.ne']

private lemma twoClusterFive_params {c : ℝ} (hc : 0 < c) :
    let ι₂ : Fin 2 → Type := fun _ => Unit; let ν₂ : Fin 2 → ℝ := fun _ => 5
    let β₂ : EuclideanSpace ℝ ((_ : Fin 2) × Unit) := WithLp.toLp 2 fun _ => c
    convTMarginalScaleSq ι₂ ν₂ β₂ = (10 / 3 : ℝ) * c ^ 2 ∧ momentMatchedNu ι₂ ν₂ β₂ = 6 ∧
      momentMatchedScaleSq ι₂ ν₂ β₂ = (20 / 9 : ℝ) * c ^ 2 := by
  intro ι₂ ν₂ β₂
  have hν2 : ∀ k : Fin 2, 2 < ν₂ k := fun _ => by norm_num [ν₂]
  have hnorm_k (k : Fin 2) : ‖(eBlock (ι := ι₂) k)ᵀ.toEuclideanLin β₂‖ ^ 2 = c ^ 2 := by
    rw [toEuclideanLin_transpose_eBlock, PiLp.norm_sq_eq_of_L2]; simp [β₂]
  have hω_sq (k : Fin 2) : convTClusterScale ι₂ ν₂ β₂ k ^ 2 = (5 / 3 : ℝ) * c ^ 2 := by
    rw [convTClusterScale_sq ι₂ hν2 β₂ k, hnorm_k k]; norm_num [ν₂]
  have hω_tot : convTMarginalScaleSq ι₂ ν₂ β₂ = (10 / 3 : ℝ) * c ^ 2 := by
    rw [convTMarginalScaleSq_def, Fin.sum_univ_two, hω_sq 0, hω_sq 1]; ring
  have hω_eq (k : Fin 2) : convTClusterScale ι₂ ν₂ β₂ k = √(5 / 3 : ℝ) * c := by
    rw [convTClusterScale_def, hnorm_k k,
      sqrt_mul (by norm_num [ν₂] : 0 ≤ ν₂ k / (ν₂ k - 2)), sqrt_sq hc.le]; norm_num [ν₂]
  have hκ : convTMarginalExcessKurtosis ι₂ ν₂ β₂ = 3 := by
    rw [convT_remark_excessKurtosis_equal_weights ι₂ β₂ (by positivity) hω_eq, Fin.sum_univ_two]
    norm_num [ν₂]
  have hνs : momentMatchedNu ι₂ ν₂ β₂ = 6 := by rw [momentMatchedNu_def, hκ]; norm_num
  exact ⟨hω_tot, hνs, by rw [momentMatchedScaleSq_def, hω_tot, hνs]; ring⟩

/-- First counterexample to `sourceESLine546` at zero location (`μ = 0`, `ν = (5, 5)`,
`α = 1 / 2`, `ν_⋆ = 6`, `σ_⋆ = √20 / 3 ≠ 1`). -/
theorem sourceESLine546_counterexample_scale_zero_mean :
    let ι₂ : Fin 2 → Type := fun _ => Unit; let ν₂ : Fin 2 → ℝ := fun _ => 5
    let β₂ : EuclideanSpace ℝ ((_ : Fin 2) × Unit) := WithLp.toLp 2 fun _ => (1 : ℝ)
    let νs := momentMatchedNu ι₂ ν₂ β₂; let σs := √(momentMatchedScaleSq ι₂ ν₂ β₂)
    let μStar := momentMatchedTMeasure ι₂ 0 ν₂ β₂
    (∀ k, 4 < ν₂ k) ∧ convTMarginalScaleSq ι₂ ν₂ β₂ ≠ 0 ∧
      sourceESLine546 0 σs νs (1 / 2) ≠ -expectedShortfall (μStar.map Neg.neg) (1 - 1 / 2) := by
  intro ι₂ ν₂ β₂ νs σs μStar
  obtain ⟨hω, hνs, hσSq⟩ := twoClusterFive_params (c := 1) one_pos
  have hνs' : νs = 6 := hνs
  have hσs_pos : 0 < σs := by dsimp only [σs]; rw [hσSq]; positivity
  have hσs_ne_one : σs ≠ 1 := fun h1 => by
    have hsq : σs ^ 2 = 1 := by rw [h1, one_pow]
    dsimp only [σs] at hsq; rw [hσSq, sq_sqrt (by positivity)] at hsq; norm_num at hsq
  obtain ⟨hsrc, htrue⟩ := sourceESLine546_one_half_eq 0 σs νs hσs_pos (by rw [hνs']; norm_num)
  refine ⟨fun _ => by norm_num [ν₂], by dsimp only [ι₂, ν₂, β₂]; rw [hω]; norm_num, fun heq => ?_⟩
  dsimp only [μStar] at heq; rw [momentMatchedTMeasure_def, hsrc, htrue, hνs'] at heq
  have hf_pos := studentTPDFReal_pos (by norm_num : (0 : ℝ) < 6) 0
  exact hσs_ne_one (by nlinarith)

/-- Second counterexample to `sourceESLine546` at unit moment-matched scale and nonzero location
(`μ = 1`, `ν = (5, 5)`, `α = 1 / 2`, `ν_⋆ = 6`, `σ_⋆ = 1`). -/
theorem sourceESLine546_counterexample_nonzero_mean :
    let c : ℝ := 3 / (2 * √5)
    let ι₂ : Fin 2 → Type := fun _ => Unit; let ν₂ : Fin 2 → ℝ := fun _ => 5
    let β₂ : EuclideanSpace ℝ ((_ : Fin 2) × Unit) := WithLp.toLp 2 fun _ => c
    let νs := momentMatchedNu ι₂ ν₂ β₂; let σs := √(momentMatchedScaleSq ι₂ ν₂ β₂)
    let μStar := momentMatchedTMeasure ι₂ 1 ν₂ β₂
    (∀ k, 4 < ν₂ k) ∧ convTMarginalScaleSq ι₂ ν₂ β₂ ≠ 0 ∧ σs = 1 ∧
      sourceESLine546 1 σs νs (1 / 2) ≠ -expectedShortfall (μStar.map Neg.neg) (1 - 1 / 2) := by
  intro c ι₂ ν₂ β₂ νs σs μStar
  obtain ⟨hω, hνs, hσSq⟩ := twoClusterFive_params (c := c) (by dsimp only [c]; positivity)
  have hνs' : νs = 6 := hνs
  have hc_sq : c ^ 2 = 9 / 20 := by
    dsimp only [c]; rw [div_pow, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
  have hσs_one : σs = 1 := by dsimp only [σs]; rw [hσSq, hc_sq]; norm_num
  obtain ⟨hsrc, htrue⟩ := sourceESLine546_one_half_eq 1 σs νs (by rw [hσs_one]; exact one_pos)
    (by rw [hνs']; norm_num)
  refine ⟨fun _ => by norm_num [ν₂],
    by dsimp only [ι₂, ν₂, β₂]; rw [hω, hc_sq]; norm_num, hσs_one, fun heq => ?_⟩
  dsimp only [μStar] at heq; rw [momentMatchedTMeasure_def, hsrc, htrue, hσs_one, hνs'] at heq
  have hf_pos := studentTPDFReal_pos (by norm_num : (0 : ℝ) < 6) 0; linarith

end TailRiskAndNotes

/-! ### 3. Marginal Density Positivity and Kullback–Leibler Discrepancy (`KLIC`) -/

section KLIC

private lemma deriv_cdf_conv_pos {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] {p g : ℝ → ℝ}
    (hμ₁ : μ₁ = volume.withDensity fun z => ENNReal.ofReal (p z))
    (hconv : μ₂ ∗ μ₁ = volume.withDensity fun y => ENNReal.ofReal (g y))
    (hp_cont : Continuous p) (hg_cont : Continuous g) (hp_pos : ∀ z, 0 < p z)
    (hg_nn : ∀ y, 0 ≤ g y) {M : ℝ} (hp_bdd : ∀ z, p z ≤ M) (y : ℝ) : 0 < g y := by
  have hg_deriv : HasDerivAt (cdf (μ₂ ∗ μ₁)) (g y) y :=
    hasDerivAt_cdf_of_eq_withDensity hconv hg_cont.measurable.aemeasurable
      (ae_of_all _ hg_nn) hg_cont.continuousAt
  have hp_deriv (z : ℝ) : HasDerivAt (cdf μ₁) (p z) z :=
    hasDerivAt_cdf_of_eq_withDensity hμ₁ hp_cont.measurable.aemeasurable
      (ae_of_all _ fun t => (hp_pos t).le) hp_cont.continuousAt
  have hcdf_meas (x : ℝ) : AEStronglyMeasurable (fun w => cdf μ₁ (x - w)) μ₂ :=
    ((monotone_cdf μ₁).measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hparam : HasDerivAt (fun x => ∫ w, cdf μ₁ (x - w) ∂μ₂) (∫ w, p (y - w) ∂μ₂) y := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun x w => cdf μ₁ (x - w)) (F' := fun x w => p (x - w)) (bound := fun _ => M)
      (s := univ) Filter.univ_mem (Filter.Eventually.of_forall hcdf_meas) ?_
      (hp_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w x _ => by
        rw [Real.norm_of_nonneg (hp_pos _).le]; exact hp_bdd _)
      (integrable_const M) (Filter.Eventually.of_forall fun w x _ => ?_)).2
    · refine (integrable_const (1 : ℝ)).mono' (hcdf_meas y)
        (Filter.Eventually.of_forall fun w => ?_)
      rw [Real.norm_of_nonneg (cdf_nonneg μ₁ _)]; exact cdf_le_one μ₁ _
    · have hc := (hp_deriv (x - w)).comp x ((hasDerivAt_id x).sub_const w)
      dsimp only [Function.comp_def] at hc; simp only [mul_one] at hc
      exact hasDerivAt_iff_tendsto.mpr (hasDerivAt_iff_tendsto.mp hc)
  rw [funext (Measure.cdf_conv μ₂ μ₁)] at hg_deriv; rw [hg_deriv.unique hparam]
  have hint : Integrable (fun w => p (y - w)) μ₂ := (integrable_const M).mono'
    (hp_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_of_nonneg (hp_pos _).le]; exact hp_bdd _)
  have hsupp : Function.support (fun w => p (y - w)) = univ :=
    eq_univ_of_forall fun w => (hp_pos (y - w)).ne'
  rw [integral_pos_iff_support_of_nonneg (fun w => (hp_pos _).le) hint, hsupp, measure_univ]
  exact zero_lt_one

/-- Kullback–Leibler Information Criterion
$\mathrm{KLIC}(g, f) = \int_{-\infty}^{+\infty} \log(f(y) / g(y)) \, g(y) \, \mathrm{d}y$. -/
def klic (g f : ℝ → ℝ) : ℝ := ∫ y : ℝ, log (f y / g y) * g y

theorem klic_def (g f : ℝ → ℝ) : klic g f = ∫ y : ℝ, log (f y / g y) * g y := by rfl

private lemma withDensity_eq_withDensity_div {g f : ℝ → ℝ} (hg : Measurable g) (hf : Measurable f)
    (hf0 : ∀ y, 0 < f y) : (volume.withDensity fun y => ENNReal.ofReal (g y)) =
      (volume.withDensity fun y => ENNReal.ofReal (f y)).withDensity
        fun y => ENNReal.ofReal (g y / f y) := by
  have hfg : Measurable fun y => ENNReal.ofReal (g y / f y) := by fun_prop
  have hmul : (fun y => ENNReal.ofReal (g y)) =
      (fun y => ENNReal.ofReal (f y)) * fun y => ENNReal.ofReal (g y / f y) := by
    ext y; simp [← ENNReal.ofReal_mul (hf0 y).le, mul_div_cancel₀ _ (hf0 y).ne']
  rw [hmul, withDensity_mul volume hf.ennreal_ofReal hfg]

private lemma ac_withDensity_of_pos {g f : ℝ → ℝ} (hg : Measurable g) (hf : Measurable f)
    (hf0 : ∀ y, 0 < f y) : (volume.withDensity fun y => ENNReal.ofReal (g y)) ≪
      (volume.withDensity fun y => ENNReal.ofReal (f y)) := by
  rw [withDensity_eq_withDensity_div hg hf hf0]; exact withDensity_absolutelyContinuous _ _

private lemma llr_withDensity_ae {g f : ℝ → ℝ} (hg : Measurable g) (hf : Measurable f)
    (hg0 : ∀ y, 0 ≤ g y) (hf0 : ∀ y, 0 < f y) :
    llr (volume.withDensity fun y => ENNReal.ofReal (g y))
      (volume.withDensity fun y => ENNReal.ofReal (f y)) =ᵐ[
        volume.withDensity fun y => ENNReal.ofReal (g y)] fun y => log (g y / f y) := by
  have hac := ac_withDensity_of_pos hg hf hf0
  have hfg : Measurable fun y => ENNReal.ofReal (g y / f y) := by fun_prop
  have hrn : (volume.withDensity fun y => ENNReal.ofReal (g y)).rnDeriv
      (volume.withDensity fun y => ENNReal.ofReal (f y)) =ᵐ[
        volume.withDensity fun y => ENNReal.ofReal (f y)]
      fun y => ENNReal.ofReal (g y / f y) := by
    rw [withDensity_eq_withDensity_div hg hf hf0]; exact Measure.rnDeriv_withDensity _ hfg
  filter_upwards [hac.ae_le hrn] with y hy
  rw [llr_def]; dsimp only; rw [hy, ENNReal.toReal_ofReal (div_nonneg (hg0 y) (hf0 y).le)]

/-- Bridge from `klic` to `InformationTheory.klDiv`: under `Integrable (llr μ_g μ_f) μ_g` for
measurable probability densities `g ≥ 0` and `f > 0`, `klic g f = -(klDiv μ_g μ_f).toReal`. -/
theorem klic_eq_neg_toReal_klDiv {g f : ℝ → ℝ} (hg : Measurable g) (hf : Measurable f)
    (hg0 : ∀ y, 0 ≤ g y) (hf0 : ∀ y, 0 < f y)
    [IsProbabilityMeasure (volume.withDensity fun y => ENNReal.ofReal (g y))]
    [IsProbabilityMeasure (volume.withDensity fun y => ENNReal.ofReal (f y))]
    (hint : Integrable
      (llr (volume.withDensity fun y => ENNReal.ofReal (g y))
        (volume.withDensity fun y => ENNReal.ofReal (f y)))
      (volume.withDensity fun y => ENNReal.ofReal (g y))) :
    let μ_g := volume.withDensity fun y => ENNReal.ofReal (g y)
    let μ_f := volume.withDensity fun y => ENNReal.ofReal (f y)
    klic g f = -(klDiv μ_g μ_f).toReal := by
  intro μ_g μ_f
  rw [toReal_klDiv (ac_withDensity_of_pos hg hf hf0) hint]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
  rw [integral_congr_ae (llr_withDensity_ae hg hf hg0 hf0),
    integral_withDensity_ofReal hg.aemeasurable (ae_of_all _ hg0), klic_def, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_); dsimp only [smul_eq_mul]
  rcases eq_or_lt_of_le (hg0 y) with hgy | hgy
  · simp [← hgy]
  · rw [show f y / g y = (g y / f y)⁻¹ from (inv_div (g y) (f y)).symm, log_inv]; ring

/-- Gibbs' inequality for `klic`: under `Integrable (llr μ_g μ_f) μ_g`, `klic g f ≤ 0` for
probability densities `g ≥ 0` and `f > 0`. -/
theorem klic_nonpos {g f : ℝ → ℝ} (hg : Measurable g) (hf : Measurable f)
    (hg0 : ∀ y, 0 ≤ g y) (hf0 : ∀ y, 0 < f y)
    [IsProbabilityMeasure (volume.withDensity fun y => ENNReal.ofReal (g y))]
    [IsProbabilityMeasure (volume.withDensity fun y => ENNReal.ofReal (f y))]
    (hint : Integrable
      (llr (volume.withDensity fun y => ENNReal.ofReal (g y))
        (volume.withDensity fun y => ENNReal.ofReal (f y)))
      (volume.withDensity fun y => ENNReal.ofReal (g y))) : klic g f ≤ 0 := by
  rw [klic_eq_neg_toReal_klDiv hg hf hg0 hf0 hint]; exact neg_nonpos.mpr ENNReal.toReal_nonneg

/-- Equality in Gibbs' inequality for `klic`: under `Integrable (llr μ_g μ_f) μ_g`,
`klic g f = 0 ↔ μ_g = μ_f` and equivalently `g =ᵐ[volume] f`. -/
theorem klic_eq_zero_iff {g f : ℝ → ℝ} (hg : Measurable g) (hf : Measurable f)
    (hg0 : ∀ y, 0 ≤ g y) (hf0 : ∀ y, 0 < f y)
    [IsProbabilityMeasure (volume.withDensity fun y => ENNReal.ofReal (g y))]
    [IsProbabilityMeasure (volume.withDensity fun y => ENNReal.ofReal (f y))]
    (hint : Integrable
      (llr (volume.withDensity fun y => ENNReal.ofReal (g y))
        (volume.withDensity fun y => ENNReal.ofReal (f y)))
      (volume.withDensity fun y => ENNReal.ofReal (g y))) :
    let μ_g := volume.withDensity fun y => ENNReal.ofReal (g y)
    let μ_f := volume.withDensity fun y => ENNReal.ofReal (f y)
    (klic g f = 0 ↔ μ_g = μ_f) ∧ (klic g f = 0 ↔ g =ᵐ[volume] f) := by
  intro μ_g μ_f
  have hfin := klDiv_ne_top (ac_withDensity_of_pos hg hf hf0) hint
  have hiff_meas : klic g f = 0 ↔ μ_g = μ_f := by
    rw [klic_eq_neg_toReal_klDiv hg hf hg0 hf0 hint, neg_eq_zero, ENNReal.toReal_eq_zero_iff,
      or_iff_left hfin, klDiv_eq_zero_iff]
  refine ⟨hiff_meas, hiff_meas.trans ⟨fun h_eq => ?_, fun hae =>
    withDensity_congr_ae (hae.mono fun y hy => by dsimp only; rw [hy])⟩⟩
  have hrn_eq : μ_g.rnDeriv volume = μ_f.rnDeriv volume := by rw [h_eq]
  filter_upwards [Measure.rnDeriv_withDensity volume hg.ennreal_ofReal,
    Measure.rnDeriv_withDensity volume hf.ennreal_ofReal] with y hyg hyf
  have hof : ENNReal.ofReal (g y) = ENNReal.ofReal (f y) := by rw [← hyg, hrn_eq, hyf]
  simpa [ENNReal.toReal_ofReal (hg0 y), ENNReal.toReal_ofReal (hf0 y).le] using
    congrArg ENNReal.toReal hof

private lemma integrable_mul_log_of_bdd_of_integrable_log {g : ℝ → ℝ} (hg : Measurable g)
    (hg0 : ∀ y, 0 ≤ g y) (hg_int : Integrable g) {M : ℝ} (hM1 : 1 ≤ M) (hg_bdd : ∀ y, g y ≤ M)
    (hg_log : Integrable fun y => g y * log (1 + |y|)) : Integrable fun y => g y * log (g y) := by
  have hdom : Integrable fun y : ℝ =>
      g y * log M + 4 * (g y * log (1 + |y|)) + 2 * (1 + y ^ 2)⁻¹ :=
    ((hg_int.mul_const (log M)).add (hg_log.const_mul 4)).add
      (integrable_inv_one_add_sq.const_mul 2)
  refine hdom.mono' (hg.mul (measurable_log.comp hg)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  have hnn1 : 0 ≤ g y * log M := mul_nonneg (hg0 y) (log_nonneg hM1)
  have hnn2 : 0 ≤ 4 * (g y * log (1 + |y|)) :=
    mul_nonneg (by norm_num) (mul_nonneg (hg0 y) (log_nonneg (by linarith [abs_nonneg y])))
  have hnn3 : 0 ≤ 2 * (1 + y ^ 2)⁻¹ := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg0 y)]
  rcases eq_or_lt_of_le (hg0 y) with h0 | hg_pos
  · rw [← h0, zero_mul]; linarith
  · rcases le_or_gt 1 (g y) with hge1 | hlt1
    · rw [abs_of_nonneg (log_nonneg hge1)]
      linarith [mul_le_mul_of_nonneg_left (log_le_log hg_pos (hg_bdd y)) hg_pos.le]
    · rw [abs_of_neg (log_neg hg_pos hlt1), mul_neg]
      rcases le_or_gt (((1 + |y|) ^ 4)⁻¹) (g y) with hmid | hsmall
      · have hlog_bd : -log (g y) ≤ 4 * log (1 + |y|) := by
          have h := log_le_log (by positivity) hmid
          rw [log_inv, log_pow] at h; push_cast at h; linarith
        linarith [mul_le_mul_of_nonneg_left hlog_bd hg_pos.le]
      · have hsqrt_pos : 0 < √(g y) := sqrt_pos.mpr hg_pos
        have hlog_sqrt : -log (g y) ≤ 2 / √(g y) := by
          have h1 : log (g y) = 2 * log √(g y) := by
            conv_lhs => rw [← sq_sqrt hg_pos.le]
            rw [log_pow]; push_cast; rfl
          have h2 : -log √(g y) = log ((√(g y))⁻¹) := (log_inv _).symm
          have h3 := log_le_sub_one_of_pos (inv_pos.mpr hsqrt_pos)
          have h4 : 2 / √(g y) = 2 * (1 / √(g y)) := by ring
          rw [inv_eq_one_div] at h2 h3; linarith
        have hmul_sqrt : -(g y * log (g y)) ≤ 2 * √(g y) := by
          calc -(g y * log (g y)) = g y * (-log (g y)) := by ring
            _ ≤ g y * (2 / √(g y)) := mul_le_mul_of_nonneg_left hlog_sqrt hg_pos.le
            _ = √(g y) ^ 2 * (2 / √(g y)) := by rw [sq_sqrt hg_pos.le]
            _ = 2 * √(g y) := by field_simp [hsqrt_pos.ne']
        have hsqrt_le : √(g y) ≤ (1 + y ^ 2)⁻¹ := by
          calc √(g y) ≤ √(((1 + |y|) ^ 4)⁻¹) := sqrt_le_sqrt hsmall.le
            _ = ((1 + |y|) ^ 2)⁻¹ := by
                rw [sqrt_inv, show (1 + |y|) ^ 4 = ((1 + |y|) ^ 2) ^ 2 by ring,
                  sqrt_sq (by positivity)]
            _ ≤ (1 + y ^ 2)⁻¹ := inv_anti₀ (by positivity) (by nlinarith [abs_nonneg y, sq_abs y])
        linarith

section ConvTKLIC

variable {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
variable (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]

/-- Strict positivity of `convTMarginalPDFReal` everywhere on `ℝ` for any non-degenerate 1D
marginal of `convTMeasure` with `∀ k, 0 < ν k`. -/
theorem convTMarginalPDFReal_pos (μ₀ v : EuclideanSpace ℝ α) (Ξ : Matrix α ((k : κ) × ι k) ℝ)
    {ν : κ → WithTop ℝ} (hν : ∀ k, 0 < ν k)
    (hnondeg : ∃ k : κ, (colBlock Ξ k)ᵀ.toEuclideanLin v ≠ 0) (y : ℝ) :
    0 < convTMarginalPDFReal ι μ₀ v Ξ ν y := by
  obtain ⟨k₀, hk₀⟩ := hnondeg
  let b₀ : EuclideanSpace ℝ (ι k₀) := (colBlock Ξ k₀)ᵀ.toEuclideanLin v
  have hb₀_pos : 0 < ‖b₀‖ := norm_pos_iff.mpr hk₀
  let μ_g := (convTMeasure ι μ₀ Ξ ν).map fun x => ⟪v, x⟫
  let μ₁ := (tOrGaussianMeasure (0 : EuclideanSpace ℝ (ι k₀)) 1 (ν k₀)).map fun z => ⟪b₀, z⟫
  let Ξ' : Matrix α ((k : κ) × ι k) ℝ := Matrix.of fun a p => if p.1 = k₀ then 0 else Ξ a p
  let μ₂ := (convTMeasure ι μ₀ Ξ' ν).map fun x => ⟪v, x⟫
  have := isProbabilityMeasure_convTMeasure ι μ₀ Ξ hν
  have := isProbabilityMeasure_convTMeasure ι μ₀ Ξ' hν
  have := isProbabilityMeasure_tOrGaussianMeasure (0 : EuclideanSpace ℝ (ι k₀)) (hν k₀)
    Matrix.PosSemidef.one
  have : IsProbabilityMeasure μ_g :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have : IsProbabilityMeasure μ₂ :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hcol_k₀ : colBlock Ξ' k₀ = 0 := by ext a i; simp [colBlock_apply, Ξ']
  have hcol_ne {k : κ} (hk : k ≠ k₀) : colBlock Ξ' k = colBlock Ξ k := by
    ext a i; simp [colBlock_apply, Ξ', hk]
  have hconv_eq : μ₂ ∗ μ₁ = μ_g := by
    apply Measure.ext_of_charFun; funext s
    rw [charFun_conv, charFun_map_inner_convTMeasure ι μ₀ v Ξ' hν s,
      charFun_map_inner_convTMeasure ι μ₀ v Ξ hν s,
      charFun_map_inner_tOrGaussianMeasure _ _ Matrix.PosSemidef.one (hν k₀) s]
    simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
      Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq,
      sqrt_sq (norm_nonneg b₀)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀), hcol_k₀]
    simp only [Matrix.transpose_zero, map_zero, LinearMap.zero_apply, norm_zero, zero_mul,
      hurstCF_zero, Complex.ofReal_one, one_mul]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
    have hprod_eq :
        (∏ k ∈ Finset.univ.erase k₀,
          (hurstCF (ν k) (‖(colBlock Ξ' k)ᵀ.toEuclideanLin v‖ * s) : ℂ)) =
        ∏ k ∈ Finset.univ.erase k₀,
          (hurstCF (ν k) (‖(colBlock Ξ k)ᵀ.toEuclideanLin v‖ * s) : ℂ) :=
      Finset.prod_congr rfl fun k hk => by rw [hcol_ne (Finset.ne_of_mem_erase hk)]
    rw [hprod_eq]; dsimp only [b₀]; ring
  have hμ_g_dens := hconv_eq.trans (map_inner_convTMeasure_eq_withDensity ι μ₀ v Ξ hν ⟨k₀, hk₀⟩)
  have hg_cont := continuous_convTMarginalPDFReal ι μ₀ v Ξ hν ⟨k₀, hk₀⟩
  have hg_nn := convTMarginalPDFReal_nonneg ι μ₀ v Ξ hν ⟨k₀, hk₀⟩
  cases hν₀ : ν k₀ with
  | top =>
    have hv_ne : (‖b₀‖ ^ 2).toNNReal ≠ 0 := by simp [hb₀_pos.ne']
    have hμ₁_dens : μ₁ = volume.withDensity fun z =>
        ENNReal.ofReal (gaussianPDFReal 0 (‖b₀‖ ^ 2).toNNReal z) := by
      dsimp only [μ₁]; rw [hν₀, tOrGaussianMeasure_top_of_posSemidef _ Matrix.PosSemidef.one,
        map_inner_multivariateGaussian _ _ Matrix.PosSemidef.one]
      simp only [inner_zero_right, Matrix.toLpLin_one, LinearMap.id_apply,
        real_inner_self_eq_norm_sq, gaussianReal_of_var_ne_zero 0 hv_ne]; rfl
    have hp_bdd (z : ℝ) :
        gaussianPDFReal 0 (‖b₀‖ ^ 2).toNNReal z ≤ (√(2 * π * (‖b₀‖ ^ 2).toNNReal))⁻¹ := by
      rw [gaussianPDFReal_def]
      refine mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr ?_)
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    exact deriv_cdf_conv_pos hμ₁_dens hμ_g_dens (by rw [gaussianPDFReal_def]; fun_prop) hg_cont
      (fun z => gaussianPDFReal_pos 0 _ z hv_ne) hg_nn hp_bdd y
  | coe r =>
    have hr : 0 < r := WithTop.coe_pos.mp (hν₀ ▸ hν k₀)
    have hμ₁_eq : μ₁ = locationScaleTMeasure 0 ‖b₀‖ r := by
      dsimp only [μ₁]; rw [hν₀, tOrGaussianMeasure_coe,
        map_inner_multivariateTMeasure _ _ Matrix.PosSemidef.one r, locationScaleTMeasure_def]
      simp [Matrix.toLpLin_one, sqrt_sq hb₀_pos.le]
    have hμ₁_dens := hμ₁_eq.trans (locationScaleTMeasure_eq_withDensity 0 hb₀_pos hr)
    let C := (Real.Gamma ((r + 1) / 2) / Real.Gamma (r / 2)) * (r * π * ‖b₀‖ ^ 2) ^ (-(1 / 2 : ℝ))
    have hp_bdd (z : ℝ) : locationScaleTPDFReal 0 (‖b₀‖ ^ 2) r z ≤ C := by
      rw [locationScaleTPDFReal_of_pos 0 (sq_pos_of_pos hb₀_pos) hr z]
      have hC_pos : 0 < C := by
        dsimp only [C]
        have := Real.Gamma_pos_of_pos (by linarith : 0 < (r + 1) / 2)
        have := Real.Gamma_pos_of_pos (half_pos hr)
        have := mul_pos (mul_pos hr pi_pos) (sq_pos_of_pos hb₀_pos); positivity
      refine mul_le_of_le_one_right hC_pos.le ?_; rw [rpow_neg (by positivity)]
      exact inv_le_one_of_one_le₀ (one_le_rpow
        (by have := mul_pos hr (sq_pos_of_pos hb₀_pos); linarith [
          div_nonneg (sq_nonneg (z - 0)) this.le]) (by positivity))
    exact deriv_cdf_conv_pos hμ₁_dens hμ_g_dens (continuous_locationScaleTPDFReal 0 (‖b₀‖ ^ 2) r)
      hg_cont (locationScaleTPDFReal_pos 0 (sq_pos_of_pos hb₀_pos) hr) hg_nn hp_bdd y

/-- Intended-domain log-likelihood-ratio integrability: for any non-degenerate 1D marginal of
`convTMeasure` (`∀ k, 0 < ν k`, `hnondeg`) and any location-scale Student-$t$ law (`0 < σ`,
`0 < ν_f`), `μ_g ≪ μ_f` and `Integrable (llr μ_g μ_f) μ_g`. -/
theorem integrable_llr_convTMarginal_locationScaleT (μ₀ v : EuclideanSpace ℝ α)
    (Ξ : Matrix α ((k : κ) × ι k) ℝ) {ν : κ → WithTop ℝ} (hν : ∀ k, 0 < ν k)
    (hnondeg : ∃ k : κ, (colBlock Ξ k)ᵀ.toEuclideanLin v ≠ 0)
    (μ : ℝ) {σ ν_f : ℝ} (hσ : 0 < σ) (hν_f : 0 < ν_f) :
    let μ_g := (convTMeasure ι μ₀ Ξ ν).map fun x => ⟪v, x⟫
    let μ_f := locationScaleTMeasure μ σ ν_f
    μ_g ≪ μ_f ∧ Integrable (llr μ_g μ_f) μ_g := by
  intro μ_g μ_f
  let g := convTMarginalPDFReal ι μ₀ v Ξ ν; let f := locationScaleTPDFReal μ (σ ^ 2) ν_f
  have hμ_g_eq : μ_g = volume.withDensity fun y => ENNReal.ofReal (g y) :=
    map_inner_convTMeasure_eq_withDensity ι μ₀ v Ξ hν hnondeg
  have hμ_f_eq : μ_f = volume.withDensity fun y => ENNReal.ofReal (f y) :=
    locationScaleTMeasure_eq_withDensity μ hσ hν_f
  have hg_meas : Measurable g := (continuous_convTMarginalPDFReal ι μ₀ v Ξ hν hnondeg).measurable
  have hf_meas : Measurable f := measurable_locationScaleTPDFReal μ (σ ^ 2) ν_f
  have hg_pos : ∀ y, 0 < g y := convTMarginalPDFReal_pos ι μ₀ v Ξ hν hnondeg
  have hg0 : ∀ y, 0 ≤ g y := fun y => (hg_pos y).le
  have hf0 : ∀ y, 0 < f y := locationScaleTPDFReal_pos μ (sq_pos_of_pos hσ) hν_f
  refine ⟨by rw [hμ_g_eq, hμ_f_eq]; exact ac_withDensity_of_pos hg_meas hf_meas hf0, ?_⟩
  have := isProbabilityMeasure_convTMeasure ι μ₀ Ξ hν
  have : IsProbabilityMeasure μ_g :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hg_int : Integrable g :=
    integrable_of_eq_withDensity hμ_g_eq hg_meas.aemeasurable (ae_of_all _ hg0)
  have hcf_int := integrable_charFun_map_inner_convTMeasure ι μ₀ v Ξ hν hnondeg
  let M := max 1 ((1 / π) * ∫ s : ℝ, ‖charFun μ_g s‖)
  have hg_bdd (y : ℝ) : g y ≤ M := by
    refine le_trans ?_ (le_max_right 1 _); dsimp only [g]; rw [convTMarginalPDFReal_def]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hexp_norm (s : ℝ) : ‖Complex.exp (-Complex.I * s * y)‖ = 1 := by
      rw [show -Complex.I * s * y = ((-(s * y) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hre_int : IntegrableOn
        (fun s : ℝ => (Complex.exp (-Complex.I * s * y) * charFun μ_g s).re) (Ioi 0) :=
      (hcf_int.bdd_mul (c := 1) (by fun_prop)
        (Filter.Eventually.of_forall fun s => (hexp_norm s).le)).re.integrableOn
    calc ∫ s in Ioi (0 : ℝ), (Complex.exp (-Complex.I * s * y) * charFun μ_g s).re
        ≤ ∫ s in Ioi (0 : ℝ), ‖charFun μ_g s‖ := by
          refine setIntegral_mono_on hre_int hcf_int.norm.integrableOn measurableSet_Ioi
            fun s _ => (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans_eq ?_)
          rw [norm_mul, hexp_norm s, one_mul]
      _ ≤ ∫ s : ℝ, ‖charFun μ_g s‖ := setIntegral_le_integral hcf_int.norm
          (Filter.Eventually.of_forall fun _ => norm_nonneg _)
  have hlog_y : Integrable (fun y => log (1 + |y|)) μ_g :=
    integrable_log_map_inner_convTMeasure ι μ₀ v Ξ hν
  have hg_log_vol : Integrable fun y => g y * log (1 + |y|) := by
    have h := hlog_y
    rw [hμ_g_eq, integrable_withDensity_ofReal_iff hg_meas.aemeasurable (ae_of_all _ hg0)] at h
    exact h.congr (Filter.Eventually.of_forall fun y => by simp [smul_eq_mul])
  have hg_log_μg : Integrable (fun y => log (g y)) μ_g := by
    rw [hμ_g_eq, integrable_withDensity_ofReal_iff hg_meas.aemeasurable (ae_of_all _ hg0)]
    exact (integrable_mul_log_of_bdd_of_integrable_log hg_meas hg0 hg_int (le_max_left 1 _)
      hg_bdd hg_log_vol).congr (Filter.Eventually.of_forall fun y => by simp [smul_eq_mul])
  have hf_log_μg : Integrable (fun y => log (f y)) μ_g := by
    let c₀ := (Real.Gamma ((ν_f + 1) / 2) / Real.Gamma (ν_f / 2)) *
      (ν_f * π * σ ^ 2) ^ (-(1 / 2 : ℝ))
    have hd : 0 < ν_f * σ ^ 2 := mul_pos hν_f (sq_pos_of_pos hσ)
    have hc₀ : 0 < c₀ := by
      dsimp only [c₀]
      have := Real.Gamma_pos_of_pos (by linarith : 0 < (ν_f + 1) / 2)
      have := Real.Gamma_pos_of_pos (half_pos hν_f)
      have := mul_pos (mul_pos hν_f pi_pos) (sq_pos_of_pos hσ); positivity
    let C₁ := 1 + (2 + 2 * μ ^ 2) / (ν_f * σ ^ 2)
    have hC₁ : 0 < C₁ := by dsimp only [C₁]; positivity
    have hquad_log : Integrable (fun y => log (1 + (y - μ) ^ 2 / (ν_f * σ ^ 2))) μ_g := by
      refine ((integrable_const (log C₁)).add (hlog_y.const_mul 2)).mono'
        (measurable_log.comp (by fun_prop)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)
      have h1pos : 1 ≤ 1 + (y - μ) ^ 2 / (ν_f * σ ^ 2) :=
        by linarith [div_nonneg (sq_nonneg (y - μ)) hd.le]
      rw [Real.norm_of_nonneg (log_nonneg h1pos)]
      have h1 : 1 ≤ (1 + |y|) ^ 2 := by nlinarith [abs_nonneg y]
      have hy2 : (y - μ) ^ 2 ≤ (2 + 2 * μ ^ 2) * (1 + |y|) ^ 2 := by
        have := le_mul_of_one_le_right (by positivity : 0 ≤ 2 * μ ^ 2) h1
        nlinarith [sq_nonneg (y + μ), sq_abs y, abs_nonneg y]
      have hd_div := div_le_div_of_nonneg_right hy2 hd.le
      rw [mul_div_right_comm] at hd_div
      have hle_sq : 1 + (y - μ) ^ 2 / (ν_f * σ ^ 2) ≤ C₁ * (1 + |y|) ^ 2 := by
        dsimp only [C₁]; linarith
      calc log (1 + (y - μ) ^ 2 / (ν_f * σ ^ 2))
          ≤ log (C₁ * (1 + |y|) ^ 2) := log_le_log (by positivity) hle_sq
        _ = log C₁ + 2 * log (1 + |y|) := by
            rw [log_mul hC₁.ne' (by positivity), log_pow]; push_cast; ring
    refine ((integrable_const (log c₀)).sub
      (hquad_log.const_mul ((ν_f + 1) / 2))).congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [Pi.sub_apply]; dsimp only [f]
    rw [locationScaleTPDFReal_of_pos μ (sq_pos_of_pos hσ) hν_f y]
    have hq_pos : 0 < 1 + (y - μ) ^ 2 / (ν_f * σ ^ 2) := by positivity
    rw [show (Real.Gamma ((ν_f + 1) / 2) / Real.Gamma (ν_f / 2)) *
        (ν_f * π * σ ^ 2) ^ (-(1 / 2 : ℝ)) = c₀ from rfl,
      log_mul hc₀.ne' (rpow_pos_of_pos hq_pos _).ne', log_rpow hq_pos]; ring
  have hlog_μg : Integrable (fun y => log (g y / f y)) μ_g :=
    (hg_log_μg.sub hf_log_μg).congr (Filter.Eventually.of_forall fun y => by
      simp [log_div (hg_pos y).ne' (hf0 y).ne'])
  rw [hμ_g_eq] at hlog_μg; rw [hμ_g_eq, hμ_f_eq]
  exact (integrable_congr (llr_withDensity_ae hg_meas hf_meas hg0 hf0)).mpr hlog_μg

/-- KLIC specialization to convolution-$t$ marginals: for any non-degenerate 1D marginal $g$ of
`convTMeasure` and location-scale Student-$t$ density $f$,
$\mathrm{KLIC}(g, f) = -\mathrm{KL}(\mu_g \Vert \mu_f) \le 0$, with equality iff $g = f$
everywhere on `ℝ`. -/
theorem klic_convTMarginal_locationScaleT (μ₀ v : EuclideanSpace ℝ α)
    (Ξ : Matrix α ((k : κ) × ι k) ℝ) {ν : κ → WithTop ℝ} (hν : ∀ k, 0 < ν k)
    (hnondeg : ∃ k : κ, (colBlock Ξ k)ᵀ.toEuclideanLin v ≠ 0)
    (μ : ℝ) {σ ν_f : ℝ} (hσ : 0 < σ) (hν_f : 0 < ν_f) :
    let g := convTMarginalPDFReal ι μ₀ v Ξ ν; let f := locationScaleTPDFReal μ (σ ^ 2) ν_f
    let μ_g := (convTMeasure ι μ₀ Ξ ν).map fun x => ⟪v, x⟫
    let μ_f := locationScaleTMeasure μ σ ν_f
    klic g f = -(klDiv μ_g μ_f).toReal ∧ klic g f ≤ 0 ∧
      (klic g f = 0 ↔ μ_g = μ_f) ∧ (klic g f = 0 ↔ ∀ y, g y = f y) := by
  intro g f μ_g μ_f
  have hμ_g_eq : μ_g = volume.withDensity fun y => ENNReal.ofReal (g y) :=
    map_inner_convTMeasure_eq_withDensity ι μ₀ v Ξ hν hnondeg
  have hμ_f_eq : μ_f = volume.withDensity fun y => ENNReal.ofReal (f y) :=
    locationScaleTMeasure_eq_withDensity μ hσ hν_f
  have := isProbabilityMeasure_convTMeasure ι μ₀ Ξ hν
  have hprob_g : IsProbabilityMeasure μ_g :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hprob_f : IsProbabilityMeasure μ_f := isProbabilityMeasure_locationScaleTMeasure μ σ hν_f
  have : IsProbabilityMeasure (volume.withDensity fun y => ENNReal.ofReal (g y)) :=
    hμ_g_eq ▸ hprob_g
  have : IsProbabilityMeasure (volume.withDensity fun y => ENNReal.ofReal (f y)) :=
    hμ_f_eq ▸ hprob_f
  have hg_cont := continuous_convTMarginalPDFReal ι μ₀ v Ξ hν hnondeg
  have hf_cont := continuous_locationScaleTPDFReal μ (σ ^ 2) ν_f
  have hg0 := convTMarginalPDFReal_nonneg ι μ₀ v Ξ hν hnondeg
  have hf0 := locationScaleTPDFReal_pos μ (sq_pos_of_pos hσ) hν_f
  have hllr : Integrable (llr μ_g μ_f) μ_g :=
    (integrable_llr_convTMarginal_locationScaleT ι μ₀ v Ξ hν hnondeg μ hσ hν_f).2
  rw [hμ_g_eq, hμ_f_eq] at hllr
  have hzero : klic g f = 0 ↔
      (volume.withDensity fun y => ENNReal.ofReal (g y)) =
        (volume.withDensity fun y => ENNReal.ofReal (f y)) :=
    (klic_eq_zero_iff hg_cont.measurable hf_cont.measurable hg0 hf0 hllr).1
  rw [← hμ_g_eq, ← hμ_f_eq] at hzero
  have hklic_eq : klic g f = -(klDiv μ_g μ_f).toReal := by
    rw [hμ_g_eq, hμ_f_eq]
    exact klic_eq_neg_toReal_klDiv hg_cont.measurable hf_cont.measurable hg0 hf0 hllr
  refine ⟨hklic_eq, klic_nonpos hg_cont.measurable hf_cont.measurable hg0 hf0 hllr,
    hzero, hzero.trans ⟨fun h_eq => ?_, fun hpt => by rw [hμ_g_eq, hμ_f_eq, funext hpt]⟩⟩
  rw [hμ_g_eq, hμ_f_eq] at h_eq
  exact fun y => congrFun (MeasureTheory.continuous_eq_of_withDensity_ofReal_eq hg_cont hf_cont
    hg0 (fun z => (hf0 z).le) h_eq) y

end ConvTKLIC

end KLIC

end Papers.arxiv_2404_00864
