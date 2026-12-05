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

public import Mathlib.Probability.Kernel.Posterior
public import Papers.arxiv_2406_05843.PValuesAndConfidence
public import Papers.arxiv_2406_05843.RelativeBeliefAndBayesFactor
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Jeffreys–Lindley Paradox, Prior Biases, and Frequentist Coverage

Formalization of Section 3.4.1 (*Bias and Error Probabilities*, including Examples 8 and 9,
lines 1001–1116) of Michael Evans, *The Concept of Statistical Evidence: Historical Roots and
Current Developments* (`Evansarticle.tex`, `arXiv:2406.05843`,
2024-06-09).

## Main declarations

- **Example 8 (location normal and the Jeffreys–Lindley paradox)**:
  `normalLocRB`, `normalLocRB_def`, `normalLocRB_eq_relBeliefRatio`,
  `normalLocRB_sampleMean_eq_relBeliefRatio`, `normalLocRB_eq_posterior_div_prior`,
  `bayesFactorEventPair_normalLoc_eq_normalLocRB`, `normalLocRB_eq`, `normalLocRB_pos`,
  `measurable_normalLocRB`, `measurable_normalLocRB_xbar`, `tendsto_normalLocRB_atTop`,
  `normalLocStrength`, `normalLocStrength_def`, `normalLocStrength_mem_Icc`,
  `normalLocRB_sublevel_eq`, `normalLocStrength_eq_cdf`, `tendsto_normalLocStrength_atTop`,
  `tendsto_normalLocStrength_sampleMean_atTop`, `example8_jeffreysLindley_fiveSigma`.
- **Biases for hypothesis assessment (H) and estimation (E), confidence, and Fubini duality**:
  `biasAgainstH`, `biasAgainstH_def`, `biasAgainstH_apply`, `biasAgainstH_nonneg`,
  `biasAgainstH_le_one`, `biasAgainstH_mem_Icc`, `biasAgainstH_eq_one_sub_plausible_coverage`,
  `biasInFavorH`, `biasInFavorH_def`, `biasInFavorH_apply`, `biasInFavorH_nonneg`,
  `bddAbove_biasInFavorH_image`, `biasInFavorH_le_one`, `biasInFavorH_mem_Icc`,
  `le_biasInFavorH_of_le`, `biasInFavorH_le_of_forall`, `biasInFavorH_eq_implausible`,
  `biasAgainstE`, `biasAgainstE_def`, `biasAgainstE_nonneg`, `biasAgainstE_le_one`,
  `biasAgainstE_mem_Icc`, `biasAgainstE_eq_avg_not_mem_plausible`,
  `biasInFavorE`, `biasInFavorE_def`, `biasInFavorE_nonneg`, `biasInFavorE_le_one`,
  `biasInFavorE_mem_Icc`, `biasInFavorE_eq_implausible`,
  `bayesianConfidence`, `bayesianConfidence_def`, `bayesianConfidence_mem_Icc`,
  `bayesianConfidence_eq_avg_frequentist`, `one_sub_iSup_biasAgainstH_le_plausible_coverage`,
  `one_sub_biasAgainstH_le_plausible_coverage_of_isMaxOn`,
  `integral_compProd_measureReal_eq_swap`, `bayesianConfidence_eq_avg_posterior_content`,
  `bayesianConfidence_eq_avg_posterior_content_posterior`,
  `bayesianConfidence_eq_avg_frequentist_comp`.
- **Example 9 (normal location bias asymptotics)**:
  `normalBiasCutoff`, `normalBiasCutoff_def`, `normalBiasCutoff_nonneg`, `normalBiasCutoff_pos`,
  `normalBiasCutoff_sq`, `normalLocRB_le_one_iff`, `one_le_normalLocRB_iff`,
  `normalBiasAgainstH_eq`, `normalBiasInFavorH_ge`, `normalBiasInFavorH_le`,
  `normalBiasInFavorH_eq`, `biasAgainstH_iidNormalSample_eq`, `biasInFavorH_iidNormalSample_eq`,
  `tendsto_normalBiasAgainstH_atTop_tau`, `tendsto_normalBiasInFavorH_atTop_tau`,
  `tendsto_normalBiasAgainstH_atTop_n`, `tendsto_normalBiasInFavorH_atTop_n`.

## Source correspondence

Corresponds to `Evansarticle.tex`, Section 3.4.1 (lines 1001–1116):
- Lines 1013–1033 (Example 8): `normalLocRB`, `normalLocRB_eq`,
  `bayesFactorEventPair_normalLoc_eq_normalLocRB`, `tendsto_normalLocRB_atTop`,
  `normalLocStrength`, `normalLocRB_sublevel_eq`, `normalLocStrength_eq_cdf`,
  `tendsto_normalLocStrength_atTop`, `tendsto_normalLocStrength_sampleMean_atTop`,
  `example8_jeffreysLindley_fiveSigma`.
- Lines 1037–1060 (Biases for **H**): `biasAgainstH`, `biasInFavorH`, and their `[0, 1]` API.
- Lines 1062–1074 (Example 9): `normalBiasCutoff`, `normalLocRB_le_one_iff`,
  `one_le_normalLocRB_iff`, `normalBiasAgainstH_eq`, `normalBiasInFavorH_eq`,
  `tendsto_normalBiasAgainstH_atTop_tau`, `tendsto_normalBiasInFavorH_atTop_tau`,
  `tendsto_normalBiasAgainstH_atTop_n`, `tendsto_normalBiasInFavorH_atTop_n`.
- Lines 1076–1110 (Biases for **E**, frequentist coverage lower bound, and Fubini equivalence):
  `biasAgainstE`, `biasInFavorE`, `bayesianConfidence`,
  `biasAgainstH_eq_one_sub_plausible_coverage`, `biasInFavorH_eq_implausible`,
  `bayesianConfidence_eq_avg_frequentist`, `one_sub_iSup_biasAgainstH_le_plausible_coverage`,
  `one_sub_biasAgainstH_le_plausible_coverage_of_isMaxOn`,
  `bayesianConfidence_eq_avg_posterior_content`,
  `bayesianConfidence_eq_avg_posterior_content_posterior`,
  `bayesianConfidence_eq_avg_frequentist_comp`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2406_05843

/-! ### 1. Example 8: Location Normal Model and the Jeffreys–Lindley Paradox -/

section JeffreysLindleyParadox

private lemma nnreal_mk_ne_zero {r : ℝ} (hr : 0 < r) : NNReal.mk r hr.le ≠ 0 := by
  intro h
  exact hr.ne' (congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) h)

/-- Relative belief ratio `RB(μ | xbar) = f_μ(xbar) / m(xbar)` in the conjugate location normal
model `xbar ~ N(μ, σ₀^2 / n)` with prior `μ ~ N(μ₀, τ₀^2)`. -/
def normalLocRB (n : ℕ) (σ₀ μ₀ τ₀ xbar μ : ℝ) : ℝ :=
  gaussianPDFReal μ
      (NNReal.mk (σ₀ ^ 2 / n) (div_nonneg (sq_nonneg σ₀) (Nat.cast_nonneg n))) xbar /
    priorPredictive (gaussianReal μ₀ (NNReal.mk (τ₀ ^ 2) (sq_nonneg τ₀)))
      (fun θ u ↦ gaussianPDFReal θ
        (NNReal.mk (σ₀ ^ 2 / n) (div_nonneg (sq_nonneg σ₀) (Nat.cast_nonneg n))) u)
      xbar

/-- Definitional unfolding of `Papers.arxiv_2406_05843.normalLocRB`. -/
theorem normalLocRB_def (n : ℕ) (σ₀ μ₀ τ₀ xbar μ : ℝ) :
    normalLocRB n σ₀ μ₀ τ₀ xbar μ =
      gaussianPDFReal μ
          (NNReal.mk (σ₀ ^ 2 / n) (div_nonneg (sq_nonneg σ₀) (Nat.cast_nonneg n))) xbar /
        priorPredictive (gaussianReal μ₀ (NNReal.mk (τ₀ ^ 2) (sq_nonneg τ₀)))
          (fun θ u ↦ gaussianPDFReal θ
            (NNReal.mk (σ₀ ^ 2 / n) (div_nonneg (sq_nonneg σ₀) (Nat.cast_nonneg n))) u)
          xbar :=
  rfl

/-- Bridge expressing `normalLocRB` as `relBeliefRatio` with a point-mass conditional prior on
`μ`. -/
theorem normalLocRB_eq_relBeliefRatio (n : ℕ) (σ₀ μ₀ τ₀ xbar μ : ℝ) :
    normalLocRB n σ₀ μ₀ τ₀ xbar μ =
      relBeliefRatio Measure.dirac (gaussianReal μ₀ (NNReal.mk (τ₀ ^ 2) (sq_nonneg τ₀)))
        (fun θ u ↦ gaussianPDFReal θ
          (NNReal.mk (σ₀ ^ 2 / n) (div_nonneg (sq_nonneg σ₀) (Nat.cast_nonneg n))) u)
        xbar μ := by
  rw [normalLocRB_def, relBeliefRatio_apply, condPredictive_apply, integral_dirac]

/-- Equivalence between the `n`-sample location normal relative belief ratio at `x : Fin n → ℝ`
and `normalLocRB` evaluated at `sampleMean x`. -/
theorem normalLocRB_sampleMean_eq_relBeliefRatio {n : ℕ} (hn : 0 < n) {σ₀ : ℝ}
    (hσ : 0 < σ₀) (μ₀ τ₀ : ℝ) (x : Fin n → ℝ) (μ : ℝ) :
    relBeliefRatio Measure.dirac (gaussianReal μ₀ (NNReal.mk (τ₀ ^ 2) (sq_nonneg τ₀)))
        (fun θ (y : Fin n → ℝ) ↦
          ∏ i : Fin n, gaussianPDFReal θ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀)) (y i))
        x μ =
      normalLocRB n σ₀ μ₀ τ₀ (sampleMean x) μ := by
  let C : ℝ := normalSampleResidConst n σ₀ x
  have hC : 0 < C := normalSampleResidConst_pos hn hσ x
  rw [relBeliefRatio_apply, condPredictive_apply, integral_dirac, priorPredictive_apply,
    normalLocRB_def, priorPredictive_apply]
  simp_rw [prod_gaussianPDFReal_eq_normalSampleResidConst_mul hn hσ]
  rw [integral_const_mul C, mul_div_mul_left _ _ hC.ne']

/-- Savage–Dickey ratio form of `normalLocRB`: `normalLocRB` equals the conjugate posterior
density divided by the prior density. -/
theorem normalLocRB_eq_posterior_div_prior {n : ℕ} (hn : 0 < n) {σ₀ τ₀ : ℝ}
    (hσ : 0 < σ₀) (hτ : 0 < τ₀) (μ₀ xbar μ : ℝ) :
    normalLocRB n σ₀ μ₀ τ₀ xbar μ =
      gaussianPDFReal (normalPostMean n σ₀ μ₀ τ₀ xbar)
          (NNReal.mk (normalPostVar n σ₀ τ₀) (normalPostVar_pos hn hσ hτ).le) μ /
        gaussianPDFReal μ₀ (NNReal.mk (τ₀ ^ 2) (sq_nonneg τ₀)) μ := by
  let v₀ : ℝ≥0 := NNReal.mk (τ₀ ^ 2) (sq_nonneg τ₀)
  have hv₀ : v₀ ≠ 0 := nnreal_mk_ne_zero (pow_pos hτ 2)
  have hpr : 0 < gaussianPDFReal μ₀ v₀ μ := gaussianPDFReal_pos μ₀ v₀ μ hv₀
  have hpost := posteriorDensity_gaussianReal_sampleMean hn hσ hτ μ₀ μ xbar
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : 0 < priorPredictive (gaussianReal μ₀ v₀)
      (fun θ u ↦ gaussianPDFReal θ
        (NNReal.mk (σ₀ ^ 2 / n) (div_nonneg (sq_nonneg σ₀) (Nat.cast_nonneg n))) u)
      xbar := by
    rw [priorPredictive_gaussianReal_sampleMean hn hσ hτ]
    exact gaussianPDFReal_pos _ _ _
      (nnreal_mk_ne_zero (by positivity : (0 : ℝ) < σ₀ ^ 2 / n + τ₀ ^ 2))
  rw [normalLocRB_def, div_eq_div_iff hm_pos.ne' hpr.ne']
  calc
    gaussianPDFReal μ
          (NNReal.mk (σ₀ ^ 2 / n) (div_nonneg (sq_nonneg σ₀) (Nat.cast_nonneg n))) xbar *
        gaussianPDFReal μ₀ v₀ μ
      = gaussianPDFReal μ₀ v₀ μ *
          gaussianPDFReal μ
            (NNReal.mk (σ₀ ^ 2 / n) (div_nonneg (sq_nonneg σ₀) (Nat.cast_nonneg n))) xbar := by
        ring
    _ = gaussianPDFReal (normalPostMean n σ₀ μ₀ τ₀ xbar)
          (NNReal.mk (normalPostVar n σ₀ τ₀) (normalPostVar_pos hn hσ hτ).le) μ *
        priorPredictive (gaussianReal μ₀ v₀)
          (fun θ u ↦ gaussianPDFReal θ
            (NNReal.mk (σ₀ ^ 2 / n) (div_nonneg (sq_nonneg σ₀) (Nat.cast_nonneg n))) u)
          xbar := by
        rw [← hpost, div_mul_cancel₀ _ hm_pos.ne']

/-- **Bayes factor equals relative belief ratio for the point null `H₀ : μ = μ₀`**: under a
spike-and-slab prior `mixturePrior p (Measure.dirac μ₀) N(μ₀, τ₀^2)` (`p ∈ (0, 1)`, `0 < τ₀`),
the Bayes factor for `{μ₀}` equals `normalLocRB n σ₀ μ₀ τ₀ xbar μ₀`. -/
theorem bayesFactorEventPair_normalLoc_eq_normalLocRB {n : ℕ} (hn : 0 < n) {σ₀ τ₀ : ℝ}
    (hσ : 0 < σ₀) (hτ : 0 < τ₀) (μ₀ xbar : ℝ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let prior : Measure ℝ := gaussianReal μ₀ (NNReal.mk (τ₀ ^ 2) (sq_nonneg τ₀))
    let f : ℝ → ℝ → ℝ := fun θ u ↦ gaussianPDFReal θ
      (NNReal.mk (σ₀ ^ 2 / n) (div_nonneg (sq_nonneg σ₀) (Nat.cast_nonneg n))) u
    bayesFactorEventPair (mixturePrior p (Measure.dirac μ₀) prior)
        (bayesPosterior (mixturePrior p (Measure.dirac μ₀) prior) f xbar) {μ₀} =
      normalLocRB n σ₀ μ₀ τ₀ xbar μ₀ := by
  intro prior f
  let _ : NullSingletonClass prior :=
    nullSingletonClass_gaussianReal (nnreal_mk_ne_zero (pow_pos hτ 2))
  have hm_pos : 0 < priorPredictive prior f xbar := by
    rw [show priorPredictive prior f xbar =
        gaussianPDFReal μ₀ (NNReal.mk (σ₀ ^ 2 / n + τ₀ ^ 2) (by positivity)) xbar from
      priorPredictive_gaussianReal_sampleMean hn hσ hτ μ₀ xbar]
    exact gaussianPDFReal_pos _ _ _
      (nnreal_mk_ne_zero (by positivity : (0 : ℝ) < σ₀ ^ 2 / n + τ₀ ^ 2))
  have hbf := bayesFactorEventPair_mixturePrior (Ψ := (id : ℝ → ℝ)) (condPrior := Measure.dirac)
    (measurableSet_singleton μ₀) hp (measure_singleton μ₀) (by simp)
    (ae_of_all _ fun θ ↦ gaussianPDFReal_nonneg _ _ _)
    (ae_of_all _ fun θ ↦ gaussianPDFReal_nonneg _ _ _)
    (integrable_dirac (by simp)) hm_pos
  have hrb : relBeliefRatio Measure.dirac prior f xbar μ₀ =
      normalLocRB n σ₀ μ₀ τ₀ xbar μ₀ :=
    (normalLocRB_eq_relBeliefRatio n σ₀ μ₀ τ₀ xbar μ₀).symm
  exact hbf.trans hrb

/-- Exact closed form for `normalLocRB` when `0 < n`, `0 < σ₀`, and `0 < τ₀`. -/
theorem normalLocRB_eq {n : ℕ} (hn : 0 < n) {σ₀ τ₀ : ℝ} (hσ : 0 < σ₀) (hτ : 0 < τ₀)
    (μ₀ xbar μ : ℝ) :
    normalLocRB n σ₀ μ₀ τ₀ xbar μ =
      √(1 + τ₀ ^ 2 / (σ₀ ^ 2 / n)) *
        rexp (-(xbar - μ) ^ 2 / (2 * (σ₀ ^ 2 / n)) +
          (xbar - μ₀) ^ 2 / (2 * (σ₀ ^ 2 / n + τ₀ ^ 2))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hv_pos : 0 < σ₀ ^ 2 / n := by positivity
  rw [normalLocRB_def, priorPredictive_gaussianReal_sampleMean hn hσ hτ μ₀ xbar,
    gaussianPDFReal_def, gaussianPDFReal_def]
  change ((√(2 * π * (σ₀ ^ 2 / n)))⁻¹ * rexp (-(xbar - μ) ^ 2 / (2 * (σ₀ ^ 2 / n)))) /
      ((√(2 * π * (σ₀ ^ 2 / n + τ₀ ^ 2)))⁻¹ *
        rexp (-(xbar - μ₀) ^ 2 / (2 * (σ₀ ^ 2 / n + τ₀ ^ 2)))) =
    √(1 + τ₀ ^ 2 / (σ₀ ^ 2 / n)) *
      rexp (-(xbar - μ) ^ 2 / (2 * (σ₀ ^ 2 / n)) +
        (xbar - μ₀) ^ 2 / (2 * (σ₀ ^ 2 / n + τ₀ ^ 2)))
  rw [mul_div_mul_comm, inv_div_inv, ← Real.sqrt_div (by positivity),
    show 2 * π * (σ₀ ^ 2 / n + τ₀ ^ 2) / (2 * π * (σ₀ ^ 2 / n)) = 1 + τ₀ ^ 2 / (σ₀ ^ 2 / n) by
      field_simp [hv_pos.ne'],
    ← Real.exp_sub]
  congr 2
  ring

/-- Positivity of `normalLocRB` when `0 < n`, `0 < σ₀`, and `0 < τ₀`. -/
theorem normalLocRB_pos {n : ℕ} (hn : 0 < n) {σ₀ τ₀ : ℝ} (hσ : 0 < σ₀) (hτ : 0 < τ₀)
    (μ₀ xbar μ : ℝ) :
    0 < normalLocRB n σ₀ μ₀ τ₀ xbar μ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [normalLocRB_eq hn hσ hτ]
  positivity

/-- Measurability of `μ ↦ normalLocRB n σ₀ μ₀ τ₀ xbar μ`. -/
@[fun_prop]
theorem measurable_normalLocRB (n : ℕ) (σ₀ μ₀ τ₀ xbar : ℝ) :
    Measurable (normalLocRB n σ₀ μ₀ τ₀ xbar) := by
  change Measurable fun μ ↦ normalLocRB n σ₀ μ₀ τ₀ xbar μ
  simp_rw [normalLocRB_def]
  fun_prop

/-- Measurability of `xbar ↦ normalLocRB n σ₀ μ₀ τ₀ xbar μ`. -/
@[fun_prop]
theorem measurable_normalLocRB_xbar (n : ℕ) (σ₀ μ₀ τ₀ μ : ℝ) :
    Measurable (fun xbar ↦ normalLocRB n σ₀ μ₀ τ₀ xbar μ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [normalLocRB_def, gaussianPDFReal_zero_var]
  rcases eq_or_ne σ₀ 0 with rfl | hσ
  · simp [normalLocRB_def, gaussianPDFReal_zero_var]
  rcases eq_or_ne τ₀ 0 with rfl | hτ
  · have hdir : (gaussianReal μ₀ (NNReal.mk (0 ^ 2) (sq_nonneg 0))) = Measure.dirac μ₀ := by
      rw [show (NNReal.mk (0 ^ 2) (sq_nonneg 0)) = 0 by ext; simp, gaussianReal_zero_var]
    simp_rw [normalLocRB_def, hdir, priorPredictive_apply, integral_dirac, gaussianPDFReal_def]
    fun_prop
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have hσ_abs : 0 < |σ₀| := abs_pos.mpr hσ
  have hτ_abs : 0 < |τ₀| := abs_pos.mpr hτ
  have heq : (fun xbar ↦ normalLocRB n σ₀ μ₀ τ₀ xbar μ) =
      fun xbar ↦ normalLocRB n |σ₀| μ₀ |τ₀| xbar μ := by
    funext xbar
    simp only [normalLocRB_def, sq_abs]
  rw [heq]
  simp_rw [normalLocRB_eq hn_pos hσ_abs hτ_abs]
  fun_prop

/-- **Jeffreys–Lindley divergence**: for fixed `0 < n`, `0 < σ₀`, `μ₀`, and `xbar`,
`normalLocRB n σ₀ μ₀ τ₀ xbar μ₀ → ∞` as the prior scale `τ₀ → ∞`. -/
theorem tendsto_normalLocRB_atTop {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ : 0 < σ₀) (μ₀ xbar : ℝ) :
    Tendsto (fun τ₀ ↦ normalLocRB n σ₀ μ₀ τ₀ xbar μ₀) atTop atTop := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hv_pos : 0 < σ₀ ^ 2 / n := by positivity
  let c : ℝ := rexp (-(xbar - μ₀) ^ 2 / (2 * (σ₀ ^ 2 / n)))
  have hc_pos : 0 < c := Real.exp_pos _
  have hsq : Tendsto (fun τ₀ : ℝ ↦ 1 + τ₀ ^ 2 / (σ₀ ^ 2 / n)) atTop atTop :=
    tendsto_const_nhds.add_atTop
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const hv_pos)
  have hlow : Tendsto (fun τ₀ : ℝ ↦ √(1 + τ₀ ^ 2 / (σ₀ ^ 2 / n)) * c) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp hsq).atTop_mul_const hc_pos
  refine tendsto_atTop_mono' atTop ?_ hlow
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ₀ hτ
  rw [normalLocRB_eq hn hσ hτ]
  have hle : c ≤ rexp (-(xbar - μ₀) ^ 2 / (2 * (σ₀ ^ 2 / n)) +
      (xbar - μ₀) ^ 2 / (2 * (σ₀ ^ 2 / n + τ₀ ^ 2))) :=
    Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))
  exact mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)

/-- Posterior relative-belief strength of evidence for `μ` in the conjugate location normal model
`xbar ~ N(μ, σ₀^2 / n)` with prior `μ ~ N(μ₀, τ₀^2)`. -/
def normalLocStrength (n : ℕ) (σ₀ μ₀ τ₀ xbar μ : ℝ) : ℝ :=
  evidenceStrength
    (bayesPosterior (gaussianReal μ₀ (NNReal.mk (τ₀ ^ 2) (sq_nonneg τ₀)))
      (fun θ u ↦ gaussianPDFReal θ
        (NNReal.mk (σ₀ ^ 2 / n) (div_nonneg (sq_nonneg σ₀) (Nat.cast_nonneg n))) u)
      xbar)
    (normalLocRB n σ₀ μ₀ τ₀ xbar) μ

/-- Definitional unfolding of `Papers.arxiv_2406_05843.normalLocStrength`. -/
theorem normalLocStrength_def (n : ℕ) (σ₀ μ₀ τ₀ xbar μ : ℝ) :
    normalLocStrength n σ₀ μ₀ τ₀ xbar μ =
      evidenceStrength
        (bayesPosterior (gaussianReal μ₀ (NNReal.mk (τ₀ ^ 2) (sq_nonneg τ₀)))
          (fun θ u ↦ gaussianPDFReal θ
            (NNReal.mk (σ₀ ^ 2 / n) (div_nonneg (sq_nonneg σ₀) (Nat.cast_nonneg n))) u)
          xbar)
        (normalLocRB n σ₀ μ₀ τ₀ xbar) μ :=
  rfl

/-- Every `normalLocStrength` value lies in `[0, 1]` when `0 < n`, `0 < σ₀`, and `0 < τ₀`. -/
theorem normalLocStrength_mem_Icc {n : ℕ} (hn : 0 < n) {σ₀ τ₀ : ℝ} (hσ : 0 < σ₀) (hτ : 0 < τ₀)
    (μ₀ xbar μ : ℝ) :
    normalLocStrength n σ₀ μ₀ τ₀ xbar μ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [normalLocStrength_def, evidenceStrength_def,
    bayesPosterior_gaussianReal_sampleMean hn hσ hτ μ₀ xbar]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- **Level-set equivalence**: the sublevel set `{μ | RB(μ | xbar) ≤ RB(μ_test | xbar)}` equals
`{μ | |xbar - μ_test| ≤ |μ - xbar|}`, completely independent of the prior scale `τ₀`. -/
theorem normalLocRB_sublevel_eq {n : ℕ} (hn : 0 < n) {σ₀ τ₀ : ℝ} (hσ : 0 < σ₀) (hτ : 0 < τ₀)
    (μ₀ xbar μ_test : ℝ) :
    {μ | normalLocRB n σ₀ μ₀ τ₀ xbar μ ≤ normalLocRB n σ₀ μ₀ τ₀ xbar μ_test} =
      {μ | |xbar - μ_test| ≤ |μ - xbar|} := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpre_pos : 0 < √(1 + τ₀ ^ 2 / (σ₀ ^ 2 / n)) := Real.sqrt_pos.mpr (by positivity)
  ext μ
  simp only [Set.mem_ofPred_eq, normalLocRB_eq hn hσ hτ, mul_le_mul_iff_right₀ hpre_pos,
    Real.exp_le_exp, add_le_add_iff_right,
    div_le_div_iff_of_pos_right (by positivity : 0 < 2 * (σ₀ ^ 2 / n)),
    neg_le_neg_iff, sq_le_sq, abs_sub_comm μ xbar]

/-- **Closed-form CDF formula for `normalLocStrength`**: exact representation in terms of the
standard Gaussian CDF and the conjugate posterior mean and variance. -/
theorem normalLocStrength_eq_cdf {n : ℕ} (hn : 0 < n) {σ₀ τ₀ : ℝ} (hσ : 0 < σ₀) (hτ : 0 < τ₀)
    (μ₀ xbar μ : ℝ) :
    normalLocStrength n σ₀ μ₀ τ₀ xbar μ =
      1 - (cdf (gaussianReal 0 1)
            ((xbar + |xbar - μ| - normalPostMean n σ₀ μ₀ τ₀ xbar) /
              √(normalPostVar n σ₀ τ₀)) -
          cdf (gaussianReal 0 1)
            ((xbar - |xbar - μ| - normalPostMean n σ₀ μ₀ τ₀ xbar) /
              √(normalPostVar n σ₀ τ₀))) := by
  let vp : ℝ≥0 := NNReal.mk (normalPostVar n σ₀ τ₀) (normalPostVar_pos hn hσ hτ).le
  have hvp : vp ≠ 0 := nnreal_mk_ne_zero (normalPostVar_pos hn hσ hτ)
  let r : ℝ := |xbar - μ|
  have hr : 0 ≤ r := abs_nonneg _
  have hcompl :
      {θ | |xbar - μ| ≤ |θ - xbar|} = (Set.Ioo (xbar - r) (xbar + r))ᶜ := by
    ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Ioo, r]
    constructor
    · intro hle ⟨h1, h2⟩
      exact hle.not_gt (abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩)
    · intro hnot
      by_contra hlt
      have h := abs_sub_lt_iff.mp (not_le.mp hlt)
      exact hnot ⟨by linarith [h.2], by linarith [h.1]⟩
  rw [normalLocStrength_def, evidenceStrength_def,
    bayesPosterior_gaussianReal_sampleMean hn hσ hτ μ₀ xbar,
    normalLocRB_sublevel_eq hn hσ hτ μ₀ xbar μ, hcompl,
    probReal_compl_eq_one_sub measurableSet_Ioo,
    measureReal_gaussianReal_eq_cdf_zero_one _ hvp (by linarith) Subset.rfl Set.Ioo_subset_Icc_self]
  rfl

/-- **Jeffreys–Lindley strength limit**: as the prior scale `τ₀ → ∞`, `normalLocStrength`
converges to the two-sided tail probability `2 * (1 - Φ(√n * |xbar - μ| / σ₀))`. -/
theorem tendsto_normalLocStrength_atTop {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ : 0 < σ₀)
    (μ₀ xbar μ : ℝ) :
    Tendsto (fun τ₀ ↦ normalLocStrength n σ₀ μ₀ τ₀ xbar μ) atTop
      (𝓝 (2 * (1 - cdf (gaussianReal 0 1) (√(n : ℝ) * |xbar - μ| / σ₀)))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hinv_tau2 : Tendsto (fun τ₀ : ℝ ↦ 1 / τ₀ ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hvar : Tendsto (fun τ₀ : ℝ ↦ normalPostVar n σ₀ τ₀) atTop (𝓝 (σ₀ ^ 2 / n)) := by
    have hden := (tendsto_const_nhds (x := (n : ℝ) / σ₀ ^ 2)).add hinv_tau2
    rw [add_zero] at hden
    simpa only [normalPostVar_def, inv_div] using hden.inv₀ (by positivity)
  have hsqrt_v : Tendsto (fun τ₀ : ℝ ↦ √(normalPostVar n σ₀ τ₀)) atTop (𝓝 (σ₀ / √(n : ℝ))) := by
    have hs := (Real.continuous_sqrt.tendsto _).comp hvar
    rwa [Real.sqrt_div (sq_nonneg σ₀), Real.sqrt_sq hσ.le] at hs
  have hmean : Tendsto (fun τ₀ : ℝ ↦ normalPostMean n σ₀ μ₀ τ₀ xbar) atTop (𝓝 xbar) := by
    have hnum := (tendsto_const_nhds (x := (n : ℝ) * xbar / σ₀ ^ 2)).add
      ((tendsto_const_nhds (x := μ₀)).div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
    rw [add_zero] at hnum
    have hmul := hvar.mul hnum
    rw [show (σ₀ ^ 2 / n) * ((n : ℝ) * xbar / σ₀ ^ 2) = xbar by
      field_simp [hσ.ne', hn_pos.ne']] at hmul
    simpa only [normalPostMean_def] using hmul
  let z : ℝ := √(n : ℝ) * |xbar - μ| / σ₀
  have hs_pos : 0 < σ₀ / √(n : ℝ) := by positivity
  have harg_plus : Tendsto (fun τ₀ : ℝ ↦
      (xbar + |xbar - μ| - normalPostMean n σ₀ μ₀ τ₀ xbar) / √(normalPostVar n σ₀ τ₀))
      atTop (𝓝 z) := by
    have hlim := ((tendsto_const_nhds (x := xbar + |xbar - μ|)).sub hmean).div hsqrt_v hs_pos.ne'
    rwa [show (xbar + |xbar - μ| - xbar) / (σ₀ / √(n : ℝ)) = z by
      dsimp [z]; field_simp [hσ.ne', (Real.sqrt_pos.mpr hn_pos).ne']; ring] at hlim
  have harg_minus : Tendsto (fun τ₀ : ℝ ↦
      (xbar - |xbar - μ| - normalPostMean n σ₀ μ₀ τ₀ xbar) / √(normalPostVar n σ₀ τ₀))
      atTop (𝓝 (-z)) := by
    have hlim := ((tendsto_const_nhds (x := xbar - |xbar - μ|)).sub hmean).div hsqrt_v hs_pos.ne'
    rwa [show (xbar - |xbar - μ| - xbar) / (σ₀ / √(n : ℝ)) = -z by
      dsimp [z]; field_simp [hσ.ne', (Real.sqrt_pos.mpr hn_pos).ne']; ring] at hlim
  have hcdf_plus :=
    (hasDerivAt_cdf_gaussianReal 0 one_ne_zero z).continuousAt.tendsto.comp harg_plus
  have hcdf_minus :=
    (hasDerivAt_cdf_gaussianReal 0 one_ne_zero (-z)).continuousAt.tendsto.comp harg_minus
  have hlim_rhs : Tendsto (fun τ₀ : ℝ ↦
      1 - (cdf (gaussianReal 0 1)
            ((xbar + |xbar - μ| - normalPostMean n σ₀ μ₀ τ₀ xbar) / √(normalPostVar n σ₀ τ₀)) -
          cdf (gaussianReal 0 1)
            ((xbar - |xbar - μ| - normalPostMean n σ₀ μ₀ τ₀ xbar) / √(normalPostVar n σ₀ τ₀))))
      atTop (𝓝 (2 * (1 - cdf (gaussianReal 0 1) z))) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub (hcdf_plus.sub hcdf_minus)
    rwa [show (1 : ℝ) - (cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) (-z)) =
        2 * (1 - cdf (gaussianReal 0 1) z) by rw [cdf_gaussianReal_zero_one_neg]; ring] at h1
  refine hlim_rhs.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ₀ hτ
  exact (normalLocStrength_eq_cdf hn hσ hτ μ₀ xbar μ).symm

/-- When `xbar = sampleMean x` and `μ = μ₀`, `normalLocStrength` converges as `τ₀ → ∞` to the
two-sided location normal p-value `pValue_locationNormal`. -/
theorem tendsto_normalLocStrength_sampleMean_atTop {n : ℕ} (hn : 0 < n) {σ₀ : ℝ}
    (hσ : 0 < σ₀) (μ₀ : ℝ) (x : Fin n → ℝ) :
    Tendsto (fun τ₀ ↦ normalLocStrength n σ₀ μ₀ τ₀ (sampleMean x) μ₀) atTop
      (𝓝 (pValue (fun μ ↦ iidNormalSample n μ σ₀) id (locationNormalStat n σ₀) μ₀ x)) := by
  rw [pValue_locationNormal hn hσ μ₀ x]
  exact tendsto_normalLocStrength_atTop hn hσ μ₀ (sampleMean x) μ₀

/-- **Example 8 five-sigma Jeffreys–Lindley illustration**: when
`locationNormalStat n σ₀ μ₀ x = 5` (`0 < n`, `0 < σ₀`), the two-sided p-value is strictly below
`1 / 10 ^ 5` (strong frequentist evidence against `H₀`), while as `τ₀ → ∞` the relative belief
ratio at `μ₀` diverges to `+∞` (evidence in favor of `H₀`) and its strength converges to the
p-value. -/
theorem example8_jeffreysLindley_fiveSigma {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ : 0 < σ₀)
    (μ₀ : ℝ) {x : Fin n → ℝ} (hfive : locationNormalStat n σ₀ μ₀ x = 5) :
    pValue (fun μ ↦ iidNormalSample n μ σ₀) id (locationNormalStat n σ₀) μ₀ x < 1 / 10 ^ 5 ∧
      Tendsto (fun τ₀ ↦ normalLocRB n σ₀ μ₀ τ₀ (sampleMean x) μ₀) atTop atTop ∧
      Tendsto (fun τ₀ ↦ normalLocStrength n σ₀ μ₀ τ₀ (sampleMean x) μ₀) atTop
        (𝓝 (pValue (fun μ ↦ iidNormalSample n μ σ₀) id (locationNormalStat n σ₀) μ₀ x)) := by
  have _ : NullSingletonClass (gaussianReal (0 : ℝ) 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  have hstat : √(n : ℝ) * |sampleMean x - μ₀| / σ₀ = 5 := by
    simpa only [locationNormalStat_apply] using hfive
  have hp_lt : pValue (fun μ ↦ iidNormalSample n μ σ₀) id (locationNormalStat n σ₀) μ₀ x <
      1 / 10 ^ 5 := by
    rw [pValue_locationNormal hn hσ μ₀ x, hstat, ← measureReal_Ici_eq_one_sub_cdf]
    have hchernoff := measure_ge_le_exp_mul_mgf (μ := gaussianReal (0 : ℝ) 1) (X := id)
      (t := (5 : ℝ)) 5 (by norm_num) (by
        simpa [id_eq] using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 5)
    rw [mgf_id_gaussianReal] at hchernoff
    have hmgf : rexp (-5 * 5) * rexp (0 * 5 + ((1 : ℝ≥0) : ℝ) * 5 ^ 2 / 2) =
        rexp (-(25 / 2)) := by
      rw [← Real.exp_add]; congr 1; norm_num
    rw [hmgf] at hchernoff
    have hexp_half : (1.6 : ℝ) < rexp (1 / 2) := by
      have hsq : (1.6 : ℝ) ^ 2 < rexp (1 / 2) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_gt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hexp12 : (2.7 : ℝ) ^ 12 < rexp 12 := by
      have hpow := pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9] : (2.7 : ℝ) < rexp 1)
        (by norm_num : (0 : ℝ) ≤ 2.7) (by norm_num : 12 ≠ 0)
      rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hpow
    have hexp252 : (200000 : ℝ) < rexp (25 / 2) := by
      rw [show rexp (25 / 2) = rexp 12 * rexp (1 / 2) by rw [← Real.exp_add]; congr 1; norm_num]
      have hprod := mul_lt_mul'' hexp12 hexp_half (by positivity) (by positivity)
      linarith [show (200000 : ℝ) < 2.7 ^ 12 * 1.6 by norm_num]
    have htail : rexp (-(25 / 2)) < 1 / 200000 := by
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ (by positivity) hexp252
    have hci : {ω : ℝ | 5 ≤ id ω} = Set.Ici 5 := rfl
    rw [hci] at hchernoff
    linarith
  exact ⟨hp_lt, tendsto_normalLocRB_atTop hn hσ μ₀ (sampleMean x),
    tendsto_normalLocStrength_sampleMean_atTop hn hσ μ₀ x⟩

end JeffreysLindleyParadox

/-! ### 2. Biases for Hypothesis Assessment (`H`) and Estimation (`E`), Bayesian Confidence,
    Frequentist Coverage Lower Bound, and Fubini Duality -/

section BiasesAndConfidence

section HypothesisBiases

variable {ΨSpace 𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Prior **bias against** `H₀ : ψ = ψ₀` under sampling family `M` and relative belief ratio
`RB`: `M(RB(ψ₀ | X) ≤ 1 | ψ₀)`. -/
def biasAgainstH (M : ΨSpace → Measure 𝒳) (RB : ΨSpace → 𝒳 → ℝ) (ψ₀ : ΨSpace) : ℝ :=
  (M ψ₀).real {x | RB ψ₀ x ≤ 1}

/-- Definitional unfolding of `Papers.arxiv_2406_05843.biasAgainstH`. -/
theorem biasAgainstH_def (M : ΨSpace → Measure 𝒳) (RB : ΨSpace → 𝒳 → ℝ) (ψ₀ : ΨSpace) :
    biasAgainstH M RB ψ₀ = (M ψ₀).real {x | RB ψ₀ x ≤ 1} :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2406_05843.biasAgainstH`. -/
@[simp, grind =]
theorem biasAgainstH_apply (M : ΨSpace → Measure 𝒳) (RB : ΨSpace → 𝒳 → ℝ) (ψ₀ : ΨSpace) :
    biasAgainstH M RB ψ₀ = (M ψ₀).real {x | RB ψ₀ x ≤ 1} :=
  rfl

/-- Every `biasAgainstH` is nonnegative. -/
theorem biasAgainstH_nonneg (M : ΨSpace → Measure 𝒳) (RB : ΨSpace → 𝒳 → ℝ) (ψ₀ : ΨSpace) :
    0 ≤ biasAgainstH M RB ψ₀ :=
  measureReal_nonneg

/-- Under a probability sampling measure `M ψ₀`, `biasAgainstH M RB ψ₀ ≤ 1`. -/
theorem biasAgainstH_le_one (M : ΨSpace → Measure 𝒳) (RB : ΨSpace → 𝒳 → ℝ) (ψ₀ : ΨSpace)
    [IsProbabilityMeasure (M ψ₀)] :
    biasAgainstH M RB ψ₀ ≤ 1 :=
  measureReal_le_one

/-- Under a probability sampling measure `M ψ₀`, `biasAgainstH M RB ψ₀ ∈ [0, 1]`. -/
theorem biasAgainstH_mem_Icc (M : ΨSpace → Measure 𝒳) (RB : ΨSpace → 𝒳 → ℝ) (ψ₀ : ΨSpace)
    [IsProbabilityMeasure (M ψ₀)] :
    biasAgainstH M RB ψ₀ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨biasAgainstH_nonneg M RB ψ₀, biasAgainstH_le_one M RB ψ₀⟩

/-- `biasAgainstH M RB ψ₀` equals the non-coverage probability of the plausible region
`1 - (M ψ₀).real {x | ψ₀ ∈ plausibleRegion (fun ψ ↦ RB ψ x)}`. -/
theorem biasAgainstH_eq_one_sub_plausible_coverage (M : ΨSpace → Measure 𝒳)
    (RB : ΨSpace → 𝒳 → ℝ) (ψ₀ : ΨSpace) [IsProbabilityMeasure (M ψ₀)]
    (hmeas : MeasurableSet {x | RB ψ₀ x ≤ 1}) :
    biasAgainstH M RB ψ₀ = 1 - (M ψ₀).real {x | ψ₀ ∈ plausibleRegion (fun ψ ↦ RB ψ x)} := by
  have hcompl : {x | ψ₀ ∈ plausibleRegion (fun ψ ↦ RB ψ x)} = {x | RB ψ₀ x ≤ 1}ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_plausibleRegion_iff, Set.mem_compl_iff, not_le]
  rw [biasAgainstH_apply, hcompl, probReal_compl_eq_one_sub hmeas]
  ring

/-- Prior **bias in favor of** `H₀ : ψ = ψ₀` at meaningful deviation `δ` under distance `d`:
`sup_{ψ : δ ≤ d ψ ψ₀} M(RB(ψ₀ | X) ≥ 1 | ψ)`. -/
def biasInFavorH (M : ΨSpace → Measure 𝒳) (RB : ΨSpace → 𝒳 → ℝ)
    (d : ΨSpace → ΨSpace → ℝ) (δ : ℝ) (ψ₀ : ΨSpace) : ℝ :=
  sSup ((fun ψ ↦ (M ψ).real {x | 1 ≤ RB ψ₀ x}) '' {ψ | δ ≤ d ψ ψ₀})

/-- Definitional unfolding of `Papers.arxiv_2406_05843.biasInFavorH`. -/
theorem biasInFavorH_def (M : ΨSpace → Measure 𝒳) (RB : ΨSpace → 𝒳 → ℝ)
    (d : ΨSpace → ΨSpace → ℝ) (δ : ℝ) (ψ₀ : ΨSpace) :
    biasInFavorH M RB d δ ψ₀ =
      sSup ((fun ψ ↦ (M ψ).real {x | 1 ≤ RB ψ₀ x}) '' {ψ | δ ≤ d ψ ψ₀}) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2406_05843.biasInFavorH`. -/
@[simp, grind =]
theorem biasInFavorH_apply (M : ΨSpace → Measure 𝒳) (RB : ΨSpace → 𝒳 → ℝ)
    (d : ΨSpace → ΨSpace → ℝ) (δ : ℝ) (ψ₀ : ΨSpace) :
    biasInFavorH M RB d δ ψ₀ =
      sSup ((fun ψ ↦ (M ψ).real {x | 1 ≤ RB ψ₀ x}) '' {ψ | δ ≤ d ψ ψ₀}) :=
  rfl

/-- Every `biasInFavorH` is nonnegative. -/
theorem biasInFavorH_nonneg (M : ΨSpace → Measure 𝒳) (RB : ΨSpace → 𝒳 → ℝ)
    (d : ΨSpace → ΨSpace → ℝ) (δ : ℝ) (ψ₀ : ΨSpace) :
    0 ≤ biasInFavorH M RB d δ ψ₀ :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ measureReal_nonneg

/-- For a family of probability measures, the supremum image defining `biasInFavorH` is bounded
above by `1`. -/
theorem bddAbove_biasInFavorH_image (M : ΨSpace → Measure 𝒳) [∀ ψ, IsProbabilityMeasure (M ψ)]
    (RB : ΨSpace → 𝒳 → ℝ) (d : ΨSpace → ΨSpace → ℝ) (δ : ℝ) (ψ₀ : ΨSpace) :
    BddAbove ((fun ψ ↦ (M ψ).real {x | 1 ≤ RB ψ₀ x}) '' {ψ | δ ≤ d ψ ψ₀}) :=
  ⟨1, fun _ ⟨_, _, hr⟩ ↦ hr ▸ measureReal_le_one⟩

/-- For a family of probability measures, `biasInFavorH M RB d δ ψ₀ ≤ 1`. -/
theorem biasInFavorH_le_one (M : ΨSpace → Measure 𝒳) [∀ ψ, IsProbabilityMeasure (M ψ)]
    (RB : ΨSpace → 𝒳 → ℝ) (d : ΨSpace → ΨSpace → ℝ) (δ : ℝ) (ψ₀ : ΨSpace) :
    biasInFavorH M RB d δ ψ₀ ≤ 1 :=
  Real.sSup_le (fun _ ⟨_, _, hr⟩ ↦ hr ▸ measureReal_le_one) zero_le_one

/-- For a family of probability measures, `biasInFavorH M RB d δ ψ₀ ∈ [0, 1]`. -/
theorem biasInFavorH_mem_Icc (M : ΨSpace → Measure 𝒳) [∀ ψ, IsProbabilityMeasure (M ψ)]
    (RB : ΨSpace → 𝒳 → ℝ) (d : ΨSpace → ΨSpace → ℝ) (δ : ℝ) (ψ₀ : ΨSpace) :
    biasInFavorH M RB d δ ψ₀ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨biasInFavorH_nonneg M RB d δ ψ₀, biasInFavorH_le_one M RB d δ ψ₀⟩

/-- Any alternative parameter `ψ` satisfying `δ ≤ d ψ ψ₀` lower-bounds `biasInFavorH`. -/
theorem le_biasInFavorH_of_le (M : ΨSpace → Measure 𝒳) [∀ ψ, IsProbabilityMeasure (M ψ)]
    (RB : ΨSpace → 𝒳 → ℝ) (d : ΨSpace → ΨSpace → ℝ) {δ : ℝ} {ψ ψ₀ : ΨSpace}
    (hδ : δ ≤ d ψ ψ₀) :
    (M ψ).real {x | 1 ≤ RB ψ₀ x} ≤ biasInFavorH M RB d δ ψ₀ :=
  le_csSup (bddAbove_biasInFavorH_image M RB d δ ψ₀) ⟨ψ, hδ, rfl⟩

/-- Uniform upper bound on `biasInFavorH` from a pointwise bound `c ≥ 0` over `{ψ | δ ≤ d ψ ψ₀}`. -/
theorem biasInFavorH_le_of_forall (M : ΨSpace → Measure 𝒳) (RB : ΨSpace → 𝒳 → ℝ)
    (d : ΨSpace → ΨSpace → ℝ) (δ : ℝ) (ψ₀ : ΨSpace) {c : ℝ} (hc : 0 ≤ c)
    (hle : ∀ ψ, δ ≤ d ψ ψ₀ → (M ψ).real {x | 1 ≤ RB ψ₀ x} ≤ c) :
    biasInFavorH M RB d δ ψ₀ ≤ c :=
  Real.sSup_le (fun _ ⟨ψ, hψ, hr⟩ ↦ hr ▸ hle ψ hψ) hc

/-- Expression of `biasInFavorH` in terms of non-membership in `implausibleRegion`. -/
theorem biasInFavorH_eq_implausible (M : ΨSpace → Measure 𝒳) (RB : ΨSpace → 𝒳 → ℝ)
    (d : ΨSpace → ΨSpace → ℝ) (δ : ℝ) (ψ₀ : ΨSpace) :
    biasInFavorH M RB d δ ψ₀ =
      sSup ((fun ψ' ↦ (M ψ').real {x | ψ₀ ∉ implausibleRegion (fun ψ ↦ RB ψ x)}) ''
        {ψ' | δ ≤ d ψ' ψ₀}) := by
  have hset (x : 𝒳) : 1 ≤ RB ψ₀ x ↔ ψ₀ ∉ implausibleRegion (fun ψ ↦ RB ψ x) := by
    simp only [mem_implausibleRegion_iff, not_lt]
  simp_rw [biasInFavorH_apply, hset]

/-- **Unconditional frequentist coverage lower bound for `plausibleRegion`**: for every `ψ`,
`1 - (⨆ ψ', biasAgainstH M RB ψ') ≤ (M ψ).real {x | ψ ∈ plausibleRegion (fun ψ' ↦ RB ψ' x)}`. -/
theorem one_sub_iSup_biasAgainstH_le_plausible_coverage (M : ΨSpace → Measure 𝒳)
    [∀ ψ, IsProbabilityMeasure (M ψ)] (RB : ΨSpace → 𝒳 → ℝ) (ψ : ΨSpace)
    (hmeas : MeasurableSet {x | RB ψ x ≤ 1}) :
    1 - (⨆ ψ', biasAgainstH M RB ψ') ≤
      (M ψ).real {x | ψ ∈ plausibleRegion (fun ψ' ↦ RB ψ' x)} := by
  have hbdd : BddAbove (Set.range (biasAgainstH M RB)) :=
    ⟨1, fun _ ⟨ψ', hψ'⟩ ↦ hψ' ▸ biasAgainstH_le_one M RB ψ'⟩
  have hle : biasAgainstH M RB ψ ≤ ⨆ ψ', biasAgainstH M RB ψ' := le_ciSup hbdd ψ
  rw [biasAgainstH_eq_one_sub_plausible_coverage M RB ψ hmeas] at hle
  linarith

/-- **Attained-supremum frequentist coverage lower bound for `plausibleRegion`**: if `ψ_star`
maximizes `biasAgainstH M RB` globally, then for every `ψ`,
`1 - (M ψ_star).real {x | RB ψ_star x ≤ 1} ≤ (M ψ).real {x | ψ ∈ plausibleRegion ...}`. -/
theorem one_sub_biasAgainstH_le_plausible_coverage_of_isMaxOn (M : ΨSpace → Measure 𝒳)
    (RB : ΨSpace → 𝒳 → ℝ) {ψ ψ_star : ΨSpace} [IsProbabilityMeasure (M ψ)]
    (hmax : IsMaxOn (biasAgainstH M RB) Set.univ ψ_star)
    (hmeas : MeasurableSet {x | RB ψ x ≤ 1}) :
    1 - (M ψ_star).real {x | RB ψ_star x ≤ 1} ≤
      (M ψ).real {x | ψ ∈ plausibleRegion (fun ψ' ↦ RB ψ' x)} := by
  have hle : biasAgainstH M RB ψ ≤ biasAgainstH M RB ψ_star := hmax (Set.mem_univ ψ)
  rw [biasAgainstH_eq_one_sub_plausible_coverage M RB ψ hmeas, biasAgainstH_apply] at hle
  linarith

end HypothesisBiases

section EstimationBiasesAndFubini

variable {ΨSpace 𝒳 : Type*} [MeasurableSpace ΨSpace] [MeasurableSpace 𝒳]

/-- Prior **bias against** for estimation (**E**): prior expectation of `biasAgainstH`. -/
def biasAgainstE (μΨ : Measure ΨSpace) (M : ΨSpace → Measure 𝒳)
    (RB : ΨSpace → 𝒳 → ℝ) : ℝ :=
  ∫ ψ, biasAgainstH M RB ψ ∂μΨ

/-- Definitional unfolding of `Papers.arxiv_2406_05843.biasAgainstE`. -/
theorem biasAgainstE_def (μΨ : Measure ΨSpace) (M : ΨSpace → Measure 𝒳)
    (RB : ΨSpace → 𝒳 → ℝ) :
    biasAgainstE μΨ M RB = ∫ ψ, biasAgainstH M RB ψ ∂μΨ :=
  rfl

/-- Every `biasAgainstE` is nonnegative. -/
theorem biasAgainstE_nonneg (μΨ : Measure ΨSpace) (M : ΨSpace → Measure 𝒳)
    (RB : ΨSpace → 𝒳 → ℝ) :
    0 ≤ biasAgainstE μΨ M RB :=
  integral_nonneg fun ψ ↦ biasAgainstH_nonneg M RB ψ

/-- Under probability measures `μΨ` and `M ψ`, `biasAgainstE μΨ M RB ≤ 1`. -/
theorem biasAgainstE_le_one (μΨ : Measure ΨSpace) [IsProbabilityMeasure μΨ]
    (M : ΨSpace → Measure 𝒳) [∀ ψ, IsProbabilityMeasure (M ψ)] (RB : ΨSpace → 𝒳 → ℝ) :
    biasAgainstE μΨ M RB ≤ 1 := by
  rw [biasAgainstE_def]
  by_cases hint : Integrable (biasAgainstH M RB) μΨ
  · calc
      ∫ ψ, biasAgainstH M RB ψ ∂μΨ ≤ ∫ _ψ, (1 : ℝ) ∂μΨ :=
        integral_mono hint (integrable_const 1) fun ψ ↦ biasAgainstH_le_one M RB ψ
      _ = 1 := by simp
  · rw [integral_undef hint]; exact zero_le_one

/-- Under probability measures `μΨ` and `M ψ`, `biasAgainstE μΨ M RB ∈ [0, 1]`. -/
theorem biasAgainstE_mem_Icc (μΨ : Measure ΨSpace) [IsProbabilityMeasure μΨ]
    (M : ΨSpace → Measure 𝒳) [∀ ψ, IsProbabilityMeasure (M ψ)] (RB : ΨSpace → 𝒳 → ℝ) :
    biasAgainstE μΨ M RB ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨biasAgainstE_nonneg μΨ M RB, biasAgainstE_le_one μΨ M RB⟩

/-- Expression of `biasAgainstE` as the prior expectation of non-coverage of `plausibleRegion`. -/
theorem biasAgainstE_eq_avg_not_mem_plausible (μΨ : Measure ΨSpace) (M : ΨSpace → Measure 𝒳)
    (RB : ΨSpace → 𝒳 → ℝ) :
    biasAgainstE μΨ M RB =
      ∫ ψ, (M ψ).real {x | ψ ∉ plausibleRegion (fun ψ' ↦ RB ψ' x)} ∂μΨ := by
  have hset (ψ : ΨSpace) (x : 𝒳) :
      RB ψ x ≤ 1 ↔ ψ ∉ plausibleRegion (fun ψ' ↦ RB ψ' x) := by
    simp only [mem_plausibleRegion_iff, not_lt]
  simp_rw [biasAgainstE_def, biasAgainstH_apply, hset]

/-- Prior **bias in favor** for estimation (**E**): prior expectation of `biasInFavorH`. -/
def biasInFavorE (μΨ : Measure ΨSpace) (M : ΨSpace → Measure 𝒳)
    (RB : ΨSpace → 𝒳 → ℝ) (d : ΨSpace → ΨSpace → ℝ) (δ : ℝ) : ℝ :=
  ∫ ψ, biasInFavorH M RB d δ ψ ∂μΨ

/-- Definitional unfolding of `Papers.arxiv_2406_05843.biasInFavorE`. -/
theorem biasInFavorE_def (μΨ : Measure ΨSpace) (M : ΨSpace → Measure 𝒳)
    (RB : ΨSpace → 𝒳 → ℝ) (d : ΨSpace → ΨSpace → ℝ) (δ : ℝ) :
    biasInFavorE μΨ M RB d δ = ∫ ψ, biasInFavorH M RB d δ ψ ∂μΨ :=
  rfl

/-- Every `biasInFavorE` is nonnegative. -/
theorem biasInFavorE_nonneg (μΨ : Measure ΨSpace) (M : ΨSpace → Measure 𝒳)
    (RB : ΨSpace → 𝒳 → ℝ) (d : ΨSpace → ΨSpace → ℝ) (δ : ℝ) :
    0 ≤ biasInFavorE μΨ M RB d δ :=
  integral_nonneg fun ψ ↦ biasInFavorH_nonneg M RB d δ ψ

/-- Under probability measures `μΨ` and `M ψ`, `biasInFavorE μΨ M RB d δ ≤ 1`. -/
theorem biasInFavorE_le_one (μΨ : Measure ΨSpace) [IsProbabilityMeasure μΨ]
    (M : ΨSpace → Measure 𝒳) [∀ ψ, IsProbabilityMeasure (M ψ)]
    (RB : ΨSpace → 𝒳 → ℝ) (d : ΨSpace → ΨSpace → ℝ) (δ : ℝ) :
    biasInFavorE μΨ M RB d δ ≤ 1 := by
  rw [biasInFavorE_def]
  by_cases hint : Integrable (biasInFavorH M RB d δ) μΨ
  · calc
      ∫ ψ, biasInFavorH M RB d δ ψ ∂μΨ ≤ ∫ _ψ, (1 : ℝ) ∂μΨ :=
        integral_mono hint (integrable_const 1) fun ψ ↦ biasInFavorH_le_one M RB d δ ψ
      _ = 1 := by simp
  · rw [integral_undef hint]; exact zero_le_one

/-- Under probability measures `μΨ` and `M ψ`, `biasInFavorE μΨ M RB d δ ∈ [0, 1]`. -/
theorem biasInFavorE_mem_Icc (μΨ : Measure ΨSpace) [IsProbabilityMeasure μΨ]
    (M : ΨSpace → Measure 𝒳) [∀ ψ, IsProbabilityMeasure (M ψ)]
    (RB : ΨSpace → 𝒳 → ℝ) (d : ΨSpace → ΨSpace → ℝ) (δ : ℝ) :
    biasInFavorE μΨ M RB d δ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨biasInFavorE_nonneg μΨ M RB d δ, biasInFavorE_le_one μΨ M RB d δ⟩

/-- Expression of `biasInFavorE` in terms of non-membership in `implausibleRegion`. -/
theorem biasInFavorE_eq_implausible (μΨ : Measure ΨSpace) (M : ΨSpace → Measure 𝒳)
    (RB : ΨSpace → 𝒳 → ℝ) (d : ΨSpace → ΨSpace → ℝ) (δ : ℝ) :
    biasInFavorE μΨ M RB d δ =
      ∫ ψ, sSup ((fun ψ' ↦ (M ψ').real {x | ψ ∉ implausibleRegion (fun ψ'' ↦ RB ψ'' x)}) ''
        {ψ' | δ ≤ d ψ' ψ}) ∂μΨ := by
  simp_rw [biasInFavorE_def, biasInFavorH_eq_implausible]

/-- **Bayesian confidence** (prior coverage probability) of the plausible region:
`1 - biasAgainstE μΨ M RB`. -/
def bayesianConfidence (μΨ : Measure ΨSpace) (M : ΨSpace → Measure 𝒳)
    (RB : ΨSpace → 𝒳 → ℝ) : ℝ :=
  1 - biasAgainstE μΨ M RB

/-- Definitional unfolding of `Papers.arxiv_2406_05843.bayesianConfidence`. -/
theorem bayesianConfidence_def (μΨ : Measure ΨSpace) (M : ΨSpace → Measure 𝒳)
    (RB : ΨSpace → 𝒳 → ℝ) :
    bayesianConfidence μΨ M RB = 1 - biasAgainstE μΨ M RB :=
  rfl

/-- Under probability measures `μΨ` and `M ψ`, `bayesianConfidence μΨ M RB ∈ [0, 1]`. -/
theorem bayesianConfidence_mem_Icc (μΨ : Measure ΨSpace) [IsProbabilityMeasure μΨ]
    (M : ΨSpace → Measure 𝒳) [∀ ψ, IsProbabilityMeasure (M ψ)] (RB : ΨSpace → 𝒳 → ℝ) :
    bayesianConfidence μΨ M RB ∈ Set.Icc (0 : ℝ) 1 := by
  have hmem := biasAgainstE_mem_Icc μΨ M RB
  rw [bayesianConfidence_def]
  exact ⟨sub_nonneg.mpr hmem.2, sub_le_self 1 hmem.1⟩

/-- **Bayesian confidence equals average frequentist confidence**: for a prior probability measure
`μΨ`, probability sampling family `M`, and integrable frequentist coverage function,
`bayesianConfidence μΨ M RB` equals `∫ ψ, (M ψ).real {x | ψ ∈ plausibleRegion ...} ∂μΨ`. -/
theorem bayesianConfidence_eq_avg_frequentist (μΨ : Measure ΨSpace) [IsProbabilityMeasure μΨ]
    (M : ΨSpace → Measure 𝒳) [∀ ψ, IsProbabilityMeasure (M ψ)] (RB : ΨSpace → 𝒳 → ℝ)
    (hmeas : ∀ ψ, MeasurableSet {x | RB ψ x ≤ 1})
    (hcov_int : Integrable (fun ψ ↦ (M ψ).real {x | ψ ∈ plausibleRegion (fun ψ' ↦ RB ψ' x)})
      μΨ) :
    bayesianConfidence μΨ M RB =
      ∫ ψ, (M ψ).real {x | ψ ∈ plausibleRegion (fun ψ' ↦ RB ψ' x)} ∂μΨ := by
  have hbias : (fun ψ ↦ biasAgainstH M RB ψ) =
      fun ψ ↦ 1 - (M ψ).real {x | ψ ∈ plausibleRegion (fun ψ' ↦ RB ψ' x)} :=
    funext fun ψ ↦ biasAgainstH_eq_one_sub_plausible_coverage M RB ψ (hmeas ψ)
  rw [bayesianConfidence_def, biasAgainstE_def, hbias,
    integral_sub (integrable_const 1) hcov_int, integral_const, smul_eq_mul, probReal_univ,
    one_mul]
  ring

private lemma integrable_kernel_measureReal {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsFiniteMeasure μ] (κ : Kernel α β) [IsFiniteKernel κ]
    {E : Set (α × β)} (hE : MeasurableSet E) :
    Integrable (fun a ↦ (κ a).real (Prod.mk a ⁻¹' E)) μ := by
  refine Integrable.mono' (integrable_const κ.bound.toReal)
    (Kernel.measurable_kernel_prodMk_left hE).ennreal_toReal.aestronglyMeasurable
    (ae_of_all μ fun a ↦ ?_)
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact ENNReal.toReal_mono (Kernel.bound_ne_top κ) (Kernel.measure_le_bound κ a _)

private lemma integral_compProd_measureReal {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsFiniteMeasure μ] (κ : Kernel α β) [IsFiniteKernel κ]
    {E : Set (α × β)} (hE : MeasurableSet E) :
    ∫ a, (κ a).real (Prod.mk a ⁻¹' E) ∂μ = (μ ⊗ₘ κ).real E := by
  have hint := integrable_kernel_measureReal μ κ hE
  have hofReal : ENNReal.ofReal (∫ a, (κ a).real (Prod.mk a ⁻¹' E) ∂μ) = (μ ⊗ₘ κ) E := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ measureReal_nonneg),
      Measure.compProd_apply hE]
    refine lintegral_congr_ae (ae_of_all _ fun a ↦ ?_)
    dsimp only
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (κ a) _)]
  rw [measureReal_def, ← hofReal,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]

/-- **Fubini equivalence for a disintegrated joint law**: whenever
`m ⊗ₘ post = (μΨ ⊗ₘ κ).map Prod.swap`, the prior average of `(κ ψ).real {x | (ψ, x) ∈ E}`
equals the joint probability `(μΨ ⊗ₘ κ).real E` and equals the marginal-data average of
`(post x).real {ψ | (ψ, x) ∈ E}`. -/
theorem integral_compProd_measureReal_eq_swap (μΨ : Measure ΨSpace) [IsFiniteMeasure μΨ]
    (κ : Kernel ΨSpace 𝒳) [IsFiniteKernel κ] (m : Measure 𝒳) [IsFiniteMeasure m]
    (post : Kernel 𝒳 ΨSpace) [IsFiniteKernel post]
    (hswap : m ⊗ₘ post = (μΨ ⊗ₘ κ).map Prod.swap)
    {E : Set (ΨSpace × 𝒳)} (hE : MeasurableSet E) :
    ∫ ψ, (κ ψ).real {x | (ψ, x) ∈ E} ∂μΨ = (μΨ ⊗ₘ κ).real E ∧
      (μΨ ⊗ₘ κ).real E = ∫ x, (post x).real {ψ | (ψ, x) ∈ E} ∂m := by
  have h1 : ∫ ψ, (κ ψ).real {x | (ψ, x) ∈ E} ∂μΨ = (μΨ ⊗ₘ κ).real E :=
    integral_compProd_measureReal μΨ κ hE
  have h2 : ∫ x, (post x).real {ψ | (ψ, x) ∈ E} ∂m = (m ⊗ₘ post).real (Prod.swap ⁻¹' E) := by
    simpa [Set.preimage] using integral_compProd_measureReal m post (measurable_swap hE)
  have h3 : (m ⊗ₘ post).real (Prod.swap ⁻¹' E) = (μΨ ⊗ₘ κ).real E := by
    rw [hswap, map_measureReal_apply measurable_swap (measurable_swap hE)]
    rfl
  exact ⟨h1, (h2.trans h3).symm⟩

/-- **Bayesian confidence equals average frequentist confidence and average posterior content**
(Fubini duality for `plausibleRegion`): under a prior `μΨ`, sampling Markov kernel `κ`, data
marginal `m`, and posterior Markov kernel `post` satisfying `m ⊗ₘ post = (μΨ ⊗ₘ κ).map Prod.swap`,
`bayesianConfidence μΨ κ RB` equals both the prior average frequentist coverage and the
marginal-data average posterior probability of `plausibleRegion`. -/
theorem bayesianConfidence_eq_avg_posterior_content (μΨ : Measure ΨSpace)
    [IsProbabilityMeasure μΨ] (κ : Kernel ΨSpace 𝒳) [IsMarkovKernel κ]
    (m : Measure 𝒳) [IsProbabilityMeasure m] (post : Kernel 𝒳 ΨSpace) [IsMarkovKernel post]
    (hswap : m ⊗ₘ post = (μΨ ⊗ₘ κ).map Prod.swap) (RB : ΨSpace → 𝒳 → ℝ)
    (hRB : Measurable (Function.uncurry RB)) :
    bayesianConfidence μΨ κ RB =
        ∫ ψ, (κ ψ).real {x | ψ ∈ plausibleRegion (fun ψ' ↦ RB ψ' x)} ∂μΨ ∧
      bayesianConfidence μΨ κ RB =
        ∫ x, (post x).real (plausibleRegion (fun ψ ↦ RB ψ x)) ∂m := by
  let E : Set (ΨSpace × 𝒳) := {p | 1 < RB p.1 p.2}
  have hE : MeasurableSet E := measurableSet_lt measurable_const hRB
  have hmeas : ∀ ψ, MeasurableSet {x | RB ψ x ≤ 1} := fun ψ ↦
    measurableSet_le (hRB.comp measurable_prodMk_left) measurable_const
  have havg := bayesianConfidence_eq_avg_frequentist μΨ (fun ψ ↦ κ ψ) RB hmeas
    (integrable_kernel_measureReal μΨ κ hE)
  obtain ⟨hfub1, hfub2⟩ := integral_compProd_measureReal_eq_swap μΨ κ m post hswap hE
  have hpost_eq : ∫ x, (post x).real {ψ | (ψ, x) ∈ E} ∂m =
      ∫ x, (post x).real (plausibleRegion (fun ψ ↦ RB ψ x)) ∂m := rfl
  exact ⟨havg, havg.trans (hfub1.trans (hfub2.trans hpost_eq))⟩

/-- Canonical `ProbabilityTheory.posterior` (`κ†μΨ`) specialization of
`bayesianConfidence_eq_avg_posterior_content` on a nonempty standard Borel parameter space. -/
theorem bayesianConfidence_eq_avg_posterior_content_posterior [StandardBorelSpace ΨSpace]
    [Nonempty ΨSpace] (μΨ : Measure ΨSpace) [IsProbabilityMeasure μΨ]
    (κ : Kernel ΨSpace 𝒳) [IsMarkovKernel κ] (RB : ΨSpace → 𝒳 → ℝ)
    (hRB : Measurable (Function.uncurry RB)) :
    bayesianConfidence μΨ κ RB =
        ∫ ψ, (κ ψ).real {x | ψ ∈ plausibleRegion (fun ψ' ↦ RB ψ' x)} ∂μΨ ∧
      bayesianConfidence μΨ κ RB =
        ∫ x, ((κ†μΨ) x).real (plausibleRegion (fun ψ ↦ RB ψ x)) ∂(κ ∘ₘ μΨ) :=
  bayesianConfidence_eq_avg_posterior_content μΨ κ (κ ∘ₘ μΨ) (κ†μΨ)
    (compProd_posterior_eq_map_swap) RB hRB

/-- **Bayesian confidence equals average frequentist confidence in the original model**: when the
prior `prior` on `Θ` disintegrates along `Ψ : Θ → ΨSpace` via `condPrior : Kernel ΨSpace Θ`,
and `M := P ∘ₖ condPrior` is obtained by integrating out the nuisance parameters from the original
sampling model `P : Kernel Θ 𝒳`, `bayesianConfidence (prior.map Ψ) M RB` equals the `prior`-average
frequentist coverage of `plausibleRegion`. -/
theorem bayesianConfidence_eq_avg_frequentist_comp {Θ : Type*} [MeasurableSpace Θ]
    (prior : Measure Θ) [IsProbabilityMeasure prior] {Ψ : Θ → ΨSpace} (hΨ : Measurable Ψ)
    (condPrior : Kernel ΨSpace Θ) [IsMarkovKernel condPrior]
    (P : Kernel Θ 𝒳) [IsMarkovKernel P]
    (hfiber : ∀ᵐ ψ ∂(prior.map Ψ), ∀ᵐ θ ∂(condPrior ψ), Ψ θ = ψ)
    (hdisint : ∀ {g : Θ → ℝ≥0∞}, Measurable g →
      ∫⁻ θ, g θ ∂prior = ∫⁻ ψ, (∫⁻ θ, g θ ∂(condPrior ψ)) ∂(prior.map Ψ))
    (RB : ΨSpace → 𝒳 → ℝ) (hRB : Measurable (Function.uncurry RB)) :
    bayesianConfidence (prior.map Ψ) (P ∘ₖ condPrior) RB =
      ∫ θ, (P θ).real {x | Ψ θ ∈ plausibleRegion (fun ψ ↦ RB ψ x)} ∂prior := by
  let μΨ : Measure ΨSpace := prior.map Ψ
  let M : Kernel ΨSpace 𝒳 := P ∘ₖ condPrior
  let E : Set (ΨSpace × 𝒳) := {p | 1 < RB p.1 p.2}
  have hE : MeasurableSet E := measurableSet_lt measurable_const hRB
  have hmeas_M : ∀ ψ, MeasurableSet {x | RB ψ x ≤ 1} := fun ψ ↦
    measurableSet_le (hRB.comp measurable_prodMk_left) measurable_const
  have hcov_int_M := integrable_kernel_measureReal μΨ M hE
  have havg_M := bayesianConfidence_eq_avg_frequentist μΨ (fun ψ ↦ M ψ) RB hmeas_M hcov_int_M
  let E_Θ : Set (Θ × 𝒳) := {p | 1 < RB (Ψ p.1) p.2}
  have hE_Θ : MeasurableSet E_Θ :=
    measurableSet_lt measurable_const (hRB.comp (hΨ.prodMap measurable_id))
  have hcov_int_P := integrable_kernel_measureReal prior P hE_Θ
  have hlint_M : ∫⁻ ψ, M ψ (Prod.mk ψ ⁻¹' E) ∂μΨ =
      ∫⁻ θ, P θ (Prod.mk (Ψ θ) ⁻¹' E) ∂prior := by
    have hcomp_eq : ∀ ψ, M ψ (Prod.mk ψ ⁻¹' E) =
        ∫⁻ θ, P θ (Prod.mk ψ ⁻¹' E) ∂(condPrior ψ) := fun ψ ↦
      Kernel.comp_apply' P condPrior ψ (measurable_prodMk_left hE)
    simp_rw [hcomp_eq]
    have hg_eq : (fun θ ↦ P θ (Prod.mk (Ψ θ) ⁻¹' E)) =
        fun θ ↦ P θ (Prod.mk θ ⁻¹' E_Θ) := rfl
    rw [hg_eq, hdisint (Kernel.measurable_kernel_prodMk_left hE_Θ)]
    refine lintegral_congr_ae ?_
    filter_upwards [hfiber] with ψ hψ
    refine lintegral_congr_ae ?_
    filter_upwards [hψ] with θ hθ
    rw [← hθ]
    rfl
  have hcov_M_eq : (fun ψ ↦ (M ψ).real {x | ψ ∈ plausibleRegion (fun ψ' ↦ RB ψ' x)}) =
      fun ψ ↦ (M ψ).real (Prod.mk ψ ⁻¹' E) := rfl
  have hcov_P_eq : (fun θ ↦ (P θ).real {x | Ψ θ ∈ plausibleRegion (fun ψ ↦ RB ψ x)}) =
      fun θ ↦ (P θ).real (Prod.mk θ ⁻¹' E_Θ) := rfl
  have hofReal_M :
      ENNReal.ofReal (∫ ψ, (M ψ).real {x | ψ ∈ plausibleRegion (fun ψ' ↦ RB ψ' x)} ∂μΨ) =
        ENNReal.ofReal (∫ θ, (P θ).real {x | Ψ θ ∈ plausibleRegion (fun ψ ↦ RB ψ x)} ∂prior) := by
    rw [hcov_M_eq, hcov_P_eq,
      ofReal_integral_eq_lintegral_ofReal hcov_int_M (ae_of_all _ fun _ ↦ measureReal_nonneg),
      ofReal_integral_eq_lintegral_ofReal hcov_int_P (ae_of_all _ fun _ ↦ measureReal_nonneg)]
    have hL : ∫⁻ ψ, ENNReal.ofReal ((M ψ).real (Prod.mk ψ ⁻¹' E)) ∂μΨ =
        ∫⁻ ψ, M ψ (Prod.mk ψ ⁻¹' E) ∂μΨ :=
      lintegral_congr_ae (ae_of_all _ fun ψ ↦ by
        dsimp only
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (M ψ) _)])
    have hR : ∫⁻ θ, ENNReal.ofReal ((P θ).real (Prod.mk θ ⁻¹' E_Θ)) ∂prior =
        ∫⁻ θ, P θ (Prod.mk (Ψ θ) ⁻¹' E) ∂prior :=
      lintegral_congr_ae (ae_of_all _ fun θ ↦ by
        dsimp only
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (P θ) _)]; rfl)
    exact hL.trans (hlint_M.trans hR.symm)
  have hreal_eq := congrArg ENNReal.toReal hofReal_M
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)] at hreal_eq
  exact havg_M.trans hreal_eq

end EstimationBiasesAndFubini

end BiasesAndConfidence

/-! ### 3. Example 9: Normal Location Bias Asymptotics -/

section NormalBiasAsymptotics

/-- Critical threshold radius `c(n, σ₀, τ₀)` in the conjugate location normal model
`xbar ~ N(μ, σ₀^2 / n)`, `μ ~ N(μ₀, τ₀^2)`:
`√((σ₀^2 / n) * (1 + (σ₀^2 / n) / τ₀^2) * log (1 + τ₀^2 / (σ₀^2 / n)))`. -/
def normalBiasCutoff (n : ℕ) (σ₀ τ₀ : ℝ) : ℝ :=
  √((σ₀ ^ 2 / n) * (1 + (σ₀ ^ 2 / n) / τ₀ ^ 2) * Real.log (1 + τ₀ ^ 2 / (σ₀ ^ 2 / n)))

/-- Definitional unfolding of `Papers.arxiv_2406_05843.normalBiasCutoff`. -/
theorem normalBiasCutoff_def (n : ℕ) (σ₀ τ₀ : ℝ) :
    normalBiasCutoff n σ₀ τ₀ =
      √((σ₀ ^ 2 / n) * (1 + (σ₀ ^ 2 / n) / τ₀ ^ 2) * Real.log (1 + τ₀ ^ 2 / (σ₀ ^ 2 / n))) :=
  rfl

/-- Every `normalBiasCutoff` is nonnegative. -/
theorem normalBiasCutoff_nonneg (n : ℕ) (σ₀ τ₀ : ℝ) : 0 ≤ normalBiasCutoff n σ₀ τ₀ :=
  Real.sqrt_nonneg _

/-- Positivity of `normalBiasCutoff` when `0 < n`, `0 < σ₀`, and `0 < τ₀`. -/
theorem normalBiasCutoff_pos {n : ℕ} (hn : 0 < n) {σ₀ τ₀ : ℝ} (hσ : 0 < σ₀) (hτ : 0 < τ₀) :
    0 < normalBiasCutoff n σ₀ τ₀ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_pos : 0 < Real.log (1 + τ₀ ^ 2 / (σ₀ ^ 2 / n)) :=
    Real.log_pos (by linarith [show 0 < τ₀ ^ 2 / (σ₀ ^ 2 / n) by positivity])
  rw [normalBiasCutoff_def]
  positivity

/-- Squared identity for `normalBiasCutoff` when `0 < n`, `0 < σ₀`, and `0 < τ₀`. -/
theorem normalBiasCutoff_sq {n : ℕ} (hn : 0 < n) {σ₀ τ₀ : ℝ} (hσ : 0 < σ₀) (hτ : 0 < τ₀) :
    normalBiasCutoff n σ₀ τ₀ ^ 2 =
      (σ₀ ^ 2 / n) * (1 + (σ₀ ^ 2 / n) / τ₀ ^ 2) * Real.log (1 + τ₀ ^ 2 / (σ₀ ^ 2 / n)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_nn : 0 ≤ Real.log (1 + τ₀ ^ 2 / (σ₀ ^ 2 / n)) :=
    Real.log_nonneg (by linarith [show 0 ≤ τ₀ ^ 2 / (σ₀ ^ 2 / n) by positivity])
  rw [normalBiasCutoff_def]
  exact Real.sq_sqrt (by positivity)

private lemma normalLocRB_null_eq_exp_sub {n : ℕ} (hn : 0 < n) {σ₀ τ₀ : ℝ}
    (hσ : 0 < σ₀) (hτ : 0 < τ₀) (μ₀ xbar : ℝ) :
    normalLocRB n σ₀ μ₀ τ₀ xbar μ₀ =
      rexp ((normalBiasCutoff n σ₀ τ₀ ^ 2 - (xbar - μ₀) ^ 2) /
        (2 * (σ₀ ^ 2 / n) * (1 + (σ₀ ^ 2 / n) / τ₀ ^ 2))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_pos : 0 < 1 + τ₀ ^ 2 / (σ₀ ^ 2 / n) := by positivity
  have hsqrt : √(1 + τ₀ ^ 2 / (σ₀ ^ 2 / n)) =
      rexp ((1 / 2 : ℝ) * Real.log (1 + τ₀ ^ 2 / (σ₀ ^ 2 / n))) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hlog_pos, mul_comm]
  rw [normalLocRB_eq hn hσ hτ, hsqrt, ← Real.exp_add, normalBiasCutoff_sq hn hσ hτ]
  congr 1
  field_simp [hσ.ne', hτ.ne', hn_pos.ne']
  ring

/-- Exact threshold characterization of `normalLocRB n σ₀ μ₀ τ₀ xbar μ₀ ≤ 1` in terms of
`normalBiasCutoff n σ₀ τ₀ ≤ |xbar - μ₀|`. -/
theorem normalLocRB_le_one_iff {n : ℕ} (hn : 0 < n) {σ₀ τ₀ : ℝ} (hσ : 0 < σ₀) (hτ : 0 < τ₀)
    (μ₀ xbar : ℝ) :
    normalLocRB n σ₀ μ₀ τ₀ xbar μ₀ ≤ 1 ↔ normalBiasCutoff n σ₀ τ₀ ≤ |xbar - μ₀| := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden : 0 < 2 * (σ₀ ^ 2 / n) * (1 + (σ₀ ^ 2 / n) / τ₀ ^ 2) := by positivity
  rw [normalLocRB_null_eq_exp_sub hn hσ hτ, Real.exp_le_one_iff, div_le_iff₀ hden, zero_mul,
    sub_nonpos, sq_le_sq, abs_of_nonneg (normalBiasCutoff_nonneg n σ₀ τ₀)]

/-- Exact threshold characterization of `1 ≤ normalLocRB n σ₀ μ₀ τ₀ xbar μ₀` in terms of
`|xbar - μ₀| ≤ normalBiasCutoff n σ₀ τ₀`. -/
theorem one_le_normalLocRB_iff {n : ℕ} (hn : 0 < n) {σ₀ τ₀ : ℝ} (hσ : 0 < σ₀) (hτ : 0 < τ₀)
    (μ₀ xbar : ℝ) :
    1 ≤ normalLocRB n σ₀ μ₀ τ₀ xbar μ₀ ↔ |xbar - μ₀| ≤ normalBiasCutoff n σ₀ τ₀ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden : 0 < 2 * (σ₀ ^ 2 / n) * (1 + (σ₀ ^ 2 / n) / τ₀ ^ 2) := by positivity
  rw [normalLocRB_null_eq_exp_sub hn hσ hτ, Real.one_le_exp_iff, le_div_iff₀ hden, zero_mul,
    sub_nonneg, sq_le_sq, abs_of_nonneg (normalBiasCutoff_nonneg n σ₀ τ₀)]

/-- Closed-form **bias against** `H₀ : μ = μ₀` in the conjugate location normal model:
`biasAgainstH = 2 * (1 - Φ(normalBiasCutoff / √(σ₀^2 / n)))`. -/
theorem normalBiasAgainstH_eq {n : ℕ} (hn : 0 < n) {σ₀ τ₀ : ℝ} (hσ : 0 < σ₀) (hτ : 0 < τ₀)
    (μ₀ : ℝ) :
    biasAgainstH
        (fun μ ↦ gaussianReal μ
          (NNReal.mk (σ₀ ^ 2 / n) (div_nonneg (sq_nonneg σ₀) (Nat.cast_nonneg n))))
        (fun μ xbar ↦ normalLocRB n σ₀ μ₀ τ₀ xbar μ) μ₀ =
      2 * (1 - cdf (gaussianReal 0 1) (normalBiasCutoff n σ₀ τ₀ / √(σ₀ ^ 2 / n))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let v : ℝ≥0 := NNReal.mk (σ₀ ^ 2 / n) (div_nonneg (sq_nonneg σ₀) (Nat.cast_nonneg n))
  have hv : v ≠ 0 := nnreal_mk_ne_zero (by positivity)
  have hv_coe : (v : ℝ) = σ₀ ^ 2 / n := rfl
  let c : ℝ := normalBiasCutoff n σ₀ τ₀
  have hc : 0 ≤ c := normalBiasCutoff_nonneg n σ₀ τ₀
  have hset : {xbar : ℝ | normalLocRB n σ₀ μ₀ τ₀ xbar μ₀ ≤ 1} =
      (Set.Ioo (μ₀ - c) (μ₀ + c))ᶜ := by
    ext xbar
    simp only [Set.mem_ofPred_eq, normalLocRB_le_one_iff hn hσ hτ, Set.mem_compl_iff,
      Set.mem_Ioo, c]
    constructor
    · intro hle ⟨h1, h2⟩
      exact hle.not_gt (abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩)
    · intro hnot
      by_contra hlt
      have h := abs_sub_lt_iff.mp (not_le.mp hlt)
      exact hnot ⟨by linarith [h.2], by linarith [h.1]⟩
  rw [biasAgainstH_apply, hset, probReal_compl_eq_one_sub measurableSet_Ioo,
    measureReal_gaussianReal_eq_cdf_zero_one μ₀ hv (by linarith) Subset.rfl Set.Ioo_subset_Icc_self,
    hv_coe]
  have h1 : (μ₀ + c - μ₀) / √(σ₀ ^ 2 / n) = c / √(σ₀ ^ 2 / n) := by ring
  have h2 : (μ₀ - c - μ₀) / √(σ₀ ^ 2 / n) = -(c / √(σ₀ ^ 2 / n)) := by ring
  rw [h1, h2, cdf_gaussianReal_zero_one_neg]
  ring

private lemma normalLoc_slab_measureReal {n : ℕ} (hn : 0 < n) {σ₀ τ₀ : ℝ}
    (hσ : 0 < σ₀) (hτ : 0 < τ₀) (μ₀ ψ : ℝ) :
    (gaussianReal ψ (NNReal.mk (σ₀ ^ 2 / n) (div_nonneg (sq_nonneg σ₀) (Nat.cast_nonneg n)))).real
        {xbar | 1 ≤ normalLocRB n σ₀ μ₀ τ₀ xbar μ₀} =
      cdf (gaussianReal 0 1)
          ((normalBiasCutoff n σ₀ τ₀ - (ψ - μ₀)) / √(σ₀ ^ 2 / n)) -
        cdf (gaussianReal 0 1)
          ((-normalBiasCutoff n σ₀ τ₀ - (ψ - μ₀)) / √(σ₀ ^ 2 / n)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let v : ℝ≥0 := NNReal.mk (σ₀ ^ 2 / n) (div_nonneg (sq_nonneg σ₀) (Nat.cast_nonneg n))
  have hv : v ≠ 0 := nnreal_mk_ne_zero (by positivity)
  have hv_coe : (v : ℝ) = σ₀ ^ 2 / n := rfl
  let c : ℝ := normalBiasCutoff n σ₀ τ₀
  have hc : 0 ≤ c := normalBiasCutoff_nonneg n σ₀ τ₀
  have hset : {xbar : ℝ | 1 ≤ normalLocRB n σ₀ μ₀ τ₀ xbar μ₀} = Set.Icc (μ₀ - c) (μ₀ + c) := by
    ext xbar
    simp only [Set.mem_ofPred_eq, one_le_normalLocRB_iff hn hσ hτ, Set.mem_Icc, c, abs_sub_le_iff]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hset, measureReal_gaussianReal_eq_cdf_zero_one ψ hv (by linarith)
    Set.Ioo_subset_Icc_self Subset.rfl, hv_coe]
  have h1 : (μ₀ + c - ψ) / √(σ₀ ^ 2 / n) = (c - (ψ - μ₀)) / √(σ₀ ^ 2 / n) := by ring
  have h2 : (μ₀ - c - ψ) / √(σ₀ ^ 2 / n) = (-c - (ψ - μ₀)) / √(σ₀ ^ 2 / n) := by ring
  rw [h1, h2]

/-- Lower bound for **bias in favor** of `H₀ : μ = μ₀` in the conjugate location normal model
with distance `d(μ, μ₀) = |μ - μ₀|` and `0 ≤ δ`. -/
theorem normalBiasInFavorH_ge {n : ℕ} (hn : 0 < n) {σ₀ τ₀ : ℝ} (hσ : 0 < σ₀) (hτ : 0 < τ₀)
    (μ₀ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    cdf (gaussianReal 0 1) ((normalBiasCutoff n σ₀ τ₀ - δ) / √(σ₀ ^ 2 / n)) -
        cdf (gaussianReal 0 1) ((-normalBiasCutoff n σ₀ τ₀ - δ) / √(σ₀ ^ 2 / n)) ≤
      biasInFavorH
        (fun μ ↦ gaussianReal μ
          (NNReal.mk (σ₀ ^ 2 / n) (div_nonneg (sq_nonneg σ₀) (Nat.cast_nonneg n))))
        (fun μ xbar ↦ normalLocRB n σ₀ μ₀ τ₀ xbar μ) (fun a b ↦ |a - b|) δ μ₀ := by
  have hdist : δ ≤ |(μ₀ + δ) - μ₀| := by rw [add_sub_cancel_left, abs_of_nonneg hδ]
  have hle := le_biasInFavorH_of_le
    (fun μ ↦ gaussianReal μ
      (NNReal.mk (σ₀ ^ 2 / n) (div_nonneg (sq_nonneg σ₀) (Nat.cast_nonneg n))))
    (fun μ xbar ↦ normalLocRB n σ₀ μ₀ τ₀ xbar μ) (fun a b ↦ |a - b|) hdist
  rwa [normalLoc_slab_measureReal hn hσ hτ μ₀ (μ₀ + δ), add_sub_cancel_left] at hle

/-- Upper bound `biasInFavorH ≤ Φ((normalBiasCutoff - δ) / √(σ₀^2 / n))` for any `δ : ℝ`. -/
theorem normalBiasInFavorH_le {n : ℕ} (hn : 0 < n) {σ₀ τ₀ : ℝ} (hσ : 0 < σ₀) (hτ : 0 < τ₀)
    (μ₀ δ : ℝ) :
    biasInFavorH
        (fun μ ↦ gaussianReal μ
          (NNReal.mk (σ₀ ^ 2 / n) (div_nonneg (sq_nonneg σ₀) (Nat.cast_nonneg n))))
        (fun μ xbar ↦ normalLocRB n σ₀ μ₀ τ₀ xbar μ) (fun a b ↦ |a - b|) δ μ₀ ≤
      cdf (gaussianReal 0 1) ((normalBiasCutoff n σ₀ τ₀ - δ) / √(σ₀ ^ 2 / n)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs_pos : 0 < √(σ₀ ^ 2 / n) := Real.sqrt_pos.mpr (by positivity)
  let c : ℝ := normalBiasCutoff n σ₀ τ₀
  refine biasInFavorH_le_of_forall _ _ _ _ _ (cdf_nonneg _ _) fun ψ hψ ↦ ?_
  rw [normalLoc_slab_measureReal hn hσ hτ μ₀ ψ]
  rcases le_or_gt 0 (ψ - μ₀) with hnonneg | hneg
  · have ht : δ ≤ ψ - μ₀ := by rwa [abs_of_nonneg hnonneg] at hψ
    have hcdf_mono : cdf (gaussianReal 0 1) ((c - (ψ - μ₀)) / √(σ₀ ^ 2 / n)) ≤
        cdf (gaussianReal 0 1) ((c - δ) / √(σ₀ ^ 2 / n)) :=
      (monotone_cdf (gaussianReal 0 1)) (div_le_div_of_nonneg_right (by linarith) hs_pos.le)
    linarith [cdf_nonneg (gaussianReal 0 1) ((-c - (ψ - μ₀)) / √(σ₀ ^ 2 / n))]
  · have ht : δ ≤ -(ψ - μ₀) := by rwa [abs_of_neg hneg] at hψ
    have hsym : cdf (gaussianReal 0 1) ((c - (ψ - μ₀)) / √(σ₀ ^ 2 / n)) -
          cdf (gaussianReal 0 1) ((-c - (ψ - μ₀)) / √(σ₀ ^ 2 / n)) =
        cdf (gaussianReal 0 1) ((c + (ψ - μ₀)) / √(σ₀ ^ 2 / n)) -
          cdf (gaussianReal 0 1) ((-c + (ψ - μ₀)) / √(σ₀ ^ 2 / n)) := by
      have h1 : (-c - (ψ - μ₀)) / √(σ₀ ^ 2 / n) = -((c + (ψ - μ₀)) / √(σ₀ ^ 2 / n)) := by ring
      have h2 : (c - (ψ - μ₀)) / √(σ₀ ^ 2 / n) = -((-c + (ψ - μ₀)) / √(σ₀ ^ 2 / n)) := by ring
      rw [h1, h2, cdf_gaussianReal_zero_one_neg, cdf_gaussianReal_zero_one_neg]; ring
    have hcdf_mono : cdf (gaussianReal 0 1) ((c + (ψ - μ₀)) / √(σ₀ ^ 2 / n)) ≤
        cdf (gaussianReal 0 1) ((c - δ) / √(σ₀ ^ 2 / n)) :=
      (monotone_cdf (gaussianReal 0 1)) (div_le_div_of_nonneg_right (by linarith) hs_pos.le)
    rw [hsym]
    linarith [cdf_nonneg (gaussianReal 0 1) ((-c + (ψ - μ₀)) / √(σ₀ ^ 2 / n))]

/-- Exact closed form for **bias in favor** of `H₀ : μ = μ₀` in the conjugate location normal
model with distance `d(μ, μ₀) = |μ - μ₀|` and `0 ≤ δ`: the supremum over `|ψ - μ₀| ≥ δ` is
attained at `|ψ - μ₀| = δ`. -/
theorem normalBiasInFavorH_eq {n : ℕ} (hn : 0 < n) {σ₀ τ₀ : ℝ} (hσ : 0 < σ₀) (hτ : 0 < τ₀)
    (μ₀ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    biasInFavorH
        (fun μ ↦ gaussianReal μ
          (NNReal.mk (σ₀ ^ 2 / n) (div_nonneg (sq_nonneg σ₀) (Nat.cast_nonneg n))))
        (fun μ xbar ↦ normalLocRB n σ₀ μ₀ τ₀ xbar μ) (fun a b ↦ |a - b|) δ μ₀ =
      cdf (gaussianReal 0 1) ((normalBiasCutoff n σ₀ τ₀ - δ) / √(σ₀ ^ 2 / n)) -
        cdf (gaussianReal 0 1) ((-normalBiasCutoff n σ₀ τ₀ - δ) / √(σ₀ ^ 2 / n)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let s : ℝ := √(σ₀ ^ 2 / n)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  let c : ℝ := normalBiasCutoff n σ₀ τ₀
  have hc_nn : 0 ≤ c := normalBiasCutoff_nonneg n σ₀ τ₀
  let g : ℝ → ℝ := fun t ↦
    cdf (gaussianReal 0 1) ((c - t) / s) - cdf (gaussianReal 0 1) ((-c - t) / s)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g
      ((1 / s) * (gaussianPDFReal 0 1 ((-c - t) / s) - gaussianPDFReal 0 1 ((c - t) / s))) t := by
    intro t
    have hd1 : HasDerivAt (fun u : ℝ ↦ cdf (gaussianReal 0 1) ((c - u) / s))
        (gaussianPDFReal 0 1 ((c - t) / s) * (-1 / s)) t :=
      (hasDerivAt_cdf_gaussianReal 0 one_ne_zero ((c - t) / s)).comp t
        (((hasDerivAt_id' t).const_sub c).div_const s |> fun h ↦ by convert h using 1)
    have hd2 : HasDerivAt (fun u : ℝ ↦ cdf (gaussianReal 0 1) ((-c - u) / s))
        (gaussianPDFReal 0 1 ((-c - t) / s) * (-1 / s)) t :=
      (hasDerivAt_cdf_gaussianReal 0 one_ne_zero ((-c - t) / s)).comp t
        (((hasDerivAt_id' t).const_sub (-c)).div_const s |> fun h ↦ by convert h using 1)
    convert hd1.sub hd2 using 1; ring
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) ?_
      (fun t _ ↦ (hg_deriv t).hasDerivWithinAt) fun t ht ↦ ?_
    · exact (continuous_iff_continuousAt.mpr fun t ↦ (hg_deriv t).continuousAt).continuousOn
    · have ht_nn : 0 ≤ t := (interior_subset ht : 0 ≤ t)
      have hsq : ((c - t) / s) ^ 2 ≤ ((-c - t) / s) ^ 2 := by
        rw [div_pow, div_pow]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg s)
        nlinarith [mul_nonneg hc_nn ht_nn]
      have hpdf : gaussianPDFReal 0 1 ((-c - t) / s) ≤ gaussianPDFReal 0 1 ((c - t) / s) := by
        simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hpdf)
  have hupp : biasInFavorH
      (fun μ ↦ gaussianReal μ
        (NNReal.mk (σ₀ ^ 2 / n) (div_nonneg (sq_nonneg σ₀) (Nat.cast_nonneg n))))
      (fun μ xbar ↦ normalLocRB n σ₀ μ₀ τ₀ xbar μ) (fun a b ↦ |a - b|) δ μ₀ ≤ g δ := by
    refine biasInFavorH_le_of_forall _ _ _ _ _ ?_ fun ψ hψ ↦ ?_
    · exact sub_nonneg.mpr ((monotone_cdf (gaussianReal 0 1))
        (div_le_div_of_nonneg_right (by linarith) hs_pos.le))
    · rw [normalLoc_slab_measureReal hn hσ hτ μ₀ ψ]
      have hsym : g (ψ - μ₀) = g |ψ - μ₀| := by
        rcases le_or_gt 0 (ψ - μ₀) with hpos | hneg
        · rw [abs_of_nonneg hpos]
        · rw [abs_of_neg hneg]; dsimp [g]
          have h1 : (c - (ψ - μ₀)) / s = -((-c - -(ψ - μ₀)) / s) := by ring
          have h2 : (-c - (ψ - μ₀)) / s = -((c - -(ψ - μ₀)) / s) := by ring
          rw [h1, h2, cdf_gaussianReal_zero_one_neg, cdf_gaussianReal_zero_one_neg]; ring
      change g (ψ - μ₀) ≤ g δ
      rw [hsym]
      exact hg_anti hδ (abs_nonneg _) hψ
  exact le_antisymm hupp (normalBiasInFavorH_ge hn hσ hτ μ₀ hδ)

private lemma iidNormalSample_measureReal_sampleMean {n : ℕ} (hn : 0 < n) {σ₀ : ℝ}
    (hσ : 0 < σ₀) (μ : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    (iidNormalSample n μ σ₀).real {x | sampleMean x ∈ S} =
      (gaussianReal μ
        (NNReal.mk (σ₀ ^ 2 / n) (div_nonneg (sq_nonneg σ₀) (Nat.cast_nonneg n)))).real S := by
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hpi : iidNormalSample n μ σ₀ =
      Measure.pi fun _ : Fin n ↦ gaussianReal μ ⟨σ₀ ^ 2, sq_nonneg σ₀⟩ := by
    rw [iidNormalSample_def]
    congr 1; funext _; congr 1
    exact Real.toNNReal_of_nonneg (sq_nonneg σ₀)
  have hlaw := hasLaw_sampleMean_pi_gaussianReal (ι := Fin n) μ hσ
  simp only [Fintype.card_fin] at hlaw
  have hmap : (iidNormalSample n μ σ₀).map sampleMean =
      gaussianReal μ (NNReal.mk (σ₀ ^ 2 / n) (div_nonneg (sq_nonneg σ₀) (Nat.cast_nonneg n))) := by
    rw [hpi]
    exact hlaw.map_eq
  have hae : AEMeasurable (sampleMean : (Fin n → ℝ) → ℝ) (iidNormalSample n μ σ₀) := by
    rw [hpi]
    exact hlaw.aemeasurable
  rw [← hmap, map_measureReal_apply_of_aemeasurable hae hS]
  rfl

/-- Equivalence of `biasAgainstH` between the sample-mean normal family `gaussianReal μ (σ₀^2 / n)`
and the `n`-sample i.i.d. normal family `iidNormalSample n μ σ₀`. -/
theorem biasAgainstH_iidNormalSample_eq {n : ℕ} (hn : 0 < n) {σ₀ τ₀ : ℝ}
    (hσ : 0 < σ₀) (μ₀ : ℝ) :
    biasAgainstH (fun μ ↦ iidNormalSample n μ σ₀)
        (fun μ x ↦ normalLocRB n σ₀ μ₀ τ₀ (sampleMean x) μ) μ₀ =
      biasAgainstH
        (fun μ ↦ gaussianReal μ
          (NNReal.mk (σ₀ ^ 2 / n) (div_nonneg (sq_nonneg σ₀) (Nat.cast_nonneg n))))
        (fun μ xbar ↦ normalLocRB n σ₀ μ₀ τ₀ xbar μ) μ₀ := by
  have hmeas : MeasurableSet {xbar : ℝ | normalLocRB n σ₀ μ₀ τ₀ xbar μ₀ ≤ 1} :=
    measurableSet_le (measurable_normalLocRB_xbar n σ₀ μ₀ τ₀ μ₀) measurable_const
  exact iidNormalSample_measureReal_sampleMean hn hσ μ₀ hmeas

/-- Equivalence of `biasInFavorH` between the sample-mean normal family `gaussianReal μ (σ₀^2 / n)`
and the `n`-sample i.i.d. normal family `iidNormalSample n μ σ₀`. -/
theorem biasInFavorH_iidNormalSample_eq {n : ℕ} (hn : 0 < n) {σ₀ τ₀ : ℝ}
    (hσ : 0 < σ₀) (μ₀ δ : ℝ) :
    biasInFavorH (fun μ ↦ iidNormalSample n μ σ₀)
        (fun μ x ↦ normalLocRB n σ₀ μ₀ τ₀ (sampleMean x) μ) (fun a b ↦ |a - b|) δ μ₀ =
      biasInFavorH
        (fun μ ↦ gaussianReal μ
          (NNReal.mk (σ₀ ^ 2 / n) (div_nonneg (sq_nonneg σ₀) (Nat.cast_nonneg n))))
        (fun μ xbar ↦ normalLocRB n σ₀ μ₀ τ₀ xbar μ) (fun a b ↦ |a - b|) δ μ₀ := by
  have hmeas : MeasurableSet {xbar : ℝ | 1 ≤ normalLocRB n σ₀ μ₀ τ₀ xbar μ₀} :=
    measurableSet_le measurable_const (measurable_normalLocRB_xbar n σ₀ μ₀ τ₀ μ₀)
  have hpt (μ : ℝ) :
      (iidNormalSample n μ σ₀).real {x | 1 ≤ normalLocRB n σ₀ μ₀ τ₀ (sampleMean x) μ₀} =
        (gaussianReal μ
          (NNReal.mk (σ₀ ^ 2 / n) (div_nonneg (sq_nonneg σ₀) (Nat.cast_nonneg n)))).real
            {xbar | 1 ≤ normalLocRB n σ₀ μ₀ τ₀ xbar μ₀} :=
    iidNormalSample_measureReal_sampleMean hn hσ μ hmeas
  simp_rw [biasInFavorH_apply, hpt]

private lemma tendsto_normalBiasCutoff_atTop_tau {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ : 0 < σ₀) :
    Tendsto (fun τ₀ ↦ normalBiasCutoff n σ₀ τ₀) atTop atTop := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hv_pos : 0 < σ₀ ^ 2 / n := by positivity
  have hpow : Tendsto (fun τ₀ : ℝ ↦ τ₀ ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have hfac1 : Tendsto (fun τ₀ : ℝ ↦ (σ₀ ^ 2 / n) * (1 + (σ₀ ^ 2 / n) / τ₀ ^ 2)) atTop
      (𝓝 (σ₀ ^ 2 / n)) := by
    have h1 := (tendsto_const_nhds (x := σ₀ ^ 2 / n)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := σ₀ ^ 2 / n)).div_atTop hpow))
    simpa only [add_zero, mul_one] using h1
  have hlog : Tendsto (fun τ₀ : ℝ ↦ Real.log (1 + τ₀ ^ 2 / (σ₀ ^ 2 / n))) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_const_nhds.add_atTop (hpow.atTop_div_const hv_pos))
  exact Real.tendsto_sqrt_atTop.comp (hfac1.pos_mul_atTop hv_pos hlog)

/-- **Example 9 diffuse-prior limit for bias against**: for fixed `0 < n`, `0 < σ₀`, `μ₀`,
`biasAgainstH ... μ₀ → 0` as the prior scale `τ₀ → ∞`. -/
theorem tendsto_normalBiasAgainstH_atTop_tau {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ : 0 < σ₀)
    (μ₀ : ℝ) :
    Tendsto (fun τ₀ ↦ biasAgainstH
        (fun μ ↦ gaussianReal μ
          (NNReal.mk (σ₀ ^ 2 / n) (div_nonneg (sq_nonneg σ₀) (Nat.cast_nonneg n))))
        (fun μ xbar ↦ normalLocRB n σ₀ μ₀ τ₀ xbar μ) μ₀) atTop (𝓝 0) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs_pos : 0 < √(σ₀ ^ 2 / n) := Real.sqrt_pos.mpr (by positivity)
  have harg : Tendsto (fun τ₀ ↦ normalBiasCutoff n σ₀ τ₀ / √(σ₀ ^ 2 / n)) atTop atTop :=
    (tendsto_normalBiasCutoff_atTop_tau hn hσ).atTop_div_const hs_pos
  have hlim : Tendsto (fun τ₀ ↦
      2 * (1 - cdf (gaussianReal 0 1) (normalBiasCutoff n σ₀ τ₀ / √(σ₀ ^ 2 / n)))) atTop (𝓝 0) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_cdf_atTop (gaussianReal 0 1)).comp harg)).const_mul 2
    simpa only [Function.comp_apply, sub_self, mul_zero] using h1
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ₀ hτ
  exact (normalBiasAgainstH_eq hn hσ hτ μ₀).symm

/-- **Example 9 diffuse-prior limit for bias in favor**: for fixed `0 < n`, `0 < σ₀`, `μ₀`, and
`0 ≤ δ`, `biasInFavorH ... μ₀ → 1` as the prior scale `τ₀ → ∞`. -/
theorem tendsto_normalBiasInFavorH_atTop_tau {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ : 0 < σ₀)
    (μ₀ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    Tendsto (fun τ₀ ↦ biasInFavorH
        (fun μ ↦ gaussianReal μ
          (NNReal.mk (σ₀ ^ 2 / n) (div_nonneg (sq_nonneg σ₀) (Nat.cast_nonneg n))))
        (fun μ xbar ↦ normalLocRB n σ₀ μ₀ τ₀ xbar μ) (fun a b ↦ |a - b|) δ μ₀) atTop (𝓝 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs_pos : 0 < √(σ₀ ^ 2 / n) := Real.sqrt_pos.mpr (by positivity)
  have hc_top := tendsto_normalBiasCutoff_atTop_tau hn hσ
  have harg_plus : Tendsto (fun τ₀ ↦ (normalBiasCutoff n σ₀ τ₀ - δ) / √(σ₀ ^ 2 / n))
      atTop atTop :=
    (hc_top.atTop_add tendsto_const_nhds).atTop_div_const hs_pos
  have harg_minus : Tendsto (fun τ₀ ↦ (-normalBiasCutoff n σ₀ τ₀ - δ) / √(σ₀ ^ 2 / n))
      atTop atBot := by
    have hneg := tendsto_neg_atTop_atBot.comp (hc_top.atTop_add (tendsto_const_nhds (x := δ)))
    have heq : (fun τ₀ ↦ (-normalBiasCutoff n σ₀ τ₀ - δ) / √(σ₀ ^ 2 / n)) =
        fun τ₀ ↦ -(normalBiasCutoff n σ₀ τ₀ + δ) / √(σ₀ ^ 2 / n) := by funext τ₀; ring
    rw [heq]
    exact hneg.atBot_div_const hs_pos
  have hlow : Tendsto (fun τ₀ ↦
      cdf (gaussianReal 0 1) ((normalBiasCutoff n σ₀ τ₀ - δ) / √(σ₀ ^ 2 / n)) -
        cdf (gaussianReal 0 1) ((-normalBiasCutoff n σ₀ τ₀ - δ) / √(σ₀ ^ 2 / n)))
      atTop (𝓝 1) := by
    have h1 := ((tendsto_cdf_atTop (gaussianReal 0 1)).comp harg_plus).sub
      ((tendsto_cdf_atBot (gaussianReal 0 1)).comp harg_minus)
    simpa only [Function.comp_apply, sub_zero] using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ biasInFavorH_le_one _ _ _ _ _)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ₀ hτ
  exact normalBiasInFavorH_ge hn hσ hτ μ₀ hδ

private lemma tendsto_var_zero (σ₀ : ℝ) :
    Tendsto (fun n : ℕ ↦ σ₀ ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

private lemma tendsto_var_fac1 (σ₀ τ₀ : ℝ) :
    Tendsto (fun n : ℕ ↦ 1 + (σ₀ ^ 2 / (n : ℝ)) / τ₀ ^ 2) atTop (𝓝 1) := by
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_var_zero σ₀).div_const (τ₀ ^ 2))
  simpa only [zero_div, add_zero] using h1

private lemma tendsto_var_ratio_atTop {σ₀ τ₀ : ℝ} (hσ : 0 < σ₀) (hτ : 0 < τ₀) :
    Tendsto (fun n : ℕ ↦ τ₀ ^ 2 / (σ₀ ^ 2 / (n : ℝ))) atTop atTop := by
  have heq : (fun n : ℕ ↦ τ₀ ^ 2 / (σ₀ ^ 2 / (n : ℝ))) =ᶠ[atTop]
      fun n : ℕ ↦ (n : ℝ) * (τ₀ ^ 2 / σ₀ ^ 2) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    field_simp [hσ.ne', hn_pos.ne']
  exact (tendsto_natCast_atTop_atTop.atTop_mul_const
    (by positivity : 0 < τ₀ ^ 2 / σ₀ ^ 2)).congr' heq.symm

/-- **Example 9 large-sample limit for bias against**: for fixed `0 < σ₀`, `0 < τ₀`, and `μ₀`,
`biasAgainstH ... μ₀ → 0` as the sample size `n → ∞`. -/
theorem tendsto_normalBiasAgainstH_atTop_n {σ₀ τ₀ : ℝ} (hσ : 0 < σ₀) (hτ : 0 < τ₀) (μ₀ : ℝ) :
    Tendsto (fun n : ℕ ↦ biasAgainstH
        (fun μ ↦ gaussianReal μ
          (NNReal.mk (σ₀ ^ 2 / n) (div_nonneg (sq_nonneg σ₀) (Nat.cast_nonneg n))))
        (fun μ xbar ↦ normalLocRB n σ₀ μ₀ τ₀ xbar μ) μ₀) atTop (𝓝 0) := by
  have hlog_top := Real.tendsto_log_atTop.comp
    ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop (tendsto_var_ratio_atTop hσ hτ))
  have harg : Tendsto (fun n : ℕ ↦ normalBiasCutoff n σ₀ τ₀ / √(σ₀ ^ 2 / (n : ℝ))) atTop atTop := by
    have hsqrt_top := Real.tendsto_sqrt_atTop.comp
      ((tendsto_var_fac1 σ₀ τ₀).pos_mul_atTop one_pos hlog_top)
    refine hsqrt_top.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hv_pos : 0 < σ₀ ^ 2 / (n : ℝ) := by positivity
    dsimp only [Function.comp_apply]
    rw [normalBiasCutoff_def, mul_assoc,
      Real.sqrt_mul hv_pos.le _, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hv_pos).ne']
  have hlim : Tendsto (fun n : ℕ ↦
      2 * (1 - cdf (gaussianReal 0 1) (normalBiasCutoff n σ₀ τ₀ / √(σ₀ ^ 2 / (n : ℝ)))))
      atTop (𝓝 0) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_cdf_atTop (gaussianReal 0 1)).comp harg)).const_mul 2
    simpa only [Function.comp_apply, sub_self, mul_zero] using h1
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (normalBiasAgainstH_eq hn hσ hτ μ₀).symm

/-- **Example 9 large-sample limit for bias in favor**: for fixed `0 < σ₀`, `0 < τ₀`, `μ₀`, and
`0 < δ`, `biasInFavorH ... μ₀ → 0` as the sample size `n → ∞`. -/
theorem tendsto_normalBiasInFavorH_atTop_n {σ₀ τ₀ : ℝ} (hσ : 0 < σ₀) (hτ : 0 < τ₀) (μ₀ : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ biasInFavorH
        (fun μ ↦ gaussianReal μ
          (NNReal.mk (σ₀ ^ 2 / n) (div_nonneg (sq_nonneg σ₀) (Nat.cast_nonneg n))))
        (fun μ xbar ↦ normalLocRB n σ₀ μ₀ τ₀ xbar μ) (fun a b ↦ |a - b|) δ μ₀) atTop (𝓝 0) := by
  have hlog_div : Tendsto (fun y : ℝ ↦ Real.log (1 + y) / y) atTop (𝓝 0) := by
    have hlog := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop tendsto_id)
    have hratio : Tendsto (fun y : ℝ ↦ (1 + y) / y) atTop (𝓝 1) := by
      have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).add
        (tendsto_const_nhds (x := (1 : ℝ)))
      have heq : (fun y : ℝ ↦ (1 + y) / y) =ᶠ[atTop] fun y : ℝ ↦ 1 / y + 1 := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy; field_simp [hy.ne']
      rw [zero_add] at h1
      exact h1.congr' heq.symm
    have hmul := hlog.mul hratio
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have h1y : (1 + y) ≠ 0 := by linarith
    dsimp only [Function.comp_apply, id_eq]
    field_simp [hy.ne', h1y]
  have hv_log : Tendsto
      (fun n : ℕ ↦ (σ₀ ^ 2 / (n : ℝ)) * Real.log (1 + τ₀ ^ 2 / (σ₀ ^ 2 / (n : ℝ))))
      atTop (𝓝 0) := by
    have hlim := (hlog_div.comp (tendsto_var_ratio_atTop hσ hτ)).const_mul (τ₀ ^ 2)
    rw [mul_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hv_pos : 0 < σ₀ ^ 2 / (n : ℝ) := by positivity
    dsimp only [Function.comp_apply]
    field_simp [hv_pos.ne', hτ.ne']
  have hc_zero : Tendsto (fun n : ℕ ↦ normalBiasCutoff n σ₀ τ₀) atTop (𝓝 0) := by
    have hrad : Tendsto (fun n : ℕ ↦
        (σ₀ ^ 2 / (n : ℝ)) * (1 + (σ₀ ^ 2 / (n : ℝ)) / τ₀ ^ 2) *
          Real.log (1 + τ₀ ^ 2 / (σ₀ ^ 2 / (n : ℝ)))) atTop (𝓝 0) := by
      have hmul := (tendsto_var_fac1 σ₀ τ₀).mul hv_log
      rw [one_mul] at hmul
      refine hmul.congr' (Eventually.of_forall fun n ↦ ?_); ring
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hrad
    rw [Real.sqrt_zero] at hsqrt
    simp_rw [normalBiasCutoff_def]
    exact hsqrt
  have hs_zero : Tendsto (fun n : ℕ ↦ √(σ₀ ^ 2 / (n : ℝ))) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hsqrt := (Real.continuous_sqrt.tendsto 0).comp (tendsto_var_zero σ₀)
      rwa [Real.sqrt_zero] at hsqrt
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      exact Real.sqrt_pos.mpr (by positivity)
  have harg_bot : Tendsto (fun n : ℕ ↦
      (normalBiasCutoff n σ₀ τ₀ - δ) / √(σ₀ ^ 2 / (n : ℝ))) atTop atBot := by
    have hpos_num : Tendsto (fun n : ℕ ↦ -(normalBiasCutoff n σ₀ τ₀ - δ)) atTop (𝓝 δ) := by
      simpa only [zero_sub, neg_neg] using (hc_zero.sub (tendsto_const_nhds (x := δ))).neg
    have hinv_top : Tendsto (fun n : ℕ ↦ (√(σ₀ ^ 2 / (n : ℝ)))⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp hs_zero
    have hneg_top := hpos_num.pos_mul_atTop hδ hinv_top
    have hbot := tendsto_neg_atTop_atBot.comp hneg_top
    refine hbot.congr' (Eventually.of_forall fun n ↦ ?_)
    dsimp only [Function.comp_apply]
    ring
  have hupp : Tendsto (fun n : ℕ ↦
      cdf (gaussianReal 0 1) ((normalBiasCutoff n σ₀ τ₀ - δ) / √(σ₀ ^ 2 / (n : ℝ))))
      atTop (𝓝 0) :=
    (tendsto_cdf_atBot (gaussianReal 0 1)).comp harg_bot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp
    (Eventually.of_forall fun _ ↦ biasInFavorH_nonneg _ _ _ _ _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact normalBiasInFavorH_le hn hσ hτ μ₀ δ

end NormalBiasAsymptotics

end Papers.arxiv_2406_05843

end
