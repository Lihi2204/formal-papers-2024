module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charita Dellaporta, Patrick O'Hara,
   Theodoros Damoulas, "Decision Making under the Exponential Family: Distributionally Robust
   Optimisation with Bayesian Ambiguity Sets", arXiv:2411.16829 (v2),
   https://arxiv.org/abs/2411.16829. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Probability.Kernel.WithDensity
public import Papers.arxiv_2411_16829.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference

/-!
# Exponential Family Conjugate Bayesian Ambiguity Sets and KL-Ball Equivalence

This module formalizes the natural exponential family, conjugate Bayesian posterior updates,
posterior-expected Kullback–Leibler divergence decomposition, Orlicz integrability of sufficient
statistics, exact reduction of `basPE` to `klBall`, optimal well-specified tolerance `epsStarPE`,
and worst-case exponential tilting from `arXiv:2411.16829v2` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_16829.expFamilyMeasure`, `Papers.arxiv_2411_16829.expFamilyKernel`,
  `Papers.arxiv_2411_16829.conjugateNormalizer`, `Papers.arxiv_2411_16829.conjugateMeasure`.
- `Papers.arxiv_2411_16829.expectedNatParam`, `Papers.arxiv_2411_16829.expectedNatParamMap`,
  `Papers.arxiv_2411_16829.expectedLogPartitionGap`,
  `Papers.arxiv_2411_16829.expectedLogPartitionGapMap`,
  `Papers.arxiv_2411_16829.hasFDerivAt_neg_log_conjugateNormalizer_tau`,
  `Papers.arxiv_2411_16829.hasDerivAt_neg_log_conjugateNormalizer_nu`,
  `Papers.arxiv_2411_16829.integral_toReal_klDiv_expFamilyMeasure`.
- `Papers.arxiv_2411_16829.integrable_suffStat_of_klDiv_expFamilyMeasure_ne_top`,
  `Papers.arxiv_2411_16829.basPE_eq_klBall_of_expFamily`,
  `Papers.arxiv_2411_16829.basPE_expFamilyKernel_eq_klBall`,
  `Papers.arxiv_2411_16829.epsStarPE_expFamilyKernel_wellSpecified`,
  `Papers.arxiv_2411_16829.worstCaseTilted_expFamilyMeasure_eq`.

## Source correspondence

- Definition 3.4: `expFamilyPDFReal`,
  `expFamilyMeasure`, `expFamilyKernel`, `conjugateNormalizer`, `conjugatePDFReal`,
  `conjugateMeasure`, `posteriorTau`, `posteriorTauFin`, `posteriorNu`,
  `conjugatePDFReal_mul_prod_expFamilyPDFReal_list`,
  `conjugatePDFReal_posterior_eq_normalized_joint_list`,
  `conjugatePDFReal_mul_prod_expFamilyPDFReal_fin`.
- Lemma 3.5, Eq. (14), & Appendix B.3:
  `expectedNatParam`, `expectedLogPartitionGap`, `minTolerancePE`,
  `hasFDerivAt_neg_log_conjugateNormalizer_tau`, `hasDerivAt_neg_log_conjugateNormalizer_nu`,
  `expectedLogPartitionGap_eq_deriv_sub`, `expectedLogPartitionGap_nonneg`,
  `integral_log_expFamilyPDFReal`, `integral_toReal_klDiv_reparam`,
  `integral_toReal_klDiv_expFamilyMeasure`, `expected_kl_ge_gap`, `expected_kl_eq_gap_iff`,
  `expectedKL_ne_top_iff_of_expFamily`, `expectedKLReal_eq_of_expFamily`,
  `expectedKLReal_expFamilyKernel_eq`.
- Corollary 3.7 & Appendix D:
  `integrable_suffStat_of_klDiv_expFamilyMeasure_ne_top`, `basPE_eq_klBall_of_expFamily`,
  `basPE_expFamilyKernel_eq_klBall`, `basPE_expFamilyKernel_eq_empty_of_lt`,
  `basPE_expFamilyKernel_eq_singleton_of_eq`, `basPERisk_eq_worstCaseRisk_klBall_of_expFamily`,
  `basPERisk_expFamilyKernel_eq_worstCaseRisk_klBall`,
  `trueDGP_risk_le_basPERisk_le_basPPRisk_of_expFamily`.
- Section 3.4 & Section 3.6:
  `toReal_klDiv_expFamilyMeasure_self`, `epsStarPE_eq_of_expFamily`,
  `epsStarPE_expFamilyKernel_wellSpecified`, `integral_trueDGP_le_basPERisk_expFamilyKernel`,
  `worstCaseTilted_expFamilyMeasure_withDensity`, `tiltedNatParam`, `tilted_expFamilyMeasure_eq`,
  `worstCaseTilted_expFamilyMeasure_eq`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2411_16829

/-! ### 1. Exponential family likelihood, kernel, and conjugate prior/posterior updates -/

section PosteriorHyperparameters
variable {Ξ E : Type*} [AddCommMonoid E]
/-- Posterior sufficient-statistic hyperparameter update `τ_post = τ₀ + ∑_{ξ ∈ data} s(ξ)`. -/
def posteriorTau (s : Ξ → E) (τ₀ : E) (data : List Ξ) : E := τ₀ + (data.map s).sum
theorem posteriorTau_def (s : Ξ → E) (τ₀ : E) (data : List Ξ) :
    posteriorTau s τ₀ data = τ₀ + (data.map s).sum := by rfl
@[simp, grind =] theorem posteriorTau_nil (s : Ξ → E) (τ₀ : E) :
    posteriorTau s τ₀ [] = τ₀ := by simp [posteriorTau]
@[simp, grind =] theorem posteriorTau_cons (s : Ξ → E) (τ₀ : E) (ξ : Ξ) (data : List Ξ) :
    posteriorTau s τ₀ (ξ :: data) = τ₀ + (s ξ + (data.map s).sum) := by simp [posteriorTau]
/-- Posterior sufficient-statistic update `τ_post = τ₀ + ∑ i : Fin n, s(data i)`. -/
def posteriorTauFin (s : Ξ → E) (τ₀ : E) {n : ℕ} (data : Fin n → Ξ) : E :=
  τ₀ + ∑ i : Fin n, s (data i)
theorem posteriorTauFin_def (s : Ξ → E) (τ₀ : E) {n : ℕ} (data : Fin n → Ξ) :
    posteriorTauFin s τ₀ data = τ₀ + ∑ i : Fin n, s (data i) := by rfl
@[simp, grind =] theorem posteriorTauFin_zero (s : Ξ → E) (τ₀ : E) (data : Fin 0 → Ξ) :
    posteriorTauFin s τ₀ data = τ₀ := by simp [posteriorTauFin]
/-- Posterior effective sample-size hyperparameter update `ν_post = ν₀ + n`. -/
def posteriorNu (ν₀ : ℝ) (n : ℕ) : ℝ := ν₀ + n
theorem posteriorNu_def (ν₀ : ℝ) (n : ℕ) : posteriorNu ν₀ n = ν₀ + n := by rfl
@[simp, grind =] theorem posteriorNu_zero (ν₀ : ℝ) :
    posteriorNu ν₀ 0 = ν₀ := by simp [posteriorNu]
end PosteriorHyperparameters

section ExponentialFamilyAndConjugatePrior
variable {Ξ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
private lemma mul_exp_mul_exp (a b c d : ℝ) :
    a * Real.exp b * (c * Real.exp d) = a * c * Real.exp (b + d) := by rw [Real.exp_add]; ring
/-- Real density `p(ξ | η) = h(ξ) * exp(⟪η, s(ξ)⟫ - A(η))` of a natural exponential family. -/
noncomputable def expFamilyPDFReal (h : Ξ → ℝ) (s : Ξ → E) (A : E → ℝ) (η : E) (ξ : Ξ) : ℝ :=
  h ξ * Real.exp (⟪η, s ξ⟫ - A η)
theorem expFamilyPDFReal_def (h : Ξ → ℝ) (s : Ξ → E) (A : E → ℝ) (η : E) :
    expFamilyPDFReal h s A η = fun ξ ↦ h ξ * Real.exp (⟪η, s ξ⟫ - A η) := by rfl
@[simp, grind =] theorem expFamilyPDFReal_apply (h : Ξ → ℝ) (s : Ξ → E) (A : E → ℝ) (η : E)
    (ξ : Ξ) : expFamilyPDFReal h s A η ξ = h ξ * Real.exp (⟪η, s ξ⟫ - A η) := by rfl
private lemma expFamilyPDFReal_eq_mul_exp_neg (h : Ξ → ℝ) (s : Ξ → E) (A : E → ℝ) (η : E) :
    expFamilyPDFReal h s A η = fun ξ ↦ (h ξ * Real.exp ⟪η, s ξ⟫) * Real.exp (-A η) := by
  ext ξ; rw [expFamilyPDFReal_apply, sub_eq_add_neg, Real.exp_add, mul_assoc]
/-- Non-negativity of `expFamilyPDFReal` when `0 ≤ h ξ`. -/
theorem expFamilyPDFReal_nonneg {h : Ξ → ℝ} (s : Ξ → E) (A : E → ℝ) (η : E) {ξ : Ξ}
    (hh : 0 ≤ h ξ) : 0 ≤ expFamilyPDFReal h s A η ξ := mul_nonneg hh (Real.exp_pos _).le
/-- Strict positivity of `expFamilyPDFReal` when `0 < h ξ`. -/
theorem expFamilyPDFReal_pos {h : Ξ → ℝ} (s : Ξ → E) (A : E → ℝ) (η : E) {ξ : Ξ}
    (hh : 0 < h ξ) : 0 < expFamilyPDFReal h s A η ξ := mul_pos hh (Real.exp_pos _)
/-- Log-density identity `log p(ξ | η) = log h(ξ) + ⟪η, s(ξ)⟫ - A(η)` when `0 < h ξ`. -/
theorem log_expFamilyPDFReal {h : Ξ → ℝ} (s : Ξ → E) (A : E → ℝ) (η : E) {ξ : Ξ} (hh : 0 < h ξ) :
    Real.log (expFamilyPDFReal h s A η ξ) = Real.log (h ξ) + ⟪η, s ξ⟫ - A η := by
  rw [expFamilyPDFReal_apply, Real.log_mul hh.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
/-- Density ratio `p(ξ | η₁) / p(ξ | η₂) = exp(⟪η₁ - η₂, s(ξ)⟫ - (A(η₁) - A(η₂)))` (`h ξ > 0`). -/
theorem expFamilyPDFReal_div {h : Ξ → ℝ} (s : Ξ → E) (A : E → ℝ) (η₁ η₂ : E) {ξ : Ξ}
    (hh : 0 < h ξ) : expFamilyPDFReal h s A η₁ ξ / expFamilyPDFReal h s A η₂ ξ =
      Real.exp (⟪η₁ - η₂, s ξ⟫ - (A η₁ - A η₂)) := by
  rw [expFamilyPDFReal_apply, expFamilyPDFReal_apply, mul_div_mul_left _ _ hh.ne', ← Real.exp_sub,
    inner_sub_left]; congr 1; ring
/-- Log-density difference `log p(ξ | η₁) - log p(ξ | η₂)` when `0 < h ξ`. -/
theorem log_expFamilyPDFReal_sub {h : Ξ → ℝ} (s : Ξ → E) (A : E → ℝ) (η₁ η₂ : E) {ξ : Ξ}
    (hh : 0 < h ξ) : Real.log (expFamilyPDFReal h s A η₁ ξ) -
      Real.log (expFamilyPDFReal h s A η₂ ξ) = ⟪η₁ - η₂, s ξ⟫ - (A η₁ - A η₂) := by
  rw [log_expFamilyPDFReal s A η₁ hh, log_expFamilyPDFReal s A η₂ hh, inner_sub_left]; ring

section Measure
variable [MeasurableSpace Ξ]
/-- Natural exponential family measure on `Ξ` with reference measure `μ₀` and parameter `η`. -/
noncomputable def expFamilyMeasure (μ₀ : Measure Ξ) (h : Ξ → ℝ) (s : Ξ → E) (A : E → ℝ)
    (η : E) : Measure Ξ := μ₀.withDensity fun ξ ↦ ENNReal.ofReal (expFamilyPDFReal h s A η ξ)
theorem expFamilyMeasure_def (μ₀ : Measure Ξ) (h : Ξ → ℝ) (s : Ξ → E) (A : E → ℝ) (η : E) :
    expFamilyMeasure μ₀ h s A η =
      μ₀.withDensity (fun ξ ↦ ENNReal.ofReal (expFamilyPDFReal h s A η ξ)) := by rfl
@[simp, grind =] theorem expFamilyMeasure_apply (μ₀ : Measure Ξ) (h : Ξ → ℝ) (s : Ξ → E)
    (A : E → ℝ) (η : E) {S : Set Ξ} (hS : MeasurableSet S) : expFamilyMeasure μ₀ h s A η S =
      ∫⁻ ξ in S, ENNReal.ofReal (expFamilyPDFReal h s A η ξ) ∂μ₀ := withDensity_apply _ hS
/-- Every exponential family measure over a `SigmaFinite` reference measure is `SigmaFinite`. -/
instance sigmaFinite_expFamilyMeasure (μ₀ : Measure Ξ) [SigmaFinite μ₀] (h : Ξ → ℝ) (s : Ξ → E)
    (A : E → ℝ) (η : E) : SigmaFinite (expFamilyMeasure μ₀ h s A η) := by
  rw [expFamilyMeasure_def]; infer_instance
/-- Every exponential family measure is absolutely continuous with respect to `μ₀`. -/
theorem expFamilyMeasure_absolutelyContinuous (μ₀ : Measure Ξ) (h : Ξ → ℝ) (s : Ξ → E)
    (A : E → ℝ) (η : E) : expFamilyMeasure μ₀ h s A η ≪ μ₀ := withDensity_absolutelyContinuous _ _
/-- Natural exponential family kernel `η ↦ expFamilyMeasure μ₀ h s A η`. -/
noncomputable def expFamilyKernel [MeasurableSpace E] (μ₀ : Measure Ξ) [SigmaFinite μ₀]
    (h : Ξ → ℝ) (s : Ξ → E) (A : E → ℝ) : Kernel E Ξ :=
  Kernel.withDensity (Kernel.const E μ₀) (fun η ξ ↦ ENNReal.ofReal (expFamilyPDFReal h s A η ξ))
theorem expFamilyKernel_def [MeasurableSpace E] (μ₀ : Measure Ξ) [SigmaFinite μ₀]
    (h : Ξ → ℝ) (s : Ξ → E) (A : E → ℝ) : expFamilyKernel μ₀ h s A = Kernel.withDensity
      (Kernel.const E μ₀) (fun η ξ ↦ ENNReal.ofReal (expFamilyPDFReal h s A η ξ)) := by rfl

section ImplicitFamily
variable {μ₀ : Measure Ξ} {h : Ξ → ℝ} {s : Ξ → E} {A : E → ℝ}
/-- Pointwise evaluation `expFamilyKernel μ₀ h s A η = expFamilyMeasure μ₀ h s A η`. -/
theorem expFamilyKernel_apply [MeasurableSpace E] (μ₀ : Measure Ξ) [SigmaFinite μ₀]
    (hf : Measurable (Function.uncurry fun η ξ ↦ ENNReal.ofReal (expFamilyPDFReal h s A η ξ)))
    (η : E) : expFamilyKernel μ₀ h s A η = expFamilyMeasure μ₀ h s A η := by
  rw [expFamilyKernel_def, Kernel.withDensity_apply _ hf, Kernel.const_apply,
    expFamilyMeasure_def]
/-- `expFamilyKernel` is a Markov kernel when `expFamilyMeasure` is a probability measure. -/
theorem isMarkovKernel_expFamilyKernel [MeasurableSpace E] [SigmaFinite μ₀]
    (hf : Measurable (Function.uncurry fun η ξ ↦ ENNReal.ofReal (expFamilyPDFReal h s A η ξ)))
    (hprob : ∀ η : E, IsProbabilityMeasure (expFamilyMeasure μ₀ h s A η)) :
    IsMarkovKernel (expFamilyKernel μ₀ h s A) :=
  ⟨fun η ↦ (expFamilyKernel_apply μ₀ hf η).symm ▸ hprob η⟩
/-- Joint measurability of `(η, ξ) ↦ ENNReal.ofReal (expFamilyPDFReal h s A η ξ)`. -/
theorem measurable_uncurry_ofReal_expFamilyPDFReal [MeasurableSpace E] [OpensMeasurableSpace E]
    [FiniteDimensional ℝ E] (hh : Measurable h) (hs : Measurable s) (hA : Measurable A) :
    Measurable (Function.uncurry fun η ξ ↦ ENNReal.ofReal (expFamilyPDFReal h s A η ξ)) := by
  have hinner : Measurable (fun p : E × Ξ ↦ ⟪p.1, s p.2⟫) :=
    continuous_inner.measurable.comp (measurable_fst.prodMk (hs.comp measurable_snd))
  exact ((hh.comp measurable_snd).mul ((hinner.sub (hA.comp measurable_fst)).exp)).ennreal_ofReal
/-- `μ₀`-a.e. measurability of `expFamilyPDFReal` from integrability of `h * exp ⟪η, s⟫`. -/
theorem aemeasurable_expFamilyPDFReal_of_integrable (A : E → ℝ) {η : E}
    (hint : Integrable (fun ξ ↦ h ξ * Real.exp ⟪η, s ξ⟫) μ₀) :
    AEMeasurable (expFamilyPDFReal h s A η) μ₀ :=
  expFamilyPDFReal_eq_mul_exp_neg h s A η ▸ hint.1.aemeasurable.mul_const _
/-- When `h > 0` `μ₀`-a.e., `μ₀ ≪ expFamilyMeasure μ₀ h s A η`. -/
theorem absolutelyContinuous_expFamilyMeasure {η : E}
    (hmeas : AEMeasurable (fun ξ ↦ expFamilyPDFReal h s A η ξ) μ₀) (hh_pos : ∀ᵐ ξ ∂μ₀, 0 < h ξ) :
    μ₀ ≪ expFamilyMeasure μ₀ h s A η :=
  withDensity_absolutelyContinuous' hmeas.ennreal_ofReal <|
    hh_pos.mono fun _ hξ ↦ (ENNReal.ofReal_pos.mpr (expFamilyPDFReal_pos s A η hξ)).ne'
/-- Mutual absolute continuity between members of the same natural exponential family. -/
theorem expFamilyMeasure_absolutelyContinuous_expFamilyMeasure (η₁ : E) {η₂ : E}
    (hmeas₂ : AEMeasurable (fun ξ ↦ expFamilyPDFReal h s A η₂ ξ) μ₀)
    (hh_pos : ∀ᵐ ξ ∂μ₀, 0 < h ξ) :
    expFamilyMeasure μ₀ h s A η₁ ≪ expFamilyMeasure μ₀ h s A η₂ :=
  (expFamilyMeasure_absolutelyContinuous μ₀ h s A η₁).trans
    (absolutelyContinuous_expFamilyMeasure hmeas₂ hh_pos)
/-- Normalization `∫ ξ, expFamilyPDFReal h s A η ξ ∂μ₀ = 1` when `∫ h * exp ⟪η, s⟫ = exp(A η)`. -/
theorem integral_expFamilyPDFReal_eq_one {η : E}
    (hA : ∫ ξ, h ξ * Real.exp ⟪η, s ξ⟫ ∂μ₀ = Real.exp (A η)) :
    ∫ ξ, expFamilyPDFReal h s A η ξ ∂μ₀ = 1 := by
  have hrew := congrArg (fun f ↦ ∫ ξ, f ξ ∂μ₀) (expFamilyPDFReal_eq_mul_exp_neg h s A η)
  dsimp only at hrew; rw [hrew, integral_mul_const, hA, ← Real.exp_add, add_neg_cancel, exp_zero]
/-- Probability normalization of `expFamilyMeasure μ₀ h s A η`. -/
theorem isProbabilityMeasure_expFamilyMeasure {η : E} (hh_nonneg : ∀ᵐ ξ ∂μ₀, 0 ≤ h ξ)
    (hint : Integrable (fun ξ ↦ h ξ * Real.exp ⟪η, s ξ⟫) μ₀)
    (hA : ∫ ξ, h ξ * Real.exp ⟪η, s ξ⟫ ∂μ₀ = Real.exp (A η)) :
    IsProbabilityMeasure (expFamilyMeasure μ₀ h s A η) := by
  constructor; rw [expFamilyMeasure_apply μ₀ h s A η MeasurableSet.univ, Measure.restrict_univ]
  have hint_pdf : Integrable (expFamilyPDFReal h s A η) μ₀ :=
    expFamilyPDFReal_eq_mul_exp_neg h s A η ▸ hint.mul_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hint_pdf
      (hh_nonneg.mono fun _ hξ ↦ expFamilyPDFReal_nonneg s A η hξ),
    integral_expFamilyPDFReal_eq_one hA, ENNReal.ofReal_one]
/-- Identification of `expFamilyMeasure` with an exponential tilt of `μ₀.withDensity h`. -/
theorem expFamilyMeasure_eq_tilted {η : E} (hh_meas : AEMeasurable h μ₀)
    (hs_meas : AEMeasurable (fun ξ ↦ ⟪η, s ξ⟫) μ₀) (hh_nonneg : ∀ᵐ ξ ∂μ₀, 0 ≤ h ξ)
    (hA : ∫ ξ, h ξ * Real.exp ⟪η, s ξ⟫ ∂μ₀ = Real.exp (A η)) :
    expFamilyMeasure μ₀ h s A η =
      (μ₀.withDensity (fun ξ ↦ ENNReal.ofReal (h ξ))).tilted (fun ξ ↦ ⟪η, s ξ⟫) := by
  rw [Measure.tilted, expFamilyMeasure_def]
  have hint_base : ∫ ξ, Real.exp ⟪η, s ξ⟫ ∂(μ₀.withDensity (fun ξ ↦ ENNReal.ofReal (h ξ))) =
      Real.exp (A η) := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hh_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← hA]
    exact integral_congr_ae <| hh_nonneg.mono fun _ hξ ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal hξ, smul_eq_mul]
  rw [hint_base,
    ← withDensity_mul₀ hh_meas.ennreal_ofReal (hs_meas.exp.div_const _).ennreal_ofReal]
  exact withDensity_congr_ae <| hh_nonneg.mono fun ξ hξ ↦ by
    dsimp only; simp only [Pi.mul_apply, ← ENNReal.ofReal_mul hξ, expFamilyPDFReal_apply, exp_sub]
/-- Exponential-moment integral `∫ ξ, exp(t * ⟪v, s(ξ)⟫) ∂P_{η₀} = exp(A(η₀ + t • v) - A(η₀))`. -/
theorem integral_exp_mul_inner_expFamilyMeasure {η₀ v : E} {t : ℝ}
    (hmeas₀ : AEMeasurable (expFamilyPDFReal h s A η₀) μ₀) (hh_nonneg : ∀ᵐ ξ ∂μ₀, 0 ≤ h ξ)
    (hnorm_shift : ∫ ξ, h ξ * Real.exp ⟪η₀ + t • v, s ξ⟫ ∂μ₀ = Real.exp (A (η₀ + t • v))) :
    ∫ ξ, Real.exp (t * ⟪v, s ξ⟫) ∂(expFamilyMeasure μ₀ h s A η₀) =
      Real.exp (A (η₀ + t • v) - A η₀) := by
  rw [expFamilyMeasure_def, integral_withDensity_eq_integral_toReal_smul₀ hmeas₀.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun ξ ↦ (ENNReal.ofReal (expFamilyPDFReal h s A η₀ ξ)).toReal •
      Real.exp (t * ⟪v, s ξ⟫)) =ᵐ[μ₀]
        fun ξ ↦ (h ξ * Real.exp ⟪η₀ + t • v, s ξ⟫) * Real.exp (-A η₀) := by
    filter_upwards [hh_nonneg] with ξ hξ
    rw [ENNReal.toReal_ofReal (expFamilyPDFReal_nonneg s A η₀ hξ), smul_eq_mul,
      expFamilyPDFReal_apply, mul_assoc, ← Real.exp_add, inner_add_left, real_inner_smul_left,
      show ⟪η₀, s ξ⟫ - A η₀ + t * ⟪v, s ξ⟫ = ⟪η₀, s ξ⟫ + t * ⟪v, s ξ⟫ + (-A η₀) by ring,
      Real.exp_add, mul_assoc]
  rw [integral_congr_ae hcongr, integral_mul_const, hnorm_shift, ← Real.exp_add, sub_eq_add_neg]
end ImplicitFamily
end Measure

private lemma list_prod_expFamilyPDFReal (h : Ξ → ℝ) (s : Ξ → E) (A : E → ℝ) (η : E)
    (data : List Ξ) : (data.map (expFamilyPDFReal h s A η)).prod =
      (data.map h).prod * Real.exp (⟪(data.map s).sum, η⟫ - (data.length : ℝ) * A η) := by
  induction data with
  | nil => simp
  | cons ξ rest ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one, ih, expFamilyPDFReal_apply]
    rw [mul_exp_mul_exp, inner_add_left, real_inner_comm (s ξ) η]; congr 2; ring

section ConjugateMeasure
variable [MeasurableSpace E]
/-- Normalizing constant `Z(τ, ν) = ∫ η, exp (⟪τ, η⟫ - ν * A(η)) ∂μΩ`. -/
noncomputable def conjugateNormalizer (μΩ : Measure E) (A : E → ℝ) (τ : E) (ν : ℝ) : ℝ :=
  ∫ η, Real.exp (⟪τ, η⟫ - ν * A η) ∂μΩ
theorem conjugateNormalizer_def (μΩ : Measure E) (A : E → ℝ) (τ : E) (ν : ℝ) :
    conjugateNormalizer μΩ A τ ν = ∫ η, Real.exp (⟪τ, η⟫ - ν * A η) ∂μΩ := by rfl
@[simp, grind =] theorem conjugateNormalizer_apply (μΩ : Measure E) (A : E → ℝ) (τ : E) (ν : ℝ) :
    conjugateNormalizer μΩ A τ ν = ∫ η, Real.exp (⟪τ, η⟫ - ν * A η) ∂μΩ := by rfl
/-- Non-negativity of `conjugateNormalizer`. -/
theorem conjugateNormalizer_nonneg (μΩ : Measure E) (A : E → ℝ) (τ : E) (ν : ℝ) :
    0 ≤ conjugateNormalizer μΩ A τ ν := integral_nonneg fun _ ↦ (Real.exp_pos _).le
/-- Strict positivity of `conjugateNormalizer` under a non-zero reference measure `μΩ`. -/
theorem conjugateNormalizer_pos {μΩ : Measure E} [NeZero μΩ] {A : E → ℝ} {τ : E} {ν : ℝ}
    (hint : Integrable (fun η ↦ Real.exp (⟪τ, η⟫ - ν * A η)) μΩ) :
    0 < conjugateNormalizer μΩ A τ ν := integral_exp_pos hint
/-- Real conjugate density `π(η | τ, ν) = Z(τ, ν)⁻¹ * exp (⟪τ, η⟫ - ν * A(η))`. -/
noncomputable def conjugatePDFReal (μΩ : Measure E) (A : E → ℝ) (τ : E) (ν : ℝ) (η : E) : ℝ :=
  (conjugateNormalizer μΩ A τ ν)⁻¹ * Real.exp (⟪τ, η⟫ - ν * A η)
theorem conjugatePDFReal_def (μΩ : Measure E) (A : E → ℝ) (τ : E) (ν : ℝ) :
    conjugatePDFReal μΩ A τ ν =
      fun η ↦ (conjugateNormalizer μΩ A τ ν)⁻¹ * Real.exp (⟪τ, η⟫ - ν * A η) := by rfl
@[simp, grind =] theorem conjugatePDFReal_apply (μΩ : Measure E) (A : E → ℝ) (τ : E) (ν : ℝ)
    (η : E) : conjugatePDFReal μΩ A τ ν η =
      (conjugateNormalizer μΩ A τ ν)⁻¹ * Real.exp (⟪τ, η⟫ - ν * A η) := by rfl
/-- Non-negativity of `conjugatePDFReal`. -/
theorem conjugatePDFReal_nonneg (μΩ : Measure E) (A : E → ℝ) (τ : E) (ν : ℝ) (η : E) :
    0 ≤ conjugatePDFReal μΩ A τ ν η :=
  mul_nonneg (inv_nonneg.mpr (conjugateNormalizer_nonneg μΩ A τ ν)) (Real.exp_pos _).le
/-- Strict positivity of `conjugatePDFReal` when `0 < conjugateNormalizer μΩ A τ ν`. -/
theorem conjugatePDFReal_pos {μΩ : Measure E} {A : E → ℝ} {τ : E} {ν : ℝ}
    (hZ : 0 < conjugateNormalizer μΩ A τ ν) (η : E) : 0 < conjugatePDFReal μΩ A τ ν η :=
  mul_pos (inv_pos.mpr hZ) (Real.exp_pos _)
/-- Normalization `∫ η, conjugatePDFReal μΩ A τ ν η ∂μΩ = 1` when `0 < Z(τ, ν)`. -/
theorem integral_conjugatePDFReal_eq_one {μΩ : Measure E} {A : E → ℝ} {τ : E} {ν : ℝ}
    (hZ : 0 < conjugateNormalizer μΩ A τ ν) : ∫ η, conjugatePDFReal μΩ A τ ν η ∂μΩ = 1 := by
  simp only [conjugatePDFReal_apply]; rw [integral_const_mul, ← conjugateNormalizer_apply]
  exact inv_mul_cancel₀ hZ.ne'
/-- Conjugate prior or posterior measure on `E` with reference measure `μΩ` and `(τ, ν)`. -/
noncomputable def conjugateMeasure (μΩ : Measure E) (A : E → ℝ) (τ : E) (ν : ℝ) : Measure E :=
  μΩ.withDensity (fun η ↦ ENNReal.ofReal (conjugatePDFReal μΩ A τ ν η))
theorem conjugateMeasure_def (μΩ : Measure E) (A : E → ℝ) (τ : E) (ν : ℝ) :
    conjugateMeasure μΩ A τ ν =
      μΩ.withDensity (fun η ↦ ENNReal.ofReal (conjugatePDFReal μΩ A τ ν η)) := by rfl
@[simp, grind =] theorem conjugateMeasure_apply (μΩ : Measure E) (A : E → ℝ) (τ : E) (ν : ℝ)
    {S : Set E} (hS : MeasurableSet S) : conjugateMeasure μΩ A τ ν S =
      ∫⁻ η in S, ENNReal.ofReal (conjugatePDFReal μΩ A τ ν η) ∂μΩ := withDensity_apply _ hS
/-- Probability normalization of `conjugateMeasure μΩ A τ ν` when `0 < conjugateNormalizer`. -/
theorem isProbabilityMeasure_conjugateMeasure {μΩ : Measure E} {A : E → ℝ} {τ : E} {ν : ℝ}
    (hint : Integrable (fun η ↦ Real.exp (⟪τ, η⟫ - ν * A η)) μΩ)
    (hZ : 0 < conjugateNormalizer μΩ A τ ν) :
    IsProbabilityMeasure (conjugateMeasure μΩ A τ ν) := by
  constructor; rw [conjugateMeasure_apply μΩ A τ ν MeasurableSet.univ, Measure.restrict_univ]
  have hint_pdf : Integrable (conjugatePDFReal μΩ A τ ν) μΩ :=
    conjugatePDFReal_def μΩ A τ ν ▸ hint.const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint_pdf
    (ae_of_all _ (conjugatePDFReal_nonneg μΩ A τ ν)),
    integral_conjugatePDFReal_eq_one hZ, ENNReal.ofReal_one]
/-- Integration against `conjugateMeasure μΩ A τ ν` as a normalized integral against `μΩ`. -/
theorem integral_conjugateMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μΩ : Measure E} {A : E → ℝ} {τ : E} {ν : ℝ}
    (hmeas : AEMeasurable (fun η ↦ Real.exp (⟪τ, η⟫ - ν * A η)) μΩ) (g : E → F) :
    ∫ η, g η ∂(conjugateMeasure μΩ A τ ν) =
      (conjugateNormalizer μΩ A τ ν)⁻¹ • ∫ η, Real.exp (⟪τ, η⟫ - ν * A η) • g η ∂μΩ := by
  have hpdf : AEMeasurable (fun η ↦ ENNReal.ofReal (conjugatePDFReal μΩ A τ ν η)) μΩ := by
    simp only [conjugatePDFReal_apply]; exact (hmeas.const_mul _).ennreal_ofReal
  rw [conjugateMeasure_def, integral_withDensity_eq_integral_toReal_smul₀ hpdf
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun η ↦ (ENNReal.ofReal (conjugatePDFReal μΩ A τ ν η)).toReal • g η) =
      fun η ↦ (conjugateNormalizer μΩ A τ ν)⁻¹ • (Real.exp (⟪τ, η⟫ - ν * A η) • g η) := by
    ext η; rw [ENNReal.toReal_ofReal (conjugatePDFReal_nonneg μΩ A τ ν η),
      conjugatePDFReal_apply, mul_smul]
  rw [hcongr, integral_smul]
/-- **Exact Bayesian conjugate posterior density factorization (`List` version)**. -/
theorem conjugatePDFReal_mul_prod_expFamilyPDFReal_list (μΩ : Measure E) (h : Ξ → ℝ)
    (s : Ξ → E) (A : E → ℝ) (τ₀ : E) (ν₀ : ℝ) (data : List Ξ) (η : E) :
    conjugatePDFReal μΩ A τ₀ ν₀ η * (data.map (expFamilyPDFReal h s A η)).prod =
      (data.map h).prod * (conjugateNormalizer μΩ A τ₀ ν₀)⁻¹ *
        Real.exp (⟪posteriorTau s τ₀ data, η⟫ - posteriorNu ν₀ data.length * A η) := by
  rw [conjugatePDFReal_apply, list_prod_expFamilyPDFReal, posteriorTau_def, posteriorNu_def,
    mul_exp_mul_exp, mul_comm (conjugateNormalizer μΩ A τ₀ ν₀)⁻¹, inner_add_left]; congr 2; ring
/-- **Normalized conjugate posterior density recovery (`List` version)**. -/
theorem conjugatePDFReal_posterior_eq_normalized_joint_list (μΩ : Measure E) (h : Ξ → ℝ)
    (s : Ξ → E) (A : E → ℝ) (τ₀ : E) (ν₀ : ℝ) (data : List Ξ) (η : E)
    (hZ₀ : conjugateNormalizer μΩ A τ₀ ν₀ ≠ 0) (hh : (data.map h).prod ≠ 0) :
    (conjugateNormalizer μΩ A τ₀ ν₀ / ((data.map h).prod *
        conjugateNormalizer μΩ A (posteriorTau s τ₀ data) (posteriorNu ν₀ data.length))) *
      (conjugatePDFReal μΩ A τ₀ ν₀ η * (data.map (expFamilyPDFReal h s A η)).prod) =
      conjugatePDFReal μΩ A (posteriorTau s τ₀ data) (posteriorNu ν₀ data.length) η := by
  rw [conjugatePDFReal_mul_prod_expFamilyPDFReal_list, conjugatePDFReal_apply]
  field_simp [hZ₀, hh]
/-- **Exact Bayesian conjugate posterior density factorization (`Fin n` version)**. -/
theorem conjugatePDFReal_mul_prod_expFamilyPDFReal_fin (μΩ : Measure E) (h : Ξ → ℝ)
    (s : Ξ → E) (A : E → ℝ) (τ₀ : E) (ν₀ : ℝ) {n : ℕ} (data : Fin n → Ξ) (η : E) :
    conjugatePDFReal μΩ A τ₀ ν₀ η * (∏ i : Fin n, expFamilyPDFReal h s A η (data i)) =
      (∏ i : Fin n, h (data i)) * (conjugateNormalizer μΩ A τ₀ ν₀)⁻¹ *
        Real.exp (⟪posteriorTauFin s τ₀ data, η⟫ - posteriorNu ν₀ n * A η) := by
  simp only [conjugatePDFReal_apply, expFamilyPDFReal_apply, Finset.prod_mul_distrib,
    ← Real.exp_sum, posteriorTauFin_def, posteriorNu_def, inner_add_left, sum_inner]
  rw [mul_exp_mul_exp, mul_comm (conjugateNormalizer μΩ A τ₀ ν₀)⁻¹]; congr 2
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    show (∑ i : Fin n, ⟪η, s (data i)⟫) = ∑ i : Fin n, ⟪s (data i), η⟫ from
      Finset.sum_congr rfl fun i _ ↦ real_inner_comm (s (data i)) η]; ring
end ConjugateMeasure
end ExponentialFamilyAndConjugatePrior

/-! ### 2. Expected KL divergence, excess log-partition gap, and Leibniz differentiation -/

section PointwiseExpFamilyKL
variable {Ξ E : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ₀ : Measure Ξ} [SigmaFinite μ₀] {h : Ξ → ℝ} {s : Ξ → E} {A : E → ℝ}
/-- Radon–Nikodym derivative of `expFamilyMeasure μ₀ h s A η` with respect to `μ₀`. -/
theorem rnDeriv_expFamilyMeasure {η : E} (hmeas : AEMeasurable (expFamilyPDFReal h s A η) μ₀) :
    (expFamilyMeasure μ₀ h s A η).rnDeriv μ₀ =ᵐ[μ₀]
      fun ξ ↦ ENNReal.ofReal (expFamilyPDFReal h s A η ξ) :=
  Measure.rnDeriv_withDensity₀ μ₀ hmeas.ennreal_ofReal
/-- **Log-likelihood ratio between two members of a natural exponential family**. -/
theorem llr_expFamilyMeasure_ae (η₁ η₂ : E) (hmeas₁ : AEMeasurable (expFamilyPDFReal h s A η₁) μ₀)
    (hmeas₂ : AEMeasurable (expFamilyPDFReal h s A η₂) μ₀) (hh_pos : ∀ᵐ ξ ∂μ₀, 0 < h ξ) :
    llr (expFamilyMeasure μ₀ h s A η₁) (expFamilyMeasure μ₀ h s A η₂) =ᵐ[μ₀]
      fun ξ ↦ ⟪η₁ - η₂, s ξ⟫ - (A η₁ - A η₂) := by
  have hdiv := (absolutelyContinuous_expFamilyMeasure hmeas₂ hh_pos).ae_le (Measure.rnDeriv_eq_div
    (expFamilyMeasure_absolutelyContinuous μ₀ h s A η₁)
    (expFamilyMeasure_absolutelyContinuous μ₀ h s A η₂))
  filter_upwards [hdiv, rnDeriv_expFamilyMeasure hmeas₁, rnDeriv_expFamilyMeasure hmeas₂,
    hh_pos] with ξ hξ h₁ h₂ hh
  rw [llr, hξ, h₁, h₂, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (expFamilyPDFReal_pos s A η₁ hh).le,
    ENNReal.toReal_ofReal (expFamilyPDFReal_pos s A η₂ hh).le,
    expFamilyPDFReal_div s A η₁ η₂ hh, Real.log_exp]
/-- **Pointwise KL divergence shift identity in a natural exponential family**. -/
theorem toReal_klDiv_expFamilyMeasure_eq [CompleteSpace E] {Q : Measure Ξ}
    [IsProbabilityMeasure Q] (η ηhat : E)
    [IsProbabilityMeasure (expFamilyMeasure μ₀ h s A η)]
    [IsProbabilityMeasure (expFamilyMeasure μ₀ h s A ηhat)]
    (hmeas_η : AEMeasurable (expFamilyPDFReal h s A η) μ₀)
    (hmeas_ηhat : AEMeasurable (expFamilyPDFReal h s A ηhat) μ₀) (hh_pos : ∀ᵐ ξ ∂μ₀, 0 < h ξ)
    (hkl_ηhat : klDiv Q (expFamilyMeasure μ₀ h s A ηhat) ≠ ∞) (hs_int : Integrable s Q) :
    klDiv Q (expFamilyMeasure μ₀ h s A η) ≠ ∞ ∧ (klDiv Q (expFamilyMeasure μ₀ h s A η)).toReal =
      (klDiv Q (expFamilyMeasure μ₀ h s A ηhat)).toReal +
        ⟪ηhat - η, ∫ ξ, s ξ ∂Q⟫ + (A η - A ηhat) := by
  obtain ⟨hQ_ac_ηhat, hllr_ηhat_int⟩ := klDiv_ne_top_iff.mp hkl_ηhat
  have hQ_ac_μ₀ := hQ_ac_ηhat.trans (expFamilyMeasure_absolutelyContinuous μ₀ h s A ηhat)
  have hQ_ac_η := hQ_ac_μ₀.trans (absolutelyContinuous_expFamilyMeasure hmeas_η hh_pos)
  have hllr_eq : llr Q (expFamilyMeasure μ₀ h s A η) =ᵐ[Q]
      fun ξ ↦ (llr Q (expFamilyMeasure μ₀ h s A ηhat) ξ + ⟪ηhat - η, s ξ⟫) + (A η - A ηhat) := by
    filter_upwards [(TauCeti.llr_add_llr hQ_ac_ηhat hQ_ac_η).symm,
      hQ_ac_μ₀.ae_le (llr_expFamilyMeasure_ae ηhat η hmeas_ηhat hmeas_η hh_pos)] with ξ h1 h2
    rw [h1, Pi.add_apply, h2]; ring
  have hinner_int : Integrable (fun ξ ↦ ⟪ηhat - η, s ξ⟫) Q :=
    (innerSL ℝ (ηhat - η)).integrable_comp hs_int
  have hllr_η_int := (integrable_congr hllr_eq).mpr
    ((hllr_ηhat_int.fun_add hinner_int).fun_add (integrable_const (A η - A ηhat)))
  refine ⟨klDiv_ne_top hQ_ac_η hllr_η_int, ?_⟩
  rw [toReal_klDiv_of_measure_eq hQ_ac_η (by simp),
    toReal_klDiv_of_measure_eq hQ_ac_ηhat (by simp), integral_congr_ae hllr_eq,
    integral_add (hllr_ηhat_int.fun_add hinner_int) (integrable_const _),
    integral_add hllr_ηhat_int hinner_int, integral_const, probReal_univ, smul_eq_mul, one_mul]
  congr 1; congr 1; exact (innerSL ℝ (ηhat - η)).integral_comp_comm hs_int
/-- **Closed-form KL divergence between two members of a natural exponential family**. -/
theorem toReal_klDiv_expFamilyMeasure_self [CompleteSpace E] (η₁ η₂ : E)
    [IsProbabilityMeasure (expFamilyMeasure μ₀ h s A η₁)]
    [IsProbabilityMeasure (expFamilyMeasure μ₀ h s A η₂)]
    (hmeas₁ : AEMeasurable (expFamilyPDFReal h s A η₁) μ₀)
    (hmeas₂ : AEMeasurable (expFamilyPDFReal h s A η₂) μ₀) (hh_pos : ∀ᵐ ξ ∂μ₀, 0 < h ξ)
    (hs_int : Integrable s (expFamilyMeasure μ₀ h s A η₁)) :
    klDiv (expFamilyMeasure μ₀ h s A η₁) (expFamilyMeasure μ₀ h s A η₂) ≠ ∞ ∧
      (klDiv (expFamilyMeasure μ₀ h s A η₁) (expFamilyMeasure μ₀ h s A η₂)).toReal =
        A η₂ - A η₁ + ⟪η₁ - η₂, ∫ ξ, s ξ ∂(expFamilyMeasure μ₀ h s A η₁)⟫ := by
  have h := toReal_klDiv_expFamilyMeasure_eq (Q := expFamilyMeasure μ₀ h s A η₁)
    η₂ η₁ hmeas₂ hmeas₁ hh_pos (by simp) hs_int
  refine ⟨h.1, ?_⟩; rw [h.2, klDiv_self, ENNReal.toReal_zero, zero_add]; ring
private lemma hasFDerivAt_exp_inner_sub (A : E → ℝ) (ν : ℝ) (η τ : E) :
    HasFDerivAt (fun τ' : E ↦ Real.exp (⟪τ', η⟫ - ν * A η))
      (innerSL ℝ (Real.exp (⟪τ, η⟫ - ν * A η) • η)) τ := by
  have hlin : HasFDerivAt (fun τ' : E ↦ ⟪τ', η⟫) (innerSL ℝ η) τ :=
    (show (fun τ' : E ↦ ⟪τ', η⟫) = ⇑(innerSL ℝ η) by ext; simp [real_inner_comm]) ▸
      (innerSL ℝ η).hasFDerivAt
  have hexp := (show HasFDerivAt (fun τ' ↦ ⟪τ', η⟫ - ν * A η) (innerSL ℝ η) τ by
    simpa using hlin.sub_const (ν * A η)).exp
  rwa [← (innerSL ℝ).map_smul] at hexp
private lemma norm_innerSL_le (v : E) : ‖innerSL ℝ v‖ ≤ ‖v‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun u ↦ by
    simpa [innerSL_apply_apply] using abs_real_inner_le_norm v u
private lemma hasDerivAt_exp_inner_sub_nu (A : E → ℝ) (τ η : E) (ν : ℝ) :
    HasDerivAt (fun ν' : ℝ ↦ Real.exp (⟪τ, η⟫ - ν' * A η))
      (-(Real.exp (⟪τ, η⟫ - ν * A η) * A η)) ν := by
  simpa [mul_neg] using ((hasDerivAt_const ν ⟪τ, η⟫).fun_sub
    ((hasDerivAt_id ν).mul_const (A η))).exp
end PointwiseExpFamilyKL

section ExpectedKLDivergence
variable {Θ Ξ E : Type*} [MeasurableSpace Θ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Reparameterized posterior mean natural parameter `η̂ = ∫ θ, ηOf(θ) ∂ρ`. -/
noncomputable def expectedNatParamMap (ρ : Measure Θ) (ηOf : Θ → E) : E := ∫ θ, ηOf θ ∂ρ
theorem expectedNatParamMap_def (ρ : Measure Θ) (ηOf : Θ → E) :
    expectedNatParamMap ρ ηOf = ∫ θ, ηOf θ ∂ρ := by rfl
/-- Reparameterized excess log-partition gap `G = (∫ θ, A(ηOf(θ)) ∂ρ) - A(∫ θ, ηOf(θ) ∂ρ)`. -/
noncomputable def expectedLogPartitionGapMap (ρ : Measure Θ) (ηOf : Θ → E) (A : E → ℝ) : ℝ :=
  (∫ θ, A (ηOf θ) ∂ρ) - A (expectedNatParamMap ρ ηOf)
theorem expectedLogPartitionGapMap_def (ρ : Measure Θ) (ηOf : Θ → E) (A : E → ℝ) :
    expectedLogPartitionGapMap ρ ηOf A =
      (∫ θ, A (ηOf θ) ∂ρ) - A (expectedNatParamMap ρ ηOf) := by rfl
/-- **Non-negativity of `expectedLogPartitionGapMap` via Jensen's inequality**. -/
theorem expectedLogPartitionGapMap_nonneg [CompleteSpace E]
    {ρ : Measure Θ} [IsProbabilityMeasure ρ] {ηOf : Θ → E} {Ω : Set E} {A : E → ℝ}
    (hA_conv : ConvexOn ℝ Ω A) (hA_cont : ContinuousOn A Ω) (hΩ_closed : IsClosed Ω)
    (hΩ_ae : ∀ᵐ θ ∂ρ, ηOf θ ∈ Ω) (hη_int : Integrable ηOf ρ)
    (hA_int : Integrable (A ∘ ηOf) ρ) : 0 ≤ expectedLogPartitionGapMap ρ ηOf A := by
  rw [expectedLogPartitionGapMap_def, expectedNatParamMap_def, sub_nonneg]
  exact hA_conv.map_integral_le hA_cont hΩ_closed hΩ_ae hη_int hA_int
private lemma klDiv_reparam_aux [MeasurableSpace Ξ] [CompleteSpace E]
    {μ₀ : Measure Ξ} [SigmaFinite μ₀] {h : Ξ → ℝ} {s : Ξ → E} {A : E → ℝ}
    {P : Θ → Measure Ξ} {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {ρ : Measure Θ} [IsProbabilityMeasure ρ] {ηOf : Θ → E}
    [IsProbabilityMeasure (expFamilyMeasure μ₀ h s A (expectedNatParamMap ρ ηOf))]
    (hP_ae : ∀ᵐ θ ∂ρ, P θ = expFamilyMeasure μ₀ h s A (ηOf θ))
    (hprob_ae : ∀ᵐ θ ∂ρ, IsProbabilityMeasure (expFamilyMeasure μ₀ h s A (ηOf θ)))
    (hmeas_ηhat : AEMeasurable (expFamilyPDFReal h s A (expectedNatParamMap ρ ηOf)) μ₀)
    (hmeas_ae : ∀ᵐ θ ∂ρ, AEMeasurable (expFamilyPDFReal h s A (ηOf θ)) μ₀)
    (hh_pos : ∀ᵐ ξ ∂μ₀, 0 < h ξ)
    (hkl_ηhat : klDiv Q (expFamilyMeasure μ₀ h s A (expectedNatParamMap ρ ηOf)) ≠ ∞)
    (hs_int : Integrable s Q) (hη_int : Integrable ηOf ρ)
    (hA_int : Integrable (fun θ ↦ A (ηOf θ)) ρ) :
    (∀ᵐ θ ∂ρ, klDiv Q (P θ) ≠ ∞) ∧ AEMeasurable (fun θ ↦ klDiv Q (P θ)) ρ ∧
      Integrable (fun θ ↦ (klDiv Q (P θ)).toReal) ρ ∧
      ∫ θ, (klDiv Q (P θ)).toReal ∂ρ =
        (klDiv Q (expFamilyMeasure μ₀ h s A (expectedNatParamMap ρ ηOf))).toReal +
          expectedLogPartitionGapMap ρ ηOf A := by
  let ηhat := expectedNatParamMap ρ ηOf
  let g : Θ → ℝ := fun θ ↦ ((klDiv Q (expFamilyMeasure μ₀ h s A ηhat)).toReal +
    ⟪ηhat - ηOf θ, ∫ ξ, s ξ ∂Q⟫) + (A (ηOf θ) - A ηhat)
  have hae : ∀ᵐ θ ∂ρ, klDiv Q (P θ) ≠ ∞ ∧ (klDiv Q (P θ)).toReal = g θ := by
    filter_upwards [hP_ae, hprob_ae, hmeas_ae] with θ hP hprob hmeas
    exact hP ▸
      toReal_klDiv_expFamilyMeasure_eq (ηOf θ) ηhat hmeas hmeas_ηhat hh_pos hkl_ηhat hs_int
  have hsub_int : Integrable (fun θ ↦ ηhat - ηOf θ) ρ := (integrable_const ηhat).sub hη_int
  have hcomm : (fun θ ↦ ⟪ηhat - ηOf θ, ∫ ξ, s ξ ∂Q⟫) =
      fun θ ↦ (innerSL ℝ (∫ ξ, s ξ ∂Q)) (ηhat - ηOf θ) := by ext θ; simp [real_inner_comm]
  have hlin_int : Integrable (fun θ ↦ ⟪ηhat - ηOf θ, ∫ ξ, s ξ ∂Q⟫) ρ :=
    hcomm ▸ (innerSL ℝ (∫ ξ, s ξ ∂Q)).integrable_comp hsub_int
  have hA_sub : Integrable (fun θ ↦ A (ηOf θ) - A ηhat) ρ := hA_int.sub (integrable_const _)
  have hg_int : Integrable g ρ := ((integrable_const _).fun_add hlin_int).fun_add hA_sub
  have hlin_zero : ∫ θ, ⟪ηhat - ηOf θ, ∫ ξ, s ξ ∂Q⟫ ∂ρ = 0 := by
    rw [hcomm, (innerSL ℝ (∫ ξ, s ξ ∂Q)).integral_comp_comm hsub_int,
      integral_sub (integrable_const ηhat) hη_int, integral_const, probReal_univ, one_smul]
    change ⟪∫ ξ, s ξ ∂Q, ηhat - expectedNatParamMap ρ ηOf⟫ = 0; rw [sub_self, inner_zero_right]
  have hofReal : (fun θ ↦ ENNReal.ofReal (g θ)) =ᵐ[ρ] fun θ ↦ klDiv Q (P θ) :=
    hae.mono fun _ ⟨hfin, heq⟩ ↦ by dsimp only; rw [← heq, ENNReal.ofReal_toReal hfin]
  refine ⟨hae.mono fun _ h ↦ h.1, (hg_int.aemeasurable.ennreal_ofReal).congr hofReal,
    (integrable_congr (hae.mono fun _ h ↦ h.2)).mpr hg_int, ?_⟩
  rw [integral_congr_ae (hae.mono fun _ h ↦ h.2),
    integral_add ((integrable_const _).fun_add hlin_int) hA_sub,
    integral_add (integrable_const _) hlin_int, integral_sub hA_int (integrable_const _),
    integral_const, integral_const, probReal_univ, smul_eq_mul, smul_eq_mul, one_mul, one_mul,
    hlin_zero, add_zero, ← expectedLogPartitionGapMap_def]
/-- **Reparameterized posterior-expected KL divergence decomposition**. -/
theorem integral_toReal_klDiv_reparam [MeasurableSpace Ξ] [CompleteSpace E]
    {μ₀ : Measure Ξ} [SigmaFinite μ₀] {h : Ξ → ℝ} {s : Ξ → E} {A : E → ℝ}
    {P : Θ → Measure Ξ} {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {ρ : Measure Θ} [IsProbabilityMeasure ρ] {ηOf : Θ → E}
    [IsProbabilityMeasure (expFamilyMeasure μ₀ h s A (expectedNatParamMap ρ ηOf))]
    (hP_ae : ∀ᵐ θ ∂ρ, P θ = expFamilyMeasure μ₀ h s A (ηOf θ))
    (hprob_ae : ∀ᵐ θ ∂ρ, IsProbabilityMeasure (expFamilyMeasure μ₀ h s A (ηOf θ)))
    (hmeas_ηhat : AEMeasurable (expFamilyPDFReal h s A (expectedNatParamMap ρ ηOf)) μ₀)
    (hmeas_ae : ∀ᵐ θ ∂ρ, AEMeasurable (expFamilyPDFReal h s A (ηOf θ)) μ₀)
    (hh_pos : ∀ᵐ ξ ∂μ₀, 0 < h ξ)
    (hkl_ηhat : klDiv Q (expFamilyMeasure μ₀ h s A (expectedNatParamMap ρ ηOf)) ≠ ∞)
    (hs_int : Integrable s Q) (hη_int : Integrable ηOf ρ)
    (hA_int : Integrable (fun θ ↦ A (ηOf θ)) ρ) :
    ∫ θ, (klDiv Q (P θ)).toReal ∂ρ =
      (klDiv Q (expFamilyMeasure μ₀ h s A (expectedNatParamMap ρ ηOf))).toReal +
        expectedLogPartitionGapMap ρ ηOf A :=
  (klDiv_reparam_aux hP_ae hprob_ae hmeas_ηhat hmeas_ae hh_pos hkl_ηhat hs_int hη_int
    hA_int).2.2.2

section CanonicalNatParam
variable [MeasurableSpace E]
/-- Posterior mean natural parameter `η̂ = ∫ η, η ∂μ_post`. -/
noncomputable def expectedNatParam (μ_post : Measure E) : E := ∫ η, η ∂μ_post
theorem expectedNatParam_def (μ_post : Measure E) :
    expectedNatParam μ_post = ∫ η, η ∂μ_post := by rfl
@[simp, grind =] theorem expectedNatParamMap_id (μ_post : Measure E) :
    expectedNatParamMap μ_post (id : E → E) = expectedNatParam μ_post := by rfl
/-- Posterior excess log-partition gap `G(τ, ν) = (∫ η, A(η) ∂μ_post) - A(∫ η, η ∂μ_post)`. -/
noncomputable def expectedLogPartitionGap (μ_post : Measure E) (A : E → ℝ) : ℝ :=
  (∫ η, A η ∂μ_post) - A (expectedNatParam μ_post)
theorem expectedLogPartitionGap_def (μ_post : Measure E) (A : E → ℝ) :
    expectedLogPartitionGap μ_post A = (∫ η, A η ∂μ_post) - A (expectedNatParam μ_post) := by rfl
@[simp, grind =] theorem expectedLogPartitionGapMap_id (μ_post : Measure E) (A : E → ℝ) :
    expectedLogPartitionGapMap μ_post (id : E → E) A = expectedLogPartitionGap μ_post A := by rfl
/-- Minimum tolerance level `ε_min(n) = G(τ, ν)` required for a non-empty `basPE`. -/
noncomputable def minTolerancePE (μ_post : Measure E) (A : E → ℝ) : ℝ :=
  expectedLogPartitionGap μ_post A
theorem minTolerancePE_def (μ_post : Measure E) (A : E → ℝ) :
    minTolerancePE μ_post A = expectedLogPartitionGap μ_post A := by rfl
/-- **Posterior-expected log-likelihood decomposition**:
`∫ η, log p(ξ | η) ∂μ_post = log p(ξ | η̂) - expectedLogPartitionGap μ_post A`. -/
theorem integral_log_expFamilyPDFReal [CompleteSpace E] {μ_post : Measure E}
    [IsProbabilityMeasure μ_post] {h : Ξ → ℝ} (s : Ξ → E) (A : E → ℝ) {ξ : Ξ} (hh : 0 < h ξ)
    (hη_int : Integrable (id : E → E) μ_post) (hA_int : Integrable A μ_post) :
    ∫ η, Real.log (expFamilyPDFReal h s A η ξ) ∂μ_post =
      Real.log (expFamilyPDFReal h s A (expectedNatParam μ_post) ξ) -
        expectedLogPartitionGap μ_post A := by
  have hinner : (fun η ↦ ⟪η, s ξ⟫) = fun η ↦ (innerSL ℝ (s ξ)) (id η) := by
    ext η; simp [real_inner_comm]
  have hinner_int : Integrable (fun η ↦ ⟪η, s ξ⟫) μ_post :=
    hinner ▸ (innerSL ℝ (s ξ)).integrable_comp hη_int
  have hcongr : (fun η ↦ Real.log (expFamilyPDFReal h s A η ξ)) =
      fun η ↦ (Real.log (h ξ) + ⟪η, s ξ⟫) - A η := by ext η; exact log_expFamilyPDFReal s A η hh
  rw [hcongr, integral_sub ((integrable_const _).fun_add hinner_int) hA_int,
    integral_add (integrable_const _) hinner_int, integral_const, probReal_univ, one_smul, hinner,
    (innerSL ℝ (s ξ)).integral_comp_comm hη_int, innerSL_apply_apply, real_inner_comm _ (s ξ)]
  change Real.log (h ξ) + ⟪expectedNatParam μ_post, s ξ⟫ - ∫ η, A η ∂μ_post = _
  rw [log_expFamilyPDFReal s A _ hh, expectedLogPartitionGap_def]; ring

section LeibnizTau
variable [CompleteSpace E] {μΩ : Measure E} {A : E → ℝ} {τ : E} {ν : ℝ} {s : Set E}
  {bound : E → ℝ} (hs : s ∈ 𝓝 τ)
  (hF_meas : ∀ᶠ τ' in 𝓝 τ, AEStronglyMeasurable (fun η ↦ Real.exp (⟪τ', η⟫ - ν * A η)) μΩ)
  (hF_int : Integrable (fun η ↦ Real.exp (⟪τ, η⟫ - ν * A η)) μΩ)
  (hF'_meas : AEStronglyMeasurable (fun η ↦ Real.exp (⟪τ, η⟫ - ν * A η) • η) μΩ)
  (h_bound : ∀ᵐ η ∂μΩ, ∀ τ' ∈ s, Real.exp (⟪τ', η⟫ - ν * A η) * ‖η‖ ≤ bound η)
  (hbound_int : Integrable bound μΩ)
include hs hF_meas hF_int hF'_meas h_bound hbound_int
/-- **Leibniz differentiation of `conjugateNormalizer` with respect to `τ`**. -/
theorem hasFDerivAt_conjugateNormalizer_tau :
    HasFDerivAt (fun τ' ↦ conjugateNormalizer μΩ A τ' ν)
      (innerSL ℝ (∫ η, Real.exp (⟪τ, η⟫ - ν * A η) • η ∂μΩ)) τ := by
  let F' : E → E → E →L[ℝ] ℝ := fun τ' η ↦ innerSL ℝ (Real.exp (⟪τ', η⟫ - ν * A η) • η)
  have hF'_meas' := (innerSL ℝ).continuous.comp_aestronglyMeasurable hF'_meas
  have h_bound' : ∀ᵐ η ∂μΩ, ∀ τ' ∈ s, ‖F' τ' η‖ ≤ bound η := h_bound.mono fun η hη τ' hτ' ↦
    (norm_innerSL_le _).trans (by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]; exact hη τ' hτ')
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le hs hF_meas hF_int hF'_meas'
    h_bound' hbound_int (ae_of_all _ fun η τ' _ ↦ hasFDerivAt_exp_inner_sub A ν η τ')
  have hint_vec : Integrable (fun η ↦ Real.exp (⟪τ, η⟫ - ν * A η) • η) μΩ :=
    hbound_int.mono' hF'_meas <| h_bound.mono fun η hη ↦ by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]; exact hη τ (mem_of_mem_nhds hs)
  rwa [← (innerSL ℝ).integral_comp_comm hint_vec]
/-- **Log-partition `τ`-gradient identity**: `∇_τ (-log Z(τ, ν)) = -⟪η̂, ·⟫`. -/
theorem hasFDerivAt_neg_log_conjugateNormalizer_tau (hZ : 0 < conjugateNormalizer μΩ A τ ν) :
    HasFDerivAt (fun τ' ↦ -Real.log (conjugateNormalizer μΩ A τ' ν))
      (-innerSL ℝ (expectedNatParam (conjugateMeasure μΩ A τ ν))) τ := by
  have hlog := ((hasFDerivAt_conjugateNormalizer_tau hs hF_meas hF_int hF'_meas h_bound
    hbound_int).log hZ.ne').neg
  have hexp : expectedNatParam (conjugateMeasure μΩ A τ ν) =
      (conjugateNormalizer μΩ A τ ν)⁻¹ • ∫ η, Real.exp (⟪τ, η⟫ - ν * A η) • η ∂μΩ :=
    integral_conjugateMeasure hF_int.1.aemeasurable id
  rwa [hexp, (innerSL ℝ).map_smul]
end LeibnizTau

section LeibnizNu
variable {μΩ : Measure E} {A : E → ℝ} {τ : E} {ν : ℝ} {s : Set ℝ} {bound : E → ℝ} (hs : s ∈ 𝓝 ν)
  (hF_meas : ∀ᶠ ν' in 𝓝 ν, AEStronglyMeasurable (fun η ↦ Real.exp (⟪τ, η⟫ - ν' * A η)) μΩ)
  (hF_int : Integrable (fun η ↦ Real.exp (⟪τ, η⟫ - ν * A η)) μΩ)
  (hF'_meas : AEStronglyMeasurable (fun η ↦ -(Real.exp (⟪τ, η⟫ - ν * A η) * A η)) μΩ)
  (h_bound : ∀ᵐ η ∂μΩ, ∀ ν' ∈ s, Real.exp (⟪τ, η⟫ - ν' * A η) * |A η| ≤ bound η)
  (hbound_int : Integrable bound μΩ)
include hs hF_meas hF_int hF'_meas h_bound hbound_int
/-- **Leibniz differentiation of `conjugateNormalizer` with respect to `ν`**. -/
theorem hasDerivAt_conjugateNormalizer_nu :
    HasDerivAt (fun ν' ↦ conjugateNormalizer μΩ A τ ν')
      (∫ η, -(Real.exp (⟪τ, η⟫ - ν * A η) * A η) ∂μΩ) ν := by
  have h_bound' : ∀ᵐ η ∂μΩ, ∀ ν' ∈ s, ‖-(Real.exp (⟪τ, η⟫ - ν' * A η) * A η)‖ ≤ bound η :=
    h_bound.mono fun η hη ν' hν' ↦ by
      rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]; exact hη ν' hν'
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas h_bound'
    hbound_int (ae_of_all _ fun η ν' _ ↦ hasDerivAt_exp_inner_sub_nu A τ η ν')).2
/-- **Log-partition `ν`-derivative identity**: `∂_ν (-log Z(τ, ν)) = ∫ η, A(η) ∂μ_post`. -/
theorem hasDerivAt_neg_log_conjugateNormalizer_nu (hZ : 0 < conjugateNormalizer μΩ A τ ν) :
    HasDerivAt (fun ν' ↦ -Real.log (conjugateNormalizer μΩ A τ ν'))
      (∫ η, A η ∂(conjugateMeasure μΩ A τ ν)) ν := by
  have hlog := ((hasDerivAt_conjugateNormalizer_nu hs hF_meas hF_int hF'_meas h_bound
    hbound_int).log hZ.ne').neg
  have hA_eq : ∫ η, A η ∂(conjugateMeasure μΩ A τ ν) =
      -((∫ η, -(Real.exp (⟪τ, η⟫ - ν * A η) * A η) ∂μΩ) / conjugateNormalizer μΩ A τ ν) := by
    rw [integral_conjugateMeasure hF_int.1.aemeasurable A, integral_neg, neg_div, neg_neg,
      div_eq_inv_mul, smul_eq_mul]; rfl
  rwa [hA_eq]
/-- Representation `G(τ, ν) = deriv (fun ν' ↦ -log Z(τ, ν')) ν - A(η̂)`. -/
theorem expectedLogPartitionGap_eq_deriv_sub (hZ : 0 < conjugateNormalizer μΩ A τ ν) :
    expectedLogPartitionGap (conjugateMeasure μΩ A τ ν) A =
      deriv (fun ν' ↦ -Real.log (conjugateNormalizer μΩ A τ ν')) ν -
        A (expectedNatParam (conjugateMeasure μΩ A τ ν)) := by
  rw [expectedLogPartitionGap_def,
    (hasDerivAt_neg_log_conjugateNormalizer_nu hs hF_meas hF_int hF'_meas h_bound
      hbound_int hZ).deriv]
end LeibnizNu

/-- **Non-negativity of `expectedLogPartitionGap` via Jensen's inequality**. -/
theorem expectedLogPartitionGap_nonneg [CompleteSpace E]
    {μ_post : Measure E} [IsProbabilityMeasure μ_post] {Ω : Set E} {A : E → ℝ}
    (hA_conv : ConvexOn ℝ Ω A) (hA_cont : ContinuousOn A Ω) (hΩ_closed : IsClosed Ω)
    (hΩ_ae : ∀ᵐ η ∂μ_post, η ∈ Ω) (hη_int : Integrable (id : E → E) μ_post)
    (hA_int : Integrable A μ_post) : 0 ≤ expectedLogPartitionGap μ_post A :=
  expectedLogPartitionGapMap_nonneg hA_conv hA_cont hΩ_closed hΩ_ae hη_int hA_int
/-- Specialization of `expectedLogPartitionGap_nonneg` when `A` is convex and continuous. -/
theorem expectedLogPartitionGap_nonneg_univ [CompleteSpace E]
    {μ_post : Measure E} [IsProbabilityMeasure μ_post] {A : E → ℝ}
    (hA_conv : ConvexOn ℝ Set.univ A) (hA_cont : Continuous A)
    (hη_int : Integrable (id : E → E) μ_post) (hA_int : Integrable A μ_post) :
    0 ≤ expectedLogPartitionGap μ_post A :=
  expectedLogPartitionGap_nonneg hA_conv hA_cont.continuousOn isClosed_univ
    (ae_of_all _ fun _ ↦ mem_univ _) hη_int hA_int

section CanonicalBochnerExpectedKL
variable [MeasurableSpace Ξ] [CompleteSpace E] {μ₀ : Measure Ξ} [SigmaFinite μ₀] {h : Ξ → ℝ}
  {s : Ξ → E} {A : E → ℝ} {Q : Measure Ξ} [IsProbabilityMeasure Q] {μ_post : Measure E}
  [IsProbabilityMeasure μ_post]
  [IsProbabilityMeasure (expFamilyMeasure μ₀ h s A (expectedNatParam μ_post))]
  (hprob_ae : ∀ᵐ η ∂μ_post, IsProbabilityMeasure (expFamilyMeasure μ₀ h s A η))
  (hmeas_ηhat : AEMeasurable (expFamilyPDFReal h s A (expectedNatParam μ_post)) μ₀)
  (hmeas_ae : ∀ᵐ η ∂μ_post, AEMeasurable (expFamilyPDFReal h s A η) μ₀)
  (hh_pos : ∀ᵐ ξ ∂μ₀, 0 < h ξ)
  (hkl_ηhat : klDiv Q (expFamilyMeasure μ₀ h s A (expectedNatParam μ_post)) ≠ ∞)
  (hs_int : Integrable s Q) (hη_int : Integrable (id : E → E) μ_post)
  (hA_int : Integrable A μ_post)
include hprob_ae hmeas_ηhat hmeas_ae hh_pos hkl_ηhat hs_int hη_int hA_int
/-- **Exact posterior-expected KL divergence decomposition in the exponential family**. -/
theorem integral_toReal_klDiv_expFamilyMeasure :
    ∫ η, (klDiv Q (expFamilyMeasure μ₀ h s A η)).toReal ∂μ_post =
      (klDiv Q (expFamilyMeasure μ₀ h s A (expectedNatParam μ_post))).toReal +
        expectedLogPartitionGap μ_post A := by
  have : IsProbabilityMeasure (expFamilyMeasure μ₀ h s A (expectedNatParamMap μ_post id)) := by
    rwa [expectedNatParamMap_id]
  exact integral_toReal_klDiv_reparam (ηOf := id) (ae_of_all _ fun _ ↦ rfl) hprob_ae hmeas_ηhat
    hmeas_ae hh_pos hkl_ηhat hs_int hη_int hA_int
/-- **Minimum tolerance lower bound**: `expectedLogPartitionGap μ_post A ≤ ∫ (klDiv Q P_η)`. -/
theorem expected_kl_ge_gap : expectedLogPartitionGap μ_post A ≤
    ∫ η, (klDiv Q (expFamilyMeasure μ₀ h s A η)).toReal ∂μ_post := by
  rw [integral_toReal_klDiv_expFamilyMeasure hprob_ae hmeas_ηhat hmeas_ae hh_pos
    hkl_ηhat hs_int hη_int hA_int]
  linarith [ENNReal.toReal_nonneg
    (a := klDiv Q (expFamilyMeasure μ₀ h s A (expectedNatParam μ_post)))]
/-- **Equality characterization for the minimum tolerance lower bound**. -/
theorem expected_kl_eq_gap_iff :
    ∫ η, (klDiv Q (expFamilyMeasure μ₀ h s A η)).toReal ∂μ_post =
        expectedLogPartitionGap μ_post A ↔
      Q = expFamilyMeasure μ₀ h s A (expectedNatParam μ_post) := by
  rw [integral_toReal_klDiv_expFamilyMeasure hprob_ae hmeas_ηhat hmeas_ae hh_pos
    hkl_ηhat hs_int hη_int hA_int, add_eq_right,
    ENNReal.toReal_eq_zero_iff, or_iff_left hkl_ηhat, klDiv_eq_zero_iff]
end CanonicalBochnerExpectedKL
end CanonicalNatParam
end ExpectedKLDivergence

/-! ### 3. Orlicz integrability, KL-ball reduction of `basPE`, and well-specified tolerance -/

section CanonicalKLBallEquivalence
variable {Θ Ξ E : Type*} [MeasurableSpace Θ] [MeasurableSpace Ξ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ₀ : Measure Ξ} {h : Ξ → ℝ} {s : Ξ → E} {A : E → ℝ} {Ω : Set E}
/-- **Exponential moment integrability along a natural-parameter perturbation**. -/
theorem integrable_exp_mul_inner_expFamilyMeasure {η₀ v : E} {t : ℝ}
    (hh_nonneg : ∀ᵐ ξ ∂μ₀, 0 ≤ h ξ) (hint₀ : Integrable (fun ξ ↦ h ξ * Real.exp ⟪η₀, s ξ⟫) μ₀)
    (hnorm_shift : ∫ ξ, h ξ * Real.exp ⟪η₀ + t • v, s ξ⟫ ∂μ₀ = Real.exp (A (η₀ + t • v))) :
    Integrable (fun ξ ↦ Real.exp (t * ⟪v, s ξ⟫)) (expFamilyMeasure μ₀ h s A η₀) :=
  Integrable.of_integral_ne_zero <| by
    rw [integral_exp_mul_inner_expFamilyMeasure (aemeasurable_expFamilyPDFReal_of_integrable A
      hint₀) hh_nonneg hnorm_shift]
    exact (Real.exp_pos _).ne'

section OpenDomainIntegrability
variable {η₀ : E} (hΩ : IsOpen Ω) (hη₀ : η₀ ∈ Ω) (hh_nonneg : ∀ᵐ ξ ∂μ₀, 0 ≤ h ξ)
  (hΩ_int : ∀ η ∈ Ω, Integrable (fun ξ ↦ h ξ * Real.exp ⟪η, s ξ⟫) μ₀)
  (hΩ_norm : ∀ η ∈ Ω, ∫ ξ, h ξ * Real.exp ⟪η, s ξ⟫ ∂μ₀ = Real.exp (A η))
include hΩ hη₀ hh_nonneg hΩ_int hΩ_norm
/-- **Finite MGF property on an open natural-parameter domain** for `(x, ξ) ↦ ⟪c(x), s(ξ)⟫`. -/
theorem hasFiniteMGF_inner_expFamilyMeasure {X : Type*} (c : X → E) :
    HasFiniteMGF (expFamilyMeasure μ₀ h s A η₀) (fun x ξ ↦ ⟪c x, s ξ⟫) := by
  rw [hasFiniteMGF_def]; intro x
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΩ η₀ hη₀
  let t : ℝ := (r / 2) / (‖c x‖ + 1)
  have ht_pos : 0 < t := div_pos (half_pos hr_pos) (by positivity)
  have hmem : η₀ + t • c x ∈ Ω := hr_sub <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_pos.le]
    calc t * ‖c x‖ < t * (‖c x‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) ht_pos
      _ = r / 2 := div_mul_cancel₀ _ (by positivity)
      _ < r := half_lt_self hr_pos
  exact ⟨t, ht_pos,
    integrable_exp_mul_inner_expFamilyMeasure hh_nonneg (hΩ_int η₀ hη₀) (hΩ_norm _ hmem)⟩
/-- **Automatic Orlicz integrability of the sufficient statistic on an open parameter domain**. -/
theorem integrable_suffStat_of_klDiv_expFamilyMeasure_ne_top [FiniteDimensional ℝ E]
    {Q : Measure Ξ} [IsFiniteMeasure Q] (hkl : klDiv Q (expFamilyMeasure μ₀ h s A η₀) ≠ ∞) :
    Integrable s Q := by
  have : IsProbabilityMeasure (expFamilyMeasure μ₀ h s A η₀) :=
    isProbabilityMeasure_expFamilyMeasure hh_nonneg (hΩ_int η₀ hη₀) (hΩ_norm η₀ hη₀)
  let b := stdOrthonormalBasis ℝ E
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΩ η₀ hη₀
  have hδ : 0 < r / 2 := half_pos hr_pos
  have hcoord (i : Fin (Module.finrank ℝ E)) : Integrable (fun ξ ↦ ⟪b i, s ξ⟫) Q := by
    have hmem (ε : ℝ) (hε : |ε| = r / 2) : η₀ + ε • b i ∈ Ω := hr_sub <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hε,
        b.norm_eq_one, mul_one]; exact half_lt_self hr_pos
    exact integrable_of_klDiv_ne_top_of_integrable_exp_pos_neg hkl hδ
      (integrable_exp_mul_inner_expFamilyMeasure hh_nonneg (hΩ_int η₀ hη₀)
        (hΩ_norm _ (hmem (r / 2) (abs_of_pos hδ))))
      (integrable_exp_mul_inner_expFamilyMeasure hh_nonneg (hΩ_int η₀ hη₀)
        (hΩ_norm _ (hmem (-(r / 2)) (by rw [abs_neg, abs_of_pos hδ]))))
  simpa only [b.sum_repr'] using
    integrable_finsetSum Finset.univ fun i _ ↦ (hcoord i).smul_const (b i)
/-- Every `expFamilyMeasure` at `η₀` in an open domain `Ω` has `Integrable s`. -/
theorem integrable_suffStat_expFamilyMeasure [FiniteDimensional ℝ E] :
    Integrable s (expFamilyMeasure μ₀ h s A η₀) := by
  have : IsProbabilityMeasure (expFamilyMeasure μ₀ h s A η₀) :=
    isProbabilityMeasure_expFamilyMeasure hh_nonneg (hΩ_int η₀ hη₀) (hΩ_norm η₀ hη₀)
  exact integrable_suffStat_of_klDiv_expFamilyMeasure_ne_top hΩ hη₀ hh_nonneg hΩ_int hΩ_norm
    (by simp)
end OpenDomainIntegrability

section ReparamExpectedKLAndBasPE
variable [FiniteDimensional ℝ E] [SigmaFinite μ₀] (hΩ : IsOpen Ω) (hh_pos : ∀ᵐ ξ ∂μ₀, 0 < h ξ)
  (hΩ_int : ∀ η ∈ Ω, Integrable (fun ξ ↦ h ξ * Real.exp ⟪η, s ξ⟫) μ₀)
  (hΩ_norm : ∀ η ∈ Ω, ∫ ξ, h ξ * Real.exp ⟪η, s ξ⟫ ∂μ₀ = Real.exp (A η))

section WithReparamPosterior
variable {P : Kernel Θ Ξ} {ρ : Measure Θ} [IsProbabilityMeasure ρ] {ηOf : Θ → E}
  (hP : ∀ᵐ θ ∂ρ, P θ = expFamilyMeasure μ₀ h s A (ηOf θ))
  (hΩ_ae : ∀ᵐ θ ∂ρ, ηOf θ ∈ Ω) (hη : Integrable ηOf ρ)
  (hA : Integrable (fun θ ↦ A (ηOf θ)) ρ) (hηhat : expectedNatParamMap ρ ηOf ∈ Ω)
include hΩ hh_pos hΩ_int hΩ_norm hP hΩ_ae hη hA hηhat
private lemma expectedKL_ne_top_and_eq_of_klDiv_ne_top {Q : Measure Ξ} [IsProbabilityMeasure Q]
    (hkl : klDiv Q (expFamilyMeasure μ₀ h s A (expectedNatParamMap ρ ηOf)) ≠ ∞) :
    expectedKL P ρ Q ≠ ∞ ∧ expectedKLReal P ρ Q =
      (klDiv Q (expFamilyMeasure μ₀ h s A (expectedNatParamMap ρ ηOf))).toReal +
        expectedLogPartitionGapMap ρ ηOf A := by
  let ηhat := expectedNatParamMap ρ ηOf
  have hh_nn : ∀ᵐ ξ ∂μ₀, 0 ≤ h ξ := hh_pos.mono fun _ hξ ↦ hξ.le
  have : IsProbabilityMeasure (expFamilyMeasure μ₀ h s A ηhat) :=
    isProbabilityMeasure_expFamilyMeasure hh_nn (hΩ_int ηhat hηhat) (hΩ_norm ηhat hηhat)
  obtain ⟨hfin_ae, hmeas, hint, heq⟩ := klDiv_reparam_aux hP
    (hΩ_ae.mono fun _ hθ ↦
      isProbabilityMeasure_expFamilyMeasure hh_nn (hΩ_int _ hθ) (hΩ_norm _ hθ))
    (aemeasurable_expFamilyPDFReal_of_integrable A (hΩ_int ηhat hηhat))
    (hΩ_ae.mono fun _ hθ ↦ aemeasurable_expFamilyPDFReal_of_integrable A (hΩ_int _ hθ)) hh_pos hkl
    (integrable_suffStat_of_klDiv_expFamilyMeasure_ne_top hΩ hηhat hh_nn hΩ_int hΩ_norm hkl) hη hA
  obtain ⟨hne, hreal⟩ := expectedKL_ne_top_and_eq_integral hmeas hfin_ae hint
  exact ⟨hne, hreal.trans heq⟩
/-- **Equivalence of finite `expectedKL` and finite nominal KL in the exponential family**. -/
theorem expectedKL_ne_top_iff_of_expFamily {Q : Measure Ξ} [IsProbabilityMeasure Q] :
    expectedKL P ρ Q ≠ ∞ ↔
      klDiv Q (expFamilyMeasure μ₀ h s A (expectedNatParamMap ρ ηOf)) ≠ ∞ := by
  refine ⟨fun hfin ↦ ?_, fun hkl ↦ (expectedKL_ne_top_and_eq_of_klDiv_ne_top hΩ hh_pos hΩ_int
    hΩ_norm hP hΩ_ae hη hA hηhat hkl).1⟩
  have ⟨θ₀, hP₀, hθ₀_Ω, hkl₀⟩ : ∃ θ₀, P θ₀ = expFamilyMeasure μ₀ h s A (ηOf θ₀) ∧
      ηOf θ₀ ∈ Ω ∧ klDiv Q (P θ₀) ≠ ∞ := by
    by_contra hnone; push Not at hnone
    have htop : ∀ᵐ θ ∂ρ, klDiv Q (P θ) = ∞ := by
      filter_upwards [hP, hΩ_ae] with θ hPθ hθ using hnone θ hPθ hθ
    exact hfin (by
      rw [expectedKL_def, lintegral_congr_ae htop, lintegral_const, measure_univ, mul_one])
  rw [hP₀] at hkl₀
  have hh_nn : ∀ᵐ ξ ∂μ₀, 0 ≤ h ξ := hh_pos.mono fun _ hξ ↦ hξ.le
  have : IsProbabilityMeasure (expFamilyMeasure μ₀ h s A (ηOf θ₀)) :=
    isProbabilityMeasure_expFamilyMeasure hh_nn (hΩ_int _ hθ₀_Ω) (hΩ_norm _ hθ₀_Ω)
  have : IsProbabilityMeasure (expFamilyMeasure μ₀ h s A (expectedNatParamMap ρ ηOf)) :=
    isProbabilityMeasure_expFamilyMeasure hh_nn (hΩ_int _ hηhat) (hΩ_norm _ hηhat)
  exact (toReal_klDiv_expFamilyMeasure_eq (expectedNatParamMap ρ ηOf) (ηOf θ₀)
    (aemeasurable_expFamilyPDFReal_of_integrable A (hΩ_int _ hηhat))
    (aemeasurable_expFamilyPDFReal_of_integrable A (hΩ_int _ hθ₀_Ω)) hh_pos hkl₀
    (integrable_suffStat_of_klDiv_expFamilyMeasure_ne_top hΩ hθ₀_Ω hh_nn hΩ_int hΩ_norm hkl₀)).1
/-- **Closed-form decomposition of `expectedKLReal` in the exponential family**. -/
theorem expectedKLReal_eq_of_expFamily {Q : Measure Ξ} [IsProbabilityMeasure Q]
    (hkl : klDiv Q (expFamilyMeasure μ₀ h s A (expectedNatParamMap ρ ηOf)) ≠ ∞) :
    expectedKLReal P ρ Q =
      (klDiv Q (expFamilyMeasure μ₀ h s A (expectedNatParamMap ρ ηOf))).toReal +
        expectedLogPartitionGapMap ρ ηOf A :=
  (expectedKL_ne_top_and_eq_of_klDiv_ne_top hΩ hh_pos hΩ_int hΩ_norm hP hΩ_ae hη hA hηhat hkl).2
/-- **Exact equivalence between `basPE` and `klBall` for reparameterized exponential
families**. -/
theorem basPE_eq_klBall_of_expFamily (ε : ℝ) :
    basPE P ρ ε = klBall (expFamilyMeasure μ₀ h s A (expectedNatParamMap ρ ηOf))
      (ε - expectedLogPartitionGapMap ρ ηOf A) := by
  ext Q; rw [mem_basPE_iff, mem_klBall_iff]; refine and_congr_right fun hQ ↦ ?_
  have hiff := expectedKL_ne_top_iff_of_expFamily (Q := Q) hΩ hh_pos hΩ_int hΩ_norm hP hΩ_ae hη
    hA hηhat
  refine ⟨fun ⟨hfin, hle⟩ ↦ ?_, fun ⟨hkl, hle⟩ ↦ ?_⟩
  · have hkl := hiff.mp hfin
    exact ⟨hkl, le_sub_iff_add_le.mpr
      (expectedKLReal_eq_of_expFamily (Q := Q) hΩ hh_pos hΩ_int hΩ_norm hP hΩ_ae hη hA hηhat hkl ▸
        hle)⟩
  · exact ⟨hiff.mpr hkl,
      (expectedKLReal_eq_of_expFamily (Q := Q) hΩ hh_pos hΩ_int hΩ_norm hP hΩ_ae hη hA hηhat
        hkl).symm ▸ le_sub_iff_add_le.mp hle⟩
/-- **Worst-case risk reduction for reparameterized exponential families**. -/
theorem basPERisk_eq_worstCaseRisk_klBall_of_expFamily (ε : ℝ) (L : Ξ → ℝ) :
    basPERisk P ρ ε L = worstCaseRisk
      (klBall (expFamilyMeasure μ₀ h s A (expectedNatParamMap ρ ηOf))
        (ε - expectedLogPartitionGapMap ρ ηOf A)) L := by
  rw [basPERisk_def,
    basPE_eq_klBall_of_expFamily hΩ hh_pos hΩ_int hΩ_norm hP hΩ_ae hη hA hηhat ε]
/-- **Well-specified optimal tolerance level `epsStarPE` for reparameterized exponential
families**. -/
theorem epsStarPE_eq_of_expFamily {η_star : E} (hη_star : η_star ∈ Ω) :
    expectedKL P ρ (expFamilyMeasure μ₀ h s A η_star) ≠ ∞ ∧
      epsStarPE P ρ (expFamilyMeasure μ₀ h s A η_star) =
        (klDiv (expFamilyMeasure μ₀ h s A η_star)
            (expFamilyMeasure μ₀ h s A (expectedNatParamMap ρ ηOf))).toReal +
          expectedLogPartitionGapMap ρ ηOf A ∧
      epsStarPE P ρ (expFamilyMeasure μ₀ h s A η_star) =
        A (expectedNatParamMap ρ ηOf) - A η_star +
          ⟪η_star - expectedNatParamMap ρ ηOf, ∫ ξ, s ξ ∂(expFamilyMeasure μ₀ h s A η_star)⟫ +
          expectedLogPartitionGapMap ρ ηOf A := by
  let ηhat := expectedNatParamMap ρ ηOf
  have hh_nn : ∀ᵐ ξ ∂μ₀, 0 ≤ h ξ := hh_pos.mono fun _ hξ ↦ hξ.le
  have : IsProbabilityMeasure (expFamilyMeasure μ₀ h s A η_star) :=
    isProbabilityMeasure_expFamilyMeasure hh_nn (hΩ_int _ hη_star) (hΩ_norm _ hη_star)
  have : IsProbabilityMeasure (expFamilyMeasure μ₀ h s A ηhat) :=
    isProbabilityMeasure_expFamilyMeasure hh_nn (hΩ_int _ hηhat) (hΩ_norm _ hηhat)
  obtain ⟨hkl_ne, hkl_eq⟩ := toReal_klDiv_expFamilyMeasure_self η_star ηhat
    (aemeasurable_expFamilyPDFReal_of_integrable A (hΩ_int _ hη_star))
    (aemeasurable_expFamilyPDFReal_of_integrable A (hΩ_int _ hηhat)) hh_pos
    (integrable_suffStat_expFamilyMeasure hΩ hη_star hh_nn hΩ_int hΩ_norm)
  obtain ⟨hfin, hexp_eq⟩ := expectedKL_ne_top_and_eq_of_klDiv_ne_top hΩ hh_pos hΩ_int hΩ_norm
    hP hΩ_ae hη hA hηhat hkl_ne
  rw [epsStarPE_def]; exact ⟨hfin, hexp_eq, by rw [hexp_eq, hkl_eq]⟩
/-- **Two-sided out-of-sample risk chain in the well-specified exponential family**. -/
theorem trueDGP_risk_le_basPERisk_le_basPPRisk_of_expFamily
    [MeasurableSpace.CountableOrCountablyGenerated Θ Ξ] [IsMarkovKernel P]
    {η_star : E} (hη_star : η_star ∈ Ω) {ε : ℝ}
    (hε : epsStarPE P ρ (expFamilyMeasure μ₀ h s A η_star) ≤ ε) {L : Ξ → ℝ}
    (hbdd : BddAbove ((fun Q : Measure Ξ ↦ ∫ ξ, L ξ ∂Q) '' basPP P ρ ε)) :
    ∫ ξ, L ξ ∂(expFamilyMeasure μ₀ h s A η_star) ≤ basPERisk P ρ ε L ∧
      basPERisk P ρ ε L ≤ basPPRisk P ρ ε L := by
  have : IsProbabilityMeasure (expFamilyMeasure μ₀ h s A η_star) :=
    isProbabilityMeasure_expFamilyMeasure (hh_pos.mono fun _ hξ ↦ hξ.le)
      (hΩ_int _ hη_star) (hΩ_norm _ hη_star)
  exact trueDGP_risk_le_basPERisk_le_basPPRisk
    (epsStarPE_eq_of_expFamily hΩ hh_pos hΩ_int hΩ_norm hP hΩ_ae hη hA hηhat hη_star).1 hε hbdd
end WithReparamPosterior

section ExpFamilyKernelSpecialization
variable [MeasurableSpace E]
  (hf : Measurable (Function.uncurry fun η ξ ↦ ENNReal.ofReal (expFamilyPDFReal h s A η ξ)))
  {μ_post : Measure E} [IsProbabilityMeasure μ_post]
  (hΩ_ae : ∀ᵐ η ∂μ_post, η ∈ Ω) (hη : Integrable (id : E → E) μ_post)
  (hA : Integrable A μ_post) (hηhat : expectedNatParam μ_post ∈ Ω)
include hΩ hf hh_pos hΩ_int hΩ_norm hΩ_ae hη hA hηhat
/-- **Equivalence of finite `expectedKL` and finite nominal KL for `expFamilyKernel`**. -/
theorem expectedKL_expFamilyKernel_ne_top_iff {Q : Measure Ξ} [IsProbabilityMeasure Q] :
    expectedKL (expFamilyKernel μ₀ h s A) μ_post Q ≠ ∞ ↔
      klDiv Q (expFamilyMeasure μ₀ h s A (expectedNatParam μ_post)) ≠ ∞ :=
  expectedKL_ne_top_iff_of_expFamily (ηOf := id) hΩ hh_pos hΩ_int hΩ_norm
    (ae_of_all _ (expFamilyKernel_apply μ₀ hf)) hΩ_ae hη hA hηhat
/-- **Closed-form decomposition of `expectedKLReal` for `expFamilyKernel`**. -/
theorem expectedKLReal_expFamilyKernel_eq {Q : Measure Ξ} [IsProbabilityMeasure Q]
    (hkl : klDiv Q (expFamilyMeasure μ₀ h s A (expectedNatParam μ_post)) ≠ ∞) :
    expectedKLReal (expFamilyKernel μ₀ h s A) μ_post Q =
      (klDiv Q (expFamilyMeasure μ₀ h s A (expectedNatParam μ_post))).toReal +
        expectedLogPartitionGap μ_post A :=
  expectedKLReal_eq_of_expFamily (ηOf := id) hΩ hh_pos hΩ_int hΩ_norm
    (ae_of_all _ (expFamilyKernel_apply μ₀ hf)) hΩ_ae hη hA hηhat hkl
/-- **Exact KL-ball reduction of `basPE` for `expFamilyKernel`**. -/
theorem basPE_expFamilyKernel_eq_klBall (ε : ℝ) :
    basPE (expFamilyKernel μ₀ h s A) μ_post ε =
      klBall (expFamilyMeasure μ₀ h s A (expectedNatParam μ_post))
        (ε - expectedLogPartitionGap μ_post A) :=
  basPE_eq_klBall_of_expFamily (ηOf := id) hΩ hh_pos hΩ_int hΩ_norm
    (ae_of_all _ (expFamilyKernel_apply μ₀ hf)) hΩ_ae hη hA hηhat ε
/-- When `ε < expectedLogPartitionGap μ_post A`, `basPE` is empty. -/
theorem basPE_expFamilyKernel_eq_empty_of_lt {ε : ℝ} (hε : ε < expectedLogPartitionGap μ_post A) :
    basPE (expFamilyKernel μ₀ h s A) μ_post ε = ∅ := by
  rw [basPE_expFamilyKernel_eq_klBall hΩ hh_pos hΩ_int hΩ_norm hf hΩ_ae hη hA hηhat ε,
    klBall_empty_of_lt_zero _ (sub_lt_zero.mpr hε)]
/-- At `ε = expectedLogPartitionGap μ_post A`, `basPE` collapses to `{P_{η̂}}`. -/
theorem basPE_expFamilyKernel_eq_singleton_of_eq :
    basPE (expFamilyKernel μ₀ h s A) μ_post (expectedLogPartitionGap μ_post A) =
      {expFamilyMeasure μ₀ h s A (expectedNatParam μ_post)} := by
  have : IsProbabilityMeasure (expFamilyMeasure μ₀ h s A (expectedNatParam μ_post)) :=
    isProbabilityMeasure_expFamilyMeasure (hh_pos.mono fun _ hξ ↦ hξ.le)
      (hΩ_int _ hηhat) (hΩ_norm _ hηhat)
  rw [basPE_expFamilyKernel_eq_klBall hΩ hh_pos hΩ_int hΩ_norm hf hΩ_ae hη hA hηhat,
    sub_self, klBall_zero]
/-- **Worst-case risk reduction of `basPERisk` for `expFamilyKernel`**. -/
theorem basPERisk_expFamilyKernel_eq_worstCaseRisk_klBall (ε : ℝ) (L : Ξ → ℝ) :
    basPERisk (expFamilyKernel μ₀ h s A) μ_post ε L = worstCaseRisk
      (klBall (expFamilyMeasure μ₀ h s A (expectedNatParam μ_post))
        (ε - expectedLogPartitionGap μ_post A)) L :=
  basPERisk_eq_worstCaseRisk_klBall_of_expFamily (ηOf := id) hΩ hh_pos hΩ_int hΩ_norm
    (ae_of_all _ (expFamilyKernel_apply μ₀ hf)) hΩ_ae hη hA hηhat ε L
/-- **Closed-form well-specified optimal tolerance level `epsStarPE` for `expFamilyKernel`**. -/
theorem epsStarPE_expFamilyKernel_wellSpecified {η_star : E} (hη_star : η_star ∈ Ω) :
    expectedKL (expFamilyKernel μ₀ h s A) μ_post (expFamilyMeasure μ₀ h s A η_star) ≠ ∞ ∧
      epsStarPE (expFamilyKernel μ₀ h s A) μ_post (expFamilyMeasure μ₀ h s A η_star) =
        (klDiv (expFamilyMeasure μ₀ h s A η_star)
            (expFamilyMeasure μ₀ h s A (expectedNatParam μ_post))).toReal +
          expectedLogPartitionGap μ_post A ∧
      epsStarPE (expFamilyKernel μ₀ h s A) μ_post (expFamilyMeasure μ₀ h s A η_star) =
        A (expectedNatParam μ_post) - A η_star +
          ⟪η_star - expectedNatParam μ_post, ∫ ξ, s ξ ∂(expFamilyMeasure μ₀ h s A η_star)⟫ +
          expectedLogPartitionGap μ_post A :=
  epsStarPE_eq_of_expFamily (ηOf := id) hΩ hh_pos hΩ_int hΩ_norm
    (ae_of_all _ (expFamilyKernel_apply μ₀ hf)) hΩ_ae hη hA hηhat hη_star
/-- **Out-of-sample risk guarantee in the well-specified exponential family**. -/
theorem integral_trueDGP_le_basPERisk_expFamilyKernel {η_star : E} (hη_star : η_star ∈ Ω) {ε : ℝ}
    (hε : epsStarPE (expFamilyKernel μ₀ h s A) μ_post (expFamilyMeasure μ₀ h s A η_star) ≤ ε)
    {L : Ξ → ℝ} (hbdd : BddAbove ((fun Q : Measure Ξ ↦ ∫ ξ, L ξ ∂Q) ''
      basPE (expFamilyKernel μ₀ h s A) μ_post ε)) :
    expFamilyMeasure μ₀ h s A η_star ∈ basPE (expFamilyKernel μ₀ h s A) μ_post ε ∧
      ∫ ξ, L ξ ∂(expFamilyMeasure μ₀ h s A η_star) ≤
        basPERisk (expFamilyKernel μ₀ h s A) μ_post ε L := by
  have : IsProbabilityMeasure (expFamilyMeasure μ₀ h s A η_star) :=
    isProbabilityMeasure_expFamilyMeasure (hh_pos.mono fun _ hξ ↦ hξ.le)
      (hΩ_int _ hη_star) (hΩ_norm _ hη_star)
  have hfin := (epsStarPE_expFamilyKernel_wellSpecified hΩ hh_pos hΩ_int hΩ_norm hf hΩ_ae hη hA
    hηhat hη_star).1
  exact ⟨mem_basPE_of_epsStarPE_le hfin hε, integral_trueDGP_le_basPERisk hfin hε hbdd⟩
end ExpFamilyKernelSpecialization
end ReparamExpectedKLAndBasPE
end CanonicalKLBallEquivalence

/-! ### 4. Worst-case exponentially tilted distribution and natural-parameter shift -/

section WorstCaseDistributionShift
variable {Ξ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Shifted natural parameter `η* = η̂ + γ⁻¹ • c` under linear sufficient-statistic tilting. -/
noncomputable def tiltedNatParam (ηhat c : E) (γ : ℝ) : E := ηhat + γ⁻¹ • c
theorem tiltedNatParam_def (ηhat c : E) (γ : ℝ) :
    tiltedNatParam ηhat c γ = ηhat + γ⁻¹ • c := by rfl
@[simp, grind =] theorem tiltedNatParam_apply (ηhat c : E) (γ : ℝ) :
    tiltedNatParam ηhat c γ = ηhat + γ⁻¹ • c := by rfl
/-- **Unnormalized worst-case density shift in the exponential family**. -/
theorem expFamilyPDFReal_mul_exp_inner_div (h : Ξ → ℝ) (s : Ξ → E) (A : E → ℝ)
    (ηhat c : E) (γ : ℝ) (ξ : Ξ) :
    expFamilyPDFReal h s A ηhat ξ * Real.exp (⟪c, s ξ⟫ / γ) =
      h ξ * Real.exp (⟪tiltedNatParam ηhat c γ, s ξ⟫ - A ηhat) := by
  rw [expFamilyPDFReal_apply, mul_assoc, ← Real.exp_add, tiltedNatParam_apply,
    inner_add_left, real_inner_smul_left, div_eq_inv_mul]; congr 2; ring
/-- **Normalized worst-case density natural-parameter shift in the exponential family**. -/
theorem expFamilyPDFReal_tilted_shift (h : Ξ → ℝ) (s : Ξ → E) (A : E → ℝ)
    (ηhat c : E) (γ : ℝ) (ξ : Ξ) :
    expFamilyPDFReal h s A ηhat ξ *
        Real.exp (⟪c, s ξ⟫ / γ - (A (tiltedNatParam ηhat c γ) - A ηhat)) =
      expFamilyPDFReal h s A (tiltedNatParam ηhat c γ) ξ := by
  rw [expFamilyPDFReal_apply, expFamilyPDFReal_apply, mul_assoc, ← Real.exp_add,
    tiltedNatParam_apply, inner_add_left, real_inner_smul_left, div_eq_inv_mul]; congr 2; ring

variable [MeasurableSpace Ξ] {μ₀ : Measure Ξ} {h : Ξ → ℝ} {s : Ξ → E} {A : E → ℝ}
/-- **Density representation of `worstCaseTilted` over `expFamilyMeasure` for general `L`**:
`worstCaseTilted P_{η̂} L γ = μ₀.withDensity (fun ξ ↦ ENNReal.ofReal (p̃(ξ) / ∫ p̃ dμ₀))` with
`p̃(ξ) = h(ξ) * exp (⟪η̂, s(ξ)⟫ - A(η̂) + L(ξ) / γ)`. -/
theorem worstCaseTilted_expFamilyMeasure_withDensity {ηhat : E} {L : Ξ → ℝ} {γ : ℝ}
    (hmeas_ηhat : AEMeasurable (expFamilyPDFReal h s A ηhat) μ₀)
    (hL_meas : AEMeasurable (fun ξ ↦ L ξ / γ) μ₀) (hh_nonneg : ∀ᵐ ξ ∂μ₀, 0 ≤ h ξ) :
    worstCaseTilted (expFamilyMeasure μ₀ h s A ηhat) L γ = μ₀.withDensity fun ξ ↦
      ENNReal.ofReal ((h ξ * Real.exp (⟪ηhat, s ξ⟫ - A ηhat + L ξ / γ)) /
        ∫ ξ', h ξ' * Real.exp (⟪ηhat, s ξ'⟫ - A ηhat + L ξ' / γ) ∂μ₀) := by
  rw [worstCaseTilted_def, Measure.tilted, expFamilyMeasure_def,
    integral_withDensity_eq_integral_toReal_smul₀ hmeas_ηhat.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ← withDensity_mul₀ hmeas_ηhat.ennreal_ofReal (hL_meas.exp.div_const _).ennreal_ofReal]
  have hint_eq : ∫ ξ', (ENNReal.ofReal (expFamilyPDFReal h s A ηhat ξ')).toReal •
      Real.exp (L ξ' / γ) ∂μ₀ =
        ∫ ξ', h ξ' * Real.exp (⟪ηhat, s ξ'⟫ - A ηhat + L ξ' / γ) ∂μ₀ :=
    integral_congr_ae <| hh_nonneg.mono fun ξ' hξ' ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (expFamilyPDFReal_nonneg s A ηhat hξ'), smul_eq_mul,
        expFamilyPDFReal_apply, mul_assoc, ← Real.exp_add]
  rw [hint_eq]
  exact withDensity_congr_ae <| hh_nonneg.mono fun ξ hξ ↦ by
    dsimp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (expFamilyPDFReal_nonneg s A ηhat hξ), expFamilyPDFReal_apply,
      Real.exp_add]
    congr 1; ring
/-- **Moment-generating integral of `ξ ↦ ⟪c, s(ξ)⟫ / γ` under `expFamilyMeasure`**. -/
theorem integral_exp_inner_div_expFamilyMeasure {ηhat c : E} {γ : ℝ}
    (hmeas_ηhat : AEMeasurable (expFamilyPDFReal h s A ηhat) μ₀) (hh_nonneg : ∀ᵐ ξ ∂μ₀, 0 ≤ h ξ)
    (hA_shift : ∫ ξ, h ξ * Real.exp ⟪tiltedNatParam ηhat c γ, s ξ⟫ ∂μ₀ =
      Real.exp (A (tiltedNatParam ηhat c γ))) :
    ∫ ξ, Real.exp (⟪c, s ξ⟫ / γ) ∂(expFamilyMeasure μ₀ h s A ηhat) =
      Real.exp (A (tiltedNatParam ηhat c γ) - A ηhat) := by
  simp_rw [div_eq_inv_mul]
  exact integral_exp_mul_inner_expFamilyMeasure hmeas_ηhat hh_nonneg
    (by simpa [tiltedNatParam_apply] using hA_shift)
/-- **Measure-level closure of `expFamilyMeasure` under `Measure.tilted`**. -/
theorem tilted_expFamilyMeasure_eq {ηhat c : E} {γ : ℝ}
    (hmeas_ηhat : AEMeasurable (expFamilyPDFReal h s A ηhat) μ₀)
    (hs_meas : AEMeasurable (fun ξ ↦ ⟪c, s ξ⟫ / γ) μ₀) (hh_nonneg : ∀ᵐ ξ ∂μ₀, 0 ≤ h ξ)
    (hA_shift : ∫ ξ, h ξ * Real.exp ⟪tiltedNatParam ηhat c γ, s ξ⟫ ∂μ₀ =
      Real.exp (A (tiltedNatParam ηhat c γ))) :
    (expFamilyMeasure μ₀ h s A ηhat).tilted (fun ξ ↦ ⟪c, s ξ⟫ / γ) =
      expFamilyMeasure μ₀ h s A (tiltedNatParam ηhat c γ) := by
  rw [Measure.tilted, integral_exp_inner_div_expFamilyMeasure hmeas_ηhat hh_nonneg hA_shift,
    expFamilyMeasure_def, expFamilyMeasure_def,
    ← withDensity_mul₀ hmeas_ηhat.ennreal_ofReal (hs_meas.exp.div_const _).ennreal_ofReal]
  exact withDensity_congr_ae <| hh_nonneg.mono fun ξ hξ ↦ by
    simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (expFamilyPDFReal_nonneg s A ηhat hξ),
      ← Real.exp_sub, expFamilyPDFReal_tilted_shift]
/-- **Closure of the natural exponential family under `worstCaseTilted`**. -/
theorem worstCaseTilted_expFamilyMeasure_eq {ηhat c : E} {γ : ℝ}
    (hmeas_ηhat : AEMeasurable (expFamilyPDFReal h s A ηhat) μ₀)
    (hs_meas : AEMeasurable (fun ξ ↦ ⟪c, s ξ⟫ / γ) μ₀) (hh_nonneg : ∀ᵐ ξ ∂μ₀, 0 ≤ h ξ)
    (hA_shift : ∫ ξ, h ξ * Real.exp ⟪tiltedNatParam ηhat c γ, s ξ⟫ ∂μ₀ =
      Real.exp (A (tiltedNatParam ηhat c γ))) :
    worstCaseTilted (expFamilyMeasure μ₀ h s A ηhat) (fun ξ ↦ ⟪c, s ξ⟫) γ =
      expFamilyMeasure μ₀ h s A (tiltedNatParam ηhat c γ) := by
  rw [worstCaseTilted_def]; exact tilted_expFamilyMeasure_eq hmeas_ηhat hs_meas hh_nonneg hA_shift
end WorstCaseDistributionShift

end Papers.arxiv_2411_16829
