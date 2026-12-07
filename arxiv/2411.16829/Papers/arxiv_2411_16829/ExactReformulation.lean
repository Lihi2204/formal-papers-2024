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

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Papers.arxiv_2411_16829.ExponentialFamily
public import Papers.arxiv_2411_16829.KLDuality

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Exact Single-Stage Dual Reformulation and Closed-Form Gaussian Linear Risk

This module establishes the unconditional exact single-stage Kullback–Leibler dual reformulation
of the posterior-expectation Bayesian Ambiguity Set worst-case risk in natural exponential
families, worst-case exponentially tilted distribution attainment, and closed-form primal and dual
worst-case expected risks for multivariate Gaussian likelihoods with linear objectives from
`arXiv:2411.16829v2` under standard Lean axioms. As in `Defs.lean`, `klDualDomain` restricts dual
multipliers to $\gamma > 0$ rather than $\gamma \ge 0$ (Eq. 14 of `dro_bas.tex`) to avoid Lean's
totalized $L(\xi)/0 = 0$, with the $\gamma = 0$ boundary evaluated via $\gamma \to 0^+$.

## Main declarations

- `Papers.arxiv_2411_16829.basPERisk_eq_sInf_klDualObj_of_expFamily`,
  `Papers.arxiv_2411_16829.basPERisk_eq_sInf_klDualObj_of_expFamily_of_ae_le`,
  `Papers.arxiv_2411_16829.basPERisk_eq_sInf_klDualObj_of_expFamily_of_pos_neg_mgf`,
  `Papers.arxiv_2411_16829.basPERisk_inner_eq_sInf_klDualObj_of_expFamily`,
  `Papers.arxiv_2411_16829.basPERisk_expFamilyKernel_eq_sInf_klDualObj`,
  `Papers.arxiv_2411_16829.basPERisk_expFamilyKernel_eq_sInf_klDualObj_of_ae_le`,
  `Papers.arxiv_2411_16829.basPERisk_expFamilyKernel_inner_eq_sInf_klDualObj`,
  `Papers.arxiv_2411_16829.basPERisk_conjugateMeasure_eq_sInf_klDualObj`,
  `Papers.arxiv_2411_16829.worstCaseTilted_mem_basPE_and_eq_basPERisk`,
  `Papers.arxiv_2411_16829.expFamilyMeasure_tiltedNatParam_mem_basPE_and_eq_basPERisk`.
- `Papers.arxiv_2411_16829.gaussianLinearDualObj`,
  `Papers.arxiv_2411_16829.gaussianLinearOptGamma`,
  `Papers.arxiv_2411_16829.gaussianLinearDualOptValue`,
  `Papers.arxiv_2411_16829.klDualDomain_multivariateGaussian_linear_eq_Ioi`,
  `Papers.arxiv_2411_16829.sInf_klDualObj_multivariateGaussian_linear`,
  `Papers.arxiv_2411_16829.worstCaseRisk_klBall_multivariateGaussian_linear`,
  `Papers.arxiv_2411_16829.worstCaseRisk_klBall_gaussianReal_linear`,
  `Papers.arxiv_2411_16829.basPERisk_multivariateGaussian_linear_eq`,
  `Papers.arxiv_2411_16829.bdroRisk_multivariateGaussian_linear_eq`.

## Source correspondence

- Theorem 3.6 (`\label{thm:exact-reformulation}`,
  Eq. 14) & Appendix B.4: `basPERisk_eq_sInf_klDualObj_of_expFamily`,
  `basPERisk_eq_sInf_klDualObj_of_expFamily_of_ae_le`,
  `basPERisk_eq_sInf_klDualObj_of_expFamily_of_pos_neg_mgf`,
  `basPERisk_inner_eq_sInf_klDualObj_of_expFamily`,
  `basPERisk_expFamilyKernel_eq_sInf_klDualObj`,
  `basPERisk_expFamilyKernel_eq_sInf_klDualObj_of_ae_le`,
  `basPERisk_expFamilyKernel_eq_sInf_klDualObj_of_pos_neg_mgf`,
  `basPERisk_expFamilyKernel_inner_eq_sInf_klDualObj`,
  `basPERisk_conjugateMeasure_eq_sInf_klDualObj`,
  `basPERisk_conjugateMeasure_eq_sInf_klDualObj_of_ae_le`,
  `basPERisk_conjugateMeasure_inner_eq_sInf_klDualObj`.
- Section 3.6 (Worst-case $\mathrm{BAS}$ distribution):
  `worstCaseTilted_mem_basPE_and_eq_basPERisk`,
  `expFamilyMeasure_tiltedNatParam_mem_basPE_and_eq_basPERisk`.
- Section 3.5 & Appendix C (`\label{sec:app:computation}`, Eq. 28):
  `variance_inner_multivariateGaussian`, `map_inner_multivariateGaussian`,
  `mgf_inner_multivariateGaussian`, `cgf_inner_multivariateGaussian`,
  `integral_exp_inner_div_multivariateGaussian`, `integrable_exp_inner_div_multivariateGaussian`,
  `klDualDomain_multivariateGaussian_linear_eq_Ioi`, `gaussianLinearDualObj`,
  `gaussianLinearOptGamma`, `gaussianLinearDualOptValue`,
  `klDualObj_multivariateGaussian_linear_eq`, `klDualObj_gaussianReal_linear_eq`,
  `gaussianLinearDualObj_sub_opt_eq_sq`, `gaussianLinearDualObj_ge`,
  `gaussianLinearDualObj_eq_at_opt`, `gaussianLinearDualObj_eq_opt_iff`,
  `sInf_gaussianLinearDualObj`, `sInf_gaussianLinearDualObj_zero_var`,
  `sInf_gaussianLinearDualObj_zero_eps`, `sInf_gaussianLinearDualObj_of_nonneg`,
  `sInf_klDualObj_multivariateGaussian_linear`,
  `worstCaseRisk_klBall_multivariateGaussian_linear`,
  `worstCaseRisk_klBall_gaussianReal_linear`,
  `basPERisk_eq_of_basPE_eq_klBall_multivariateGaussian`,
  `basPERisk_multivariateGaussian_linear_eq`, `bdroRisk_multivariateGaussian_linear_eq`,
  `bdroRisk_multivariateGaussian_linear_eq_inner_integral`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set TauCeti.Probability
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2411_16829

/-! ### 1. Exact Single-Stage Dual Reformulation of $\mathrm{BAS}_{\mathrm{PE}}$ -/

section ExactSingleStageReformulation
variable {Θ Ξ E X : Type*} [MeasurableSpace Θ] [MeasurableSpace Ξ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {μ₀ : Measure Ξ} [SigmaFinite μ₀] {h : Ξ → ℝ} {s : Ξ → E} {A : E → ℝ} {Ω : Set E}
  (hΩ : IsOpen Ω) (hh_pos : ∀ᵐ ξ ∂μ₀, 0 < h ξ)
  (hΩ_int : ∀ η ∈ Ω, Integrable (fun ξ ↦ h ξ * Real.exp ⟪η, s ξ⟫) μ₀)
  (hΩ_norm : ∀ η ∈ Ω, ∫ ξ, h ξ * Real.exp ⟪η, s ξ⟫ ∂μ₀ = Real.exp (A η))

section WithReparamPosterior
variable {P : Kernel Θ Ξ} {ρ : Measure Θ} [IsProbabilityMeasure ρ] {ηOf : Θ → E}
  (hP : ∀ᵐ θ ∂ρ, P θ = expFamilyMeasure μ₀ h s A (ηOf θ))
  (hΩ_ae : ∀ᵐ θ ∂ρ, ηOf θ ∈ Ω) (hη : Integrable ηOf ρ)
  (hA : Integrable (fun θ ↦ A (ηOf θ)) ρ) (hηhat : expectedNatParamMap ρ ηOf ∈ Ω)
include hΩ hh_pos hΩ_int hΩ_norm hP hΩ_ae hη hA hηhat
/-- **Exact single-stage dual reformulation of $\mathrm{BAS}_{\mathrm{PE}}$ for reparameterized
exponential families** centered at $P_{\hat{\eta}}$ with adjusted radius $\epsilon - G$. -/
theorem basPERisk_eq_sInf_klDualObj_of_expFamily
    {ε : ℝ} (hε : expectedLogPartitionGapMap ρ ηOf A ≤ ε) {f : X → Ξ → ℝ} (x : X)
    (hmgf : HasFiniteMGF (expFamilyMeasure μ₀ h s A (expectedNatParamMap ρ ηOf)) f)
    (hL : ∀ Q ∈ basPE P ρ ε, Integrable (f x) Q) :
    basPERisk P ρ ε (f x) =
      sInf (klDualObj (expFamilyMeasure μ₀ h s A (expectedNatParamMap ρ ηOf))
        (ε - expectedLogPartitionGapMap ρ ηOf A) (f x) ''
        klDualDomain (expFamilyMeasure μ₀ h s A (expectedNatParamMap ρ ηOf)) (f x)) := by
  let ηhat := expectedNatParamMap ρ ηOf
  have hh_nn : ∀ᵐ ξ ∂μ₀, 0 ≤ h ξ := hh_pos.mono fun _ hξ ↦ hξ.le
  have : IsProbabilityMeasure (expFamilyMeasure μ₀ h s A ηhat) :=
    isProbabilityMeasure_expFamilyMeasure hh_nn (hΩ_int ηhat hηhat) (hΩ_norm ηhat hηhat)
  have hbas := basPE_eq_klBall_of_expFamily hΩ hh_pos hΩ_int hΩ_norm hP hΩ_ae hη hA hηhat ε
  rw [basPERisk_eq_worstCaseRisk_klBall_of_expFamily hΩ hh_pos hΩ_int hΩ_norm hP hΩ_ae hη hA
    hηhat ε (f x)]
  rw [hbas] at hL; rw [hasFiniteMGF_def] at hmgf
  exact worstCaseRisk_klBall_eq_sInf_klDualObj (sub_nonneg.mpr hε) hL (hmgf x)
/-- **Exact single-stage $\mathrm{BAS}_{\mathrm{PE}}$ dual reformulation for lower-bounded
losses**, discharging ambiguity-set integrability automatically. -/
theorem basPERisk_eq_sInf_klDualObj_of_expFamily_of_ae_le
    {ε : ℝ} (hε : expectedLogPartitionGapMap ρ ηOf A ≤ ε) {f : X → Ξ → ℝ} (x : X)
    (hmgf : HasFiniteMGF (expFamilyMeasure μ₀ h s A (expectedNatParamMap ρ ηOf)) f)
    (hc : ∃ c : ℝ, ∀ᵐ ξ ∂(expFamilyMeasure μ₀ h s A (expectedNatParamMap ρ ηOf)), c ≤ f x ξ) :
    basPERisk P ρ ε (f x) =
      sInf (klDualObj (expFamilyMeasure μ₀ h s A (expectedNatParamMap ρ ηOf))
        (ε - expectedLogPartitionGapMap ρ ηOf A) (f x) ''
        klDualDomain (expFamilyMeasure μ₀ h s A (expectedNatParamMap ρ ηOf)) (f x)) := by
  let ηhat := expectedNatParamMap ρ ηOf
  have hh_nn : ∀ᵐ ξ ∂μ₀, 0 ≤ h ξ := hh_pos.mono fun _ hξ ↦ hξ.le
  have : IsProbabilityMeasure (expFamilyMeasure μ₀ h s A ηhat) :=
    isProbabilityMeasure_expFamilyMeasure hh_nn (hΩ_int ηhat hηhat) (hΩ_norm ηhat hηhat)
  rw [basPERisk_eq_worstCaseRisk_klBall_of_expFamily hΩ hh_pos hΩ_int hΩ_norm hP hΩ_ae hη hA
    hηhat ε (f x)]
  rw [hasFiniteMGF_def] at hmgf
  exact worstCaseRisk_klBall_eq_sInf_klDualObj_of_ae_le (sub_nonneg.mpr hε) hc (hmgf x)
/-- **Exact single-stage $\mathrm{BAS}_{\mathrm{PE}}$ dual reformulation under two-sided
exponential moments**, discharging ambiguity-set integrability automatically. -/
theorem basPERisk_eq_sInf_klDualObj_of_expFamily_of_pos_neg_mgf
    {ε : ℝ} (hε : expectedLogPartitionGapMap ρ ηOf A ≤ ε) {f : X → Ξ → ℝ} (x : X)
    (hmgf : ∃ δ > 0, Integrable (fun ξ ↦ Real.exp (δ * f x ξ))
        (expFamilyMeasure μ₀ h s A (expectedNatParamMap ρ ηOf)) ∧
      Integrable (fun ξ ↦ Real.exp (-δ * f x ξ))
        (expFamilyMeasure μ₀ h s A (expectedNatParamMap ρ ηOf))) :
    basPERisk P ρ ε (f x) =
      sInf (klDualObj (expFamilyMeasure μ₀ h s A (expectedNatParamMap ρ ηOf))
        (ε - expectedLogPartitionGapMap ρ ηOf A) (f x) ''
        klDualDomain (expFamilyMeasure μ₀ h s A (expectedNatParamMap ρ ηOf)) (f x)) := by
  let ηhat := expectedNatParamMap ρ ηOf
  have hh_nn : ∀ᵐ ξ ∂μ₀, 0 ≤ h ξ := hh_pos.mono fun _ hξ ↦ hξ.le
  have : IsProbabilityMeasure (expFamilyMeasure μ₀ h s A ηhat) :=
    isProbabilityMeasure_expFamilyMeasure hh_nn (hΩ_int ηhat hηhat) (hΩ_norm ηhat hηhat)
  rw [basPERisk_eq_worstCaseRisk_klBall_of_expFamily hΩ hh_pos hΩ_int hΩ_norm hP hΩ_ae hη hA
    hηhat ε (f x)]
  exact worstCaseRisk_klBall_eq_sInf_klDualObj_of_pos_neg_mgf (sub_nonneg.mpr hε) hmgf
/-- **Unconditional exact $\mathrm{BAS}_{\mathrm{PE}}$ dual reformulation for linear
sufficient-statistic losses** `ξ ↦ ⟪c(x), s(ξ)⟫` on an open parameter domain. -/
theorem basPERisk_inner_eq_sInf_klDualObj_of_expFamily
    {ε : ℝ} (hε : expectedLogPartitionGapMap ρ ηOf A ≤ ε) (c : X → E) (x : X) :
    basPERisk P ρ ε (fun ξ ↦ ⟪c x, s ξ⟫) =
      sInf (klDualObj (expFamilyMeasure μ₀ h s A (expectedNatParamMap ρ ηOf))
        (ε - expectedLogPartitionGapMap ρ ηOf A) (fun ξ ↦ ⟪c x, s ξ⟫) ''
        klDualDomain (expFamilyMeasure μ₀ h s A (expectedNatParamMap ρ ηOf))
          (fun ξ ↦ ⟪c x, s ξ⟫)) := by
  let ηhat := expectedNatParamMap ρ ηOf
  have hh_nn : ∀ᵐ ξ ∂μ₀, 0 ≤ h ξ := hh_pos.mono fun _ hξ ↦ hξ.le
  have hbas := basPE_eq_klBall_of_expFamily hΩ hh_pos hΩ_int hΩ_norm hP hΩ_ae hη hA hηhat ε
  refine basPERisk_eq_sInf_klDualObj_of_expFamily hΩ hh_pos hΩ_int hΩ_norm hP hΩ_ae hη hA hηhat
    hε (f := fun y ξ ↦ ⟪c y, s ξ⟫) x
    (hasFiniteMGF_inner_expFamilyMeasure hΩ hηhat hh_nn hΩ_int hΩ_norm c) (fun Q hQ ↦ ?_)
  rw [hbas, mem_klBall_iff] at hQ; obtain ⟨_, hkl, _⟩ := hQ
  exact (innerSL ℝ (c x)).integrable_comp
    (integrable_suffStat_of_klDiv_expFamilyMeasure_ne_top hΩ hηhat hh_nn hΩ_int hΩ_norm hkl)
end WithReparamPosterior

section ExpFamilyKernelAndConjugate
variable [MeasurableSpace E]
  (hf : Measurable (Function.uncurry fun η ξ ↦ ENNReal.ofReal (expFamilyPDFReal h s A η ξ)))

section KernelPosterior
variable {μ_post : Measure E} [IsProbabilityMeasure μ_post]
  (hΩ_ae : ∀ᵐ η ∂μ_post, η ∈ Ω) (hη : Integrable (id : E → E) μ_post)
  (hA : Integrable A μ_post) (hηhat : expectedNatParam μ_post ∈ Ω)
include hΩ hh_pos hΩ_int hΩ_norm hf hΩ_ae hη hA hηhat
/-- **Canonical `expFamilyKernel` exact single-stage dual reformulation** when
`minTolerancePE μ_post A ≤ ε`. -/
theorem basPERisk_expFamilyKernel_eq_sInf_klDualObj
    {ε : ℝ} (hε : minTolerancePE μ_post A ≤ ε) {f : X → Ξ → ℝ} (x : X)
    (hmgf : HasFiniteMGF (expFamilyMeasure μ₀ h s A (expectedNatParam μ_post)) f)
    (hL : ∀ Q ∈ basPE (expFamilyKernel μ₀ h s A) μ_post ε, Integrable (f x) Q) :
    basPERisk (expFamilyKernel μ₀ h s A) μ_post ε (f x) =
      sInf (klDualObj (expFamilyMeasure μ₀ h s A (expectedNatParam μ_post))
        (ε - expectedLogPartitionGap μ_post A) (f x) ''
        klDualDomain (expFamilyMeasure μ₀ h s A (expectedNatParam μ_post)) (f x)) := by
  have hηhat' : expectedNatParamMap μ_post (id : E → E) ∈ Ω := by rwa [expectedNatParamMap_id]
  have hε' : expectedLogPartitionGapMap μ_post (id : E → E) A ≤ ε := by
    rwa [expectedLogPartitionGapMap_id, ← minTolerancePE_def]
  have hmgf' : HasFiniteMGF (expFamilyMeasure μ₀ h s A (expectedNatParamMap μ_post id)) f := by
    rwa [expectedNatParamMap_id]
  rw [← expectedNatParamMap_id, ← expectedLogPartitionGapMap_id]
  exact basPERisk_eq_sInf_klDualObj_of_expFamily (ηOf := id) hΩ hh_pos hΩ_int hΩ_norm
    (ae_of_all _ (expFamilyKernel_apply μ₀ hf)) hΩ_ae hη hA hηhat' hε' x hmgf' hL
/-- **Canonical `expFamilyKernel` exact dual reformulation for lower-bounded losses**. -/
theorem basPERisk_expFamilyKernel_eq_sInf_klDualObj_of_ae_le
    {ε : ℝ} (hε : minTolerancePE μ_post A ≤ ε) {f : X → Ξ → ℝ} (x : X)
    (hmgf : HasFiniteMGF (expFamilyMeasure μ₀ h s A (expectedNatParam μ_post)) f)
    (hc : ∃ c : ℝ, ∀ᵐ ξ ∂(expFamilyMeasure μ₀ h s A (expectedNatParam μ_post)), c ≤ f x ξ) :
    basPERisk (expFamilyKernel μ₀ h s A) μ_post ε (f x) =
      sInf (klDualObj (expFamilyMeasure μ₀ h s A (expectedNatParam μ_post))
        (ε - expectedLogPartitionGap μ_post A) (f x) ''
        klDualDomain (expFamilyMeasure μ₀ h s A (expectedNatParam μ_post)) (f x)) := by
  have hηhat' : expectedNatParamMap μ_post (id : E → E) ∈ Ω := by rwa [expectedNatParamMap_id]
  have hε' : expectedLogPartitionGapMap μ_post (id : E → E) A ≤ ε := by
    rwa [expectedLogPartitionGapMap_id, ← minTolerancePE_def]
  have hmgf' : HasFiniteMGF (expFamilyMeasure μ₀ h s A (expectedNatParamMap μ_post id)) f := by
    rwa [expectedNatParamMap_id]
  have hc' : ∃ c : ℝ, ∀ᵐ ξ ∂(expFamilyMeasure μ₀ h s A (expectedNatParamMap μ_post id)),
      c ≤ f x ξ := by rwa [expectedNatParamMap_id]
  rw [← expectedNatParamMap_id, ← expectedLogPartitionGapMap_id]
  exact basPERisk_eq_sInf_klDualObj_of_expFamily_of_ae_le (ηOf := id) hΩ hh_pos hΩ_int hΩ_norm
    (ae_of_all _ (expFamilyKernel_apply μ₀ hf)) hΩ_ae hη hA hηhat' hε' x hmgf' hc'
/-- **Canonical `expFamilyKernel` exact dual reformulation under two-sided exponential
moments**. -/
theorem basPERisk_expFamilyKernel_eq_sInf_klDualObj_of_pos_neg_mgf
    {ε : ℝ} (hε : minTolerancePE μ_post A ≤ ε) {f : X → Ξ → ℝ} (x : X)
    (hmgf : ∃ δ > 0, Integrable (fun ξ ↦ Real.exp (δ * f x ξ))
        (expFamilyMeasure μ₀ h s A (expectedNatParam μ_post)) ∧
      Integrable (fun ξ ↦ Real.exp (-δ * f x ξ))
        (expFamilyMeasure μ₀ h s A (expectedNatParam μ_post))) :
    basPERisk (expFamilyKernel μ₀ h s A) μ_post ε (f x) =
      sInf (klDualObj (expFamilyMeasure μ₀ h s A (expectedNatParam μ_post))
        (ε - expectedLogPartitionGap μ_post A) (f x) ''
        klDualDomain (expFamilyMeasure μ₀ h s A (expectedNatParam μ_post)) (f x)) := by
  have hηhat' : expectedNatParamMap μ_post (id : E → E) ∈ Ω := by rwa [expectedNatParamMap_id]
  have hε' : expectedLogPartitionGapMap μ_post (id : E → E) A ≤ ε := by
    rwa [expectedLogPartitionGapMap_id, ← minTolerancePE_def]
  have hmgf' : ∃ δ > 0, Integrable (fun ξ ↦ Real.exp (δ * f x ξ))
        (expFamilyMeasure μ₀ h s A (expectedNatParamMap μ_post id)) ∧
      Integrable (fun ξ ↦ Real.exp (-δ * f x ξ))
        (expFamilyMeasure μ₀ h s A (expectedNatParamMap μ_post id)) := by
    rwa [expectedNatParamMap_id]
  rw [← expectedNatParamMap_id, ← expectedLogPartitionGapMap_id]
  exact basPERisk_eq_sInf_klDualObj_of_expFamily_of_pos_neg_mgf (ηOf := id) hΩ hh_pos hΩ_int
    hΩ_norm (ae_of_all _ (expFamilyKernel_apply μ₀ hf)) hΩ_ae hη hA hηhat' hε' x hmgf'
/-- **Canonical `expFamilyKernel` exact dual reformulation for linear sufficient-statistic
losses**. -/
theorem basPERisk_expFamilyKernel_inner_eq_sInf_klDualObj
    {ε : ℝ} (hε : minTolerancePE μ_post A ≤ ε) (c : X → E) (x : X) :
    basPERisk (expFamilyKernel μ₀ h s A) μ_post ε (fun ξ ↦ ⟪c x, s ξ⟫) =
      sInf (klDualObj (expFamilyMeasure μ₀ h s A (expectedNatParam μ_post))
        (ε - expectedLogPartitionGap μ_post A) (fun ξ ↦ ⟪c x, s ξ⟫) ''
        klDualDomain (expFamilyMeasure μ₀ h s A (expectedNatParam μ_post))
          (fun ξ ↦ ⟪c x, s ξ⟫)) := by
  have hηhat' : expectedNatParamMap μ_post (id : E → E) ∈ Ω := by rwa [expectedNatParamMap_id]
  have hε' : expectedLogPartitionGapMap μ_post (id : E → E) A ≤ ε := by
    rwa [expectedLogPartitionGapMap_id, ← minTolerancePE_def]
  rw [← expectedNatParamMap_id, ← expectedLogPartitionGapMap_id]
  exact basPERisk_inner_eq_sInf_klDualObj_of_expFamily (ηOf := id) hΩ hh_pos hΩ_int hΩ_norm
    (ae_of_all _ (expFamilyKernel_apply μ₀ hf)) hΩ_ae hη hA hηhat' hε' c x
/-- **Worst-case exponentially tilted distribution attainment in $\mathrm{BAS}_{\mathrm{PE}}$**:
when `worstCaseTilted P_{η̂} L γstar` achieves KL divergence `ε - G`, it lies in `basPE` and
attains both `basPERisk` and `klDualObj` at `γstar`. -/
theorem worstCaseTilted_mem_basPE_and_eq_basPERisk {L : Ξ → ℝ} {γstar ε : ℝ} (hγ : 0 < γstar)
    (hexp : Integrable (fun ξ ↦ Real.exp (L ξ / γstar))
      (expFamilyMeasure μ₀ h s A (expectedNatParam μ_post)))
    (hL : ∀ Q ∈ basPE (expFamilyKernel μ₀ h s A) μ_post ε, Integrable L Q)
    (hLt : Integrable L
      (worstCaseTilted (expFamilyMeasure μ₀ h s A (expectedNatParam μ_post)) L γstar))
    (hkl_eq : (klDiv
      (worstCaseTilted (expFamilyMeasure μ₀ h s A (expectedNatParam μ_post)) L γstar)
      (expFamilyMeasure μ₀ h s A (expectedNatParam μ_post))).toReal =
        ε - expectedLogPartitionGap μ_post A) :
    worstCaseTilted (expFamilyMeasure μ₀ h s A (expectedNatParam μ_post)) L γstar ∈
        basPE (expFamilyKernel μ₀ h s A) μ_post ε ∧
      ∫ ξ, L ξ ∂(worstCaseTilted
          (expFamilyMeasure μ₀ h s A (expectedNatParam μ_post)) L γstar) =
        basPERisk (expFamilyKernel μ₀ h s A) μ_post ε L ∧
      basPERisk (expFamilyKernel μ₀ h s A) μ_post ε L =
        klDualObj (expFamilyMeasure μ₀ h s A (expectedNatParam μ_post))
          (ε - expectedLogPartitionGap μ_post A) L γstar := by
  let Phat := expFamilyMeasure μ₀ h s A (expectedNatParam μ_post)
  have : IsProbabilityMeasure Phat := isProbabilityMeasure_expFamilyMeasure
    (hh_pos.mono fun _ hξ ↦ hξ.le) (hΩ_int _ hηhat) (hΩ_norm _ hηhat)
  have hbas := basPE_expFamilyKernel_eq_klBall hΩ hh_pos hΩ_int hΩ_norm hf hΩ_ae hη hA hηhat ε
  have hrisk := basPERisk_expFamilyKernel_eq_worstCaseRisk_klBall hΩ hh_pos hΩ_int hΩ_norm hf
    hΩ_ae hη hA hηhat ε L
  have hL_kl : ∀ Q ∈ klBall Phat (ε - expectedLogPartitionGap μ_post A), Integrable L Q :=
    hbas ▸ hL
  refine ⟨hbas ▸ worstCaseTilted_mem_klBall_of_klDiv_eq hexp hLt hkl_eq,
    (worstCaseRisk_klBall_eq_integral_worstCaseTilted hγ hexp hL_kl hLt hkl_eq).symm.trans
      hrisk.symm, ?_⟩
  rw [worstCaseTilted_def] at hLt hkl_eq
  exact hrisk.trans
    (worstCaseRisk_klBall_eq_klDualObj_of_tilted_klDiv_eq hγ hL_kl hexp hLt hkl_eq)
/-- **Natural-parameter shift worst-case attainment in $\mathrm{BAS}_{\mathrm{PE}}$** for linear
sufficient-statistic loss `ξ ↦ ⟪c, s(ξ)⟫`. -/
theorem expFamilyMeasure_tiltedNatParam_mem_basPE_and_eq_basPERisk {c : E} {γstar ε : ℝ}
    (hγ : 0 < γstar) (hshift : tiltedNatParam (expectedNatParam μ_post) c γstar ∈ Ω)
    (hkl_eq : (klDiv
      (expFamilyMeasure μ₀ h s A (tiltedNatParam (expectedNatParam μ_post) c γstar))
      (expFamilyMeasure μ₀ h s A (expectedNatParam μ_post))).toReal =
        ε - expectedLogPartitionGap μ_post A) :
    expFamilyMeasure μ₀ h s A (tiltedNatParam (expectedNatParam μ_post) c γstar) ∈
        basPE (expFamilyKernel μ₀ h s A) μ_post ε ∧
      ∫ ξ, ⟪c, s ξ⟫ ∂(expFamilyMeasure μ₀ h s A
          (tiltedNatParam (expectedNatParam μ_post) c γstar)) =
        basPERisk (expFamilyKernel μ₀ h s A) μ_post ε (fun ξ ↦ ⟪c, s ξ⟫) ∧
      basPERisk (expFamilyKernel μ₀ h s A) μ_post ε (fun ξ ↦ ⟪c, s ξ⟫) =
        γstar * (ε - expectedLogPartitionGap μ_post A) +
          γstar * (A (tiltedNatParam (expectedNatParam μ_post) c γstar) -
            A (expectedNatParam μ_post)) := by
  let ηhat := expectedNatParam μ_post
  let ηstar := tiltedNatParam ηhat c γstar
  have hh_nn : ∀ᵐ ξ ∂μ₀, 0 ≤ h ξ := hh_pos.mono fun _ hξ ↦ hξ.le
  have hmeas_ηhat := aemeasurable_expFamilyPDFReal_of_integrable A (hΩ_int ηhat hηhat)
  have hlin_ae : (fun ξ ↦ Real.log ((h ξ * Real.exp ⟪ηstar, s ξ⟫) /
      (h ξ * Real.exp ⟪ηhat, s ξ⟫))) =ᵐ[μ₀] fun ξ ↦ ⟪c, s ξ⟫ / γstar := by
    filter_upwards [hh_pos] with ξ hh
    rw [mul_div_mul_left _ _ hh.ne', ← Real.exp_sub, Real.log_exp]
    dsimp only [ηstar]
    rw [tiltedNatParam_apply, inner_add_left, real_inner_smul_left, div_eq_inv_mul]; ring
  have hlin_meas : AEMeasurable (fun ξ ↦ ⟪c, s ξ⟫ / γstar) μ₀ :=
    (((hΩ_int ηstar hshift).aemeasurable.div (hΩ_int ηhat hηhat).aemeasurable).log).congr hlin_ae
  have htilde_eq : worstCaseTilted (expFamilyMeasure μ₀ h s A ηhat) (fun ξ ↦ ⟪c, s ξ⟫) γstar =
      expFamilyMeasure μ₀ h s A ηstar :=
    worstCaseTilted_expFamilyMeasure_eq hmeas_ηhat hlin_meas hh_nn (hΩ_norm ηstar hshift)
  have hnorm_shift : ∫ ξ, h ξ * Real.exp ⟪ηhat + γstar⁻¹ • c, s ξ⟫ ∂μ₀ =
      Real.exp (A (ηhat + γstar⁻¹ • c)) := by
    simpa only [← tiltedNatParam_apply] using hΩ_norm ηstar hshift
  have hexp : Integrable (fun ξ ↦ Real.exp (⟪c, s ξ⟫ / γstar))
      (expFamilyMeasure μ₀ h s A ηhat) := by
    simp_rw [div_eq_inv_mul]
    exact integrable_exp_mul_inner_expFamilyMeasure hh_nn (hΩ_int ηhat hηhat) hnorm_shift
  have hLt : Integrable (fun ξ ↦ ⟪c, s ξ⟫)
      (worstCaseTilted (expFamilyMeasure μ₀ h s A ηhat) (fun ξ ↦ ⟪c, s ξ⟫) γstar) := by
    rw [htilde_eq]
    exact (innerSL ℝ c).integrable_comp
      (integrable_suffStat_expFamilyMeasure hΩ hshift hh_nn hΩ_int hΩ_norm)
  have hbas := basPE_expFamilyKernel_eq_klBall hΩ hh_pos hΩ_int hΩ_norm hf hΩ_ae hη hA hηhat ε
  have hL : ∀ Q ∈ basPE (expFamilyKernel μ₀ h s A) μ_post ε,
      Integrable (fun ξ ↦ ⟪c, s ξ⟫) Q := fun Q hQ ↦ by
    rw [hbas, mem_klBall_iff] at hQ; obtain ⟨_, hkl, _⟩ := hQ
    exact (innerSL ℝ c).integrable_comp
      (integrable_suffStat_of_klDiv_expFamilyMeasure_ne_top hΩ hηhat hh_nn hΩ_int hΩ_norm hkl)
  have hkl_tilde : (klDiv
      (worstCaseTilted (expFamilyMeasure μ₀ h s A ηhat) (fun ξ ↦ ⟪c, s ξ⟫) γstar)
      (expFamilyMeasure μ₀ h s A ηhat)).toReal = ε - expectedLogPartitionGap μ_post A := by
    rwa [htilde_eq]
  obtain ⟨hmem, hint_eq, hdual_eq⟩ := worstCaseTilted_mem_basPE_and_eq_basPERisk hΩ hh_pos hΩ_int
    hΩ_norm hf hΩ_ae hη hA hηhat hγ hexp hL hLt hkl_tilde
  rw [htilde_eq] at hmem hint_eq
  refine ⟨hmem, hint_eq, hdual_eq.trans ?_⟩
  rw [klDualObj_apply,
    integral_exp_inner_div_expFamilyMeasure hmeas_ηhat hh_nn (hΩ_norm ηstar hshift), Real.log_exp]
end KernelPosterior

section ConjugatePosterior
variable {μ_η : Measure E} {τ : E} {ν : ℝ}
  (hint_Z : Integrable (fun η ↦ Real.exp (⟪τ, η⟫ - ν * A η)) μ_η)
  (hZ : 0 < conjugateNormalizer μ_η A τ ν)
  (hΩ_ae : ∀ᵐ η ∂(conjugateMeasure μ_η A τ ν), η ∈ Ω)
  (hη : Integrable (id : E → E) (conjugateMeasure μ_η A τ ν))
  (hA : Integrable A (conjugateMeasure μ_η A τ ν))
  (hηhat : expectedNatParam (conjugateMeasure μ_η A τ ν) ∈ Ω)
include hΩ hh_pos hΩ_int hΩ_norm hf hint_Z hZ hΩ_ae hη hA hηhat
/-- **Exact single-stage $\mathrm{BAS}_{\mathrm{PE}}$ dual reformulation under a conjugate
exponential-family posterior `conjugateMeasure μ_η A τ ν`**. -/
theorem basPERisk_conjugateMeasure_eq_sInf_klDualObj
    {ε : ℝ} (hε : minTolerancePE (conjugateMeasure μ_η A τ ν) A ≤ ε) {f : X → Ξ → ℝ} (x : X)
    (hmgf : HasFiniteMGF
      (expFamilyMeasure μ₀ h s A (expectedNatParam (conjugateMeasure μ_η A τ ν))) f)
    (hL : ∀ Q ∈ basPE (expFamilyKernel μ₀ h s A) (conjugateMeasure μ_η A τ ν) ε,
      Integrable (f x) Q) :
    basPERisk (expFamilyKernel μ₀ h s A) (conjugateMeasure μ_η A τ ν) ε (f x) =
      sInf (klDualObj
        (expFamilyMeasure μ₀ h s A (expectedNatParam (conjugateMeasure μ_η A τ ν)))
        (ε - expectedLogPartitionGap (conjugateMeasure μ_η A τ ν) A) (f x) ''
        klDualDomain
          (expFamilyMeasure μ₀ h s A (expectedNatParam (conjugateMeasure μ_η A τ ν))) (f x)) := by
  have : IsProbabilityMeasure (conjugateMeasure μ_η A τ ν) :=
    isProbabilityMeasure_conjugateMeasure hint_Z hZ
  exact basPERisk_expFamilyKernel_eq_sInf_klDualObj hΩ hh_pos hΩ_int hΩ_norm hf hΩ_ae hη hA hηhat
    hε x hmgf hL
/-- **Conjugate-posterior exact $\mathrm{BAS}_{\mathrm{PE}}$ dual reformulation for lower-bounded
losses**. -/
theorem basPERisk_conjugateMeasure_eq_sInf_klDualObj_of_ae_le
    {ε : ℝ} (hε : minTolerancePE (conjugateMeasure μ_η A τ ν) A ≤ ε) {f : X → Ξ → ℝ} (x : X)
    (hmgf : HasFiniteMGF
      (expFamilyMeasure μ₀ h s A (expectedNatParam (conjugateMeasure μ_η A τ ν))) f)
    (hc : ∃ c : ℝ,
      ∀ᵐ ξ ∂(expFamilyMeasure μ₀ h s A (expectedNatParam (conjugateMeasure μ_η A τ ν))),
        c ≤ f x ξ) :
    basPERisk (expFamilyKernel μ₀ h s A) (conjugateMeasure μ_η A τ ν) ε (f x) =
      sInf (klDualObj
        (expFamilyMeasure μ₀ h s A (expectedNatParam (conjugateMeasure μ_η A τ ν)))
        (ε - expectedLogPartitionGap (conjugateMeasure μ_η A τ ν) A) (f x) ''
        klDualDomain
          (expFamilyMeasure μ₀ h s A (expectedNatParam (conjugateMeasure μ_η A τ ν))) (f x)) := by
  have : IsProbabilityMeasure (conjugateMeasure μ_η A τ ν) :=
    isProbabilityMeasure_conjugateMeasure hint_Z hZ
  exact basPERisk_expFamilyKernel_eq_sInf_klDualObj_of_ae_le hΩ hh_pos hΩ_int hΩ_norm hf hΩ_ae hη
    hA hηhat hε x hmgf hc
/-- **Conjugate-posterior exact $\mathrm{BAS}_{\mathrm{PE}}$ dual reformulation for linear
sufficient-statistic losses**. -/
theorem basPERisk_conjugateMeasure_inner_eq_sInf_klDualObj
    {ε : ℝ} (hε : minTolerancePE (conjugateMeasure μ_η A τ ν) A ≤ ε) (c : X → E) (x : X) :
    basPERisk (expFamilyKernel μ₀ h s A) (conjugateMeasure μ_η A τ ν) ε (fun ξ ↦ ⟪c x, s ξ⟫) =
      sInf (klDualObj
        (expFamilyMeasure μ₀ h s A (expectedNatParam (conjugateMeasure μ_η A τ ν)))
        (ε - expectedLogPartitionGap (conjugateMeasure μ_η A τ ν) A) (fun ξ ↦ ⟪c x, s ξ⟫) ''
        klDualDomain
          (expFamilyMeasure μ₀ h s A (expectedNatParam (conjugateMeasure μ_η A τ ν)))
          (fun ξ ↦ ⟪c x, s ξ⟫)) := by
  have : IsProbabilityMeasure (conjugateMeasure μ_η A τ ν) :=
    isProbabilityMeasure_conjugateMeasure hint_Z hZ
  exact basPERisk_expFamilyKernel_inner_eq_sInf_klDualObj hΩ hh_pos hΩ_int hΩ_norm hf hΩ_ae hη hA
    hηhat hε c x
end ConjugatePosterior
end ExpFamilyKernelAndConjugate
end ExactSingleStageReformulation

/-! ### 2. Closed-Form Primal and Dual Gaussian Linear Worst-Case Risk -/

section GaussianLinearDualAndPrimal
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Under `multivariateGaussian μhat Shat` (`Shat.PosSemidef`),
`Var[fun ξ ↦ ⟪ξ, x⟫] = ⟪x, Shat.toEuclideanLin x⟫`. -/
theorem variance_inner_multivariateGaussian (μhat x : EuclideanSpace ℝ ι)
    {Shat : Matrix ι ι ℝ} (hS : Shat.PosSemidef) :
    Var[fun ξ ↦ ⟪ξ, x⟫; multivariateGaussian μhat Shat] = ⟪x, Shat.toEuclideanLin x⟫ := by
  have hcomm : (fun ξ : EuclideanSpace ℝ ι ↦ ⟪ξ, x⟫) = fun ξ ↦ ⟪x, ξ⟫ := by
    ext ξ; exact real_inner_comm x ξ
  rw [hcomm, ← covarianceBilin_self IsGaussian.memLp_two_id x,
    covarianceBilin_multivariateGaussian hS x x, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct_comm]; rfl
private lemma inner_toEuclideanLin_nonneg_of_posSemidef (x : EuclideanSpace ℝ ι)
    {Shat : Matrix ι ι ℝ} (hS : Shat.PosSemidef) : 0 ≤ ⟪x, Shat.toEuclideanLin x⟫ := by
  rw [← variance_inner_multivariateGaussian 0 x hS]; exact variance_nonneg _ _
/-- Pushforward of `multivariateGaussian μhat Shat` under `ξ ↦ ⟪ξ, x⟫`. -/
theorem map_inner_multivariateGaussian (μhat x : EuclideanSpace ℝ ι)
    {Shat : Matrix ι ι ℝ} (hS : Shat.PosSemidef) :
    (multivariateGaussian μhat Shat).map (fun ξ ↦ ⟪ξ, x⟫) =
      gaussianReal ⟪μhat, x⟫ (⟪x, Shat.toEuclideanLin x⟫).toNNReal := by
  have hfun : (fun ξ : EuclideanSpace ℝ ι ↦ ⟪ξ, x⟫) = ⇑(innerSL ℝ x) := by
    ext ξ; simp [real_inner_comm]
  have hmean : (multivariateGaussian μhat Shat)[innerSL ℝ x] = ⟪μhat, x⟫ := by
    rw [(innerSL ℝ x).integral_comp_id_comm IsGaussian.integrable_id,
      integral_id_multivariateGaussian, innerSL_apply_apply, real_inner_comm]
  have hvar : Var[innerSL ℝ x; multivariateGaussian μhat Shat] = ⟪x, Shat.toEuclideanLin x⟫ := by
    rw [← hfun]; exact variance_inner_multivariateGaussian μhat x hS
  rw [hfun, IsGaussian.map_eq_gaussianReal (innerSL ℝ x), hmean, hvar]
/-- Moment-generating function of `ξ ↦ ⟪ξ, x⟫` under `multivariateGaussian μhat Shat`. -/
theorem mgf_inner_multivariateGaussian (μhat x : EuclideanSpace ℝ ι)
    {Shat : Matrix ι ι ℝ} (hS : Shat.PosSemidef) (t : ℝ) :
    mgf (fun ξ ↦ ⟪ξ, x⟫) (multivariateGaussian μhat Shat) t =
      Real.exp (⟪μhat, x⟫ * t + ⟪x, Shat.toEuclideanLin x⟫ * t ^ 2 / 2) := by
  have hlaw : HasLaw (fun ξ ↦ ⟪ξ, x⟫)
      (gaussianReal ⟪μhat, x⟫ (⟪x, Shat.toEuclideanLin x⟫).toNNReal)
      (multivariateGaussian μhat Shat) := ⟨by fun_prop, map_inner_multivariateGaussian μhat x hS⟩
  rw [mgf_gaussianReal hlaw t,
    Real.coe_toNNReal _ (inner_toEuclideanLin_nonneg_of_posSemidef x hS)]
/-- Cumulant-generating function of `ξ ↦ ⟪ξ, x⟫` under `multivariateGaussian μhat Shat`. -/
theorem cgf_inner_multivariateGaussian (μhat x : EuclideanSpace ℝ ι)
    {Shat : Matrix ι ι ℝ} (hS : Shat.PosSemidef) (t : ℝ) :
    cgf (fun ξ ↦ ⟪ξ, x⟫) (multivariateGaussian μhat Shat) t =
      ⟪μhat, x⟫ * t + ⟪x, Shat.toEuclideanLin x⟫ * t ^ 2 / 2 := by
  rw [cgf, mgf_inner_multivariateGaussian μhat x hS t, Real.log_exp]
/-- Exponential-moment integral `∫ exp(⟪ξ, x⟫ / γ) ∂(multivariateGaussian μhat Shat)`. -/
theorem integral_exp_inner_div_multivariateGaussian (μhat x : EuclideanSpace ℝ ι)
    {Shat : Matrix ι ι ℝ} (hS : Shat.PosSemidef) (γ : ℝ) :
    ∫ ξ, Real.exp (⟪ξ, x⟫ / γ) ∂(multivariateGaussian μhat Shat) =
      Real.exp (⟪μhat, x⟫ / γ + ⟪x, Shat.toEuclideanLin x⟫ / (2 * γ ^ 2)) := by
  have hrew : (fun ξ : EuclideanSpace ℝ ι ↦ Real.exp (⟪ξ, x⟫ / γ)) =
      fun ξ ↦ Real.exp (γ⁻¹ * ⟪ξ, x⟫) := by ext ξ; rw [div_eq_inv_mul]
  rw [hrew, ← mgf, mgf_inner_multivariateGaussian μhat x hS γ⁻¹]; congr 1; ring
/-- Integrability of `ξ ↦ exp(⟪ξ, x⟫ / γ)` under `multivariateGaussian μhat Shat`. -/
theorem integrable_exp_inner_div_multivariateGaussian (μhat x : EuclideanSpace ℝ ι)
    {Shat : Matrix ι ι ℝ} (hS : Shat.PosSemidef) (γ : ℝ) :
    Integrable (fun ξ ↦ Real.exp (⟪ξ, x⟫ / γ)) (multivariateGaussian μhat Shat) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_exp_inner_div_multivariateGaussian μhat x hS γ]; exact (Real.exp_pos _).ne'
/-- The KL dual domain of `ξ ↦ ⟪ξ, x⟫` under `multivariateGaussian μhat Shat` is `(0, ∞)`. -/
theorem klDualDomain_multivariateGaussian_linear_eq_Ioi (μhat x : EuclideanSpace ℝ ι)
    {Shat : Matrix ι ι ℝ} (hS : Shat.PosSemidef) :
    klDualDomain (multivariateGaussian μhat Shat) (fun ξ ↦ ⟪ξ, x⟫) = Set.Ioi 0 := by
  ext γ; rw [mem_klDualDomain_iff, mem_Ioi]
  exact ⟨fun h ↦ h.1, fun hγ ↦ ⟨hγ, integrable_exp_inner_div_multivariateGaussian μhat x hS γ⟩⟩
/-- Closed-form single-stage dual objective `γ * ε_eff + μ_x + σ2_x / (2 * γ)` for a Gaussian
likelihood and linear objective. -/
noncomputable def gaussianLinearDualObj (ε_eff μ_x σ2_x γ : ℝ) : ℝ :=
  γ * ε_eff + μ_x + σ2_x / (2 * γ)
theorem gaussianLinearDualObj_def (ε_eff μ_x σ2_x : ℝ) :
    gaussianLinearDualObj ε_eff μ_x σ2_x = fun γ ↦ γ * ε_eff + μ_x + σ2_x / (2 * γ) := by rfl
@[simp, grind =] theorem gaussianLinearDualObj_apply (ε_eff μ_x σ2_x γ : ℝ) :
    gaussianLinearDualObj ε_eff μ_x σ2_x γ = γ * ε_eff + μ_x + σ2_x / (2 * γ) := by rfl
/-- Optimal Lagrangian multiplier `γ* = √(σ2_x / (2 * ε_eff))` for the Gaussian linear dual. -/
noncomputable def gaussianLinearOptGamma (ε_eff σ2_x : ℝ) : ℝ := Real.sqrt (σ2_x / (2 * ε_eff))
theorem gaussianLinearOptGamma_def (ε_eff σ2_x : ℝ) :
    gaussianLinearOptGamma ε_eff σ2_x = Real.sqrt (σ2_x / (2 * ε_eff)) := by rfl
@[simp, grind =] theorem gaussianLinearOptGamma_apply (ε_eff σ2_x : ℝ) :
    gaussianLinearOptGamma ε_eff σ2_x = Real.sqrt (σ2_x / (2 * ε_eff)) := by rfl
/-- Strict positivity of `gaussianLinearOptGamma` when `0 < ε_eff` and `0 < σ2_x`. -/
theorem gaussianLinearOptGamma_pos {ε_eff σ2_x : ℝ} (hε : 0 < ε_eff) (hσ : 0 < σ2_x) :
    0 < gaussianLinearOptGamma ε_eff σ2_x := Real.sqrt_pos.mpr (by positivity)
/-- Closed-form optimal value `μ_x + √(2 * ε_eff) * √σ2_x` of the Gaussian linear dual. -/
noncomputable def gaussianLinearDualOptValue (ε_eff μ_x σ2_x : ℝ) : ℝ :=
  μ_x + Real.sqrt (2 * ε_eff) * Real.sqrt σ2_x
theorem gaussianLinearDualOptValue_def (ε_eff μ_x σ2_x : ℝ) :
    gaussianLinearDualOptValue ε_eff μ_x σ2_x =
      μ_x + Real.sqrt (2 * ε_eff) * Real.sqrt σ2_x := by rfl
@[simp, grind =] theorem gaussianLinearDualOptValue_apply (ε_eff μ_x σ2_x : ℝ) :
    gaussianLinearDualOptValue ε_eff μ_x σ2_x =
      μ_x + Real.sqrt (2 * ε_eff) * Real.sqrt σ2_x := by rfl
/-- Reduction of `klDualObj` on `multivariateGaussian μhat Shat` to `gaussianLinearDualObj`. -/
theorem klDualObj_multivariateGaussian_linear_eq (μhat x : EuclideanSpace ℝ ι)
    {Shat : Matrix ι ι ℝ} (hS : Shat.PosSemidef) (ε_eff : ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    klDualObj (multivariateGaussian μhat Shat) ε_eff (fun ξ ↦ ⟪ξ, x⟫) γ =
      gaussianLinearDualObj ε_eff ⟪μhat, x⟫ ⟪x, Shat.toEuclideanLin x⟫ γ := by
  rw [klDualObj_apply, integral_exp_inner_div_multivariateGaussian μhat x hS γ,
    Real.log_exp, gaussianLinearDualObj_apply]; field_simp [hγ]; ring
/-- One-dimensional specialization of `klDualObj` on `gaussianReal μhat vhat` to
`gaussianLinearDualObj`. -/
theorem klDualObj_gaussianReal_linear_eq (μhat x : ℝ) (vhat : ℝ≥0) (ε_eff : ℝ)
    {γ : ℝ} (hγ : γ ≠ 0) :
    klDualObj (gaussianReal μhat vhat) ε_eff (fun ξ ↦ ξ * x) γ =
      gaussianLinearDualObj ε_eff (μhat * x) ((vhat : ℝ) * x ^ 2) γ := by
  have hrew : (fun ξ : ℝ ↦ Real.exp (ξ * x / γ)) = fun ξ ↦ Real.exp ((x / γ) * ξ) := by
    ext ξ; ring_nf
  have hmgf : ∫ ξ, Real.exp ((x / γ) * ξ) ∂(gaussianReal μhat vhat) =
      Real.exp (μhat * (x / γ) + (vhat : ℝ) * (x / γ) ^ 2 / 2) := by
    change mgf (fun ξ ↦ ξ) (gaussianReal μhat vhat) (x / γ) = _; rw [mgf_fun_id_gaussianReal]
  rw [klDualObj_apply, hrew, hmgf, Real.log_exp, gaussianLinearDualObj_apply]
  field_simp [hγ]; ring
/-- **Exact square-completion identity for `gaussianLinearDualObj`**. -/
theorem gaussianLinearDualObj_sub_opt_eq_sq {ε_eff σ2_x γ : ℝ} (μ_x : ℝ)
    (hε : 0 ≤ ε_eff) (hσ : 0 ≤ σ2_x) (hγ : 0 < γ) :
    gaussianLinearDualObj ε_eff μ_x σ2_x γ - gaussianLinearDualOptValue ε_eff μ_x σ2_x =
      (Real.sqrt ε_eff * Real.sqrt γ - Real.sqrt (σ2_x / 2) / Real.sqrt γ) ^ 2 := by
  have hsqrt_γ : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
  have hsq_γ : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
  have hsq_ε : Real.sqrt ε_eff ^ 2 = ε_eff := Real.sq_sqrt hε
  have hsq_σ : Real.sqrt (σ2_x / 2) ^ 2 = σ2_x / 2 := Real.sq_sqrt (by positivity)
  have hprod : 2 * (Real.sqrt ε_eff * Real.sqrt γ) * (Real.sqrt (σ2_x / 2) / Real.sqrt γ) =
      Real.sqrt (2 * ε_eff) * Real.sqrt σ2_x := by
    have h1 : 2 * (Real.sqrt ε_eff * Real.sqrt γ) * (Real.sqrt (σ2_x / 2) / Real.sqrt γ) =
        2 * Real.sqrt ε_eff * Real.sqrt (σ2_x / 2) := by field_simp [hsqrt_γ]
    rw [h1, Real.sqrt_div hσ, Real.sqrt_mul zero_le_two]
    have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    calc 2 * Real.sqrt ε_eff * (Real.sqrt σ2_x / Real.sqrt 2)
        = (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt ε_eff * (Real.sqrt σ2_x / Real.sqrt 2) := by
          rw [hsq2]
      _ = Real.sqrt 2 * Real.sqrt ε_eff * Real.sqrt σ2_x := by field_simp [hsqrt2]
  rw [gaussianLinearDualObj_apply, gaussianLinearDualOptValue_apply]
  calc (γ * ε_eff + μ_x + σ2_x / (2 * γ)) - (μ_x + Real.sqrt (2 * ε_eff) * Real.sqrt σ2_x)
      = Real.sqrt ε_eff ^ 2 * Real.sqrt γ ^ 2 -
          2 * (Real.sqrt ε_eff * Real.sqrt γ) * (Real.sqrt (σ2_x / 2) / Real.sqrt γ) +
          Real.sqrt (σ2_x / 2) ^ 2 / Real.sqrt γ ^ 2 := by rw [hsq_ε, hsq_γ, hsq_σ, hprod]; ring
    _ = (Real.sqrt ε_eff * Real.sqrt γ - Real.sqrt (σ2_x / 2) / Real.sqrt γ) ^ 2 := by ring
/-- **Lower bound for `gaussianLinearDualObj`** for `0 ≤ ε_eff`, `0 ≤ σ2_x`, and `0 < γ`. -/
theorem gaussianLinearDualObj_ge {ε_eff σ2_x γ : ℝ} (μ_x : ℝ)
    (hε : 0 ≤ ε_eff) (hσ : 0 ≤ σ2_x) (hγ : 0 < γ) :
    gaussianLinearDualOptValue ε_eff μ_x σ2_x ≤ gaussianLinearDualObj ε_eff μ_x σ2_x γ := by
  rw [← sub_nonneg, gaussianLinearDualObj_sub_opt_eq_sq μ_x hε hσ hγ]; exact sq_nonneg _
/-- **Attainment of `gaussianLinearDualOptValue` at `gaussianLinearOptGamma`**. -/
theorem gaussianLinearDualObj_eq_at_opt {ε_eff σ2_x : ℝ} (μ_x : ℝ)
    (hε : 0 < ε_eff) (hσ : 0 < σ2_x) :
    gaussianLinearDualObj ε_eff μ_x σ2_x (gaussianLinearOptGamma ε_eff σ2_x) =
      gaussianLinearDualOptValue ε_eff μ_x σ2_x := by
  have hγ_pos : 0 < gaussianLinearOptGamma ε_eff σ2_x := gaussianLinearOptGamma_pos hε hσ
  rw [← sub_eq_zero, gaussianLinearDualObj_sub_opt_eq_sq μ_x hε.le hσ.le hγ_pos, sq_eq_zero_iff,
    sub_eq_zero, eq_div_iff (Real.sqrt_pos.mpr hγ_pos).ne', mul_assoc,
    Real.mul_self_sqrt hγ_pos.le, gaussianLinearOptGamma_apply,
    Real.sqrt_div hσ.le, Real.sqrt_div hσ.le, Real.sqrt_mul zero_le_two]
  have hε_sqrt : Real.sqrt ε_eff ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have h2_sqrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  field_simp [hε_sqrt, h2_sqrt]
/-- **Unique attainment characterization of the Gaussian linear dual optimum**. -/
theorem gaussianLinearDualObj_eq_opt_iff {ε_eff σ2_x γ : ℝ} (μ_x : ℝ)
    (hε : 0 < ε_eff) (hσ : 0 < σ2_x) (hγ : 0 < γ) :
    gaussianLinearDualObj ε_eff μ_x σ2_x γ = gaussianLinearDualOptValue ε_eff μ_x σ2_x ↔
      γ = gaussianLinearOptGamma ε_eff σ2_x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ gaussianLinearDualObj_eq_at_opt μ_x hε hσ⟩
  rw [← sub_eq_zero, gaussianLinearDualObj_sub_opt_eq_sq μ_x hε.le hσ.le hγ, sq_eq_zero_iff,
    sub_eq_zero, eq_div_iff (Real.sqrt_pos.mpr hγ).ne', mul_assoc, Real.mul_self_sqrt hγ.le] at h
  have hε_sqrt : Real.sqrt ε_eff ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hγ_eq : γ = Real.sqrt (σ2_x / 2) / Real.sqrt ε_eff :=
    (eq_div_iff hε_sqrt).mpr (by linarith)
  rw [hγ_eq, gaussianLinearOptGamma_apply, ← Real.sqrt_div (by positivity), div_div]
/-- **Closed-form infimum of `gaussianLinearDualObj` over `γ > 0` for `0 < ε_eff, σ2_x`**. -/
theorem sInf_gaussianLinearDualObj {ε_eff σ2_x : ℝ} (μ_x : ℝ)
    (hε : 0 < ε_eff) (hσ : 0 < σ2_x) :
    sInf (gaussianLinearDualObj ε_eff μ_x σ2_x '' Set.Ioi 0) =
      gaussianLinearDualOptValue ε_eff μ_x σ2_x := by
  have hγ_pos : gaussianLinearOptGamma ε_eff σ2_x ∈ Set.Ioi (0 : ℝ) :=
    gaussianLinearOptGamma_pos hε hσ
  refine le_antisymm ?_
    (le_csInf ⟨_, _, hγ_pos, rfl⟩ fun _ ⟨γ, hγ, hEq⟩ ↦
      hEq ▸ gaussianLinearDualObj_ge μ_x hε.le hσ.le hγ)
  rw [← gaussianLinearDualObj_eq_at_opt μ_x hε hσ]
  exact csInf_le ⟨_, fun _ ⟨γ, hγ, hEq⟩ ↦ hEq ▸ gaussianLinearDualObj_ge μ_x hε.le hσ.le hγ⟩
    ⟨_, hγ_pos, rfl⟩
/-- **Boundary case `σ2_x = 0` of the Gaussian linear dual infimum**. -/
theorem sInf_gaussianLinearDualObj_zero_var {ε_eff : ℝ} (μ_x : ℝ) (hε : 0 ≤ ε_eff) :
    sInf (gaussianLinearDualObj ε_eff μ_x 0 '' Set.Ioi 0) =
      gaussianLinearDualOptValue ε_eff μ_x 0 := by
  rw [gaussianLinearDualOptValue_apply, Real.sqrt_zero, mul_zero, add_zero]
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨_, 1, zero_lt_one, rfl⟩ ?_ ?_
  · rintro _ ⟨γ, hγ, rfl⟩
    simpa [gaussianLinearDualOptValue_apply] using gaussianLinearDualObj_ge μ_x hε le_rfl hγ
  · intro y hy
    rcases hε.eq_or_lt with rfl | hε_pos
    · exact ⟨_, ⟨1, zero_lt_one, rfl⟩, by simpa [gaussianLinearDualObj_apply] using hy⟩
    · let γ := (y - μ_x) / (2 * ε_eff)
      have hγ : 0 < γ := div_pos (sub_pos.mpr hy) (by positivity)
      refine ⟨_, ⟨γ, hγ, rfl⟩, ?_⟩
      simp only [gaussianLinearDualObj_apply, zero_div, add_zero, γ]
      have hcalc : (y - μ_x) / (2 * ε_eff) * ε_eff + μ_x = (y + μ_x) / 2 := by
        field_simp [hε_pos.ne']; ring
      rw [hcalc]; linarith
/-- **Boundary case `ε_eff = 0` of the Gaussian linear dual infimum**. -/
theorem sInf_gaussianLinearDualObj_zero_eps {σ2_x : ℝ} (μ_x : ℝ) (hσ : 0 ≤ σ2_x) :
    sInf (gaussianLinearDualObj 0 μ_x σ2_x '' Set.Ioi 0) =
      gaussianLinearDualOptValue 0 μ_x σ2_x := by
  rw [gaussianLinearDualOptValue_apply, mul_zero, Real.sqrt_zero, zero_mul, add_zero]
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨_, 1, zero_lt_one, rfl⟩ ?_ ?_
  · rintro _ ⟨γ, hγ, rfl⟩
    simpa [gaussianLinearDualOptValue_apply] using gaussianLinearDualObj_ge μ_x le_rfl hσ hγ
  · intro y hy
    rcases hσ.eq_or_lt with rfl | hσ_pos
    · exact ⟨_, ⟨1, zero_lt_one, rfl⟩, by simpa [gaussianLinearDualObj_apply] using hy⟩
    · let γ := σ2_x / (y - μ_x)
      have hγ : 0 < γ := div_pos hσ_pos (sub_pos.mpr hy)
      refine ⟨_, ⟨γ, hγ, rfl⟩, ?_⟩
      simp only [gaussianLinearDualObj_apply, mul_zero, zero_add, γ]
      have hsub_ne : y - μ_x ≠ 0 := (sub_pos.mpr hy).ne'
      have hcalc : μ_x + σ2_x / (2 * (σ2_x / (y - μ_x))) = (y + μ_x) / 2 := by
        field_simp [hσ_pos.ne', hsub_ne]; ring
      rw [hcalc]; linarith
/-- **Unified closed-form infimum of `gaussianLinearDualObj` for all `0 ≤ ε_eff, σ2_x`**. -/
theorem sInf_gaussianLinearDualObj_of_nonneg {ε_eff σ2_x : ℝ} (μ_x : ℝ)
    (hε : 0 ≤ ε_eff) (hσ : 0 ≤ σ2_x) :
    sInf (gaussianLinearDualObj ε_eff μ_x σ2_x '' Set.Ioi 0) =
      gaussianLinearDualOptValue ε_eff μ_x σ2_x := by
  rcases hε.eq_or_lt with rfl | hε_pos
  · exact sInf_gaussianLinearDualObj_zero_eps μ_x hσ
  · rcases hσ.eq_or_lt with rfl | hσ_pos
    · exact sInf_gaussianLinearDualObj_zero_var μ_x hε_pos.le
    · exact sInf_gaussianLinearDualObj μ_x hε_pos hσ_pos
/-- **Closed-form KL dual infimum for multivariate Gaussian likelihood and linear objective**. -/
theorem sInf_klDualObj_multivariateGaussian_linear (μhat x : EuclideanSpace ℝ ι)
    {Shat : Matrix ι ι ℝ} (hS : Shat.PosSemidef) {ε_eff : ℝ} (hε : 0 ≤ ε_eff) :
    sInf (klDualObj (multivariateGaussian μhat Shat) ε_eff (fun ξ ↦ ⟪ξ, x⟫) ''
        klDualDomain (multivariateGaussian μhat Shat) (fun ξ ↦ ⟪ξ, x⟫)) =
      ⟪μhat, x⟫ + Real.sqrt (2 * ε_eff) * Real.sqrt ⟪x, Shat.toEuclideanLin x⟫ := by
  rw [klDualDomain_multivariateGaussian_linear_eq_Ioi μhat x hS]
  have himage : klDualObj (multivariateGaussian μhat Shat) ε_eff (fun ξ ↦ ⟪ξ, x⟫) '' Set.Ioi 0 =
      gaussianLinearDualObj ε_eff ⟪μhat, x⟫ ⟪x, Shat.toEuclideanLin x⟫ '' Set.Ioi 0 :=
    Set.image_congr fun _ hγ ↦
      klDualObj_multivariateGaussian_linear_eq μhat x hS ε_eff (ne_of_gt hγ)
  rw [himage, sInf_gaussianLinearDualObj_of_nonneg ⟪μhat, x⟫ hε
    (inner_toEuclideanLin_nonneg_of_posSemidef x hS), gaussianLinearDualOptValue_apply]
/-- **Closed-form primal worst-case expected risk over a multivariate Gaussian KL ball**. -/
theorem worstCaseRisk_klBall_multivariateGaussian_linear (μhat x : EuclideanSpace ℝ ι)
    {Shat : Matrix ι ι ℝ} (hS : Shat.PosSemidef) {ε_eff : ℝ} (hε : 0 ≤ ε_eff) :
    worstCaseRisk (klBall (multivariateGaussian μhat Shat) ε_eff) (fun ξ ↦ ⟪ξ, x⟫) =
      ⟪μhat, x⟫ + Real.sqrt (2 * ε_eff) * Real.sqrt ⟪x, Shat.toEuclideanLin x⟫ := by
  have hpos : Integrable (fun ξ ↦ Real.exp (1 * ⟪ξ, x⟫)) (multivariateGaussian μhat Shat) := by
    simpa using integrable_exp_inner_div_multivariateGaussian μhat x hS 1
  have hneg : Integrable (fun ξ ↦ Real.exp (-1 * ⟪ξ, x⟫)) (multivariateGaussian μhat Shat) := by
    simpa [div_neg, div_one, neg_mul] using
      integrable_exp_inner_div_multivariateGaussian μhat x hS (-1)
  rw [worstCaseRisk_klBall_eq_sInf_klDualObj_of_pos_neg_mgf hε ⟨1, zero_lt_one, hpos, hneg⟩,
    sInf_klDualObj_multivariateGaussian_linear μhat x hS hε]
/-- **Closed-form primal worst-case expected risk over a univariate Gaussian KL ball**. -/
theorem worstCaseRisk_klBall_gaussianReal_linear (μhat x : ℝ) (vhat : ℝ≥0)
    {ε_eff : ℝ} (hε : 0 ≤ ε_eff) :
    worstCaseRisk (klBall (gaussianReal μhat vhat) ε_eff) (fun ξ ↦ ξ * x) =
      μhat * x + Real.sqrt (2 * ε_eff) * Real.sqrt ((vhat : ℝ) * x ^ 2) := by
  have hint_mul : ∀ t : ℝ,
      Integrable (fun ξ : ℝ ↦ Real.exp (t * (ξ * x))) (gaussianReal μhat vhat) := fun t ↦ by
    refine Integrable.of_integral_ne_zero ?_
    have hrew : (fun ξ : ℝ ↦ Real.exp (t * (ξ * x))) = fun ξ ↦ Real.exp ((t * x) * ξ) := by
      ext ξ; ring_nf
    rw [hrew]; change mgf (fun ξ ↦ ξ) (gaussianReal μhat vhat) (t * x) ≠ 0
    rw [mgf_fun_id_gaussianReal]; exact (Real.exp_pos _).ne'
  have hdom : klDualDomain (gaussianReal μhat vhat) (fun ξ ↦ ξ * x) = Set.Ioi 0 := by
    ext γ; rw [mem_klDualDomain_iff, mem_Ioi]
    exact ⟨fun h ↦ h.1, fun hγ ↦ ⟨hγ, by simpa [div_eq_inv_mul] using hint_mul γ⁻¹⟩⟩
  have himage : klDualObj (gaussianReal μhat vhat) ε_eff (fun ξ ↦ ξ * x) '' Set.Ioi 0 =
      gaussianLinearDualObj ε_eff (μhat * x) ((vhat : ℝ) * x ^ 2) '' Set.Ioi 0 :=
    Set.image_congr fun _ hγ ↦ klDualObj_gaussianReal_linear_eq μhat x vhat ε_eff (ne_of_gt hγ)
  rw [worstCaseRisk_klBall_eq_sInf_klDualObj_of_pos_neg_mgf hε
      ⟨1, zero_lt_one, hint_mul 1, by simpa [neg_mul] using hint_mul (-1)⟩,
    hdom, himage, sInf_gaussianLinearDualObj_of_nonneg (μhat * x) hε (by positivity),
    gaussianLinearDualOptValue_apply]
/-- **Closed-form $\mathrm{BAS}_{\mathrm{PE}}$ linear risk from KL-ball identification**. -/
theorem basPERisk_eq_of_basPE_eq_klBall_multivariateGaussian
    {Θ : Type*} [MeasurableSpace Θ] {P : Kernel Θ (EuclideanSpace ℝ ι)} {ρ : Measure Θ}
    {ε G : ℝ} {μhat : EuclideanSpace ℝ ι} {Shat : Matrix ι ι ℝ}
    (hbas : basPE P ρ ε = klBall (multivariateGaussian μhat Shat) (ε - G))
    (hS : Shat.PosSemidef) (hε : G ≤ ε) (x : EuclideanSpace ℝ ι) :
    basPERisk P ρ ε (fun ξ ↦ ⟪ξ, x⟫) =
      ⟪μhat, x⟫ + Real.sqrt (2 * (ε - G)) * Real.sqrt ⟪x, Shat.toEuclideanLin x⟫ := by
  rw [basPERisk_def, hbas,
    worstCaseRisk_klBall_multivariateGaussian_linear μhat x hS (sub_nonneg.mpr hε)]
/-- **Closed-form $\mathrm{BAS}_{\mathrm{PE}}$ Gaussian linear worst-case risk in a
reparameterized exponential family** when `P_{η̂} = multivariateGaussian μhat Shat`. -/
theorem basPERisk_multivariateGaussian_linear_eq
    {Θ E : Type*} [MeasurableSpace Θ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {μ₀ : Measure (EuclideanSpace ℝ ι)} [SigmaFinite μ₀]
    {h : EuclideanSpace ℝ ι → ℝ} {s : EuclideanSpace ℝ ι → E} {A : E → ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hh_pos : ∀ᵐ ξ ∂μ₀, 0 < h ξ)
    (hΩ_int : ∀ η ∈ Ω, Integrable (fun ξ ↦ h ξ * Real.exp ⟪η, s ξ⟫) μ₀)
    (hΩ_norm : ∀ η ∈ Ω, ∫ ξ, h ξ * Real.exp ⟪η, s ξ⟫ ∂μ₀ = Real.exp (A η))
    {P : Kernel Θ (EuclideanSpace ℝ ι)} {ρ : Measure Θ} [IsProbabilityMeasure ρ] {ηOf : Θ → E}
    (hP : ∀ᵐ θ ∂ρ, P θ = expFamilyMeasure μ₀ h s A (ηOf θ))
    (hΩ_ae : ∀ᵐ θ ∂ρ, ηOf θ ∈ Ω) (hη : Integrable ηOf ρ)
    (hA : Integrable (fun θ ↦ A (ηOf θ)) ρ) (hηhat : expectedNatParamMap ρ ηOf ∈ Ω)
    {μhat : EuclideanSpace ℝ ι} {Shat : Matrix ι ι ℝ}
    (hnom : expFamilyMeasure μ₀ h s A (expectedNatParamMap ρ ηOf) =
      multivariateGaussian μhat Shat)
    (hS : Shat.PosSemidef) {ε : ℝ} (hε : expectedLogPartitionGapMap ρ ηOf A ≤ ε)
    (x : EuclideanSpace ℝ ι) :
    basPERisk P ρ ε (fun ξ ↦ ⟪ξ, x⟫) = ⟪μhat, x⟫ +
      Real.sqrt (2 * (ε - expectedLogPartitionGapMap ρ ηOf A)) *
        Real.sqrt ⟪x, Shat.toEuclideanLin x⟫ := by
  have hbas := basPE_eq_klBall_of_expFamily hΩ hh_pos hΩ_int hΩ_norm hP hΩ_ae hη hA hηhat ε
  rw [hnom] at hbas
  exact basPERisk_eq_of_basPE_eq_klBall_multivariateGaussian hbas hS hε x
/-- **Closed-form two-stage Bayesian DRO Gaussian linear objective**. -/
theorem bdroRisk_multivariateGaussian_linear_eq
    {Θ : Type*} [MeasurableSpace Θ] {P : Kernel Θ (EuclideanSpace ℝ ι)} {ρ : Measure Θ}
    {ε : ℝ} (hε : 0 ≤ ε) {μOf : Θ → EuclideanSpace ℝ ι} {SOf : Θ → Matrix ι ι ℝ}
    (hP : ∀ᵐ θ ∂ρ, P θ = multivariateGaussian (μOf θ) (SOf θ))
    (hS : ∀ᵐ θ ∂ρ, (SOf θ).PosSemidef) {x : EuclideanSpace ℝ ι}
    (hμ_int : Integrable (fun θ ↦ ⟪μOf θ, x⟫) ρ)
    (hS_int : Integrable (fun θ ↦ Real.sqrt ⟪x, (SOf θ).toEuclideanLin x⟫) ρ) :
    bdroRisk P ρ ε (fun ξ ↦ ⟪ξ, x⟫) = (∫ θ, ⟪μOf θ, x⟫ ∂ρ) +
      Real.sqrt (2 * ε) * ∫ θ, Real.sqrt ⟪x, (SOf θ).toEuclideanLin x⟫ ∂ρ := by
  rw [bdroRisk_def]
  have hae : (fun θ ↦ worstCaseRisk (klBall (P θ) ε) (fun ξ ↦ ⟪ξ, x⟫)) =ᵐ[ρ]
      fun θ ↦ ⟪μOf θ, x⟫ + Real.sqrt (2 * ε) * Real.sqrt ⟪x, (SOf θ).toEuclideanLin x⟫ := by
    filter_upwards [hP, hS] with θ hPθ hSθ
    rw [hPθ, worstCaseRisk_klBall_multivariateGaussian_linear (μOf θ) x hSθ hε]
  rw [integral_congr_ae hae, integral_add hμ_int (hS_int.const_mul (Real.sqrt (2 * ε))),
    integral_const_mul]
/-- **Vector-mean form of the two-stage Bayesian DRO Gaussian linear objective**. -/
theorem bdroRisk_multivariateGaussian_linear_eq_inner_integral
    {Θ : Type*} [MeasurableSpace Θ] {P : Kernel Θ (EuclideanSpace ℝ ι)} {ρ : Measure Θ}
    {ε : ℝ} (hε : 0 ≤ ε) {μOf : Θ → EuclideanSpace ℝ ι} {SOf : Θ → Matrix ι ι ℝ}
    (hP : ∀ᵐ θ ∂ρ, P θ = multivariateGaussian (μOf θ) (SOf θ))
    (hS : ∀ᵐ θ ∂ρ, (SOf θ).PosSemidef) {x : EuclideanSpace ℝ ι}
    (hμ : Integrable μOf ρ)
    (hS_int : Integrable (fun θ ↦ Real.sqrt ⟪x, (SOf θ).toEuclideanLin x⟫) ρ) :
    bdroRisk P ρ ε (fun ξ ↦ ⟪ξ, x⟫) = ⟪∫ θ, μOf θ ∂ρ, x⟫ +
      Real.sqrt (2 * ε) * ∫ θ, Real.sqrt ⟪x, (SOf θ).toEuclideanLin x⟫ ∂ρ := by
  have hcomm : (fun θ ↦ ⟪μOf θ, x⟫) = fun θ ↦ (innerSL ℝ x) (μOf θ) := by
    ext θ; simp [real_inner_comm]
  have hμ_int : Integrable (fun θ ↦ ⟪μOf θ, x⟫) ρ := hcomm ▸ (innerSL ℝ x).integrable_comp hμ
  have hmean : ∫ θ, ⟪μOf θ, x⟫ ∂ρ = ⟪∫ θ, μOf θ ∂ρ, x⟫ := by
    rw [hcomm, (innerSL ℝ x).integral_comp_comm hμ, innerSL_apply_apply, real_inner_comm]
  rw [bdroRisk_multivariateGaussian_linear_eq hε hP hS hμ_int hS_int, hmean]
end GaussianLinearDualAndPrimal

/-! ### 3. Domain-Authentic Non-Vacuity Witness -/

section NonVacuity
/-- Concrete non-vacuity check on `gaussianReal 1 4` at KL radius `2` and decision `x = 3`. -/
theorem worstCaseRisk_klBall_gaussianReal_one_four_three :
    worstCaseRisk (klBall (gaussianReal 1 4) 2) (fun ξ ↦ ξ * 3) = 15 := by
  rw [worstCaseRisk_klBall_gaussianReal_linear 1 3 4 (by norm_num : (0 : ℝ) ≤ 2),
    NNReal.coe_ofNat, show (2 : ℝ) * 2 = 2 ^ 2 by norm_num,
    show (4 : ℝ) * 3 ^ 2 = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
    Real.sqrt_sq (by norm_num)]
  norm_num
end NonVacuity

end Papers.arxiv_2411_16829
