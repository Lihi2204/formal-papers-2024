module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Sanz-Alonso, Omar Al-Ghattas, "A
   First Course in Monte Carlo Methods", arXiv:2405.16359 (v1),
   https://arxiv.org/abs/2405.16359. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.GreedyMixture
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Variational Inference and Expectation Maximization

Formalization of Kullback-Leibler divergence for densities, the evidence lower-bound (ELBO),
the KL-ELBO identity and Bayesian interpretation, mean-field variational families, Coordinate
Ascent Variational Inference (CAVI), the Expectation Maximization (EM) algorithm, monotonicity of
the marginal log-likelihood along EM iterates, and the multinomial linkage model of Dempster,
Laird, and Rubin (1977).

## Source correspondence

Chapter 10 (`\label{chap:optimization}`, `booksamp.tex`, `arXiv:2405.16359v1`):
`\label{sec:VI}`, `\label{sec:KLandELBO}`, `\label{th:KLELBO}`, `\label{corollary:ELBO}`,
`\label{ex:bayesianinterpretation}`, `\label{sec:meanfield}`, `\label{theoremCAVI}`,
`\label{sec:EMalgorithm}`, `\label{eq:mainequation}`, `\label{alg:EM}`, `\label{th:EMmonotone}`,
and `\label{ex:7.3}`.
-/

open MeasureTheory Finset
open scoped ENNReal

namespace Papers.arxiv_2405_16359

@[expose] public section

/-! ### Private Helpers -/

section PrivateHelpers

variable {E : Type*} [MeasurableSpace E]

private lemma integrable_of_integral_pos {μ : Measure E} {f : E → ℝ}
    (hf : 0 < ∫ x, f x ∂μ) : Integrable f μ := by
  by_contra h; rw [integral_undef h] at hf; exact lt_irrefl 0 hf

private lemma integrable_of_integral_eq_one {μ : Measure E} {g : E → ℝ}
    (hg : ∫ x, g x ∂μ = 1) : Integrable g μ :=
  integrable_of_integral_pos (by linarith)

private lemma isProbabilityMeasure_withDensity_ofReal {μ : Measure E} {g : E → ℝ}
    (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x) (hg1 : ∫ x, g x ∂μ = 1) :
    IsProbabilityMeasure (μ.withDensity (ENNReal.ofReal ∘ g)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change ∫⁻ x, ENNReal.ofReal (g x) ∂μ = 1
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hg1) hg_nn, hg1,
    ENNReal.ofReal_one]

private lemma withDensity_ratio_eq {μ : Measure E} {g f : E → ℝ}
    (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (h_supp : ∀ᵐ x ∂μ, f x = 0 → g x = 0)
    (hf_m : AEMeasurable f μ) (hg_m : AEMeasurable g μ) :
    (μ.withDensity (ENNReal.ofReal ∘ f)).withDensity (fun x ↦ ENNReal.ofReal (g x / f x)) =
      μ.withDensity (ENNReal.ofReal ∘ g) := by
  have hf' : AEMeasurable (ENNReal.ofReal ∘ f) μ := ENNReal.measurable_ofReal.comp_aemeasurable hf_m
  have hr : AEMeasurable (fun x ↦ ENNReal.ofReal (g x / f x)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hg_m.div hf_m)
  ext s hs
  rw [withDensity_apply _ hs, withDensity_apply _ hs, restrict_withDensity hs,
    lintegral_withDensity_eq_lintegral_mul₀ hf'.restrict hr.restrict]
  refine setLIntegral_congr_fun_ae hs ?_
  filter_upwards [hg_nn, hf_nn, h_supp] with x _ hfx hsup _
  simp only [Pi.mul_apply, Function.comp_apply]
  by_cases hfx0 : f x = 0
  · simp [hfx0, hsup hfx0]
  · rw [← ENNReal.ofReal_mul hfx, mul_div_cancel₀ _ hfx0]

private lemma llr_withDensity_ae_eq {μ : Measure E} {g f : E → ℝ}
    (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (h_supp : ∀ᵐ x ∂μ, f x = 0 → g x = 0) (hg1 : ∫ x, g x ∂μ = 1) (hf1 : ∫ x, f x ∂μ = 1) :
    let νg := μ.withDensity (ENNReal.ofReal ∘ g)
    let νf := μ.withDensity (ENNReal.ofReal ∘ f)
    νg ≪ νf ∧ MeasureTheory.llr νg νf =ᵐ[νg] fun x ↦ Real.log (g x / f x) := by
  intro νg νf
  have hgm := (integrable_of_integral_eq_one hg1).aestronglyMeasurable.aemeasurable
  have hfm := (integrable_of_integral_eq_one hf1).aestronglyMeasurable.aemeasurable
  have : IsProbabilityMeasure νf := isProbabilityMeasure_withDensity_ofReal hf_nn hf1
  let r : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (g x / f x)
  have hrm : AEMeasurable r μ := ENNReal.measurable_ofReal.comp_aemeasurable (hgm.div hfm)
  have hνg : νg = νf.withDensity r := (withDensity_ratio_eq hg_nn hf_nn h_supp hfm hgm).symm
  have h_ac : νg ≪ νf := hνg ▸ withDensity_absolutelyContinuous νf r
  refine ⟨h_ac, ?_⟩
  have h_rn : νg.rnDeriv νf =ᵐ[νg] r := h_ac.ae_eq <| hνg ▸ Measure.rnDeriv_withDensity₀ νf
    (hrm.mono_ac (withDensity_absolutelyContinuous μ _))
  have h_acμ : νg ≪ μ := withDensity_absolutelyContinuous μ _
  filter_upwards [h_rn, h_acμ.ae_le hg_nn, h_acμ.ae_le hf_nn] with x hx hgx hfx
  rw [MeasureTheory.llr, hx]; simp only [r, ENNReal.toReal_ofReal (div_nonneg hgx hfx)]

private lemma log_div_mul_eq_sub_add {g fTilde c : ℝ} (hc : 0 < c)
    (hg : 0 ≤ g) (hf : 0 ≤ fTilde) (hsup : fTilde = 0 → g = 0) :
    Real.log (g / (fTilde / c)) * g = Real.log g * g - Real.log fTilde * g + Real.log c * g := by
  by_cases hg0 : g = 0
  · simp [hg0]
  · have hgp : 0 < g := lt_of_le_of_ne hg (Ne.symm hg0)
    have hfp : 0 < fTilde := lt_of_le_of_ne hf (Ne.symm fun h ↦ hg0 (hsup h))
    rw [Real.log_div hgp.ne' (div_pos hfp hc).ne', Real.log_div hfp.ne' hc.ne']; ring

end PrivateHelpers

/-! ### Kullback-Leibler Divergence for Densities -/

section DensityKL

variable {E : Type*} [MeasurableSpace E]

private lemma klDiv_withDensity_and_nonneg {μ : Measure E} {g f : E → ℝ}
    (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (h_supp : ∀ᵐ x ∂μ, f x = 0 → g x = 0) (hg1 : ∫ x, g x ∂μ = 1) (hf1 : ∫ x, f x ∂μ = 1)
    (h_int : Integrable (fun x ↦ Real.log (g x / f x) * g x) μ) :
    InformationTheory.klDiv (μ.withDensity (ENNReal.ofReal ∘ g))
      (μ.withDensity (ENNReal.ofReal ∘ f)) =
      ENNReal.ofReal (InformationTheory.densityKLDiv μ g f) ∧
      0 ≤ InformationTheory.densityKLDiv μ g f := by
  set νg := μ.withDensity (ENNReal.ofReal ∘ g)
  set νf := μ.withDensity (ENNReal.ofReal ∘ f)
  have hg' : AEMeasurable (ENNReal.ofReal ∘ g) μ := ENNReal.measurable_ofReal.comp_aemeasurable
    (integrable_of_integral_eq_one hg1).aestronglyMeasurable.aemeasurable
  have hlt : ∀ᵐ x ∂μ, (ENNReal.ofReal ∘ g) x < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have : IsProbabilityMeasure νg := isProbabilityMeasure_withDensity_ofReal hg_nn hg1
  have : IsProbabilityMeasure νf := isProbabilityMeasure_withDensity_ofReal hf_nn hf1
  obtain ⟨h_ac, h_llr⟩ := llr_withDensity_ae_eq hg_nn hf_nn h_supp hg1 hf1
  have h_smul : (fun x ↦ ((ENNReal.ofReal ∘ g) x).toReal • Real.log (g x / f x)) =ᵐ[μ]
      fun x ↦ g x * Real.log (g x / f x) :=
    hg_nn.mono fun x hgx ↦ by
      simp only [Function.comp_apply, ENNReal.toReal_ofReal hgx, smul_eq_mul]
  have h_int_comm : Integrable (fun x ↦ g x * Real.log (g x / f x)) μ :=
    h_int.congr (ae_of_all _ fun x ↦ mul_comm _ _)
  have h_llr_int : Integrable (MeasureTheory.llr νg νf) νg := by
    rw [integrable_congr h_llr, integrable_withDensity_iff_integrable_smul₀' hg' hlt]
    exact h_int_comm.congr h_smul.symm
  have h_eq : ∫ x, MeasureTheory.llr νg νf x ∂νg = InformationTheory.densityKLDiv μ g f := by
    rw [integral_congr_ae h_llr, integral_withDensity_eq_integral_toReal_smul₀ hg' hlt,
      InformationTheory.densityKLDiv_def]
    exact integral_congr_ae h_smul
  refine ⟨?_, ?_⟩
  · rw [InformationTheory.klDiv_of_ac_of_integrable h_ac h_llr_int, h_eq, probReal_univ,
      probReal_univ, add_sub_cancel_right]
  · have hnn := InformationTheory.integral_llr_add_sub_measure_univ_nonneg h_ac h_llr_int
    rwa [h_eq, probReal_univ, probReal_univ, add_sub_cancel_right] at hnn

/-- Connection between `InformationTheory.klDiv` of two probability densities with compatible
support and the density-form integral `InformationTheory.densityKLDiv`. -/
theorem klDiv_withDensity_eq_ofReal_densityKL {μ : Measure E} {g f : E → ℝ}
    (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (h_supp : ∀ᵐ x ∂μ, f x = 0 → g x = 0) (hg1 : ∫ x, g x ∂μ = 1) (hf1 : ∫ x, f x ∂μ = 1)
    (h_int : Integrable (fun x ↦ Real.log (g x / f x) * g x) μ) :
    InformationTheory.klDiv (μ.withDensity (ENNReal.ofReal ∘ g))
      (μ.withDensity (ENNReal.ofReal ∘ f)) =
      ENNReal.ofReal (InformationTheory.densityKLDiv μ g f) :=
  (klDiv_withDensity_and_nonneg hg_nn hf_nn h_supp hg1 hf1 h_int).1

/-- Gibbs' inequality in density form: the Kullback-Leibler divergence between probability densities
with compatible support is nonnegative. -/
theorem densityKL_nonneg {μ : Measure E} {g f : E → ℝ}
    (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (h_supp : ∀ᵐ x ∂μ, f x = 0 → g x = 0) (hg1 : ∫ x, g x ∂μ = 1) (hf1 : ∫ x, f x ∂μ = 1)
    (h_int : Integrable (fun x ↦ Real.log (g x / f x) * g x) μ) :
    0 ≤ InformationTheory.densityKLDiv μ g f :=
  (klDiv_withDensity_and_nonneg hg_nn hf_nn h_supp hg1 hf1 h_int).2

/-- The real value of `InformationTheory.klDiv` for two probability densities with compatible
support equals `InformationTheory.densityKLDiv`. -/
theorem toReal_klDiv_withDensity_eq_densityKL {μ : Measure E} {g f : E → ℝ}
    (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (h_supp : ∀ᵐ x ∂μ, f x = 0 → g x = 0) (hg1 : ∫ x, g x ∂μ = 1) (hf1 : ∫ x, f x ∂μ = 1)
    (h_int : Integrable (fun x ↦ Real.log (g x / f x) * g x) μ) :
    (InformationTheory.klDiv (μ.withDensity (ENNReal.ofReal ∘ g))
      (μ.withDensity (ENNReal.ofReal ∘ f))).toReal = InformationTheory.densityKLDiv μ g f := by
  obtain ⟨hkl, hnn⟩ := klDiv_withDensity_and_nonneg hg_nn hf_nn h_supp hg1 hf1 h_int
  rw [hkl, ENNReal.toReal_ofReal hnn]

/-- Converse Gibbs' inequality in density form: the Kullback-Leibler divergence between
probability densities with compatible support vanishes iff they agree almost everywhere. -/
theorem densityKL_eq_zero_iff {μ : Measure E} [SigmaFinite μ] {g f : E → ℝ}
    (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (h_supp : ∀ᵐ x ∂μ, f x = 0 → g x = 0) (hg1 : ∫ x, g x ∂μ = 1) (hf1 : ∫ x, f x ∂μ = 1)
    (h_int : Integrable (fun x ↦ Real.log (g x / f x) * g x) μ) :
    InformationTheory.densityKLDiv μ g f = 0 ↔ g =ᵐ[μ] f := by
  set νg := μ.withDensity (ENNReal.ofReal ∘ g)
  set νf := μ.withDensity (ENNReal.ofReal ∘ f)
  have hg' : AEMeasurable (ENNReal.ofReal ∘ g) μ := ENNReal.measurable_ofReal.comp_aemeasurable
    (integrable_of_integral_eq_one hg1).aestronglyMeasurable.aemeasurable
  have hf' : AEMeasurable (ENNReal.ofReal ∘ f) μ := ENNReal.measurable_ofReal.comp_aemeasurable
    (integrable_of_integral_eq_one hf1).aestronglyMeasurable.aemeasurable
  have : IsProbabilityMeasure νg := isProbabilityMeasure_withDensity_ofReal hg_nn hg1
  have : IsProbabilityMeasure νf := isProbabilityMeasure_withDensity_ofReal hf_nn hf1
  have h_kl := klDiv_withDensity_eq_ofReal_densityKL hg_nn hf_nn h_supp hg1 hf1 h_int
  constructor
  · intro h0
    have hae := (withDensity_eq_iff_of_sigmaFinite hg' hf').mp <|
      InformationTheory.klDiv_eq_zero_iff.mp (by rw [h_kl, h0, ENNReal.ofReal_zero])
    filter_upwards [hae, hg_nn, hf_nn] with x hx hgx hfx
    simpa [Function.comp_apply, ENNReal.ofReal_eq_ofReal_iff hgx hfx] using hx
  · intro hgf
    rw [InformationTheory.densityKLDiv_def, integral_congr_ae (hgf.mono fun x hx ↦ by rw [hx]),
      ← InformationTheory.densityKLDiv_def]
    exact InformationTheory.densityKLDiv_self μ f

end DensityKL

/-! ### Evidence Lower-Bound (ELBO) and Bayesian Interpretation -/

section ELBO

variable {E : Type*} [MeasurableSpace E]

/-- Evidence lower-bound (ELBO) of a density `g` with respect to an unnormalized target density
`fTilde`: $\mathrm{ELBO}(g) = \int \log \tilde{f}(x) \, g(x) \, d\mu(x) -
\int \log g(x) \, g(x) \, d\mu(x)$. -/
noncomputable def elbo (μ : Measure E) (g fTilde : E → ℝ) : ℝ :=
  (∫ x, Real.log (fTilde x) * g x ∂μ) - ∫ x, Real.log (g x) * g x ∂μ

@[simp] theorem elbo_def (μ : Measure E) (g fTilde : E → ℝ) :
    elbo μ g fTilde = (∫ x, Real.log (fTilde x) * g x ∂μ) - ∫ x, Real.log (g x) * g x ∂μ := rfl

private lemma normalized_target_kl_hyps {μ : Measure E} {g f fTilde : E → ℝ} {c : ℝ}
    (hc : 0 < c) (hf_eq : ∀ x, f x = fTilde x / c)
    (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x) (hfT_nn : ∀ᵐ x ∂μ, 0 ≤ fTilde x)
    (h_supp : ∀ᵐ x ∂μ, fTilde x = 0 → g x = 0) (hg1 : ∫ x, g x ∂μ = 1)
    (h_int_g : Integrable (fun x ↦ Real.log (g x) * g x) μ)
    (h_int_fT : Integrable (fun x ↦ Real.log (fTilde x) * g x) μ) :
    (∀ᵐ x ∂μ, 0 ≤ f x) ∧ (∀ᵐ x ∂μ, f x = 0 → g x = 0) ∧
      Integrable (fun x ↦ Real.log (g x / f x) * g x) μ := by
  refine ⟨hfT_nn.mono fun x hfx ↦ hf_eq x ▸ div_nonneg hfx hc.le,
    h_supp.mono fun x hsup h0 ↦ hsup ((div_eq_zero_iff.mp (hf_eq x ▸ h0)).resolve_right hc.ne'),
    ((h_int_g.sub h_int_fT).add ((integrable_of_integral_eq_one hg1).const_mul (Real.log c))).congr
      ?_⟩
  filter_upwards [hg_nn, hfT_nn, h_supp] with x hgx hfx hsup
  exact hf_eq x ▸ (log_div_mul_eq_sub_add hc hgx hfx hsup).symm

/-- Relationship between Kullback-Leibler divergence and the evidence lower-bound: if
$f = \tilde{f} / c$ with $c > 0$ and $g$ is a probability density with compatible support, then
$D_{\mathrm{KL}}(g \parallel f) = -\mathrm{ELBO}(g) + \log c$. -/
theorem klDiv_eq_neg_elbo_add_log {μ : Measure E} {g f fTilde : E → ℝ} {c : ℝ}
    (hc : 0 < c) (hf_eq : ∀ x, f x = fTilde x / c)
    (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x) (hfT_nn : ∀ᵐ x ∂μ, 0 ≤ fTilde x)
    (h_supp : ∀ᵐ x ∂μ, fTilde x = 0 → g x = 0) (hg1 : ∫ x, g x ∂μ = 1)
    (h_int_g : Integrable (fun x ↦ Real.log (g x) * g x) μ)
    (h_int_fT : Integrable (fun x ↦ Real.log (fTilde x) * g x) μ) :
    InformationTheory.densityKLDiv μ g f = -elbo μ g fTilde + Real.log c := by
  have hg_int := integrable_of_integral_eq_one hg1
  have hsub : Integrable (fun x ↦ Real.log (g x) * g x - Real.log (fTilde x) * g x) μ :=
    h_int_g.sub h_int_fT
  have h_ae : (fun x ↦ g x * Real.log (g x / f x)) =ᵐ[μ]
      fun x ↦ Real.log (g x) * g x - Real.log (fTilde x) * g x + Real.log c * g x := by
    filter_upwards [hg_nn, hfT_nn, h_supp] with x hgx hfx hsup
    rw [mul_comm]
    exact hf_eq x ▸ log_div_mul_eq_sub_add hc hgx hfx hsup
  rw [InformationTheory.densityKLDiv_def, integral_congr_ae h_ae,
    integral_add hsub (hg_int.const_mul (Real.log c)),
    integral_sub h_int_g h_int_fT, integral_const_mul, hg1, mul_one, elbo]
  ring

/-- Canonical measure-theoretic form of the KL-ELBO identity: for normalized target
$f = \tilde{f} / c$ and probability density $g$ with compatible support, the real value of
`InformationTheory.klDiv` equals $-\mathrm{ELBO}(g) + \log c$. -/
theorem toReal_klDiv_withDensity_eq_neg_elbo_add_log {μ : Measure E} {g f fTilde : E → ℝ} {c : ℝ}
    (hc : 0 < c) (hf_eq : ∀ x, f x = fTilde x / c)
    (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x) (hfT_nn : ∀ᵐ x ∂μ, 0 ≤ fTilde x)
    (h_supp : ∀ᵐ x ∂μ, fTilde x = 0 → g x = 0) (hg1 : ∫ x, g x ∂μ = 1) (hf1 : ∫ x, f x ∂μ = 1)
    (h_int_g : Integrable (fun x ↦ Real.log (g x) * g x) μ)
    (h_int_fT : Integrable (fun x ↦ Real.log (fTilde x) * g x) μ) :
    (InformationTheory.klDiv (μ.withDensity (ENNReal.ofReal ∘ g))
      (μ.withDensity (ENNReal.ofReal ∘ f))).toReal = -elbo μ g fTilde + Real.log c := by
  obtain ⟨hf_nn, h_supp_f, h_kl_int⟩ :=
    normalized_target_kl_hyps hc hf_eq hg_nn hfT_nn h_supp hg1 h_int_g h_int_fT
  rw [toReal_klDiv_withDensity_eq_densityKL hg_nn hf_nn h_supp_f hg1 hf1 h_kl_int]
  exact klDiv_eq_neg_elbo_add_log hc hf_eq hg_nn hfT_nn h_supp hg1 h_int_g h_int_fT

/-- Lower-bound property of the ELBO: for any probability density $g$ with support contained in
that of $f = \tilde{f} / c$, $\mathrm{ELBO}(g) \le \log c$. -/
theorem elbo_le_log_normConst {μ : Measure E} {g f fTilde : E → ℝ} {c : ℝ}
    (hc : 0 < c) (hf_eq : ∀ x, f x = fTilde x / c)
    (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x) (hfT_nn : ∀ᵐ x ∂μ, 0 ≤ fTilde x)
    (h_supp : ∀ᵐ x ∂μ, fTilde x = 0 → g x = 0) (hg1 : ∫ x, g x ∂μ = 1) (hf1 : ∫ x, f x ∂μ = 1)
    (h_int_g : Integrable (fun x ↦ Real.log (g x) * g x) μ)
    (h_int_fT : Integrable (fun x ↦ Real.log (fTilde x) * g x) μ) :
    elbo μ g fTilde ≤ Real.log c := by
  obtain ⟨hf_nn, h_supp_f, h_kl_int⟩ :=
    normalized_target_kl_hyps hc hf_eq hg_nn hfT_nn h_supp hg1 h_int_g h_int_fT
  have h_id := klDiv_eq_neg_elbo_add_log hc hf_eq hg_nn hfT_nn h_supp hg1 h_int_g h_int_fT
  have h_nn := densityKL_nonneg hg_nn hf_nn h_supp_f hg1 hf1 h_kl_int
  linarith

/-- The ELBO attains the log normalizing constant $\log c$ if and only if the variational density
$g$ agrees almost everywhere with the normalized target density $f = \tilde{f} / c$. -/
theorem elbo_eq_log_normConst_iff {μ : Measure E} [SigmaFinite μ] {g f fTilde : E → ℝ} {c : ℝ}
    (hc : 0 < c) (hf_eq : ∀ x, f x = fTilde x / c)
    (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x) (hfT_nn : ∀ᵐ x ∂μ, 0 ≤ fTilde x)
    (h_supp : ∀ᵐ x ∂μ, fTilde x = 0 → g x = 0) (hg1 : ∫ x, g x ∂μ = 1) (hf1 : ∫ x, f x ∂μ = 1)
    (h_int_g : Integrable (fun x ↦ Real.log (g x) * g x) μ)
    (h_int_fT : Integrable (fun x ↦ Real.log (fTilde x) * g x) μ) :
    elbo μ g fTilde = Real.log c ↔ g =ᵐ[μ] f := by
  obtain ⟨hf_nn, h_supp_f, h_kl_int⟩ :=
    normalized_target_kl_hyps hc hf_eq hg_nn hfT_nn h_supp hg1 h_int_g h_int_fT
  have h_id := klDiv_eq_neg_elbo_add_log hc hf_eq hg_nn hfT_nn h_supp hg1 h_int_g h_int_fT
  have h_zero := densityKL_eq_zero_iff hg_nn hf_nn h_supp_f hg1 hf1 h_kl_int
  exact ⟨fun h ↦ h_zero.mp (by linarith), fun h ↦ by linarith [h_zero.mpr h]⟩

/-- Bayesian interpretation of the ELBO: when the unnormalized posterior is
$\tilde{f}(\theta) = \mathrm{lik}(\theta)\,\mathrm{prior}(\theta)$, the ELBO decomposes as the
expected log-likelihood minus the KL-divergence from the prior. -/
theorem bayesian_elbo_eq_expectedLogLik_sub_klDiv {μ : Measure E} {g lik prior fTilde : E → ℝ}
    (hfTilde : ∀ θ, fTilde θ = lik θ * prior θ)
    (hg_nn : ∀ᵐ θ ∂μ, 0 ≤ g θ) (hlik_nn : ∀ᵐ θ ∂μ, 0 ≤ lik θ) (hpri_nn : ∀ᵐ θ ∂μ, 0 ≤ prior θ)
    (h_supp_lik : ∀ᵐ θ ∂μ, lik θ = 0 → g θ = 0) (h_supp_pri : ∀ᵐ θ ∂μ, prior θ = 0 → g θ = 0)
    (h_int_lik : Integrable (fun θ ↦ Real.log (lik θ) * g θ) μ)
    (h_int_pri : Integrable (fun θ ↦ Real.log (prior θ) * g θ) μ)
    (h_int_g : Integrable (fun θ ↦ Real.log (g θ) * g θ) μ) :
    elbo μ g fTilde =
      (∫ θ, Real.log (lik θ) * g θ ∂μ) - InformationTheory.densityKLDiv μ g prior := by
  have h_prod : (fun θ ↦ Real.log (fTilde θ) * g θ) =ᵐ[μ]
      fun θ ↦ Real.log (lik θ) * g θ + Real.log (prior θ) * g θ := by
    filter_upwards [hg_nn, hlik_nn, hpri_nn, h_supp_lik, h_supp_pri] with θ _ _ _ hsl hsp
    rw [hfTilde θ]
    by_cases hg0 : g θ = 0
    · simp [hg0]
    · rw [Real.log_mul (fun h ↦ hg0 (hsl h)) (fun h ↦ hg0 (hsp h)), add_mul]
  have h_kl : (fun θ ↦ g θ * Real.log (g θ / prior θ)) =ᵐ[μ]
      fun θ ↦ Real.log (g θ) * g θ - Real.log (prior θ) * g θ := by
    filter_upwards [hg_nn, hpri_nn, h_supp_pri] with θ _ _ hsp
    by_cases hg0 : g θ = 0
    · simp [hg0]
    · rw [mul_comm, Real.log_div hg0 (fun h ↦ hg0 (hsp h)), sub_mul]
  rw [elbo, InformationTheory.densityKLDiv_def, integral_congr_ae h_prod,
    integral_add h_int_lik h_int_pri, integral_congr_ae h_kl, integral_sub h_int_g h_int_pri]
  ring

end ELBO

/-! ### Mean-Field Variational Family and CAVI -/

section MeanFieldCAVI

/-- A density $g$ on $\mathbb{R}^d$ belongs to the mean-field family with coordinate marginals
$g_i$ if $g(x) = \prod_{i=1}^d g_i(x_i)$ for all $x \in \mathbb{R}^d$. -/
def IsMeanFieldDensity {d : ℕ} (g : (Fin d → ℝ) → ℝ) (gi : Fin d → ℝ → ℝ) : Prop :=
  ∀ x, g x = ∏ i : Fin d, gi i (x i)

@[simp] theorem isMeanFieldDensity_iff {d : ℕ} (g : (Fin d → ℝ) → ℝ) (gi : Fin d → ℝ → ℝ) :
    IsMeanFieldDensity g gi ↔ ∀ x, g x = ∏ i : Fin d, gi i (x i) := Iff.rfl

/-- Mean-field product density on $\mathbb{R}^{n+1}$ obtained by placing `g_i` in coordinate `i`
and `gOther` in the remaining $n$ coordinates via `i.succAbove`. -/
noncomputable def meanFieldDensityWith {n : ℕ} (i : Fin (n + 1)) (g_i : ℝ → ℝ)
    (gOther : Fin n → ℝ → ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  g_i (x i) * ∏ j : Fin n, gOther j (x (i.succAbove j))

@[simp] theorem meanFieldDensityWith_apply {n : ℕ} (i : Fin (n + 1)) (g_i : ℝ → ℝ)
    (gOther : Fin n → ℝ → ℝ) (x : Fin (n + 1) → ℝ) :
    meanFieldDensityWith i g_i gOther x =
      g_i (x i) * ∏ j : Fin n, gOther j (x (i.succAbove j)) := rfl

/-- `meanFieldDensityWith i g_i gOther` belongs to the mean-field family with coordinate
densities `i.insertNth g_i gOther`. -/
theorem isMeanFieldDensity_meanFieldDensityWith {n : ℕ} (i : Fin (n + 1)) (g_i : ℝ → ℝ)
    (gOther : Fin n → ℝ → ℝ) :
    IsMeanFieldDensity (meanFieldDensityWith i g_i gOther)
      (i.insertNth (α := fun _ ↦ ℝ → ℝ) g_i gOther) := fun x ↦ by
  rw [Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same]
  simp only [Fin.insertNth_apply_succAbove, meanFieldDensityWith]

/-- Expected log-target over all coordinates other than `i`:
$\mathbb{E}_{g_{-i}}[\log f(x_i, x_{-i})]$. -/
noncomputable def caviLogFactor {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ)
    (gOther : Fin n → ℝ → ℝ) (i : Fin (n + 1)) (x_i : ℝ) : ℝ :=
  ∫ xMinus : Fin n → ℝ,
    Real.log (f (i.insertNth (α := fun _ ↦ ℝ) x_i xMinus)) * ∏ j : Fin n, gOther j (xMinus j)

@[simp] theorem caviLogFactor_apply {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ)
    (gOther : Fin n → ℝ → ℝ) (i : Fin (n + 1)) (x_i : ℝ) :
    caviLogFactor f gOther i x_i = ∫ xMinus : Fin n → ℝ,
      Real.log (f (i.insertNth (α := fun _ ↦ ℝ) x_i xMinus)) *
        ∏ j : Fin n, gOther j (xMinus j) := rfl

/-- Unnormalized CAVI optimal coordinate density
$\tilde{g}_i^*(x_i) = \exp(\mathbb{E}_{g_{-i}}[\log f(x_i, x_{-i})])$. -/
noncomputable def caviOptimalUnnorm {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ)
    (gOther : Fin n → ℝ → ℝ) (i : Fin (n + 1)) (x_i : ℝ) : ℝ :=
  Real.exp (caviLogFactor f gOther i x_i)

@[simp] theorem caviOptimalUnnorm_apply {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ)
    (gOther : Fin n → ℝ → ℝ) (i : Fin (n + 1)) (x_i : ℝ) :
    caviOptimalUnnorm f gOther i x_i = Real.exp (caviLogFactor f gOther i x_i) := rfl

/-- Normalized CAVI optimal coordinate density
$g_i^*(x_i) = \tilde{g}_i^*(x_i) / \int \tilde{g}_i^*(t)\,dt$. -/
noncomputable def caviOptimalFactor {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ)
    (gOther : Fin n → ℝ → ℝ) (i : Fin (n + 1)) (x_i : ℝ) : ℝ :=
  caviOptimalUnnorm f gOther i x_i / ∫ t, caviOptimalUnnorm f gOther i t

@[simp] theorem caviOptimalFactor_apply {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ)
    (gOther : Fin n → ℝ → ℝ) (i : Fin (n + 1)) (x_i : ℝ) :
    caviOptimalFactor f gOther i x_i =
      caviOptimalUnnorm f gOther i x_i / ∫ t, caviOptimalUnnorm f gOther i t := rfl

private lemma integral_caviOptimalUnnorm_pos {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    {gOther : Fin n → ℝ → ℝ} {i : Fin (n + 1)}
    (hZ_int : Integrable (caviOptimalUnnorm f gOther i) volume) :
    0 < ∫ t, caviOptimalUnnorm f gOther i t := by
  have hnn : 0 ≤ caviOptimalUnnorm f gOther i := fun _ ↦ (Real.exp_pos _).le
  rw [integral_pos_iff_support_of_nonneg hnn hZ_int]
  have hsupp : Function.support (caviOptimalUnnorm f gOther i) = Set.univ := by
    ext t; simp [Function.mem_support, caviOptimalUnnorm, (Real.exp_pos _).ne']
  rw [hsupp]; simp

private lemma cavi_logTarget_fubini {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    {g_i : ℝ → ℝ} {gOther : Fin n → ℝ → ℝ} {i : Fin (n + 1)}
    (h_int_f : Integrable (fun x ↦ Real.log (f x) * meanFieldDensityWith i g_i gOther x) volume) :
    Integrable (fun t ↦ caviLogFactor f gOther i t * g_i t) volume ∧
      ∫ x, Real.log (f x) * meanFieldDensityWith i g_i gOther x =
        ∫ t, caviLogFactor f gOther i t * g_i t := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
  have hmp : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
  have he_eq (p : ℝ × (Fin n → ℝ)) :
      Real.log (f (e p)) * meanFieldDensityWith i g_i gOther (e p) =
        g_i p.1 * (Real.log (f (i.insertNth (α := fun _ ↦ ℝ) p.1 p.2)) *
          ∏ j : Fin n, gOther j (p.2 j)) := by
    have he : e p = i.insertNth (α := fun _ ↦ ℝ) p.1 p.2 := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
    rw [he, meanFieldDensityWith, Fin.insertNth_apply_same]
    simp only [Fin.insertNth_apply_succAbove]; ring
  have h_comp_int : Integrable
      (fun p : ℝ × (Fin n → ℝ) ↦
        g_i p.1 * (Real.log (f (i.insertNth (α := fun _ ↦ ℝ) p.1 p.2)) *
          ∏ j : Fin n, gOther j (p.2 j))) (volume.prod volume) :=
    ((hmp.integrable_comp_emb e.measurableEmbedding).mpr h_int_f).congr (ae_of_all _ he_eq)
  have h_inner (t : ℝ) :
      ∫ xMinus : Fin n → ℝ, g_i t * (Real.log (f (i.insertNth (α := fun _ ↦ ℝ) t xMinus)) *
        ∏ j : Fin n, gOther j (xMinus j)) = caviLogFactor f gOther i t * g_i t := by
    rw [integral_const_mul, mul_comm, caviLogFactor]
  refine ⟨by simpa only [h_inner] using h_comp_int.integral_prod_left, ?_⟩
  rw [← hmp.integral_comp', integral_congr_ae (ae_of_all _ he_eq), Measure.volume_eq_prod,
    integral_prod _ h_comp_int]
  simp_rw [h_inner]

private lemma meanField_entropy_eq_sum {n : ℕ} (i : Fin (n + 1))
    {g_i : ℝ → ℝ} {gOther : Fin n → ℝ → ℝ}
    (hgi_nn : ∀ᵐ t, 0 ≤ g_i t) (hgO_nn : ∀ j, ∀ᵐ t, 0 ≤ gOther j t)
    (hgi1 : ∫ t, g_i t = 1) (hgO1 : ∀ j, ∫ t, gOther j t = 1)
    (h_int_gi : Integrable (fun t ↦ Real.log (g_i t) * g_i t) volume)
    (h_int_gO : ∀ j, Integrable (fun t ↦ Real.log (gOther j t) * gOther j t) volume) :
    ∫ x, Real.log (meanFieldDensityWith i g_i gOther x) * meanFieldDensityWith i g_i gOther x =
      (∫ t, Real.log (g_i t) * g_i t) + ∑ j : Fin n, ∫ t, Real.log (gOther j t) * gOther j t := by
  let gAll : Fin (n + 1) → ℝ → ℝ := i.insertNth (α := fun _ ↦ ℝ → ℝ) g_i gOther
  have hgAll_nn (k : Fin (n + 1)) : ∀ᵐ t, 0 ≤ gAll k t :=
    Fin.succAboveCases (α := fun k ↦ ∀ᵐ t, 0 ≤ gAll k t) i
      (by simpa [gAll] using hgi_nn) (fun j ↦ by simpa [gAll] using hgO_nn j) k
  have hgAll_one (k : Fin (n + 1)) : ∫ t, gAll k t = 1 :=
    Fin.succAboveCases (α := fun k ↦ ∫ t, gAll k t = 1) i
      (by simpa [gAll] using hgi1) (fun j ↦ by simpa [gAll] using hgO1 j) k
  have hgAll_log (k : Fin (n + 1)) : Integrable (fun t ↦ Real.log (gAll k t) * gAll k t) volume :=
    Fin.succAboveCases (α := fun k ↦ Integrable (fun t ↦ Real.log (gAll k t) * gAll k t) volume) i
      (by simpa [gAll] using h_int_gi) (fun j ↦ by simpa [gAll] using h_int_gO j) k
  classical
  let term (k m : Fin (n + 1)) (t : ℝ) : ℝ :=
    if m = k then Real.log (gAll k t) * gAll k t else gAll m t
  have hterm_prod (k : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
      Real.log (gAll k (x k)) * ∏ m : Fin (n + 1), gAll m (x m) =
        ∏ m : Fin (n + 1), term k m (x m) := by
    rw [Fin.prod_univ_succAbove (fun m ↦ gAll m (x m)) k,
      Fin.prod_univ_succAbove (fun m ↦ term k m (x m)) k, ← mul_assoc]
    congr 1
    · simp [term]
    · exact Finset.prod_congr rfl fun j _ ↦ by simp [term, Fin.succAbove_ne]
  have hterm_int (k : Fin (n + 1)) :
      Integrable (fun x : Fin (n + 1) → ℝ ↦ ∏ m : Fin (n + 1), term k m (x m)) volume :=
    Integrable.fin_nat_prod (μ := fun _ ↦ volume) fun m ↦ by
      by_cases hmk : m = k
      · subst hmk; simpa [term] using hgAll_log m
      · simpa [term, hmk] using integrable_of_integral_eq_one (hgAll_one m)
  have hterm_val (k : Fin (n + 1)) :
      ∫ x : Fin (n + 1) → ℝ, ∏ m : Fin (n + 1), term k m (x m) =
        ∫ t, Real.log (gAll k t) * gAll k t := by
    rw [integral_fin_nat_prod_volume_eq_prod, Fin.prod_univ_succAbove _ k]
    simp [term, Fin.succAbove_ne, hgAll_one]
  have hae_all : ∀ᵐ x : Fin (n + 1) → ℝ, ∀ k : Fin (n + 1), 0 ≤ gAll k (x k) :=
    ae_all_iff.mpr fun k ↦
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) k).ae
        (hgAll_nn k)
  have h_log_ae : (fun x ↦ Real.log (meanFieldDensityWith i g_i gOther x) *
      meanFieldDensityWith i g_i gOther x) =ᵐ[volume]
      fun x ↦ ∑ k : Fin (n + 1), ∏ m : Fin (n + 1), term k m (x m) := by
    filter_upwards [hae_all] with x _
    rw [isMeanFieldDensity_meanFieldDensityWith i g_i gOther x]
    by_cases hzero : ∃ m : Fin (n + 1), gAll m (x m) = 0
    · obtain ⟨m, hm⟩ := hzero
      have hp0 : ∏ k : Fin (n + 1), gAll k (x k) = 0 := Finset.prod_eq_zero (Finset.mem_univ m) hm
      rw [hp0, mul_zero]
      exact (Finset.sum_eq_zero fun k _ ↦ by rw [← hterm_prod k x, hp0, mul_zero]).symm
    · push Not at hzero
      rw [Real.log_prod (fun k _ ↦ hzero k), Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ hterm_prod k x
  rw [integral_congr_ae h_log_ae, integral_finsetSum _ fun k _ ↦ hterm_int k]
  simp_rw [hterm_val]
  rw [Fin.sum_univ_succAbove _ i]; simp [gAll]

/-- Coordinate-wise ELBO decomposition for mean-field variational inference: holding the other
factors `gOther` fixed, the ELBO equals the negative KL-divergence between `g_i` and the
normalized CAVI update `caviOptimalFactor f gOther i`, plus a constant independent of `g_i`. -/
theorem elbo_meanField_eq_neg_klDiv_add_const {n : ℕ} {i : Fin (n + 1)}
    {f : (Fin (n + 1) → ℝ) → ℝ} {g_i : ℝ → ℝ} {gOther : Fin n → ℝ → ℝ}
    (hgi_nn : ∀ᵐ t, 0 ≤ g_i t) (hgO_nn : ∀ j, ∀ᵐ t, 0 ≤ gOther j t)
    (hgi1 : ∫ t, g_i t = 1) (hgO1 : ∀ j, ∫ t, gOther j t = 1)
    (h_int_f : Integrable (fun x ↦ Real.log (f x) * meanFieldDensityWith i g_i gOther x) volume)
    (h_int_gi : Integrable (fun t ↦ Real.log (g_i t) * g_i t) volume)
    (h_int_gO : ∀ j, Integrable (fun t ↦ Real.log (gOther j t) * gOther j t) volume)
    (hZ_int : Integrable (caviOptimalUnnorm f gOther i) volume) :
    elbo volume (meanFieldDensityWith i g_i gOther) f =
      -InformationTheory.densityKLDiv volume g_i (caviOptimalFactor f gOther i) +
        (Real.log (∫ t, caviOptimalUnnorm f gOther i t) -
          ∑ j : Fin n, ∫ t, Real.log (gOther j t) * gOther j t) := by
  have hZ_pos := integral_caviOptimalUnnorm_pos hZ_int
  obtain ⟨h_int_cavi, h_fub⟩ := cavi_logTarget_fubini h_int_f
  have h_ent := meanField_entropy_eq_sum i hgi_nn hgO_nn hgi1 hgO1 h_int_gi h_int_gO
  have h_log_unnorm : (fun t ↦ Real.log (caviOptimalUnnorm f gOther i t) * g_i t) =
      fun t ↦ caviLogFactor f gOther i t * g_i t := by ext t; simp [caviOptimalUnnorm]
  have h_kl := klDiv_eq_neg_elbo_add_log hZ_pos
    (f := caviOptimalFactor f gOther i) (fTilde := caviOptimalUnnorm f gOther i)
    (fun _ ↦ rfl) hgi_nn (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    (ae_of_all _ fun _ h0 ↦ absurd h0 (Real.exp_pos _).ne') hgi1 h_int_gi
    (h_log_unnorm ▸ h_int_cavi)
  have h_1d : elbo volume g_i (caviOptimalUnnorm f gOther i) =
      (∫ t, caviLogFactor f gOther i t * g_i t) - ∫ t, Real.log (g_i t) * g_i t := by
    rw [elbo, h_log_unnorm]
  rw [elbo, h_fub, h_ent]; linarith

private lemma cavi_elbo_gap {n : ℕ} {i : Fin (n + 1)}
    {f : (Fin (n + 1) → ℝ) → ℝ} {g_i : ℝ → ℝ} {gOther : Fin n → ℝ → ℝ}
    (hgi_nn : ∀ᵐ t, 0 ≤ g_i t) (hgO_nn : ∀ j, ∀ᵐ t, 0 ≤ gOther j t)
    (hgi1 : ∫ t, g_i t = 1) (hgO1 : ∀ j, ∫ t, gOther j t = 1)
    (h_int_f : Integrable (fun x ↦ Real.log (f x) * meanFieldDensityWith i g_i gOther x) volume)
    (h_int_opt : Integrable (fun x ↦ Real.log (f x) *
      meanFieldDensityWith i (caviOptimalFactor f gOther i) gOther x) volume)
    (h_int_gi : Integrable (fun t ↦ Real.log (g_i t) * g_i t) volume)
    (h_int_gO : ∀ j, Integrable (fun t ↦ Real.log (gOther j t) * gOther j t) volume)
    (hZ_int : Integrable (caviOptimalUnnorm f gOther i) volume) :
    let gStar := caviOptimalFactor f gOther i
    elbo volume (meanFieldDensityWith i gStar gOther) f -
        elbo volume (meanFieldDensityWith i g_i gOther) f =
        InformationTheory.densityKLDiv volume g_i gStar ∧
      0 ≤ InformationTheory.densityKLDiv volume g_i gStar ∧
      (InformationTheory.densityKLDiv volume g_i gStar = 0 ↔ g_i =ᵐ[volume] gStar) := by
  set gStar := caviOptimalFactor f gOther i
  set Z := ∫ t, caviOptimalUnnorm f gOther i t
  have hZ_pos : 0 < Z := integral_caviOptimalUnnorm_pos hZ_int
  have hgS_nn : ∀ᵐ t, 0 ≤ gStar t := ae_of_all _ fun _ ↦ div_nonneg (Real.exp_pos _).le hZ_pos.le
  have hgS1 : ∫ t, gStar t = 1 := by
    change ∫ t, caviOptimalUnnorm f gOther i t / Z = 1
    rw [integral_div, div_self hZ_pos.ne']
  have h_log_gS : Integrable (fun t ↦ Real.log (gStar t) * gStar t) volume := by
    refine ((cavi_logTarget_fubini h_int_opt).1.sub
      ((integrable_of_integral_eq_one hgS1).const_mul (Real.log Z))).congr
      (ae_of_all _ fun t ↦ ?_)
    change caviLogFactor f gOther i t * gStar t - Real.log Z * gStar t =
      Real.log (Real.exp (caviLogFactor f gOther i t) / Z) * gStar t
    rw [Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp, sub_mul]
  have h_g := elbo_meanField_eq_neg_klDiv_add_const hgi_nn hgO_nn hgi1 hgO1
    h_int_f h_int_gi h_int_gO hZ_int
  have h_s := elbo_meanField_eq_neg_klDiv_add_const hgS_nn hgO_nn hgS1 hgO1
    h_int_opt h_log_gS h_int_gO hZ_int
  rw [InformationTheory.densityKLDiv_self] at h_s
  have h_kl_int : Integrable (fun t ↦ Real.log (g_i t / gStar t) * g_i t) volume := by
    refine ((h_int_gi.sub (cavi_logTarget_fubini h_int_f).1).add
      ((integrable_of_integral_eq_one hgi1).const_mul (Real.log Z))).congr ?_
    filter_upwards [hgi_nn] with t hgt
    have hpt := log_div_mul_eq_sub_add hZ_pos hgt (Real.exp_pos (caviLogFactor f gOther i t)).le
      (fun h0 ↦ absurd h0 (Real.exp_pos _).ne')
    change Real.log (g_i t) * g_i t - caviLogFactor f gOther i t * g_i t + Real.log Z * g_i t =
      Real.log (g_i t / (Real.exp (caviLogFactor f gOther i t) / Z)) * g_i t
    simpa [Real.log_exp] using hpt.symm
  have h_supp : ∀ᵐ t, gStar t = 0 → g_i t = 0 :=
    ae_of_all _ fun _ h0 ↦ absurd h0 (div_pos (Real.exp_pos _) hZ_pos).ne'
  refine ⟨by linarith, densityKL_nonneg hgi_nn hgS_nn h_supp hgi1 hgS1 h_kl_int,
    densityKL_eq_zero_iff hgi_nn hgS_nn h_supp hgi1 hgS1 h_kl_int⟩

/-- Coordinate-wise ELBO maximization (CAVI optimality): among one-dimensional probability
densities `g_i`, the normalized CAVI update `caviOptimalFactor f gOther i` maximizes the
mean-field ELBO. -/
theorem cavi_coordinate_maximizes_elbo {n : ℕ} {i : Fin (n + 1)}
    {f : (Fin (n + 1) → ℝ) → ℝ} {g_i : ℝ → ℝ} {gOther : Fin n → ℝ → ℝ}
    (hgi_nn : ∀ᵐ t, 0 ≤ g_i t) (hgO_nn : ∀ j, ∀ᵐ t, 0 ≤ gOther j t)
    (hgi1 : ∫ t, g_i t = 1) (hgO1 : ∀ j, ∫ t, gOther j t = 1)
    (h_int_f : Integrable (fun x ↦ Real.log (f x) * meanFieldDensityWith i g_i gOther x) volume)
    (h_int_opt : Integrable (fun x ↦ Real.log (f x) *
      meanFieldDensityWith i (caviOptimalFactor f gOther i) gOther x) volume)
    (h_int_gi : Integrable (fun t ↦ Real.log (g_i t) * g_i t) volume)
    (h_int_gO : ∀ j, Integrable (fun t ↦ Real.log (gOther j t) * gOther j t) volume)
    (hZ_int : Integrable (caviOptimalUnnorm f gOther i) volume) :
    elbo volume (meanFieldDensityWith i g_i gOther) f ≤
      elbo volume (meanFieldDensityWith i (caviOptimalFactor f gOther i) gOther) f := by
  obtain ⟨hgap, hnn, _⟩ :=
    cavi_elbo_gap hgi_nn hgO_nn hgi1 hgO1 h_int_f h_int_opt h_int_gi h_int_gO hZ_int
  linarith

/-- Uniqueness of the CAVI coordinate maximizer: a coordinate density `g_i` achieves the maximal
mean-field ELBO if and only if it agrees almost everywhere with `caviOptimalFactor f gOther i`. -/
theorem cavi_coordinate_maximizes_elbo_eq_iff {n : ℕ} {i : Fin (n + 1)}
    {f : (Fin (n + 1) → ℝ) → ℝ} {g_i : ℝ → ℝ} {gOther : Fin n → ℝ → ℝ}
    (hgi_nn : ∀ᵐ t, 0 ≤ g_i t) (hgO_nn : ∀ j, ∀ᵐ t, 0 ≤ gOther j t)
    (hgi1 : ∫ t, g_i t = 1) (hgO1 : ∀ j, ∫ t, gOther j t = 1)
    (h_int_f : Integrable (fun x ↦ Real.log (f x) * meanFieldDensityWith i g_i gOther x) volume)
    (h_int_opt : Integrable (fun x ↦ Real.log (f x) *
      meanFieldDensityWith i (caviOptimalFactor f gOther i) gOther x) volume)
    (h_int_gi : Integrable (fun t ↦ Real.log (g_i t) * g_i t) volume)
    (h_int_gO : ∀ j, Integrable (fun t ↦ Real.log (gOther j t) * gOther j t) volume)
    (hZ_int : Integrable (caviOptimalUnnorm f gOther i) volume) :
    elbo volume (meanFieldDensityWith i g_i gOther) f =
      elbo volume (meanFieldDensityWith i (caviOptimalFactor f gOther i) gOther) f ↔
        g_i =ᵐ[volume] caviOptimalFactor f gOther i := by
  obtain ⟨hgap, _, hzero⟩ :=
    cavi_elbo_gap hgi_nn hgO_nn hgi1 hgO1 h_int_f h_int_opt h_int_gi h_int_gO hZ_int
  exact ⟨fun h ↦ hzero.mp (by linarith), fun h ↦ by linarith [hzero.mpr h]⟩

end MeanFieldCAVI

/-! ### Expectation Maximization Algorithm -/

section EMAlgorithm

variable {Z Θ : Type*} [MeasurableSpace Z]

/-- Evidence lower-bound as a function of an auxiliary latent density `g` and parameter `θ`:
$\mathrm{ELBO}(g, \theta) = \mathbb{E}_g[\log f(y, Z \mid \theta)] - \mathbb{E}_g[\log g(Z)]$. -/
noncomputable def emLowerBound (μ : Measure Z) (fJoint : Z → Θ → ℝ) (g : Z → ℝ) (θ : Θ) : ℝ :=
  elbo μ g (fun z ↦ fJoint z θ)

@[simp] theorem emLowerBound_def (μ : Measure Z) (fJoint : Z → Θ → ℝ) (g : Z → ℝ) (θ : Θ) :
    emLowerBound μ fJoint g θ = elbo μ g (fun z ↦ fJoint z θ) := rfl

/-- Marginal likelihood $f(y \mid \theta) = \int f(y, z \mid \theta) \, d\mu(z)$ obtained by
integrating out the latent variable $z$. -/
noncomputable def emMarginal (μ : Measure Z) (fJoint : Z → Θ → ℝ) (θ : Θ) : ℝ :=
  ∫ z, fJoint z θ ∂μ

@[simp] theorem emMarginal_def (μ : Measure Z) (fJoint : Z → Θ → ℝ) (θ : Θ) :
    emMarginal μ fJoint θ = ∫ z, fJoint z θ ∂μ := rfl

/-- Conditional latent density $f(z \mid y, \theta) = f(y, z \mid \theta) / f(y \mid \theta)$. -/
noncomputable def emConditional (μ : Measure Z) (fJoint : Z → Θ → ℝ) (z : Z) (θ : Θ) : ℝ :=
  fJoint z θ / emMarginal μ fJoint θ

@[simp] theorem emConditional_apply (μ : Measure Z) (fJoint : Z → Θ → ℝ) (z : Z) (θ : Θ) :
    emConditional μ fJoint z θ = fJoint z θ / emMarginal μ fJoint θ := rfl

/-- E-step objective function of the EM algorithm:
$Q(\theta, \theta_{\mathrm{prev}}) =
\int \log f(y, z \mid \theta) \, f(z \mid y, \theta_{\mathrm{prev}}) \, d\mu(z)$. -/
noncomputable def emQFunction (μ : Measure Z) (fJoint fCond : Z → Θ → ℝ) (θPrev θ : Θ) : ℝ :=
  ∫ z, Real.log (fJoint z θ) * fCond z θPrev ∂μ

@[simp] theorem emQFunction_def (μ : Measure Z) (fJoint fCond : Z → Θ → ℝ) (θPrev θ : Θ) :
    emQFunction μ fJoint fCond θPrev θ = ∫ z, Real.log (fJoint z θ) * fCond z θPrev ∂μ := rfl

/-- Fundamental EM log-likelihood identity:
$\log f(y \mid \theta) = \mathrm{ELBO}(g, \theta) +
D_{\mathrm{KL}}(g \parallel f(\cdot \mid y, \theta))$. -/
theorem log_emMarginal_eq_emLowerBound_add_klDiv {μ : Measure Z} {fJoint : Z → Θ → ℝ}
    {g : Z → ℝ} {θ : Θ} (hMarg : 0 < emMarginal μ fJoint θ) (hg_nn : ∀ᵐ z ∂μ, 0 ≤ g z)
    (hJ_nn : ∀ᵐ z ∂μ, 0 ≤ fJoint z θ) (h_supp : ∀ᵐ z ∂μ, fJoint z θ = 0 → g z = 0)
    (hg1 : ∫ z, g z ∂μ = 1) (h_int_g : Integrable (fun z ↦ Real.log (g z) * g z) μ)
    (h_int_j : Integrable (fun z ↦ Real.log (fJoint z θ) * g z) μ) :
    Real.log (emMarginal μ fJoint θ) =
      emLowerBound μ fJoint g θ +
        InformationTheory.densityKLDiv μ g (fun z ↦ emConditional μ fJoint z θ) := by
  have h := klDiv_eq_neg_elbo_add_log hMarg (f := fun z ↦ emConditional μ fJoint z θ)
    (fTilde := fun z ↦ fJoint z θ) (fun _ ↦ rfl) hg_nn hJ_nn h_supp hg1 h_int_g h_int_j
  rw [emLowerBound]; linarith

/-- Lower-bound property for the EM ELBO: $\mathrm{ELBO}(g, \theta) \le \log f(y \mid \theta)$. -/
theorem emLowerBound_le_log_emMarginal {μ : Measure Z} {fJoint : Z → Θ → ℝ}
    {g : Z → ℝ} {θ : Θ} (hMarg : 0 < emMarginal μ fJoint θ) (hg_nn : ∀ᵐ z ∂μ, 0 ≤ g z)
    (hJ_nn : ∀ᵐ z ∂μ, 0 ≤ fJoint z θ) (h_supp : ∀ᵐ z ∂μ, fJoint z θ = 0 → g z = 0)
    (hg1 : ∫ z, g z ∂μ = 1) (h_int_g : Integrable (fun z ↦ Real.log (g z) * g z) μ)
    (h_int_j : Integrable (fun z ↦ Real.log (fJoint z θ) * g z) μ) :
    emLowerBound μ fJoint g θ ≤ Real.log (emMarginal μ fJoint θ) := by
  have hC1 : ∫ z, emConditional μ fJoint z θ ∂μ = 1 := by
    simp only [emConditional, integral_div, ← emMarginal_def, div_self hMarg.ne']
  exact elbo_le_log_normConst hMarg (f := fun z ↦ emConditional μ fJoint z θ)
    (fTilde := fun z ↦ fJoint z θ) (fun _ ↦ rfl) hg_nn hJ_nn h_supp hg1 hC1 h_int_g h_int_j

/-- Monotonic increase of the marginal log-likelihood under a single EM step: whenever `θNext`
does not decrease the E-step objective $Q(\cdot, \theta_{\mathrm{curr}})$,
$\log f(y \mid \theta_{\mathrm{curr}}) \le \log f(y \mid \theta_{\mathrm{next}})$. -/
theorem em_step_logLikelihood_monotone {μ : Measure Z} {fJoint : Z → Θ → ℝ} {θCurr θNext : Θ}
    (hMC : 0 < emMarginal μ fJoint θCurr) (hMN : 0 < emMarginal μ fJoint θNext)
    (hC_nn : ∀ᵐ z ∂μ, 0 ≤ fJoint z θCurr) (hN_nn : ∀ᵐ z ∂μ, 0 ≤ fJoint z θNext)
    (h_supp : ∀ᵐ z ∂μ, fJoint z θNext = 0 → fJoint z θCurr = 0)
    (h_int_c : Integrable (fun z ↦ Real.log (fJoint z θCurr) * emConditional μ fJoint z θCurr) μ)
    (h_int_n : Integrable (fun z ↦ Real.log (fJoint z θNext) * emConditional μ fJoint z θCurr) μ)
    (hStep : emQFunction μ fJoint (emConditional μ fJoint) θCurr θCurr ≤
      emQFunction μ fJoint (emConditional μ fJoint) θCurr θNext) :
    Real.log (emMarginal μ fJoint θCurr) ≤ Real.log (emMarginal μ fJoint θNext) := by
  set gC : Z → ℝ := fun z ↦ emConditional μ fJoint z θCurr
  have hgC_nn : ∀ᵐ z ∂μ, 0 ≤ gC z := hC_nn.mono fun _ hz ↦ div_nonneg hz hMC.le
  have hgC1 : ∫ z, gC z ∂μ = 1 := by
    simp only [gC, emConditional, integral_div, ← emMarginal_def, div_self hMC.ne']
  have h_log_gC : Integrable (fun z ↦ Real.log (gC z) * gC z) μ := by
    refine (h_int_c.sub ((integrable_of_integral_eq_one hgC1).const_mul
      (Real.log (emMarginal μ fJoint θCurr)))).congr ?_
    filter_upwards [hC_nn] with z hz
    by_cases hz0 : fJoint z θCurr = 0
    · simp [gC, emConditional, hz0]
    · have hzp : 0 < fJoint z θCurr := lt_of_le_of_ne hz (Ne.symm hz0)
      change Real.log (fJoint z θCurr) * gC z - Real.log (emMarginal μ fJoint θCurr) * gC z =
        Real.log (fJoint z θCurr / emMarginal μ fJoint θCurr) * gC z
      rw [Real.log_div hzp.ne' hMC.ne', sub_mul]
  have h_id := log_emMarginal_eq_emLowerBound_add_klDiv hMC hgC_nn hC_nn
    (ae_of_all _ fun _ hz ↦ by simp [gC, emConditional, hz]) hgC1 h_log_gC h_int_c
  rw [InformationTheory.densityKLDiv_self, add_zero] at h_id
  have h_lb := emLowerBound_le_log_emMarginal hMN hgC_nn hN_nn
    (h_supp.mono fun _ hsup hz ↦ by simp [gC, emConditional, hsup hz]) hgC1 h_log_gC h_int_n
  have h_le : emLowerBound μ fJoint gC θCurr ≤ emLowerBound μ fJoint gC θNext := by
    simp only [emLowerBound, elbo]
    linarith [show ∫ z, Real.log (fJoint z θCurr) * gC z ∂μ ≤
        ∫ z, Real.log (fJoint z θNext) * gC z ∂μ from hStep]
  linarith

/-- Monotonic increase of the marginal log-likelihood at every step along EM iterates
$\{\theta_\ell\}_{\ell=0}^L$. -/
theorem em_iterates_logLikelihood_monotone {μ : Measure Z} {fJoint : Z → Θ → ℝ} {L : ℕ}
    {θ : ℕ → Θ}
    (hMarg : ∀ ℓ ≤ L, 0 < emMarginal μ fJoint (θ ℓ))
    (hJ_nn : ∀ ℓ ≤ L, ∀ᵐ z ∂μ, 0 ≤ fJoint z (θ ℓ))
    (h_supp : ∀ ℓ < L, ∀ᵐ z ∂μ, fJoint z (θ (ℓ + 1)) = 0 → fJoint z (θ ℓ) = 0)
    (h_int_c : ∀ ℓ < L, Integrable
      (fun z ↦ Real.log (fJoint z (θ ℓ)) * emConditional μ fJoint z (θ ℓ)) μ)
    (h_int_n : ∀ ℓ < L, Integrable
      (fun z ↦ Real.log (fJoint z (θ (ℓ + 1))) * emConditional μ fJoint z (θ ℓ)) μ)
    (hStep : ∀ ℓ < L, emQFunction μ fJoint (emConditional μ fJoint) (θ ℓ) (θ ℓ) ≤
      emQFunction μ fJoint (emConditional μ fJoint) (θ ℓ) (θ (ℓ + 1))) :
    ∀ ℓ < L, Real.log (emMarginal μ fJoint (θ ℓ)) ≤ Real.log (emMarginal μ fJoint (θ (ℓ + 1))) :=
  fun ℓ hℓ ↦ em_step_logLikelihood_monotone (hMarg ℓ (Nat.le_of_lt hℓ)) (hMarg (ℓ + 1) hℓ)
    (hJ_nn ℓ (Nat.le_of_lt hℓ)) (hJ_nn (ℓ + 1) hℓ) (h_supp ℓ hℓ)
    (h_int_c ℓ hℓ) (h_int_n ℓ hℓ) (hStep ℓ hℓ)

/-- Cumulative monotonicity along EM iterates: after $L$ iterations, the marginal log-likelihood
at $\theta_L$ is at least that at the initialization $\theta_0$. -/
theorem em_iterates_logLikelihood_init_le {μ : Measure Z} {fJoint : Z → Θ → ℝ} {L : ℕ}
    {θ : ℕ → Θ}
    (hMarg : ∀ ℓ ≤ L, 0 < emMarginal μ fJoint (θ ℓ))
    (hJ_nn : ∀ ℓ ≤ L, ∀ᵐ z ∂μ, 0 ≤ fJoint z (θ ℓ))
    (h_supp : ∀ ℓ < L, ∀ᵐ z ∂μ, fJoint z (θ (ℓ + 1)) = 0 → fJoint z (θ ℓ) = 0)
    (h_int_c : ∀ ℓ < L, Integrable
      (fun z ↦ Real.log (fJoint z (θ ℓ)) * emConditional μ fJoint z (θ ℓ)) μ)
    (h_int_n : ∀ ℓ < L, Integrable
      (fun z ↦ Real.log (fJoint z (θ (ℓ + 1))) * emConditional μ fJoint z (θ ℓ)) μ)
    (hStep : ∀ ℓ < L, emQFunction μ fJoint (emConditional μ fJoint) (θ ℓ) (θ ℓ) ≤
      emQFunction μ fJoint (emConditional μ fJoint) (θ ℓ) (θ (ℓ + 1))) :
    Real.log (emMarginal μ fJoint (θ 0)) ≤ Real.log (emMarginal μ fJoint (θ L)) := by
  have hmono := em_iterates_logLikelihood_monotone hMarg hJ_nn h_supp h_int_c h_int_n hStep
  have haux : ∀ k ≤ L, Real.log (emMarginal μ fJoint (θ 0)) ≤
      Real.log (emMarginal μ fJoint (θ k)) := by
    intro k hk; induction k with
    | zero => exact le_rfl
    | succ m ih => exact (ih (Nat.le_of_succ_le hk)).trans (hmono m hk)
  exact haux L le_rfl

end EMAlgorithm

/-! ### Multinomial Linkage Example (Dempster, Laird, and Rubin 1977) -/

section DempsterExample

private lemma bernoulliLogLik_lt_max_of_ne {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hne : θ ≠ a / (a + b)) :
    a * Real.log θ + b * Real.log (1 - θ) <
      a * Real.log (a / (a + b)) + b * Real.log (1 - a / (a + b)) := by
  set p := a / (a + b)
  have hab : 0 < a + b := add_pos ha hb
  have hp0 : 0 < p := div_pos ha hab
  have h1p_eq : 1 - p = b / (a + b) := by simp only [p]; field_simp [hab.ne']; ring
  have h1p0 : 0 < 1 - p := h1p_eq ▸ div_pos hb hab
  have h1θ0 : 0 < 1 - θ := sub_pos.mpr hθ1
  have h1 := Real.log_lt_sub_one_of_pos (div_pos hθ0 hp0)
    (fun h1 ↦ hne (by rwa [div_eq_one_iff_eq hp0.ne'] at h1))
  have h2 := Real.log_le_sub_one_of_pos (div_pos h1θ0 h1p0)
  rw [Real.log_div hθ0.ne' hp0.ne'] at h1; rw [Real.log_div h1θ0.ne' h1p0.ne'] at h2
  have h3 := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 ha)
    (mul_le_mul_of_nonneg_left h2 hb.le)
  have h4 : a * (θ / p - 1) + b * ((1 - θ) / (1 - p) - 1) = 0 := by
    rw [h1p_eq]; simp only [p]; field_simp [ha.ne', hb.ne', hab.ne']; ring
  linarith

/-- Global maximization of $a \log \theta + b \log(1 - \theta)$ on $(0, 1)$ at
$\theta^* = a / (a + b)$. -/
theorem bernoulliLogLik_le_max {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    a * Real.log θ + b * Real.log (1 - θ) ≤
      a * Real.log (a / (a + b)) + b * Real.log (1 - a / (a + b)) := by
  by_cases h : θ = a / (a + b)
  · rw [h]
  · exact (bernoulliLogLik_lt_max_of_ne ha hb hθ0 hθ1 h).le

/-- Strict uniqueness of the maximizer $\theta^* = a / (a + b)$ of
$a \log \theta + b \log(1 - \theta)$ on $(0, 1)$. -/
theorem bernoulliLogLik_eq_max_iff {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    a * Real.log θ + b * Real.log (1 - θ) =
      a * Real.log (a / (a + b)) + b * Real.log (1 - a / (a + b)) ↔ θ = a / (a + b) :=
  ⟨fun h ↦ by_contra fun hne ↦ (bernoulliLogLik_lt_max_of_ne ha hb hθ0 hθ1 hne).ne h,
    fun h ↦ by rw [h]⟩

/-- Conditional binomial success probability in the augmented multinomial linkage model:
$\frac{\theta / 4}{1/2 + \theta / 4} = \frac{\theta}{2 + \theta}$. -/
theorem dempster_condProb_eq {θ : ℝ} (hθ : 0 < θ) :
    (θ / 4) / (1 / 2 + θ / 4) = θ / (2 + θ) := by
  have h1 : (2 : ℝ) + θ ≠ 0 := by linarith
  have h2 : (1 : ℝ) / 2 + θ / 4 ≠ 0 := by linarith
  field_simp [h1, h2]; ring

/-- Explicit closed-form EM update for the multinomial linkage model of Dempster, Laird, and
Rubin (1977). -/
noncomputable def dempsterUpdate (y₁ y₂ y₃ y₄ θ : ℝ) : ℝ :=
  (θ * y₁ / (2 + θ) + y₄) / (θ * y₁ / (2 + θ) + y₂ + y₃ + y₄)

@[simp] theorem dempsterUpdate_def (y₁ y₂ y₃ y₄ θ : ℝ) :
    dempsterUpdate y₁ y₂ y₃ y₄ θ =
      (θ * y₁ / (2 + θ) + y₄) / (θ * y₁ / (2 + θ) + y₂ + y₃ + y₄) := rfl

/-- The explicit EM update `dempsterUpdate` lies in $(0, 1)$ and maximizes the E-step expected
complete log-likelihood on $(0, 1)$. -/
theorem dempster_mStep_maximizes {y₁ y₂ y₃ y₄ θCurr θ : ℝ}
    (hy₁ : 0 ≤ y₁) (hy₂₃ : 0 < y₂ + y₃) (hy₄ : 0 < y₄)
    (hCurr0 : 0 < θCurr) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (0 < dempsterUpdate y₁ y₂ y₃ y₄ θCurr ∧ dempsterUpdate y₁ y₂ y₃ y₄ θCurr < 1) ∧
      (θCurr * y₁ / (2 + θCurr) + y₄) * Real.log θ + (y₂ + y₃) * Real.log (1 - θ) ≤
        (θCurr * y₁ / (2 + θCurr) + y₄) * Real.log (dempsterUpdate y₁ y₂ y₃ y₄ θCurr) +
          (y₂ + y₃) * Real.log (1 - dempsterUpdate y₁ y₂ y₃ y₄ θCurr) := by
  set a := θCurr * y₁ / (2 + θCurr) + y₄
  have ha : 0 < a :=
    add_pos_of_nonneg_of_pos (div_nonneg (mul_nonneg hCurr0.le hy₁) (by linarith)) hy₄
  have hupd : dempsterUpdate y₁ y₂ y₃ y₄ θCurr = a / (a + (y₂ + y₃)) := by
    simp only [dempsterUpdate, a]; congr 1; ring
  rw [hupd]
  exact ⟨⟨div_pos ha (add_pos ha hy₂₃), (div_lt_one (add_pos ha hy₂₃)).mpr (by linarith)⟩,
    bernoulliLogLik_le_max ha hy₂₃ hθ0 hθ1⟩

/-- Complete-data likelihood (up to a parameter-independent multinomial factor) for the augmented
multinomial linkage model on the finite latent state space `Fin (y₁ + 1)`. -/
noncomputable def dempsterJoint (y₁ y₂ y₃ y₄ : ℕ) (z : Fin (y₁ + 1)) (θ : ℝ) : ℝ :=
  (Nat.choose y₁ z.1 : ℝ) * (1 / 2 : ℝ) ^ (y₁ - z.1) * (θ / 4) ^ z.1 *
    ((1 - θ) / 4) ^ (y₂ + y₃) * (θ / 4) ^ y₄

@[simp] theorem dempsterJoint_apply (y₁ y₂ y₃ y₄ : ℕ) (z : Fin (y₁ + 1)) (θ : ℝ) :
    dempsterJoint y₁ y₂ y₃ y₄ z θ =
      (Nat.choose y₁ z.1 : ℝ) * (1 / 2 : ℝ) ^ (y₁ - z.1) * (θ / 4) ^ z.1 *
        ((1 - θ) / 4) ^ (y₂ + y₃) * (θ / 4) ^ y₄ := rfl

/-- Marginal likelihood of `dempsterJoint` with respect to counting measure on `Fin (y₁ + 1)`. -/
theorem emMarginal_dempsterJoint (y₁ y₂ y₃ y₄ : ℕ) (θ : ℝ) :
    emMarginal Measure.count (dempsterJoint y₁ y₂ y₃ y₄) θ =
      (1 / 2 + θ / 4) ^ y₁ * ((1 - θ) / 4) ^ (y₂ + y₃) * (θ / 4) ^ y₄ := by
  rw [emMarginal, integral_count]
  simp_rw [dempsterJoint]
  have hsum : ∑ z : Fin (y₁ + 1), (Nat.choose y₁ z.1 : ℝ) * (1 / 2 : ℝ) ^ (y₁ - z.1) *
        (θ / 4) ^ z.1 * ((1 - θ) / 4) ^ (y₂ + y₃) * (θ / 4) ^ y₄ =
      (∑ k ∈ Finset.range (y₁ + 1), (θ / 4) ^ k * (1 / 2 : ℝ) ^ (y₁ - k) * (Nat.choose y₁ k : ℝ)) *
        (((1 - θ) / 4) ^ (y₂ + y₃) * (θ / 4) ^ y₄) := by
    rw [Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun k ↦ (Nat.choose y₁ k : ℝ) *
      (1 / 2 : ℝ) ^ (y₁ - k) * (θ / 4) ^ k * ((1 - θ) / 4) ^ (y₂ + y₃) * (θ / 4) ^ y₄)]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum, ← add_pow (θ / 4) (1 / 2 : ℝ) y₁, add_comm (θ / 4) (1 / 2 : ℝ), mul_assoc]

/-- The latent conditional law in the augmented multinomial linkage model is
$\mathrm{Binomial}(y_1, \theta / (2 + \theta))$. -/
theorem emConditional_dempsterJoint {y₁ y₂ y₃ y₄ : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (z : Fin (y₁ + 1)) :
    emConditional Measure.count (dempsterJoint y₁ y₂ y₃ y₄) z θ =
      (Nat.choose y₁ z.1 : ℝ) * (θ / (2 + θ)) ^ z.1 * (1 - θ / (2 + θ)) ^ (y₁ - z.1) := by
  rw [emConditional, dempsterJoint, emMarginal_dempsterJoint]
  set S : ℝ := 1 / 2 + θ / 4
  set A : ℝ := (1 - θ) / 4
  set B : ℝ := θ / 4
  have hA : 0 < A := by simp only [A]; linarith
  have hB : 0 < B := by simp only [B]; linarith
  have hS : 0 < S := by simp only [S]; linarith
  have hp : B / S = θ / (2 + θ) := dempster_condProb_eq hθ0
  have hq : (1 / 2 : ℝ) / S = 1 - θ / (2 + θ) := by
    have h2θ : (2 : ℝ) + θ ≠ 0 := by linarith
    simp only [S] at hS ⊢; field_simp [h2θ, hS.ne']; ring
  have hsplit : S ^ y₁ = S ^ (y₁ - z.1) * S ^ z.1 := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ z.2)]
  rw [hsplit, ← hq, ← hp, div_pow B S, div_pow (1 / 2 : ℝ) S]
  field_simp [pow_ne_zero (y₂ + y₃) hA.ne', pow_ne_zero y₄ hB.ne',
    pow_ne_zero (y₁ - z.1) hS.ne', pow_ne_zero z.1 hS.ne']

private lemma binomial_mean_fin (m : ℕ) (p : ℝ) :
    ∑ z : Fin (m + 1), (z.1 : ℝ) * ((Nat.choose m z.1 : ℝ) * p ^ z.1 * (1 - p) ^ (m - z.1)) =
      (m : ℝ) * p := by
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ (k : ℝ) * ((Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k)))]
  cases m with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm (k : ℕ) (_ : k ∈ Finset.range (m + 1)) :
        ((k + 1 : ℕ) : ℝ) * ((Nat.choose (m + 1) (k + 1) : ℝ) * p ^ (k + 1) *
          (1 - p) ^ (m + 1 - (k + 1))) =
        ((m + 1 : ℕ) : ℝ) * p * (p ^ k * (1 - p) ^ (m - k) * (Nat.choose m k : ℝ)) := by
      have hch : ((k + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (k + 1) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ) := by
        exact_mod_cast (by rw [mul_comm]; exact (Nat.add_one_mul_choose_eq m k).symm)
      rw [Nat.succ_sub_succ, pow_succ]
      calc ((k + 1 : ℕ) : ℝ) * ((Nat.choose (m + 1) (k + 1) : ℝ) * (p ^ k * p) *
              (1 - p) ^ (m - k))
          = (((k + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (k + 1) : ℝ)) *
              (p * (p ^ k * (1 - p) ^ (m - k))) := by ring
        _ = (((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ)) *
              (p * (p ^ k * (1 - p) ^ (m - k))) := by rw [hch]
        _ = ((m + 1 : ℕ) : ℝ) * p * (p ^ k * (1 - p) ^ (m - k) * (Nat.choose m k : ℝ)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow p (1 - p) m]; simp

/-- End-to-end instantiation of EM monotonicity on the multinomial linkage model of Dempster,
Laird, and Rubin (1977): updating $\theta$ via `dempsterUpdate` monotonically increases the
marginal log-likelihood. -/
theorem dempster_em_step_logLikelihood_monotone {y₁ y₂ y₃ y₄ : ℕ} {θCurr : ℝ}
    (hy₂₃ : 0 < y₂ + y₃) (hy₄ : 0 < y₄) (hCurr0 : 0 < θCurr) (hCurr1 : θCurr < 1) :
    Real.log (emMarginal Measure.count (dempsterJoint y₁ y₂ y₃ y₄) θCurr) ≤
      Real.log (emMarginal Measure.count (dempsterJoint y₁ y₂ y₃ y₄)
        (dempsterUpdate y₁ y₂ y₃ y₄ θCurr)) := by
  set θNext := dempsterUpdate y₁ y₂ y₃ y₄ θCurr
  have hhy₂₃ : (0 : ℝ) < (y₂ : ℝ) + (y₃ : ℝ) := by exact_mod_cast hy₂₃
  have hhy₄ : (0 : ℝ) < (y₄ : ℝ) := by exact_mod_cast hy₄
  obtain ⟨⟨hNext0, hNext1⟩, hQle⟩ :=
    dempster_mStep_maximizes (Nat.cast_nonneg y₁) hhy₂₃ hhy₄ hCurr0 hCurr0 hCurr1
  have hJ_pos (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) (z : Fin (y₁ + 1)) :
      0 < dempsterJoint y₁ y₂ y₃ y₄ z θ := by
    have : (0 : ℝ) < (Nat.choose y₁ z.1 : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt_succ z.2))
    rw [dempsterJoint]; positivity
  have hM_pos (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) :
      0 < emMarginal Measure.count (dempsterJoint y₁ y₂ y₃ y₄) θ := by
    rw [emMarginal_dempsterJoint]; have : 0 < 1 - θ := sub_pos.mpr h1; positivity
  have hC_sum : ∑ z : Fin (y₁ + 1),
      emConditional Measure.count (dempsterJoint y₁ y₂ y₃ y₄) z θCurr = 1 := by
    rw [← integral_count]
    simp only [emConditional, integral_div, ← emMarginal_def,
      div_self (hM_pos θCurr hCurr0 hCurr1).ne']
  have hC_mean : ∑ z : Fin (y₁ + 1),
      (z.1 : ℝ) * emConditional Measure.count (dempsterJoint y₁ y₂ y₃ y₄) z θCurr =
      θCurr * (y₁ : ℝ) / (2 + θCurr) := by
    simp_rw [emConditional_dempsterJoint hCurr0 hCurr1]
    rw [binomial_mean_fin y₁ (θCurr / (2 + θCurr))]; ring
  have hQ_eq (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) :
      emQFunction Measure.count (dempsterJoint y₁ y₂ y₃ y₄)
        (emConditional Measure.count (dempsterJoint y₁ y₂ y₃ y₄)) θCurr θ =
      (θCurr * (y₁ : ℝ) / (2 + θCurr) + (y₄ : ℝ)) * Real.log θ +
        ((y₂ : ℝ) + (y₃ : ℝ)) * Real.log (1 - θ) +
        ∑ z : Fin (y₁ + 1), (Real.log ((Nat.choose y₁ z.1 : ℝ) * (1 / 2 : ℝ) ^ (y₁ - z.1)) -
          ((z.1 : ℝ) + (y₂ : ℝ) + (y₃ : ℝ) + (y₄ : ℝ)) * Real.log 4) *
          emConditional Measure.count (dempsterJoint y₁ y₂ y₃ y₄) z θCurr := by
    rw [emQFunction, integral_count]
    have h1θ : 0 < 1 - θ := sub_pos.mpr h1
    have hterm (z : Fin (y₁ + 1)) :
        Real.log (dempsterJoint y₁ y₂ y₃ y₄ z θ) *
          emConditional Measure.count (dempsterJoint y₁ y₂ y₃ y₄) z θCurr =
        ((z.1 : ℝ) * emConditional Measure.count (dempsterJoint y₁ y₂ y₃ y₄) z θCurr) * Real.log θ +
          ((y₄ : ℝ) * Real.log θ + ((y₂ : ℝ) + (y₃ : ℝ)) * Real.log (1 - θ)) *
            emConditional Measure.count (dempsterJoint y₁ y₂ y₃ y₄) z θCurr +
          (Real.log ((Nat.choose y₁ z.1 : ℝ) * (1 / 2 : ℝ) ^ (y₁ - z.1)) -
            ((z.1 : ℝ) + (y₂ : ℝ) + (y₃ : ℝ) + (y₄ : ℝ)) * Real.log 4) *
            emConditional Measure.count (dempsterJoint y₁ y₂ y₃ y₄) z θCurr := by
      have : (0 : ℝ) < (Nat.choose y₁ z.1 : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt_succ z.2))
      have hA : 0 < (Nat.choose y₁ z.1 : ℝ) * (1 / 2 : ℝ) ^ (y₁ - z.1) := by positivity
      have hB : 0 < (θ / 4) ^ z.1 := by positivity
      have hC : 0 < ((1 - θ) / 4) ^ (y₂ + y₃) := by positivity
      have hD : 0 < (θ / 4) ^ y₄ := by positivity
      rw [dempsterJoint, Real.log_mul (mul_pos (mul_pos hA hB) hC).ne' hD.ne',
        Real.log_mul (mul_pos hA hB).ne' hC.ne', Real.log_mul hA.ne' hB.ne',
        Real.log_pow, Real.log_pow, Real.log_pow,
        Real.log_div h0.ne' (by norm_num), Real.log_div h1θ.ne' (by norm_num), Nat.cast_add]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      hC_mean, hC_sum, mul_one]; ring
  refine em_step_logLikelihood_monotone (hM_pos θCurr hCurr0 hCurr1) (hM_pos θNext hNext0 hNext1)
    (ae_of_all _ fun z ↦ (hJ_pos θCurr hCurr0 hCurr1 z).le)
    (ae_of_all _ fun z ↦ (hJ_pos θNext hNext0 hNext1 z).le)
    (ae_of_all _ fun z h0 ↦ absurd h0 (hJ_pos θNext hNext0 hNext1 z).ne')
    Integrable.of_finite Integrable.of_finite ?_
  rw [hQ_eq θCurr hCurr0 hCurr1, hQ_eq θNext hNext0 hNext1]; linarith

end DempsterExample

end

end Papers.arxiv_2405_16359
