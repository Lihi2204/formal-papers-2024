module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lasse Leskelä, "Information Divergences and
   Likelihood Ratios of Poisson Processes and Point Patterns", arXiv:2404.00294 (v2),
   https://arxiv.org/abs/2404.00294, DOI: https://doi.org/10.1109/tit.2024.3472448. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00294.FiniteLikelihoodRatios

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Papers.arxiv_2404_00294.ElementaryAnalysis
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# Likelihood Ratios of Sigma-Finite Poisson Point Patterns

Compensated log-likelihood exponents and Radon–Nikodym likelihood ratio formulas for Poisson point
pattern distributions $P_\lambda$ and $P_\mu$ with $\sigma$-finite intensity measures satisfying
$\lambda \ll \mu$ and $H(\lambda, \mu) < \infty$, from Lasse Leskelä, *Information divergences and
likelihood ratios of Poisson processes and point patterns*
(`MemoWithLeftovers-v2.01-clean.tex`, `arXiv:2404.00294v2`,
Section 4.2 and Section 7.4).

## Main declarations

- **Sigma-finite Poisson likelihood ratios**: `poissonLogLikelihood`, `poissonLogLikelihood_def`,
  `measurable_poissonLogLikelihood`, `poissonSigmaFiniteLikelihoodRatio`,
  `poissonSigmaFiniteLikelihoodRatio_def`, `measurable_poissonSigmaFiniteLikelihoodRatio`,
  `poissonPPLaw_eq_withDensity_of_ehellingerDist_lt_top`,
  `poissonPPLaw_absolutelyContinuous_of_ehellingerDist_lt_top`,
  `rnDeriv_poissonPPLaw_of_ehellingerDist_lt_top`,
  `rnDeriv_poissonPPLaw_of_ehellingerDist_lt_top_rnDeriv`,
  `rnDeriv_poissonPPLaw_spanningSets_of_ehellingerDist_lt_top`,
  `rnDeriv_poissonPPLaw_of_mutuallyAC_of_ehellingerDist_lt_top`,
  `rnDeriv_poissonPPLaw_spanningSets_of_mutuallyAC_of_ehellingerDist_lt_top`.
- **Intended-domain infinite-intensity witness**:
  `exists_rnDeriv_poissonPPLaw_volume_real`.

## Source correspondence

- `MemoWithLeftovers-v2.01-clean.tex` (`arXiv:2404.00294v2`):
  - `\label{the:PoissonDensity}`, `\label{eq:PoissonDensity}`, `\label{eq:PoissonDensityExponent}`
    (`lines 872–910`, `2158–2394`): `poissonLogLikelihood`, `poissonSigmaFiniteLikelihoodRatio`,
    `poissonPPLaw_eq_withDensity_of_ehellingerDist_lt_top`,
    `poissonPPLaw_absolutelyContinuous_of_ehellingerDist_lt_top`,
    `rnDeriv_poissonPPLaw_of_ehellingerDist_lt_top`,
    `rnDeriv_poissonPPLaw_of_ehellingerDist_lt_top_rnDeriv`,
    `rnDeriv_poissonPPLaw_spanningSets_of_ehellingerDist_lt_top`.
  - `\label{rem:PoissonDensitySetFinite}` (`lines 912–914`):
    `rnDeriv_poissonPPLaw_of_mutuallyAC_of_ehellingerDist_lt_top`,
    `rnDeriv_poissonPPLaw_spanningSets_of_mutuallyAC_of_ehellingerDist_lt_top`.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_00294

open Filter Function InformationTheory MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Topology


section RealHelpers

private lemma sqrt_le_one_add {t : ℝ} (ht : 0 ≤ t) : Real.sqrt t ≤ 1 + t := by
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht
  linarith [sq_nonneg (2 * Real.sqrt t - 1),
    show 1 + Real.sqrt t ^ 2 - Real.sqrt t = ((2 * Real.sqrt t - 1) ^ 2 + 3) / 4 by ring]

private lemma sq_sqrt_sub_one_eq {t : ℝ} (ht : 0 ≤ t) :
    (Real.sqrt t - 1) ^ 2 = t - 2 * Real.sqrt t + 1 := by rw [sub_sq, Real.sq_sqrt ht]; ring

private lemma half_one_sub_eq {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * (1 - t) = -(1 / 2) * (Real.sqrt t - 1) ^ 2 + (1 - Real.sqrt t) := by
  rw [sq_sqrt_sub_one_eq ht]; ring

private lemma sq_le_one_add_mul_sq {a b δ : ℝ} (hδ : 0 < δ) :
    b ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + δ⁻¹) * (a - b) ^ 2 := by
  have h0 : 0 ≤ ((1 + δ) * a - b) ^ 2 / δ := div_nonneg (sq_nonneg _) hδ.le
  linarith [show (1 + δ) * a ^ 2 + (1 + δ⁻¹) * (a - b) ^ 2 - b ^ 2 =
    ((1 + δ) * a - b) ^ 2 / δ by field_simp [hδ.ne']; ring]

private lemma one_le_of_forall_pos_one_add_mul {I : ℝ}
    (h : ∀ {δ : ℝ}, 0 < δ → 1 ≤ (1 + δ) * I) : 1 ≤ I := by
  by_contra! hlt
  rcases le_or_gt I 0 with hI0 | hIpos
  · linarith [h zero_lt_one, mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 1 + 1) hI0]
  · have hb := h (div_pos (sub_pos.mpr hlt) (by positivity : 0 < 2 * I))
    linarith [show (1 + (1 - I) / (2 * I)) * I = (1 + I) / 2 by field_simp [hIpos.ne']; ring]

private lemma sq_sqrt_one_add_le {u : ℝ} (hu : 0 ≤ u) :
    (Real.sqrt (1 + u) - 1) ^ 2 ≤ u := by
  have h1 : 1 ≤ Real.sqrt (1 + u) := Real.one_le_sqrt.mpr (by linarith)
  have hle : (Real.sqrt (1 + u) - 1) ^ 2 ≤
      (Real.sqrt (1 + u) - 1) * (Real.sqrt (1 + u) + 1) := by
    rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr h1)
  exact hle.trans_eq (by
    calc (Real.sqrt (1 + u) - 1) * (Real.sqrt (1 + u) + 1)
        = Real.sqrt (1 + u) ^ 2 - 1 := by ring
      _ = u := by rw [Real.sq_sqrt (by linarith)]; ring)


end RealHelpers

section SharedDensityHelpers

variable {S : Type*} [MeasurableSpace S]

private lemma integrable_of_withDensity_isFiniteMeasure {la μ : Measure S}
    [IsFiniteMeasure la] {φ : S → ℝ} (hφ : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hla : la = μ.withDensity (fun x ↦ ENNReal.ofReal (φ x))) :
    Integrable φ μ ∧ ∫ x, φ x ∂μ = (la Set.univ).toReal := by
  have hl : (∫⁻ x, ENNReal.ofReal (φ x) ∂μ) = la Set.univ := by
    rw [hla, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact ⟨⟨hφ.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hφ0), hl]
    exact measure_lt_top la Set.univ⟩, by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hφ0) hφ.aestronglyMeasurable, hl]⟩


private lemma withDensity_ofReal_toReal_rnDeriv {la μ : Measure S}
    [SigmaFinite la] [SigmaFinite μ] (hla : la ≪ μ) :
    la = μ.withDensity (fun x ↦ ENNReal.ofReal (la.rnDeriv μ x).toReal) := by
  refine (Measure.withDensity_rnDeriv_eq la μ hla).symm.trans (withDensity_congr_ae ?_)
  filter_upwards [Measure.rnDeriv_ne_top la μ] with x hx; exact (ENNReal.ofReal_toReal hx).symm

private lemma rnDeriv_of_eq_withDensity {P Q : Measure (PointPattern S)}
    [SigmaFinite Q] {F : PointPattern S → ℝ≥0∞} (hF : Measurable F) (heq : P = Q.withDensity F) :
    P.rnDeriv Q =ᵐ[Q] F := by
  subst heq; exact Measure.rnDeriv_withDensity Q hF


end SharedDensityHelpers

/-! ### 4. Likelihood ratios of sigma-finite Poisson point patterns -/

section SigmaFiniteLikelihoodRatio

variable {S : Type*} [MeasurableSpace S]

/-- Compensated log-likelihood exponent $\ell_{\lambda,\mu}(\eta)$ along an exhausting sequence
`Sseq : ℕ → Set S`, decomposed over the positivity-guarded region `logNearOneSet φ` and its
complement. -/
def poissonLogLikelihood (Sseq : ℕ → Set S) (φ : S → ℝ) (μ : Measure S) (η : PointPattern S) : ℝ :=
  compensatedIntegral Sseq (logNearOneSet φ) (fun x ↦ Real.log (φ x)) η.1 μ +
    (∫ x in (logNearOneSet φ)ᶜ, Real.log (φ x) ∂η.1) +
    (∫ x in logNearOneSet φ, (Real.log (φ x) + 1 - φ x) ∂μ) +
    (∫ x in (logNearOneSet φ)ᶜ, (1 - φ x) ∂μ)

/-- Defining equation for `poissonLogLikelihood`. -/
theorem poissonLogLikelihood_def (Sseq : ℕ → Set S) (φ : S → ℝ) (μ : Measure S)
    (η : PointPattern S) :
    poissonLogLikelihood Sseq φ μ η =
      compensatedIntegral Sseq (logNearOneSet φ) (fun x ↦ Real.log (φ x)) η.1 μ +
        (∫ x in (logNearOneSet φ)ᶜ, Real.log (φ x) ∂η.1) +
        (∫ x in logNearOneSet φ, (Real.log (φ x) + 1 - φ x) ∂μ) +
        (∫ x in (logNearOneSet φ)ᶜ, (1 - φ x) ∂μ) := (rfl)

/-- For measurable sets `Sseq n`, measurable `φ : S → ℝ`, and any measure `μ : Measure S`,
`poissonLogLikelihood Sseq φ μ` is measurable on `PointPattern S`. -/
@[fun_prop]
theorem measurable_poissonLogLikelihood {Sseq : ℕ → Set S}
    (hmeas : ∀ n, MeasurableSet (Sseq n)) {φ : S → ℝ} (hφ : Measurable φ) (μ : Measure S) :
    Measurable (poissonLogLikelihood Sseq φ μ) := by
  have hlog : Measurable fun x ↦ Real.log (φ x) := Real.measurable_log.comp hφ
  have hA : MeasurableSet (logNearOneSet φ) := measurableSet_logNearOneSet hφ
  rw [funext (poissonLogLikelihood_def Sseq φ μ)]
  exact (((measurable_compensatedIntegral hmeas hA hlog μ).add
    (PointPattern.measurable_setIntegral hlog hA.compl)).add measurable_const).add measurable_const

/-- Likelihood ratio functional $1_{M_{\lambda,\mu}}(\eta) \exp(\ell_{\lambda,\mu}(\eta))$ for
sigma-finite Poisson point pattern distributions. -/
def poissonSigmaFiniteLikelihoodRatio (Sseq : ℕ → Set S) (φ : S → ℝ) (μ : Measure S)
    (η : PointPattern S) : ℝ≥0∞ :=
  (poissonNoZeroSet φ).indicator
    (fun η ↦ ENNReal.ofReal (Real.exp (poissonLogLikelihood Sseq φ μ η))) η

/-- Defining equation for `poissonSigmaFiniteLikelihoodRatio`. -/
theorem poissonSigmaFiniteLikelihoodRatio_def (Sseq : ℕ → Set S) (φ : S → ℝ) (μ : Measure S)
    (η : PointPattern S) :
    poissonSigmaFiniteLikelihoodRatio Sseq φ μ η =
      (poissonNoZeroSet φ).indicator
        (fun η ↦ ENNReal.ofReal (Real.exp (poissonLogLikelihood Sseq φ μ η))) η := (rfl)

/-- For measurable sets `Sseq n`, measurable `φ : S → ℝ`, and any measure `μ : Measure S`,
`poissonSigmaFiniteLikelihoodRatio Sseq φ μ` is measurable on `PointPattern S`. -/
@[fun_prop]
theorem measurable_poissonSigmaFiniteLikelihoodRatio {Sseq : ℕ → Set S}
    (hmeas : ∀ n, MeasurableSet (Sseq n)) {φ : S → ℝ} (hφ : Measurable φ) (μ : Measure S) :
    Measurable (poissonSigmaFiniteLikelihoodRatio Sseq φ μ) := by
  rw [funext (poissonSigmaFiniteLikelihoodRatio_def Sseq φ μ)]
  exact ((Real.continuous_exp.measurable.comp
    (measurable_poissonLogLikelihood hmeas hφ μ)).ennreal_ofReal).indicator
    (measurableSet_poissonNoZeroSet hφ)

private def finiteLRReal (φ : S → ℝ) (ν : Measure S) (η : PointPattern S) : ℝ :=
  (poissonNoZeroSet φ).indicator
    (fun η ↦ Real.exp ((∫ x, (1 - φ x) ∂ν) + ∫ x, Real.log (φ x) ∂η.1)) η

private lemma finiteLRReal_nonneg (φ : S → ℝ) (ν : Measure S) (η : PointPattern S) :
    0 ≤ finiteLRReal φ ν η := indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) η

private lemma ofReal_finiteLRReal (φ : S → ℝ) (ν : Measure S) (η : PointPattern S) :
    ENNReal.ofReal (finiteLRReal φ ν η) = poissonFiniteLikelihoodRatio φ ν η := by
  by_cases h : η ∈ poissonNoZeroSet φ <;> simp [finiteLRReal, poissonFiniteLikelihoodRatio_def, h]

private lemma measurable_finiteLRReal {φ : S → ℝ} (hφ : Measurable φ) (ν : Measure S) :
    Measurable (finiteLRReal φ ν) :=
  (Real.continuous_exp.measurable.comp (measurable_const.add
    (PointPattern.measurable_integral (Real.measurable_log.comp hφ)))).indicator
    (measurableSet_poissonNoZeroSet hφ)

private lemma integral_finiteLRReal_eq_one {la ν : Measure S}
    [IsFiniteMeasure la] [IsFiniteMeasure ν] {φ : S → ℝ} (hφ : Measurable φ)
    (hφ0 : ∀ x, 0 ≤ φ x) (hla : la = ν.withDensity (fun x ↦ ENNReal.ofReal (φ x))) :
    Integrable (finiteLRReal φ ν) (poissonPPLaw ν) ∧
      ∫ η, finiteLRReal φ ν η ∂poissonPPLaw ν = 1 := by
  have hl : ∫⁻ η, ENNReal.ofReal (finiteLRReal φ ν η) ∂poissonPPLaw ν = 1 := by
    simp_rw [ofReal_finiteLRReal]
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← poissonPPLaw_eq_withDensity_of_isFiniteMeasure hφ hφ0 hla, measure_univ]
  exact ⟨⟨(measurable_finiteLRReal hφ ν).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (finiteLRReal_nonneg φ ν)), hl]
      exact ENNReal.one_lt_top⟩, by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (finiteLRReal_nonneg φ ν))
      (measurable_finiteLRReal hφ ν).aestronglyMeasurable, hl, ENNReal.toReal_one]⟩

private lemma lintegral_sqrt_finiteLRReal {la ν : Measure S}
    [IsFiniteMeasure la] [IsFiniteMeasure ν] {φ : S → ℝ} (hφ : Measurable φ)
    (hφ0 : ∀ x, 0 ≤ φ x) (hla : la = ν.withDensity (fun x ↦ ENNReal.ofReal (φ x))) :
    ∫⁻ η, ENNReal.ofReal (Real.sqrt (finiteLRReal φ ν η)) ∂poissonPPLaw ν =
      ENNReal.ofReal (Real.exp (-(1 / 2) * ∫ x, (Real.sqrt (φ x) - 1) ^ 2 ∂ν)) := by
  let ψ : S → ℝ := fun x ↦ Real.sqrt (φ x)
  have hψ : Measurable ψ := Real.continuous_sqrt.measurable.comp hφ
  have hψ0 (x : S) : 0 ≤ ψ x := Real.sqrt_nonneg (φ x)
  let ξ : Measure S := ν.withDensity (fun x ↦ ENNReal.ofReal (ψ x))
  have _ : IsFiniteMeasure ξ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hle (x : S) : ENNReal.ofReal (ψ x) ≤ 1 + ENNReal.ofReal (φ x) := by
      refine (ENNReal.ofReal_le_ofReal (sqrt_le_one_add (hφ0 x))).trans_eq ?_
      rw [ENNReal.ofReal_add zero_le_one (hφ0 x), ENNReal.ofReal_one]
    refine (lintegral_mono hle).trans_lt ?_
    rw [lintegral_add_left measurable_const, lintegral_one,
      show ∫⁻ x, ENNReal.ofReal (φ x) ∂ν = la Set.univ by
        rw [hla, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]]
    exact ENNReal.add_lt_top.mpr ⟨measure_lt_top ν _, measure_lt_top la _⟩⟩
  have hφ_int : Integrable φ ν := (integrable_of_withDensity_isFiniteMeasure hφ hφ0 hla).1
  have hψ_int : Integrable ψ ν := (integrable_of_withDensity_isFiniteMeasure hψ hψ0 rfl).1
  have h1_int : Integrable (fun _ : S ↦ (1 : ℝ)) ν := integrable_const 1
  have hsq_int : Integrable (fun x ↦ (Real.sqrt (φ x) - 1) ^ 2) ν := by
    rw [show (fun x ↦ (Real.sqrt (φ x) - 1) ^ 2) = fun x ↦ φ x - 2 * ψ x + 1 from
      funext fun x ↦ sq_sqrt_sub_one_eq (hφ0 x)]
    exact (hφ_int.sub (hψ_int.const_mul 2)).add h1_int
  have h1ψ_int : Integrable (fun x ↦ 1 - ψ x) ν := h1_int.sub hψ_int
  have hscalar : (1 / 2 : ℝ) * (∫ x, (1 - φ x) ∂ν) =
      -(1 / 2) * (∫ x, (Real.sqrt (φ x) - 1) ^ 2 ∂ν) + ∫ x, (1 - ψ x) ∂ν := by
    rw [← integral_const_mul, show (fun x ↦ (1 / 2 : ℝ) * (1 - φ x)) =
      fun x ↦ -(1 / 2) * (Real.sqrt (φ x) - 1) ^ 2 + (1 - ψ x) from
        funext fun x ↦ half_one_sub_eq (hφ0 x),
      integral_add (hsq_int.const_mul _) h1ψ_int, integral_const_mul]
  have hset : poissonNoZeroSet ψ = poissonNoZeroSet φ := by
    ext η; simp only [mem_poissonNoZeroSet_iff]
    rw [show {x : S | ψ x = 0} = {x : S | φ x = 0} from Set.ext fun x ↦ Real.sqrt_eq_zero (hφ0 x)]
  have hlog_ψ : (fun x ↦ Real.log (ψ x)) = fun x ↦ (1 / 2 : ℝ) * Real.log (φ x) := by
    ext x; rcases eq_or_lt_of_le (hφ0 x) with h0 | hpos
    · simp [ψ, ← h0]
    · dsimp only [ψ]; rw [Real.log_sqrt hpos.le]; ring
  have hpt_η (η : PointPattern S) : Real.sqrt (finiteLRReal φ ν η) =
      Real.exp (-(1 / 2) * ∫ x, (Real.sqrt (φ x) - 1) ^ 2 ∂ν) * finiteLRReal ψ ν η := by
    by_cases hmem : η ∈ poissonNoZeroSet φ
    · have hmem' : η ∈ poissonNoZeroSet ψ := hset.symm ▸ hmem
      simp only [finiteLRReal, indicator_of_mem hmem, indicator_of_mem hmem']
      rw [show ∀ u : ℝ, Real.sqrt (Real.exp u) = Real.exp ((1 / 2) * u) from fun u ↦ by
          rw [show Real.exp u = Real.exp ((1 / 2) * u) ^ 2 by rw [sq, ← Real.exp_add]; ring_nf,
            Real.sqrt_sq (Real.exp_pos _).le],
        mul_add, hscalar, ← Real.exp_add, hlog_ψ, integral_const_mul]
      congr 1; ring
    · have hmem' : η ∉ poissonNoZeroSet ψ := fun h ↦ hmem (hset ▸ h)
      simp [finiteLRReal, indicator_of_notMem hmem, indicator_of_notMem hmem']
  simp_rw [hpt_η]
  obtain ⟨hξ_int, hξ_one⟩ := integral_finiteLRReal_eq_one (la := ξ) hψ hψ0 rfl
  rw [← ofReal_integral_eq_lintegral_ofReal (hξ_int.const_mul _)
    (Eventually.of_forall fun η ↦ mul_nonneg (Real.exp_pos _).le (finiteLRReal_nonneg ψ ν η)),
    integral_const_mul, hξ_one, mul_one]

private lemma indepFun_truncPointPattern (μ : Measure S) [SigmaFinite μ]
    {U V : Set S} (hU : MeasurableSet U) (hV : MeasurableSet V) (hdisj : Disjoint U V) :
    IndepFun (truncPointPattern U) (truncPointPattern V) (poissonPPLaw μ) := by
  have hind := (isPoissonRandomMeasure_poissonPPLaw μ).indepFun_restrict hU hV hdisj
  have hcomp (W : Set S) : (Subtype.val ∘ truncPointPattern W) =
      fun ω : PointPattern S ↦ ω.1.restrict W :=
    funext fun ω ↦ coe_truncPointPattern W ω
  rw [IndepFun_iff_Indep] at hind ⊢
  simpa only [Subtype.instMeasurableSpace, MeasurableSpace.comap_comp, hcomp] using hind

private lemma isFiniteMeasure_restrict_of_sq_sqrt_sub_one {la μ : Measure S}
    {φ : S → ℝ} (hφ : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hla : la = μ.withDensity (fun x ↦ ENNReal.ofReal (φ x)))
    (hsq : Integrable (fun x ↦ (Real.sqrt (φ x) - 1) ^ 2) μ)
    {U : Set S} (hU : MeasurableSet U) (hUfin : μ U < ∞) : IsFiniteMeasure (la.restrict U) := by
  refine isFiniteMeasure_restrict.mpr ?_
  have hl := (integrable_sq_sqrt_sub_one_iff_lintegral_lt_top hφ).mp hsq
  have hbound := measure_le_four_mul_add_three_mul_lintegral_sq_sqrt_sub_one hφ hφ0 hla hU
  have hrhs_lt : 4 * μ U + 3 * ∫⁻ x in U, ENNReal.ofReal ((Real.sqrt (φ x) - 1) ^ 2) ∂μ < ∞ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofNat_ne_top.lt_top hUfin,
      ENNReal.mul_lt_top ENNReal.ofNat_ne_top.lt_top ((setLIntegral_le_lintegral U _).trans_lt hl)⟩
  exact (hbound.trans_lt hrhs_lt).ne

private lemma integrableOn_one_sub_of_restrict_lt_top {la μ : Measure S}
    {φ : S → ℝ} (hφ : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hla : la = μ.withDensity (fun x ↦ ENNReal.ofReal (φ x)))
    (hsq : Integrable (fun x ↦ (Real.sqrt (φ x) - 1) ^ 2) μ)
    {U : Set S} (hU : MeasurableSet U) (hUfin : μ U < ∞) :
    IntegrableOn (fun x ↦ 1 - φ x) U μ := by
  let _ : IsFiniteMeasure (la.restrict U) :=
    isFiniteMeasure_restrict_of_sq_sqrt_sub_one hφ hφ0 hla hsq hU hUfin
  let _ : IsFiniteMeasure (μ.restrict U) := isFiniteMeasure_restrict.mpr hUfin.ne
  have hwd : la.restrict U = (μ.restrict U).withDensity (fun x ↦ ENNReal.ofReal (φ x)) := by
    rw [hla, restrict_withDensity hU]
  exact (integrable_const 1).sub (integrable_of_withDensity_isFiniteMeasure hφ hφ0 hwd).1

private lemma finiteLRReal_trunc_union {la μ : Measure S} {φ : S → ℝ} (hφ : Measurable φ)
    (hφ0 : ∀ x, 0 ≤ φ x) (hla : la = μ.withDensity (fun x ↦ ENNReal.ofReal (φ x)))
    (hsq : Integrable (fun x ↦ (Real.sqrt (φ x) - 1) ^ 2) μ)
    {U V : Set S} (hU : MeasurableSet U) (hV : MeasurableSet V) (hdisj : Disjoint U V)
    (hUVfin : μ (U ∪ V) < ∞) {η : PointPattern S} (hη : η.1 (U ∪ V) < ∞) :
    finiteLRReal φ (μ.restrict (U ∪ V)) (truncPointPattern (U ∪ V) η) =
      finiteLRReal φ (μ.restrict U) (truncPointPattern U η) *
        finiteLRReal φ (μ.restrict V) (truncPointPattern V η) := by
  have hZ : MeasurableSet {x : S | φ x = 0} := measurableSet_eq_fun hφ measurable_const
  have hnozero : truncPointPattern (U ∪ V) η ∈ poissonNoZeroSet φ ↔
      truncPointPattern U η ∈ poissonNoZeroSet φ ∧
        truncPointPattern V η ∈ poissonNoZeroSet φ := by
    simp only [mem_poissonNoZeroSet_iff, coe_truncPointPattern, Measure.restrict_apply hZ]
    refine ⟨fun h0 ↦ ⟨measure_mono_null (inter_subset_inter_right _ subset_union_left) h0,
      measure_mono_null (inter_subset_inter_right _ subset_union_right) h0⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
    rw [inter_union_distrib_left]; exact measure_union_null h1 h2
  by_cases hmem : truncPointPattern (U ∪ V) η ∈ poissonNoZeroSet φ
  · obtain ⟨hmU, hmV⟩ := hnozero.mp hmem
    simp only [finiteLRReal, indicator_of_mem hmem, indicator_of_mem hmU, indicator_of_mem hmV,
      coe_truncPointPattern, ← Real.exp_add]; congr 1
    have h1φ := integrableOn_one_sub_of_restrict_lt_top hφ hφ0 hla hsq (hU.union hV) hUVfin
    have hlog : IntegrableOn (fun x ↦ Real.log (φ x)) (U ∪ V) η.1 :=
      PointPattern.integrableOn_of_measure_lt_top η (hU.union hV) hη
        (Real.measurable_log.comp hφ)
    rw [setIntegral_union hdisj hV (h1φ.mono_set subset_union_left)
      (h1φ.mono_set subset_union_right),
      setIntegral_union hdisj hV (hlog.mono_set subset_union_left)
      (hlog.mono_set subset_union_right)]; ring
  · have hnot := mt hnozero.mpr hmem
    simp only [finiteLRReal, indicator_of_notMem hmem]
    by_cases hmU : truncPointPattern U η ∈ poissonNoZeroSet φ
    · simp [indicator_of_notMem (fun hmV ↦ hnot ⟨hmU, hmV⟩)]
    · simp [indicator_of_notMem hmU]

private def sigmaFiniteLRReal (Sseq : ℕ → Set S) (φ : S → ℝ) (μ : Measure S)
    (η : PointPattern S) : ℝ :=
  (poissonNoZeroSet φ).indicator (fun η ↦ Real.exp (poissonLogLikelihood Sseq φ μ η)) η

private lemma sigmaFiniteLRReal_nonneg (Sseq : ℕ → Set S) (φ : S → ℝ) (μ : Measure S)
    (η : PointPattern S) : 0 ≤ sigmaFiniteLRReal Sseq φ μ η :=
  indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) η

private lemma ofReal_sigmaFiniteLRReal (Sseq : ℕ → Set S) (φ : S → ℝ) (μ : Measure S)
    (η : PointPattern S) :
    ENNReal.ofReal (sigmaFiniteLRReal Sseq φ μ η) =
      poissonSigmaFiniteLikelihoodRatio Sseq φ μ η := by
  by_cases h : η ∈ poissonNoZeroSet φ <;>
    simp [sigmaFiniteLRReal, poissonSigmaFiniteLikelihoodRatio_def, h]

private lemma measurable_sigmaFiniteLRReal {Sseq : ℕ → Set S}
    (hmeas : ∀ n, MeasurableSet (Sseq n)) {φ : S → ℝ} (hφ : Measurable φ) (μ : Measure S) :
    Measurable (sigmaFiniteLRReal Sseq φ μ) :=
  (Real.continuous_exp.measurable.comp (measurable_poissonLogLikelihood hmeas hφ μ)).indicator
    (measurableSet_poissonNoZeroSet hφ)

private lemma integrable_sq_sqrt_sub_one_of_ehellingerDist_lt_top {la μ : Measure S}
    [SigmaFinite μ] {φ : S → ℝ} (hφ : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hla : la = μ.withDensity (fun x ↦ ENNReal.ofReal (φ x)))
    (hH : ehellingerDist la μ < ∞) :
    Integrable (fun x ↦ (Real.sqrt (φ x) - 1) ^ 2) μ := by
  have hSq : InformationTheory.ehellingerSq la μ < ∞ := by
    rw [ehellingerDist_def] at hH; by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hH; exact lt_irrefl _ hH
  let φ_nn : S → ℝ≥0 := fun x ↦ ⟨φ x, hφ0 x⟩
  have hla_nn : la = μ.withDensity (fun x ↦ (φ_nn x : ℝ≥0∞)) :=
    hla.trans (withDensity_congr_ae (Eventually.of_forall fun x ↦
      ENNReal.ofReal_eq_coe_nnreal (hφ0 x)))
  have hhell := ehellingerSq_eq_lintegral_of_ac (φ := φ_nn) hφ.subtype_mk hla_nn
  change InformationTheory.ehellingerSq la μ =
    2⁻¹ * ∫⁻ x, ENNReal.ofReal ((Real.sqrt (φ x) - 1) ^ 2) ∂μ at hhell
  rw [hhell] at hSq
  have hl_lt : (∫⁻ x, ENNReal.ofReal ((Real.sqrt (φ x) - 1) ^ 2) ∂μ) < ∞ := by
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (by simp)] at hSq; exact lt_irrefl _ hSq
  exact (integrable_sq_sqrt_sub_one_iff_lintegral_lt_top hφ).mpr hl_lt

private lemma integral_finiteLRReal_trunc_eq_one {la μ : Measure S} [SigmaFinite μ]
    {φ : S → ℝ} (hφ : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hla : la = μ.withDensity (fun x ↦ ENNReal.ofReal (φ x)))
    (hsq : Integrable (fun x ↦ (Real.sqrt (φ x) - 1) ^ 2) μ)
    {U : Set S} (hU : MeasurableSet U) (hUfin : μ U < ∞) :
    Integrable (fun η ↦ finiteLRReal φ (μ.restrict U) (truncPointPattern U η))
        (poissonPPLaw μ) ∧
      ∫ η, finiteLRReal φ (μ.restrict U) (truncPointPattern U η) ∂poissonPPLaw μ = 1 := by
  let _ : IsFiniteMeasure (la.restrict U) :=
    isFiniteMeasure_restrict_of_sq_sqrt_sub_one hφ hφ0 hla hsq hU hUfin
  let _ : IsFiniteMeasure (μ.restrict U) := isFiniteMeasure_restrict.mpr hUfin.ne
  have hwd : la.restrict U = (μ.restrict U).withDensity (fun x ↦ ENNReal.ofReal (φ x)) := by
    rw [hla, restrict_withDensity hU]
  obtain ⟨hi, h1⟩ := integral_finiteLRReal_eq_one hφ hφ0 hwd
  rw [← map_truncPointPattern_poissonPPLaw μ hU] at hi h1
  exact ⟨(integrable_map_measure hi.aestronglyMeasurable
      (measurable_truncPointPattern hU).aemeasurable).mp hi,
    (integral_map (measurable_truncPointPattern hU).aemeasurable
      hi.aestronglyMeasurable).symm.trans h1⟩

private lemma tendsto_setIntegral_inter_exhausting {ν : Measure S} {Sseq : ℕ → Set S}
    (hmeas : ∀ n, MeasurableSet (Sseq n)) (hmono : Monotone Sseq)
    (hunion : ⋃ n, Sseq n = Set.univ) {B : Set S} (hB : MeasurableSet B)
    {g : S → ℝ} (hg : Measurable g) (hint : IntegrableOn g B ν) :
    Tendsto (fun n ↦ ∫ x in B ∩ Sseq n, g x ∂ν) atTop (𝓝 (∫ x in B, g x ∂ν)) := by
  simp_rw [← integral_indicator (hB.inter (hmeas _)), ← integral_indicator hB]
  refine tendsto_integral_of_dominated_convergence (B.indicator fun x ↦ ‖g x‖)
    (fun n ↦ (hg.indicator (hB.inter (hmeas n))).aestronglyMeasurable)
    ((integrable_indicator_iff hB).mpr hint.norm)
    (fun n ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
  · by_cases hx : x ∈ B ∩ Sseq n
    · simp [hx, hx.1]
    · simp only [indicator_of_notMem hx, norm_zero]
      exact indicator_nonneg (fun _ _ ↦ norm_nonneg _) x
  · obtain ⟨N, hN⟩ := mem_iUnion.mp (hunion ▸ mem_univ x)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    by_cases hxB : x ∈ B <;> simp [hxB, hmono hn hN]

private lemma integrableOn_log_and_one_sub_of_sq_sqrt_sub_one {μ : Measure S} {φ : S → ℝ}
    (hφ : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hsq : Integrable (fun x ↦ (Real.sqrt (φ x) - 1) ^ 2) μ) :
    IntegrableOn (fun x ↦ Real.log (φ x) + 1 - φ x) (logNearOneSet φ) μ ∧
      IntegrableOn (fun x ↦ 1 - φ x) (logNearOneSet φ)ᶜ μ := by
  let A : Set S := logNearOneSet φ
  have hA : MeasurableSet A := measurableSet_logNearOneSet hφ
  have hlog : Measurable fun x ↦ Real.log (φ x) := Real.measurable_log.comp hφ
  refine ⟨(integrable_indicator_iff hA).mp ?_, (integrable_indicator_iff hA.compl).mp ?_⟩
  · refine (hsq.const_mul (2 * Real.exp 3)).mono'
      (((hlog.add measurable_const).sub hφ).indicator hA).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ A
    · obtain ⟨hpos, hle⟩ := mem_logNearOneSet_iff.mp hx
      simpa only [indicator_of_mem hx, Real.norm_eq_abs] using
        abs_log_add_one_sub_le_two_mul_exp_three_mul_sq_sqrt_sub_one hpos hle
    · simp only [indicator_of_notMem hx, norm_zero]; positivity
  · let K : ℝ := (Real.exp 1 + 1) / (Real.sqrt (Real.exp 1) - 1) ^ 2
    refine (hsq.const_mul K).mono'
      ((measurable_const.sub hφ).indicator hA.compl).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Aᶜ
    · simpa only [indicator_of_mem hx, Real.norm_eq_abs] using
        abs_one_sub_le_exp_one_const_mul_sq_sqrt_sub_one (hφ0 x)
          (mem_compl_logNearOneSet_of_nonneg (hφ0 x) hx)
    · simp only [indicator_of_notMem hx, norm_zero]
      exact mul_nonneg (by dsimp [K]; positivity) (sq_nonneg _)

private lemma tendsto_finiteLRReal_trunc_on_omega {la μ : Measure S} {Sseq : ℕ → Set S}
    (hmeas : ∀ n, MeasurableSet (Sseq n)) (hmono : Monotone Sseq)
    (hunion : ⋃ n, Sseq n = Set.univ) (hfin : ∀ n, μ (Sseq n) < ∞)
    {φ : S → ℝ} (hφ : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hla : la = μ.withDensity (fun x ↦ ENNReal.ofReal (φ x)))
    (hsq : Integrable (fun x ↦ (Real.sqrt (φ x) - 1) ^ 2) μ)
    {η : PointPattern S} (hη : η ∈ poissonDensityOmega1 φ ∩ poissonDensityOmega2 Sseq φ μ) :
    Tendsto (fun n ↦ finiteLRReal φ (μ.restrict (Sseq n)) (truncPointPattern (Sseq n) η))
      atTop (𝓝 (sigmaFiniteLRReal Sseq φ μ η)) := by
  let A : Set S := logNearOneSet φ
  have hA : MeasurableSet A := measurableSet_logNearOneSet hφ
  have hlog : Measurable fun x ↦ Real.log (φ x) := Real.measurable_log.comp hφ
  obtain ⟨hη1, hη2⟩ := hη
  obtain ⟨hcomp, hη_fin⟩ := mem_poissonDensityOmega2_iff.mp hη2
  by_cases hmem : η ∈ poissonNoZeroSet φ
  · have hmem_n (n : ℕ) : truncPointPattern (Sseq n) η ∈ poissonNoZeroSet φ := by
      rw [mem_poissonNoZeroSet_iff, coe_truncPointPattern,
        Measure.restrict_apply (measurableSet_eq_fun hφ measurable_const)]
      exact measure_mono_null inter_subset_left (mem_poissonNoZeroSet_iff.mp hmem)
    simp only [sigmaFiniteLRReal, indicator_of_mem hmem]
    have hval_n (n : ℕ) :
        finiteLRReal φ (μ.restrict (Sseq n)) (truncPointPattern (Sseq n) η) =
          Real.exp ((∫ x in A ∩ Sseq n, Real.log (φ x) ∂η.1 -
              ∫ x in A ∩ Sseq n, Real.log (φ x) ∂μ) +
            (∫ x in Aᶜ ∩ Sseq n, Real.log (φ x) ∂η.1) +
            (∫ x in A ∩ Sseq n, (Real.log (φ x) + 1 - φ x) ∂μ) +
            ∫ x in Aᶜ ∩ Sseq n, (1 - φ x) ∂μ) := by
      simp only [finiteLRReal, indicator_of_mem (hmem_n n), coe_truncPointPattern]; congr 1
      have hdisj : Disjoint (A ∩ Sseq n) (Aᶜ ∩ Sseq n) :=
        disjoint_compl_right.mono inter_subset_left inter_subset_left
      have hu_eq : (A ∩ Sseq n) ∪ (Aᶜ ∩ Sseq n) = Sseq n := by
        rw [← union_inter_distrib_right, union_compl_self, univ_inter]
      have h1φ_n := integrableOn_one_sub_of_restrict_lt_top hφ hφ0 hla hsq (hmeas n) (hfin n)
      have hlog_η_n := PointPattern.integrableOn_of_measure_lt_top η (hmeas n) (hη_fin n) hlog
      have hmu_split : ∫ x in Sseq n, (1 - φ x) ∂μ =
          (∫ x in A ∩ Sseq n, (1 - φ x) ∂μ) + ∫ x in Aᶜ ∩ Sseq n, (1 - φ x) ∂μ := by
        conv_lhs => rw [← hu_eq]
        exact setIntegral_union hdisj (hA.compl.inter (hmeas n))
          (h1φ_n.mono_set inter_subset_right) (h1φ_n.mono_set inter_subset_right)
      have hη_split : ∫ x in Sseq n, Real.log (φ x) ∂η.1 =
          (∫ x in A ∩ Sseq n, Real.log (φ x) ∂η.1) + ∫ x in Aᶜ ∩ Sseq n, Real.log (φ x) ∂η.1 := by
        conv_lhs => rw [← hu_eq]
        exact setIntegral_union hdisj (hA.compl.inter (hmeas n))
          (hlog_η_n.mono_set inter_subset_right) (hlog_η_n.mono_set inter_subset_right)
      have hw_split : ∫ x in A ∩ Sseq n, (Real.log (φ x) + 1 - φ x) ∂μ =
          (∫ x in A ∩ Sseq n, Real.log (φ x) ∂μ) + ∫ x in A ∩ Sseq n, (1 - φ x) ∂μ := by
        rw [show (fun x ↦ Real.log (φ x) + 1 - φ x) = fun x ↦ Real.log (φ x) + (1 - φ x) from
          funext fun _ ↦ by ring]
        exact integral_add (((compensatedIntegralConverges_def _ _ _ _ _).mp hcomp).1 n).2
          (h1φ_n.mono_set inter_subset_right)
      rw [hmu_split, hη_split, hw_split]; ring
    simp_rw [hval_n]; rw [poissonLogLikelihood_def]; refine (Real.continuous_exp.tendsto _).comp ?_
    obtain ⟨hint_w, hint_z⟩ := integrableOn_log_and_one_sub_of_sq_sqrt_sub_one hφ hφ0 hsq
    have hint_Z := PointPattern.integrableOn_of_measure_lt_top η hA.compl
      (mem_poissonDensityOmega1_iff.mp hη1).2 hlog
    exact (((hcomp.tendsto_compensatedIntegral.add
      (tendsto_setIntegral_inter_exhausting hmeas hmono hunion hA.compl hlog hint_Z)).add
      (tendsto_setIntegral_inter_exhausting hmeas hmono hunion hA
        ((hlog.add measurable_const).sub hφ) hint_w)).add
      (tendsto_setIntegral_inter_exhausting hmeas hmono hunion hA.compl
        (measurable_const.sub hφ) hint_z))
  · simp only [sigmaFiniteLRReal, indicator_of_notMem hmem]
    let Z : Set S := {x | φ x = 0}
    have hZ : MeasurableSet Z := measurableSet_eq_fun hφ measurable_const
    have htend : Tendsto (fun n ↦ η.1 (Z ∩ Sseq n)) atTop (𝓝 (η.1 Z)) := by
      have hZ_eq : (⋃ n, Z ∩ Sseq n) = Z := by rw [← inter_iUnion, hunion, inter_univ]
      have ht := tendsto_measure_iUnion_atTop (μ := η.1) (s := fun n ↦ Z ∩ Sseq n)
        (fun m n hmn ↦ inter_subset_inter_right Z (hmono hmn))
      rwa [hZ_eq] at ht
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [htend.eventually (Ioi_mem_nhds
      (pos_iff_ne_zero.mpr (mt mem_poissonNoZeroSet_iff.mpr hmem)))] with n hn
    have hnot_n : truncPointPattern (Sseq n) η ∉ poissonNoZeroSet φ := by
      rw [mem_poissonNoZeroSet_iff, coe_truncPointPattern, Measure.restrict_apply hZ]; exact hn.ne'
    simp [finiteLRReal, indicator_of_notMem hnot_n]

private lemma integral_sq_sub_sqrt_finiteLRReal_trunc_le {la μ : Measure S} [SigmaFinite μ]
    {Sseq : ℕ → Set S} (hmeas : ∀ n, MeasurableSet (Sseq n)) (hmono : Monotone Sseq)
    (hfin : ∀ n, μ (Sseq n) < ∞) {φ : S → ℝ} (hφ : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hla : la = μ.withDensity (fun x ↦ ENNReal.ofReal (φ x)))
    (hsq : Integrable (fun x ↦ (Real.sqrt (φ x) - 1) ^ 2) μ) {m n : ℕ} (hmn : m ≤ n) :
    Integrable
      (fun η ↦ (Real.sqrt (finiteLRReal φ (μ.restrict (Sseq n)) (truncPointPattern (Sseq n) η)) -
        Real.sqrt (finiteLRReal φ (μ.restrict (Sseq m)) (truncPointPattern (Sseq m) η))) ^ 2)
      (poissonPPLaw μ) ∧
      ∫ η, (Real.sqrt (finiteLRReal φ (μ.restrict (Sseq n)) (truncPointPattern (Sseq n) η)) -
          Real.sqrt (finiteLRReal φ (μ.restrict (Sseq m)) (truncPointPattern (Sseq m) η))) ^ 2
        ∂poissonPPLaw μ ≤
        2 - 2 * Real.exp (-(1 / 2) * ∫ x in (Sseq m)ᶜ, (Real.sqrt (φ x) - 1) ^ 2 ∂μ) := by
  let P := poissonPPLaw μ
  let gm := fun η ↦ finiteLRReal φ (μ.restrict (Sseq m)) (truncPointPattern (Sseq m) η)
  let gn := fun η ↦ finiteLRReal φ (μ.restrict (Sseq n)) (truncPointPattern (Sseq n) η)
  let D : Set S := Sseq n \ Sseq m
  have hD : MeasurableSet D := (hmeas n).diff (hmeas m)
  have hdisj : Disjoint (Sseq m) D := disjoint_sdiff_self_right
  have hunion_mn : Sseq m ∪ D = Sseq n := union_sdiff_cancel (hmono hmn)
  have hD_fin : μ D < ∞ := (measure_mono sdiff_subset).trans_lt (hfin n)
  let _ : IsFiniteMeasure (la.restrict D) :=
    isFiniteMeasure_restrict_of_sq_sqrt_sub_one hφ hφ0 hla hsq hD hD_fin
  let _ : IsFiniteMeasure (μ.restrict D) := isFiniteMeasure_restrict.mpr hD_fin.ne
  obtain ⟨hgm_int, hgm_one⟩ : Integrable gm P ∧ ∫ η, gm η ∂P = 1 :=
    integral_finiteLRReal_trunc_eq_one hφ hφ0 hla hsq (hmeas m) (hfin m)
  obtain ⟨hgn_int, hgn_one⟩ : Integrable gn P ∧ ∫ η, gn η ∂P = 1 :=
    integral_finiteLRReal_trunc_eq_one hφ hφ0 hla hsq (hmeas n) (hfin n)
  let Y := fun η ↦ Real.sqrt (finiteLRReal φ (μ.restrict D) (truncPointPattern D η))
  have hae_prod : (fun η ↦ ENNReal.ofReal (Real.sqrt (gn η) * Real.sqrt (gm η))) =ᵐ[P]
      fun η ↦ ENNReal.ofReal (gm η) * ENNReal.ofReal (Y η) := by
    filter_upwards [(ae_forall_lt_top_poissonPPLaw μ hfin).mono fun η hη ↦ hη n] with η hηn
    have hfac := finiteLRReal_trunc_union hφ hφ0 hla hsq (hmeas m) hD hdisj
      (hunion_mn.symm ▸ hfin n) (hunion_mn.symm ▸ hηn)
    rw [hunion_mn] at hfac
    have hg0 : 0 ≤ gm η := finiteLRReal_nonneg _ _ _
    have hsqrt_fac : Real.sqrt (gn η) * Real.sqrt (gm η) = gm η * Y η := by
      dsimp only [gn, gm, Y]; rw [hfac, Real.sqrt_mul hg0, mul_right_comm, ← sq, Real.sq_sqrt hg0]
    rw [hsqrt_fac, ENNReal.ofReal_mul hg0]
  have hind_XY : IndepFun (fun η ↦ ENNReal.ofReal (gm η)) (fun η ↦ ENNReal.ofReal (Y η)) P :=
    (indepFun_truncPointPattern μ (hmeas m) hD hdisj).comp
      (measurable_finiteLRReal hφ _).ennreal_ofReal
      (Real.continuous_sqrt.measurable.comp (measurable_finiteLRReal hφ _)).ennreal_ofReal
  have hm1 : Measurable fun η ↦ ENNReal.ofReal (gm η) :=
    ((measurable_finiteLRReal hφ _).comp (measurable_truncPointPattern (hmeas m))).ennreal_ofReal
  have hm2 : Measurable fun η ↦ ENNReal.ofReal (Y η) :=
    (Real.continuous_sqrt.measurable.comp
      ((measurable_finiteLRReal hφ _).comp (measurable_truncPointPattern hD))).ennreal_ofReal
  have hl_XY : ∫⁻ η, ENNReal.ofReal (Real.sqrt (gn η) * Real.sqrt (gm η)) ∂P =
      ENNReal.ofReal (Real.exp (-(1 / 2) * ∫ x in D, (Real.sqrt (φ x) - 1) ^ 2 ∂μ)) := by
    rw [lintegral_congr_ae hae_prod]
    change ∫⁻ η, ((fun η ↦ ENNReal.ofReal (gm η)) * (fun η ↦ ENNReal.ofReal (Y η))) η ∂P = _
    rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hm1 hm2 hind_XY]
    have hl1 : ∫⁻ η, ENNReal.ofReal (gm η) ∂P = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hgm_int
        (Eventually.of_forall fun _ ↦ finiteLRReal_nonneg _ _ _), hgm_one, ENNReal.ofReal_one]
    have hwd_D : la.restrict D = (μ.restrict D).withDensity (fun x ↦ ENNReal.ofReal (φ x)) := by
      rw [hla, restrict_withDensity hD]
    have hm_sqrt :
        Measurable fun η ↦ ENNReal.ofReal (Real.sqrt (finiteLRReal φ (μ.restrict D) η)) :=
      (Real.continuous_sqrt.measurable.comp (measurable_finiteLRReal hφ _)).ennreal_ofReal
    rw [hl1, one_mul]; dsimp only [Y]
    rw [← lintegral_map hm_sqrt (measurable_truncPointPattern hD),
      map_truncPointPattern_poissonPPLaw μ hD, lintegral_sqrt_finiteLRReal hφ hφ0 hwd_D]
  have hprod_nn (η : PointPattern S) : 0 ≤ Real.sqrt (gn η) * Real.sqrt (gm η) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hprod_meas : Measurable fun η ↦ Real.sqrt (gn η) * Real.sqrt (gm η) :=
    (Real.continuous_sqrt.measurable.comp
      ((measurable_finiteLRReal hφ _).comp (measurable_truncPointPattern (hmeas n)))).mul
      (Real.continuous_sqrt.measurable.comp
        ((measurable_finiteLRReal hφ _).comp (measurable_truncPointPattern (hmeas m))))
  have hprod_int : Integrable (fun η ↦ Real.sqrt (gn η) * Real.sqrt (gm η)) P :=
    ⟨hprod_meas.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hprod_nn), hl_XY]
      exact ENNReal.ofReal_lt_top⟩
  have hprod_val : ∫ η, Real.sqrt (gn η) * Real.sqrt (gm η) ∂P =
      Real.exp (-(1 / 2) * ∫ x in D, (Real.sqrt (φ x) - 1) ^ 2 ∂μ) := by
    have h := ofReal_integral_eq_lintegral_ofReal hprod_int (Eventually.of_forall hprod_nn)
    rw [hl_XY] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hprod_nn) (Real.exp_pos _).le).mp h
  have hdiff_eq : (fun η ↦ (Real.sqrt (gn η) - Real.sqrt (gm η)) ^ 2) =
      fun η ↦ gn η + gm η - 2 * (Real.sqrt (gn η) * Real.sqrt (gm η)) := by
    ext η
    rw [sub_sq, Real.sq_sqrt (finiteLRReal_nonneg _ _ _), Real.sq_sqrt (finiteLRReal_nonneg _ _ _)]
    ring
  have hdiff_int : Integrable (fun η ↦ (Real.sqrt (gn η) - Real.sqrt (gm η)) ^ 2) P := by
    rw [hdiff_eq]; exact (hgn_int.add hgm_int).sub (hprod_int.const_mul 2)
  have hgnm_int : Integrable (fun η ↦ gn η + gm η) P := hgn_int.add hgm_int
  refine ⟨hdiff_int, ?_⟩
  change ∫ η, (Real.sqrt (gn η) - Real.sqrt (gm η)) ^ 2 ∂P ≤ _
  rw [hdiff_eq, integral_sub hgnm_int (hprod_int.const_mul 2),
    integral_add hgn_int hgm_int, hgn_one, hgm_one, integral_const_mul, hprod_val]
  have hD_le : ∫ x in D, (Real.sqrt (φ x) - 1) ^ 2 ∂μ ≤
      ∫ x in (Sseq m)ᶜ, (Real.sqrt (φ x) - 1) ^ 2 ∂μ :=
    setIntegral_mono_set hsq.integrableOn (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun _ hx ↦ hx.2)
  linarith [Real.exp_le_exp.mpr (by linarith :
    -(1 / 2) * (∫ x in (Sseq m)ᶜ, (Real.sqrt (φ x) - 1) ^ 2 ∂μ) ≤
      -(1 / 2) * ∫ x in D, (Real.sqrt (φ x) - 1) ^ 2 ∂μ)]

private lemma integral_sigmaFiniteLRReal_eq_one {la μ : Measure S} [SigmaFinite μ]
    {Sseq : ℕ → Set S} (hmeas : ∀ n, MeasurableSet (Sseq n)) (hmono : Monotone Sseq)
    (hunion : ⋃ n, Sseq n = Set.univ) (hfin : ∀ n, μ (Sseq n) < ∞)
    {φ : S → ℝ} (hφ : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hla : la = μ.withDensity (fun x ↦ ENNReal.ofReal (φ x)))
    (hsq : Integrable (fun x ↦ (Real.sqrt (φ x) - 1) ^ 2) μ) :
    Integrable (sigmaFiniteLRReal Sseq φ μ) (poissonPPLaw μ) ∧
      ∫ η, sigmaFiniteLRReal Sseq φ μ η ∂poissonPPLaw μ = 1 := by
  let P := poissonPPLaw μ
  let g := fun n η ↦ finiteLRReal φ (μ.restrict (Sseq n)) (truncPointPattern (Sseq n) η)
  let X := fun n η ↦ Real.sqrt (g n η)
  let Φ := sigmaFiniteLRReal Sseq φ μ
  let Z := fun η ↦ Real.sqrt (Φ η)
  have hg_meas (n : ℕ) : Measurable (g n) :=
    (measurable_finiteLRReal hφ _).comp (measurable_truncPointPattern (hmeas n))
  have hX_meas (n : ℕ) : Measurable (X n) := Real.continuous_sqrt.measurable.comp (hg_meas n)
  have hΦ_meas : Measurable Φ := measurable_sigmaFiniteLRReal hmeas hφ μ
  have hZ_meas : Measurable Z := Real.continuous_sqrt.measurable.comp hΦ_meas
  have hg_int_one (n : ℕ) := integral_finiteLRReal_trunc_eq_one hφ hφ0 hla hsq (hmeas n) (hfin n)
  have hae_g : ∀ᵐ η ∂P, Tendsto (fun n ↦ g n η) atTop (𝓝 (Φ η)) :=
    ((ae_mem_poissonDensityOmega1_poissonPPLaw μ hφ hφ0 hsq).and
      (ae_mem_poissonDensityOmega2_poissonPPLaw μ hmeas hmono hfin hφ hsq)).mono fun _ hη ↦
      tendsto_finiteLRReal_trunc_on_omega hmeas hmono hunion hfin hφ hφ0 hla hsq hη
  have hae_X : ∀ᵐ η ∂P, Tendsto (fun n ↦ X n η) atTop (𝓝 (Z η)) :=
    hae_g.mono fun _ hη ↦ (Real.continuous_sqrt.tendsto _).comp hη
  have hΦ_fatou : ∫⁻ η, ENNReal.ofReal (Φ η) ∂P ≤ 1 := by
    rw [lintegral_congr_ae (hae_g.mono fun _ hη ↦
      (((ENNReal.continuous_ofReal.tendsto _).comp hη).liminf_eq).symm)]
    refine (lintegral_liminf_le fun n ↦ (hg_meas n).ennreal_ofReal).trans ?_
    have hconst (n : ℕ) : ∫⁻ η, ENNReal.ofReal (g n η) ∂P = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hg_int_one n).1
        (Eventually.of_forall fun _ ↦ finiteLRReal_nonneg _ _ _), (hg_int_one n).2,
        ENNReal.ofReal_one]
    simp_rw [hconst, liminf_const]; exact le_rfl
  have hΦ_int : Integrable Φ P := ⟨hΦ_meas.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (sigmaFiniteLRReal_nonneg Sseq φ μ))]
    exact hΦ_fatou.trans_lt ENNReal.one_lt_top⟩
  have hΦ_le_one : ∫ η, Φ η ∂P ≤ 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hΦ_int
      (Eventually.of_forall (sigmaFiniteLRReal_nonneg Sseq φ μ))] at hΦ_fatou
    exact ENNReal.ofReal_le_one.mp hΦ_fatou
  refine ⟨hΦ_int, le_antisymm hΦ_le_one (one_le_of_forall_pos_one_add_mul ?_)⟩
  let r : ℕ → ℝ := fun m ↦ ∫ x in (Sseq m)ᶜ, (Real.sqrt (φ x) - 1) ^ 2 ∂μ
  let ε : ℕ → ℝ := fun m ↦ 2 - 2 * Real.exp (-(1 / 2) * r m)
  have hZX_le (m : ℕ) :
      Integrable (fun η ↦ (Z η - X m η) ^ 2) P ∧ ∫ η, (Z η - X m η) ^ 2 ∂P ≤ ε m := by
    have hε_nn : 0 ≤ ε m := by
      have hr_nn : 0 ≤ r m := setIntegral_nonneg (hmeas m).compl fun _ _ ↦ sq_nonneg _
      have hexp_le : Real.exp (-(1 / 2) * r m) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      dsimp only [ε]; linarith
    have hae_d : (fun η ↦ ENNReal.ofReal ((Z η - X m η) ^ 2)) =ᵐ[P]
        fun η ↦ liminf (fun n ↦ ENNReal.ofReal ((X n η - X m η) ^ 2)) atTop :=
      hae_X.mono fun η hη ↦ (((ENNReal.continuous_ofReal.tendsto _).comp
        (((continuous_pow 2).tendsto _).comp (hη.sub_const (X m η)))).liminf_eq).symm
    have hfatou_m : ∫⁻ η, ENNReal.ofReal ((Z η - X m η) ^ 2) ∂P ≤ ENNReal.ofReal (ε m) := by
      rw [lintegral_congr_ae hae_d]
      refine (lintegral_liminf_le fun n ↦
        (((hX_meas n).sub (hX_meas m)).pow_const 2).ennreal_ofReal).trans
        (liminf_le_of_frequently_le' ((eventually_ge_atTop m).frequently.mono fun n hmn ↦ ?_))
      obtain ⟨hd_int, hd_le⟩ : Integrable (fun a ↦ (X n - X m) a ^ 2) P ∧
          ∫ a, (X n - X m) a ^ 2 ∂P ≤ ε m :=
        integral_sq_sub_sqrt_finiteLRReal_trunc_le hmeas hmono hfin hφ hφ0 hla hsq hmn
      rw [← ofReal_integral_eq_lintegral_ofReal hd_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hd_le
    have hint_m : Integrable (fun η ↦ (Z η - X m η) ^ 2) P :=
      ⟨((hZ_meas.sub (hX_meas m)).pow_const 2).aestronglyMeasurable, by
        rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)]
        exact hfatou_m.trans_lt ENNReal.ofReal_lt_top⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint_m (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      at hfatou_m
    exact ⟨hint_m, (ENNReal.ofReal_le_ofReal_iff hε_nn).mp hfatou_m⟩
  have hr_tendsto : Tendsto r atTop (𝓝 0) := by
    dsimp only [r]; simp_rw [← integral_indicator (hmeas _).compl]
    rw [← integral_zero S ℝ (μ := μ)]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (Real.sqrt (φ x) - 1) ^ 2)
      (fun m ↦ (((Real.continuous_sqrt.measurable.comp hφ).sub measurable_const).pow_const 2
        |>.indicator (hmeas m).compl).aestronglyMeasurable)
      hsq (fun m ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · if hx : x ∈ (Sseq m)ᶜ then
        rw [indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      else rw [indicator_of_notMem hx, norm_zero]; exact sq_nonneg _
    · obtain ⟨N, hN⟩ := mem_iUnion.mp (hunion ▸ mem_univ x)
      exact tendsto_atTop_of_eventually_const (i₀ := N) fun m hm ↦
        indicator_of_notMem (notMem_compl_iff.mpr (hmono hm hN)) _
  have hε_tendsto : Tendsto ε atTop (𝓝 0) := by
    have h0 : Tendsto (fun m ↦ -(1 / 2 : ℝ) * r m) atTop (𝓝 0) := by
      simpa only [mul_zero] using hr_tendsto.const_mul (-(1 / 2 : ℝ))
    have hexp0 : Tendsto (fun m ↦ Real.exp (-(1 / 2) * r m)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h0
    simpa only [ε, mul_one, sub_self] using
      (tendsto_const_nhds (x := (2 : ℝ))).sub (hexp0.const_mul 2)
  intro δ hδ
  have hm_bound (m : ℕ) : 1 ≤ (1 + δ) * (∫ η, Φ η ∂P) + (1 + δ⁻¹) * ε m := by
    obtain ⟨hd_int, hd_le⟩ := hZX_le m
    have hpt (η : PointPattern S) : g m η ≤ (1 + δ) * Φ η + (1 + δ⁻¹) * (Z η - X m η) ^ 2 := by
      have hX2 : X m η ^ 2 = g m η := Real.sq_sqrt (finiteLRReal_nonneg _ _ _)
      have hZ2 : Z η ^ 2 = Φ η := Real.sq_sqrt (sigmaFiniteLRReal_nonneg Sseq φ μ η)
      rw [← hX2, ← hZ2]; exact sq_le_one_add_mul_sq hδ
    have hmono_int := integral_mono (hg_int_one m).1
      ((hΦ_int.const_mul (1 + δ)).add (hd_int.const_mul (1 + δ⁻¹))) hpt
    rw [(hg_int_one m).2, integral_add' (hΦ_int.const_mul _) (hd_int.const_mul _),
      integral_const_mul, integral_const_mul] at hmono_int
    exact hmono_int.trans (add_le_add_right (mul_le_mul_of_nonneg_left hd_le (by positivity)) _)
  exact ge_of_tendsto'
    (by simpa using tendsto_const_nhds.add (hε_tendsto.const_mul (1 + δ⁻¹))) hm_bound

private lemma tendsto_expNeg_trunc_exhausting {Sseq : ℕ → Set S}
    (hmeas : ∀ n, MeasurableSet (Sseq n)) (hmono : Monotone Sseq)
    (hunion : ⋃ n, Sseq n = Set.univ) {u : S → ℝ≥0∞} (hu : Measurable u) :
    (∀ η : PointPattern S,
      Tendsto (fun n ↦ (ENNReal.expNeg (∫⁻ x, u x ∂(truncPointPattern (Sseq n) η).1) : ℝ))
        atTop (𝓝 (ENNReal.expNeg (∫⁻ x, u x ∂η.1) : ℝ))) ∧
    ∀ Λ : Measure S, [SigmaFinite Λ] →
      Tendsto (fun n ↦ ∫⁻ η,
          ENNReal.ofReal (ENNReal.expNeg (∫⁻ x, u x ∂(truncPointPattern (Sseq n) η).1) : ℝ)
          ∂poissonPPLaw Λ) atTop
        (𝓝 ((poissonPPLaw Λ).laplaceFunctional Subtype.val u)) := by
  have hpt (η : PointPattern S) :
      Tendsto (fun n ↦ (ENNReal.expNeg (∫⁻ x, u x ∂(truncPointPattern (Sseq n) η).1) : ℝ))
        atTop (𝓝 (ENNReal.expNeg (∫⁻ x, u x ∂η.1) : ℝ)) := by
    have hlint_eq (n : ℕ) :
        ∫⁻ x, u x ∂(truncPointPattern (Sseq n) η).1 = ∫⁻ x, (Sseq n).indicator u x ∂η.1 := by
      rw [coe_truncPointPattern, lintegral_indicator (hmeas n)]
    have hu_mono : Monotone fun n x ↦ (Sseq n).indicator u x := fun m n hmn x ↦ by
      if hxm : x ∈ Sseq m then simp [hxm, hmono hmn hxm] else simp [hxm]
    have hu_sup (x : S) : (⨆ n, (Sseq n).indicator u x) = u x := by
      refine le_antisymm (iSup_le fun n ↦ by by_cases hx : x ∈ Sseq n <;> simp [hx]) ?_
      obtain ⟨N, hN⟩ := mem_iUnion.mp (hunion ▸ mem_univ x)
      exact le_iSup_of_le N (by simp [hN])
    have hlint_sup : (⨆ n, ∫⁻ x, u x ∂(truncPointPattern (Sseq n) η).1) = ∫⁻ x, u x ∂η.1 := by
      simp_rw [hlint_eq]; rw [← lintegral_iSup (fun n ↦ hu.indicator (hmeas n)) hu_mono]
      exact lintegral_congr hu_sup
    have hlint_tend : Tendsto (fun n ↦ ∫⁻ x, u x ∂(truncPointPattern (Sseq n) η).1) atTop
        (𝓝 (∫⁻ x, u x ∂η.1)) := by
      rw [← hlint_sup]; exact tendsto_atTop_iSup fun m n hmn ↦ by
        rw [hlint_eq m, hlint_eq n]; exact lintegral_mono fun x ↦ hu_mono hmn x
    exact (NNReal.continuous_coe.tendsto _).comp
      ((ENNReal.continuous_expNeg.tendsto _).comp hlint_tend)
  refine ⟨hpt, fun Λ _ ↦ ?_⟩
  rw [Measure.laplaceFunctional_def]; simp_rw [← ENNReal.ofReal_coe_nnreal (p := ENNReal.expNeg _)]
  refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ (1 : ℝ≥0∞))
    (fun n ↦ (NNReal.continuous_coe.measurable.comp (ENNReal.continuous_expNeg.measurable.comp
      ((Measure.measurable_lintegral hu).comp
        (measurable_subtype_coe.comp (measurable_truncPointPattern (hmeas n)))))).ennreal_ofReal)
    (fun n ↦ Eventually.of_forall fun η ↦ ?_) (by simp)
    (Eventually.of_forall fun η ↦ (ENNReal.continuous_ofReal.tendsto _).comp (hpt η))
  dsimp only; rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_le_one_iff]; exact ENNReal.expNeg_le_one _

/-- For sigma-finite intensity measures `la` and `μ` where `la` has nonnegative measurable density
`φ` with respect to `μ`, `ehellingerDist la μ < ∞`, and `Sseq : ℕ → Set S` is a monotone exhausting
sequence of measurable sets of finite `μ`-measure, `poissonPPLaw la` equals
`(poissonPPLaw μ).withDensity (poissonSigmaFiniteLikelihoodRatio Sseq φ μ)`. -/
theorem poissonPPLaw_eq_withDensity_of_ehellingerDist_lt_top {la μ : Measure S}
    [SigmaFinite la] [SigmaFinite μ] {Sseq : ℕ → Set S}
    (hmeas : ∀ n, MeasurableSet (Sseq n)) (hmono : Monotone Sseq)
    (hunion : ⋃ n, Sseq n = Set.univ) (hfin : ∀ n, μ (Sseq n) < ∞)
    {φ : S → ℝ} (hφ : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hla : la = μ.withDensity (fun x ↦ ENNReal.ofReal (φ x)))
    (hH : ehellingerDist la μ < ∞) :
    poissonPPLaw la =
      (poissonPPLaw μ).withDensity (poissonSigmaFiniteLikelihoodRatio Sseq φ μ) := by
  have hsq := integrable_sq_sqrt_sub_one_of_ehellingerDist_lt_top hφ hφ0 hla hH
  let Q := (poissonPPLaw μ).withDensity (poissonSigmaFiniteLikelihoodRatio Sseq φ μ)
  symm; apply eq_poissonPPLaw_of_isPoissonRandomMeasure
  refine TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_subtype_coe ?_
  intro u hu; rw [← laplaceFunctional_poissonPPLaw la hu]
  obtain ⟨hLseq_pt, hlap_la_all⟩ := tendsto_expNeg_trunc_exhausting hmeas hmono hunion hu
  have hlap_la := hlap_la_all la
  let Ω : Set (PointPattern S) := poissonDensityOmega1 φ ∩ poissonDensityOmega2 Sseq φ μ
  have hΩ : MeasurableSet Ω :=
    (measurableSet_poissonDensityOmega1 hφ).inter (measurableSet_poissonDensityOmega2 hmeas hφ μ)
  have hae_Ω : ∀ᵐ η ∂poissonPPLaw μ, η ∈ Ω :=
    (ae_mem_poissonDensityOmega1_poissonPPLaw μ hφ hφ0 hsq).and
      (ae_mem_poissonDensityOmega2_poissonPPLaw μ hmeas hmono hfin hφ hsq)
  let Lseq : ℕ → PointPattern S → ℝ :=
    fun n η ↦ (ENNReal.expNeg (∫⁻ x, u x ∂(truncPointPattern (Sseq n) η).1) : ℝ)
  let Llim : PointPattern S → ℝ := fun η ↦ (ENNReal.expNeg (∫⁻ x, u x ∂η.1) : ℝ)
  have hLseq_meas (n : ℕ) : Measurable (Lseq n) :=
    NNReal.continuous_coe.measurable.comp (ENNReal.continuous_expNeg.measurable.comp
      ((Measure.measurable_lintegral hu).comp
        (measurable_subtype_coe.comp (measurable_truncPointPattern (hmeas n)))))
  let gseq_raw := fun n η ↦ finiteLRReal φ (μ.restrict (Sseq n)) (truncPointPattern (Sseq n) η)
  let gseq : ℕ → PointPattern S → ℝ := fun n ↦ Ω.indicator (gseq_raw n)
  let glim : PointPattern S → ℝ := Ω.indicator (sigmaFiniteLRReal Sseq φ μ)
  let fseq : ℕ → PointPattern S → ℝ := fun n ↦ Ω.indicator (fun η ↦ Lseq n η * gseq_raw n η)
  let flim : PointPattern S → ℝ := Ω.indicator (fun η ↦ Llim η * sigmaFiniteLRReal Sseq φ μ η)
  have hgseq_meas (n : ℕ) : Measurable (gseq n) :=
    ((measurable_finiteLRReal hφ _).comp (measurable_truncPointPattern (hmeas n))).indicator hΩ
  have hfseq_meas (n : ℕ) : Measurable (fseq n) :=
    ((hLseq_meas n).mul
      ((measurable_finiteLRReal hφ _).comp (measurable_truncPointPattern (hmeas n)))).indicator hΩ
  have hgseq_pt (η : PointPattern S) : Tendsto (fun n ↦ gseq n η) atTop (𝓝 (glim η)) := by
    by_cases hη : η ∈ Ω
    · simp only [gseq, glim, indicator_of_mem hη]
      exact tendsto_finiteLRReal_trunc_on_omega hmeas hmono hunion hfin hφ hφ0 hla hsq hη
    · simp [gseq, glim, indicator_of_notMem hη]
  have hfseq_pt (η : PointPattern S) : Tendsto (fun n ↦ fseq n η) atTop (𝓝 (flim η)) := by
    by_cases hη : η ∈ Ω
    · simp only [fseq, flim, indicator_of_mem hη]
      exact (hLseq_pt η).mul
        (tendsto_finiteLRReal_trunc_on_omega hmeas hmono hunion hfin hφ hφ0 hla hsq hη)
    · simp [fseq, flim, indicator_of_notMem hη]
  have hdom (n : ℕ) (η : PointPattern S) : |fseq n η| ≤ gseq n η := by
    by_cases hη : η ∈ Ω
    · simp only [fseq, gseq, indicator_of_mem hη]
      rw [abs_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (finiteLRReal_nonneg _ _ _))]
      exact mul_le_of_le_one_left (finiteLRReal_nonneg _ _ _)
        (by exact_mod_cast ENNReal.expNeg_le_one _)
    · simp [fseq, gseq, indicator_of_notMem hη]
  have hgseq_int_one (n : ℕ) :
      Integrable (gseq n) (poissonPPLaw μ) ∧ ∫ η, gseq n η ∂poissonPPLaw μ = 1 := by
    obtain ⟨hraw_int, hraw_one⟩ := integral_finiteLRReal_trunc_eq_one hφ hφ0 hla hsq (hmeas n)
      (hfin n)
    have hae_eq : gseq n =ᵐ[poissonPPLaw μ] gseq_raw n :=
      hae_Ω.mono fun _ hη ↦ indicator_of_mem hη _
    exact ⟨hraw_int.congr hae_eq.symm, (integral_congr_ae hae_eq).trans hraw_one⟩
  obtain ⟨_, hΦ_one⟩ := integral_sigmaFiniteLRReal_eq_one hmeas hmono hunion hfin hφ hφ0 hla hsq
  have hglim_one : ∫ η, glim η ∂poissonPPLaw μ = 1 :=
    (integral_congr_ae (hae_Ω.mono fun _ hη ↦ indicator_of_mem hη _)).trans hΦ_one
  have hbdd : BddAbove (Set.range fun n ↦ ∫ η, gseq n η ∂poissonPPLaw μ) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; dsimp only; rw [(hgseq_int_one n).2]⟩
  have hg_int_lim :
      Tendsto (fun n ↦ ∫ η, gseq n η ∂poissonPPLaw μ) atTop (𝓝 (∫ η, glim η ∂poissonPPLaw μ)) := by
    simp_rw [(hgseq_int_one _).2, hglim_one]; exact tendsto_const_nhds
  have hf_int_lim := (tendsto_integral_of_dominated_tendsto_bddAbove
    hfseq_meas hgseq_meas hfseq_pt hgseq_pt hdom (fun n ↦ (hgseq_int_one n).1) hbdd hg_int_lim).1
  let F : PointPattern S → ℝ≥0∞ := fun η ↦ (ENNReal.expNeg (∫⁻ x, u x ∂η.1) : ℝ≥0∞)
  have hF : Measurable F := measurable_coe_nnreal_ennreal.comp
    (ENNReal.continuous_expNeg.measurable.comp
      ((Measure.measurable_lintegral hu).comp measurable_subtype_coe))
  have hstep_n (n : ℕ) : ENNReal.ofReal (∫ η, fseq n η ∂poissonPPLaw μ) =
      ∫⁻ η, ENNReal.ofReal (Lseq n η) ∂poissonPPLaw la := by
    have hf_nn (η : PointPattern S) : 0 ≤ fseq n η :=
      indicator_nonneg (fun _ _ ↦ mul_nonneg (NNReal.coe_nonneg _) (finiteLRReal_nonneg _ _ _)) η
    have hf_int : Integrable (fseq n) (poissonPPLaw μ) :=
      (hgseq_int_one n).1.mono' (hfseq_meas n).aestronglyMeasurable
        (Eventually.of_forall fun η ↦ hdom n η)
    rw [ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall hf_nn)]
    have hae_f : (fun η ↦ ENNReal.ofReal (fseq n η)) =ᵐ[poissonPPLaw μ]
        fun η ↦ poissonFiniteLikelihoodRatio φ (μ.restrict (Sseq n))
          (truncPointPattern (Sseq n) η) * F (truncPointPattern (Sseq n) η) := by
      filter_upwards [hae_Ω] with η hη
      simp only [fseq, indicator_of_mem hη, ENNReal.ofReal_mul (NNReal.coe_nonneg _),
        gseq_raw, ofReal_finiteLRReal, Lseq, F, ENNReal.ofReal_coe_nnreal, mul_comm]
    rw [lintegral_congr_ae hae_f]
    let _ : IsFiniteMeasure (la.restrict (Sseq n)) :=
      isFiniteMeasure_restrict_of_sq_sqrt_sub_one hφ hφ0 hla hsq (hmeas n) (hfin n)
    let _ : IsFiniteMeasure (μ.restrict (Sseq n)) := isFiniteMeasure_restrict.mpr (hfin n).ne
    have hwd_n : la.restrict (Sseq n) =
        (μ.restrict (Sseq n)).withDensity (fun x ↦ ENNReal.ofReal (φ x)) := by
      rw [hla, restrict_withDensity (hmeas n)]
    have hm_mul : Measurable fun η ↦
        poissonFiniteLikelihoodRatio φ (μ.restrict (Sseq n)) η * F η :=
      (measurable_poissonFiniteLikelihoodRatio hφ _).mul hF
    rw [← lintegral_map hm_mul (measurable_truncPointPattern (hmeas n)),
      map_truncPointPattern_poissonPPLaw μ (hmeas n)]
    have hwd_int := lintegral_withDensity_eq_lintegral_mul (poissonPPLaw (μ.restrict (Sseq n)))
      (measurable_poissonFiniteLikelihoodRatio hφ (μ.restrict (Sseq n))) hF
    change _ = ∫⁻ η, poissonFiniteLikelihoodRatio φ (μ.restrict (Sseq n)) η * F η
      ∂poissonPPLaw (μ.restrict (Sseq n)) at hwd_int
    rw [← hwd_int, ← poissonPPLaw_eq_withDensity_of_isFiniteMeasure hφ hφ0 hwd_n,
      ← map_truncPointPattern_poissonPPLaw la (hmeas n),
      lintegral_map hF (measurable_truncPointPattern (hmeas n))]
    exact lintegral_congr fun _ ↦ ENNReal.ofReal_coe_nnreal.symm
  have hQ_lap : ENNReal.ofReal (∫ η, flim η ∂poissonPPLaw μ) =
      Q.laplaceFunctional Subtype.val u := by
    obtain ⟨hflim_int, _, _⟩ := integral_abs_le_sSup_of_dominated_tendsto_bddAbove
      hfseq_meas hgseq_meas hfseq_pt hgseq_pt hdom (fun n ↦ (hgseq_int_one n).1) hbdd
    have hflim_nn (η : PointPattern S) : 0 ≤ flim η := indicator_nonneg
      (fun _ _ ↦ mul_nonneg (NNReal.coe_nonneg _) (sigmaFiniteLRReal_nonneg _ _ _ _)) η
    rw [ofReal_integral_eq_lintegral_ofReal hflim_int (Eventually.of_forall hflim_nn),
      Measure.laplaceFunctional_def]
    have hwd_Q := lintegral_withDensity_eq_lintegral_mul (poissonPPLaw μ)
      (measurable_poissonSigmaFiniteLikelihoodRatio hmeas hφ μ) hF
    dsimp only [Q]; change ∫⁻ η, ENNReal.ofReal (flim η) ∂poissonPPLaw μ = ∫⁻ η, F η ∂_
    rw [hwd_Q]; refine lintegral_congr_ae (hae_Ω.mono fun η hη ↦ ?_)
    simp only [flim, indicator_of_mem hη, ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      ofReal_sigmaFiniteLRReal, Pi.mul_apply, mul_comm, Llim, F, ENNReal.ofReal_coe_nnreal]
  have hlim_ofReal : Tendsto (fun n ↦ ENNReal.ofReal (∫ η, fseq n η ∂poissonPPLaw μ)) atTop
      (𝓝 (ENNReal.ofReal (∫ η, flim η ∂poissonPPLaw μ))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp hf_int_lim
  simp_rw [hstep_n, hQ_lap] at hlim_ofReal; exact tendsto_nhds_unique hlim_ofReal hlap_la

/-- If `la` and `μ` are sigma-finite intensity measures on `S` with `la ≪ μ` and
`ehellingerDist la μ < ∞`, then `poissonPPLaw la ≪ poissonPPLaw μ`. -/
theorem poissonPPLaw_absolutelyContinuous_of_ehellingerDist_lt_top {la μ : Measure S}
    [SigmaFinite la] [SigmaFinite μ] (hla : la ≪ μ)
    (hH : ehellingerDist la μ < ∞) :
    poissonPPLaw la ≪ poissonPPLaw μ := by
  rw [poissonPPLaw_eq_withDensity_of_ehellingerDist_lt_top
    (measurableSet_spanningSets μ) (monotone_spanningSets μ) (iUnion_spanningSets μ)
    (measure_spanningSets_lt_top μ) (Measure.measurable_rnDeriv la μ).ennreal_toReal
    (fun _ ↦ ENNReal.toReal_nonneg) (withDensity_ofReal_toReal_rnDeriv hla) hH]
  exact withDensity_absolutelyContinuous _ _

/-- Radon–Nikodym likelihood ratio formula for sigma-finite Poisson point pattern distributions
along a monotone exhausting sequence `Sseq : ℕ → Set S` of measurable sets of finite `μ`-measure
and a nonnegative measurable density `φ` of `la` with respect to `μ` when
`ehellingerDist la μ < ∞`. -/
theorem rnDeriv_poissonPPLaw_of_ehellingerDist_lt_top {la μ : Measure S}
    [SigmaFinite la] [SigmaFinite μ] {Sseq : ℕ → Set S}
    (hmeas : ∀ n, MeasurableSet (Sseq n)) (hmono : Monotone Sseq)
    (hunion : ⋃ n, Sseq n = Set.univ) (hfin : ∀ n, μ (Sseq n) < ∞)
    {φ : S → ℝ} (hφ : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hla : la = μ.withDensity (fun x ↦ ENNReal.ofReal (φ x)))
    (hH : ehellingerDist la μ < ∞) :
    (poissonPPLaw la).rnDeriv (poissonPPLaw μ) =ᵐ[poissonPPLaw μ]
      poissonSigmaFiniteLikelihoodRatio Sseq φ μ :=
  rnDeriv_of_eq_withDensity (measurable_poissonSigmaFiniteLikelihoodRatio hmeas hφ μ)
    (poissonPPLaw_eq_withDensity_of_ehellingerDist_lt_top hmeas hmono hunion hfin hφ hφ0 hla hH)

/-- Radon–Nikodym likelihood ratio formula for sigma-finite Poisson point pattern distributions
along a monotone exhausting sequence `Sseq : ℕ → Set S` of measurable sets of finite `μ`-measure,
expressed directly via the canonical density `(la.rnDeriv μ x).toReal`. -/
theorem rnDeriv_poissonPPLaw_of_ehellingerDist_lt_top_rnDeriv {la μ : Measure S}
    [SigmaFinite la] [SigmaFinite μ] {Sseq : ℕ → Set S}
    (hmeas : ∀ n, MeasurableSet (Sseq n)) (hmono : Monotone Sseq)
    (hunion : ⋃ n, Sseq n = Set.univ) (hfin : ∀ n, μ (Sseq n) < ∞)
    (hla : la ≪ μ) (hH : ehellingerDist la μ < ∞) :
    (poissonPPLaw la).rnDeriv (poissonPPLaw μ) =ᵐ[poissonPPLaw μ]
      poissonSigmaFiniteLikelihoodRatio Sseq (fun x ↦ (la.rnDeriv μ x).toReal) μ :=
  rnDeriv_poissonPPLaw_of_ehellingerDist_lt_top hmeas hmono hunion hfin
    (Measure.measurable_rnDeriv la μ).ennreal_toReal (fun _ ↦ ENNReal.toReal_nonneg)
    (withDensity_ofReal_toReal_rnDeriv hla) hH

/-- Canonical parameter-free Radon–Nikodym likelihood ratio formula for sigma-finite Poisson point
pattern distributions when `la ≪ μ` and `ehellingerDist la μ < ∞`, evaluated along
`spanningSets μ` and `(la.rnDeriv μ x).toReal`. -/
theorem rnDeriv_poissonPPLaw_spanningSets_of_ehellingerDist_lt_top {la μ : Measure S}
    [SigmaFinite la] [SigmaFinite μ] (hla : la ≪ μ)
    (hH : ehellingerDist la μ < ∞) :
    (poissonPPLaw la).rnDeriv (poissonPPLaw μ) =ᵐ[poissonPPLaw μ]
      poissonSigmaFiniteLikelihoodRatio (spanningSets μ) (fun x ↦ (la.rnDeriv μ x).toReal) μ :=
  rnDeriv_poissonPPLaw_of_ehellingerDist_lt_top_rnDeriv
    (measurableSet_spanningSets μ) (monotone_spanningSets μ) (iUnion_spanningSets μ)
    (measure_spanningSets_lt_top μ) hla hH

/-- Under mutually absolutely continuous sigma-finite intensity measures `la` and `μ` with
`ehellingerDist la μ < ∞`, the indicator `poissonNoZeroSet` may be omitted from the Radon–Nikodym
derivative of `poissonPPLaw la` with respect to `poissonPPLaw μ`. -/
theorem rnDeriv_poissonPPLaw_of_mutuallyAC_of_ehellingerDist_lt_top {la μ : Measure S}
    [SigmaFinite la] [SigmaFinite μ] {Sseq : ℕ → Set S}
    (hmeas : ∀ n, MeasurableSet (Sseq n)) (hmono : Monotone Sseq)
    (hunion : ⋃ n, Sseq n = Set.univ) (hfin : ∀ n, μ (Sseq n) < ∞)
    (hla : la ≪ μ) (hμ : μ ≪ la) (hH : ehellingerDist la μ < ∞) :
    (poissonPPLaw la).rnDeriv (poissonPPLaw μ) =ᵐ[poissonPPLaw μ]
      fun η ↦ ENNReal.ofReal
        (Real.exp (poissonLogLikelihood Sseq (fun x ↦ (la.rnDeriv μ x).toReal) μ η)) := by
  have hae_mem : ∀ᵐ η ∂poissonPPLaw μ, η ∈ poissonNoZeroSet (fun x ↦ (la.rnDeriv μ x).toReal) :=
    ae_iff.mpr (poissonPPLaw_compl_poissonNoZeroSet_eq_zero_of_ac
      (Measure.measurable_rnDeriv la μ).ennreal_toReal (withDensity_ofReal_toReal_rnDeriv hla) hμ)
  filter_upwards [rnDeriv_poissonPPLaw_of_ehellingerDist_lt_top_rnDeriv
    hmeas hmono hunion hfin hla hH, hae_mem] with η hrn hmem
  rw [hrn, poissonSigmaFiniteLikelihoodRatio_def, indicator_of_mem hmem]

/-- Canonical parameter-free version of
`rnDeriv_poissonPPLaw_of_mutuallyAC_of_ehellingerDist_lt_top` along `spanningSets μ`. -/
theorem rnDeriv_poissonPPLaw_spanningSets_of_mutuallyAC_of_ehellingerDist_lt_top
    {la μ : Measure S} [SigmaFinite la] [SigmaFinite μ] (hla : la ≪ μ) (hμ : μ ≪ la)
    (hH : ehellingerDist la μ < ∞) :
    (poissonPPLaw la).rnDeriv (poissonPPLaw μ) =ᵐ[poissonPPLaw μ]
      fun η ↦ ENNReal.ofReal
        (Real.exp (poissonLogLikelihood (spanningSets μ)
          (fun x ↦ (la.rnDeriv μ x).toReal) μ η)) :=
  rnDeriv_poissonPPLaw_of_mutuallyAC_of_ehellingerDist_lt_top
    (measurableSet_spanningSets μ) (monotone_spanningSets μ) (iUnion_spanningSets μ)
    (measure_spanningSets_lt_top μ) hla hμ hH

end SigmaFiniteLikelihoodRatio

/-! ### 5. Intended-domain infinite-intensity witness on $(\mathbb{R}, \mathrm{Leb})$ -/

section Witness

/-- Non-degenerate infinite-intensity witness on $(\mathbb{R}, \mathrm{Leb})$: taking
$\mu = \mathrm{Leb}$ and $\lambda = (1 + e^{-x^2}) \, \mathrm{Leb}$ yields two distinct mutually
absolutely continuous $\sigma$-finite measures of infinite total mass with
$0 < H(\lambda, \mu) < \infty$, $P_\lambda \ll P_\mu$, $P_\mu \ll P_\lambda$,
$P_\lambda \ne P_\mu$, and an explicit Radon–Nikodym likelihood ratio along
$S_n = [-n, n]$. -/
theorem exists_rnDeriv_poissonPPLaw_volume_real :
    ∃ (la μ : Measure ℝ) (hSla : SigmaFinite la) (hSμ : SigmaFinite μ)
      (Sseq : ℕ → Set ℝ) (φ : ℝ → ℝ),
      la Set.univ = ∞ ∧ μ Set.univ = ∞ ∧ la ≪ μ ∧ μ ≪ la ∧
        0 < ehellingerDist la μ ∧ ehellingerDist la μ < ∞ ∧
        @poissonPPLaw ℝ _ la hSla ≪ @poissonPPLaw ℝ _ μ hSμ ∧
        @poissonPPLaw ℝ _ μ hSμ ≪ @poissonPPLaw ℝ _ la hSla ∧
        @poissonPPLaw ℝ _ la hSla ≠ @poissonPPLaw ℝ _ μ hSμ ∧
        (@poissonPPLaw ℝ _ la hSla).rnDeriv (@poissonPPLaw ℝ _ μ hSμ) =ᵐ[@poissonPPLaw ℝ _ μ hSμ]
          poissonSigmaFiniteLikelihoodRatio Sseq φ μ := by
  let μ : Measure ℝ := volume
  let φ : ℝ → ℝ := fun x ↦ 1 + Real.exp (-(x ^ 2))
  let φ_nn : ℝ → ℝ≥0 := fun x ↦ ⟨φ x, by dsimp [φ]; positivity⟩
  have hφ : Measurable φ :=
    (continuous_const.add (Real.continuous_exp.comp (continuous_pow 2).neg)).measurable
  have hφ0 (x : ℝ) : 0 ≤ φ x := by dsimp [φ]; positivity
  let la : Measure ℝ := μ.withDensity (fun x ↦ ENNReal.ofReal (φ x))
  have hla_nn : la = μ.withDensity (fun x ↦ (φ_nn x : ℝ≥0∞)) :=
    withDensity_congr_ae (Eventually.of_forall fun x ↦ ENNReal.ofReal_eq_coe_nnreal (hφ0 x))
  let hSμ : SigmaFinite μ := inferInstance
  let hSla : SigmaFinite la := hla_nn ▸ inferInstance
  have hμ_top : μ Set.univ = ∞ := by simp [μ]
  have hμ_le_la : μ ≤ la := Measure.le_iff.mpr fun B hB ↦ by
    rw [← setLIntegral_one B, withDensity_apply _ hB]
    exact setLIntegral_mono' hB fun x _ ↦ by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (Real.exp_pos _).le)
  have hla_top : la Set.univ = ∞ := top_le_iff.mp (hμ_top ▸ hμ_le_la Set.univ)
  have hla_ac : la ≪ μ := withDensity_absolutelyContinuous _ _
  have hμ_ac : μ ≪ la := Measure.AbsolutelyContinuous.mk fun B _ hB ↦
    nonpos_iff_eq_zero.mp ((hμ_le_la B).trans_eq hB)
  have hgauss_lt_top : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(x ^ 2))) ∂μ < ∞ := by
    rw [show (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-(x ^ 2)))) =
        fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-1 * x ^ 2)) from funext fun _ ↦ by ring_nf,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq zero_lt_one)
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_lt_top
  have hSq_lt_top : InformationTheory.ehellingerSq la μ < ∞ := by
    rw [ehellingerSq_eq_lintegral_of_ac hφ.subtype_mk hla_nn]
    exact ENNReal.mul_lt_top (by simp) ((lintegral_mono fun x ↦
      ENNReal.ofReal_le_ofReal (sq_sqrt_one_add_le (Real.exp_pos _).le)).trans_lt hgauss_lt_top)
  have hH_lt_top : ehellingerDist la μ < ∞ := by
    rw [ehellingerDist_def]; exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hSq_lt_top.ne
  have hla_ne_μ : la ≠ μ := fun heq ↦ by
    have hB : la (Icc (0 : ℝ) 1) = μ (Icc (0 : ℝ) 1) := by rw [heq]
    have hlaB : la (Icc (0 : ℝ) 1) =
        μ (Icc (0 : ℝ) 1) + ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.exp (-(x ^ 2))) ∂μ := by
      rw [withDensity_apply _ measurableSet_Icc, ← setLIntegral_one (Icc (0 : ℝ) 1),
        ← lintegral_add_left measurable_const]
      refine setLIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
      dsimp only [φ]; rw [ENNReal.ofReal_add zero_le_one (Real.exp_pos _).le, ENNReal.ofReal_one]
    rw [hlaB] at hB
    have h0_int : ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.exp (-(x ^ 2))) ∂μ = 0 :=
      (ENNReal.add_right_inj (by simp [μ] : μ (Icc (0 : ℝ) 1) ≠ ∞)).mp (hB.trans (add_zero _).symm)
    have hlow : ENNReal.ofReal (Real.exp (-1)) * μ (Icc (0 : ℝ) 1) ≤
        ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.exp (-(x ^ 2))) ∂μ := by
      rw [← setLIntegral_const]
      exact setLIntegral_mono' measurableSet_Icc fun x ⟨hx0, hx1⟩ ↦
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (by linarith [sq x, mul_le_mul hx1 hx1 hx0 zero_le_one]))
    exact ((ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      (by simp [μ] : (0 : ℝ≥0∞) < μ (Icc (0 : ℝ) 1)).ne').trans_le hlow).ne' h0_int
  have hH_pos : 0 < ehellingerDist la μ :=
    pos_iff_ne_zero.mpr (mt ehellingerDist_eq_zero_iff.mp hla_ne_μ)
  have hP_ne : poissonPPLaw la ≠ poissonPPLaw μ := fun hPeq ↦ hla_ne_μ <| by
    have h1 := (isPoissonRandomMeasure_poissonPPLaw la).bind_eq
    rw [hPeq, (isPoissonRandomMeasure_poissonPPLaw μ).bind_eq] at h1; exact h1.symm
  let Sseq : ℕ → Set ℝ := fun n ↦ Icc (-(n : ℝ)) (n : ℝ)
  have hS_meas (n : ℕ) : MeasurableSet (Sseq n) := measurableSet_Icc
  have hS_mono : Monotone Sseq := fun m n hmn x hx ↦
    ⟨by linarith [hx.1, (Nat.cast_le (α := ℝ)).mpr hmn],
      by linarith [hx.2, (Nat.cast_le (α := ℝ)).mpr hmn]⟩
  have hS_union : (⋃ n, Sseq n) = Set.univ := by
    ext x; simp only [Sseq, mem_iUnion, mem_Icc, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge |x|; exact ⟨n, neg_le_of_abs_le hn, le_of_abs_le hn⟩
  have hS_fin (n : ℕ) : μ (Sseq n) < ∞ := by simp [μ, Sseq, Real.volume_Icc]
  exact ⟨la, μ, hSla, hSμ, Sseq, φ, hla_top, hμ_top, hla_ac, hμ_ac, hH_pos, hH_lt_top,
    poissonPPLaw_absolutelyContinuous_of_ehellingerDist_lt_top hla_ac hH_lt_top,
    poissonPPLaw_absolutelyContinuous_of_ehellingerDist_lt_top hμ_ac
      (ehellingerDist_comm μ la ▸ hH_lt_top),
    hP_ne, rnDeriv_poissonPPLaw_of_ehellingerDist_lt_top hS_meas hS_mono hS_union hS_fin
      hφ hφ0 rfl hH_lt_top⟩

end Witness


end Papers.arxiv_2404_00294
