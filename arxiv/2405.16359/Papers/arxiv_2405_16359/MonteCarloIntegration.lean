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

public import PaperLib.Probability.Filtering.EnsembleFilter
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Probability.HasLaw

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Monte Carlo Integration, Importance Sampling, and Variance Reduction

Formalization of classical Monte Carlo, importance sampling, optimal proposals, autonormalized
importance sampling, $\chi^2$-divergence, effective sample size, curse of dimension, antithetic
sampling, and control variates.

## Main declarations

* `targetIntegral`, `targetIntegralDensity`, `classicalMCEstimator`, `classicalMC_unbiased`,
  `classicalMC_variance`, `classicalMC_mse`.
* `importanceWeight`, `importanceSamplingEstimator`, `importanceSampling_unbiased`,
  `importanceSampling_variance`, `optimalISProposal`, `optimalISProposal_isPDF`,
  `importanceSampling_optimalProposal_variance_eq`,
  `importanceSampling_optimalProposal_variance_le`.
* `autonormalizedWeight`, `autonormalizedISEstimator`, `autonormalizedIS_mse_le`,
  `autonormalizedIS_bias_le`, `chiSquaredDivergence`,
  `chiSquaredDivergence_eq_weightSecondMoment_sub_one`, `effectiveSampleSize_mem_Icc`,
  `autonormalizedIS_curseOfDimension`.
* `antitheticEstimator`, `evenPart`, `oddPart`, `antitheticSampling_unbiased`,
  `antitheticSampling_variance`, `evenPart_oddPart_covariance_eq_zero`,
  `variance_eq_evenPart_add_oddPart`, `controlVariatesEstimator`, `controlVariates_unbiased`,
  `controlVariates_variance`.

## Source correspondence

Chapter 3 (`\label{chap:MCintegration}`, `booksamp.tex`, `arXiv:2405.16359v1`): `\label{thm2.1}`,
`\label{thm2.2}`, `\label{thm2.3}`, `\label{thm:autonormalized}`, `\label{ssec:importancesampling}`,
and `\label{sec:variancereduction}`.
-/

open MeasureTheory ProbabilityTheory Finset

namespace Papers.arxiv_2405_16359

@[expose] public section

/-! ### Core Definitions -/

section MeasureDefs
variable {E : Type*} [MeasurableSpace E]
/-- Target expectation $\mathcal{I}_\mu[h] = \int h \, d\mu$. -/
noncomputable def targetIntegral (μ : Measure E) (h : E → ℝ) : ℝ := ∫ x, h x ∂μ
@[simp] theorem targetIntegral_def (μ : Measure E) (h : E → ℝ) :
    targetIntegral μ h = ∫ x, h x ∂μ := rfl
/-- Target expectation $\mathcal{I}_f[h] = \int h(x) f(x) \, d\mu(x)$ in density form. -/
noncomputable def targetIntegralDensity (μ : Measure E) (f h : E → ℝ) : ℝ := ∫ x, h x * f x ∂μ
@[simp] theorem targetIntegralDensity_def (μ : Measure E) (f h : E → ℝ) :
    targetIntegralDensity μ f h = ∫ x, h x * f x ∂μ := rfl
/-- Optimal importance sampling proposal $g^*(x) = |h(x)| f(x) / \int |h| f \, d\mu$. -/
noncomputable def optimalISProposal (μ : Measure E) (f h : E → ℝ) (x : E) : ℝ :=
  |h x| * f x / ∫ t, |h t| * f t ∂μ
@[simp] theorem optimalISProposal_apply (μ : Measure E) (f h : E → ℝ) (x : E) :
    optimalISProposal μ f h x = |h x| * f x / ∫ t, |h t| * f t ∂μ := rfl
/-- Pearson $\chi^2$-divergence $\int (f(x) / g(x) - 1)^2 g(x) \, d\mu(x)$. -/
noncomputable def chiSquaredDivergence (μ : Measure E) (f g : E → ℝ) : ℝ :=
  ∫ x, (f x / g x - 1) ^ 2 * g x ∂μ
@[simp] theorem chiSquaredDivergence_def (μ : Measure E) (f g : E → ℝ) :
    chiSquaredDivergence μ f g = ∫ x, (f x / g x - 1) ^ 2 * g x ∂μ := rfl
/-- Control variates estimator
$\mathcal{I}_\mu[\hat{h}] + \frac{1}{N} \sum_{n=1}^N (h(X^{(n)}) - \hat{h}(X^{(n)}))$. -/
noncomputable def controlVariatesEstimator {Ω : Type*} {N : ℕ}
    (μ : Measure E) (X : Fin N → Ω → E) (h hHat : E → ℝ) (ω : Ω) : ℝ :=
  targetIntegral μ hHat + (N : ℝ)⁻¹ * ∑ n : Fin N, (h (X n ω) - hHat (X n ω))
@[simp] theorem controlVariatesEstimator_apply {Ω : Type*} {N : ℕ}
    (μ : Measure E) (X : Fin N → Ω → E) (h hHat : E → ℝ) (ω : Ω) :
    controlVariatesEstimator μ X h hHat ω =
      targetIntegral μ hHat + (N : ℝ)⁻¹ * ∑ n : Fin N, (h (X n ω) - hHat (X n ω)) := rfl
end MeasureDefs

section SampleDefs
variable {Ω E : Type*} {N : ℕ}
/-- Classical Monte Carlo estimator $\frac{1}{N} \sum_{n=1}^N h(X^{(n)})$. -/
noncomputable def classicalMCEstimator (X : Fin N → Ω → E) (h : E → ℝ) (ω : Ω) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin N, h (X n ω)
@[simp] theorem classicalMCEstimator_apply (X : Fin N → Ω → E) (h : E → ℝ) (ω : Ω) :
    classicalMCEstimator X h ω = (N : ℝ)⁻¹ * ∑ n : Fin N, h (X n ω) := rfl
/-- Importance weight $w(x) = f(x) / g(x)$ for target density $f$ and proposal density $g$. -/
noncomputable def importanceWeight (f g : E → ℝ) (x : E) : ℝ := f x / g x
@[simp] theorem importanceWeight_apply (f g : E → ℝ) (x : E) :
    importanceWeight f g x = f x / g x := rfl
/-- Importance sampling estimator $\frac{1}{N} \sum_{n=1}^N w(X^{(n)}) h(X^{(n)})$. -/
noncomputable def importanceSamplingEstimator (X : Fin N → Ω → E) (w h : E → ℝ) (ω : Ω) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin N, w (X n ω) * h (X n ω)
@[simp] theorem importanceSamplingEstimator_apply (X : Fin N → Ω → E) (w h : E → ℝ) (ω : Ω) :
    importanceSamplingEstimator X w h ω = (N : ℝ)⁻¹ * ∑ n : Fin N, w (X n ω) * h (X n ω) := rfl
/-- Normalized importance weight $w^*(X^{(n)}) = \tilde{w}(X^{(n)}) / \sum_l \tilde{w}(X^{(l)})$. -/
noncomputable def autonormalizedWeight (X : Fin N → Ω → E) (wTilde : E → ℝ) (n : Fin N) (ω : Ω) :
    ℝ := wTilde (X n ω) / ∑ l : Fin N, wTilde (X l ω)
@[simp] theorem autonormalizedWeight_apply (X : Fin N → Ω → E) (wTilde : E → ℝ) (n : Fin N)
    (ω : Ω) :
    autonormalizedWeight X wTilde n ω = wTilde (X n ω) / ∑ l : Fin N, wTilde (X l ω) := rfl
/-- Autonormalized importance sampling estimator $\sum_{n=1}^N w^*(X^{(n)}) h(X^{(n)})$. -/
noncomputable def autonormalizedISEstimator (X : Fin N → Ω → E) (wTilde h : E → ℝ) (ω : Ω) : ℝ :=
  ∑ n : Fin N, autonormalizedWeight X wTilde n ω * h (X n ω)
@[simp] theorem autonormalizedISEstimator_apply (X : Fin N → Ω → E) (wTilde h : E → ℝ) (ω : Ω) :
    autonormalizedISEstimator X wTilde h ω =
      ∑ n : Fin N, autonormalizedWeight X wTilde n ω * h (X n ω) := rfl
end SampleDefs

section GroupDefs
variable {Ω E : Type*} [AddCommGroup E] {M : ℕ}
/-- Antithetic estimator $\frac{1}{2M} \sum_{n=1}^M (h(X^{(n)}) + h(2 c - X^{(n)}))$. -/
noncomputable def antitheticEstimator (c : E) (X : Fin M → Ω → E) (h : E → ℝ) (ω : Ω) : ℝ :=
  ((2 * M : ℕ) : ℝ)⁻¹ * ∑ n : Fin M, (h (X n ω) + h (2 • c - X n ω))
@[simp] theorem antitheticEstimator_apply (c : E) (X : Fin M → Ω → E) (h : E → ℝ) (ω : Ω) :
    antitheticEstimator c X h ω =
      ((2 * M : ℕ) : ℝ)⁻¹ * ∑ n : Fin M, (h (X n ω) + h (2 • c - X n ω)) := rfl
/-- Even component $h_e(x) = \frac{1}{2}(h(x) + h(2 c - x))$ about center $c$. -/
noncomputable def evenPart (c : E) (h : E → ℝ) (x : E) : ℝ := (h x + h (2 • c - x)) / 2
@[simp] theorem evenPart_apply (c : E) (h : E → ℝ) (x : E) :
    evenPart c h x = (h x + h (2 • c - x)) / 2 := rfl
/-- Odd component $h_o(x) = \frac{1}{2}(h(x) - h(2 c - x))$ about center $c$. -/
noncomputable def oddPart (c : E) (h : E → ℝ) (x : E) : ℝ := (h x - h (2 • c - x)) / 2
@[simp] theorem oddPart_apply (c : E) (h : E → ℝ) (x : E) :
    oddPart c h x = (h x - h (2 • c - x)) / 2 := rfl
end GroupDefs

/-! ### Private Helpers -/

private lemma mul_div_eq_of_support {a b : ℝ} (h : a ≠ 0 → b ≠ 0) : a / b * b = a := by
  by_cases hb : b = 0
  · simp [by_contra fun hne ↦ h hne hb, hb]
  · exact div_mul_cancel₀ a hb

section PrivateHelpers
variable {E : Type*} [MeasurableSpace E] {μ : Measure E}

private lemma integral_pos_of_pos [IsProbabilityMeasure μ] {f : E → ℝ}
    (hf_pos : ∀ x, 0 < f x) (hf_int : Integrable f μ) : 0 < ∫ x, f x ∂μ := by
  refine lt_of_le_of_ne (integral_nonneg fun x ↦ (hf_pos x).le) fun hzero ↦ ?_
  have hfalse : ∀ᵐ x ∂μ, False := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x ↦ (hf_pos x).le) hf_int).mp hzero.symm]
      with x hx; exact (hf_pos x).ne' hx
  rw [ae_iff] at hfalse
  simp only [not_false_eq_true, Set.ofPred_true, measure_univ, one_ne_zero] at hfalse

private lemma isProbabilityMeasure_withDensity_ofReal {f : E → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_one : ∫ x, f x ∂μ = 1) :
    IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
  have hf_int : Integrable f μ := by
    by_contra hn; rw [integral_undef hn] at hf_one; norm_num at hf_one
  exact ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf_int (Filter.Eventually.of_forall hf_nonneg),
    hf_one, ENNReal.ofReal_one]⟩

private lemma integral_withDensity_ofReal_eq {f h k : E → ℝ} (hf_meas : AEMeasurable f μ)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hpt : ∀ x, f x * h x = k x) :
    ∫ x, h x ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) = ∫ x, k x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hf_meas.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (hf_nonneg x), smul_eq_mul, hpt x])

private lemma integrable_withDensity_ofReal_iff {f h : E → ℝ} (hf_meas : AEMeasurable f μ)
    (hf_nonneg : ∀ x, 0 ≤ f x) :
    Integrable h (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) ↔
      Integrable (fun x ↦ f x * h x) μ := by
  rw [integrable_withDensity_iff_integrable_smul₀' hf_meas.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrable_congr (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (hf_nonneg x), smul_eq_mul])

private lemma sq_integral_abs_le_integral_sq [IsProbabilityMeasure μ] {Y : E → ℝ}
    (hY : MemLp Y 2 μ) : (∫ x, |Y x| ∂μ) ^ 2 ≤ ∫ x, (Y x) ^ 2 ∂μ := by
  have hvar := variance_nonneg |Y| μ
  rw [variance_eq_sub hY.abs] at hvar
  have hsq : ∫ x, (|Y| ^ 2) x ∂μ = ∫ x, (Y x) ^ 2 ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [sq_abs])
  change 0 ≤ (∫ x, (|Y| ^ 2) x ∂μ) - (∫ x, |Y x| ∂μ) ^ 2 at hvar
  linarith [hsq]

private lemma memLp_mul_of_abs_le_one {w h : E → ℝ} (hw_pos : ∀ x, 0 < w x)
    (hw_lp : MemLp w 2 μ) (hh_meas : AEMeasurable h μ) (hh_bd : ∀ x, |h x| ≤ 1) :
    MemLp (fun x ↦ w x * h x) 2 μ :=
  hw_lp.mono' (hw_lp.aestronglyMeasurable.aemeasurable.mul hh_meas).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos x)]
      exact mul_le_of_le_one_right (hw_pos x).le (hh_bd x))

private lemma classicalMCEstimator_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {X : Fin N → Ω → E} {h : E → ℝ} (hLaw : ∀ n, HasLaw (X n) μ P) (hh : MemLp h 2 μ) :
    MemLp (classicalMCEstimator X h) 2 P :=
  (memLp_finsetSum Finset.univ fun n _ ↦ (hLaw n).memLp_fun_comp hh).const_mul (N : ℝ)⁻¹

private lemma abs_integral_mul_le_sqrt_mul_sqrt {u v : E → ℝ} (hu : MemLp u 2 μ)
    (hv : MemLp v 2 μ) :
    |∫ x, u x * v x ∂μ| ≤ Real.sqrt (∫ x, (u x) ^ 2 ∂μ) * Real.sqrt (∫ x, (v x) ^ 2 ∂μ) := by
  have hconj : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h1 : |∫ x, u x * v x ∂μ| ≤ ∫ x, ‖u x‖ * ‖v x‖ ∂μ :=
    abs_integral_le_integral_abs.trans_eq
      (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs, abs_mul]))
  have h2 := integral_mul_norm_le_Lp_mul_Lq hconj (by simpa using hu) (by simpa using hv)
  have hsq : ∀ w : E → ℝ, (∫ x, ‖w x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) =
      Real.sqrt (∫ x, (w x) ^ 2 ∂μ) := fun w ↦ by
    rw [Real.sqrt_eq_rpow, one_div]; congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [Real.norm_eq_abs, Real.rpow_two, sq_abs])
  rw [hsq u, hsq v] at h2; exact h1.trans h2
end PrivateHelpers

/-! ### Classical Monte Carlo -/

section ClassicalMC
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} {μ : Measure E}
  {N : ℕ} {X : Fin N → Ω → E} {h : E → ℝ}

/-- Unbiasedness of classical Monte Carlo integration for $\mu$-integrable $h$. -/
theorem classicalMC_unbiased (hN : 0 < N) (hLaw : ∀ n, HasLaw (X n) μ P) (hh : Integrable h μ) :
    ∫ ω, classicalMCEstimator X h ω ∂P = targetIntegral μ h := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [classicalMCEstimator, targetIntegral]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun n _ ↦ (hLaw n).integrable_fun_comp hh]
  have hterm : ∀ n : Fin N, ∫ ω, h (X n ω) ∂P = ∫ x, h x ∂μ := fun n ↦
    (hLaw n).integral_comp hh.aestronglyMeasurable
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN_ne]

/-- Variance $\mathrm{Var}[\mathcal{I}^{\mathrm{MC}}_\mu[h]] = \mathrm{Var}_\mu[h] / N$ for i.i.d.
samples and $h \in L^2(\mu)$. -/
theorem classicalMC_variance (hN : 0 < N) (hIndep : iIndepFun X P)
    (hLaw : ∀ n, HasLaw (X n) μ P) (hh : MemLp h 2 μ) :
    variance (classicalMCEstimator X h) P = variance h μ / N := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [show classicalMCEstimator X h = fun ω ↦ (N : ℝ)⁻¹ * (∑ n : Fin N, fun ω' ↦ h (X n ω')) ω
      from funext fun ω ↦ by simp [classicalMCEstimator],
    variance_const_mul, IndepFun.variance_sum]
  · have hvar : ∀ n : Fin N, variance (fun ω ↦ h (X n ω)) P = variance h μ := fun n ↦ by
      have hmap := variance_map (μ := P) (Y := X n) (X := h)
        ((hLaw n).map_eq.symm ▸ hh.aestronglyMeasurable.aemeasurable) (hLaw n).aemeasurable
      rw [(hLaw n).map_eq] at hmap; exact hmap.symm
    simp only [hvar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN_ne]
  · exact fun n _ ↦ (hLaw n).memLp_fun_comp hh
  · exact fun i _ j _ hij ↦ (hIndep.indepFun hij).comp₀ (hLaw i).aemeasurable (hLaw j).aemeasurable
      ((hLaw i).map_eq.symm ▸ hh.aestronglyMeasurable.aemeasurable)
      ((hLaw j).map_eq.symm ▸ hh.aestronglyMeasurable.aemeasurable)

/-- Mean squared error of classical Monte Carlo equals $\mathrm{Var}_\mu[h] / N$. -/
theorem classicalMC_mse [IsProbabilityMeasure P] (hN : 0 < N) (hIndep : iIndepFun X P)
    (hLaw : ∀ n, HasLaw (X n) μ P) (hh : MemLp h 2 μ) :
    ∫ ω, (classicalMCEstimator X h ω - targetIntegral μ h) ^ 2 ∂P = variance h μ / N := by
  have hProbμ : IsProbabilityMeasure μ := (hLaw ⟨0, hN⟩).isProbabilityMeasure_iff.mp inferInstance
  rw [← classicalMC_unbiased hN hLaw (hh.integrable one_le_two),
    ← variance_eq_integral (classicalMCEstimator_memLp hLaw hh).aestronglyMeasurable.aemeasurable]
  exact classicalMC_variance hN hIndep hLaw hh
end ClassicalMC

/-! ### Importance Sampling -/

section ImportanceSampling
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} {μ : Measure E}
  {N : ℕ} {X : Fin N → Ω → E} {f g w h : E → ℝ}

/-- Integration against `μ.withDensity (ENNReal.ofReal ∘ f)` equals `targetIntegralDensity`. -/
theorem targetIntegral_withDensity (hf_meas : AEMeasurable f μ) (hf_nonneg : ∀ x, 0 ≤ f x) :
    targetIntegral (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) h =
      targetIntegralDensity μ f h :=
  integral_withDensity_ofReal_eq hf_meas hf_nonneg fun _ ↦ mul_comm _ _

/-- Fundamental importance sampling identity $\mathcal{I}_f[h] = \mathcal{I}_g[w h]$. -/
theorem targetIntegral_eq_targetIntegral_importanceWeight (hf_meas : AEMeasurable f μ)
    (hg_meas : AEMeasurable g μ) (hf_nonneg : ∀ x, 0 ≤ f x) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hsupp : ∀ x, f x ≠ 0 → g x ≠ 0) :
    targetIntegral (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) h =
      targetIntegral (μ.withDensity (fun x ↦ ENNReal.ofReal (g x)))
        (fun x ↦ importanceWeight f g x * h x) := by
  rw [targetIntegral_withDensity hf_meas hf_nonneg, targetIntegral_withDensity hg_meas hg_nonneg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only [importanceWeight]; rw [mul_right_comm, mul_div_eq_of_support (hsupp x), mul_comm])

/-- Unbiasedness of importance sampling under compatible supports and target integrability. -/
theorem importanceSampling_unbiased (hN : 0 < N) (hf_meas : AEMeasurable f μ)
    (hg_meas : AEMeasurable g μ) (hf_nonneg : ∀ x, 0 ≤ f x) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hsupp : ∀ x, f x ≠ 0 → g x ≠ 0)
    (hLaw : ∀ n, HasLaw (X n) (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) P)
    (hh : Integrable h (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))) :
    ∫ ω, importanceSamplingEstimator X (importanceWeight f g) h ω ∂P =
      targetIntegral (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) h := by
  have hwh_int : Integrable (fun x ↦ importanceWeight f g x * h x)
      (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) := by
    rw [integrable_withDensity_ofReal_iff hg_meas hg_nonneg]
    rw [integrable_withDensity_ofReal_iff hf_meas hf_nonneg] at hh
    exact hh.congr (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [importanceWeight]
      rw [← mul_assoc, mul_comm (g x), mul_div_eq_of_support (hsupp x)])
  change ∫ ω, classicalMCEstimator X (fun x ↦ importanceWeight f g x * h x) ω ∂P = _
  rw [classicalMC_unbiased hN hLaw hwh_int,
    ← targetIntegral_eq_targetIntegral_importanceWeight hf_meas hg_meas hf_nonneg hg_nonneg hsupp]

/-- Variance $\mathrm{Var}[\mathcal{I}^{\mathrm{IS}}[h]] = \mathrm{Var}_{\mu_g}[h w] / N$ for i.i.d.
proposal samples. -/
theorem importanceSampling_variance {μ_g : Measure E} (hN : 0 < N)
    (hIndep : iIndepFun X P) (hLaw : ∀ n, HasLaw (X n) μ_g P)
    (hhw : MemLp (fun x ↦ h x * w x) 2 μ_g) :
    variance (importanceSamplingEstimator X w h) P = variance (fun x ↦ h x * w x) μ_g / N := by
  rw [show importanceSamplingEstimator X w h = classicalMCEstimator X (fun x ↦ h x * w x) from
    funext fun ω ↦ by
      simp only [importanceSamplingEstimator, classicalMCEstimator]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
  exact classicalMC_variance hN hIndep hLaw hhw
end ImportanceSampling

/-! ### Optimal Proposal for Importance Sampling -/

section OptimalProposal
variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {f g h : E → ℝ}

/-- The optimal proposal $g^*(x) = |h(x)| f(x) / \int |h| f \, d\mu$ is a valid PDF when
$f \ge 0$ and $\int |h| f \, d\mu > 0$. -/
theorem optimalISProposal_isPDF (hf_nonneg : ∀ x, 0 ≤ f x) (hpos : 0 < ∫ t, |h t| * f t ∂μ) :
    (∀ x, 0 ≤ optimalISProposal μ f h x) ∧ ∫ x, optimalISProposal μ f h x ∂μ = 1 :=
  ⟨fun x ↦ div_nonneg (mul_nonneg (abs_nonneg _) (hf_nonneg x)) hpos.le,
    by simp only [optimalISProposal, integral_div]; exact div_self hpos.ne'⟩

/-- Variance identity under the optimal proposal $g^*$:
$\mathrm{Var}_{g^*}[h f / g^*] = (\int |h| f \, d\mu)^2 - (\int h f \, d\mu)^2$. -/
theorem importanceSampling_optimalProposal_variance_eq (hf_meas : AEMeasurable f μ)
    (hh_meas : AEMeasurable h μ) (hf_nonneg : ∀ x, 0 ≤ f x) (hpos : 0 < ∫ t, |h t| * f t ∂μ) :
    variance (fun x ↦ h x * (f x / optimalISProposal μ f h x))
        (μ.withDensity (fun x ↦ ENNReal.ofReal (optimalISProposal μ f h x))) =
      (∫ x, |h x| * f x ∂μ) ^ 2 - (∫ x, h x * f x ∂μ) ^ 2 := by
  let Z := ∫ t, |h t| * f t ∂μ; let gStar := optimalISProposal μ f h
  let μStar := μ.withDensity (fun x ↦ ENNReal.ofReal (gStar x))
  have ⟨hgStar_nonneg, hgStar_one⟩ := optimalISProposal_isPDF hf_nonneg hpos
  have hgStar_meas : AEMeasurable gStar μ :=
    ((continuous_abs.measurable.comp_aemeasurable hh_meas).mul hf_meas).div_const Z
  have hProbStar := isProbabilityMeasure_withDensity_ofReal hgStar_nonneg hgStar_one
  let Y : E → ℝ := fun x ↦ h x * (f x / gStar x)
  have hY_meas : AEMeasurable Y μStar :=
    (hh_meas.mul (hf_meas.div hgStar_meas)).mono_ac (withDensity_absolutelyContinuous μ _)
  have hY_val : ∀ x, |h x| * f x ≠ 0 → Y x = h x / |h x| * Z := fun x hhf ↦ by
    have hh0 := left_ne_zero_of_mul hhf; have hf0 := right_ne_zero_of_mul hhf
    change h x * (f x / (|h x| * f x / Z)) = h x / |h x| * Z; field_simp [hh0, hf0, hpos.ne']
  have hY_lp : MemLp Y 2 μStar :=
    MemLp.of_bound hY_meas.aestronglyMeasurable Z (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      by_cases hhf : |h x| * f x = 0
      · rcases mul_eq_zero.mp hhf with hh0 | hf0
        · simpa [Y, abs_eq_zero.mp hh0] using hpos.le
        · simpa [Y, hf0] using hpos.le
      · rw [hY_val x hhf, abs_mul, abs_div, abs_abs, div_self (left_ne_zero_of_mul hhf),
          one_mul, abs_of_pos hpos])
  rw [variance_eq_sub hY_lp]
  have hfirst : ∫ x, (Y x) ^ 2 ∂μStar = Z ^ 2 := by
    rw [integral_withDensity_ofReal_eq (k := fun x ↦ Z ^ 2 * gStar x) hgStar_meas hgStar_nonneg]
    · rw [integral_const_mul, hgStar_one, mul_one]
    · intro x; by_cases hhf : |h x| * f x = 0
      · simp [show gStar x = 0 by simp [gStar, hhf]]
      · rw [hY_val x hhf, mul_pow, div_pow, sq_abs,
          div_self (pow_ne_zero 2 (abs_ne_zero.mp (left_ne_zero_of_mul hhf))), one_mul, mul_comm]
  have hsecond : ∫ x, Y x ∂μStar = ∫ x, h x * f x ∂μ :=
    integral_withDensity_ofReal_eq hgStar_meas hgStar_nonneg fun x ↦ by
      have hsupp : h x * f x ≠ 0 → gStar x ≠ 0 := fun hne ↦ div_ne_zero
        (mul_ne_zero (abs_ne_zero.mpr (left_ne_zero_of_mul hne)) (right_ne_zero_of_mul hne))
        hpos.ne'
      simp only [Y]; rw [← mul_div_assoc, mul_comm (gStar x), mul_div_eq_of_support hsupp]
  exact congrArg₂ (· - ·) hfirst (congrArg (· ^ 2) hsecond)

/-- For nonnegative $h \ge 0$, the optimal importance sampling proposal achieves zero variance. -/
theorem importanceSampling_optimalProposal_variance_eq_zero_of_nonneg (hf_meas : AEMeasurable f μ)
    (hh_meas : AEMeasurable h μ) (hf_nonneg : ∀ x, 0 ≤ f x) (hh_nonneg : ∀ x, 0 ≤ h x)
    (hpos : 0 < ∫ t, |h t| * f t ∂μ) :
    variance (fun x ↦ h x * (f x / optimalISProposal μ f h x))
      (μ.withDensity (fun x ↦ ENNReal.ofReal (optimalISProposal μ f h x))) = 0 := by
  rw [importanceSampling_optimalProposal_variance_eq hf_meas hh_meas hf_nonneg hpos,
    show (fun x ↦ |h x| * f x) = fun x ↦ h x * f x from
      funext fun x ↦ by rw [abs_of_nonneg (hh_nonneg x)], sub_self]

/-- Importance sampling under $g^*$ never has larger variance than classical Monte Carlo. -/
theorem importanceSampling_optimalProposal_variance_le_classicalMC (hf_meas : AEMeasurable f μ)
    (hh_meas : AEMeasurable h μ) (hf_nonneg : ∀ x, 0 ≤ f x) (hf_one : ∫ x, f x ∂μ = 1)
    (hpos : 0 < ∫ t, |h t| * f t ∂μ)
    (hh_lp : MemLp h 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))) :
    variance (fun x ↦ h x * (f x / optimalISProposal μ f h x))
        (μ.withDensity (fun x ↦ ENNReal.ofReal (optimalISProposal μ f h x))) ≤
      variance h (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
  have hProbf := isProbabilityMeasure_withDensity_ofReal hf_nonneg hf_one
  rw [importanceSampling_optimalProposal_variance_eq hf_meas hh_meas hf_nonneg hpos,
    variance_eq_sub hh_lp,
    ← integral_withDensity_ofReal_eq hf_meas hf_nonneg (h := fun x ↦ |h x|) fun _ ↦ mul_comm _ _,
    ← integral_withDensity_ofReal_eq hf_meas hf_nonneg (h := h) fun _ ↦ mul_comm _ _]
  exact sub_le_sub_right (sq_integral_abs_le_integral_sq hh_lp) _

/-- Optimality of $g^*$: for every valid proposal density $g$ with compatible support and finite
importance-weighted second moment, $g^*$ minimizes the importance sampling variance. -/
theorem importanceSampling_optimalProposal_variance_le (hf_meas : AEMeasurable f μ)
    (hg_meas : AEMeasurable g μ) (hh_meas : AEMeasurable h μ) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg_one : ∫ x, g x ∂μ = 1) (hpos : 0 < ∫ t, |h t| * f t ∂μ)
    (hsupp : ∀ x, h x * f x ≠ 0 → 0 < g x)
    (hsq_int : Integrable (fun x ↦ (h x * f x / g x) ^ 2 * g x) μ) :
    variance (fun x ↦ h x * (f x / optimalISProposal μ f h x))
        (μ.withDensity (fun x ↦ ENNReal.ofReal (optimalISProposal μ f h x))) ≤
      variance (fun x ↦ h x * (f x / g x)) (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) := by
  let μg := μ.withDensity (fun x ↦ ENNReal.ofReal (g x))
  have hProbg := isProbabilityMeasure_withDensity_ofReal hg_nonneg hg_one
  let Y : E → ℝ := fun x ↦ h x * (f x / g x)
  have hY_meas : AEMeasurable Y μg :=
    (hh_meas.mul (hf_meas.div hg_meas)).mono_ac (withDensity_absolutelyContinuous μ _)
  have hY_lp : MemLp Y 2 μg := (memLp_two_iff_integrable_sq hY_meas.aestronglyMeasurable).mpr <| by
    rw [integrable_withDensity_ofReal_iff hg_meas hg_nonneg]
    exact hsq_int.congr (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [Y]; rw [mul_div_assoc, mul_comm])
  rw [importanceSampling_optimalProposal_variance_eq hf_meas hh_meas hf_nonneg hpos,
    variance_eq_sub hY_lp]
  have hmean : ∫ x, Y x ∂μg = ∫ x, h x * f x ∂μ :=
    integral_withDensity_ofReal_eq hg_meas hg_nonneg fun x ↦ by
      simp only [Y]; rw [← mul_div_assoc, mul_comm (g x),
        mul_div_eq_of_support fun hne ↦ (hsupp x hne).ne']
  have habs_mean : ∫ x, |Y x| ∂μg = ∫ x, |h x| * f x ∂μ :=
    integral_withDensity_ofReal_eq hg_meas hg_nonneg fun x ↦ by
      have hsupp' : |h x| * f x ≠ 0 → g x ≠ 0 := fun hne ↦ (hsupp x
        (mul_ne_zero (abs_ne_zero.mp (left_ne_zero_of_mul hne)) (right_ne_zero_of_mul hne))).ne'
      simp only [Y, abs_mul, abs_div, abs_of_nonneg (hf_nonneg x), abs_of_nonneg (hg_nonneg x)]
      rw [← mul_div_assoc, mul_comm (g x), mul_div_eq_of_support hsupp']
  have hle := sq_integral_abs_le_integral_sq hY_lp
  rw [habs_mean] at hle; rw [hmean]; exact sub_le_sub_right hle _
end OptimalProposal

/-! ### Autonormalized Importance Sampling -/

section AutonormalizedIS
variable {Ω E : Type*} {N : ℕ} {X : Fin N → Ω → E} {wTilde h : E → ℝ}

/-- Normalized weights sum to $1$ whenever the unnormalized weights have nonzero sum. -/
theorem autonormalizedWeight_sum_eq_one (ω : Ω) (hsum : ∑ l : Fin N, wTilde (X l ω) ≠ 0) :
    ∑ n : Fin N, autonormalizedWeight X wTilde n ω = 1 := by
  simp only [autonormalizedWeight, ← Finset.sum_div]; exact div_self hsum

/-- Ratio representation of the autonormalized importance sampling estimator. -/
theorem autonormalizedISEstimator_eq_div_classicalMC (hN : 0 < N) (ω : Ω) :
    autonormalizedISEstimator X wTilde h ω =
      classicalMCEstimator X (fun x ↦ wTilde x * h x) ω / classicalMCEstimator X wTilde ω := by
  simp only [autonormalizedISEstimator, autonormalizedWeight, classicalMCEstimator,
    div_mul_eq_mul_div, ← Finset.sum_div]
  rw [mul_div_mul_left _ _ (inv_ne_zero (Nat.cast_ne_zero.mpr hN.ne'))]

/-- Representation $\mathcal{I}_f[h] = \mathcal{I}_g[\tilde{w} h] / \mathcal{I}_g[\tilde{w}]$
for an unnormalized target density $\tilde{f} = Z f$ and weight $\tilde{w} = \tilde{f} / g$. -/
theorem targetIntegral_eq_ratio_unnormalized [MeasurableSpace E] {μ : Measure E} {fTilde g : E → ℝ}
    (hf_meas : AEMeasurable fTilde μ) (hg_meas : AEMeasurable g μ)
    (hf_nonneg : ∀ x, 0 ≤ fTilde x) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hZ : 0 < ∫ x, fTilde x ∂μ) (hsupp : ∀ x, fTilde x ≠ 0 → g x ≠ 0) :
    let Z := ∫ x, fTilde x ∂μ
    let μ_f := μ.withDensity (fun x ↦ ENNReal.ofReal (fTilde x / Z))
    let μ_g := μ.withDensity (fun x ↦ ENNReal.ofReal (g x))
    let wTilde := importanceWeight fTilde g
    targetIntegral μ_f h = (∫ x, wTilde x * h x ∂μ_g) / (∫ x, wTilde x ∂μ_g) := by
  intro Z μ_f μ_g wT
  have hpt : ∀ x, g x * wT x = fTilde x := fun x ↦ by
    dsimp only [wT, importanceWeight]; rw [mul_comm, mul_div_eq_of_support (hsupp x)]
  rw [integral_withDensity_ofReal_eq hg_meas hg_nonneg (k := fun x ↦ h x * fTilde x)
      (fun x ↦ by rw [← mul_assoc, hpt x, mul_comm]),
    integral_withDensity_ofReal_eq hg_meas hg_nonneg hpt,
    targetIntegral_withDensity (hf_meas.div_const Z) (fun x ↦ div_nonneg (hf_nonneg x) hZ.le)]
  simp only [targetIntegralDensity, ← mul_div_assoc, integral_div]; rfl

private lemma autonormalizedISEstimator_abs_le_one (X : Fin N → Ω → E) (hN : 0 < N)
    (hw_pos : ∀ x, 0 < wTilde x) (hh_bd : ∀ x, |h x| ≤ 1) (ω : Ω) :
    |autonormalizedISEstimator X wTilde h ω| ≤ 1 := by
  have hsum_pos : 0 < ∑ l : Fin N, wTilde (X l ω) :=
    Finset.sum_pos (fun l _ ↦ hw_pos (X l ω)) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  calc |autonormalizedISEstimator X wTilde h ω|
      ≤ ∑ n : Fin N, |autonormalizedWeight X wTilde n ω * h (X n ω)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ n : Fin N, autonormalizedWeight X wTilde n ω * |h (X n ω)| :=
      Finset.sum_congr rfl fun n _ ↦ by
        simp only [autonormalizedWeight]
        rw [abs_mul, abs_of_nonneg (div_nonneg (hw_pos _).le hsum_pos.le)]
    _ ≤ ∑ n : Fin N, autonormalizedWeight X wTilde n ω * 1 :=
      Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (hh_bd _)
        (div_nonneg (hw_pos _).le hsum_pos.le)
    _ = 1 := by simp only [mul_one]; exact autonormalizedWeight_sum_eq_one ω hsum_pos.ne'

private lemma autonormalizedISEstimator_sub_ratio_eq (hN : 0 < N) (hw_pos : ∀ x, 0 < wTilde x)
    {Zw Zwh : ℝ} (hZw : Zw ≠ 0) (ω : Ω) :
    autonormalizedISEstimator X wTilde h ω - Zwh / Zw =
      (Zw - classicalMCEstimator X wTilde ω) * (autonormalizedISEstimator X wTilde h ω / Zw) -
        (Zwh - classicalMCEstimator X (fun x ↦ wTilde x * h x) ω) / Zw := by
  have hMw_pos : 0 < classicalMCEstimator X wTilde ω := mul_pos
    (inv_pos.mpr (Nat.cast_pos.mpr hN))
    (Finset.sum_pos (fun l _ ↦ hw_pos (X l ω)) ⟨⟨0, hN⟩, Finset.mem_univ _⟩)
  have hmul : classicalMCEstimator X wTilde ω * autonormalizedISEstimator X wTilde h ω =
      classicalMCEstimator X (fun x ↦ wTilde x * h x) ω := by
    rw [autonormalizedISEstimator_eq_div_classicalMC hN, mul_div_cancel₀ _ hMw_pos.ne']
  field_simp [hZw]; linarith

private lemma autonormalizedISEstimator_memLp [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ_g : Measure E} (hN : 0 < N)
    (hLaw : ∀ n, HasLaw (X n) μ_g P) (hw_pos : ∀ x, 0 < wTilde x)
    (hw_meas : AEMeasurable wTilde μ_g) (hh_meas : AEMeasurable h μ_g) (hh_bd : ∀ x, |h x| ≤ 1) :
    MemLp (autonormalizedISEstimator X wTilde h) 2 P := by
  have hcw : ∀ n, AEMeasurable (fun ω ↦ wTilde (X n ω)) P := fun n ↦
    ((hLaw n).map_eq.symm ▸ hw_meas).comp_aemeasurable (hLaw n).aemeasurable
  have hch : ∀ n, AEMeasurable (fun ω ↦ h (X n ω)) P := fun n ↦
    ((hLaw n).map_eq.symm ▸ hh_meas).comp_aemeasurable (hLaw n).aemeasurable
  have hA_meas : AEMeasurable (autonormalizedISEstimator X wTilde h) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun n _ ↦
      ((hcw n).div (Finset.aemeasurable_fun_sum Finset.univ fun l _ ↦ hcw l)).mul (hch n)
  exact MemLp.of_bound hA_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs]; exact autonormalizedISEstimator_abs_le_one X hN hw_pos hh_bd ω)

/-- Mean squared error bound for autonormalized importance sampling on bounded $|h| \le 1$. -/
theorem autonormalizedIS_mse_le [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ_g : Measure E} (hN : 0 < N)
    (hIndep : iIndepFun X P) (hLaw : ∀ n, HasLaw (X n) μ_g P) (hw_pos : ∀ x, 0 < wTilde x)
    (hw_lp : MemLp wTilde 2 μ_g) (hh_meas : AEMeasurable h μ_g) (hh_bd : ∀ x, |h x| ≤ 1) :
    ∫ ω, (autonormalizedISEstimator X wTilde h ω -
        (∫ x, wTilde x * h x ∂μ_g) / (∫ x, wTilde x ∂μ_g)) ^ 2 ∂P ≤
      (4 / (N : ℝ)) * ((∫ x, (wTilde x) ^ 2 ∂μ_g) / (∫ x, wTilde x ∂μ_g) ^ 2) := by
  have hProbg : IsProbabilityMeasure μ_g := (hLaw ⟨0, hN⟩).isProbabilityMeasure_iff.mp inferInstance
  let Zw := targetIntegral μ_g wTilde; let Zwh := targetIntegral μ_g (fun x ↦ wTilde x * h x)
  let A := autonormalizedISEstimator X wTilde h
  let Mw := classicalMCEstimator X wTilde
  let Mwh := classicalMCEstimator X (fun x ↦ wTilde x * h x)
  have hZw_pos : 0 < Zw := integral_pos_of_pos hw_pos (hw_lp.integrable one_le_two)
  have hwh_lp := memLp_mul_of_abs_le_one hw_pos hw_lp hh_meas hh_bd
  have hA_lp : MemLp (fun ω ↦ A ω - Zwh / Zw) 2 P :=
    (autonormalizedISEstimator_memLp hN hLaw hw_pos hw_lp.aestronglyMeasurable.aemeasurable
      hh_meas hh_bd).sub (memLp_const _)
  have hMw_lp : MemLp (fun ω ↦ Mw ω - Zw) 2 P :=
    (classicalMCEstimator_memLp hLaw hw_lp).sub (memLp_const _)
  have hMwh_lp : MemLp (fun ω ↦ Mwh ω - Zwh) 2 P :=
    (classicalMCEstimator_memLp hLaw hwh_lp).sub (memLp_const _)
  have hpt : ∀ ω, (A ω - Zwh / Zw) ^ 2 ≤
      (2 / Zw ^ 2) * ((Mw ω - Zw) ^ 2 + (Mwh ω - Zwh) ^ 2) := fun ω ↦ by
    rw [show A ω - Zwh / Zw = (Zw - Mw ω) * (A ω / Zw) - (Zwh - Mwh ω) / Zw from
      autonormalizedISEstimator_sub_ratio_eq hN hw_pos hZw_pos.ne' ω]
    have hAsq : (A ω) ^ 2 ≤ 1 := by
      nlinarith [autonormalizedISEstimator_abs_le_one X hN hw_pos hh_bd ω,
        abs_nonneg (A ω), sq_abs (A ω)]
    have h1 : ((Zw - Mw ω) * (A ω / Zw) - (Zwh - Mwh ω) / Zw) ^ 2 ≤
        (2 / Zw ^ 2) * ((A ω) ^ 2 * (Mw ω - Zw) ^ 2 + (Mwh ω - Zwh) ^ 2) :=
      (by nlinarith [sq_nonneg ((Zw - Mw ω) * (A ω / Zw) + (Zwh - Mwh ω) / Zw)] :
        ((Zw - Mw ω) * (A ω / Zw) - (Zwh - Mwh ω) / Zw) ^ 2 ≤
          2 * (((Zw - Mw ω) * (A ω / Zw)) ^ 2 + ((Zwh - Mwh ω) / Zw) ^ 2)).trans_eq
            (by field_simp [hZw_pos.ne']; ring)
    exact h1.trans (mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg (Mw ω - Zw)]) (by positivity))
  have hsum_int : Integrable (fun ω ↦ (Mw ω - Zw) ^ 2 + (Mwh ω - Zwh) ^ 2) P :=
    hMw_lp.integrable_sq.add hMwh_lp.integrable_sq
  have h1 := integral_mono hA_lp.integrable_sq (hsum_int.const_mul _) hpt
  rw [integral_const_mul, integral_add hMw_lp.integrable_sq hMwh_lp.integrable_sq,
    classicalMC_mse hN hIndep hLaw hw_lp, classicalMC_mse hN hIndep hLaw hwh_lp] at h1
  have hv1 : variance wTilde μ_g ≤ ∫ x, (wTilde x) ^ 2 ∂μ_g :=
    variance_le_expectation_sq hw_lp.aestronglyMeasurable
  have hv2 : variance (fun x ↦ wTilde x * h x) μ_g ≤ ∫ x, (wTilde x) ^ 2 ∂μ_g :=
    (variance_le_expectation_sq hwh_lp.aestronglyMeasurable).trans
      (integral_mono hwh_lp.integrable_sq hw_lp.integrable_sq fun x ↦ by
        simp only [Pi.pow_apply]
        have hhsq : (h x) ^ 2 ≤ 1 := by nlinarith [hh_bd x, abs_nonneg (h x), sq_abs (h x)]
        nlinarith [mul_pow (wTilde x) (h x) 2, sq_nonneg (wTilde x)])
  have hsum : variance wTilde μ_g / N + variance (fun x ↦ wTilde x * h x) μ_g / N ≤
      (2 * ∫ x, (wTilde x) ^ 2 ∂μ_g) / N := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)
  exact h1.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
    (by dsimp only [Zw, targetIntegral]; ring))

/-- Bias bound for autonormalized importance sampling on bounded $|h| \le 1$. -/
theorem autonormalizedIS_bias_le [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ_g : Measure E} (hN : 0 < N)
    (hIndep : iIndepFun X P) (hLaw : ∀ n, HasLaw (X n) μ_g P) (hw_pos : ∀ x, 0 < wTilde x)
    (hw_lp : MemLp wTilde 2 μ_g) (hh_meas : AEMeasurable h μ_g) (hh_bd : ∀ x, |h x| ≤ 1) :
    |∫ ω, (autonormalizedISEstimator X wTilde h ω -
        (∫ x, wTilde x * h x ∂μ_g) / (∫ x, wTilde x ∂μ_g)) ∂P| ≤
      (2 / (N : ℝ)) * ((∫ x, (wTilde x) ^ 2 ∂μ_g) / (∫ x, wTilde x ∂μ_g) ^ 2) := by
  have hProbg : IsProbabilityMeasure μ_g := (hLaw ⟨0, hN⟩).isProbabilityMeasure_iff.mp inferInstance
  let Zw := targetIntegral μ_g wTilde; let Zwh := targetIntegral μ_g (fun x ↦ wTilde x * h x)
  let A := autonormalizedISEstimator X wTilde h
  let Mw := classicalMCEstimator X wTilde
  let Mwh := classicalMCEstimator X (fun x ↦ wTilde x * h x)
  have hZw_pos : 0 < Zw := integral_pos_of_pos hw_pos (hw_lp.integrable one_le_two)
  have hwh_lp := memLp_mul_of_abs_le_one hw_pos hw_lp hh_meas hh_bd
  have hdiff_lp : MemLp (fun ω ↦ A ω - Zwh / Zw) 2 P :=
    (autonormalizedISEstimator_memLp hN hLaw hw_pos hw_lp.aestronglyMeasurable.aemeasurable
      hh_meas hh_bd).sub (memLp_const _)
  have hMw_int : Integrable Mw P := (classicalMCEstimator_memLp hLaw hw_lp).integrable one_le_two
  have hMwh_int : Integrable Mwh P := (classicalMCEstimator_memLp hLaw hwh_lp).integrable one_le_two
  have hMw_diff_lp : MemLp (fun ω ↦ Zw - Mw ω) 2 P :=
    (memLp_const Zw).sub (classicalMCEstimator_memLp hLaw hw_lp)
  have hMwh_diff_int : Integrable (fun ω ↦ Zwh - Mwh ω) P := (integrable_const Zwh).sub hMwh_int
  have hzero_rem : ∫ ω, Zw⁻¹ * ((Zwh / Zw) * (Zw - Mw ω) - (Zwh - Mwh ω)) ∂P = 0 := by
    rw [integral_const_mul,
      integral_sub ((hMw_diff_lp.integrable one_le_two).const_mul _) hMwh_diff_int,
      integral_const_mul, integral_sub (integrable_const Zw) hMw_int,
      integral_sub (integrable_const Zwh) hMwh_int, integral_const, integral_const,
      probReal_univ, one_smul, one_smul,
      classicalMC_unbiased hN hLaw (hw_lp.integrable one_le_two),
      classicalMC_unbiased hN hLaw (hwh_lp.integrable one_le_two)]
    ring
  have hbias_eq : ∫ ω, (A ω - Zwh / Zw) ∂P = Zw⁻¹ * ∫ ω, (A ω - Zwh / Zw) * (Zw - Mw ω) ∂P := by
    have hpt : (fun ω ↦ A ω - Zwh / Zw) = fun ω ↦ Zw⁻¹ * ((A ω - Zwh / Zw) * (Zw - Mw ω)) +
        Zw⁻¹ * ((Zwh / Zw) * (Zw - Mw ω) - (Zwh - Mwh ω)) := funext fun ω ↦ by
      conv_lhs => rw [show A ω - Zwh / Zw = (Zw - Mw ω) * (A ω / Zw) - (Zwh - Mwh ω) / Zw from
        autonormalizedISEstimator_sub_ratio_eq hN hw_pos hZw_pos.ne' ω]
      ring
    have hint1 : Integrable (fun ω ↦ Zw⁻¹ * ((A ω - Zwh / Zw) * (Zw - Mw ω))) P :=
      (hdiff_lp.integrable_mul hMw_diff_lp).const_mul _
    have hint2 : Integrable (fun ω ↦ Zw⁻¹ * ((Zwh / Zw) * (Zw - Mw ω) - (Zwh - Mwh ω))) P :=
      (((hMw_diff_lp.integrable one_le_two).const_mul _).sub hMwh_diff_int).const_mul _
    rw [hpt, integral_add hint1 hint2, hzero_rem, add_zero, integral_const_mul]
  change |∫ ω, (A ω - Zwh / Zw) ∂P| ≤ (2 / (N : ℝ)) * ((∫ x, (wTilde x) ^ 2 ∂μ_g) / Zw ^ 2)
  rw [hbias_eq, abs_mul, abs_of_pos (inv_pos.mpr hZw_pos)]
  have hmse_w : ∫ ω, (Zw - Mw ω) ^ 2 ∂P ≤ (∫ x, (wTilde x) ^ 2 ∂μ_g) / N := by
    rw [show (fun ω ↦ (Zw - Mw ω) ^ 2) = fun ω ↦ (Mw ω - Zw) ^ 2 from funext fun _ ↦ by ring,
      classicalMC_mse hN hIndep hLaw hw_lp]
    exact div_le_div_of_nonneg_right (variance_le_expectation_sq hw_lp.aestronglyMeasurable)
      (Nat.cast_nonneg N)
  set S := ∫ x, (wTilde x) ^ 2 ∂μ_g
  have hS_nonneg : 0 ≤ S := integral_nonneg fun x ↦ sq_nonneg _
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hprod : Real.sqrt (∫ ω, (A ω - Zwh / Zw) ^ 2 ∂P) * Real.sqrt (∫ ω, (Zw - Mw ω) ^ 2 ∂P) ≤
      (2 * S) / (N * Zw) := by
    calc _ ≤ Real.sqrt ((4 / (N : ℝ)) * (S / Zw ^ 2)) * Real.sqrt (S / N) :=
          mul_le_mul (Real.sqrt_le_sqrt
              (autonormalizedIS_mse_le hN hIndep hLaw hw_pos hw_lp hh_meas hh_bd))
            (Real.sqrt_le_sqrt hmse_w) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt (((2 * S) / (N * Zw)) ^ 2) := by
          rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hN_pos.ne', hZw_pos.ne']; ring
      _ = (2 * S) / (N * Zw) := Real.sqrt_sq (by positivity)
  exact (mul_le_mul_of_nonneg_left
    ((abs_integral_mul_le_sqrt_mul_sqrt hdiff_lp hMw_diff_lp).trans hprod)
    (inv_nonneg.mpr hZw_pos.le)).trans_eq (by field_simp [hN_pos.ne', hZw_pos.ne'])
end AutonormalizedIS

/-! ### Chi-Squared Divergence, Effective Sample Size, and Curse of Dimension -/

/-- For nonnegative normalized weights summing to $1$ ($N > 0$), $\mathrm{ESS} \in [1, N]$. -/
theorem effectiveSampleSize_mem_Icc {N : ℕ} (hN : 0 < N) {wStar : Fin N → ℝ}
    (hw_nonneg : ∀ n, 0 ≤ wStar n) (hw_sum : ∑ n : Fin N, wStar n = 1) :
    effectiveSampleSize wStar ∈ Set.Icc (1 : ℝ) N := by
  have hcs : (1 : ℝ) ≤ (N : ℝ) * ∑ n : Fin N, (wStar n) ^ 2 := by
    simpa [hw_sum] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N))) (f := wStar)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsq_pos : 0 < ∑ n : Fin N, (wStar n) ^ 2 := by
    by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonneg_of_nonpos hN_pos.le hle]
  have hsq_le_one : ∑ n : Fin N, (wStar n) ^ 2 ≤ 1 := hw_sum ▸ Finset.sum_le_sum fun n _ ↦ by
    have hle1 : wStar n ≤ 1 :=
      hw_sum ▸ Finset.single_le_sum (fun l _ ↦ hw_nonneg l) (Finset.mem_univ n)
    nlinarith [hw_nonneg n]
  exact ⟨by rw [effectiveSampleSize_apply, one_le_inv₀ hsq_pos]; exact hsq_le_one,
    by rw [effectiveSampleSize_apply, inv_le_comm₀ hsq_pos hN_pos]
       exact (inv_le_iff_one_le_mul₀' hN_pos).mpr hcs⟩

/-- Uniform normalized weights $w^*_n = 1 / N$ attain $\mathrm{ESS} = N$. -/
theorem effectiveSampleSize_uniform {N : ℕ} (hN : 0 < N) :
    effectiveSampleSize (fun _ : Fin N ↦ (N : ℝ)⁻¹) = N := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [effectiveSampleSize_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hN_ne]

/-- A point-mass normalized weight vector attains $\mathrm{ESS} = 1$. -/
theorem effectiveSampleSize_pointMass {N : ℕ} (k : Fin N) :
    effectiveSampleSize (fun n : Fin N ↦ if n = k then (1 : ℝ) else 0) = 1 := by
  classical
  simp [effectiveSampleSize_apply]

/-- Algebraic link $\mathrm{ESS} / N = (\mathcal{I}^{\mathrm{MC}}[\tilde{w}])^2 /
\mathcal{I}^{\mathrm{MC}}[\tilde{w}^2]$. -/
theorem effectiveSampleSize_div_card_eq {Ω E : Type*} {N : ℕ} (hN : 0 < N)
    (X : Fin N → Ω → E) (wTilde : E → ℝ) (ω : Ω) (hsum : ∑ l : Fin N, wTilde (X l ω) ≠ 0) :
    effectiveSampleSize (fun n ↦ autonormalizedWeight X wTilde n ω) / N =
      (classicalMCEstimator X wTilde ω) ^ 2 /
        classicalMCEstimator X (fun x ↦ (wTilde x) ^ 2) ω := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [effectiveSampleSize_apply, autonormalizedWeight, classicalMCEstimator, div_pow,
    ← Finset.sum_div]
  field_simp [hN_ne, hsum]

section Diagnostics
variable {E : Type*} [MeasurableSpace E] {μ : Measure E}

/-- Relation $d_{\chi^2}(f \Vert g) = \zeta - 1$ and $1 \le \zeta$ for $\zeta = \int (f/g)^2 g$. -/
theorem chiSquaredDivergence_eq_weightSecondMoment_sub_one {f g : E → ℝ}
    (hg_nonneg : ∀ x, 0 ≤ g x) (hf_one : ∫ x, f x ∂μ = 1) (hg_one : ∫ x, g x ∂μ = 1)
    (hsupp : ∀ x, f x ≠ 0 → g x ≠ 0) (hsq : Integrable (fun x ↦ (f x / g x) ^ 2 * g x) μ) :
    chiSquaredDivergence μ f g = (∫ x, (f x / g x) ^ 2 * g x ∂μ) - 1 ∧
      1 ≤ ∫ x, (f x / g x) ^ 2 * g x ∂μ := by
  have hf_int : Integrable f μ := by
    by_contra hn; rw [integral_undef hn] at hf_one; norm_num at hf_one
  have hg_int : Integrable g μ := by
    by_contra hn; rw [integral_undef hn] at hg_one; norm_num at hg_one
  have hsub_int : Integrable (fun x ↦ (f x / g x) ^ 2 * g x - 2 * f x) μ :=
    hsq.sub (hf_int.const_mul 2)
  have hpt : (fun x ↦ (f x / g x - 1) ^ 2 * g x) =
      fun x ↦ ((f x / g x) ^ 2 * g x - 2 * f x) + g x := funext fun x ↦ by
    calc (f x / g x - 1) ^ 2 * g x = (f x / g x) ^ 2 * g x - 2 * (f x / g x * g x) + g x := by ring
      _ = ((f x / g x) ^ 2 * g x - 2 * f x) + g x := by rw [mul_div_eq_of_support (hsupp x)]
  have hchi : chiSquaredDivergence μ f g = (∫ x, (f x / g x) ^ 2 * g x ∂μ) - 1 := by
    rw [chiSquaredDivergence, hpt, integral_add hsub_int hg_int,
      integral_sub hsq (hf_int.const_mul 2), integral_const_mul, hf_one, hg_one]; ring
  have hnn : 0 ≤ chiSquaredDivergence μ f g :=
    integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hg_nonneg x)
  exact ⟨hchi, by linarith⟩

/-- Curse of dimension: for $d$-fold product densities, the weight second-moment ratio scales as
$\zeta_d = \zeta^d$. -/
theorem autonormalizedIS_curseOfDimension [SigmaFinite μ] (d : ℕ) (fTilde g : E → ℝ) :
    let fTilde_d : (Fin d → E) → ℝ := fun x ↦ ∏ i, fTilde (x i)
    let g_d : (Fin d → E) → ℝ := fun x ↦ ∏ i, g (x i)
    let w_d : (Fin d → E) → ℝ := importanceWeight fTilde_d g_d
    let w : E → ℝ := importanceWeight fTilde g
    targetIntegralDensity (Measure.pi fun _ : Fin d ↦ μ) g_d (fun x ↦ (w_d x) ^ 2) /
        (targetIntegralDensity (Measure.pi fun _ : Fin d ↦ μ) g_d w_d) ^ 2 =
      (targetIntegralDensity μ g (fun x ↦ (w x) ^ 2) /
        (targetIntegralDensity μ g w) ^ 2) ^ d := by
  intro fTilde_d g_d w_d w
  have hnum_eq : (fun x : Fin d → E ↦ (w_d x) ^ 2 * g_d x) =
      fun x ↦ ∏ i : Fin d, (w (x i)) ^ 2 * g (x i) := funext fun x ↦ by
    dsimp only [w_d, fTilde_d, g_d, w, importanceWeight]
    rw [← Finset.prod_div_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  have hden_eq : (fun x : Fin d → E ↦ w_d x * g_d x) =
      fun x ↦ ∏ i : Fin d, w (x i) * g (x i) := funext fun x ↦ by
    dsimp only [w_d, fTilde_d, g_d, w, importanceWeight]
    rw [← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
  simp only [targetIntegralDensity]
  rw [hnum_eq, hden_eq, integral_fintype_prod_eq_pow (f := fun y ↦ (w y) ^ 2 * g y),
    integral_fintype_prod_eq_pow (f := fun y ↦ w y * g y), Fintype.card_fin, div_pow,
    pow_right_comm]
end Diagnostics

/-! ### Antithetic Sampling -/

private lemma antitheticEstimator_eq_classicalMC_evenPart {Ω E : Type*} [AddCommGroup E] {M : ℕ}
    (c : E) (X : Fin M → Ω → E) (h : E → ℝ) :
    antitheticEstimator c X h = classicalMCEstimator X (evenPart c h) := funext fun ω ↦ by
  simp only [antitheticEstimator, classicalMCEstimator, evenPart, ← Finset.sum_div, Nat.cast_mul,
    Nat.cast_ofNat]; ring

section AntitheticSampling
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [AddCommGroup E] [MeasurableSub E]
  {P : Measure Ω} {μ : Measure E} {M : ℕ} {c : E} {X : Fin M → Ω → E} {h : E → ℝ}

private lemma hasLaw_reflection (hSym : μ.map (fun x ↦ 2 • c - x) = μ) :
    HasLaw (fun x ↦ 2 • c - x) μ μ :=
  ⟨(measurable_const_sub (2 • c)).aemeasurable, hSym⟩

private lemma evenPart_memLp (hSym : μ.map (fun x ↦ 2 • c - x) = μ) (hh : MemLp h 2 μ) :
    MemLp (evenPart c h) 2 μ := by
  rw [show evenPart c h = fun x ↦ (h x + h (2 • c - x)) * (2 : ℝ)⁻¹ from
    funext fun _ ↦ div_eq_mul_inv _ _]
  exact (hh.add ((hasLaw_reflection hSym).memLp_fun_comp hh)).mul_const _

private lemma oddPart_memLp (hSym : μ.map (fun x ↦ 2 • c - x) = μ) (hh : MemLp h 2 μ) :
    MemLp (oddPart c h) 2 μ := by
  rw [show oddPart c h = fun x ↦ (h x - h (2 • c - x)) * (2 : ℝ)⁻¹ from
    funext fun _ ↦ div_eq_mul_inv _ _]
  exact (hh.sub ((hasLaw_reflection hSym).memLp_fun_comp hh)).mul_const _

/-- For a probability distribution symmetric around $c$, $\mathrm{Cov}_\mu(h_e, h_o) = 0$. -/
theorem evenPart_oddPart_covariance_eq_zero [IsProbabilityMeasure μ]
    (hSym : μ.map (fun x ↦ 2 • c - x) = μ) (hh : MemLp h 2 μ) :
    covariance (evenPart c h) (oddPart c h) μ = 0 := by
  have hR := hasLaw_reflection hSym; have hhR := hR.memLp_fun_comp hh
  have hh_int := hh.integrable one_le_two
  have hintR : ∫ x, h (2 • c - x) ∂μ = ∫ x, h x ∂μ := hR.integral_comp hh_int.aestronglyMeasurable
  have ho_zero : ∫ x, oddPart c h x ∂μ = 0 := by
    simp only [oddPart, integral_div]
    rw [integral_sub hh_int (hR.integrable_fun_comp hh_int), hintR]; ring
  rw [covariance_eq_sub (evenPart_memLp hSym hh) (oddPart_memLp hSym hh), ho_zero, mul_zero,
    sub_zero]
  have hsqR : ∫ x, (h (2 • c - x)) ^ 2 ∂μ = ∫ x, (h x) ^ 2 ∂μ :=
    hR.integral_comp (f := fun x ↦ (h x) ^ 2) hh.integrable_sq.aestronglyMeasurable
  change ∫ x, evenPart c h x * oddPart c h x ∂μ = 0
  rw [show (fun x ↦ evenPart c h x * oddPart c h x) =
      fun x ↦ ((h x) ^ 2 - (h (2 • c - x)) ^ 2) / 4 from
      funext fun x ↦ by simp only [evenPart, oddPart]; ring,
    integral_div, integral_sub hh.integrable_sq hhR.integrable_sq, hsqR, sub_self, zero_div]

/-- Orthogonal variance decomposition $\mathrm{Var}_\mu[h] = \mathrm{Var}_\mu[h_e] +
\mathrm{Var}_\mu[h_o]$ for symmetric $\mu$. -/
theorem variance_eq_evenPart_add_oddPart [IsProbabilityMeasure μ]
    (hSym : μ.map (fun x ↦ 2 • c - x) = μ) (hh : MemLp h 2 μ) :
    variance h μ = variance (evenPart c h) μ + variance (oddPart c h) μ := by
  conv_lhs =>
    rw [show h = fun x ↦ evenPart c h x + oddPart c h x from
      funext fun x ↦ by simp only [evenPart, oddPart]; ring]
  rw [variance_fun_add (evenPart_memLp hSym hh) (oddPart_memLp hSym hh),
    evenPart_oddPart_covariance_eq_zero hSym hh]; ring

/-- Unbiasedness of antithetic sampling for symmetric $\mu$ and even sample size $2 M$. -/
theorem antitheticSampling_unbiased (hM : 0 < M) (hSym : μ.map (fun x ↦ 2 • c - x) = μ)
    (hLaw : ∀ n, HasLaw (X n) μ P) (hh : Integrable h μ) :
    ∫ ω, antitheticEstimator c X h ω ∂P = targetIntegral μ h := by
  have hR := hasLaw_reflection hSym
  have he_int : Integrable (evenPart c h) μ := (hh.add (hR.integrable_fun_comp hh)).div_const 2
  have hintR : ∫ x, h (2 • c - x) ∂μ = ∫ x, h x ∂μ := hR.integral_comp hh.aestronglyMeasurable
  rw [antitheticEstimator_eq_classicalMC_evenPart, classicalMC_unbiased hM hLaw he_int]
  simp only [targetIntegral, evenPart, integral_div]
  rw [integral_add hh (hR.integrable_fun_comp hh), hintR]; ring

/-- Antithetic variance in terms of the even part: $\mathrm{Var}[\mathcal{I}^{\mathrm{AS}}[h]] =
\mathrm{Var}_\mu[h_e] / M$. -/
theorem antitheticSampling_variance_eq_evenPart (hM : 0 < M)
    (hSym : μ.map (fun x ↦ 2 • c - x) = μ) (hIndep : iIndepFun X P)
    (hLaw : ∀ n, HasLaw (X n) μ P) (hh : MemLp h 2 μ) :
    variance (antitheticEstimator c X h) P = variance (evenPart c h) μ / M := by
  rw [antitheticEstimator_eq_classicalMC_evenPart]
  exact classicalMC_variance hM hIndep hLaw (evenPart_memLp hSym hh)

/-- Antithetic variance formula: $\mathrm{Var}[\mathcal{I}^{\mathrm{AS}}[h]] =
(\mathrm{Var}_\mu[h] + \mathrm{Cov}_\mu(h, h(2 c - \cdot))) / (2 M)$. -/
theorem antitheticSampling_variance [IsProbabilityMeasure P] (hM : 0 < M)
    (hSym : μ.map (fun x ↦ 2 • c - x) = μ) (hIndep : iIndepFun X P)
    (hLaw : ∀ n, HasLaw (X n) μ P) (hh : MemLp h 2 μ) :
    variance (antitheticEstimator c X h) P =
      variance h μ / ((2 * M : ℕ) : ℝ) +
        covariance h (fun x ↦ h (2 • c - x)) μ / ((2 * M : ℕ) : ℝ) := by
  have hProbμ : IsProbabilityMeasure μ := (hLaw ⟨0, hM⟩).isProbabilityMeasure_iff.mp inferInstance
  have hR := hasLaw_reflection hSym
  have hvarR : variance (fun x ↦ h (2 • c - x)) μ = variance h μ := by
    have hmap := variance_map (μ := μ) (Y := fun x ↦ 2 • c - x) (X := h)
      (hSym.symm ▸ hh.aestronglyMeasurable.aemeasurable) hR.aemeasurable
    rw [hSym] at hmap; exact hmap.symm
  rw [antitheticSampling_variance_eq_evenPart hM hSym hIndep hLaw hh,
    show evenPart c h = fun x ↦ (2 : ℝ)⁻¹ * (h x + h (2 • c - x)) from
      funext fun x ↦ by simp only [evenPart]; ring,
    variance_const_mul, variance_fun_add hh (hR.memLp_fun_comp hh), hvarR, Nat.cast_mul,
    Nat.cast_ofNat]; ring
end AntitheticSampling

/-! ### Control Variates -/

section ControlVariates
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} {μ : Measure E}
  {N : ℕ} {X : Fin N → Ω → E} {h hHat : E → ℝ}

/-- Unbiasedness of control variates estimation for integrable $h, \hat{h}$. -/
theorem controlVariates_unbiased [IsProbabilityMeasure P] (hN : 0 < N)
    (hLaw : ∀ n, HasLaw (X n) μ P) (hh : Integrable h μ) (hhHat : Integrable hHat μ) :
    ∫ ω, controlVariatesEstimator μ X h hHat ω ∂P = targetIntegral μ h := by
  have hsub : Integrable (fun x ↦ h x - hHat x) μ := hh.sub hhHat
  have hdiff_int : Integrable (classicalMCEstimator X (fun x ↦ h x - hHat x)) P :=
    (integrable_finsetSum Finset.univ fun n _ ↦ (hLaw n).integrable_fun_comp hsub).const_mul _
  change ∫ ω, (targetIntegral μ hHat + classicalMCEstimator X (fun x ↦ h x - hHat x) ω) ∂P = _
  rw [integral_add (integrable_const _) hdiff_int, integral_const, probReal_univ, one_smul,
    classicalMC_unbiased hN hLaw hsub]
  simp only [targetIntegral]; rw [integral_sub hh hhHat]; ring

/-- Variance $\mathrm{Var}[\mathcal{I}^{\mathrm{CV}}[h]] = \mathrm{Var}_\mu[h - \hat{h}] / N$ for
control variates estimation. -/
theorem controlVariates_variance [IsProbabilityMeasure P] (hN : 0 < N) (hIndep : iIndepFun X P)
    (hLaw : ∀ n, HasLaw (X n) μ P) (hh : MemLp h 2 μ) (hhHat : MemLp hHat 2 μ) :
    variance (controlVariatesEstimator μ X h hHat) P =
      variance (fun x ↦ h x - hHat x) μ / N := by
  have hsub : MemLp (fun x ↦ h x - hHat x) 2 μ := hh.sub hhHat
  change variance (fun ω ↦ targetIntegral μ hHat +
    classicalMCEstimator X (fun x ↦ h x - hHat x) ω) P = _
  rw [variance_const_add (classicalMCEstimator_memLp hLaw hsub).aestronglyMeasurable]
  exact classicalMC_variance hN hIndep hLaw hsub
end ControlVariates

end

end Papers.arxiv_2405_16359
