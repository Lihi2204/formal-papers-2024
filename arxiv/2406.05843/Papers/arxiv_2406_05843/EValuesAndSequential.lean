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

public import PaperLib.Statistics.Sequential.EProcess
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2406_05843.PValuesAndConfidence

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# E-Variables, Calibration, and Sequential Testing

Formalization of the e-value and sequential testing material in Section 3.1 of Michael Evans,
*The Concept of Statistical Evidence: Historical Roots and Current Developments*
(`Evansarticle.tex`, lines 354–420, `arXiv:2406.05843`), developing
parametric null e-variables and Markov rejection trials, uniform-to-e power calibration, the
location normal e-variable (Example 3), and sequential products of independent e-variables as
test supermartingales and e-processes with optional stopping and Ville's inequality.

## Main declarations

- **Parametric e-variables and rejection trials**: `IsNullEVariable`, `isNullEVariable_def`,
  `isNullEVariable_iff`, `isNullEVariable_id_iff`, `IsNullEVariable.isEVariable`,
  `IsNullEVariable.integrable`, `IsNullEVariable.ae_nonneg`, `IsNullEVariable.integral_le_one`,
  `IsNullEVariable.measure_one_div_le`, `IsNullEVariable.measureReal_one_div_le`.
- **Uniform-to-e calibrator**: `pToECalibrator`, `pToECalibrator_def`, `pToECalibrator_apply`,
  `pToECalibrator_pos`, `pToECalibrator_nonneg`, `measurable_pToECalibrator`,
  `antitoneOn_pToECalibrator`, `integrable_pToECalibrator_uniform`,
  `integral_pToECalibrator_uniform`, `ae_pos_of_hasLaw_uniform`, `integral_pToECalibrator_comp`,
  `isEVariable_pToECalibrator_comp`.
- **Example 3 (location normal e-variable)**: `locationNormalEVar`, `locationNormalEVar_def`,
  `locationNormalEVar_apply`, `locationNormalEVar_pos`, `locationNormalEVar_nonneg`,
  `measurable_locationNormalEVar`, `locationNormalEVar_eq_pValue`,
  `locationNormalEVar_eq_pToECalibrator_pValue`, `isEVariable_locationNormalEVar`,
  `integral_locationNormalEVar_eq_one`, `isNullEVariable_locationNormalEVar`,
  `measureReal_one_div_le_locationNormalEVar`.
- **Sequential product of independent e-variables, optional stopping, and Ville's inequality**:
  `obsPrefixFiltration`, `obsPrefixFiltration_zero`, `obsPrefixFiltration_succ_eq_iSup`,
  `obsPrefixFiltration_eq_iSup`, `obsPrefixFiltration_eq_biSup`, `obsPrefixFiltration_succ`,
  `measurable_of_lt_obsPrefixFiltration`, `indep_comap_obsPrefixFiltration`, `seqProdEVar`,
  `seqProdEVar_def`, `seqProdEVar_zero`, `seqProdEVar_succ`, `seqProdEVar_eq_prod`,
  `seqProdEVar_stronglyAdapted`, `seqProdEVar_integrable`, `seqProdEVar_ae_nonneg`,
  `seqProdEVar_condExp_eq`, `seqProdEVar_condExp_le`, `isTestSupermartingale_seqProdEVar`,
  `isEVariable_seqProdEVar`, `isEProcess_seqProdEVar`,
  `isEVariable_indicator_stoppedValue_seqProdEVar`, `isEVariable_stoppedValue_seqProdEVar`,
  `integral_stoppedValue_seqProdEVar_le`, `seqFirstHit`, `seqFirstHit_def`, `seqFirstHit_eq_sInf`,
  `isStoppingTime_seqFirstHit`, `seqFirstHit_ne_top_iff`,
  `measureReal_exists_one_div_le_seqProdEVar`, `measureReal_exists_le_one_div_le_seqProdEVar`,
  `measureReal_indicator_stoppedValue_one_div_le_seqFirstHit`,
  `measureReal_stoppedValue_one_div_le_seqFirstHit`, `isNullEVariable_seqProdEVar`,
  `isNullEVariable_stoppedValue_seqProdEVar`, `measureReal_exists_one_div_le_seqProdEVar_null`.
- **Sequential location normal batches instantiation**: `iidNormalBatchStream`,
  `iidNormalBatchStream_def`, `isTestSupermartingale_seqProdEVar_locationNormal`,
  `isEProcess_seqProdEVar_locationNormal`, `isEVariable_stoppedValue_seqProdEVar_locationNormal`,
  `isEVariable_stoppedValue_min_seqFirstHit_locationNormal`,
  `measureReal_exists_one_div_le_seqProdEVar_locationNormal`.

## Source correspondence

Corresponds to `Evansarticle.tex`:

- Section 3.1 parametric e-variables and rejection trials (`lines 354–365`):
  `IsNullEVariable`, `IsNullEVariable.measureReal_one_div_le`.
- Example 3 location normal e-variable (`lines 367–372`): `pToECalibrator`,
  `isEVariable_pToECalibrator_comp`, `locationNormalEVar`, `isEVariable_locationNormalEVar`,
  `integral_locationNormalEVar_eq_one`, `isNullEVariable_locationNormalEVar`.
- Sequential products of independent e-variables (`lines 374–399`, shifted from 1-based indexing
  `N_{0, \psi_0} \equiv 1`, `\prod_{i=1}^n N_{i, \psi_0}(x_i)` to 0-based `ℕ` indexing with
  `obsPrefixFiltration` equal to `⊥` at `0` and `⨆ k < n` at `n`):
  `obsPrefixFiltration`, `seqProdEVar`, `seqProdEVar_condExp_eq`, `seqProdEVar_condExp_le`,
  `isTestSupermartingale_seqProdEVar`, `isEVariable_seqProdEVar`, `isEProcess_seqProdEVar`,
  `isEVariable_stoppedValue_seqProdEVar`, `seqFirstHit`,
  `measureReal_exists_one_div_le_seqProdEVar`,
  `measureReal_indicator_stoppedValue_one_div_le_seqFirstHit`,
  `measureReal_stoppedValue_one_div_le_seqFirstHit`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2406_05843

/-! ### 1. Parametric E-Variables and Rejection Trials -/

section ParametricEVariable

variable {Θ Λ X : Type*} [MeasurableSpace X]

/-- A statistic `N : X → ℝ` is a *null e-variable* for the hypothesis `H₀ : Ψ θ = ψ₀` under a
parametric sampling family `P : Θ → Measure X` if `IsEVariable N (P θ)` holds for every parameter
`θ` with `Ψ θ = ψ₀`. -/
def IsNullEVariable (P : Θ → Measure X) (Ψ : Θ → Λ) (ψ₀ : Λ) (N : X → ℝ) : Prop :=
  ∀ θ, Ψ θ = ψ₀ → IsEVariable N (P θ)

/-- Definitional unfolding of `Papers.arxiv_2406_05843.IsNullEVariable`. -/
theorem isNullEVariable_def (P : Θ → Measure X) (Ψ : Θ → Λ) (ψ₀ : Λ) (N : X → ℝ) :
    IsNullEVariable P Ψ ψ₀ N = (∀ θ, Ψ θ = ψ₀ → IsEVariable N (P θ)) :=
  rfl

/-- Characterization of `Papers.arxiv_2406_05843.IsNullEVariable`. -/
@[simp, grind =]
theorem isNullEVariable_iff {P : Θ → Measure X} {Ψ : Θ → Λ} {ψ₀ : Λ} {N : X → ℝ} :
    IsNullEVariable P Ψ ψ₀ N ↔ ∀ θ, Ψ θ = ψ₀ → IsEVariable N (P θ) :=
  Iff.rfl

/-- When `Ψ = id`, `IsNullEVariable P id θ₀ N` reduces to `IsEVariable N (P θ₀)`. -/
theorem isNullEVariable_id_iff {P : Θ → Measure X} {θ₀ : Θ} {N : X → ℝ} :
    IsNullEVariable P id θ₀ N ↔ IsEVariable N (P θ₀) :=
  ⟨fun h ↦ h θ₀ rfl, fun h _ hθ ↦ by subst hθ; exact h⟩

/-- Projecting a null e-variable onto any parameter `θ` in the fiber `Ψ θ = ψ₀`. -/
protected theorem IsNullEVariable.isEVariable {P : Θ → Measure X} {Ψ : Θ → Λ} {ψ₀ : Λ}
    {N : X → ℝ} (hN : IsNullEVariable P Ψ ψ₀ N) {θ : Θ} (hθ : Ψ θ = ψ₀) :
    IsEVariable N (P θ) :=
  hN θ hθ

/-- A null e-variable is integrable under every null parameter `θ` with `Ψ θ = ψ₀`. -/
protected theorem IsNullEVariable.integrable {P : Θ → Measure X} {Ψ : Θ → Λ} {ψ₀ : Λ}
    {N : X → ℝ} (hN : IsNullEVariable P Ψ ψ₀ N) {θ : Θ} (hθ : Ψ θ = ψ₀) :
    Integrable N (P θ) :=
  (hN.isEVariable hθ).integrable

/-- A null e-variable is `P θ`-almost everywhere nonnegative for every `θ` with `Ψ θ = ψ₀`. -/
protected theorem IsNullEVariable.ae_nonneg {P : Θ → Measure X} {Ψ : Θ → Λ} {ψ₀ : Λ}
    {N : X → ℝ} (hN : IsNullEVariable P Ψ ψ₀ N) {θ : Θ} (hθ : Ψ θ = ψ₀) :
    0 ≤ᵐ[P θ] N :=
  (hN.isEVariable hθ).ae_nonneg

/-- A null e-variable has `P θ`-expectation at most `1` for every `θ` with `Ψ θ = ψ₀`. -/
protected theorem IsNullEVariable.integral_le_one {P : Θ → Measure X} {Ψ : Θ → Λ} {ψ₀ : Λ}
    {N : X → ℝ} (hN : IsNullEVariable P Ψ ψ₀ N) {θ : Θ} (hθ : Ψ θ = ψ₀) :
    ∫ x, N x ∂(P θ) ≤ 1 :=
  (hN.isEVariable hθ).integral_le_one

/-- **Rejection trial Markov bound (`ℝ≥0∞` form)**: if `N` is a null e-variable for `Ψ θ = ψ₀`
and `0 < α`, then `(P θ) {x | 1 / α ≤ N x} ≤ ENNReal.ofReal α` whenever `Ψ θ = ψ₀`. -/
theorem IsNullEVariable.measure_one_div_le {P : Θ → Measure X} {Ψ : Θ → Λ} {ψ₀ : Λ}
    {N : X → ℝ} (hN : IsNullEVariable P Ψ ψ₀ N) {θ : Θ} (hθ : Ψ θ = ψ₀) {α : ℝ}
    (hα : 0 < α) :
    (P θ) {x | 1 / α ≤ N x} ≤ ENNReal.ofReal α :=
  (hN.isEVariable hθ).measure_one_div_le hα

/-- **Rejection trial Markov bound (real-measure form)**: if `N` is a null e-variable for
`Ψ θ = ψ₀` and `0 < α`, then `(P θ).real {x | 1 / α ≤ N x} ≤ α` whenever `Ψ θ = ψ₀`. -/
theorem IsNullEVariable.measureReal_one_div_le {P : Θ → Measure X} {Ψ : Θ → Λ} {ψ₀ : Λ}
    {N : X → ℝ} (hN : IsNullEVariable P Ψ ψ₀ N) {θ : Θ} (hθ : Ψ θ = ψ₀) {α : ℝ}
    (hα : 0 < α) :
    (P θ).real {x | 1 / α ≤ N x} ≤ α :=
  (hN.isEVariable hθ).measureReal_one_div_le hα

end ParametricEVariable

/-! ### 2. Uniform-to-E Calibrator and Example 3 (Location Normal E-Variable) -/

section UniformToECalibrator

/-- Power p-to-e calibrator `pToECalibrator a u = a * u ^ (a - 1)`. -/
def pToECalibrator (a u : ℝ) : ℝ :=
  a * u ^ (a - 1)

/-- Definitional unfolding of `Papers.arxiv_2406_05843.pToECalibrator`. -/
theorem pToECalibrator_def (a : ℝ) : pToECalibrator a = fun u ↦ a * u ^ (a - 1) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2406_05843.pToECalibrator`. -/
@[simp, grind =]
theorem pToECalibrator_apply (a u : ℝ) : pToECalibrator a u = a * u ^ (a - 1) :=
  rfl

/-- Strict positivity of `pToECalibrator a u` when `0 < a` and `0 < u`. -/
theorem pToECalibrator_pos {a u : ℝ} (ha : 0 < a) (hu : 0 < u) : 0 < pToECalibrator a u :=
  mul_pos ha (Real.rpow_pos_of_pos hu _)

/-- Nonnegativity of `pToECalibrator a u` when `0 ≤ a` and `0 ≤ u`. -/
theorem pToECalibrator_nonneg {a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) : 0 ≤ pToECalibrator a u :=
  mul_nonneg ha (Real.rpow_nonneg hu _)

/-- Borel measurability of `pToECalibrator a` for every `a : ℝ`. -/
@[fun_prop]
theorem measurable_pToECalibrator (a : ℝ) : Measurable (pToECalibrator a) := by
  rw [pToECalibrator_def]
  fun_prop

/-- For `a ∈ (0, 1)`, `pToECalibrator a` is antitone on `(0, ∞)` (smaller p-values produce larger
e-values). -/
theorem antitoneOn_pToECalibrator {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    AntitoneOn (pToECalibrator a) (Set.Ioi 0) := by
  intro u₁ hu₁ u₂ _ hle
  rw [pToECalibrator_apply, pToECalibrator_apply]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hu₁ hle (by linarith [ha.2])) ha.1.le

/-- For `0 < a`, `pToECalibrator a` is integrable on `Set.Icc (0 : ℝ) 1` with respect to
Lebesgue measure. -/
theorem integrable_pToECalibrator_uniform {a : ℝ} (ha : 0 < a) :
    Integrable (pToECalibrator a) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have hint_icc : Integrable (fun u : ℝ ↦ u ^ (a - 1)) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  rw [pToECalibrator_def]
  exact hint_icc.const_mul a

/-- For `0 < a`, the integral of `pToECalibrator a` against `volume.restrict (Set.Icc (0 : ℝ) 1)`
equals `1`. -/
theorem integral_pToECalibrator_uniform {a : ℝ} (ha : 0 < a) :
    ∫ u, pToECalibrator a u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) = 1 := by
  have hpow : -1 < a - 1 := by linarith
  have ha1 : a - 1 + 1 = a := by ring
  rw [pToECalibrator_def, integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl hpow), ha1, Real.one_rpow, Real.zero_rpow ha.ne', sub_zero]
  field_simp [ha.ne']

/-- Any random variable `U : Ω → ℝ` with uniform law `volume.restrict (Set.Icc (0 : ℝ) 1)` under
`P` satisfies `0 < U` `P`-almost everywhere. -/
theorem ae_pos_of_hasLaw_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
    (hU : HasLaw U (volume.restrict (Set.Icc (0 : ℝ) 1)) P) :
    ∀ᵐ ω ∂P, 0 < U ω := by
  rw [ae_iff]
  have heq : {ω | ¬ 0 < U ω} = {ω | U ω ≤ 0} := by
    ext ω
    simp [not_lt]
  have hset : {u : ℝ | u ≤ 0} ∩ Set.Icc (0 : ℝ) 1 = {0} := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_singleton_iff]
    exact ⟨fun ⟨hle, h0, _⟩ ↦ le_antisymm hle h0,
      fun h ↦ by subst h; exact ⟨le_rfl, le_rfl, zero_le_one⟩⟩
  rw [heq, hU.measure_eq measurableSet_Iic]
  change (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Iic 0) = 0
  rw [Measure.restrict_apply measurableSet_Iic, show Set.Iic (0 : ℝ) ∩ Set.Icc 0 1 = {0} from hset,
    Real.volume_singleton]

/-- Under a uniform law `HasLaw U (volume.restrict (Set.Icc (0 : ℝ) 1)) P`, the calibrated
statistic `ω ↦ a * (U ω) ^ (a - 1)` has `P`-expectation `1` for every `a ∈ (0, 1)`. -/
theorem integral_pToECalibrator_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : HasLaw U (volume.restrict (Set.Icc (0 : ℝ) 1)) P)
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ ω, a * (U ω) ^ (a - 1) ∂P = 1 := by
  change ∫ ω, (pToECalibrator a ∘ U) ω ∂P = 1
  rw [hU.integral_comp (measurable_pToECalibrator a).aestronglyMeasurable,
    integral_pToECalibrator_uniform ha.1]

/-- **Uniform-to-e calibrator theorem**: if `U : Ω → ℝ` has law
`volume.restrict (Set.Icc (0 : ℝ) 1)` under `P` and `a ∈ Set.Ioo (0 : ℝ) 1`, then
`ω ↦ a * (U ω) ^ (a - 1)` is an e-variable under `P`. -/
theorem isEVariable_pToECalibrator_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : HasLaw U (volume.restrict (Set.Icc (0 : ℝ) 1)) P)
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    IsEVariable (fun ω ↦ a * (U ω) ^ (a - 1)) P := by
  have hint : Integrable (fun ω ↦ a * (U ω) ^ (a - 1)) P :=
    hU.integrable_fun_comp (integrable_pToECalibrator_uniform ha.1)
  have hnn : 0 ≤ᵐ[P] fun ω ↦ a * (U ω) ^ (a - 1) := by
    filter_upwards [ae_pos_of_hasLaw_uniform hU] with ω hω
    exact (pToECalibrator_pos ha.1 hω).le
  exact ⟨hint, hnn, (integral_pToECalibrator_comp hU ha).le⟩

end UniformToECalibrator

section Example3LocationNormal

/-- The location normal e-variable of Example 3:
`locationNormalEVar n σ₀ μ₀ a x = a * (2 * (1 - Φ (√n * |sampleMean x - μ₀| / σ₀))) ^ (a - 1)`. -/
def locationNormalEVar (n : ℕ) (σ₀ μ₀ a : ℝ) (x : Fin n → ℝ) : ℝ :=
  a * (2 * (1 - cdf (gaussianReal 0 1) (√(n : ℝ) * |sampleMean x - μ₀| / σ₀))) ^ (a - 1)

/-- Definitional unfolding of `Papers.arxiv_2406_05843.locationNormalEVar`. -/
theorem locationNormalEVar_def (n : ℕ) (σ₀ μ₀ a : ℝ) :
    locationNormalEVar n σ₀ μ₀ a = fun x ↦
      a * (2 * (1 - cdf (gaussianReal 0 1) (√(n : ℝ) * |sampleMean x - μ₀| / σ₀))) ^ (a - 1) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2406_05843.locationNormalEVar`. -/
@[simp, grind =]
theorem locationNormalEVar_apply (n : ℕ) (σ₀ μ₀ a : ℝ) (x : Fin n → ℝ) :
    locationNormalEVar n σ₀ μ₀ a x =
      a * (2 * (1 - cdf (gaussianReal 0 1) (√(n : ℝ) * |sampleMean x - μ₀| / σ₀))) ^ (a - 1) :=
  rfl

/-- Strict positivity of `locationNormalEVar n σ₀ μ₀ a x` everywhere whenever `0 < a`. -/
theorem locationNormalEVar_pos (n : ℕ) (σ₀ μ₀ : ℝ) {a : ℝ} (ha : 0 < a) (x : Fin n → ℝ) :
    0 < locationNormalEVar n σ₀ μ₀ a x := by
  have hlt : cdf (gaussianReal 0 1) (√(n : ℝ) * |sampleMean x - μ₀| / σ₀) < 1 :=
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _
  rw [locationNormalEVar_apply]
  exact pToECalibrator_pos ha (by linarith)

/-- Nonnegativity of `locationNormalEVar n σ₀ μ₀ a x` everywhere whenever `0 ≤ a`. -/
theorem locationNormalEVar_nonneg (n : ℕ) (σ₀ μ₀ : ℝ) {a : ℝ} (ha : 0 ≤ a) (x : Fin n → ℝ) :
    0 ≤ locationNormalEVar n σ₀ μ₀ a x := by
  have hle : cdf (gaussianReal 0 1) (√(n : ℝ) * |sampleMean x - μ₀| / σ₀) ≤ 1 :=
    cdf_le_one (gaussianReal 0 1) _
  rw [locationNormalEVar_apply]
  exact pToECalibrator_nonneg ha (by linarith)

/-- Measurability of `locationNormalEVar n σ₀ μ₀ a`. -/
@[fun_prop]
theorem measurable_locationNormalEVar (n : ℕ) (σ₀ μ₀ a : ℝ) :
    Measurable (locationNormalEVar n σ₀ μ₀ a) := by
  have hm : Measurable (sampleMean : (Fin n → ℝ) → ℝ) := by
    rw [sampleMean_def]
    fun_prop
  have hcdf : Measurable (cdf (gaussianReal (0 : ℝ) 1)) := (cdf (gaussianReal 0 1)).mono.measurable
  rw [locationNormalEVar_def]
  exact measurable_const.mul ((measurable_const.mul (measurable_const.sub
    (hcdf.comp ((measurable_const.mul
      (continuous_abs.measurable.comp (hm.sub measurable_const))).div_const σ₀)))).pow_const
    (a - 1))

/-- For `0 < n` and `0 < σ₀`, `locationNormalEVar n σ₀ μ₀ a x` equals
`a * (pValue (fun μ ↦ iidNormalSample n μ σ₀) id (locationNormalStat n σ₀) μ₀ x) ^ (a - 1)`. -/
theorem locationNormalEVar_eq_pValue {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ : 0 < σ₀)
    (μ₀ a : ℝ) (x : Fin n → ℝ) :
    locationNormalEVar n σ₀ μ₀ a x =
      a * (pValue (fun μ ↦ iidNormalSample n μ σ₀) id (locationNormalStat n σ₀) μ₀ x) ^
        (a - 1) := by
  rw [locationNormalEVar_apply, pValue_locationNormal hn hσ μ₀ x]

/-- Calibrator form of `locationNormalEVar_eq_pValue`:
`locationNormalEVar n σ₀ μ₀ a x = pToECalibrator a (pValue ...)`. -/
theorem locationNormalEVar_eq_pToECalibrator_pValue {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ : 0 < σ₀)
    (μ₀ a : ℝ) (x : Fin n → ℝ) :
    locationNormalEVar n σ₀ μ₀ a x =
      pToECalibrator a
        (pValue (fun μ ↦ iidNormalSample n μ σ₀) id (locationNormalStat n σ₀) μ₀ x) :=
  locationNormalEVar_eq_pValue hn hσ μ₀ a x

/-- **Example 3 (location normal e-variable)**: for `0 < n`, `0 < σ₀`, and `a ∈ (0, 1)`,
`locationNormalEVar n σ₀ μ₀ a` is an e-variable under `iidNormalSample n μ₀ σ₀`. -/
theorem isEVariable_locationNormalEVar {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ : 0 < σ₀) (μ₀ : ℝ)
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    IsEVariable (locationNormalEVar n σ₀ μ₀ a) (iidNormalSample n μ₀ σ₀) := by
  have heq : locationNormalEVar n σ₀ μ₀ a = fun x ↦
      a * (pValue (fun μ ↦ iidNormalSample n μ σ₀) id (locationNormalStat n σ₀) μ₀ x) ^
        (a - 1) :=
    funext (locationNormalEVar_eq_pValue hn hσ μ₀ a)
  rw [heq]
  exact isEVariable_pToECalibrator_comp (hasLaw_pValue_locationNormal hn hσ μ₀) ha

/-- Under `iidNormalSample n μ₀ σ₀` (`0 < n`, `0 < σ₀`, `a ∈ (0, 1)`), the location normal
e-variable has exact expectation `1`. -/
theorem integral_locationNormalEVar_eq_one {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ : 0 < σ₀) (μ₀ : ℝ)
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ x, locationNormalEVar n σ₀ μ₀ a x ∂(iidNormalSample n μ₀ σ₀) = 1 := by
  have heq : locationNormalEVar n σ₀ μ₀ a = fun x ↦
      a * (pValue (fun μ ↦ iidNormalSample n μ σ₀) id (locationNormalStat n σ₀) μ₀ x) ^
        (a - 1) :=
    funext (locationNormalEVar_eq_pValue hn hσ μ₀ a)
  rw [heq]
  exact integral_pToECalibrator_comp (hasLaw_pValue_locationNormal hn hσ μ₀) ha

/-- Parametric null e-variable form of Example 3 for `H₀ : μ = μ₀`. -/
theorem isNullEVariable_locationNormalEVar {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ : 0 < σ₀) (μ₀ : ℝ)
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    IsNullEVariable (fun μ ↦ iidNormalSample n μ σ₀) id μ₀ (locationNormalEVar n σ₀ μ₀ a) :=
  isNullEVariable_id_iff.mpr (isEVariable_locationNormalEVar hn hσ μ₀ ha)

/-- Rejection trial Markov bound for Example 3: for `0 < n`, `0 < σ₀`, `a ∈ (0, 1)`, and `0 < α`,
`(iidNormalSample n μ₀ σ₀).real {x | 1 / α ≤ locationNormalEVar n σ₀ μ₀ a x} ≤ α`. -/
theorem measureReal_one_div_le_locationNormalEVar {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ : 0 < σ₀)
    (μ₀ : ℝ) {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) {α : ℝ} (hα : 0 < α) :
    (iidNormalSample n μ₀ σ₀).real {x | 1 / α ≤ locationNormalEVar n σ₀ μ₀ a x} ≤ α :=
  (isEVariable_locationNormalEVar hn hσ μ₀ ha).measureReal_one_div_le hα

end Example3LocationNormal

/-! ### 3. Sequential Product of Independent E-Variables, Optional Stopping, and Ville -/

section SequentialEVariables

section PrefixFiltration

variable {Ω 𝓧 : Type*} {mΩ : MeasurableSpace Ω} [m𝓧 : MeasurableSpace 𝓧]

/-- The natural prefix filtration generated by a sequence of measurable observations
`X : ℕ → Ω → 𝓧`, with `obsPrefixFiltration X hX 0 = ⊥` and
`obsPrefixFiltration X hX (n + 1) = ⨆ k : Fin (n + 1), MeasurableSpace.comap (X k) m𝓧`. -/
def obsPrefixFiltration (X : ℕ → Ω → 𝓧) (hX : ∀ i, Measurable (X i)) :
    Filtration ℕ mΩ where
  seq
    | 0 => ⊥
    | n + 1 => ⨆ k : Fin (n + 1), MeasurableSpace.comap (X k) m𝓧
  mono' i j hij := by
    cases i with
    | zero => exact bot_le
    | succ m =>
      cases j with
      | zero => omega
      | succ k =>
        exact iSup_le fun r ↦
          le_iSup (fun s : Fin (k + 1) ↦ MeasurableSpace.comap (X s) m𝓧) (Fin.castLE hij r)
  le' i := by
    cases i with
    | zero => exact bot_le
    | succ n => exact iSup_le fun k ↦ (hX k).comap_le

/-- At time `0`, `obsPrefixFiltration X hX 0` is the trivial σ-algebra `⊥`. -/
@[simp, grind =]
theorem obsPrefixFiltration_zero (X : ℕ → Ω → 𝓧) (hX : ∀ i, Measurable (X i)) :
    obsPrefixFiltration X hX 0 = ⊥ :=
  rfl

/-- At time `n + 1`, `obsPrefixFiltration X hX (n + 1)` is the supremum of the pullback
σ-algebras over `Fin (n + 1)`. -/
theorem obsPrefixFiltration_succ_eq_iSup (X : ℕ → Ω → 𝓧) (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    obsPrefixFiltration X hX (n + 1) = ⨆ k : Fin (n + 1), MeasurableSpace.comap (X k) m𝓧 :=
  rfl

/-- For every `n : ℕ`, `obsPrefixFiltration X hX n = ⨆ k : Fin n, MeasurableSpace.comap (X k) m𝓧`.
-/
theorem obsPrefixFiltration_eq_iSup (X : ℕ → Ω → 𝓧) (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    obsPrefixFiltration X hX n = ⨆ k : Fin n, MeasurableSpace.comap (X k) m𝓧 := by
  cases n with
  | zero => simp
  | succ m => rfl

/-- Bounded-supremum representation:
`obsPrefixFiltration X hX n = ⨆ k ∈ Set.Iio n, MeasurableSpace.comap (X k) m𝓧`. -/
theorem obsPrefixFiltration_eq_biSup (X : ℕ → Ω → 𝓧) (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    obsPrefixFiltration X hX n = ⨆ k ∈ Set.Iio n, MeasurableSpace.comap (X k) m𝓧 := by
  cases n with
  | zero =>
    rw [obsPrefixFiltration_zero]
    symm
    simp
  | succ m =>
    rw [obsPrefixFiltration_succ_eq_iSup]
    refine le_antisymm ?_ ?_
    · exact iSup_le fun k ↦ le_iSup_of_le (k : ℕ) (le_iSup (fun _ ↦ _) k.isLt)
    · refine iSup₂_le fun k hk ↦ ?_
      exact le_iSup (fun j : Fin (m + 1) ↦ MeasurableSpace.comap (X j) m𝓧) ⟨k, hk⟩

/-- One-step update of `obsPrefixFiltration`:
`obsPrefixFiltration X hX (n + 1) = obsPrefixFiltration X hX n ⊔ MeasurableSpace.comap (X n) m𝓧`.
-/
theorem obsPrefixFiltration_succ (X : ℕ → Ω → 𝓧) (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    obsPrefixFiltration X hX (n + 1) =
      obsPrefixFiltration X hX n ⊔ MeasurableSpace.comap (X n) m𝓧 := by
  rw [obsPrefixFiltration_eq_biSup, obsPrefixFiltration_eq_biSup]
  have hIio : Set.Iio (n + 1) = insert n (Set.Iio n) := by
    ext k
    simp only [Set.mem_Iio, Set.mem_insert_iff]
    omega
  rw [hIio, iSup_insert, sup_comm]

/-- For every `k < n`, `X k` is measurable with respect to `obsPrefixFiltration X hX n`. -/
theorem measurable_of_lt_obsPrefixFiltration {X : ℕ → Ω → 𝓧} (hX : ∀ i, Measurable (X i))
    {k n : ℕ} (hk : k < n) :
    Measurable[obsPrefixFiltration X hX n] (X k) := by
  refine (comap_measurable (X k)).mono ?_ le_rfl
  rw [obsPrefixFiltration_eq_biSup]
  exact le_biSup (fun i ↦ MeasurableSpace.comap (X i) m𝓧) hk

/-- Under `iIndepFun X P`, the new observation σ-algebra `MeasurableSpace.comap (X n) m𝓧` is
independent of the prefix σ-algebra `obsPrefixFiltration X hX n`. -/
theorem indep_comap_obsPrefixFiltration {P : Measure Ω} {X : ℕ → Ω → 𝓧}
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P) (n : ℕ) :
    Indep (MeasurableSpace.comap (X n) m𝓧) (obsPrefixFiltration X hX n) P := by
  rw [obsPrefixFiltration_eq_biSup]
  have hsing :
      MeasurableSpace.comap (X n) m𝓧 =
        ⨆ k ∈ ({n} : Set ℕ), MeasurableSpace.comap (X k) m𝓧 := by
    simp
  rw [hsing]
  exact indep_iSup_of_disjoint (fun k ↦ (hX k).comap_le) hInd
    (Set.disjoint_singleton_left.mpr (lt_irrefl n))

end PrefixFiltration

section SeqProdDefs

variable {Ω 𝓧 : Type*}

/-- Sequential product of single-observation e-variables:
`seqProdEVar N X 0 ω = 1` and `seqProdEVar N X (n + 1) ω = seqProdEVar N X n ω * N n (X n ω)`. -/
def seqProdEVar (N : ℕ → 𝓧 → ℝ) (X : ℕ → Ω → 𝓧) : ℕ → Ω → ℝ
  | 0, _ => 1
  | n + 1, ω => seqProdEVar N X n ω * N n (X n ω)

/-- Definitional recursion for `Papers.arxiv_2406_05843.seqProdEVar`. -/
theorem seqProdEVar_def (N : ℕ → 𝓧 → ℝ) (X : ℕ → Ω → 𝓧) (n : ℕ) (ω : Ω) :
    seqProdEVar N X n ω = match n with
      | 0 => 1
      | k + 1 => seqProdEVar N X k ω * N k (X k ω) := by
  cases n <;> rfl

/-- At time `0`, `seqProdEVar N X 0 ω` equals `1`. -/
@[simp, grind =]
theorem seqProdEVar_zero (N : ℕ → 𝓧 → ℝ) (X : ℕ → Ω → 𝓧) (ω : Ω) :
    seqProdEVar N X 0 ω = 1 :=
  rfl

/-- One-step multiplicative update of `seqProdEVar`. -/
@[simp, grind =]
theorem seqProdEVar_succ (N : ℕ → 𝓧 → ℝ) (X : ℕ → Ω → 𝓧) (n : ℕ) (ω : Ω) :
    seqProdEVar N X (n + 1) ω = seqProdEVar N X n ω * N n (X n ω) :=
  rfl

/-- Closed-form finite product formula:
`seqProdEVar N X n ω = ∏ i ∈ Finset.range n, N i (X i ω)`. -/
theorem seqProdEVar_eq_prod (N : ℕ → 𝓧 → ℝ) (X : ℕ → Ω → 𝓧) (n : ℕ) (ω : Ω) :
    seqProdEVar N X n ω = ∏ i ∈ Finset.range n, N i (X i ω) := by
  induction n with
  | zero => simp
  | succ n ih => rw [seqProdEVar_succ, ih, Finset.prod_range_succ]

end SeqProdDefs

section SeqProdAdapted

variable {Ω 𝓧 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝓧]

/-- When each `X i` and `N i` is measurable, `seqProdEVar N X` is strongly adapted to the
observation prefix filtration `obsPrefixFiltration X hX`. -/
theorem seqProdEVar_stronglyAdapted (N : ℕ → 𝓧 → ℝ) (X : ℕ → Ω → 𝓧)
    (hX : ∀ i, Measurable (X i)) (hN : ∀ i, Measurable (N i)) :
    StronglyAdapted (obsPrefixFiltration X hX) (seqProdEVar N X) := fun n ↦ by
  induction n with
  | zero => exact stronglyMeasurable_const
  | succ n ih =>
    have hprev : StronglyMeasurable[obsPrefixFiltration X hX (n + 1)] (seqProdEVar N X n) :=
      ih.mono ((obsPrefixFiltration X hX).mono n.le_succ)
    have hcur : StronglyMeasurable[obsPrefixFiltration X hX (n + 1)] (fun ω ↦ N n (X n ω)) :=
      ((hN n).comp (measurable_of_lt_obsPrefixFiltration hX n.lt_succ_self)).stronglyMeasurable
    exact hprev.mul hcur

end SeqProdAdapted

section SeqProdNonneg

variable {Ω 𝓧 : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Coordinatewise `P`-almost-everywhere nonnegativity of `seqProdEVar N X n` when each step
factor `ω ↦ N i (X i ω)` is an e-variable under `P`. -/
theorem seqProdEVar_ae_nonneg (N : ℕ → 𝓧 → ℝ) (X : ℕ → Ω → 𝓧)
    (hE : ∀ i, IsEVariable (fun ω ↦ N i (X i ω)) P) (n : ℕ) :
    0 ≤ᵐ[P] seqProdEVar N X n := by
  induction n with
  | zero => exact Eventually.of_forall fun _ ↦ zero_le_one
  | succ n ih =>
    filter_upwards [ih, (hE n).ae_nonneg] with ω h1 h2 using mul_nonneg h1 h2

end SeqProdNonneg

section SeqProdMartingale

variable {Ω 𝓧 : Type*} [MeasurableSpace Ω] [m𝓧 : MeasurableSpace 𝓧] {P : Measure Ω}

private lemma seqProdEVar_indepFun_step (N : ℕ → 𝓧 → ℝ) (X : ℕ → Ω → 𝓧)
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hN : ∀ i, Measurable (N i)) (n : ℕ) :
    seqProdEVar N X n ⟂ᵢ[P] (fun ω ↦ N n (X n ω)) := by
  rw [IndepFun_iff_Indep]
  have h1 : MeasurableSpace.comap (seqProdEVar N X n) inferInstance ≤
      obsPrefixFiltration X hX n :=
    (seqProdEVar_stronglyAdapted N X hX hN n).measurable.comap_le
  have h2 : MeasurableSpace.comap (fun ω ↦ N n (X n ω)) inferInstance ≤
      MeasurableSpace.comap (X n) m𝓧 :=
    ((hN n).comp (comap_measurable (X n))).comap_le
  exact indep_of_indep_of_le (indep_comap_obsPrefixFiltration hX hInd n).symm h1 h2

section WithProb

variable [IsProbabilityMeasure P]

/-- Integrability of `seqProdEVar N X n` under `P` for an independent sequence of e-variables. -/
theorem seqProdEVar_integrable (N : ℕ → 𝓧 → ℝ) (X : ℕ → Ω → 𝓧)
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hN : ∀ i, Measurable (N i)) (hE : ∀ i, IsEVariable (fun ω ↦ N i (X i ω)) P) (n : ℕ) :
    Integrable (seqProdEVar N X n) P := by
  induction n with
  | zero => exact integrable_const 1
  | succ n ih =>
    exact (seqProdEVar_indepFun_step N X hX hInd hN n).integrable_mul ih (hE n).integrable

/-- Conditional expectation identity for the sequential product:
`P[seqProdEVar N X (n + 1) | obsPrefixFiltration X hX n] =ᵐ[P]`
`fun ω ↦ seqProdEVar N X n ω * ∫ ω', N n (X n ω') ∂P`. -/
theorem seqProdEVar_condExp_eq (N : ℕ → 𝓧 → ℝ) (X : ℕ → Ω → 𝓧)
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hN : ∀ i, Measurable (N i)) (hE : ∀ i, IsEVariable (fun ω ↦ N i (X i ω)) P) (n : ℕ) :
    P[seqProdEVar N X (n + 1) | obsPrefixFiltration X hX n] =ᵐ[P]
      fun ω ↦ seqProdEVar N X n ω * ∫ ω', N n (X n ω') ∂P := by
  have hpull :
      P[seqProdEVar N X n * (fun ω ↦ N n (X n ω)) | obsPrefixFiltration X hX n] =ᵐ[P]
        seqProdEVar N X n * P[fun ω ↦ N n (X n ω) | obsPrefixFiltration X hX n] :=
    condExp_mul_of_stronglyMeasurable_left (seqProdEVar_stronglyAdapted N X hX hN n)
      (seqProdEVar_integrable N X hX hInd hN hE (n + 1)) (hE n).integrable
  have hind :
      P[fun ω ↦ N n (X n ω) | obsPrefixFiltration X hX n] =ᵐ[P]
        fun _ ↦ ∫ ω', N n (X n ω') ∂P :=
    condExp_indep_eq (hX n).comap_le ((obsPrefixFiltration X hX).le n)
      ((hN n).comp (comap_measurable (X n))).stronglyMeasurable
      (indep_comap_obsPrefixFiltration hX hInd n)
  exact hpull.trans (EventuallyEq.rfl.mul hind)

/-- One-step supermartingale conditional expectation inequality for `seqProdEVar`:
`P[seqProdEVar N X (n + 1) | obsPrefixFiltration X hX n] ≤ᵐ[P] seqProdEVar N X n`. -/
theorem seqProdEVar_condExp_le (N : ℕ → 𝓧 → ℝ) (X : ℕ → Ω → 𝓧)
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hN : ∀ i, Measurable (N i)) (hE : ∀ i, IsEVariable (fun ω ↦ N i (X i ω)) P) (n : ℕ) :
    P[seqProdEVar N X (n + 1) | obsPrefixFiltration X hX n] ≤ᵐ[P] seqProdEVar N X n := by
  filter_upwards [seqProdEVar_condExp_eq N X hX hInd hN hE n,
    seqProdEVar_ae_nonneg N X hE n] with ω heq hnn
  rw [heq]
  exact mul_le_of_le_one_right hnn (hE n).integral_le_one

/-- The sequential product process `seqProdEVar N X` is a test supermartingale on
`(Ω, obsPrefixFiltration X hX, P)`. -/
theorem isTestSupermartingale_seqProdEVar (N : ℕ → 𝓧 → ℝ) (X : ℕ → Ω → 𝓧)
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hN : ∀ i, Measurable (N i)) (hE : ∀ i, IsEVariable (fun ω ↦ N i (X i ω)) P) :
    IsTestSupermartingale (seqProdEVar N X) (obsPrefixFiltration X hX) P := by
  have hsup : Supermartingale (seqProdEVar N X) (obsPrefixFiltration X hX) P :=
    supermartingale_nat (seqProdEVar_stronglyAdapted N X hX hN)
      (seqProdEVar_integrable N X hX hInd hN hE) (seqProdEVar_condExp_le N X hX hInd hN hE)
  refine ⟨hsup, seqProdEVar_ae_nonneg N X hE, ?_⟩
  simp [seqProdEVar_zero]

/-- At every deterministic horizon `n : ℕ`, `seqProdEVar N X n` is an e-variable under `P`. -/
theorem isEVariable_seqProdEVar (N : ℕ → 𝓧 → ℝ) (X : ℕ → Ω → 𝓧)
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hN : ∀ i, Measurable (N i)) (hE : ∀ i, IsEVariable (fun ω ↦ N i (X i ω)) P) (n : ℕ) :
    IsEVariable (seqProdEVar N X n) P :=
  (isTestSupermartingale_seqProdEVar N X hX hInd hN hE).isEVariable n

/-- The sequential product process `seqProdEVar N X` is an e-process on
`(Ω, obsPrefixFiltration X hX, P)`. -/
theorem isEProcess_seqProdEVar (N : ℕ → 𝓧 → ℝ) (X : ℕ → Ω → 𝓧)
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hN : ∀ i, Measurable (N i)) (hE : ∀ i, IsEVariable (fun ω ↦ N i (X i ω)) P) :
    IsEProcess (seqProdEVar N X) (obsPrefixFiltration X hX) P :=
  (isTestSupermartingale_seqProdEVar N X hX hInd hN hE).isEProcess

/-- For any `obsPrefixFiltration X hX`-stopping time `S : Ω → WithTop ℕ`, the finite-horizon
stopped value `{ω | S ω ≠ ⊤}.indicator (stoppedValue (seqProdEVar N X) S)` is an e-variable
under `P`. -/
theorem isEVariable_indicator_stoppedValue_seqProdEVar (N : ℕ → 𝓧 → ℝ) (X : ℕ → Ω → 𝓧)
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hN : ∀ i, Measurable (N i)) (hE : ∀ i, IsEVariable (fun ω ↦ N i (X i ω)) P)
    {S : Ω → WithTop ℕ} (hS : IsStoppingTime (obsPrefixFiltration X hX) S) :
    IsEVariable ({ω | S ω ≠ ⊤}.indicator (stoppedValue (seqProdEVar N X) S)) P :=
  (isEProcess_seqProdEVar N X hX hInd hN hE).isEVariable_stoppedValue_indicator hS

/-- For any almost surely finite stopping time `S` (`∀ᵐ ω ∂P, S ω ≠ ⊤`), the stopped product
`stoppedValue (seqProdEVar N X) S` is an e-variable under `P`. -/
theorem isEVariable_stoppedValue_seqProdEVar (N : ℕ → 𝓧 → ℝ) (X : ℕ → Ω → 𝓧)
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hN : ∀ i, Measurable (N i)) (hE : ∀ i, IsEVariable (fun ω ↦ N i (X i ω)) P)
    {S : Ω → WithTop ℕ} (hS : IsStoppingTime (obsPrefixFiltration X hX) S)
    (hfin : ∀ᵐ ω ∂P, S ω ≠ ⊤) :
    IsEVariable (stoppedValue (seqProdEVar N X) S) P :=
  (isEProcess_seqProdEVar N X hX hInd hN hE).isEVariable_stoppedValue_of_ae_ne_top hS hfin

/-- Optional stopping expectation bound: for any almost surely finite stopping time `S`,
`∫ ω, stoppedValue (seqProdEVar N X) S ω ∂P ≤ 1`. -/
theorem integral_stoppedValue_seqProdEVar_le (N : ℕ → 𝓧 → ℝ) (X : ℕ → Ω → 𝓧)
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hN : ∀ i, Measurable (N i)) (hE : ∀ i, IsEVariable (fun ω ↦ N i (X i ω)) P)
    {S : Ω → WithTop ℕ} (hS : IsStoppingTime (obsPrefixFiltration X hX) S)
    (hfin : ∀ᵐ ω ∂P, S ω ≠ ⊤) :
    ∫ ω, stoppedValue (seqProdEVar N X) S ω ∂P ≤ 1 :=
  (isEVariable_stoppedValue_seqProdEVar N X hX hInd hN hE hS hfin).integral_le_one

end WithProb

end SeqProdMartingale

section FirstHittingAndVille

variable {Ω 𝓧 : Type*}

/-- The first-hitting stopping time `S_α` at threshold `1 / α`:
`seqFirstHit N X α = hittingAfter (seqProdEVar N X) (Set.Ici (1 / α)) 0`. -/
def seqFirstHit (N : ℕ → 𝓧 → ℝ) (X : ℕ → Ω → 𝓧) (α : ℝ) : Ω → WithTop ℕ :=
  hittingAfter (seqProdEVar N X) (Set.Ici (1 / α)) 0

/-- Definitional unfolding of `Papers.arxiv_2406_05843.seqFirstHit`. -/
theorem seqFirstHit_def (N : ℕ → 𝓧 → ℝ) (X : ℕ → Ω → 𝓧) (α : ℝ) :
    seqFirstHit N X α = hittingAfter (seqProdEVar N X) (Set.Ici (1 / α)) 0 :=
  rfl

/-- Infimum representation of the first-hitting time:
`seqFirstHit N X α ω = sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n | 1 / α ≤ seqProdEVar N X n ω})`. -/
theorem seqFirstHit_eq_sInf (N : ℕ → 𝓧 → ℝ) (X : ℕ → Ω → 𝓧) (α : ℝ) (ω : Ω) :
    seqFirstHit N X α ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | 1 / α ≤ seqProdEVar N X n ω}) := by
  classical
  rw [seqFirstHit_def, hittingAfter_def]
  dsimp only
  split_ifs with hex
  · obtain ⟨j, _, hj⟩ := hex
    have heq_set :
        {i : ℕ | 0 ≤ i ∧ seqProdEVar N X i ω ∈ Set.Ici (1 / α)} =
          {n : ℕ | 1 / α ≤ seqProdEVar N X n ω} := by
      ext i
      simp
    rw [heq_set]
    exact WithTop.coe_sInf' (s := {n | 1 / α ≤ seqProdEVar N X n ω}) ⟨j, hj⟩
      (OrderBot.bddBelow _)
  · have hemp : {n : ℕ | 1 / α ≤ seqProdEVar N X n ω} = ∅ := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hi ↦ hex ⟨i, Nat.zero_le i, hi⟩
    rw [hemp]
    simp

/-- Characterization of when `seqFirstHit N X α ω ≠ ⊤`. -/
theorem seqFirstHit_ne_top_iff (N : ℕ → 𝓧 → ℝ) (X : ℕ → Ω → 𝓧) (α : ℝ) (ω : Ω) :
    seqFirstHit N X α ω ≠ ⊤ ↔ ∃ n : ℕ, 1 / α ≤ seqProdEVar N X n ω := by
  rw [seqFirstHit_def, ne_eq, hittingAfter_eq_top_iff]
  simp

/-- `seqFirstHit N X α` is a stopping time with respect to `obsPrefixFiltration X hX`. -/
theorem isStoppingTime_seqFirstHit {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝓧]
    (N : ℕ → 𝓧 → ℝ) (X : ℕ → Ω → 𝓧) (hX : ∀ i, Measurable (X i))
    (hN : ∀ i, Measurable (N i)) (α : ℝ) :
    IsStoppingTime (obsPrefixFiltration X hX) (seqFirstHit N X α) :=
  (seqProdEVar_stronglyAdapted N X hX hN).adapted.isStoppingTime_hittingAfter measurableSet_Ici

/-- **Unconditional anytime-valid Ville bound**: for an independent sequence of e-variables and
any `0 < α`, `P.real {ω | ∃ n, 1 / α ≤ seqProdEVar N X n ω} ≤ α`. -/
theorem measureReal_exists_one_div_le_seqProdEVar {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝓧]
    {P : Measure Ω} [IsProbabilityMeasure P] (N : ℕ → 𝓧 → ℝ) (X : ℕ → Ω → 𝓧)
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hN : ∀ i, Measurable (N i)) (hE : ∀ i, IsEVariable (fun ω ↦ N i (X i ω)) P)
    {α : ℝ} (hα : 0 < α) :
    P.real {ω | ∃ n : ℕ, 1 / α ≤ seqProdEVar N X n ω} ≤ α :=
  (isEProcess_seqProdEVar N X hX hInd hN hE).measureReal_exists_one_div_le hα

/-- **Finite-horizon Ville bound via truncated first-hitting time**: stopping at
`fun ω ↦ min (seqFirstHit N X α ω) m` (which is everywhere finite) gives
`P.real {ω | ∃ k ≤ m, 1 / α ≤ seqProdEVar N X k ω} ≤ α` for any `m : ℕ` and `0 < α`. -/
theorem measureReal_exists_le_one_div_le_seqProdEVar {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝓧]
    {P : Measure Ω} [IsProbabilityMeasure P] (N : ℕ → 𝓧 → ℝ) (X : ℕ → Ω → 𝓧)
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hN : ∀ i, Measurable (N i)) (hE : ∀ i, IsEVariable (fun ω ↦ N i (X i ω)) P)
    (m : ℕ) {α : ℝ} (hα : 0 < α) :
    P.real {ω | ∃ k ≤ m, 1 / α ≤ seqProdEVar N X k ω} ≤ α := by
  let S : Ω → WithTop ℕ := fun ω ↦ min (seqFirstHit N X α ω) m
  have hS : IsStoppingTime (obsPrefixFiltration X hX) S :=
    (isStoppingTime_seqFirstHit N X hX hN α).min_const m
  have hfin : ∀ᵐ ω ∂P, S ω ≠ ⊤ :=
    Eventually.of_forall fun ω ↦ ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
  have hev := isEVariable_stoppedValue_seqProdEVar N X hX hInd hN hE hS hfin
  have hsub : {ω | ∃ k ≤ m, 1 / α ≤ seqProdEVar N X k ω} ⊆
      {ω | 1 / α ≤ stoppedValue (seqProdEVar N X) S ω} := by
    rintro ω ⟨k, hkm, hk⟩
    have hle : seqFirstHit N X α ω ≤ k := hittingAfter_le_of_mem (Nat.zero_le k) hk
    have hmin : S ω = seqFirstHit N X α ω :=
      min_eq_left (hle.trans (WithTop.coe_le_coe.mpr hkm))
    have hne : seqFirstHit N X α ω ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top hle
    have hmem : stoppedValue (seqProdEVar N X) S ω =
        stoppedValue (seqProdEVar N X) (seqFirstHit N X α) ω := by
      change seqProdEVar N X (S ω).untopA ω =
        seqProdEVar N X (seqFirstHit N X α ω).untopA ω
      rw [hmin]
    rw [Set.mem_ofPred_eq, hmem]
    exact hittingAfter_mem_set_of_ne_top hne
  exact (measureReal_mono hsub).trans (hev.measureReal_one_div_le hα)

/-- **Unconditional stopped Ville bound**: for `0 < α`, the event where `seqFirstHit N X α` is
finite and the stopped product reaches `1 / α` has `P`-probability at most `α`. -/
theorem measureReal_indicator_stoppedValue_one_div_le_seqFirstHit
    {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝓧] {P : Measure Ω} [IsProbabilityMeasure P]
    (N : ℕ → 𝓧 → ℝ) (X : ℕ → Ω → 𝓧) (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hN : ∀ i, Measurable (N i)) (hE : ∀ i, IsEVariable (fun ω ↦ N i (X i ω)) P)
    {α : ℝ} (hα : 0 < α) :
    P.real {ω | seqFirstHit N X α ω ≠ ⊤ ∧
      1 / α ≤ stoppedValue (seqProdEVar N X) (seqFirstHit N X α) ω} ≤ α := by
  have hev := isEVariable_indicator_stoppedValue_seqProdEVar N X hX hInd hN hE
    (isStoppingTime_seqFirstHit N X hX hN α)
  have hsub :
      {ω | seqFirstHit N X α ω ≠ ⊤ ∧
          1 / α ≤ stoppedValue (seqProdEVar N X) (seqFirstHit N X α) ω} ⊆
        {ω | 1 / α ≤ {x | seqFirstHit N X α x ≠ ⊤}.indicator
          (stoppedValue (seqProdEVar N X) (seqFirstHit N X α)) ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [Set.indicator_of_mem hω.1]
    exact hω.2
  exact (measureReal_mono hsub).trans (hev.measureReal_one_div_le hα)

/-- **Ville's inequality at the first-hitting time `S_α`**: when `0 < α` and
`seqFirstHit N X α` is `P`-almost surely finite,
`P.real {ω | 1 / α ≤ stoppedValue (seqProdEVar N X) (seqFirstHit N X α) ω} ≤ α`. -/
theorem measureReal_stoppedValue_one_div_le_seqFirstHit
    {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝓧] {P : Measure Ω} [IsProbabilityMeasure P]
    (N : ℕ → 𝓧 → ℝ) (X : ℕ → Ω → 𝓧) (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hN : ∀ i, Measurable (N i)) (hE : ∀ i, IsEVariable (fun ω ↦ N i (X i ω)) P)
    {α : ℝ} (hα : 0 < α) (hfin : ∀ᵐ ω ∂P, seqFirstHit N X α ω ≠ ⊤) :
    P.real {ω | 1 / α ≤ stoppedValue (seqProdEVar N X) (seqFirstHit N X α) ω} ≤ α :=
  (isEVariable_stoppedValue_seqProdEVar N X hX hInd hN hE
    (isStoppingTime_seqFirstHit N X hX hN α) hfin).measureReal_one_div_le hα

/-- For any `α ∈ (0, 1)`, no independent e-variable product sequence can have an almost surely
finite first-hitting time `seqFirstHit N X α` under the null distribution `P`, since Ville's
inequality bounds `P(seqFirstHit N X α ≠ ⊤) ≤ α < 1`. -/
theorem not_ae_ne_top_seqFirstHit_of_lt_one
    {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝓧] {P : Measure Ω} [IsProbabilityMeasure P]
    (N : ℕ → 𝓧 → ℝ) (X : ℕ → Ω → 𝓧) (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hN : ∀ i, Measurable (N i)) (hE : ∀ i, IsEVariable (fun ω ↦ N i (X i ω)) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ¬ (∀ᵐ ω ∂P, seqFirstHit N X α ω ≠ ⊤) := by
  intro hfin
  have h1 : P.real {ω | ∃ n : ℕ, 1 / α ≤ seqProdEVar N X n ω} = 1 := by
    have hae : ∀ᵐ ω ∂P, ω ∈ {ω | ∃ n : ℕ, 1 / α ≤ seqProdEVar N X n ω} :=
      hfin.mono fun ω hω ↦ (seqFirstHit_ne_top_iff N X α ω).mp hω
    have heq : P {ω | ∃ n : ℕ, 1 / α ≤ seqProdEVar N X n ω} = 1 := by
      rw [← measure_univ (μ := P)]
      exact measure_congr (ae_eq_univ.mpr hae)
    rw [measureReal_def, heq, ENNReal.toReal_one]
  have hle := measureReal_exists_one_div_le_seqProdEVar N X hX hInd hN hE hα0
  linarith

end FirstHittingAndVille

section ParametricSequential

variable {Θ Λ Ω 𝓧 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧]

/-- Under a parametric sampling family `P : Θ → Measure Ω`, if for every null parameter `θ` with
`Ψ θ = ψ₀` the measure `P θ` is a probability measure making `X` mutually independent and each
`ω ↦ N i (X i ω)` an e-variable, then `seqProdEVar N X n` is a null e-variable for `Ψ θ = ψ₀`
at every horizon `n : ℕ`. -/
theorem isNullEVariable_seqProdEVar (P : Θ → Measure Ω) (Ψ : Θ → Λ) (ψ₀ : Λ)
    (N : ℕ → 𝓧 → ℝ) (X : ℕ → Ω → 𝓧) (hX : ∀ i, Measurable (X i)) (hN : ∀ i, Measurable (N i))
    (hProb : ∀ θ, Ψ θ = ψ₀ → IsProbabilityMeasure (P θ))
    (hInd : ∀ θ, Ψ θ = ψ₀ → iIndepFun X (P θ))
    (hE : ∀ i, IsNullEVariable P Ψ ψ₀ (fun ω ↦ N i (X i ω))) (n : ℕ) :
    IsNullEVariable P Ψ ψ₀ (seqProdEVar N X n) := by
  intro θ hθ
  have instProb : IsProbabilityMeasure (P θ) := hProb θ hθ
  exact isEVariable_seqProdEVar N X hX (hInd θ hθ) hN (fun i ↦ (hE i).isEVariable hθ) n

/-- Under a parametric sampling family `P : Θ → Measure Ω`, stopping `seqProdEVar N X` at an
`obsPrefixFiltration X hX`-stopping time `S` that is `P θ`-almost surely finite under `Ψ θ = ψ₀`
yields a null e-variable for `Ψ θ = ψ₀`. -/
theorem isNullEVariable_stoppedValue_seqProdEVar (P : Θ → Measure Ω) (Ψ : Θ → Λ) (ψ₀ : Λ)
    (N : ℕ → 𝓧 → ℝ) (X : ℕ → Ω → 𝓧) (hX : ∀ i, Measurable (X i)) (hN : ∀ i, Measurable (N i))
    (hProb : ∀ θ, Ψ θ = ψ₀ → IsProbabilityMeasure (P θ))
    (hInd : ∀ θ, Ψ θ = ψ₀ → iIndepFun X (P θ))
    (hE : ∀ i, IsNullEVariable P Ψ ψ₀ (fun ω ↦ N i (X i ω)))
    {S : Ω → WithTop ℕ} (hS : IsStoppingTime (obsPrefixFiltration X hX) S)
    (hfin : ∀ θ, Ψ θ = ψ₀ → ∀ᵐ ω ∂(P θ), S ω ≠ ⊤) :
    IsNullEVariable P Ψ ψ₀ (stoppedValue (seqProdEVar N X) S) := by
  intro θ hθ
  have instProb : IsProbabilityMeasure (P θ) := hProb θ hθ
  exact isEVariable_stoppedValue_seqProdEVar N X hX (hInd θ hθ) hN
    (fun i ↦ (hE i).isEVariable hθ) hS (hfin θ hθ)

/-- Parametric anytime-valid Ville bound for a sequential product of null e-variables: whenever
`Ψ θ = ψ₀` and `0 < α`, `(P θ).real {ω | ∃ n, 1 / α ≤ seqProdEVar N X n ω} ≤ α`. -/
theorem measureReal_exists_one_div_le_seqProdEVar_null (P : Θ → Measure Ω) (Ψ : Θ → Λ)
    (ψ₀ : Λ) (N : ℕ → 𝓧 → ℝ) (X : ℕ → Ω → 𝓧) (hX : ∀ i, Measurable (X i))
    (hN : ∀ i, Measurable (N i)) (hProb : ∀ θ, Ψ θ = ψ₀ → IsProbabilityMeasure (P θ))
    (hInd : ∀ θ, Ψ θ = ψ₀ → iIndepFun X (P θ))
    (hE : ∀ i, IsNullEVariable P Ψ ψ₀ (fun ω ↦ N i (X i ω))) {θ : Θ} (hθ : Ψ θ = ψ₀)
    {α : ℝ} (hα : 0 < α) :
    (P θ).real {ω | ∃ n : ℕ, 1 / α ≤ seqProdEVar N X n ω} ≤ α := by
  have instProb : IsProbabilityMeasure (P θ) := hProb θ hθ
  exact measureReal_exists_one_div_le_seqProdEVar N X hX (hInd θ hθ) hN
    (fun i ↦ (hE i).isEVariable hθ) hα

end ParametricSequential

end SequentialEVariables

/-! ### 4. Instantiation on Sequential Location Normal Batches -/

section LocationNormalStream

/-- The infinite i.i.d. product sampling measure over sequential batches of size `k` from the
location normal model `N(μ, σ₀²)`. -/
def iidNormalBatchStream (k : ℕ) (μ σ₀ : ℝ) : Measure (ℕ → Fin k → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ iidNormalSample k μ σ₀)

/-- Definitional unfolding of `Papers.arxiv_2406_05843.iidNormalBatchStream`. -/
theorem iidNormalBatchStream_def (k : ℕ) (μ σ₀ : ℝ) :
    iidNormalBatchStream k μ σ₀ = Measure.infinitePi (fun _ : ℕ ↦ iidNormalSample k μ σ₀) :=
  rfl

private lemma isProbabilityMeasure_iidNormalBatchStream (k : ℕ) (μ σ₀ : ℝ) :
    IsProbabilityMeasure (iidNormalBatchStream k μ σ₀) := by
  rw [iidNormalBatchStream_def]
  infer_instance

private lemma iIndepFun_eval_iidNormalBatchStream (k : ℕ) (μ σ₀ : ℝ) :
    iIndepFun (fun (i : ℕ) (ω : ℕ → Fin k → ℝ) ↦ ω i) (iidNormalBatchStream k μ σ₀) := by
  rw [iidNormalBatchStream_def]
  exact iIndepFun_infinitePi (X := fun (_ : ℕ) (x : Fin k → ℝ) ↦ x) fun _ ↦ measurable_id

private lemma isEVariable_locationNormalEVar_eval {k : ℕ} (hk : 0 < k) {σ₀ : ℝ} (hσ : 0 < σ₀)
    (μ₀ : ℝ) {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (i : ℕ) :
    IsEVariable (fun ω : ℕ → Fin k → ℝ ↦ locationNormalEVar k σ₀ μ₀ a (ω i))
      (iidNormalBatchStream k μ₀ σ₀) := by
  have hlaw : HasLaw (fun ω : ℕ → Fin k → ℝ ↦ ω i) (iidNormalSample k μ₀ σ₀)
      (iidNormalBatchStream k μ₀ σ₀) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ iidNormalSample k μ₀ σ₀) i).hasLaw
  have hE := isEVariable_locationNormalEVar hk hσ μ₀ ha
  refine ⟨hlaw.integrable_fun_comp hE.integrable, ?_, ?_⟩
  · exact Eventually.of_forall fun ω ↦ locationNormalEVar_nonneg k σ₀ μ₀ ha.1.le (ω i)
  · have heq :
        ∫ ω, locationNormalEVar k σ₀ μ₀ a (ω i) ∂(iidNormalBatchStream k μ₀ σ₀) =
          ∫ x, locationNormalEVar k σ₀ μ₀ a x ∂(iidNormalSample k μ₀ σ₀) :=
      hlaw.integral_comp (measurable_locationNormalEVar k σ₀ μ₀ a).aestronglyMeasurable
    rw [heq]
    exact hE.integral_le_one

/-- On sequential i.i.d. batches of size `k > 0` from `iidNormalSample k μ₀ σ₀`, the product of
location normal e-variables forms a test supermartingale under `H₀ : μ = μ₀`. -/
theorem isTestSupermartingale_seqProdEVar_locationNormal {k : ℕ} (hk : 0 < k) {σ₀ : ℝ}
    (hσ : 0 < σ₀) (μ₀ : ℝ) {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    IsTestSupermartingale
      (seqProdEVar (fun _ ↦ locationNormalEVar k σ₀ μ₀ a) (fun i ω ↦ ω i))
      (obsPrefixFiltration (fun i (ω : ℕ → Fin k → ℝ) ↦ ω i) measurable_pi_apply)
      (iidNormalBatchStream k μ₀ σ₀) := by
  have instProb := isProbabilityMeasure_iidNormalBatchStream k μ₀ σ₀
  exact isTestSupermartingale_seqProdEVar
    (fun _ ↦ locationNormalEVar k σ₀ μ₀ a) (fun i (ω : ℕ → Fin k → ℝ) ↦ ω i)
    measurable_pi_apply (iIndepFun_eval_iidNormalBatchStream k μ₀ σ₀)
    (fun _ ↦ measurable_locationNormalEVar k σ₀ μ₀ a)
    (isEVariable_locationNormalEVar_eval hk hσ μ₀ ha)

/-- On sequential i.i.d. batches of size `k > 0` from `iidNormalSample k μ₀ σ₀`, the product of
location normal e-variables forms an e-process under `H₀ : μ = μ₀`. -/
theorem isEProcess_seqProdEVar_locationNormal {k : ℕ} (hk : 0 < k) {σ₀ : ℝ}
    (hσ : 0 < σ₀) (μ₀ : ℝ) {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    IsEProcess
      (seqProdEVar (fun _ ↦ locationNormalEVar k σ₀ μ₀ a) (fun i ω ↦ ω i))
      (obsPrefixFiltration (fun i (ω : ℕ → Fin k → ℝ) ↦ ω i) measurable_pi_apply)
      (iidNormalBatchStream k μ₀ σ₀) := by
  have instProb := isProbabilityMeasure_iidNormalBatchStream k μ₀ σ₀
  exact isEProcess_seqProdEVar
    (fun _ ↦ locationNormalEVar k σ₀ μ₀ a) (fun i (ω : ℕ → Fin k → ℝ) ↦ ω i)
    measurable_pi_apply (iIndepFun_eval_iidNormalBatchStream k μ₀ σ₀)
    (fun _ ↦ measurable_locationNormalEVar k σ₀ μ₀ a)
    (isEVariable_locationNormalEVar_eval hk hσ μ₀ ha)

/-- Stopping the sequential location normal product e-process at any almost surely finite stopping
time `S` yields an e-variable under `iidNormalBatchStream k μ₀ σ₀`. -/
theorem isEVariable_stoppedValue_seqProdEVar_locationNormal {k : ℕ} (hk : 0 < k) {σ₀ : ℝ}
    (hσ : 0 < σ₀) (μ₀ : ℝ) {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    {S : (ℕ → Fin k → ℝ) → WithTop ℕ}
    (hS : IsStoppingTime
      (obsPrefixFiltration (fun i (ω : ℕ → Fin k → ℝ) ↦ ω i) measurable_pi_apply) S)
    (hfin : ∀ᵐ ω ∂(iidNormalBatchStream k μ₀ σ₀), S ω ≠ ⊤) :
    IsEVariable
      (stoppedValue (seqProdEVar (fun _ ↦ locationNormalEVar k σ₀ μ₀ a) (fun i ω ↦ ω i)) S)
      (iidNormalBatchStream k μ₀ σ₀) :=
  (isEProcess_seqProdEVar_locationNormal hk hσ μ₀ ha).isEVariable_stoppedValue_of_ae_ne_top hS hfin

/-- Truncated first-hitting stopping time instantiation on sequential location normal batches:
stopping `seqProdEVar` at `fun ω ↦ min (seqFirstHit ... ω) m` yields a genuine non-constant
e-variable under `iidNormalBatchStream k μ₀ σ₀`. -/
theorem isEVariable_stoppedValue_min_seqFirstHit_locationNormal {k : ℕ} (hk : 0 < k) {σ₀ : ℝ}
    (hσ : 0 < σ₀) (μ₀ : ℝ) {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (α : ℝ) (m : ℕ) :
    IsEVariable
      (stoppedValue (seqProdEVar (fun _ ↦ locationNormalEVar k σ₀ μ₀ a) (fun i ω ↦ ω i))
        (fun ω ↦ min (seqFirstHit (fun _ ↦ locationNormalEVar k σ₀ μ₀ a)
          (fun i ω ↦ ω i) α ω) m))
      (iidNormalBatchStream k μ₀ σ₀) := by
  refine isEVariable_stoppedValue_seqProdEVar_locationNormal hk hσ μ₀ ha ?_ ?_
  · exact (isStoppingTime_seqFirstHit (fun _ ↦ locationNormalEVar k σ₀ μ₀ a)
      (fun i (ω : ℕ → Fin k → ℝ) ↦ ω i) measurable_pi_apply
      (fun _ ↦ measurable_locationNormalEVar k σ₀ μ₀ a) α).min_const m
  · exact Eventually.of_forall fun ω ↦ ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)

/-- Anytime-valid Ville error control for sequential location normal batch testing under
`H₀ : μ = μ₀`: for every `0 < α`,
`(iidNormalBatchStream k μ₀ σ₀).real {ω | ∃ n, 1 / α ≤ seqProdEVar ... n ω} ≤ α`. -/
theorem measureReal_exists_one_div_le_seqProdEVar_locationNormal {k : ℕ} (hk : 0 < k) {σ₀ : ℝ}
    (hσ : 0 < σ₀) (μ₀ : ℝ) {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) {α : ℝ} (hα : 0 < α) :
    (iidNormalBatchStream k μ₀ σ₀).real
      {ω | ∃ n : ℕ, 1 / α ≤
        seqProdEVar (fun _ ↦ locationNormalEVar k σ₀ μ₀ a) (fun i ω ↦ ω i) n ω} ≤ α :=
  (isEProcess_seqProdEVar_locationNormal hk hσ μ₀ ha).measureReal_exists_one_div_le hα

/-- Concrete location-normal batch witness showing `seqFirstHit ... α` cannot be almost surely
finite under `iidNormalBatchStream k μ₀ σ₀` when `α ∈ (0, 1)`. -/
theorem not_ae_ne_top_seqFirstHit_locationNormal {k : ℕ} (hk : 0 < k) {σ₀ : ℝ}
    (hσ : 0 < σ₀) (μ₀ : ℝ) {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ¬ (∀ᵐ ω ∂(iidNormalBatchStream k μ₀ σ₀),
      seqFirstHit (fun _ ↦ locationNormalEVar k σ₀ μ₀ a) (fun i ω ↦ ω i) α ω ≠ ⊤) := by
  have instProb := isProbabilityMeasure_iidNormalBatchStream k μ₀ σ₀
  exact not_ae_ne_top_seqFirstHit_of_lt_one (fun _ ↦ locationNormalEVar k σ₀ μ₀ a)
    (fun i (ω : ℕ → Fin k → ℝ) ↦ ω i) measurable_pi_apply
    (iIndepFun_eval_iidNormalBatchStream k μ₀ σ₀)
    (fun _ ↦ measurable_locationNormalEVar k σ₀ μ₀ a)
    (isEVariable_locationNormalEVar_eval hk hσ μ₀ ha) hα0 hα1

end LocationNormalStream

end Papers.arxiv_2406_05843

end
