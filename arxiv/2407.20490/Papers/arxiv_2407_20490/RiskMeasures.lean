module

public import PaperLib.Probability.Decision.RiskMeasure
public import TauCeti.Probability.Distributions.Beta.Quantile

/-!
# Tail Risk Measures, Conditional Tail Expectation, and Beta CVaR

This module formalizes the risk-measure foundations for predictive digital twins in Section 3.2
(`\label{sec:risk}`) of Tezzele, Carr, Topcu, and Willcox (`arXiv:2407.20490`). It bridges the
paper's $(1 - \alpha)$-quantile parameterization of Value-at-Risk ($\mathrm{VaR}_{1-\alpha}$) and
Conditional Value-at-Risk ($\mathrm{CVaR}_{1-\alpha}$) to `ProbabilityTheory.valueAtRisk` and
`ProbabilityTheory.expectedShortfall`, proves the conditional tail expectation identity for
continuous laws, establishes coherence of $\mathrm{CVaR}$ alongside non-coherence of
$\mathrm{VaR}$, and derives the closed-form Beta $\mathrm{CVaR}$ formula and strict
mode–mean–quantile–$\mathrm{CVaR}$ orderings.

## Main declarations

* `Papers.arxiv_2407_20490.rvValueAtRisk_one_sub_eq_sInf`: infimum characterization of
  $\mathrm{VaR}_{1-\alpha}(Q)$ for any a.e. measurable real random variable.
* `Papers.arxiv_2407_20490.expectedShortfall_one_sub_eq_inv_mul_setIntegral`,
  `Papers.arxiv_2407_20490.expectedShortfall_one_sub_eq_inv_mul_intervalIntegral`,
  `Papers.arxiv_2407_20490.rvExpectedShortfall_one_sub_eq_inv_mul_intervalIntegral`:
  $(1 - \alpha)$ tail-average integral representations of $\mathrm{CVaR}_{1-\alpha}$.
* `Papers.arxiv_2407_20490.measure_singleton_eq_zero_of_continuous_cdf`,
  `Papers.arxiv_2407_20490.measureReal_Ici_valueAtRisk_one_sub`,
  `Papers.arxiv_2407_20490.expectedShortfall_one_sub_eq_inv_mul_setIntegral_Ici`,
  `Papers.arxiv_2407_20490.expectedShortfall_one_sub_eq_cond_integral`,
  `Papers.arxiv_2407_20490.measureReal_rvValueAtRisk_one_sub_le`,
  `Papers.arxiv_2407_20490.rvExpectedShortfall_one_sub_eq_inv_mul_setIntegral`,
  `Papers.arxiv_2407_20490.rvExpectedShortfall_one_sub_eq_cond_integral`: upper-tail probability
  mass and conditional expectation identities $\mathrm{CVaR}_{1-\alpha}(Q) = \mathbb{E}[Q \mid
  Q \ge \mathrm{VaR}_{1-\alpha}(Q)]$ for continuous distributions.
* `Papers.arxiv_2407_20490.expectedShortfall_one_sub_one`,
  `Papers.arxiv_2407_20490.rvExpectedShortfall_one_sub_one`,
  `Papers.arxiv_2407_20490.ereal_sInf_le_expectedShortfall_one_sub`: boundary identity at
  $\alpha = 1$ and extended-real $\mathrm{VaR}_{1-\alpha} \le \mathrm{CVaR}_{1-\alpha}$ on
  $(0, 1]$.
* `Papers.arxiv_2407_20490.isCoherentRiskMeasure_l1ExpectedShortfall_one_sub`,
  `Papers.arxiv_2407_20490.not_isCoherentRiskMeasure_rvValueAtRisk_one_sub_half`,
  `Papers.arxiv_2407_20490.valueAtRisk_one_sub_le_expectedShortfall_one_sub`,
  `Papers.arxiv_2407_20490.rvValueAtRisk_one_sub_le_rvExpectedShortfall_one_sub`,
  `Papers.arxiv_2407_20490.valueAtRisk_one_sub_lt_expectedShortfall_one_sub`,
  `Papers.arxiv_2407_20490.integral_lt_expectedShortfall_one_sub`: coherence of $\mathrm{CVaR}$,
  non-coherence of $\mathrm{VaR}_{1/2}$, and (strict) $\mathrm{VaR}$/mean–$\mathrm{CVaR}$
  inequalities.
* `Papers.arxiv_2407_20490.expectedShortfall_one_sub_betaMeasure_eq`,
  `Papers.arxiv_2407_20490.valueAtRisk_one_sub_betaMeasure_mem_Ioo`,
  `Papers.arxiv_2407_20490.expectedShortfall_one_sub_betaMeasure_mem_Ioo`,
  `Papers.arxiv_2407_20490.valueAtRisk_one_sub_lt_expectedShortfall_one_sub_betaMeasure`,
  `Papers.arxiv_2407_20490.mean_lt_expectedShortfall_one_sub_betaMeasure`,
  `Papers.arxiv_2407_20490.mode_lt_expectedShortfall_one_sub_betaMeasure`: closed-form Beta
  $\mathrm{CVaR}$ formula, interior range $(0, 1)$, and strict mode, mean, and $\mathrm{VaR}$
  bounds below $\mathrm{CVaR}$ for $\mathcal{B}e(a, b)$.

## Source correspondence

* Section 3.2 (`\label{sec:risk}`, `arXiv:2407.20490`):
  - Value-at-Risk infimum definition: `Papers.arxiv_2407_20490.rvValueAtRisk_one_sub_eq_sInf`.
  - Conditional Value-at-Risk integral and conditional expectation identities:
    `Papers.arxiv_2407_20490.expectedShortfall_one_sub_eq_inv_mul_setIntegral`,
    `Papers.arxiv_2407_20490.expectedShortfall_one_sub_eq_inv_mul_intervalIntegral`,
    `Papers.arxiv_2407_20490.rvExpectedShortfall_one_sub_eq_inv_mul_intervalIntegral`,
    `Papers.arxiv_2407_20490.measure_singleton_eq_zero_of_continuous_cdf`,
    `Papers.arxiv_2407_20490.measureReal_Ici_valueAtRisk_one_sub`,
    `Papers.arxiv_2407_20490.expectedShortfall_one_sub_eq_inv_mul_setIntegral_Ici`,
    `Papers.arxiv_2407_20490.expectedShortfall_one_sub_eq_cond_integral`,
    `Papers.arxiv_2407_20490.measureReal_rvValueAtRisk_one_sub_le`,
    `Papers.arxiv_2407_20490.rvExpectedShortfall_one_sub_eq_inv_mul_setIntegral`,
    `Papers.arxiv_2407_20490.rvExpectedShortfall_one_sub_eq_cond_integral`,
    `Papers.arxiv_2407_20490.expectedShortfall_one_sub_one`,
    `Papers.arxiv_2407_20490.rvExpectedShortfall_one_sub_one`.
  - Coherence of $\mathrm{CVaR}$, non-coherence of $\mathrm{VaR}$, and
    $\mathrm{VaR}_{1-\alpha} \le \mathrm{CVaR}_{1-\alpha}$:
    `Papers.arxiv_2407_20490.isCoherentRiskMeasure_l1ExpectedShortfall_one_sub`,
    `Papers.arxiv_2407_20490.not_isCoherentRiskMeasure_rvValueAtRisk_one_sub_half`,
    `Papers.arxiv_2407_20490.valueAtRisk_one_sub_le_expectedShortfall_one_sub`,
    `Papers.arxiv_2407_20490.rvValueAtRisk_one_sub_le_rvExpectedShortfall_one_sub`,
    `Papers.arxiv_2407_20490.ereal_sInf_le_expectedShortfall_one_sub`.
  - Beta-distribution specialization (`\label{fig:risk_measures}`, `\label{eq:betamode}`):
    `Papers.arxiv_2407_20490.expectedShortfall_one_sub_betaMeasure_eq`,
    `Papers.arxiv_2407_20490.valueAtRisk_one_sub_betaMeasure_mem_Ioo`,
    `Papers.arxiv_2407_20490.expectedShortfall_one_sub_betaMeasure_mem_Ioo`,
    `Papers.arxiv_2407_20490.valueAtRisk_one_sub_lt_expectedShortfall_one_sub_betaMeasure`,
    `Papers.arxiv_2407_20490.mean_lt_expectedShortfall_one_sub_betaMeasure`,
    `Papers.arxiv_2407_20490.mode_lt_expectedShortfall_one_sub_betaMeasure`.
-/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ProbabilityTheory

namespace Papers.arxiv_2407_20490

/-! ### $(1 - \alpha)$-parameterized Value-at-Risk and Conditional Value-at-Risk -/

section OneSubFormulas

/-- Infimum characterization of `rvValueAtRisk P (1 - α) Q` in terms of the cumulative
probabilities `P.real {ω | Q ω ≤ t}`, for any probability measure `P` and a.e. measurable `Q`. -/
theorem rvValueAtRisk_one_sub_eq_sInf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Q : Ω → ℝ} (hQ : AEMeasurable Q P) (α : ℝ) :
    rvValueAtRisk P (1 - α) Q = sInf {t : ℝ | 1 - α ≤ P.real {ω | Q ω ≤ t}} := by
  rw [rvValueAtRisk_apply, valueAtRisk_apply, Measure.quantile_def]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, Measure.cdf_map P Q hQ t]
  rfl

/-- Interval-integral tail average representation of `expectedShortfall μ (1 - α)` for
`α ∈ Set.Ioc 0 1`. -/
theorem expectedShortfall_one_sub_eq_inv_mul_intervalIntegral (μ : Measure ℝ) {α : ℝ}
    (hα : α ∈ Set.Ioc 0 1) :
    expectedShortfall μ (1 - α) = α⁻¹ * ∫ t in (0 : ℝ)..α, valueAtRisk μ (1 - t) := by
  rw [expectedShortfall_apply, sub_sub_cancel]
  congr 1
  simp_rw [valueAtRisk_apply]
  rw [intervalIntegral.integral_comp_sub_left (fun u ↦ μ.quantile u) (1 : ℝ), sub_zero,
    intervalIntegral.integral_of_le (sub_le_self 1 hα.1.le), integral_Ioc_eq_integral_Ioo]

/-- Open-interval set-integral tail average representation of `expectedShortfall μ (1 - α)` for
`α ∈ Set.Ioc 0 1`. -/
theorem expectedShortfall_one_sub_eq_inv_mul_setIntegral (μ : Measure ℝ) {α : ℝ}
    (hα : α ∈ Set.Ioc 0 1) :
    expectedShortfall μ (1 - α) = α⁻¹ * ∫ t in Set.Ioo 0 α, valueAtRisk μ (1 - t) := by
  rw [expectedShortfall_one_sub_eq_inv_mul_intervalIntegral μ hα,
    intervalIntegral.integral_of_le hα.1.le, integral_Ioc_eq_integral_Ioo]

/-- Interval-integral tail average representation of `rvExpectedShortfall P (1 - α) Q` for
`α ∈ Set.Ioc 0 1`. -/
theorem rvExpectedShortfall_one_sub_eq_inv_mul_intervalIntegral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (Q : Ω → ℝ) :
    rvExpectedShortfall P (1 - α) Q = α⁻¹ * ∫ t in (0 : ℝ)..α, rvValueAtRisk P (1 - t) Q := by
  simpa only [rvExpectedShortfall_apply, rvValueAtRisk_apply] using
    expectedShortfall_one_sub_eq_inv_mul_intervalIntegral (P.map Q) hα

end OneSubFormulas

/-! ### Conditional tail expectation for continuous laws and boundary $\alpha = 1$ -/

section ContinuousLaws

/-- A real probability measure with continuous cumulative distribution function assigns mass zero
to every singleton. -/
theorem measure_singleton_eq_zero_of_continuous_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) (x : ℝ) : μ {x} = 0 :=
  (Measure.continuousAt_cdf_iff μ x).mp hcont.continuousAt

/-- For a probability law `μ` with continuous cdf and `α ∈ Set.Ioo 0 1`, the upper tail
`Set.Ici (valueAtRisk μ (1 - α))` has probability mass `α`. -/
theorem measureReal_Ici_valueAtRisk_one_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    μ.real (Set.Ici (valueAtRisk μ (1 - α))) = α := by
  have h1α : 1 - α ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  rw [← measureReal_congr
      (Ioi_ae_eq_Ici' (measure_singleton_eq_zero_of_continuous_cdf hcont _)),
    Measure.measureReal_Ioi_eq_one_sub_cdf, valueAtRisk_apply,
    Measure.cdf_quantile μ hcont h1α.1 h1α.2, sub_sub_cancel]

/-- For an integrable probability law `μ` with continuous cdf and `α ∈ Set.Ioo 0 1`,
`expectedShortfall μ (1 - α)` equals `α⁻¹` times the integral over the upper tail
`Set.Ici (valueAtRisk μ (1 - α))`. -/
theorem expectedShortfall_one_sub_eq_inv_mul_setIntegral_Ici {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) (hcont : Continuous (cdf μ)) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) :
    expectedShortfall μ (1 - α) = α⁻¹ * ∫ x in Set.Ici (valueAtRisk μ (1 - α)), x ∂μ := by
  have h1α : 1 - α ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  set v := valueAtRisk μ (1 - α)
  have hru := (rockafellarUryasevObj_valueAtRisk hμ h1α).symm
  rw [rockafellarUryasevObj_apply, sub_sub_cancel] at hru
  have hind : (fun x : ℝ ↦ max (x - v) 0) = (Set.Ici v).indicator (fun x ↦ x - v) := by
    ext x
    by_cases hx : v ≤ x
    · simp [Set.indicator_of_mem, hx]
    · simp [Set.indicator_of_notMem, hx, le_of_lt (not_le.mp hx)]
  have hμx : Integrable (fun x : ℝ ↦ x) μ := hμ
  rw [hind, integral_indicator measurableSet_Ici,
    integral_sub hμx.integrableOn integrableOn_const, setIntegral_const, smul_eq_mul,
    measureReal_Ici_valueAtRisk_one_sub hcont hα] at hru
  rw [hru, mul_sub, inv_mul_cancel_left₀ hα.1.ne', add_sub_cancel]

/-- For an integrable probability law `μ` with continuous cdf and `α ∈ Set.Ioo 0 1`,
`expectedShortfall μ (1 - α)` equals the expectation under the conditional law
`μ[|Set.Ici (valueAtRisk μ (1 - α))]`. -/
theorem expectedShortfall_one_sub_eq_cond_integral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (hcont : Continuous (cdf μ)) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    expectedShortfall μ (1 - α) = ∫ x, x ∂(μ[|Set.Ici (valueAtRisk μ (1 - α))]) := by
  rw [expectedShortfall_one_sub_eq_inv_mul_setIntegral_Ici hμ hcont hα, ProbabilityTheory.cond,
    integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
    measureReal_Ici_valueAtRisk_one_sub hcont hα, smul_eq_mul]

/-- For a real random variable `Q` whose pushforward law `P.map Q` has continuous cdf and
`α ∈ Set.Ioo 0 1`, the tail event `{ω | rvValueAtRisk P (1 - α) Q ≤ Q ω}` has probability `α`. -/
theorem measureReal_rvValueAtRisk_one_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Q : Ω → ℝ} (hQ : AEMeasurable Q P)
    (hcont : Continuous (cdf (P.map Q))) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    P.real {ω | rvValueAtRisk P (1 - α) Q ≤ Q ω} = α := by
  have : IsProbabilityMeasure (P.map Q) := (Measure.isProbabilityMeasure_map_iff hQ).mpr ‹_›
  have hpre : {ω | rvValueAtRisk P (1 - α) Q ≤ Q ω} =
      Q ⁻¹' Set.Ici (valueAtRisk (P.map Q) (1 - α)) := by
    ext ω; simp [rvValueAtRisk_apply]
  rw [hpre, ← map_measureReal_apply_of_aemeasurable hQ measurableSet_Ici]
  exact measureReal_Ici_valueAtRisk_one_sub hcont hα

/-- For an integrable random variable `Q` whose law `P.map Q` has continuous cdf and
`α ∈ Set.Ioo 0 1`, `rvExpectedShortfall P (1 - α) Q` equals `α⁻¹` times the set integral of `Q`
over `{ω | rvValueAtRisk P (1 - α) Q ≤ Q ω}`. -/
theorem rvExpectedShortfall_one_sub_eq_inv_mul_setIntegral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Ω → ℝ} (hQ : Integrable Q P)
    (hcont : Continuous (cdf (P.map Q))) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    rvExpectedShortfall P (1 - α) Q =
      α⁻¹ * ∫ ω in {ω | rvValueAtRisk P (1 - α) Q ≤ Q ω}, Q ω ∂P := by
  have : IsProbabilityMeasure (P.map Q) :=
    (Measure.isProbabilityMeasure_map_iff hQ.aemeasurable).mpr ‹_›
  have hmap : Integrable id (P.map Q) :=
    (integrable_map_measure aestronglyMeasurable_id hQ.aemeasurable).mpr hQ
  set v := valueAtRisk (P.map Q) (1 - α)
  rw [rvExpectedShortfall_apply, expectedShortfall_one_sub_eq_inv_mul_setIntegral_Ici hmap hcont hα,
    ← integral_indicator measurableSet_Ici,
    integral_map hQ.aemeasurable
      (f := (Set.Ici v).indicator (fun x : ℝ ↦ x))
      (measurable_id.indicator measurableSet_Ici).aestronglyMeasurable]
  have hind : (fun ω ↦ (Set.Ici v).indicator (fun x : ℝ ↦ x) (Q ω)) =
      (Q ⁻¹' Set.Ici v).indicator Q := by
    ext ω
    by_cases hω : v ≤ Q ω <;> simp [hω]
  have hpre : Q ⁻¹' Set.Ici v = {ω | rvValueAtRisk P (1 - α) Q ≤ Q ω} := by
    ext ω; simp [v, rvValueAtRisk_apply]
  rw [hind,
    integral_indicator₀ (hQ.aemeasurable.nullMeasurableSet_preimage measurableSet_Ici), hpre]

/-- For an integrable random variable `Q` whose law `P.map Q` has continuous cdf and
`α ∈ Set.Ioo 0 1`, `rvExpectedShortfall P (1 - α) Q` equals the conditional expectation of `Q`
given `{ω | rvValueAtRisk P (1 - α) Q ≤ Q ω}`. -/
theorem rvExpectedShortfall_one_sub_eq_cond_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Ω → ℝ} (hQ : Integrable Q P)
    (hcont : Continuous (cdf (P.map Q))) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    rvExpectedShortfall P (1 - α) Q =
      ∫ ω, Q ω ∂(P[|{ω | rvValueAtRisk P (1 - α) Q ≤ Q ω}]) := by
  rw [rvExpectedShortfall_one_sub_eq_inv_mul_setIntegral hQ hcont hα, ProbabilityTheory.cond,
    integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
    measureReal_rvValueAtRisk_one_sub_le hQ.aemeasurable hcont hα, smul_eq_mul]

/-- At the boundary level `α = 1`, `expectedShortfall μ (1 - 1)` equals the mean `∫ x, x ∂μ`. -/
theorem expectedShortfall_one_sub_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    expectedShortfall μ (1 - 1) = ∫ x, x ∂μ := by
  rw [sub_self, expectedShortfall_zero]

/-- At the boundary level `α = 1`, `rvExpectedShortfall P (1 - 1) Q` equals the expectation
`∫ ω, Q ω ∂P` for any a.e. measurable `Q`. -/
theorem rvExpectedShortfall_one_sub_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Q : Ω → ℝ} (hQ : AEMeasurable Q P) :
    rvExpectedShortfall P (1 - 1) Q = ∫ ω, Q ω ∂P := by
  have : IsProbabilityMeasure (P.map Q) := (Measure.isProbabilityMeasure_map_iff hQ).mpr ‹_›
  rw [rvExpectedShortfall_apply, expectedShortfall_one_sub_one,
    integral_map hQ (f := fun x : ℝ ↦ x) aestronglyMeasurable_id]

/-- Extended-real lower bound comparing the `EReal` quantile infimum with
`expectedShortfall μ (1 - α)` across the entire half-open interval `α ∈ Set.Ioc 0 1` (handling
the boundary `α = 1`, where the `EReal` infimum is `⊥`). -/
theorem ereal_sInf_le_expectedShortfall_one_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {α : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    sInf ((fun t : ℝ ↦ (t : EReal)) '' {t : ℝ | 1 - α ≤ cdf μ t}) ≤
      (expectedShortfall μ (1 - α) : EReal) := by
  rcases hα.2.eq_or_lt with rfl | hα1
  · refine sInf_le ⟨expectedShortfall μ (1 - 1), ?_, rfl⟩
    simpa [Set.mem_ofPred_eq] using cdf_nonneg μ (expectedShortfall μ (1 - 1))
  · have h1α : 1 - α ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hα1, sub_lt_self 1 hα.1⟩
    have hmem : (valueAtRisk μ (1 - α) : EReal) ∈
        (fun t : ℝ ↦ (t : EReal)) '' {t : ℝ | 1 - α ≤ cdf μ t} :=
      ⟨valueAtRisk μ (1 - α),
        by simpa [Set.mem_ofPred_eq, valueAtRisk_apply] using Measure.le_cdf_quantile μ h1α.2,
        rfl⟩
    exact (sInf_le hmem).trans (EReal.coe_le_coe_iff.mpr (valueAtRisk_le_expectedShortfall hμ h1α))

end ContinuousLaws

/-! ### Coherence of CVaR, non-coherence of VaR, and VaR/mean–CVaR inequalities -/

section CoherenceAndOrder

private lemma setIntegral_Ioo_split {f : ℝ → ℝ} {a m b : ℝ} (ham : a ≤ m) (hmb : m < b)
    (hf : IntegrableOn f (Set.Ioo a b)) :
    ∫ u in Set.Ioo a b, f u = (∫ u in Set.Ioo a m, f u) + ∫ u in Set.Ioo m b, f u := by
  have hf₁ : IntegrableOn f (Set.Ioc a m) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo (μ := volume)).mpr
      (hf.mono_set (Set.Ioo_subset_Ioo le_rfl hmb.le))
  have hf₂ : IntegrableOn f (Set.Ioo m b) := hf.mono_set (Set.Ioo_subset_Ioo ham le_rfl)
  rw [← Set.Ioc_union_Ioo_eq_Ioo ham hmb,
    setIntegral_union
      (Set.disjoint_left.mpr fun _ (h₁ : _ ∈ Set.Ioc a m) (h₂ : _ ∈ Set.Ioo m b) ↦
        h₁.2.not_gt h₂.1)
      measurableSet_Ioo hf₁ hf₂,
    integral_Ioc_eq_integral_Ioo]

/-- On `Lp ℝ 1 P`, `l1ExpectedShortfall P (1 - α)` is a coherent risk measure for every
`α ∈ Set.Ioo 0 1`. -/
theorem isCoherentRiskMeasure_l1ExpectedShortfall_one_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    IsCoherentRiskMeasure (Lp.const 1 P (1 : ℝ)) (l1ExpectedShortfall P (1 - α)) :=
  isCoherentRiskMeasure_l1ExpectedShortfall ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩

/-- Value-at-Risk at level `1 - 1 / 2` on `Fin 3` with `uniformOn Set.univ` is not a coherent
risk measure, failing subadditivity. -/
theorem not_isCoherentRiskMeasure_rvValueAtRisk_one_sub_half :
    ¬ IsCoherentRiskMeasure (1 : Fin 3 → ℝ)
      (rvValueAtRisk (uniformOn (Set.univ : Set (Fin 3))) (1 - 1 / 2)) := by
  intro hcoh
  have hsub := hcoh.map_add_le (Set.indicator {0} 1) (Set.indicator {1} 1)
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf] at hsub
  exact rvValueAtRisk_add_gt_uniformOn_fin3.not_ge hsub

/-- For any integrable probability law `μ` and `α ∈ Set.Ioo 0 1`,
`valueAtRisk μ (1 - α) ≤ expectedShortfall μ (1 - α)`. -/
theorem valueAtRisk_one_sub_le_expectedShortfall_one_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    valueAtRisk μ (1 - α) ≤ expectedShortfall μ (1 - α) :=
  valueAtRisk_le_expectedShortfall hμ ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩

/-- For any integrable random variable `Q` and `α ∈ Set.Ioo 0 1`,
`rvValueAtRisk P (1 - α) Q ≤ rvExpectedShortfall P (1 - α) Q`. -/
theorem rvValueAtRisk_one_sub_le_rvExpectedShortfall_one_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Ω → ℝ} (hQ : Integrable Q P) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) :
    rvValueAtRisk P (1 - α) Q ≤ rvExpectedShortfall P (1 - α) Q := by
  have : IsProbabilityMeasure (P.map Q) :=
    (Measure.isProbabilityMeasure_map_iff hQ.aemeasurable).mpr ‹_›
  have hmap : Integrable id (P.map Q) :=
    (integrable_map_measure aestronglyMeasurable_id hQ.aemeasurable).mpr hQ
  rw [rvValueAtRisk_apply, rvExpectedShortfall_apply]
  exact valueAtRisk_one_sub_le_expectedShortfall_one_sub hmap hα

/-- For an integrable probability law `μ` with continuous cdf and `α ∈ Set.Ioo 0 1`, Value-at-Risk
is strictly smaller than Expected Shortfall:
`valueAtRisk μ (1 - α) < expectedShortfall μ (1 - α)`. -/
theorem valueAtRisk_one_sub_lt_expectedShortfall_one_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (hcont : Continuous (cdf μ)) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    valueAtRisk μ (1 - α) < expectedShortfall μ (1 - α) := by
  set β := 1 - α
  set m := (β + 1) / 2
  have hβ : β ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  have hβm : β < m := by dsimp [m]; linarith [hβ.2]
  have hm1 : m < 1 := by dsimp [m]; linarith [hβ.2]
  have hm : m ∈ Set.Ioo 0 1 := ⟨hβ.1.trans hβm, hm1⟩
  have hq : IntegrableOn μ.quantile (Set.Ioo 0 1) := (Measure.integrableOn_quantile_iff μ).mpr hμ
  have hqβ : IntegrableOn μ.quantile (Set.Ioo β 1) :=
    hq.mono_set (Set.Ioo_subset_Ioo hβ.1.le le_rfl)
  have hstrict : μ.quantile β < μ.quantile m := Measure.strictMonoOn_quantile μ hcont hβ hm hβm
  have hleft : (m - β) * μ.quantile β ≤ ∫ u in Set.Ioo β m, μ.quantile u := by
    calc (m - β) * μ.quantile β
        = ∫ _ in Set.Ioo β m, μ.quantile β := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioo,
            ENNReal.toReal_ofReal (sub_pos.mpr hβm).le, smul_eq_mul]
      _ ≤ ∫ u in Set.Ioo β m, μ.quantile u :=
          setIntegral_mono_on (integrableOn_const (by simp))
            (hqβ.mono_set (Set.Ioo_subset_Ioo le_rfl hm1.le)) measurableSet_Ioo fun u hu ↦
              Measure.monotoneOn_quantile μ hβ ⟨hβ.1.trans hu.1, hu.2.trans hm1⟩ hu.1.le
  have hright : (1 - m) * μ.quantile m ≤ ∫ u in Set.Ioo m 1, μ.quantile u := by
    calc (1 - m) * μ.quantile m
        = ∫ _ in Set.Ioo m 1, μ.quantile m := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioo,
            ENNReal.toReal_ofReal (sub_pos.mpr hm1).le, smul_eq_mul]
      _ ≤ ∫ u in Set.Ioo m 1, μ.quantile u :=
          setIntegral_mono_on (integrableOn_const (by simp))
            (hqβ.mono_set (Set.Ioo_subset_Ioo hβm.le le_rfl)) measurableSet_Ioo fun u hu ↦
              Measure.monotoneOn_quantile μ hm ⟨hm.1.trans hu.1, hu.2⟩ hu.1.le
  rw [valueAtRisk_apply, expectedShortfall_apply, show 1 - β = α by dsimp [β]; ring,
    lt_inv_mul_iff₀ hα.1, setIntegral_Ioo_split hβm.le hm1 hqβ]
  have hmul : (1 - m) * μ.quantile β < (1 - m) * μ.quantile m :=
    mul_lt_mul_of_pos_left hstrict (sub_pos.mpr hm1)
  have hsum : (m - β) + (1 - m) = α := by dsimp [β, m]; ring
  nlinarith

/-- For an integrable probability law `μ` with continuous cdf and `α ∈ Set.Ioo 0 1`, the mean is
strictly smaller than Expected Shortfall: `∫ x, x ∂μ < expectedShortfall μ (1 - α)`. -/
theorem integral_lt_expectedShortfall_one_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (hcont : Continuous (cdf μ)) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ∫ x, x ∂μ < expectedShortfall μ (1 - α) := by
  set β := 1 - α
  have hβ : β ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  have hq : IntegrableOn μ.quantile (Set.Ioo 0 1) := (Measure.integrableOn_quantile_iff μ).mpr hμ
  have hleft : ∫ u in Set.Ioo 0 β, μ.quantile u ≤ β * μ.quantile β := by
    calc ∫ u in Set.Ioo 0 β, μ.quantile u
        ≤ ∫ _ in Set.Ioo 0 β, μ.quantile β :=
          setIntegral_mono_on (hq.mono_set (Set.Ioo_subset_Ioo le_rfl hβ.2.le))
            (integrableOn_const (by simp)) measurableSet_Ioo fun u hu ↦
              Measure.monotoneOn_quantile μ ⟨hu.1, hu.2.trans hβ.2⟩ hβ hu.2.le
      _ = β * μ.quantile β := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal hβ.1.le, smul_eq_mul]
  have hright : ∫ u in Set.Ioo β 1, μ.quantile u = α * expectedShortfall μ β := by
    rw [expectedShortfall_apply, show 1 - β = α by dsimp [β]; ring, mul_inv_cancel_left₀ hα.1.ne']
  have hlt : μ.quantile β < expectedShortfall μ β := by
    rw [← valueAtRisk_apply]
    exact valueAtRisk_one_sub_lt_expectedShortfall_one_sub hμ hcont hα
  rw [← Measure.setIntegral_quantile_eq_integral μ, setIntegral_Ioo_split hβ.1.le hβ.2 hq,
    hright]
  have hβlt : β * μ.quantile β < β * expectedShortfall μ β := mul_lt_mul_of_pos_left hlt hβ.1
  have hsum : β + α = 1 := by dsimp [β]; ring
  nlinarith

end CoherenceAndOrder

/-! ### Specialization to Beta distributions $\mathcal{B}e(a, b)$ -/

section BetaSpecialization

private lemma integrable_id_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable id (betaMeasure a b) := by
  have h : Integrable (fun x : ℝ ↦ x ^ (1 : ℕ)) (betaMeasure a b) :=
    TauCeti.Probability.integrable_pow_betaMeasure ha hb 1
  exact h.congr (Filter.Eventually.of_forall fun x ↦ by simp)

/-- Closed-form Expected Shortfall formula for a Beta distribution `betaMeasure a b` (`0 < a`,
`0 < b`) at level `1 - α` (`α ∈ Set.Ioo 0 1`), expressed via the regularized incomplete Beta
function and its inverse. -/
theorem expectedShortfall_one_sub_betaMeasure_eq {a b α : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hα : α ∈ Set.Ioo 0 1) :
    expectedShortfall (betaMeasure a b) (1 - α) =
      a / (α * (a + b)) *
        (1 - TauCeti.regularizedIncompleteBeta (a + 1) b
          (TauCeti.inverseRegularizedIncompleteBeta a b (1 - α))) := by
  have : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  have ha1 : 0 < a + 1 := by linarith
  have : IsProbabilityMeasure (betaMeasure (a + 1) b) := isProbabilityMeasureBeta ha1 hb
  have hab : 0 < a + b := add_pos ha hb
  have h1α : 1 - α ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  set v := TauCeti.inverseRegularizedIncompleteBeta a b (1 - α)
  have hv : valueAtRisk (betaMeasure a b) (1 - α) = v := by
    rw [valueAtRisk_apply, TauCeti.Probability.quantile_betaMeasure ha hb h1α]
  rw [expectedShortfall_one_sub_eq_inv_mul_setIntegral_Ici (integrable_id_betaMeasure ha hb)
    (TauCeti.Probability.continuous_cdf_betaMeasure ha hb) hα, hv]
  have htail : ∫ x in Set.Ici v, x ∂(betaMeasure a b) =
      a / (a + b) * (1 - TauCeti.regularizedIncompleteBeta (a + 1) b v) := by
    rw [← integral_indicator measurableSet_Ici, TauCeti.Probability.integral_betaMeasure_eq ha hb]
    have hpt : (fun x ↦ betaPDFReal a b x • (Set.Ici v).indicator (fun y : ℝ ↦ y) x) =
        fun x ↦ (a / (a + b)) *
          (betaPDFReal (a + 1) b x • (Set.Ici v).indicator (1 : ℝ → ℝ) x) := by
      ext x
      by_cases hx : v ≤ x
      · have hx' : x ∈ Set.Ici v := hx
        rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx', Pi.one_apply, smul_eq_mul,
          smul_eq_mul, mul_one, TauCeti.Probability.betaPDFReal_add_one_left ha.ne' hab.ne']
        field_simp [ha.ne', hab.ne']
      · have hx' : x ∉ Set.Ici v := hx
        simp [Set.indicator_of_notMem, hx']
    rw [hpt, integral_const_mul, ← TauCeti.Probability.integral_betaMeasure_eq ha1 hb,
      integral_indicator_one measurableSet_Ici,
      ← measureReal_congr (Ioi_ae_eq_Ici' (measure_singleton_eq_zero_of_continuous_cdf
        (TauCeti.Probability.continuous_cdf_betaMeasure ha1 hb) v)),
      TauCeti.Probability.measureReal_Ioi_betaMeasure ha1 hb v]
  rw [htail]
  field_simp [hα.1.ne', hab.ne']

/-- For `0 < a`, `0 < b`, and `α ∈ Set.Ioo 0 1`, `valueAtRisk (betaMeasure a b) (1 - α)` lies in
the open unit interval `Set.Ioo 0 1`. -/
theorem valueAtRisk_one_sub_betaMeasure_mem_Ioo {a b α : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hα : α ∈ Set.Ioo 0 1) :
    valueAtRisk (betaMeasure a b) (1 - α) ∈ Set.Ioo 0 1 := by
  have h1α : 1 - α ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  rw [valueAtRisk_apply, TauCeti.Probability.quantile_betaMeasure ha hb h1α]
  exact TauCeti.inverseRegularizedIncompleteBeta_mem_Ioo ha hb h1α.1 h1α.2

/-- For `0 < a`, `0 < b`, and `α ∈ Set.Ioo 0 1`, Value-at-Risk of `betaMeasure a b` is strictly
smaller than its Expected Shortfall. -/
theorem valueAtRisk_one_sub_lt_expectedShortfall_one_sub_betaMeasure {a b α : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hα : α ∈ Set.Ioo 0 1) :
    valueAtRisk (betaMeasure a b) (1 - α) < expectedShortfall (betaMeasure a b) (1 - α) := by
  have : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  exact valueAtRisk_one_sub_lt_expectedShortfall_one_sub (integrable_id_betaMeasure ha hb)
    (TauCeti.Probability.continuous_cdf_betaMeasure ha hb) hα

/-- For `0 < a`, `0 < b`, and `α ∈ Set.Ioo 0 1`, `expectedShortfall (betaMeasure a b) (1 - α)` lies
in the open unit interval `Set.Ioo 0 1`. -/
theorem expectedShortfall_one_sub_betaMeasure_mem_Ioo {a b α : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hα : α ∈ Set.Ioo 0 1) :
    expectedShortfall (betaMeasure a b) (1 - α) ∈ Set.Ioo 0 1 := by
  have : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  refine ⟨(valueAtRisk_one_sub_betaMeasure_mem_Ioo ha hb hα).1.trans
    (valueAtRisk_one_sub_lt_expectedShortfall_one_sub_betaMeasure ha hb hα), ?_⟩
  set β := 1 - α
  set m := (β + 1) / 2
  have hβ : β ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  have hβm : β < m := by dsimp [m]; linarith [hβ.2]
  have hm1 : m < 1 := by dsimp [m]; linarith [hβ.2]
  have hm : m ∈ Set.Ioo 0 1 := ⟨hβ.1.trans hβm, hm1⟩
  have hq : IntegrableOn (betaMeasure a b).quantile (Set.Ioo 0 1) :=
    (Measure.integrableOn_quantile_iff (betaMeasure a b)).mpr (integrable_id_betaMeasure ha hb)
  have hqβ : IntegrableOn (betaMeasure a b).quantile (Set.Ioo β 1) :=
    hq.mono_set (Set.Ioo_subset_Ioo hβ.1.le le_rfl)
  have hqm_lt : (betaMeasure a b).quantile m < 1 := by
    rw [TauCeti.Probability.quantile_betaMeasure ha hb hm]
    exact (TauCeti.inverseRegularizedIncompleteBeta_mem_Ioo ha hb hm.1 hm.2).2
  have hleft : ∫ u in Set.Ioo β m, (betaMeasure a b).quantile u ≤
      (m - β) * (betaMeasure a b).quantile m := by
    calc ∫ u in Set.Ioo β m, (betaMeasure a b).quantile u
        ≤ ∫ _ in Set.Ioo β m, (betaMeasure a b).quantile m :=
          setIntegral_mono_on (hqβ.mono_set (Set.Ioo_subset_Ioo le_rfl hm1.le))
            (integrableOn_const (by simp)) measurableSet_Ioo fun u hu ↦
              Measure.monotoneOn_quantile _ ⟨hβ.1.trans hu.1, hu.2.trans hm1⟩ hm hu.2.le
      _ = (m - β) * (betaMeasure a b).quantile m := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioo,
            ENNReal.toReal_ofReal (sub_pos.mpr hβm).le, smul_eq_mul]
  have hright : ∫ u in Set.Ioo m 1, (betaMeasure a b).quantile u ≤ 1 - m := by
    calc ∫ u in Set.Ioo m 1, (betaMeasure a b).quantile u
        ≤ ∫ _ in Set.Ioo m 1, (1 : ℝ) :=
          setIntegral_mono_on (hqβ.mono_set (Set.Ioo_subset_Ioo hβm.le le_rfl))
            (integrableOn_const (by simp)) measurableSet_Ioo fun u hu ↦ by
              have hu' : u ∈ Set.Ioo 0 1 := ⟨hm.1.trans hu.1, hu.2⟩
              rw [TauCeti.Probability.quantile_betaMeasure ha hb hu']
              exact (TauCeti.inverseRegularizedIncompleteBeta_mem_Ioo ha hb hu'.1 hu'.2).2.le
      _ = 1 - m := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioo,
            ENNReal.toReal_ofReal (sub_pos.mpr hm1).le, smul_eq_mul, mul_one]
  rw [expectedShortfall_apply, show 1 - β = α by dsimp [β]; ring, inv_mul_lt_iff₀ hα.1, mul_one,
    setIntegral_Ioo_split hβm.le hm1 hqβ]
  have hmul : (m - β) * (betaMeasure a b).quantile m < (m - β) * 1 :=
    mul_lt_mul_of_pos_left hqm_lt (sub_pos.mpr hβm)
  have hsum : (m - β) + (1 - m) = α := by dsimp [β, m]; ring
  nlinarith

/-- For `0 < a`, `0 < b`, and `α ∈ Set.Ioo 0 1`, the Beta mean `a / (a + b)` is strictly smaller
than `expectedShortfall (betaMeasure a b) (1 - α)`. -/
theorem mean_lt_expectedShortfall_one_sub_betaMeasure {a b α : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hα : α ∈ Set.Ioo 0 1) :
    a / (a + b) < expectedShortfall (betaMeasure a b) (1 - α) := by
  have : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  rw [← TauCeti.Probability.integral_id_betaMeasure ha hb]
  exact integral_lt_expectedShortfall_one_sub (integrable_id_betaMeasure ha hb)
    (TauCeti.Probability.continuous_cdf_betaMeasure ha hb) hα

/-- For a right-skewed unimodal Beta distribution (`1 < a` and `a < b`) and `α ∈ Set.Ioo 0 1`,
the mode `(a - 1) / (a + b - 2)`, the mean `a / (a + b)`, and
`expectedShortfall (betaMeasure a b) (1 - α)` are strictly ordered. -/
theorem mode_lt_expectedShortfall_one_sub_betaMeasure {a b α : ℝ} (ha : 1 < a) (hab : a < b)
    (hα : α ∈ Set.Ioo 0 1) :
    (a - 1) / (a + b - 2) < a / (a + b) ∧
      a / (a + b) < expectedShortfall (betaMeasure a b) (1 - α) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  refine ⟨?_, mean_lt_expectedShortfall_one_sub_betaMeasure ha0 hb0 hα⟩
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

end BetaSpecialization

end Papers.arxiv_2407_20490
