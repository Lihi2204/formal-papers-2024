module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Flood, Sayed Mostafa, "Survey Data
   Integration for Distribution Function Estimation", arXiv:2409.14284,
   https://arxiv.org/abs/2409.14284. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.CDF
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Probability.Cdf
public import PaperLib.Probability.Cdf.Basic
public import PaperLib.Probability.Cdf.QuantileConvergence
public import PaperLib.Statistics.Causal.PotentialOutcome
public import PaperLib.Statistics.SurveySampling.HorvitzThompson

import PaperLib.Statistics.Nonparametric.EmpiricalCdf
import TauCeti.Probability.Independence.Conditional

/-!
# Definitions and Preliminary Results for Survey Data Integration in CDF and Quantile Estimation

This module formalizes the mathematical objects, selection conditions, estimators, variance
estimators, and foundational identities from Sections 1--4 of Flood and Mostafa,
*Survey Data Integration for Distribution Function Estimation* (`arXiv:2409.14284`), under standard
Lean axioms: finite-population CDF, mean, and quantiles; sampling design weights and
indicator-sum expectations; superpopulation location-scale model and estimating functions;
positivity, transportability, and ignorability selection conditions with Kim et al. (2021)
sufficiency and an MNAR counterexample; and proposed and alternative CDF, quantile, Woodruff,
RMSER, and bootstrap variance estimators.

## Main declarations

* `Papers.arxiv_2409_14284.popCdf`, `Papers.arxiv_2409_14284.popMean`,
  `Papers.arxiv_2409_14284.popQuantile`, `Papers.arxiv_2409_14284.isCdf_popCdf`,
  `Papers.arxiv_2409_14284.popQuantile_le_iff`.
* `Papers.arxiv_2409_14284.samplingWeight`, `Papers.arxiv_2409_14284.jointInclusionProb`,
  `Papers.arxiv_2409_14284.integral_sum_sample_eq`,
  `Papers.arxiv_2409_14284.integral_double_sum_sample_eq`.
* `Papers.arxiv_2409_14284.stdThreshold`, `Papers.arxiv_2409_14284.modelResidual`,
  `Papers.arxiv_2409_14284.popEstimatingFun`, `Papers.arxiv_2409_14284.sampleEstimatingFun`,
  `Papers.arxiv_2409_14284.integral_popEstimatingFun_eq_zero`,
  `Papers.arxiv_2409_14284.integral_popCdf_eq`.
* `Papers.arxiv_2409_14284.IsPositiveSelection`,
  `Papers.arxiv_2409_14284.IsTransportableSelection`,
  `Papers.arxiv_2409_14284.IsIgnorableSelection`,
  `Papers.arxiv_2409_14284.isIgnorableSelection_iff_condIndep`,
  `Papers.arxiv_2409_14284.IsIgnorableSelection.isTransportableSelection`,
  `Papers.arxiv_2409_14284.exists_not_isTransportableSelection_of_not_ignorable`.
* `Papers.arxiv_2409_14284.empResidualCdf`, `Papers.arxiv_2409_14284.residualCdfEstAt`,
  `Papers.arxiv_2409_14284.residualCdfEst`, `Papers.arxiv_2409_14284.popPseudoCdf`,
  `Papers.arxiv_2409_14284.varEstAt`, `Papers.arxiv_2409_14284.varEst`,
  `Papers.arxiv_2409_14284.naiveCdfEst`, `Papers.arxiv_2409_14284.pluginCdfEst`,
  `Papers.arxiv_2409_14284.htCdfEst`, `Papers.arxiv_2409_14284.residualQuantileEst`,
  `Papers.arxiv_2409_14284.pluginQuantileEst`, `Papers.arxiv_2409_14284.naiveQuantileEst`,
  `Papers.arxiv_2409_14284.htQuantileEst`, `Papers.arxiv_2409_14284.woodruffVarEst`,
  `Papers.arxiv_2409_14284.mse`, `Papers.arxiv_2409_14284.rmser`,
  `Papers.arxiv_2409_14284.bootCdfVarEst`, `Papers.arxiv_2409_14284.bootQuantileVarEst`.

## Source correspondence

Source file: `manuscript.tex`.

* `\label{def:cdf}`, `\label{def:quant}`, `\label{sec:introduction}`: `popCdf`, `popMean`,
  `popQuantile`, `isCdf_popCdf`, `popQuantile_le_iff`.
* `\label{sec:background}`: `samplingWeight`, `jointInclusionProb`, `integral_sum_sample_eq`,
  `integral_double_sum_sample_eq`.
* `\label{sup_mod}`, `\label{E_FN}`: `stdThreshold`, `modelResidual`, `popEstimatingFun`,
  `sampleEstimatingFun`, `integral_popEstimatingFun_eq_zero`, `integral_sum_le_eq_sum_cdf`,
  `integral_popCdf_eq`.
* `\label{posit}`, `\label{transport}`, `\label{ignore}`: `IsPositiveSelection`,
  `IsTransportableSelection`, `IsIgnorableSelection`, `isIgnorableSelection_iff_condIndep`,
  `IsIgnorableSelection.isTransportableSelection`,
  `exists_not_isTransportableSelection_of_not_ignorable`.
* `\label{reCDF1}`, `\label{g_def}`, `\label{fn_tilde}`, `\label{theorem_3}`, `\label{theorem_4}`,
  `\label{naive_cdf}`, `\label{plugin_cdf}`, `\label{t_r}`, `\label{t_p}`, `\label{t_naive}`,
  `\label{var_q}`, `\label{q:LL}`, `\label{q:UL}`, `\label{rrmse_def}`, `\label{wood_1}`,
  `\label{wood_2}`: CDF, quantile, Woodruff, RMSER, and bootstrap variance estimators.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2409_14284

/-! ### 1. Finite-Population Distribution Function, Mean, and Quantiles -/

section FinitePopulation

/-- Finite-population cumulative distribution function
`F_N(t) = N⁻¹ * ∑ u : U, if y u ≤ t then 1 else 0` of a real outcome `y : U → ℝ`. -/
noncomputable def popCdf {U : Type*} [Fintype U] (y : U → ℝ) (t : ℝ) : ℝ :=
  (Fintype.card U : ℝ)⁻¹ * ∑ u : U, if y u ≤ t then 1 else 0

/-- Function-level unfolding of `popCdf`. -/
theorem popCdf_def {U : Type*} [Fintype U] (y : U → ℝ) :
    popCdf y = fun t ↦ (Fintype.card U : ℝ)⁻¹ * ∑ u : U, if y u ≤ t then 1 else 0 := rfl

/-- Pointwise evaluation of `popCdf`. -/
@[simp, grind =] theorem popCdf_apply {U : Type*} [Fintype U] (y : U → ℝ) (t : ℝ) :
    popCdf y t = (Fintype.card U : ℝ)⁻¹ * ∑ u : U, if y u ≤ t then 1 else 0 := rfl

/-- Nonnegativity of `popCdf`. -/
theorem popCdf_nonneg {U : Type*} [Fintype U] (y : U → ℝ) (t : ℝ) : 0 ≤ popCdf y t :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)

/-- Upper bound `popCdf y t ≤ 1`. -/
theorem popCdf_le_one {U : Type*} [Fintype U] (y : U → ℝ) (t : ℝ) : popCdf y t ≤ 1 := by
  rw [popCdf_apply]
  by_cases hU : Fintype.card U = 0
  · simp [hU]
  · have hpos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hU)
    have hsum : (∑ u : U, if y u ≤ t then (1 : ℝ) else 0) ≤ ∑ _u : U, (1 : ℝ) :=
      Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum
    exact (inv_mul_le_iff₀ hpos).mpr (by linarith)

/-- Monotonicity of `popCdf`. -/
theorem monotone_popCdf {U : Type*} [Fintype U] (y : U → ℝ) : Monotone (popCdf y) :=
  fun _ _ hst ↦ mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun _ _ ↦ by
      split_ifs with h1 h2; exacts [le_rfl, absurd (h1.trans hst) h2, zero_le_one, le_rfl])
    (inv_nonneg.mpr (Nat.cast_nonneg _))

private lemma popCdf_eq_empiricalCdfOfFintype {U : Type*} [Fintype U] [Nonempty U] (y : U → ℝ) :
    popCdf y = ProbabilityTheory.empiricalCdfOfFintype y := by
  ext t; rw [popCdf_apply, ProbabilityTheory.empiricalCdfOfFintype_apply]
  exact congrArg _ (Finset.sum_congr rfl fun u _ ↦ by by_cases hu : y u ≤ t <;> simp [hu])

/-- On a nonempty finite population `U`, `popCdf y` satisfies `ProbabilityTheory.IsCdf`. -/
theorem isCdf_popCdf {U : Type*} [Fintype U] [Nonempty U] (y : U → ℝ) :
    ProbabilityTheory.IsCdf (popCdf y) := by
  rw [popCdf_eq_empiricalCdfOfFintype y, ProbabilityTheory.empiricalCdfOfFintype_def]
  exact ProbabilityTheory.isCdf_cdf _

/-- Typeclass instance witnessing `ProbabilityTheory.IsCdf (popCdf y)` on nonempty `U`. -/
instance instIsCdfPopCdf {U : Type*} [Fintype U] [Nonempty U] (y : U → ℝ) :
    ProbabilityTheory.IsCdf (popCdf y) := isCdf_popCdf y

/-- Finite-population mean `μ_N = N⁻¹ * ∑ u : U, y u`. -/
noncomputable def popMean {U : Type*} [Fintype U] (y : U → ℝ) : ℝ :=
  (Fintype.card U : ℝ)⁻¹ * ∑ u : U, y u

/-- Function-level unfolding of `popMean`. -/
theorem popMean_def {U : Type*} [Fintype U] :
    popMean (U := U) = fun y ↦ (Fintype.card U : ℝ)⁻¹ * ∑ u : U, y u := rfl

/-- Pointwise evaluation of `popMean`. -/
@[simp, grind =] theorem popMean_apply {U : Type*} [Fintype U] (y : U → ℝ) :
    popMean y = (Fintype.card U : ℝ)⁻¹ * ∑ u : U, y u := rfl

/-- Finite-population quantile function `T_N(α) = genInvCdf (popCdf y) α`. -/
noncomputable def popQuantile {U : Type*} [Fintype U] (y : U → ℝ) (α : ℝ) : ℝ :=
  ProbabilityTheory.genInvCdf (popCdf y) α

/-- Function-level unfolding of `popQuantile`. -/
theorem popQuantile_def {U : Type*} [Fintype U] (y : U → ℝ) :
    popQuantile y = ProbabilityTheory.genInvCdf (popCdf y) := rfl

/-- Pointwise evaluation of `popQuantile` via `ProbabilityTheory.genInvCdf`. -/
@[simp, grind =] theorem popQuantile_apply {U : Type*} [Fintype U] (y : U → ℝ) (α : ℝ) :
    popQuantile y α = ProbabilityTheory.genInvCdf (popCdf y) α := rfl

/-- Infimum representation `popQuantile y α = sInf {t : ℝ | α ≤ popCdf y t}`. -/
theorem popQuantile_eq_sInf {U : Type*} [Fintype U] (y : U → ℝ) (α : ℝ) :
    popQuantile y α = sInf {t : ℝ | α ≤ popCdf y t} := by
  rw [popQuantile_apply, ProbabilityTheory.genInvCdf_apply]

/-- Galois characterization `popQuantile y α ≤ t ↔ α ≤ popCdf y t` for `α ∈ Set.Ioo 0 1`. -/
theorem popQuantile_le_iff {U : Type*} [Fintype U] [Nonempty U] (y : U → ℝ)
    {α t : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    popQuantile y α ≤ t ↔ α ≤ popCdf y t :=
  (isCdf_popCdf y).genInvCdf_le_iff hα.1 hα.2

end FinitePopulation

/-! ### 2. Sampling Design Inclusion Probabilities, Weights, and Indicator Sums -/

section SamplingDesign

variable {Ω U : Type*} [MeasurableSpace Ω]

/-- Inverse-inclusion sampling weight `d_u = π_u⁻¹` under design `A : Ω → Finset U`. -/
noncomputable def samplingWeight (μ : Measure Ω) (A : Ω → Finset U) (u : U) : ℝ :=
  (ProbabilityTheory.inclusionProb μ A u)⁻¹

/-- Function-level unfolding of `samplingWeight`. -/
theorem samplingWeight_def (μ : Measure Ω) (A : Ω → Finset U) :
    samplingWeight μ A = fun u ↦ (ProbabilityTheory.inclusionProb μ A u)⁻¹ := rfl

/-- Pointwise evaluation of `samplingWeight`. -/
@[simp, grind =] theorem samplingWeight_apply (μ : Measure Ω) (A : Ω → Finset U) (u : U) :
    samplingWeight μ A u = (ProbabilityTheory.inclusionProb μ A u)⁻¹ := rfl

/-- Strict positivity of `samplingWeight μ A u` when `0 < inclusionProb μ A u`. -/
theorem samplingWeight_pos {μ : Measure Ω} {A : Ω → Finset U} {u : U}
    (hπ : 0 < ProbabilityTheory.inclusionProb μ A u) : 0 < samplingWeight μ A u := inv_pos.mpr hπ

/-- Second-order inclusion probability `π_{u,v} = μ.real {ω | u ∈ A ω ∧ v ∈ A ω}`. -/
noncomputable def jointInclusionProb (μ : Measure Ω) (A : Ω → Finset U) (u v : U) : ℝ :=
  μ.real {ω | u ∈ A ω ∧ v ∈ A ω}

/-- Function-level unfolding of `jointInclusionProb`. -/
theorem jointInclusionProb_def (μ : Measure Ω) (A : Ω → Finset U) :
    jointInclusionProb μ A = fun u v ↦ μ.real {ω | u ∈ A ω ∧ v ∈ A ω} := rfl

/-- Pointwise evaluation of `jointInclusionProb`. -/
theorem jointInclusionProb_apply (μ : Measure Ω) (A : Ω → Finset U) (u v : U) :
    jointInclusionProb μ A u v = μ.real {ω | u ∈ A ω ∧ v ∈ A ω} := rfl

/-- Diagonal identity `jointInclusionProb μ A u u = inclusionProb μ A u`. -/
@[simp, grind =] theorem jointInclusionProb_self (μ : Measure Ω) (A : Ω → Finset U) (u : U) :
    jointInclusionProb μ A u u = ProbabilityTheory.inclusionProb μ A u := by
  simp [jointInclusionProb_apply, ProbabilityTheory.inclusionProb_def]

/-- Symmetry `jointInclusionProb μ A u v = jointInclusionProb μ A v u`. -/
theorem jointInclusionProb_comm (μ : Measure Ω) (A : Ω → Finset U) (u v : U) :
    jointInclusionProb μ A u v = jointInclusionProb μ A v u := by
  simp_rw [jointInclusionProb_apply, and_comm]

/-- Nonnegativity of `jointInclusionProb`. -/
theorem jointInclusionProb_nonneg (μ : Measure Ω) (A : Ω → Finset U) (u v : U) :
    0 ≤ jointInclusionProb μ A u v := measureReal_nonneg

/-- Upper bound `jointInclusionProb μ A u v ≤ inclusionProb μ A u` on a finite measure space. -/
theorem jointInclusionProb_le_inclusionProb_left (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : Ω → Finset U) (u v : U) :
    jointInclusionProb μ A u v ≤ ProbabilityTheory.inclusionProb μ A u :=
  measureReal_mono fun _ h ↦ h.1

/-- Upper bound `jointInclusionProb μ A u v ≤ inclusionProb μ A v` on a finite measure space. -/
theorem jointInclusionProb_le_inclusionProb_right (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : Ω → Finset U) (u v : U) :
    jointInclusionProb μ A u v ≤ ProbabilityTheory.inclusionProb μ A v :=
  measureReal_mono fun _ h ↦ h.2

end SamplingDesign

section SampleIndicatorSums

/-- Rewriting `∑ i ∈ A ω, f i` over a finite universe `U` as a full-population indicator sum. -/
theorem sum_sample_eq_sum_indicator {Ω U : Type*} [Fintype U]
    (A : Ω → Finset U) (f : U → ℝ) (ω : Ω) :
    ∑ i ∈ A ω, f i = ∑ u : U, {ω' | u ∈ A ω'}.indicator (fun _ ↦ f u) ω := by
  classical
  have hA : A ω = Finset.univ.filter (fun u : U ↦ u ∈ A ω) := by ext u; simp
  conv_lhs => rw [hA, Finset.sum_filter]
  exact Finset.sum_congr rfl fun u _ ↦ by by_cases hu : u ∈ A ω <;> simp [hu]

/-- Rewriting `∑ h ∈ A ω, ∑ i ∈ A ω, g h i` over a finite universe `U` as a double indicator sum. -/
theorem double_sum_sample_eq_sum_indicator {Ω U : Type*} [Fintype U]
    (A : Ω → Finset U) (g : U → U → ℝ) (ω : Ω) :
    ∑ h ∈ A ω, ∑ i ∈ A ω, g h i =
      ∑ u : U, ∑ v : U, {ω' | u ∈ A ω' ∧ v ∈ A ω'}.indicator (fun _ ↦ g u v) ω := by
  classical
  rw [sum_sample_eq_sum_indicator A (fun h ↦ ∑ i ∈ A ω, g h i) ω]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : u ∈ A ω
  · have hmem : ω ∈ {ω' | u ∈ A ω'} := hu
    rw [Set.indicator_of_mem hmem, sum_sample_eq_sum_indicator A (g u) ω]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ A ω
    · have hmem2 : ω ∈ {ω' | u ∈ A ω' ∧ v ∈ A ω'} := ⟨hu, hv⟩
      have hmemv : ω ∈ {ω' | v ∈ A ω'} := hv
      rw [Set.indicator_of_mem hmemv, Set.indicator_of_mem hmem2]
    · have hnmem2 : ω ∉ {ω' | u ∈ A ω' ∧ v ∈ A ω'} := fun h ↦ hv h.2
      have hnmemv : ω ∉ {ω' | v ∈ A ω'} := hv
      rw [Set.indicator_of_notMem hnmemv, Set.indicator_of_notMem hnmem2]
  · have hnmem : ω ∉ {ω' | u ∈ A ω'} := hu
    rw [Set.indicator_of_notMem hnmem]
    symm
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    have hnmem2 : ω ∉ {ω' | u ∈ A ω' ∧ v ∈ A ω'} := fun h ↦ hu h.1
    exact Set.indicator_of_notMem hnmem2 _

/-- Integrability of `ω ↦ ∑ i ∈ A ω, f i` on a finite measure space over a finite universe `U`. -/
theorem integrable_sum_sample {Ω U : Type*} [MeasurableSpace Ω] [Finite U]
    {μ : Measure Ω} [IsFiniteMeasure μ] {A : Ω → Finset U}
    (hA_meas : ∀ u : U, MeasurableSet {ω | u ∈ A ω}) (f : U → ℝ) :
    Integrable (fun ω ↦ ∑ i ∈ A ω, f i) μ := by
  let _ := Fintype.ofFinite U
  simp_rw [sum_sample_eq_sum_indicator A f]
  exact integrable_finsetSum Finset.univ fun u _ ↦ (integrable_const (f u)).indicator (hA_meas u)

/-- First-order finite-design expectation identity:
`∫ ω, (∑ i ∈ A ω, f i) ∂μ = ∑ u : U, inclusionProb μ A u * f u`. -/
theorem integral_sum_sample_eq {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    {μ : Measure Ω} [IsFiniteMeasure μ] {A : Ω → Finset U}
    (hA_meas : ∀ u : U, MeasurableSet {ω | u ∈ A ω}) (f : U → ℝ) :
    ∫ ω, (∑ i ∈ A ω, f i) ∂μ = ∑ u : U, ProbabilityTheory.inclusionProb μ A u * f u := by
  simp_rw [sum_sample_eq_sum_indicator A f]
  rw [integral_finsetSum Finset.univ fun u _ ↦ (integrable_const (f u)).indicator (hA_meas u)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [integral_indicator (hA_meas u), setIntegral_const, smul_eq_mul,
    ProbabilityTheory.inclusionProb_def]

/-- Integrability of `ω ↦ ∑ h ∈ A ω, ∑ i ∈ A ω, g h i` on a finite measure space over finite `U`. -/
theorem integrable_double_sum_sample {Ω U : Type*} [MeasurableSpace Ω] [Finite U]
    {μ : Measure Ω} [IsFiniteMeasure μ] {A : Ω → Finset U}
    (hA_meas : ∀ u : U, MeasurableSet {ω | u ∈ A ω}) (g : U → U → ℝ) :
    Integrable (fun ω ↦ ∑ h ∈ A ω, ∑ i ∈ A ω, g h i) μ := by
  let _ := Fintype.ofFinite U
  have hinter : ∀ u v : U, MeasurableSet {ω | u ∈ A ω ∧ v ∈ A ω} :=
    fun u v ↦ (hA_meas u).inter (hA_meas v)
  simp_rw [double_sum_sample_eq_sum_indicator A g]
  exact integrable_finsetSum Finset.univ fun u _ ↦
    integrable_finsetSum Finset.univ fun v _ ↦
      (integrable_const (g u v)).indicator (hinter u v)

/-- Second-order finite-design expectation identity:
`∫ ω, (∑ h ∈ A ω, ∑ i ∈ A ω, g h i) ∂μ = ∑ u : U, ∑ v : U, jointInclusionProb μ A u v * g u v`. -/
theorem integral_double_sum_sample_eq {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    {μ : Measure Ω} [IsFiniteMeasure μ] {A : Ω → Finset U}
    (hA_meas : ∀ u : U, MeasurableSet {ω | u ∈ A ω}) (g : U → U → ℝ) :
    ∫ ω, (∑ h ∈ A ω, ∑ i ∈ A ω, g h i) ∂μ =
      ∑ u : U, ∑ v : U, jointInclusionProb μ A u v * g u v := by
  have hinter : ∀ u v : U, MeasurableSet {ω | u ∈ A ω ∧ v ∈ A ω} :=
    fun u v ↦ (hA_meas u).inter (hA_meas v)
  simp_rw [double_sum_sample_eq_sum_indicator A g]
  rw [integral_finsetSum Finset.univ fun u _ ↦
    integrable_finsetSum Finset.univ fun v _ ↦ (integrable_const (g u v)).indicator (hinter u v)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun v _ ↦ (integrable_const (g u v)).indicator (hinter u v)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [integral_indicator (hinter u v), setIntegral_const, smul_eq_mul, jointInclusionProb_apply]

end SampleIndicatorSums

/-! ### 3. Superpopulation Model, Estimating Functions, and Expected Population CDF -/

section SuperpopulationModel

variable {U : Type*} {p q r : ℕ}

/-- Standardized residual threshold `R_u(t; β) = (t - m(X_u; β)) / ν(X_u)`. -/
noncomputable def stdThreshold (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (u : U) (t : ℝ) (β : EuclideanSpace ℝ (Fin q)) : ℝ :=
  (t - m (X u) β) / ν (X u)

/-- Function-level unfolding of `stdThreshold`. -/
theorem stdThreshold_def (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) :
    stdThreshold X m ν = fun u t β ↦ (t - m (X u) β) / ν (X u) := rfl

/-- Pointwise evaluation of `stdThreshold`. -/
@[simp, grind =] theorem stdThreshold_apply (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (u : U) (t : ℝ) (β : EuclideanSpace ℝ (Fin q)) :
    stdThreshold X m ν u t β = (t - m (X u) β) / ν (X u) := rfl

/-- Standardized model residual `ε̂_u(β) = (y_u - m(X_u; β)) / ν(X_u)`. -/
noncomputable def modelResidual (y : U → ℝ) (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (u : U) (β : EuclideanSpace ℝ (Fin q)) : ℝ :=
  (y u - m (X u) β) / ν (X u)

/-- Function-level unfolding of `modelResidual`. -/
theorem modelResidual_def (y : U → ℝ) (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) :
    modelResidual y X m ν = fun u β ↦ (y u - m (X u) β) / ν (X u) := rfl

/-- Pointwise evaluation of `modelResidual`. -/
@[simp, grind =] theorem modelResidual_apply (y : U → ℝ) (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (u : U) (β : EuclideanSpace ℝ (Fin q)) :
    modelResidual y X m ν u β = (y u - m (X u) β) / ν (X u) := rfl

/-- Under `0 < ν (X u)`, `m (X u) β + ν (X u) * e ≤ t ↔ e ≤ stdThreshold X m ν u t β`. -/
theorem add_mul_le_iff_le_stdThreshold (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) {u : U} (hν : 0 < ν (X u)) (t : ℝ)
    (β : EuclideanSpace ℝ (Fin q)) (e : ℝ) :
    m (X u) β + ν (X u) * e ≤ t ↔ e ≤ stdThreshold X m ν u t β := by
  rw [stdThreshold_apply, le_div_iff₀ hν]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Under `0 < ν (X u)` and `y u = m (X u) β + ν (X u) * e`, `modelResidual y X m ν u β = e`. -/
theorem modelResidual_eq_of_eq {y : U → ℝ} (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) {u : U} (hν : 0 < ν (X u))
    {β : EuclideanSpace ℝ (Fin q)} {e : ℝ} (hy : y u = m (X u) β + ν (X u) * e) :
    modelResidual y X m ν u β = e := by
  rw [modelResidual_apply, hy, add_sub_cancel_left, mul_div_cancel_left₀ e hν.ne']

/-- Full finite-population estimating function
`U(β) = N⁻¹ • ∑ u : U, (y_u - m(X_u; β)) • W(X_u; β)`. -/
noncomputable def popEstimatingFun [Fintype U] (y : U → ℝ) (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (W : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin r))
    (β : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin r) :=
  (Fintype.card U : ℝ)⁻¹ • ∑ u : U, (y u - m (X u) β) • W (X u) β

/-- Function-level unfolding of `popEstimatingFun`. -/
theorem popEstimatingFun_def [Fintype U] (y : U → ℝ) (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (W : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin r)) :
    popEstimatingFun y X m W =
      fun β ↦ (Fintype.card U : ℝ)⁻¹ • ∑ u : U, (y u - m (X u) β) • W (X u) β := rfl

/-- Pointwise evaluation of `popEstimatingFun`. -/
@[simp, grind =] theorem popEstimatingFun_apply [Fintype U] (y : U → ℝ)
    (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (W : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin r))
    (β : EuclideanSpace ℝ (Fin q)) :
    popEstimatingFun y X m W β =
      (Fintype.card U : ℝ)⁻¹ • ∑ u : U, (y u - m (X u) β) • W (X u) β := rfl

/-- Sample-based estimating function
`Û(β) = (#B)⁻¹ • ∑ j ∈ B, (y_j - m(X_j; β)) • W(X_j; β)` on sample `B : Finset U`. -/
noncomputable def sampleEstimatingFun (B : Finset U) (y : U → ℝ)
    (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (W : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin r))
    (β : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin r) :=
  (#B : ℝ)⁻¹ • ∑ j ∈ B, (y j - m (X j) β) • W (X j) β

/-- Function-level unfolding of `sampleEstimatingFun`. -/
theorem sampleEstimatingFun_def (B : Finset U) (y : U → ℝ) (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (W : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin r)) :
    sampleEstimatingFun B y X m W =
      fun β ↦ (#B : ℝ)⁻¹ • ∑ j ∈ B, (y j - m (X j) β) • W (X j) β := rfl

/-- Pointwise evaluation of `sampleEstimatingFun`. -/
@[simp, grind =] theorem sampleEstimatingFun_apply (B : Finset U) (y : U → ℝ)
    (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (W : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin r))
    (β : EuclideanSpace ℝ (Fin q)) :
    sampleEstimatingFun B y X m W β =
      (#B : ℝ)⁻¹ • ∑ j ∈ B, (y j - m (X j) β) • W (X j) β := rfl

/-- Under `Y ω u = m (X u) β + ν (X u) * ε ω u` with integrable zero-mean errors, the population
estimating function `popEstimatingFun` has expectation zero at `β`. -/
theorem integral_popEstimatingFun_eq_zero {Ω : Type*} [MeasurableSpace Ω] [Fintype U]
    {μ : Measure Ω} {Y ε : Ω → U → ℝ} (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ)
    (W : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin r))
    (β : EuclideanSpace ℝ (Fin q)) (hY : ∀ ω u, Y ω u = m (X u) β + ν (X u) * ε ω u)
    (hε_int : ∀ u, Integrable (fun ω ↦ ε ω u) μ) (hε_mean : ∀ u, ∫ ω, ε ω u ∂μ = 0) :
    ∫ ω, popEstimatingFun (Y ω) X m W β ∂μ = 0 := by
  simp_rw [popEstimatingFun_apply, hY, add_sub_cancel_left]
  rw [integral_smul, integral_finsetSum Finset.univ fun u _ ↦
    ((hε_int u).const_mul (ν (X u))).smul_const (W (X u) β)]
  have hsum : (∑ u : U, ∫ ω, (ν (X u) * ε ω u) • W (X u) β ∂μ) = 0 :=
    Finset.sum_eq_zero fun u _ ↦ by
      rw [integral_smul_const, integral_const_mul, hε_mean u, mul_zero, zero_smul]
  rw [hsum, smul_zero]

/-- Superpopulation expectation of the population sublevel count: under
`Y ω u = m (X u) β + ν (X u) * ε ω u`, `0 < ν (X u)`, and `HasLaw (fun ω ↦ ε ω u) μ_ε μ`,
`∫ ω, (∑ u : U, if Y ω u ≤ t then 1 else 0) ∂μ = ∑ u : U, cdf μ_ε (stdThreshold X m ν u t β)`. -/
theorem integral_sum_le_eq_sum_cdf {Ω : Type*} [MeasurableSpace Ω] [Fintype U]
    {μ : Measure Ω} {μ_ε : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ_ε]
    {Y ε : Ω → U → ℝ} (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β : EuclideanSpace ℝ (Fin q)) (t : ℝ)
    (hY : ∀ ω u, Y ω u = m (X u) β + ν (X u) * ε ω u) (hν : ∀ u, 0 < ν (X u))
    (hLaw : ∀ u, ProbabilityTheory.HasLaw (fun ω ↦ ε ω u) μ_ε μ) :
    ∫ ω, (∑ u : U, if Y ω u ≤ t then (1 : ℝ) else 0) ∂μ =
      ∑ u : U, ProbabilityTheory.cdf μ_ε (stdThreshold X m ν u t β) := by
  let r0 : U → ℝ := fun u ↦ stdThreshold X m ν u t β
  have hind : ∀ u : U, (fun ω ↦ if Y ω u ≤ t then (1 : ℝ) else 0) =
      fun ω ↦ (Set.Iic (r0 u)).indicator (fun _ ↦ (1 : ℝ)) (ε ω u) := by
    intro u; ext ω
    have hiff := add_mul_le_iff_le_stdThreshold X m ν (hν u) t β (ε ω u)
    rw [← hY ω u] at hiff
    by_cases h : Y ω u ≤ t
    · have he : ε ω u ∈ Set.Iic (r0 u) := hiff.mp h
      rw [ite_eq_left h, Set.indicator_of_mem he]
    · have he : ε ω u ∉ Set.Iic (r0 u) := fun he' ↦ h (hiff.mpr he')
      rw [ite_eq_right h, Set.indicator_of_notMem he]
  have hint : ∀ u : U, Integrable (fun ω ↦ if Y ω u ≤ t then (1 : ℝ) else 0) μ := fun u ↦ by
    rw [hind u]
    refine Integrable.of_mem_Icc 0 1
      ((measurable_const.indicator measurableSet_Iic).comp_aemeasurable (hLaw u).aemeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    by_cases he : ε ω u ∈ Set.Iic (r0 u)
    · rw [Set.indicator_of_mem he]; exact ⟨zero_le_one, le_rfl⟩
    · rw [Set.indicator_of_notMem he]; exact ⟨le_rfl, zero_le_one⟩
  rw [integral_finsetSum Finset.univ fun u _ ↦ hint u]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hterm : ∫ ω, (if Y ω u ≤ t then (1 : ℝ) else 0) ∂μ =
      ∫ x, (Set.Iic (r0 u)).indicator (fun _ ↦ (1 : ℝ)) x ∂μ_ε := by
    simp_rw [hind u]
    rw [← (hLaw u).map_eq, integral_map (hLaw u).aemeasurable
      (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable]
  rw [hterm, integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one,
    ProbabilityTheory.cdf_eq_real]

/-- Superpopulation expectation of `popCdf (Y ω) t`:
`∫ ω, popCdf (Y ω) t ∂μ = (Fintype.card U : ℝ)⁻¹ * ∑ u : U, cdf μ_ε (stdThreshold X m ν u t β)`. -/
theorem integral_popCdf_eq {Ω : Type*} [MeasurableSpace Ω] [Fintype U]
    {μ : Measure Ω} {μ_ε : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ_ε]
    {Y ε : Ω → U → ℝ} (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β : EuclideanSpace ℝ (Fin q)) (t : ℝ)
    (hY : ∀ ω u, Y ω u = m (X u) β + ν (X u) * ε ω u) (hν : ∀ u, 0 < ν (X u))
    (hLaw : ∀ u, ProbabilityTheory.HasLaw (fun ω ↦ ε ω u) μ_ε μ) :
    ∫ ω, popCdf (Y ω) t ∂μ =
      (Fintype.card U : ℝ)⁻¹ *
        ∑ u : U, ProbabilityTheory.cdf μ_ε (stdThreshold X m ν u t β) := by
  simp_rw [popCdf_apply]
  rw [integral_const_mul, integral_sum_le_eq_sum_cdf X m ν β t hY hν hLaw]

end SuperpopulationModel

/-! ### 4. Data-Integration Selection Conditions and Kim et al. (2021) Sufficiency -/

section SelectionConditions

/-- Positivity condition for sample `B` selection: `Pr(δ^B = true | X) > 0` `μ`-a.e. -/
def IsPositiveSelection {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (δB : Ω → Bool) (μ : Measure Ω) : Prop :=
  ∀ᵐ ω ∂μ, 0 < ProbabilityTheory.propensityScore δB (MeasurableSpace.comap X inferInstance) μ ω

/-- Definitional unfolding of `IsPositiveSelection`. -/
theorem isPositiveSelection_def {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (δB : Ω → Bool) (μ : Measure Ω) :
    IsPositiveSelection X δB μ =
      (∀ᵐ ω ∂μ, 0 <
        ProbabilityTheory.propensityScore δB (MeasurableSpace.comap X inferInstance) μ ω) := rfl

/-- Characterization of `IsPositiveSelection` via almost-everywhere positivity of
`ProbabilityTheory.propensityScore`. -/
@[simp, grind =] theorem isPositiveSelection_iff {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin p)} {δB : Ω → Bool} {μ : Measure Ω} :
    IsPositiveSelection X δB μ ↔
      ∀ᵐ ω ∂μ, 0 <
        ProbabilityTheory.propensityScore δB (MeasurableSpace.comap X inferInstance) μ ω :=
  Iff.rfl

/-- Under `IsPositiveSelection X δB μ` on a probability space with measurable `X` and `δB`, the
selected event `{ω | δB ω = true}` has nonzero `μ`-measure. -/
theorem IsPositiveSelection.measure_true_ne_zero {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin p)} {δB : Ω → Bool} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : Measurable X) (hδ : Measurable δB)
    (hPos : IsPositiveSelection X δB μ) :
    μ {ω | δB ω = true} ≠ 0 := by
  let prop := ProbabilityTheory.propensityScore δB (MeasurableSpace.comap X inferInstance) μ
  have hB_meas : MeasurableSet {ω | δB ω = true} := hδ (measurableSet_singleton true)
  have hpos_int : 0 < ∫ ω, prop ω ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (ProbabilityTheory.propensityScore_ae_nonneg δB _ μ) integrable_condExp]
    have hcompl : μ (Function.support prop)ᶜ = 0 := ae_iff.mp (hPos.mono fun _ hω ↦ hω.ne')
    by_contra! hle
    have huniv : μ Set.univ = 0 := by
      rw [← Set.union_compl_self (Function.support prop)]
      exact measure_union_null (nonpos_iff_eq_zero.mp hle) hcompl
    simp at huniv
  have hint_eq : ∫ ω, prop ω ∂μ = μ.real {ω | δB ω = true} := by
    dsimp only [prop]
    rw [ProbabilityTheory.propensityScore_def, integral_condExp hX.comap_le,
      integral_indicator hB_meas, setIntegral_const, smul_eq_mul, mul_one]
  rw [hint_eq, Measure.real] at hpos_int
  intro hzero; simp [hzero] at hpos_int

/-- Transportability condition for sample `B` selection: `condDistrib Y X (μ[| {δB = true}])`
agrees `(μ.map X)`-almost everywhere with `condDistrib Y X μ`. -/
def IsTransportableSelection {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (Y : Ω → ℝ) (δB : Ω → Bool)
    (μ : Measure Ω) [IsFiniteMeasure μ] : Prop :=
  ∀ᵐ x ∂(μ.map X), ProbabilityTheory.condDistrib Y X (μ[| {ω | δB ω = true}]) x =
    ProbabilityTheory.condDistrib Y X μ x

/-- Definitional unfolding of `IsTransportableSelection`. -/
theorem isTransportableSelection_def {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (Y : Ω → ℝ) (δB : Ω → Bool)
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    IsTransportableSelection X Y δB μ = (∀ᵐ x ∂(μ.map X),
      ProbabilityTheory.condDistrib Y X (μ[| {ω | δB ω = true}]) x =
        ProbabilityTheory.condDistrib Y X μ x) := rfl

/-- Characterization of `IsTransportableSelection`. -/
@[simp, grind =] theorem isTransportableSelection_iff {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin p)} {Y : Ω → ℝ} {δB : Ω → Bool}
    {μ : Measure Ω} [IsFiniteMeasure μ] :
    IsTransportableSelection X Y δB μ ↔ ∀ᵐ x ∂(μ.map X),
      ProbabilityTheory.condDistrib Y X (μ[| {ω | δB ω = true}]) x =
        ProbabilityTheory.condDistrib Y X μ x := Iff.rfl

/-- Ignorability (missing-at-random) condition for sample `B` selection:
`Pr(δ^B = true | X, Y) = Pr(δ^B = true | X)` `μ`-almost everywhere. -/
def IsIgnorableSelection {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (Y : Ω → ℝ) (δB : Ω → Bool) (μ : Measure Ω) : Prop :=
  ProbabilityTheory.propensityScore δB
      (MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance) μ =ᵐ[μ]
    ProbabilityTheory.propensityScore δB (MeasurableSpace.comap X inferInstance) μ

/-- Definitional unfolding of `IsIgnorableSelection`. -/
theorem isIgnorableSelection_def {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (Y : Ω → ℝ) (δB : Ω → Bool) (μ : Measure Ω) :
    IsIgnorableSelection X Y δB μ = (ProbabilityTheory.propensityScore δB
        (MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance) μ =ᵐ[μ]
      ProbabilityTheory.propensityScore δB (MeasurableSpace.comap X inferInstance) μ) := rfl

/-- Characterization of `IsIgnorableSelection`. -/
@[simp, grind =] theorem isIgnorableSelection_iff {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin p)} {Y : Ω → ℝ} {δB : Ω → Bool} {μ : Measure Ω} :
    IsIgnorableSelection X Y δB μ ↔ ProbabilityTheory.propensityScore δB
        (MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance) μ =ᵐ[μ]
      ProbabilityTheory.propensityScore δB (MeasurableSpace.comap X inferInstance) μ := Iff.rfl

/-- On a standard Borel finite measure space, `IsIgnorableSelection X Y δB μ` is equivalent to
conditional independence of `δB` and `Y` given `X`. -/
theorem isIgnorableSelection_iff_condIndep {Ω : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {p : ℕ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin p)} {Y : Ω → ℝ} {δB : Ω → Bool}
    (hX : Measurable X) (hY : Measurable Y) (hδ : Measurable δB) :
    IsIgnorableSelection X Y δB μ ↔
      ProbabilityTheory.CondIndep (MeasurableSpace.comap X inferInstance)
        (MeasurableSpace.comap δB inferInstance)
        (MeasurableSpace.comap Y inferInstance) hX.comap_le μ := by
  have hmXY_eq : MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance =
      MeasurableSpace.comap X inferInstance ⊔ MeasurableSpace.comap Y inferInstance := by
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · rintro s ⟨t, ht, rfl⟩
      have hXm : Measurable[MeasurableSpace.comap X inferInstance ⊔
          MeasurableSpace.comap Y inferInstance] X :=
        (Measurable.of_comap_le le_rfl).mono le_sup_left le_rfl
      have hYm : Measurable[MeasurableSpace.comap X inferInstance ⊔
          MeasurableSpace.comap Y inferInstance] Y :=
        (Measurable.of_comap_le le_rfl).mono le_sup_right le_rfl
      exact hXm.prodMk hYm ht
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨u ×ˢ Set.univ, hu.prod MeasurableSet.univ, by ext ω; simp⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨Set.univ ×ˢ v, MeasurableSet.univ.prod hv, by ext ω; simp⟩
  rw [isIgnorableSelection_iff, hmXY_eq, sup_comm, ProbabilityTheory.propensityScore_def,
    ProbabilityTheory.propensityScore_def]
  refine ⟨fun hEq ↦ ?_, fun hCI ↦
    TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep
      hY.comap_le hX.comap_le hδ.comap_le hCI.symm ⟨{true}, measurableSet_singleton true, rfl⟩⟩
  refine ProbabilityTheory.CondIndep.symm
    (TauCeti.Probability.condIndep_of_indicator_condExp_eq
      hY.comap_le hX.comap_le hδ.comap_le fun s hs ↦ ?_)
  rcases hs with ⟨t, _, rfl⟩
  by_cases ht : true ∈ t <;> by_cases hf : false ∈ t
  · have h_univ : δB ⁻¹' t = Set.univ := by ext ω; cases h : δB ω <;> simp [h, ht, hf]
    rw [h_univ]
    have hu₁ : μ[Set.univ.indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap Y inferInstance ⊔ MeasurableSpace.comap X inferInstance] =
        fun _ ↦ (1 : ℝ) := by
      simpa using condExp_const (sup_le hY.comap_le hX.comap_le) (1 : ℝ)
    have hu₂ : μ[Set.univ.indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap X inferInstance] = fun _ ↦ (1 : ℝ) := by
      simpa using condExp_const hX.comap_le (1 : ℝ)
    rw [hu₁, hu₂]
  · have h_true : δB ⁻¹' t = {ω | δB ω = true} := by
      ext ω; cases h : δB ω <;> simp [h, ht, hf]
    rwa [h_true]
  · have h_false : δB ⁻¹' t = {ω | δB ω = false} := by
      ext ω; cases h : δB ω <;> simp [h, ht, hf]
    rw [h_false]
    refine (ProbabilityTheory.condExp_indicator_false_ae_eq_one_sub_propensityScore
      (sup_le hY.comap_le hX.comap_le) hδ).trans ?_
    refine EventuallyEq.trans ?_
      (ProbabilityTheory.condExp_indicator_false_ae_eq_one_sub_propensityScore
        hX.comap_le hδ).symm
    rw [ProbabilityTheory.propensityScore_def, ProbabilityTheory.propensityScore_def]
    exact EventuallyEq.sub EventuallyEq.rfl hEq
  · have h_empty : δB ⁻¹' t = ∅ := by ext ω; cases h : δB ω <;> simp [h, ht, hf]
    rw [h_empty]; simp

/-- **Kim et al. (2021) sufficiency of positivity and ignorability for transportability**:
on a probability space `(Ω, μ)` with measurable `X`, `Y`, and `δB`, `IsPositiveSelection X δB μ`
and `IsIgnorableSelection X Y δB μ` imply `IsTransportableSelection X Y δB μ`. -/
theorem IsIgnorableSelection.isTransportableSelection {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin p)} {Y : Ω → ℝ} {δB : Ω → Bool} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : Measurable X) (hY : Measurable Y) (hδ : Measurable δB)
    (hPos : IsPositiveSelection X δB μ) (hIgn : IsIgnorableSelection X Y δB μ) :
    IsTransportableSelection X Y δB μ := by
  let Bset : Set Ω := {ω | δB ω = true}
  have hB_meas : MeasurableSet Bset := hδ (measurableSet_singleton true)
  have hB_ne_zero : μ Bset ≠ 0 := hPos.measure_true_ne_zero hX hδ
  let μB : Measure Ω := μ[|Bset]
  have hμB_prob : IsProbabilityMeasure μB := ProbabilityTheory.cond_isProbabilityMeasure hB_ne_zero
  let c : ℝ := (μ.real Bset)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (ENNReal.toReal_pos hB_ne_zero (measure_ne_top μ Bset))
  let ek : EuclideanSpace ℝ (Fin p) → ℝ :=
    fun x ↦ (ProbabilityTheory.condDistrib δB X μ x).real {true}
  have hek_meas : Measurable ek :=
    (ProbabilityTheory.Kernel.measurable_coe _ (measurableSet_singleton true)).ennreal_toReal
  have hek_nonneg : ∀ x, 0 ≤ ek x := fun _ ↦ measureReal_nonneg
  have hek_ae_prop : (fun ω ↦ ek (X ω)) =ᵐ[μ]
      ProbabilityTheory.propensityScore δB (MeasurableSpace.comap X inferInstance) μ :=
    ProbabilityTheory.condDistrib_ae_eq_condExp (μ := μ) hX hδ (measurableSet_singleton true)
  let dens : EuclideanSpace ℝ (Fin p) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (c * ek x)
  have hdens_meas : Measurable dens := (measurable_const.mul hek_meas).ennreal_ofReal
  have hmapX_eq : μB.map X = (μ.map X).withDensity dens := by
    ext S hS
    rw [Measure.map_apply hX hS, withDensity_apply _ hS]
    have hcond : μB (X ⁻¹' S) = (μ Bset)⁻¹ * μ (Bset ∩ X ⁻¹' S) :=
      ProbabilityTheory.cond_apply hB_meas μ (X ⁻¹' S)
    have hlhs_real : (μB (X ⁻¹' S)).toReal = c * μ.real (Bset ∩ X ⁻¹' S) := by
      rw [hcond, ENNReal.toReal_mul, ENNReal.toReal_inv]; rfl
    have hset_int : μ.real (Bset ∩ X ⁻¹' S) = ∫ x in S, ek x ∂(μ.map X) := by
      have h1 : μ.real (Bset ∩ X ⁻¹' S) =
          ∫ ω in X ⁻¹' S, Bset.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
        rw [setIntegral_indicator hB_meas, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
      have h2 := (setIntegral_condExp (μ := μ) hX.comap_le
        ((integrable_const (1 : ℝ)).indicator hB_meas) ⟨S, hS, rfl⟩).symm
      have h3 := setIntegral_congr_ae (hX hS) (hek_ae_prop.symm.mono fun _ h _ ↦ h)
      have h4 : ∫ ω in X ⁻¹' S, ek (X ω) ∂μ = ∫ x in S, ek x ∂(μ.map X) :=
        (setIntegral_map hS hek_meas.aestronglyMeasurable hX.aemeasurable).symm
      exact h1.trans (h2.trans (h3.trans h4))
    have h_int_nonneg : ∀ x, 0 ≤ c * ek x := fun x ↦ mul_nonneg hc_pos.le (hek_nonneg x)
    have h_int_bdd : Integrable (fun x ↦ c * ek x) ((μ.map X).restrict S) :=
      Integrable.of_mem_Icc 0 c (measurable_const.mul hek_meas).aemeasurable
        (ae_of_all _ fun x ↦ ⟨h_int_nonneg x, mul_le_of_le_one_right hc_pos.le measureReal_le_one⟩)
    have hrhs : ∫⁻ x in S, dens x ∂(μ.map X) = ENNReal.ofReal (∫ x in S, c * ek x ∂(μ.map X)) :=
      (ofReal_integral_eq_lintegral_ofReal h_int_bdd (ae_of_all _ h_int_nonneg)).symm
    rw [hrhs, integral_const_mul, ← hset_int, ← hlhs_real,
      ENNReal.ofReal_toReal (measure_ne_top μB _)]
  have hcomp_eq : μB.map (fun ω ↦ (X ω, Y ω)) =
      (μB.map X) ⊗ₘ ProbabilityTheory.condDistrib Y X μ := by
    refine Measure.ext_prod fun {S} {T} hS hT ↦ ?_
    have hXY_meas : Measurable (fun ω ↦ (X ω, Y ω)) := hX.prodMk hY
    rw [Measure.map_apply hXY_meas (hS.prod hT), Measure.compProd_apply_prod hS hT]
    change μB (X ⁻¹' S ∩ Y ⁻¹' T) = _
    have hcond : μB (X ⁻¹' S ∩ Y ⁻¹' T) = (μ Bset)⁻¹ * μ (Bset ∩ (X ⁻¹' S ∩ Y ⁻¹' T)) :=
      ProbabilityTheory.cond_apply hB_meas μ (X ⁻¹' S ∩ Y ⁻¹' T)
    have hlhs_real : (μB (X ⁻¹' S ∩ Y ⁻¹' T)).toReal = c * μ.real (Bset ∩ (X ⁻¹' S ∩ Y ⁻¹' T)) :=
      by rw [hcond, ENNReal.toReal_mul, ENNReal.toReal_inv]; rfl
    have hST_comap : MeasurableSet[MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance]
        (X ⁻¹' S ∩ Y ⁻¹' T) := ⟨S ×ˢ T, hS.prod hT, rfl⟩
    have hrect_int : μ.real (Bset ∩ (X ⁻¹' S ∩ Y ⁻¹' T)) =
        ∫ x in S, ek x * (ProbabilityTheory.condDistrib Y X μ x).real T ∂(μ.map X) := by
      have h1 : μ.real (Bset ∩ (X ⁻¹' S ∩ Y ⁻¹' T)) =
          ∫ ω in X ⁻¹' S ∩ Y ⁻¹' T, Bset.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
        rw [setIntegral_indicator hB_meas, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
      have h2 := (setIntegral_condExp (μ := μ) hXY_meas.comap_le
        ((integrable_const (1 : ℝ)).indicator hB_meas) hST_comap).symm
      have h3 : ∫ ω in X ⁻¹' S ∩ Y ⁻¹' T,
            ProbabilityTheory.propensityScore δB
              (MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance) μ ω ∂μ =
          ∫ ω in X ⁻¹' S ∩ Y ⁻¹' T, ek (X ω) ∂μ := by
        refine setIntegral_congr_ae ((hX hS).inter (hY hT)) ?_
        filter_upwards [hIgn, hek_ae_prop] with ω h1ω h2ω _ using h1ω.trans h2ω.symm
      have h4 : ∫ ω in X ⁻¹' S ∩ Y ⁻¹' T, ek (X ω) ∂μ =
          ∫ ω in X ⁻¹' S, ek (X ω) * (Y ⁻¹' T).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
        have hfun : (Y ⁻¹' T).indicator (fun ω ↦ ek (X ω)) =
            fun ω ↦ ek (X ω) * (Y ⁻¹' T).indicator (fun _ ↦ (1 : ℝ)) ω := by
          ext ω; by_cases hω : ω ∈ Y ⁻¹' T <;> simp [hω]
        have h4a : ∫ ω in X ⁻¹' S, (Y ⁻¹' T).indicator (fun ω' ↦ ek (X ω')) ω ∂μ =
            ∫ ω in X ⁻¹' S ∩ Y ⁻¹' T, ek (X ω) ∂μ := setIntegral_indicator (hY hT)
        rw [← h4a, hfun]
      have hcdY := ProbabilityTheory.condDistrib_ae_eq_condExp (μ := μ) hX hY hT
      have hek_sm : StronglyMeasurable[MeasurableSpace.comap X inferInstance]
          (fun ω ↦ ek (X ω)) := (hek_meas.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
      have hindY_int : Integrable ((Y ⁻¹' T).indicator (fun _ ↦ (1 : ℝ))) μ :=
        (integrable_const (1 : ℝ)).indicator (hY hT)
      have hprod_int : Integrable
          (fun ω ↦ ek (X ω) * (Y ⁻¹' T).indicator (fun _ ↦ (1 : ℝ)) ω) μ := by
        refine Integrable.of_mem_Icc 0 1
          ((hek_meas.comp hX).mul (measurable_const.indicator (hY hT))).aemeasurable
          (ae_of_all _ fun ω ↦ ?_)
        by_cases hω : ω ∈ Y ⁻¹' T
        · simp only [Set.indicator_of_mem hω, mul_one]; exact ⟨hek_nonneg _, measureReal_le_one⟩
        · simp [hω]
      have hce_pull := (condExp_mul_of_stronglyMeasurable_left hek_sm hprod_int hindY_int).trans
        (EventuallyEq.mul EventuallyEq.rfl hcdY.symm)
      have h5 : ∫ ω in X ⁻¹' S, ek (X ω) * (Y ⁻¹' T).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ =
          ∫ ω in X ⁻¹' S, ek (X ω) * (ProbabilityTheory.condDistrib Y X μ (X ω)).real T ∂μ := by
        rw [← setIntegral_condExp hX.comap_le hprod_int ⟨S, hS, rfl⟩]
        exact setIntegral_congr_ae (hX hS) (hce_pull.mono fun _ h _ ↦ h)
      have hm_rhs : Measurable
          (fun x ↦ ek x * (ProbabilityTheory.condDistrib Y X μ x).real T) :=
        hek_meas.mul ((ProbabilityTheory.Kernel.measurable_coe _ hT).ennreal_toReal)
      have h6 : ∫ ω in X ⁻¹' S,
            ek (X ω) * (ProbabilityTheory.condDistrib Y X μ (X ω)).real T ∂μ =
          ∫ x in S, ek x * (ProbabilityTheory.condDistrib Y X μ x).real T ∂(μ.map X) :=
        (setIntegral_map hS hm_rhs.aestronglyMeasurable hX.aemeasurable).symm
      exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))
    have hrhs_lint : ∫⁻ x in S, ProbabilityTheory.condDistrib Y X μ x T ∂(μB.map X) =
        ENNReal.ofReal
          (∫ x in S, (c * ek x) * (ProbabilityTheory.condDistrib Y X μ x).real T ∂(μ.map X)) := by
      rw [hmapX_eq, setLIntegral_withDensity_eq_setLIntegral_mul _ hdens_meas
        (ProbabilityTheory.Kernel.measurable_coe _ hT) hS]
      have h_lint_eq :
          ∫⁻ x in S, (dens * fun a ↦ ProbabilityTheory.condDistrib Y X μ a T) x ∂(μ.map X) =
          ∫⁻ x in S, ENNReal.ofReal
            ((c * ek x) * (ProbabilityTheory.condDistrib Y X μ x).real T) ∂(μ.map X) :=
        lintegral_congr fun x ↦ by
          simp only [Pi.mul_apply, dens]
          rw [ENNReal.ofReal_mul (mul_nonneg hc_pos.le (hek_nonneg x)), Measure.real,
            ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rw [h_lint_eq]
      have h_nonneg : ∀ x, 0 ≤ (c * ek x) * (ProbabilityTheory.condDistrib Y X μ x).real T :=
        fun x ↦ mul_nonneg (mul_nonneg hc_pos.le (hek_nonneg x)) measureReal_nonneg
      have h_bdd : Integrable
          (fun x ↦ (c * ek x) * (ProbabilityTheory.condDistrib Y X μ x).real T)
          ((μ.map X).restrict S) := by
        refine Integrable.of_mem_Icc 0 c
          ((measurable_const.mul hek_meas).mul
            ((ProbabilityTheory.Kernel.measurable_coe _ hT).ennreal_toReal)).aemeasurable
          (ae_of_all _ fun x ↦ ⟨h_nonneg x, ?_⟩)
        have hcek : c * ek x ≤ c := mul_le_of_le_one_right hc_pos.le measureReal_le_one
        exact (mul_le_of_le_one_right
          (mul_nonneg hc_pos.le (hek_nonneg x)) measureReal_le_one).trans hcek
      exact (ofReal_integral_eq_lintegral_ofReal h_bdd (ae_of_all _ h_nonneg)).symm
    have hmul_pull :
        ∫ x in S, (c * ek x) * (ProbabilityTheory.condDistrib Y X μ x).real T ∂(μ.map X) =
          c * ∫ x in S, ek x * (ProbabilityTheory.condDistrib Y X μ x).real T ∂(μ.map X) := by
      simp_rw [mul_assoc]; exact integral_const_mul c _
    rw [hrhs_lint, hmul_pull, ← hrect_int, ← hlhs_real,
      ENNReal.ofReal_toReal (measure_ne_top μB _)]
  have hae_μB :=
    ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hX hY hcomp_eq
  have hdens_pos : ∀ᵐ x ∂(μ.map X), dens x ≠ 0 := by
    have hm_ne : MeasurableSet {x | dens x ≠ 0} := hdens_meas (measurableSet_singleton 0).compl
    rw [ae_map_iff hX.aemeasurable hm_ne]
    filter_upwards [hek_ae_prop, hPos] with ω hek_ω hpos_ω
    have hek_pos : 0 < ek (X ω) := by rwa [hek_ω]
    exact (ENNReal.ofReal_pos.mpr (mul_pos hc_pos hek_pos)).ne'
  rw [isTransportableSelection_iff]
  exact (withDensity_ae_eq hdens_meas.aemeasurable hdens_pos).mp (hmapX_eq ▸ hae_μB)

private noncomputable def mnarMeasure : Measure (Bool × Bool) :=
  (3 : ℝ≥0∞)⁻¹ • (Measure.dirac (false, false) + Measure.dirac (false, true) +
    Measure.dirac (true, true))

private instance instIsProbabilityMeasureMnar : IsProbabilityMeasure mnarMeasure := by
  constructor
  rw [mnarMeasure, smul_apply, add_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
  simp only [Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul]
  have h111 : (1 : ℝ≥0∞) + 1 + 1 = 3 := by norm_num
  rw [h111]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma integral_mnarMeasure (f : Bool × Bool → ℝ) :
    ∫ ω, f ω ∂mnarMeasure = (f (false, false) + f (false, true) + f (true, true)) / 3 := by
  rw [mnarMeasure, integral_smul_measure,
    integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_dirac, integral_dirac, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    smul_eq_mul]; ring

/-- Concrete missing-not-at-random (MNAR) counterexample demonstrating that `IsPositiveSelection`
alone does not imply either `IsIgnorableSelection` or `IsTransportableSelection`. -/
theorem exists_not_isTransportableSelection_of_not_ignorable :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : Ω → EuclideanSpace ℝ (Fin 0)) (Y : Ω → ℝ) (δB : Ω → Bool),
      Measurable X ∧ Measurable Y ∧ Measurable δB ∧ IsPositiveSelection X δB μ ∧
      ¬ IsIgnorableSelection X Y δB μ ∧ ¬ IsTransportableSelection X Y δB μ := by
  let X : Bool × Bool → EuclideanSpace ℝ (Fin 0) := fun _ ↦ 0
  let Y : Bool × Bool → ℝ := fun ω ↦ if ω.2 then 1 else 0
  let δB : Bool × Bool → Bool := Prod.fst
  have hmX_bot : MeasurableSpace.comap X inferInstance = ⊥ := by
    refine eq_bot_iff.mpr fun s hs ↦ ?_
    rcases hs with ⟨t, _, rfl⟩
    rw [MeasurableSpace.measurableSet_bot_iff]
    by_cases h0 : (0 : EuclideanSpace ℝ (Fin 0)) ∈ t
    · right; ext _; simp [X, h0]
    · left; ext _; simp [X, h0]
  refine ⟨Bool × Bool, inferInstance, inferInstance, mnarMeasure, inferInstance,
    X, Y, δB, measurable_const, Measurable.of_discrete, measurable_fst, ?_, ?_, ?_⟩
  · rw [isPositiveSelection_iff, hmX_bot, ProbabilityTheory.propensityScore_def, condExp_bot]
    refine ae_of_all _ fun _ ↦ ?_
    rw [integral_mnarMeasure]; simp [δB]
  · intro hIgn
    let Sfalse : Set (Bool × Bool) := {ω : Bool × Bool | ω.2 = false}
    have hS_meas : MeasurableSet Sfalse := measurable_snd (measurableSet_singleton false)
    have hS : MeasurableSet[MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance] Sfalse := by
      refine ⟨Set.univ ×ˢ {0}, MeasurableSet.univ.prod (measurableSet_singleton 0), ?_⟩
      ext ⟨_, b⟩; cases b <;> simp [Sfalse, X, Y]
    have hXY_meas : Measurable (fun ω ↦ (X ω, Y ω)) :=
      measurable_const.prodMk Measurable.of_discrete
    have hint1 : ∫ ω in Sfalse, ProbabilityTheory.propensityScore δB
          (MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance) mnarMeasure ω ∂mnarMeasure =
        ∫ ω in Sfalse, {ω | δB ω = true}.indicator (fun _ ↦ (1 : ℝ)) ω ∂mnarMeasure := by
      rw [ProbabilityTheory.propensityScore_def]
      exact setIntegral_condExp (μ := mnarMeasure) hXY_meas.comap_le
        ((integrable_const (1 : ℝ)).indicator (measurable_fst (measurableSet_singleton true))) hS
    have heq : ∫ ω in Sfalse, ProbabilityTheory.propensityScore δB
          (MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance) mnarMeasure ω ∂mnarMeasure =
        ∫ ω in Sfalse, ProbabilityTheory.propensityScore δB
          (MeasurableSpace.comap X inferInstance) mnarMeasure ω ∂mnarMeasure :=
      setIntegral_congr_ae hS_meas (hIgn.mono fun _ h _ ↦ h)
    rw [heq, hmX_bot, ProbabilityTheory.propensityScore_def, condExp_bot,
      ← integral_indicator hS_meas, ← integral_indicator hS_meas,
      integral_mnarMeasure, integral_mnarMeasure, integral_mnarMeasure] at hint1
    simp [Sfalse, δB] at hint1
  · intro hTrans
    rw [isTransportableSelection_iff] at hTrans
    have hpreX : X ⁻¹' {(0 : EuclideanSpace ℝ (Fin 0))} = Set.univ := by ext _; simp [X]
    have hmap0 : mnarMeasure.map X {0} = 1 := by
      rw [Measure.map_apply (f := X) measurable_const (measurableSet_singleton 0), hpreX,
        measure_univ]
    have h0_eq : ProbabilityTheory.condDistrib Y X (mnarMeasure[|{ω | δB ω = true}]) 0 =
        ProbabilityTheory.condDistrib Y X mnarMeasure 0 := by
      by_contra hne
      have hnull : (mnarMeasure.map X)
          {x | ProbabilityTheory.condDistrib Y X (mnarMeasure[|{ω | δB ω = true}]) x ≠
            ProbabilityTheory.condDistrib Y X mnarMeasure x} = 0 := hTrans
      have h0_zero := measure_mono_null (Set.singleton_subset_iff.mpr hne) hnull
      exact one_ne_zero (hmap0.symm.trans h0_zero)
    let Bset : Set (Bool × Bool) := {ω | δB ω = true}
    have hB_meas : MeasurableSet Bset := measurable_fst (measurableSet_singleton true)
    have hB_val : mnarMeasure Bset = (3 : ℝ≥0∞)⁻¹ := by
      have hB_eq : Bset = {(true, false), (true, true)} := by
        ext ⟨a, b⟩; cases a <;> cases b <;> simp [Bset, δB]
      rw [hB_eq]; simp [mnarMeasure, smul_apply, smul_eq_mul]
    have hmapB0 : (mnarMeasure[|Bset]).map X {0} = 1 := by
      have _ : IsProbabilityMeasure (mnarMeasure[|Bset]) :=
        ProbabilityTheory.cond_isProbabilityMeasure (by rw [hB_val]; norm_num)
      rw [Measure.map_apply (f := X) measurable_const (measurableSet_singleton 0), hpreX,
        measure_univ]
    have hlhs := ProbabilityTheory.condDistrib_apply_of_ne_zero (X := X) (Y := Y)
      (μ := mnarMeasure[|Bset]) measurable_const Measurable.of_discrete 0
      (by rw [hmapB0]; exact one_ne_zero) {0}
    have hrhs := ProbabilityTheory.condDistrib_apply_of_ne_zero (X := X) (Y := Y)
      (μ := mnarMeasure) measurable_const Measurable.of_discrete 0
      (by rw [hmap0]; exact one_ne_zero) {0}
    have heval : ProbabilityTheory.condDistrib Y X (mnarMeasure[|Bset]) 0 {0} =
        ProbabilityTheory.condDistrib Y X mnarMeasure 0 {0} := by rw [h0_eq]
    rw [hlhs, hrhs, hmapB0, hmap0, inv_one, one_mul, one_mul,
      Measure.map_apply (measurable_const.prodMk Measurable.of_discrete)
        ((measurableSet_singleton 0).prod (measurableSet_singleton 0)),
      Measure.map_apply (measurable_const.prodMk Measurable.of_discrete)
        ((measurableSet_singleton 0).prod (measurableSet_singleton 0))] at heval
    have hpre_zero : (fun a : Bool × Bool ↦ (X a, Y a)) ⁻¹' ({0} ×ˢ {0}) =
        {(false, false), (true, false)} := by ext ⟨a, b⟩; cases a <;> cases b <;> simp [X, Y]
    have hinter_B : Bset ∩ {(false, false), (true, false)} = {(true, false)} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [Bset, δB]
    rw [hpre_zero, ProbabilityTheory.cond_apply hB_meas, hinter_B, hB_val] at heval
    simp [mnarMeasure, smul_apply, smul_eq_mul] at heval
    exact ENNReal.inv_ne_zero.mpr (by norm_num) heval.symm

end SelectionConditions

/-! ### 5. Proposed and Alternative CDF, Quantile, and Variance Estimators -/

section Estimators

variable {Ω U : Type*} [MeasurableSpace Ω] {p q : ℕ}

section ResidualCdf

variable (B : Finset U) (y : U → ℝ) (X : U → EuclideanSpace ℝ (Fin p))
  (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
  (ν : EuclideanSpace ℝ (Fin p) → ℝ)

/-- Empirical cumulative distribution function of estimated residuals on sample `B : Finset U`:
`Ĝ(r; β) = (#B)⁻¹ * ∑ j ∈ B, if modelResidual y X m ν j β ≤ r then 1 else 0`. -/
noncomputable def empResidualCdf (β : EuclideanSpace ℝ (Fin q)) (r : ℝ) : ℝ :=
  (#B : ℝ)⁻¹ * ∑ j ∈ B, if modelResidual y X m ν j β ≤ r then 1 else 0

/-- Function-level unfolding of `empResidualCdf`. -/
theorem empResidualCdf_def (β : EuclideanSpace ℝ (Fin q)) :
    empResidualCdf B y X m ν β =
      fun r ↦ (#B : ℝ)⁻¹ * ∑ j ∈ B, if modelResidual y X m ν j β ≤ r then 1 else 0 := rfl

/-- Pointwise evaluation of `empResidualCdf`. -/
@[simp, grind =] theorem empResidualCdf_apply (β : EuclideanSpace ℝ (Fin q)) (r : ℝ) :
    empResidualCdf B y X m ν β r =
      (#B : ℝ)⁻¹ * ∑ j ∈ B, if modelResidual y X m ν j β ≤ r then 1 else 0 := rfl

/-- Nonnegativity of `empResidualCdf`. -/
theorem empResidualCdf_nonneg (β : EuclideanSpace ℝ (Fin q)) (r : ℝ) :
    0 ≤ empResidualCdf B y X m ν β r :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)

/-- Upper bound `empResidualCdf B y X m ν β r ≤ 1`. -/
theorem empResidualCdf_le_one (β : EuclideanSpace ℝ (Fin q)) (r : ℝ) :
    empResidualCdf B y X m ν β r ≤ 1 := by
  rw [empResidualCdf_apply]
  by_cases hB : #B = 0
  · simp [hB]
  · have hpos : (0 : ℝ) < #B := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB)
    have hsum : (∑ j ∈ B, if modelResidual y X m ν j β ≤ r then (1 : ℝ) else 0) ≤
        ∑ _j ∈ B, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    exact (inv_mul_le_iff₀ hpos).mpr (by linarith)

/-- Monotonicity of `empResidualCdf` in the residual threshold `r`. -/
theorem monotone_empResidualCdf (β : EuclideanSpace ℝ (Fin q)) :
    Monotone (empResidualCdf B y X m ν β) :=
  fun _ _ hr ↦ mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun _ _ ↦ by
      split_ifs with h1 h2; exacts [le_rfl, absurd (h1.trans hr) h2, zero_le_one, le_rfl])
    (inv_nonneg.mpr (Nat.cast_nonneg _))

end ResidualCdf

/-- Naive empirical CDF estimator `F̂_B(t) = (#B)⁻¹ * ∑ j ∈ B, if y j ≤ t then 1 else 0`. -/
noncomputable def naiveCdfEst (B : Finset U) (y : U → ℝ) (t : ℝ) : ℝ :=
  (#B : ℝ)⁻¹ * ∑ j ∈ B, if y j ≤ t then 1 else 0

/-- Function-level unfolding of `naiveCdfEst`. -/
theorem naiveCdfEst_def (B : Finset U) (y : U → ℝ) :
    naiveCdfEst B y = fun t ↦ (#B : ℝ)⁻¹ * ∑ j ∈ B, if y j ≤ t then 1 else 0 := rfl

/-- Pointwise evaluation of `naiveCdfEst`. -/
@[simp, grind =] theorem naiveCdfEst_apply (B : Finset U) (y : U → ℝ) (t : ℝ) :
    naiveCdfEst B y t = (#B : ℝ)⁻¹ * ∑ j ∈ B, if y j ≤ t then 1 else 0 := rfl

/-- Naive quantile estimator `T̂_B(α) = inf {t : F̂_B(t) ≥ α}` based on sample `B`. -/
noncomputable def naiveQuantileEst (B : Finset U) (y : U → ℝ) (α : ℝ) : ℝ :=
  ProbabilityTheory.genInvCdf (naiveCdfEst B y) α

/-- Function-level unfolding of `naiveQuantileEst`. -/
theorem naiveQuantileEst_def (B : Finset U) (y : U → ℝ) :
    naiveQuantileEst B y = ProbabilityTheory.genInvCdf (naiveCdfEst B y) := rfl

/-- Pointwise evaluation of `naiveQuantileEst`. -/
@[simp, grind =] theorem naiveQuantileEst_apply (B : Finset U) (y : U → ℝ) (α : ℝ) :
    naiveQuantileEst B y α = ProbabilityTheory.genInvCdf (naiveCdfEst B y) α := rfl

section FinitePopEstimators

variable [Fintype U] (μ : Measure Ω) (A B : Ω → Finset U) (Y : Ω → U → ℝ)
  (X : U → EuclideanSpace ℝ (Fin p))
  (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
  (ν : EuclideanSpace ℝ (Fin p) → ℝ)

/-- Residual-based integrated CDF estimator `F̂_R(t; β)` at fixed parameter `β`. -/
noncomputable def residualCdfEstAt (β : EuclideanSpace ℝ (Fin q)) (t : ℝ) (ω : Ω) : ℝ :=
  (Fintype.card U : ℝ)⁻¹ * ∑ i ∈ A ω, (ProbabilityTheory.inclusionProb μ A i)⁻¹ *
    empResidualCdf (B ω) (Y ω) X m ν β (stdThreshold X m ν i t β)

/-- Function-level unfolding of `residualCdfEstAt`. -/
theorem residualCdfEstAt_def (β : EuclideanSpace ℝ (Fin q)) (t : ℝ) :
    residualCdfEstAt μ A B Y X m ν β t = fun ω ↦ (Fintype.card U : ℝ)⁻¹ *
      ∑ i ∈ A ω, (ProbabilityTheory.inclusionProb μ A i)⁻¹ *
        empResidualCdf (B ω) (Y ω) X m ν β (stdThreshold X m ν i t β) := rfl

/-- Pointwise evaluation of `residualCdfEstAt`. -/
@[simp, grind =] theorem residualCdfEstAt_apply (β : EuclideanSpace ℝ (Fin q)) (t : ℝ) (ω : Ω) :
    residualCdfEstAt μ A B Y X m ν β t ω = (Fintype.card U : ℝ)⁻¹ *
      ∑ i ∈ A ω, (ProbabilityTheory.inclusionProb μ A i)⁻¹ *
        empResidualCdf (B ω) (Y ω) X m ν β (stdThreshold X m ν i t β) := rfl

/-- Attainable residual-based integrated CDF estimator `F̂_R(t; β̂(ω))`. -/
noncomputable def residualCdfEst (β_hat : Ω → EuclideanSpace ℝ (Fin q)) (t : ℝ) (ω : Ω) : ℝ :=
  residualCdfEstAt μ A B Y X m ν (β_hat ω) t ω

/-- Function-level unfolding of `residualCdfEst`. -/
theorem residualCdfEst_def (β_hat : Ω → EuclideanSpace ℝ (Fin q)) (t : ℝ) :
    residualCdfEst μ A B Y X m ν β_hat t =
      fun ω ↦ residualCdfEstAt μ A B Y X m ν (β_hat ω) t ω := rfl

/-- Pointwise evaluation of `residualCdfEst` in terms of `residualCdfEstAt`. -/
theorem residualCdfEst_apply (β_hat : Ω → EuclideanSpace ℝ (Fin q)) (t : ℝ) (ω : Ω) :
    residualCdfEst μ A B Y X m ν β_hat t ω = residualCdfEstAt μ A B Y X m ν (β_hat ω) t ω := rfl

/-- Finite-population pseudo-CDF `F_N(t; β*) = N⁻¹ * ∑ u : U, G_N(R_u(t; β*))`. -/
noncomputable def popPseudoCdf (y : U → ℝ) (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β : EuclideanSpace ℝ (Fin q)) (t : ℝ) : ℝ :=
  (Fintype.card U : ℝ)⁻¹ *
    ∑ u : U, empResidualCdf Finset.univ y X m ν β (stdThreshold X m ν u t β)

/-- Function-level unfolding of `popPseudoCdf`. -/
theorem popPseudoCdf_def (y : U → ℝ) (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β : EuclideanSpace ℝ (Fin q)) :
    popPseudoCdf y X m ν β = fun t ↦ (Fintype.card U : ℝ)⁻¹ *
      ∑ u : U, empResidualCdf Finset.univ y X m ν β (stdThreshold X m ν u t β) := rfl

/-- Pointwise evaluation of `popPseudoCdf`. -/
@[simp, grind =] theorem popPseudoCdf_apply (y : U → ℝ) (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β : EuclideanSpace ℝ (Fin q)) (t : ℝ) :
    popPseudoCdf y X m ν β t = (Fintype.card U : ℝ)⁻¹ *
      ∑ u : U, empResidualCdf Finset.univ y X m ν β (stdThreshold X m ν u t β) := rfl

/-- Double-sum expansion of `popPseudoCdf`. -/
theorem popPseudoCdf_eq_double_sum (y : U → ℝ) (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β : EuclideanSpace ℝ (Fin q)) (t : ℝ) :
    popPseudoCdf y X m ν β t = (Fintype.card U : ℝ)⁻¹ * ∑ u : U, (Fintype.card U : ℝ)⁻¹ *
      ∑ v : U, if modelResidual y X m ν v β ≤ stdThreshold X m ν u t β then 1 else 0 := by
  rw [popPseudoCdf_apply]
  exact congrArg _ (Finset.sum_congr rfl fun u _ ↦ by rw [empResidualCdf_apply, Finset.card_univ])

/-- First component `Ṽ_1` of the variance estimator at fixed parameter `β`. -/
noncomputable def varEstComp1At (β : EuclideanSpace ℝ (Fin q)) (t : ℝ) (ω : Ω) : ℝ :=
  (((#(B ω) : ℝ) - 1) * (Fintype.card U : ℝ) ^ 2)⁻¹ * ∑ h ∈ A ω, ∑ i ∈ A ω,
    (jointInclusionProb μ A h i)⁻¹ *
      (jointInclusionProb μ A h i /
        (ProbabilityTheory.inclusionProb μ A h * ProbabilityTheory.inclusionProb μ A i) - 1) *
      ((#(B ω) : ℝ) * empResidualCdf (B ω) (Y ω) X m ν β (stdThreshold X m ν h t β) *
        empResidualCdf (B ω) (Y ω) X m ν β (stdThreshold X m ν i t β) -
        empResidualCdf (B ω) (Y ω) X m ν β
          (min (stdThreshold X m ν h t β) (stdThreshold X m ν i t β)))

/-- Function-level unfolding of `varEstComp1At`. -/
theorem varEstComp1At_def (β : EuclideanSpace ℝ (Fin q)) (t : ℝ) :
    varEstComp1At μ A B Y X m ν β t =
      fun ω ↦ (((#(B ω) : ℝ) - 1) * (Fintype.card U : ℝ) ^ 2)⁻¹ * ∑ h ∈ A ω, ∑ i ∈ A ω,
        (jointInclusionProb μ A h i)⁻¹ *
          (jointInclusionProb μ A h i /
            (ProbabilityTheory.inclusionProb μ A h * ProbabilityTheory.inclusionProb μ A i) - 1) *
          ((#(B ω) : ℝ) * empResidualCdf (B ω) (Y ω) X m ν β (stdThreshold X m ν h t β) *
            empResidualCdf (B ω) (Y ω) X m ν β (stdThreshold X m ν i t β) -
            empResidualCdf (B ω) (Y ω) X m ν β
              (min (stdThreshold X m ν h t β) (stdThreshold X m ν i t β))) := rfl

/-- Pointwise evaluation of `varEstComp1At`. -/
theorem varEstComp1At_apply (β : EuclideanSpace ℝ (Fin q)) (t : ℝ) (ω : Ω) :
    varEstComp1At μ A B Y X m ν β t ω =
      (((#(B ω) : ℝ) - 1) * (Fintype.card U : ℝ) ^ 2)⁻¹ * ∑ h ∈ A ω, ∑ i ∈ A ω,
        (jointInclusionProb μ A h i)⁻¹ *
          (jointInclusionProb μ A h i /
            (ProbabilityTheory.inclusionProb μ A h * ProbabilityTheory.inclusionProb μ A i) - 1) *
          ((#(B ω) : ℝ) * empResidualCdf (B ω) (Y ω) X m ν β (stdThreshold X m ν h t β) *
            empResidualCdf (B ω) (Y ω) X m ν β (stdThreshold X m ν i t β) -
            empResidualCdf (B ω) (Y ω) X m ν β
              (min (stdThreshold X m ν h t β) (stdThreshold X m ν i t β))) := rfl

/-- Second component `Ṽ_2` of the variance estimator at fixed parameter `β`. -/
noncomputable def varEstComp2At (β : EuclideanSpace ℝ (Fin q)) (t : ℝ) (ω : Ω) : ℝ :=
  (((#(B ω) : ℝ) - 1) * (Fintype.card U : ℝ) ^ 2)⁻¹ * ∑ h ∈ A ω, ∑ i ∈ A ω,
    (jointInclusionProb μ A h i)⁻¹ *
      (jointInclusionProb μ A h i /
        (ProbabilityTheory.inclusionProb μ A h * ProbabilityTheory.inclusionProb μ A i)) *
      (empResidualCdf (B ω) (Y ω) X m ν β
          (min (stdThreshold X m ν h t β) (stdThreshold X m ν i t β)) -
        empResidualCdf (B ω) (Y ω) X m ν β (stdThreshold X m ν h t β) *
          empResidualCdf (B ω) (Y ω) X m ν β (stdThreshold X m ν i t β))

/-- Function-level unfolding of `varEstComp2At`. -/
theorem varEstComp2At_def (β : EuclideanSpace ℝ (Fin q)) (t : ℝ) :
    varEstComp2At μ A B Y X m ν β t =
      fun ω ↦ (((#(B ω) : ℝ) - 1) * (Fintype.card U : ℝ) ^ 2)⁻¹ * ∑ h ∈ A ω, ∑ i ∈ A ω,
        (jointInclusionProb μ A h i)⁻¹ *
          (jointInclusionProb μ A h i /
            (ProbabilityTheory.inclusionProb μ A h * ProbabilityTheory.inclusionProb μ A i)) *
          (empResidualCdf (B ω) (Y ω) X m ν β
              (min (stdThreshold X m ν h t β) (stdThreshold X m ν i t β)) -
            empResidualCdf (B ω) (Y ω) X m ν β (stdThreshold X m ν h t β) *
              empResidualCdf (B ω) (Y ω) X m ν β (stdThreshold X m ν i t β)) := rfl

/-- Pointwise evaluation of `varEstComp2At`. -/
theorem varEstComp2At_apply (β : EuclideanSpace ℝ (Fin q)) (t : ℝ) (ω : Ω) :
    varEstComp2At μ A B Y X m ν β t ω =
      (((#(B ω) : ℝ) - 1) * (Fintype.card U : ℝ) ^ 2)⁻¹ * ∑ h ∈ A ω, ∑ i ∈ A ω,
        (jointInclusionProb μ A h i)⁻¹ *
          (jointInclusionProb μ A h i /
            (ProbabilityTheory.inclusionProb μ A h * ProbabilityTheory.inclusionProb μ A i)) *
          (empResidualCdf (B ω) (Y ω) X m ν β
              (min (stdThreshold X m ν h t β) (stdThreshold X m ν i t β)) -
            empResidualCdf (B ω) (Y ω) X m ν β (stdThreshold X m ν h t β) *
              empResidualCdf (B ω) (Y ω) X m ν β (stdThreshold X m ν i t β)) := rfl

/-- Conceptual (unobtainable) two-component variance estimator `Ṽ(t; β*) = Ṽ_1 + Ṽ_2`. -/
noncomputable def varEstAt (β : EuclideanSpace ℝ (Fin q)) (t : ℝ) (ω : Ω) : ℝ :=
  varEstComp1At μ A B Y X m ν β t ω + varEstComp2At μ A B Y X m ν β t ω

/-- Function-level unfolding of `varEstAt`. -/
theorem varEstAt_def (β : EuclideanSpace ℝ (Fin q)) (t : ℝ) :
    varEstAt μ A B Y X m ν β t =
      fun ω ↦ varEstComp1At μ A B Y X m ν β t ω + varEstComp2At μ A B Y X m ν β t ω := rfl

/-- Pointwise evaluation of `varEstAt`. -/
@[simp, grind =] theorem varEstAt_apply (β : EuclideanSpace ℝ (Fin q)) (t : ℝ) (ω : Ω) :
    varEstAt μ A B Y X m ν β t ω =
      varEstComp1At μ A B Y X m ν β t ω + varEstComp2At μ A B Y X m ν β t ω := rfl

/-- First component `V̂_1` of the obtainable variance estimator evaluated at `β_hat ω`. -/
noncomputable def varEstComp1 (β_hat : Ω → EuclideanSpace ℝ (Fin q)) (t : ℝ) (ω : Ω) : ℝ :=
  varEstComp1At μ A B Y X m ν (β_hat ω) t ω

/-- Function-level unfolding of `varEstComp1`. -/
theorem varEstComp1_def (β_hat : Ω → EuclideanSpace ℝ (Fin q)) (t : ℝ) :
    varEstComp1 μ A B Y X m ν β_hat t =
      fun ω ↦ varEstComp1At μ A B Y X m ν (β_hat ω) t ω := rfl

/-- Pointwise evaluation of `varEstComp1` in terms of `varEstComp1At`. -/
theorem varEstComp1_apply (β_hat : Ω → EuclideanSpace ℝ (Fin q)) (t : ℝ) (ω : Ω) :
    varEstComp1 μ A B Y X m ν β_hat t ω = varEstComp1At μ A B Y X m ν (β_hat ω) t ω := rfl

/-- Second component `V̂_2` of the obtainable variance estimator evaluated at `β_hat ω`. -/
noncomputable def varEstComp2 (β_hat : Ω → EuclideanSpace ℝ (Fin q)) (t : ℝ) (ω : Ω) : ℝ :=
  varEstComp2At μ A B Y X m ν (β_hat ω) t ω

/-- Function-level unfolding of `varEstComp2`. -/
theorem varEstComp2_def (β_hat : Ω → EuclideanSpace ℝ (Fin q)) (t : ℝ) :
    varEstComp2 μ A B Y X m ν β_hat t =
      fun ω ↦ varEstComp2At μ A B Y X m ν (β_hat ω) t ω := rfl

/-- Pointwise evaluation of `varEstComp2` in terms of `varEstComp2At`. -/
theorem varEstComp2_apply (β_hat : Ω → EuclideanSpace ℝ (Fin q)) (t : ℝ) (ω : Ω) :
    varEstComp2 μ A B Y X m ν β_hat t ω = varEstComp2At μ A B Y X m ν (β_hat ω) t ω := rfl

/-- Obtainable two-component linearization variance estimator `V̂(t; β̂) = V̂_1 + V̂_2`. -/
noncomputable def varEst (β_hat : Ω → EuclideanSpace ℝ (Fin q)) (t : ℝ) (ω : Ω) : ℝ :=
  varEstComp1 μ A B Y X m ν β_hat t ω + varEstComp2 μ A B Y X m ν β_hat t ω

/-- Function-level unfolding of `varEst`. -/
theorem varEst_def (β_hat : Ω → EuclideanSpace ℝ (Fin q)) (t : ℝ) :
    varEst μ A B Y X m ν β_hat t =
      fun ω ↦ varEstComp1 μ A B Y X m ν β_hat t ω + varEstComp2 μ A B Y X m ν β_hat t ω := rfl

/-- Pointwise evaluation of `varEst`. -/
theorem varEst_apply (β_hat : Ω → EuclideanSpace ℝ (Fin q)) (t : ℝ) (ω : Ω) :
    varEst μ A B Y X m ν β_hat t ω =
      varEstComp1 μ A B Y X m ν β_hat t ω + varEstComp2 μ A B Y X m ν β_hat t ω := rfl

/-- Equivalence `varEst μ A B Y X m ν β_hat t ω = varEstAt μ A B Y X m ν (β_hat ω) t ω`. -/
@[simp, grind =] theorem varEst_eq_varEstAt (β_hat : Ω → EuclideanSpace ℝ (Fin q)) (t : ℝ)
    (ω : Ω) :
    varEst μ A B Y X m ν β_hat t ω = varEstAt μ A B Y X m ν (β_hat ω) t ω := rfl

/-- Mass-imputation plug-in CDF estimator `F̂_P(t; β)` at fixed parameter `β`. -/
noncomputable def pluginCdfEstAt (β : EuclideanSpace ℝ (Fin q)) (t : ℝ) (ω : Ω) : ℝ :=
  (Fintype.card U : ℝ)⁻¹ *
    ∑ i ∈ A ω, (ProbabilityTheory.inclusionProb μ A i)⁻¹ * (if m (X i) β ≤ t then 1 else 0)

/-- Function-level unfolding of `pluginCdfEstAt`. -/
theorem pluginCdfEstAt_def (β : EuclideanSpace ℝ (Fin q)) (t : ℝ) :
    pluginCdfEstAt μ A X m β t = fun ω ↦ (Fintype.card U : ℝ)⁻¹ *
      ∑ i ∈ A ω, (ProbabilityTheory.inclusionProb μ A i)⁻¹ *
        (if m (X i) β ≤ t then 1 else 0) := rfl

/-- Pointwise evaluation of `pluginCdfEstAt`. -/
@[simp, grind =] theorem pluginCdfEstAt_apply (β : EuclideanSpace ℝ (Fin q)) (t : ℝ) (ω : Ω) :
    pluginCdfEstAt μ A X m β t ω = (Fintype.card U : ℝ)⁻¹ *
      ∑ i ∈ A ω, (ProbabilityTheory.inclusionProb μ A i)⁻¹ *
        (if m (X i) β ≤ t then 1 else 0) := rfl

/-- Mass-imputation plug-in CDF estimator `F̂_P(t; β̂(ω))` at random parameter `β_hat ω`. -/
noncomputable def pluginCdfEst (β_hat : Ω → EuclideanSpace ℝ (Fin q)) (t : ℝ) (ω : Ω) : ℝ :=
  pluginCdfEstAt μ A X m (β_hat ω) t ω

/-- Function-level unfolding of `pluginCdfEst`. -/
theorem pluginCdfEst_def (β_hat : Ω → EuclideanSpace ℝ (Fin q)) (t : ℝ) :
    pluginCdfEst μ A X m β_hat t = fun ω ↦ pluginCdfEstAt μ A X m (β_hat ω) t ω := rfl

/-- Pointwise evaluation of `pluginCdfEst` in terms of `pluginCdfEstAt`. -/
theorem pluginCdfEst_apply (β_hat : Ω → EuclideanSpace ℝ (Fin q)) (t : ℝ) (ω : Ω) :
    pluginCdfEst μ A X m β_hat t ω = pluginCdfEstAt μ A X m (β_hat ω) t ω := rfl

/-- Horvitz--Thompson design-based benchmark CDF estimator `F̂_π(t)`. -/
noncomputable def htCdfEst (y : U → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  (Fintype.card U : ℝ)⁻¹ *
    ∑ i ∈ A ω, (ProbabilityTheory.inclusionProb μ A i)⁻¹ * (if y i ≤ t then 1 else 0)

/-- Function-level unfolding of `htCdfEst`. -/
theorem htCdfEst_def (y : U → ℝ) (t : ℝ) :
    htCdfEst μ A y t = fun ω ↦ (Fintype.card U : ℝ)⁻¹ *
      ∑ i ∈ A ω, (ProbabilityTheory.inclusionProb μ A i)⁻¹ * (if y i ≤ t then 1 else 0) := rfl

/-- Pointwise evaluation of `htCdfEst`. -/
@[simp, grind =] theorem htCdfEst_apply (y : U → ℝ) (t : ℝ) (ω : Ω) :
    htCdfEst μ A y t ω = (Fintype.card U : ℝ)⁻¹ *
      ∑ i ∈ A ω, (ProbabilityTheory.inclusionProb μ A i)⁻¹ * (if y i ≤ t then 1 else 0) := rfl

/-- Exact bridge from `htCdfEst` to `ProbabilityTheory.horvitzThompsonEst`. -/
theorem htCdfEst_eq_inv_card_mul_horvitzThompsonEst (y : U → ℝ) (t : ℝ) (ω : Ω) :
    htCdfEst μ A y t ω = (Fintype.card U : ℝ)⁻¹ *
      ProbabilityTheory.horvitzThompsonEst μ A (fun u ↦ if y u ≤ t then 1 else 0) ω := rfl

/-- Design-unbiasedness of `htCdfEst` for `popCdf y t`. -/
theorem integral_htCdfEst_eq_popCdf {μ : Measure Ω} [IsFiniteMeasure μ] {A : Ω → Finset U}
    (hA_meas : ∀ u : U, MeasurableSet {ω | u ∈ A ω})
    (hπ : ∀ u : U, 0 < ProbabilityTheory.inclusionProb μ A u) (y : U → ℝ) (t : ℝ) :
    ∫ ω, htCdfEst μ A y t ω ∂μ = popCdf y t := by
  simp_rw [htCdfEst_eq_inv_card_mul_horvitzThompsonEst]
  rw [integral_const_mul,
    ProbabilityTheory.integral_horvitzThompsonEst hA_meas (fun u _ ↦ hπ u), popCdf_apply]

/-- Residual-based quantile estimator `T̂_R(α; β)` at fixed parameter `β`. -/
noncomputable def residualQuantileEstAt (β : EuclideanSpace ℝ (Fin q)) (α : ℝ) (ω : Ω) : ℝ :=
  ProbabilityTheory.genInvCdf (fun t ↦ residualCdfEstAt μ A B Y X m ν β t ω) α

/-- Function-level unfolding of `residualQuantileEstAt`. -/
theorem residualQuantileEstAt_def (β : EuclideanSpace ℝ (Fin q)) (α : ℝ) :
    residualQuantileEstAt μ A B Y X m ν β α =
      fun ω ↦ ProbabilityTheory.genInvCdf (fun t ↦ residualCdfEstAt μ A B Y X m ν β t ω) α := rfl

/-- Pointwise evaluation of `residualQuantileEstAt`. -/
@[simp, grind =] theorem residualQuantileEstAt_apply (β : EuclideanSpace ℝ (Fin q)) (α : ℝ)
    (ω : Ω) :
    residualQuantileEstAt μ A B Y X m ν β α ω =
      ProbabilityTheory.genInvCdf (fun t ↦ residualCdfEstAt μ A B Y X m ν β t ω) α := rfl

/-- Proposed residual-based quantile estimator `T̂_R(α) = inf {t : F̂_R(t; β̂) ≥ α}`. -/
noncomputable def residualQuantileEst (β_hat : Ω → EuclideanSpace ℝ (Fin q)) (α : ℝ) (ω : Ω) : ℝ :=
  ProbabilityTheory.genInvCdf (fun t ↦ residualCdfEst μ A B Y X m ν β_hat t ω) α

/-- Function-level unfolding of `residualQuantileEst`. -/
theorem residualQuantileEst_def (β_hat : Ω → EuclideanSpace ℝ (Fin q)) (α : ℝ) :
    residualQuantileEst μ A B Y X m ν β_hat α =
      fun ω ↦ ProbabilityTheory.genInvCdf (fun t ↦ residualCdfEst μ A B Y X m ν β_hat t ω) α := rfl

/-- Pointwise evaluation of `residualQuantileEst`. -/
@[simp, grind =] theorem residualQuantileEst_apply (β_hat : Ω → EuclideanSpace ℝ (Fin q)) (α : ℝ)
    (ω : Ω) :
    residualQuantileEst μ A B Y X m ν β_hat α ω =
      ProbabilityTheory.genInvCdf (fun t ↦ residualCdfEst μ A B Y X m ν β_hat t ω) α := rfl

/-- Plug-in quantile estimator `T̂_P(α; β)` at fixed parameter `β`. -/
noncomputable def pluginQuantileEstAt (β : EuclideanSpace ℝ (Fin q)) (α : ℝ) (ω : Ω) : ℝ :=
  ProbabilityTheory.genInvCdf (fun t ↦ pluginCdfEstAt μ A X m β t ω) α

/-- Function-level unfolding of `pluginQuantileEstAt`. -/
theorem pluginQuantileEstAt_def (β : EuclideanSpace ℝ (Fin q)) (α : ℝ) :
    pluginQuantileEstAt μ A X m β α =
      fun ω ↦ ProbabilityTheory.genInvCdf (fun t ↦ pluginCdfEstAt μ A X m β t ω) α := rfl

/-- Pointwise evaluation of `pluginQuantileEstAt`. -/
@[simp, grind =] theorem pluginQuantileEstAt_apply (β : EuclideanSpace ℝ (Fin q)) (α : ℝ) (ω : Ω) :
    pluginQuantileEstAt μ A X m β α ω =
      ProbabilityTheory.genInvCdf (fun t ↦ pluginCdfEstAt μ A X m β t ω) α := rfl

/-- Plug-in quantile estimator `T̂_P(α) = inf {t : F̂_P(t; β̂) ≥ α}`. -/
noncomputable def pluginQuantileEst (β_hat : Ω → EuclideanSpace ℝ (Fin q)) (α : ℝ) (ω : Ω) : ℝ :=
  ProbabilityTheory.genInvCdf (fun t ↦ pluginCdfEst μ A X m β_hat t ω) α

/-- Function-level unfolding of `pluginQuantileEst`. -/
theorem pluginQuantileEst_def (β_hat : Ω → EuclideanSpace ℝ (Fin q)) (α : ℝ) :
    pluginQuantileEst μ A X m β_hat α =
      fun ω ↦ ProbabilityTheory.genInvCdf (fun t ↦ pluginCdfEst μ A X m β_hat t ω) α := rfl

/-- Pointwise evaluation of `pluginQuantileEst`. -/
@[simp, grind =] theorem pluginQuantileEst_apply (β_hat : Ω → EuclideanSpace ℝ (Fin q)) (α : ℝ)
    (ω : Ω) :
    pluginQuantileEst μ A X m β_hat α ω =
      ProbabilityTheory.genInvCdf (fun t ↦ pluginCdfEst μ A X m β_hat t ω) α := rfl

/-- Horvitz--Thompson benchmark quantile estimator `T̂_π(α) = inf {t : F̂_π(t) ≥ α}`. -/
noncomputable def htQuantileEst (y : U → ℝ) (α : ℝ) (ω : Ω) : ℝ :=
  ProbabilityTheory.genInvCdf (fun t ↦ htCdfEst μ A y t ω) α

/-- Function-level unfolding of `htQuantileEst`. -/
theorem htQuantileEst_def (y : U → ℝ) (α : ℝ) :
    htQuantileEst μ A y α =
      fun ω ↦ ProbabilityTheory.genInvCdf (fun t ↦ htCdfEst μ A y t ω) α := rfl

/-- Pointwise evaluation of `htQuantileEst`. -/
@[simp, grind =] theorem htQuantileEst_apply (y : U → ℝ) (α : ℝ) (ω : Ω) :
    htQuantileEst μ A y α ω =
      ProbabilityTheory.genInvCdf (fun t ↦ htCdfEst μ A y t ω) α := rfl

end FinitePopEstimators

/-- Woodruff lower confidence limit `T̂_LL = inf {t : F̂(t) ≥ α - z * se}`. -/
noncomputable def woodruffLower (F_hat : ℝ → ℝ) (α z se : ℝ) : ℝ :=
  ProbabilityTheory.genInvCdf F_hat (α - z * se)

/-- Function-level unfolding of `woodruffLower`. -/
theorem woodruffLower_def (F_hat : ℝ → ℝ) :
    woodruffLower F_hat = fun α z se ↦ ProbabilityTheory.genInvCdf F_hat (α - z * se) := rfl

/-- Pointwise evaluation of `woodruffLower`. -/
@[simp, grind =] theorem woodruffLower_apply (F_hat : ℝ → ℝ) (α z se : ℝ) :
    woodruffLower F_hat α z se = ProbabilityTheory.genInvCdf F_hat (α - z * se) := rfl

/-- Woodruff upper confidence limit `T̂_UL = inf {t : F̂(t) ≥ α + z * se}`. -/
noncomputable def woodruffUpper (F_hat : ℝ → ℝ) (α z se : ℝ) : ℝ :=
  ProbabilityTheory.genInvCdf F_hat (α + z * se)

/-- Function-level unfolding of `woodruffUpper`. -/
theorem woodruffUpper_def (F_hat : ℝ → ℝ) :
    woodruffUpper F_hat = fun α z se ↦ ProbabilityTheory.genInvCdf F_hat (α + z * se) := rfl

/-- Pointwise evaluation of `woodruffUpper`. -/
@[simp, grind =] theorem woodruffUpper_apply (F_hat : ℝ → ℝ) (α z se : ℝ) :
    woodruffUpper F_hat α z se = ProbabilityTheory.genInvCdf F_hat (α + z * se) := rfl

/-- Woodruff large-sample quantile variance estimator
`((woodruffUpper F_hat α z se - woodruffLower F_hat α z se) / (2 * z)) ^ 2`. -/
noncomputable def woodruffVarEst (F_hat : ℝ → ℝ) (α z se : ℝ) : ℝ :=
  ((woodruffUpper F_hat α z se - woodruffLower F_hat α z se) / (2 * z)) ^ 2

/-- Function-level unfolding of `woodruffVarEst`. -/
theorem woodruffVarEst_def (F_hat : ℝ → ℝ) :
    woodruffVarEst F_hat =
      fun α z se ↦ ((woodruffUpper F_hat α z se - woodruffLower F_hat α z se) / (2 * z)) ^ 2 := rfl

/-- Pointwise evaluation of `woodruffVarEst`. -/
@[simp, grind =] theorem woodruffVarEst_apply (F_hat : ℝ → ℝ) (α z se : ℝ) :
    woodruffVarEst F_hat α z se =
      ((ProbabilityTheory.genInvCdf F_hat (α + z * se) -
          ProbabilityTheory.genInvCdf F_hat (α - z * se)) / (2 * z)) ^ 2 := rfl

/-- Mean squared error `MSE(θ̂) = ∫ ω, (θ_hat ω - θ ω) ^ 2 ∂μ` under measure `μ`. -/
noncomputable def mse (μ : Measure Ω) (θ_hat θ : Ω → ℝ) : ℝ := ∫ ω, (θ_hat ω - θ ω) ^ 2 ∂μ

/-- Function-level unfolding of `mse`. -/
theorem mse_def (μ : Measure Ω) : mse μ = fun θ_hat θ ↦ ∫ ω, (θ_hat ω - θ ω) ^ 2 ∂μ := rfl

/-- Pointwise evaluation of `mse`. -/
@[simp, grind =] theorem mse_apply (μ : Measure Ω) (θ_hat θ : Ω → ℝ) :
    mse μ θ_hat θ = ∫ ω, (θ_hat ω - θ ω) ^ 2 ∂μ := rfl

/-- Root mean squared error ratio `RMSER(θ̂) = √(MSE(θ̂) / MSE(θ̂_π))`. -/
noncomputable def rmser (μ : Measure Ω) (θ_hat θ_pi θ : Ω → ℝ) : ℝ :=
  Real.sqrt (mse μ θ_hat θ / mse μ θ_pi θ)

/-- Function-level unfolding of `rmser`. -/
theorem rmser_def (μ : Measure Ω) :
    rmser μ = fun θ_hat θ_pi θ ↦ Real.sqrt (mse μ θ_hat θ / mse μ θ_pi θ) := rfl

/-- Pointwise evaluation of `rmser`. -/
@[simp, grind =] theorem rmser_apply (μ : Measure Ω) (θ_hat θ_pi θ : Ω → ℝ) :
    rmser μ θ_hat θ_pi θ =
      Real.sqrt ((∫ ω, (θ_hat ω - θ ω) ^ 2 ∂μ) / ∫ ω, (θ_pi ω - θ ω) ^ 2 ∂μ) := rfl

/-- Replication-based bootstrap variance estimator for the CDF across `L` replicates. -/
noncomputable def bootCdfVarEst {L : ℕ} (F_rep : Fin L → ℝ → ℝ) (F_hat : ℝ → ℝ) (t : ℝ) : ℝ :=
  (L : ℝ)⁻¹ * ∑ l : Fin L, (F_rep l t - F_hat t) ^ 2

/-- Function-level unfolding of `bootCdfVarEst`. -/
theorem bootCdfVarEst_def {L : ℕ} (F_rep : Fin L → ℝ → ℝ) (F_hat : ℝ → ℝ) :
    bootCdfVarEst F_rep F_hat = fun t ↦ (L : ℝ)⁻¹ * ∑ l : Fin L, (F_rep l t - F_hat t) ^ 2 := rfl

/-- Pointwise evaluation of `bootCdfVarEst`. -/
@[simp, grind =] theorem bootCdfVarEst_apply {L : ℕ} (F_rep : Fin L → ℝ → ℝ) (F_hat : ℝ → ℝ)
    (t : ℝ) :
    bootCdfVarEst F_rep F_hat t = (L : ℝ)⁻¹ * ∑ l : Fin L, (F_rep l t - F_hat t) ^ 2 := rfl

/-- Bootstrap standard error `V̂_Boot^{1/2}[F̂_R(T̂_R(α))]` across `L` replicates. -/
noncomputable def bootQuantileSeAt {L : ℕ} (F_rep : Fin L → ℝ → ℝ) (F_hat : ℝ → ℝ) (α : ℝ) : ℝ :=
  Real.sqrt ((L : ℝ)⁻¹ * ∑ l : Fin L,
    (F_rep l (ProbabilityTheory.genInvCdf (F_rep l) α) -
      F_hat (ProbabilityTheory.genInvCdf F_hat α)) ^ 2)

/-- Function-level unfolding of `bootQuantileSeAt`. -/
theorem bootQuantileSeAt_def {L : ℕ} (F_rep : Fin L → ℝ → ℝ) (F_hat : ℝ → ℝ) :
    bootQuantileSeAt F_rep F_hat = fun α ↦ Real.sqrt ((L : ℝ)⁻¹ * ∑ l : Fin L,
      (F_rep l (ProbabilityTheory.genInvCdf (F_rep l) α) -
        F_hat (ProbabilityTheory.genInvCdf F_hat α)) ^ 2) := rfl

/-- Pointwise evaluation of `bootQuantileSeAt`. -/
@[simp, grind =] theorem bootQuantileSeAt_apply {L : ℕ} (F_rep : Fin L → ℝ → ℝ) (F_hat : ℝ → ℝ)
    (α : ℝ) :
    bootQuantileSeAt F_rep F_hat α = Real.sqrt ((L : ℝ)⁻¹ * ∑ l : Fin L,
      (F_rep l (ProbabilityTheory.genInvCdf (F_rep l) α) -
        F_hat (ProbabilityTheory.genInvCdf F_hat α)) ^ 2) := rfl

/-- Bootstrap Woodruff quantile variance estimator combining `woodruffVarEst` and
`bootQuantileSeAt`. -/
noncomputable def bootQuantileVarEst {L : ℕ} (F_rep : Fin L → ℝ → ℝ) (F_hat : ℝ → ℝ) (α z : ℝ) :
    ℝ :=
  woodruffVarEst F_hat α z (bootQuantileSeAt F_rep F_hat α)

/-- Function-level unfolding of `bootQuantileVarEst`. -/
theorem bootQuantileVarEst_def {L : ℕ} (F_rep : Fin L → ℝ → ℝ) (F_hat : ℝ → ℝ) :
    bootQuantileVarEst F_rep F_hat =
      fun α z ↦ woodruffVarEst F_hat α z (bootQuantileSeAt F_rep F_hat α) := rfl

/-- Pointwise evaluation of `bootQuantileVarEst` in terms of `woodruffVarEst`. -/
theorem bootQuantileVarEst_apply {L : ℕ} (F_rep : Fin L → ℝ → ℝ) (F_hat : ℝ → ℝ) (α z : ℝ) :
    bootQuantileVarEst F_rep F_hat α z =
      woodruffVarEst F_hat α z (bootQuantileSeAt F_rep F_hat α) := rfl

end Estimators

end Papers.arxiv_2409_14284
