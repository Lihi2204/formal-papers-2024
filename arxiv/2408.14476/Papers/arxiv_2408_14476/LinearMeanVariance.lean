module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassili N. Kolokoltsov, Egor M. Dranov,
   Denis E. Piskun, "A new approach to the theory of optimal income tax", arXiv:2408.14476 (v1),
   https://arxiv.org/abs/2408.14476. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Linear Tax Mean-Variance Analysis and Efficient Frontier

Formalization of Section 3 ("New paradigm: linear tax", lines 394–500) of
Vassili N. Kolokoltsov, Egor M. Dranov, and Denis E. Piskun, *"A new approach to the theory of
optimal income tax"* (`arXiv:2408.14476v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `linearEffort`, `linearUtilityMax`, `linearTaxMax`: closed-form optimal effort `β * n`,
  indirect utility `α + (β * n)^2 / 2`, and tax payment `-α + (1 - β) * β * n^2`, together with
  global and nonnegative-effort optimality (`isMaxOn_linearEffort`, `isMaxOn_linearEffort_nonneg`).
* `linearBalancedSubsidy`, `linearExpectedUtility`, `linearUtilityVariance`, `linearUtilityStd`:
  budget-balancing lump-sum subsidy `(1 - β) * β * E[N^2]`, expected utility
  `β * (1 - β / 2) * E[N^2]`, utility variance `(1 / 4) * β^4 * Var(N^2)`, and standard
  deviation, with `linearBalancedSubsidy_iff`, `expectedUtility_linearTax_eq`,
  `isMaxOn_linearExpectedUtility`, `variance_linearTax_eq`, and `linearUtilityStd_eq`.
* `linearDensityMeasure`: specialization via `MeasureTheory.volume.withDensity` to any
  nonnegative integrable density `f` on `Set.Ioi 0` with unit mass and finite fourth moment,
  identifying `E[N^2]` and `Var(N^2)` with integrals over `Set.Ioi 0`.
* `linear_expectation_variance_relation`, `normalizedFrontierParabola`, `efficientFrontier`:
  the expectation–standard-deviation frontier identity, parabolic normal form, axis crossings,
  strict concavity (`strictConcaveOn_frontierCurve`), `[0, 1]` parameterization
  (`efficientFrontier_eq_image`), and both dual problems (`linear_dualMinStd_isMinOn`,
  `linear_dualMaxUtility_isMaxOn`).
* `linear_twoCriteria_normalized_max`, `linear_twoCriteria_remark1_max`,
  `linear_twoCriteria_general_max`, `tendsto_linear_optimal_beta_atTop`: maximization of
  `V = U - c * σ_u` over the normalized frontier, directly over `β ∈ [0, 1]`, and for general
  skill distributions, together with the `c = 0` and `c → +∞` limits.

## Source correspondence

* Lines 407–415: `linearEffort`, `linearUtilityMax`, `linearTaxMax`, `isMaxOn_linearEffort`
* Lines 416–430 (`\eqref{explin}`): `linearBalancedSubsidy_iff`, `expectedUtility_linearTax_eq`,
  `isMaxOn_linearExpectedUtility`
* Lines 431–440 (`\eqref{varlin}`): `variance_linearTax_eq`, `linearUtilityStd_eq`,
  `monotoneOn_linearUtilityStd`, `isMaxOn_linearUtilityStd`
* Lines 441–454 (`\eqref{expvar}`): `linear_expectation_variance_relation`,
  `linear_dualMinStd_isMinOn`, `linear_dualMaxUtility_isMaxOn`
* Lines 456–473 (`\eqref{expvar1}`): `normalizedFrontierParabola`, `efficientFrontier`,
  `normalizedFrontierParabola_inter_axis`, `normalizedFrontierParabola_firstQuadrant`,
  `concaveOn_frontierCurve`, `isMaxOn_frontierCurve`, `efficientFrontier_eq_image`
* Lines 475–500 (including Remark 1): `linear_twoCriteria_normalized_max`,
  `linear_twoCriteria_remark1_max`, `linear_twoCriteria_general_max`,
  `linear_optimal_beta_zero`, `tendsto_linear_optimal_beta_atTop`

## Formalization Notes

None for Section 3.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ProbabilityTheory Topology ENNReal

namespace Papers.arxiv_2408_14476

/-! ### Individual Optimization Under Linear Taxation -/

/-- Optimal labor effort `β * n` of an agent with skill `n` under linear retention rate `β`. -/
noncomputable def linearEffort (β n : ℝ) : ℝ := β * n

/-- Maximum utility `α + (β * n)^2 / 2` attained by an agent with skill `n` under a linear tax
schedule with lump-sum subsidy `α` and marginal retention rate `β`. -/
noncomputable def linearUtilityMax (α β n : ℝ) : ℝ := α + (β * n) ^ 2 / 2

/-- Tax paid `-α + (1 - β) * β * n^2` by an agent of skill `n` at optimal effort. -/
noncomputable def linearTaxMax (α β n : ℝ) : ℝ := -α + (1 - β) * β * n ^ 2

theorem linearEffort_def (β n : ℝ) : linearEffort β n = β * n := rfl

theorem linearUtilityMax_def (α β n : ℝ) : linearUtilityMax α β n = α + (β * n) ^ 2 / 2 := rfl

theorem linearTaxMax_def (α β n : ℝ) : linearTaxMax α β n = -α + (1 - β) * β * n ^ 2 := rfl

/-- Completing-the-square identity for the quasilinear agent objective under linear taxation. -/
theorem linearAgentObj_eq (α β n l : ℝ) :
    (n * l - (-α + (1 - β) * (n * l))) - l ^ 2 / 2 =
      linearUtilityMax α β n - (l - linearEffort β n) ^ 2 / 2 := by
  simp only [linearUtilityMax, linearEffort]
  ring

/-- `linearEffort β n` maximizes the quasilinear agent utility over all `l : ℝ`. -/
theorem isMaxOn_linearEffort (α β n : ℝ) :
    IsMaxOn (fun l ↦ (n * l - (-α + (1 - β) * (n * l))) - l ^ 2 / 2)
      Set.univ (linearEffort β n) := by
  rw [isMaxOn_iff]
  intro l _
  rw [linearAgentObj_eq, linearAgentObj_eq, sub_self, zero_pow two_ne_zero, zero_div, sub_zero]
  exact sub_le_self _ (div_nonneg (sq_nonneg _) (by norm_num))

/-- When `0 ≤ β` and `0 ≤ n`, `linearEffort β n` is nonnegative and maximizes utility on
`Set.Ici 0`. -/
theorem isMaxOn_linearEffort_nonneg {α β n : ℝ} (hβ : 0 ≤ β) (hn : 0 ≤ n) :
    linearEffort β n ∈ Set.Ici 0 ∧
      IsMaxOn (fun l ↦ (n * l - (-α + (1 - β) * (n * l))) - l ^ 2 / 2)
        (Set.Ici 0) (linearEffort β n) :=
  ⟨mul_nonneg hβ hn, (isMaxOn_linearEffort α β n).of_subset (Set.subset_univ _)⟩

/-- The agent utility at `linearEffort β n` equals `linearUtilityMax α β n`. -/
theorem linearUtilityMax_eq (α β n : ℝ) :
    (n * linearEffort β n - (-α + (1 - β) * (n * linearEffort β n))) -
      (linearEffort β n) ^ 2 / 2 = linearUtilityMax α β n := by
  rw [linearAgentObj_eq, sub_self, zero_pow two_ne_zero, zero_div, sub_zero]

/-- `linearEffort β n` is the unique global maximizer of the agent utility. -/
theorem linearEffort_unique {α β n l : ℝ} :
    (n * l - (-α + (1 - β) * (n * l))) - l ^ 2 / 2 = linearUtilityMax α β n ↔
      l = linearEffort β n := by
  rw [linearAgentObj_eq]
  constructor
  · intro h
    have hsq : (l - linearEffort β n) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro rfl
    simp

/-- The tax paid at `linearEffort β n` equals `linearTaxMax α β n`. -/
theorem linearTaxMax_eq (α β n : ℝ) :
    -α + (1 - β) * (n * linearEffort β n) = linearTaxMax α β n := by
  simp only [linearEffort, linearTaxMax]
  ring

/-! ### Expectation and Variance of Optimal Utility -/

/-- Budget-balancing lump-sum subsidy `(1 - β) * β * E[N^2]` under linear taxation. -/
noncomputable def linearBalancedSubsidy {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (N : Ω → ℝ) (μ : Measure Ω) (β : ℝ) : ℝ :=
  (1 - β) * β * ∫ ω, N ω ^ 2 ∂μ

/-- Budget-balanced expected utility `β * (1 - β / 2) * E[N^2]` under linear taxation. -/
noncomputable def linearExpectedUtility {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (N : Ω → ℝ) (μ : Measure Ω) (β : ℝ) : ℝ :=
  β * (1 - β / 2) * ∫ ω, N ω ^ 2 ∂μ

/-- Variance `(1 / 4) * β^4 * Var(N^2)` of individually optimal utility under linear taxation. -/
noncomputable def linearUtilityVariance {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (N : Ω → ℝ) (μ : Measure Ω) (β : ℝ) : ℝ :=
  (1 / 4) * β ^ 4 * ProbabilityTheory.variance (fun ω ↦ N ω ^ 2) μ

/-- Standard deviation of individually optimal utility under linear taxation. -/
noncomputable def linearUtilityStd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (N : Ω → ℝ) (μ : Measure Ω) (β : ℝ) : ℝ :=
  Real.sqrt (linearUtilityVariance N μ β)

private lemma memLp_sq_two_of_memLp_four {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {N : Ω → ℝ} (hN : MemLp N 4 μ) :
    MemLp (fun ω ↦ N ω ^ 2) 2 μ := by
  have hN2_aesm : AEStronglyMeasurable (fun ω ↦ N ω ^ 2) μ :=
    (hN.aestronglyMeasurable.aemeasurable.pow_const 2).aestronglyMeasurable
  have hN4_int : Integrable (fun ω ↦ (N ω ^ 2) ^ 2) μ := by
    refine (hN.integrable_norm_pow (p := 4) (by norm_num)).congr ?_
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    dsimp only
    calc
      ‖N ω‖ ^ 4 = (|N ω| ^ 2) ^ 2 := by rw [Real.norm_eq_abs]; ring
      _ = (N ω ^ 2) ^ 2 := by rw [sq_abs]
  exact (memLp_two_iff_integrable_sq hN2_aesm).mpr hN4_int

/-- Total expected tax is zero if and only if `α = linearBalancedSubsidy N μ β`. -/
theorem linearBalancedSubsidy_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : Ω → ℝ} (hN : MemLp N 4 μ) (α β : ℝ) :
    ∫ ω, linearTaxMax α β (N ω) ∂μ = 0 ↔ α = linearBalancedSubsidy N μ β := by
  have hN2_int : Integrable (fun ω ↦ N ω ^ 2) μ :=
    (memLp_sq_two_of_memLp_four hN).integrable one_le_two
  have hfun : (fun ω ↦ linearTaxMax α β (N ω)) =
      fun ω ↦ -α + ((1 - β) * β) * N ω ^ 2 := by
    ext ω
    simp only [linearTaxMax]
  have hint : ∫ ω, linearTaxMax α β (N ω) ∂μ =
      -α + (1 - β) * β * ∫ ω, N ω ^ 2 ∂μ := by
    rw [hfun, integral_add (integrable_const (-α)) (hN2_int.const_mul _),
      integral_const_mul, integral_const]
    simp [Measure.real]
  rw [hint, linearBalancedSubsidy]
  constructor <;> intro h <;> linarith

/-- Under a balanced budget, expected optimal utility equals `linearExpectedUtility N μ β`. -/
theorem expectedUtility_linearTax_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : Ω → ℝ} (hN : MemLp N 4 μ)
    {α : ℝ} (β : ℝ) (hα : α = linearBalancedSubsidy N μ β) :
    ∫ ω, linearUtilityMax α β (N ω) ∂μ = linearExpectedUtility N μ β := by
  have hN2_int : Integrable (fun ω ↦ N ω ^ 2) μ :=
    (memLp_sq_two_of_memLp_four hN).integrable one_le_two
  have hfun : (fun ω ↦ linearUtilityMax α β (N ω)) =
      fun ω ↦ α + (β ^ 2 / 2) * N ω ^ 2 := by
    ext ω
    simp only [linearUtilityMax]
    ring
  rw [hfun, integral_add (integrable_const α) (hN2_int.const_mul _), integral_const_mul,
    integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  rw [hα, linearBalancedSubsidy, linearExpectedUtility]
  ring

/-- Expected utility under balanced linear taxation is globally bounded by `(1 / 2) * E[N^2]`. -/
theorem linearExpectedUtility_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (N : Ω → ℝ) (μ : Measure Ω) (β : ℝ) :
    linearExpectedUtility N μ β ≤ (1 / 2) * ∫ ω, N ω ^ 2 ∂μ := by
  have hE : 0 ≤ ∫ ω, N ω ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hdiff : (1 / 2) * ∫ ω, N ω ^ 2 ∂μ - linearExpectedUtility N μ β =
      ((1 - β) ^ 2 / 2) * ∫ ω, N ω ^ 2 ∂μ := by
    simp only [linearExpectedUtility]
    ring
  have hnn : 0 ≤ ((1 - β) ^ 2 / 2) * ∫ ω, N ω ^ 2 ∂μ :=
    mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) hE
  linarith

/-- Value of `linearExpectedUtility` at the no-tax rate `β = 1`. -/
theorem linearExpectedUtility_at_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (N : Ω → ℝ) (μ : Measure Ω) :
    linearExpectedUtility N μ 1 = (1 / 2) * ∫ ω, N ω ^ 2 ∂μ := by
  simp only [linearExpectedUtility]
  ring

/-- Expected utility is maximized on `Set.Icc 0 1` at `β = 1` (no taxation). -/
theorem isMaxOn_linearExpectedUtility {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (N : Ω → ℝ) (μ : Measure Ω) :
    IsMaxOn (linearExpectedUtility N μ) (Set.Icc 0 1) 1 := by
  rw [isMaxOn_iff]
  intro β _
  rw [linearExpectedUtility_at_one]
  exact linearExpectedUtility_le N μ β

/-- When `0 < E[N^2]`, `β = 1` uniquely maximizes `linearExpectedUtility` on `Set.Icc 0 1`. -/
theorem eq_one_of_isMaxOn_linearExpectedUtility {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {N : Ω → ℝ} {μ : Measure Ω} (hE : 0 < ∫ ω, N ω ^ 2 ∂μ) {β : ℝ}
    (hβ : IsMaxOn (linearExpectedUtility N μ) (Set.Icc 0 1) β) : β = 1 := by
  have hge : (1 / 2) * ∫ ω, N ω ^ 2 ∂μ ≤ linearExpectedUtility N μ β := by
    rw [← linearExpectedUtility_at_one N μ]
    exact hβ ⟨zero_le_one, le_rfl⟩
  have hle := linearExpectedUtility_le N μ β
  have hprod : ((1 - β) ^ 2 / 2) * ∫ ω, N ω ^ 2 ∂μ = 0 := by
    have : (1 / 2) * ∫ ω, N ω ^ 2 ∂μ - linearExpectedUtility N μ β = 0 := by linarith
    rw [← this]
    simp only [linearExpectedUtility]
    ring
  rcases mul_eq_zero.mp hprod with h | h
  · linarith [sq_eq_zero_iff.mp (by linarith : (1 - β) ^ 2 = 0)]
  · linarith

/-- For any lump-sum `α`, the variance of `linearUtilityMax α β (N ω)` equals
`linearUtilityVariance N μ β`. -/
theorem variance_linearTax_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : Ω → ℝ} (hN : MemLp N 4 μ) (α β : ℝ) :
    ProbabilityTheory.variance (fun ω ↦ linearUtilityMax α β (N ω)) μ =
      linearUtilityVariance N μ β := by
  have hN2_aesm : AEStronglyMeasurable (fun ω ↦ N ω ^ 2) μ :=
    (memLp_sq_two_of_memLp_four hN).aestronglyMeasurable
  have hfun : (fun ω ↦ linearUtilityMax α β (N ω)) =
      fun ω ↦ α + (β ^ 2 / 2) * N ω ^ 2 := by
    ext ω
    simp only [linearUtilityMax]
    ring
  rw [hfun, ProbabilityTheory.variance_const_add (hN2_aesm.const_mul _) α,
    ProbabilityTheory.variance_const_mul, linearUtilityVariance]
  ring

/-- Expansion of `linearUtilityVariance` in terms of fourth and second moments of `N`. -/
theorem linearUtilityVariance_eq_moments {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : Ω → ℝ} (hN : MemLp N 4 μ) (β : ℝ) :
    linearUtilityVariance N μ β =
      (1 / 4) * β ^ 4 * (∫ ω, N ω ^ 4 ∂μ - (∫ ω, N ω ^ 2 ∂μ) ^ 2) := by
  have hN2 : MemLp (fun ω ↦ N ω ^ 2) 2 μ := memLp_sq_two_of_memLp_four hN
  rw [linearUtilityVariance, ProbabilityTheory.variance_eq_sub hN2]
  have hpow : (fun ω ↦ N ω ^ 2) ^ 2 = fun ω ↦ N ω ^ 4 := by
    ext ω; simp only [Pi.pow_apply]; ring
  rw [hpow]

/-- Closed form for `linearUtilityStd` as `(1 / 2) * β^2 * √Var(N^2)`. -/
theorem linearUtilityStd_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (N : Ω → ℝ) (μ : Measure Ω) (β : ℝ) :
    linearUtilityStd N μ β =
      (1 / 2) * β ^ 2 * Real.sqrt (ProbabilityTheory.variance (fun ω ↦ N ω ^ 2) μ) := by
  have hvar : linearUtilityVariance N μ β =
      ((1 / 2) * β ^ 2) ^ 2 * ProbabilityTheory.variance (fun ω ↦ N ω ^ 2) μ := by
    simp only [linearUtilityVariance]
    ring
  rw [linearUtilityStd, hvar, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- `linearUtilityStd N μ` is monotone on `Set.Ici 0`. -/
theorem monotoneOn_linearUtilityStd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (N : Ω → ℝ) (μ : Measure Ω) : MonotoneOn (linearUtilityStd N μ) (Set.Ici 0) := by
  intro β₁ hβ₁ β₂ hβ₂ hle
  rw [linearUtilityStd_eq, linearUtilityStd_eq]
  have hsq : β₁ ^ 2 ≤ β₂ ^ 2 := by nlinarith [Set.mem_Ici.mp hβ₁, Set.mem_Ici.mp hβ₂]
  gcongr

/-- Value of `linearUtilityStd` at `β = 1`. -/
theorem linearUtilityStd_at_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (N : Ω → ℝ) (μ : Measure Ω) :
    linearUtilityStd N μ 1 =
      (1 / 2) * Real.sqrt (ProbabilityTheory.variance (fun ω ↦ N ω ^ 2) μ) := by
  rw [linearUtilityStd_eq]
  ring

/-- `linearUtilityStd N μ` attains its maximum on `Set.Icc 0 1` at `β = 1`. -/
theorem isMaxOn_linearUtilityStd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (N : Ω → ℝ) (μ : Measure Ω) : IsMaxOn (linearUtilityStd N μ) (Set.Icc 0 1) 1 := by
  rw [isMaxOn_iff]
  intro β hβ
  exact monotoneOn_linearUtilityStd N μ hβ.1 (by norm_num) hβ.2

/-! ### Density Specialization via `MeasureTheory.volume.withDensity` -/

/-- Probability measure on `ℝ` induced by a density `f` supported on `Set.Ioi 0`. -/
noncomputable def linearDensityMeasure (f : ℝ → ℝ) : Measure ℝ :=
  MeasureTheory.volume.withDensity (fun n ↦ ENNReal.ofReal ((Set.Ioi (0 : ℝ)).indicator f n))

theorem linearDensityMeasure_eq_restrict (f : ℝ → ℝ) :
    linearDensityMeasure f =
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun n ↦ ENNReal.ofReal (f n)) := by
  have hind : (fun n ↦ ENNReal.ofReal ((Set.Ioi (0 : ℝ)).indicator f n)) =
      (Set.Ioi (0 : ℝ)).indicator (fun n ↦ ENNReal.ofReal (f n)) := by
    ext n
    by_cases hn : n ∈ Set.Ioi (0 : ℝ) <;> simp [hn]
  rw [linearDensityMeasure, hind, withDensity_indicator measurableSet_Ioi]

/-- Integrability of `n^2 * f n` on `Set.Ioi 0` follows from integrability of `f` and
`n^4 * f n` on `Set.Ioi 0`. -/
theorem integrableOn_sq_linearDensity {f : ℝ → ℝ}
    (hf_nonneg : ∀ n ∈ Set.Ioi (0 : ℝ), 0 ≤ f n)
    (hf_int : IntegrableOn f (Set.Ioi 0))
    (hf4_int : IntegrableOn (fun n ↦ n ^ 4 * f n) (Set.Ioi 0)) :
    IntegrableOn (fun n ↦ n ^ 2 * f n) (Set.Ioi 0) := by
  have haesm : AEStronglyMeasurable (fun n ↦ n ^ 2 * f n)
      (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
    (continuous_pow 2).aestronglyMeasurable.mul hf_int.aestronglyMeasurable
  refine (hf_int.add hf4_int).mono' haesm ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun n hn ↦ ?_
  have hf_n : 0 ≤ f n := hf_nonneg n hn
  have hle : n ^ 2 ≤ 1 + n ^ 4 := by nlinarith [sq_nonneg (n ^ 2 - 1 / 2)]
  have hmul : n ^ 2 * f n ≤ f n + n ^ 4 * f n := by nlinarith
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg n) hf_n)]
  exact hmul

/-- A nonnegative integrable function on `Set.Ioi 0` with integral `1` induces a probability
measure `linearDensityMeasure f`. -/
theorem isProbabilityMeasure_linearDensityMeasure {f : ℝ → ℝ}
    (hf_nonneg : ∀ n ∈ Set.Ioi (0 : ℝ), 0 ≤ f n)
    (hf_int : IntegrableOn f (Set.Ioi 0))
    (hf_mass : ∫ n in Set.Ioi 0, f n = 1) :
    IsProbabilityMeasure (linearDensityMeasure f) := by
  refine ⟨?_⟩
  rw [linearDensityMeasure_eq_restrict, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioi 0)] f :=
    ae_restrict_of_forall_mem measurableSet_Ioi hf_nonneg
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int hnn, hf_mass, ENNReal.ofReal_one]

/-- Finite fourth moment with respect to `f` on `Set.Ioi 0` gives `MemLp id 4` under
`linearDensityMeasure f`. -/
theorem memLp_id_linearDensityMeasure {f : ℝ → ℝ}
    (hf_nonneg : ∀ n ∈ Set.Ioi (0 : ℝ), 0 ≤ f n)
    (hf_int : IntegrableOn f (Set.Ioi 0))
    (hf4_int : IntegrableOn (fun n ↦ n ^ 4 * f n) (Set.Ioi 0)) :
    MemLp (id : ℝ → ℝ) 4 (linearDensityMeasure f) := by
  have haesm_id : AEStronglyMeasurable (id : ℝ → ℝ) (linearDensityMeasure f) :=
    measurable_id.aestronglyMeasurable
  rw [← integrable_norm_rpow_iff haesm_id (by norm_num) (by norm_num)]
  have h4 : (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) := by norm_num
  have hnorm : (fun n : ℝ ↦ ‖id n‖ ^ (4 : ℝ≥0∞).toReal) = fun n ↦ n ^ 4 := by
    ext n
    rw [h4, id_eq, Real.norm_eq_abs, Real.rpow_natCast]
    calc
      |n| ^ 4 = (|n| ^ 2) ^ 2 := by ring
      _ = (n ^ 2) ^ 2 := by rw [sq_abs]
      _ = n ^ 4 := by ring
  rw [hnorm, linearDensityMeasure_eq_restrict]
  have hf_meas : AEMeasurable (fun n ↦ ENNReal.ofReal (f n))
      (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
    hf_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hf_lt : ∀ᵐ n ∂(MeasureTheory.volume.restrict (Set.Ioi 0)),
      ENNReal.ofReal (f n) < ∞ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff_integrable_smul₀' hf_meas hf_lt]
  refine hf4_int.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun n hn ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hf_nonneg n hn), mul_comm]

private lemma integral_mul_linearDensityMeasure {f g : ℝ → ℝ}
    (hf_nonneg : ∀ n ∈ Set.Ioi (0 : ℝ), 0 ≤ f n)
    (hf_int : IntegrableOn f (Set.Ioi 0)) :
    ∫ n, g n ∂(linearDensityMeasure f) = ∫ n in Set.Ioi 0, g n * f n := by
  rw [linearDensityMeasure_eq_restrict]
  have hf_meas : AEMeasurable (fun n ↦ ENNReal.ofReal (f n))
      (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
    hf_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hf_lt : ∀ᵐ n ∂(MeasureTheory.volume.restrict (Set.Ioi 0)),
      ENNReal.ofReal (f n) < ∞ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul₀ hf_meas hf_lt g]
  refine setIntegral_congr_fun measurableSet_Ioi fun n hn ↦ ?_
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hf_nonneg n hn), mul_comm]

/-- Second moment formula for `linearDensityMeasure f`. -/
theorem integral_sq_linearDensityMeasure {f : ℝ → ℝ}
    (hf_nonneg : ∀ n ∈ Set.Ioi (0 : ℝ), 0 ≤ f n)
    (hf_int : IntegrableOn f (Set.Ioi 0)) :
    ∫ n, n ^ 2 ∂(linearDensityMeasure f) = ∫ n in Set.Ioi 0, n ^ 2 * f n :=
  integral_mul_linearDensityMeasure hf_nonneg hf_int

/-- Variance of `n ↦ n^2` under `linearDensityMeasure f`. -/
theorem variance_sq_linearDensityMeasure {f : ℝ → ℝ}
    (hf_nonneg : ∀ n ∈ Set.Ioi (0 : ℝ), 0 ≤ f n)
    (hf_int : IntegrableOn f (Set.Ioi 0))
    (hf_mass : ∫ n in Set.Ioi 0, f n = 1)
    (hf4_int : IntegrableOn (fun n ↦ n ^ 4 * f n) (Set.Ioi 0)) :
    ProbabilityTheory.variance (fun n ↦ n ^ 2) (linearDensityMeasure f) =
      (∫ n in Set.Ioi 0, n ^ 4 * f n) - (∫ n in Set.Ioi 0, n ^ 2 * f n) ^ 2 := by
  have hprob : IsProbabilityMeasure (linearDensityMeasure f) :=
    isProbabilityMeasure_linearDensityMeasure hf_nonneg hf_int hf_mass
  have hid := memLp_id_linearDensityMeasure hf_nonneg hf_int hf4_int
  have h2 : MemLp (fun n : ℝ ↦ n ^ 2) 2 (linearDensityMeasure f) :=
    memLp_sq_two_of_memLp_four hid
  rw [@ProbabilityTheory.variance_eq_sub _ _ _ hprob _ h2]
  have hpow : (fun n : ℝ ↦ n ^ 2) ^ 2 = fun n ↦ n ^ 4 := by
    ext n; simp only [Pi.pow_apply]; ring
  rw [hpow, integral_mul_linearDensityMeasure hf_nonneg hf_int,
    integral_mul_linearDensityMeasure hf_nonneg hf_int]

/-- A random variable `N` whose law equals `linearDensityMeasure f` lies in `L^4` and has
second moment and `N^2`-variance given directly by integrals against `f` on `Set.Ioi 0`. -/
theorem density_bridge_moments {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {N : Ω → ℝ} {f : ℝ → ℝ}
    (hNm : AEMeasurable N μ) (hNlaw : Measure.map N μ = linearDensityMeasure f)
    (hf_nonneg : ∀ n ∈ Set.Ioi (0 : ℝ), 0 ≤ f n)
    (hf_int : IntegrableOn f (Set.Ioi 0))
    (hf_mass : ∫ n in Set.Ioi 0, f n = 1)
    (hf4_int : IntegrableOn (fun n ↦ n ^ 4 * f n) (Set.Ioi 0)) :
    MemLp N 4 μ ∧
      (∫ ω, N ω ^ 2 ∂μ = ∫ n in Set.Ioi 0, n ^ 2 * f n) ∧
      (ProbabilityTheory.variance (fun ω ↦ N ω ^ 2) μ =
        (∫ n in Set.Ioi 0, n ^ 4 * f n) - (∫ n in Set.Ioi 0, n ^ 2 * f n) ^ 2) := by
  have hid := memLp_id_linearDensityMeasure hf_nonneg hf_int hf4_int
  have hN4 : MemLp N 4 μ :=
    (memLp_map_measure_iff measurable_id.aestronglyMeasurable hNm).mp (hNlaw ▸ hid)
  have hE2 : ∫ ω, N ω ^ 2 ∂μ = ∫ n in Set.Ioi 0, n ^ 2 * f n := by
    change ∫ ω, (fun n : ℝ ↦ n ^ 2) (N ω) ∂μ = _
    rw [← integral_map hNm (continuous_pow 2).aestronglyMeasurable, hNlaw]
    exact integral_sq_linearDensityMeasure hf_nonneg hf_int
  have hVar : ProbabilityTheory.variance (fun ω ↦ N ω ^ 2) μ =
      (∫ n in Set.Ioi 0, n ^ 4 * f n) - (∫ n in Set.Ioi 0, n ^ 2 * f n) ^ 2 := by
    change ProbabilityTheory.variance ((fun n : ℝ ↦ n ^ 2) ∘ N) μ = _
    rw [← ProbabilityTheory.variance_map (continuous_pow 2).measurable.aemeasurable hNm, hNlaw]
    exact variance_sq_linearDensityMeasure hf_nonneg hf_int hf_mass hf4_int
  exact ⟨hN4, hE2, hVar⟩

/-! ### Efficient Frontier Parabola and Dual Optimization Problems -/

/-- The expectation–standard-deviation relation for normalized linear-tax outcomes (`β ≥ 0`). -/
theorem linear_expectation_variance_relation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {N : Ω → ℝ} {μ : Measure Ω} {β : ℝ} (hβ : 0 ≤ β)
    (hE : 0 < ∫ ω, N ω ^ 2 ∂μ)
    (hVar : 0 < ProbabilityTheory.variance (fun ω ↦ N ω ^ 2) μ) :
    Real.sqrt (2 * linearUtilityStd N μ β /
        Real.sqrt (ProbabilityTheory.variance (fun ω ↦ N ω ^ 2) μ)) -
      linearUtilityStd N μ β / Real.sqrt (ProbabilityTheory.variance (fun ω ↦ N ω ^ 2) μ) -
      linearExpectedUtility N μ β / ∫ ω, N ω ^ 2 ∂μ = 0 := by
  have hS_pos : 0 < Real.sqrt (ProbabilityTheory.variance (fun ω ↦ N ω ^ 2) μ) :=
    Real.sqrt_pos.mpr hVar
  rw [linearUtilityStd_eq]
  have h1 : 2 * ((1 / 2) * β ^ 2 * Real.sqrt (ProbabilityTheory.variance (fun ω ↦ N ω ^ 2) μ)) /
      Real.sqrt (ProbabilityTheory.variance (fun ω ↦ N ω ^ 2) μ) = β ^ 2 := by
    field_simp [hS_pos.ne']
  have h2 : (1 / 2) * β ^ 2 * Real.sqrt (ProbabilityTheory.variance (fun ω ↦ N ω ^ 2) μ) /
      Real.sqrt (ProbabilityTheory.variance (fun ω ↦ N ω ^ 2) μ) = β ^ 2 / 2 := by
    field_simp [hS_pos.ne']
  have h3 : linearExpectedUtility N μ β / ∫ ω, N ω ^ 2 ∂μ = β * (1 - β / 2) := by
    simp only [linearExpectedUtility]
    field_simp [hE.ne']
  rw [h1, h2, h3, Real.sqrt_sq hβ]
  ring

/-- Normalized `(σ̃_u, Ũ)` parabola `2 * σ̃_u = (σ̃_u + Ũ)^2` in the half-plane `σ̃_u ≥ 0`. -/
def normalizedFrontierParabola : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 2 * p.1 = (p.1 + p.2) ^ 2}

/-- The efficient frontier segment `σ̃_u ∈ [0, 1/2]` in the first quadrant of the parabola. -/
def efficientFrontier : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ 1 / 2 ∧ 0 ≤ p.2 ∧ 2 * p.1 = (p.1 + p.2) ^ 2}

/-- The normalized frontier parabola meets `{Ũ = 0}` at `(0, 0)` and `(2, 0)`. -/
theorem normalizedFrontierParabola_inter_axis (p : ℝ × ℝ) :
    p ∈ normalizedFrontierParabola ∧ p.2 = 0 ↔ p = (0, 0) ∨ p = (2, 0) := by
  constructor
  · rintro ⟨⟨_, heq⟩, hp2⟩
    have hfac : p.1 * (p.1 - 2) = 0 := by rw [hp2, add_zero] at heq; linarith
    rcases mul_eq_zero.mp hfac with h0 | h2
    · exact Or.inl (Prod.ext h0 hp2)
    · exact Or.inr (Prod.ext (sub_eq_zero.mp h2) hp2)
  · rintro (rfl | rfl) <;> refine ⟨⟨by norm_num, by norm_num⟩, rfl⟩

/-- The first-quadrant portion of `normalizedFrontierParabola` is the graph of
`σ ↦ √(2 * σ) - σ` over `Set.Icc 0 2`. -/
theorem normalizedFrontierParabola_firstQuadrant (p : ℝ × ℝ) :
    p ∈ normalizedFrontierParabola ∧ 0 ≤ p.2 ↔
      p.1 ∈ Set.Icc 0 2 ∧ p.2 = Real.sqrt (2 * p.1) - p.1 := by
  constructor
  · rintro ⟨⟨hp1, heq⟩, hp2⟩
    have hsum : p.1 + p.2 = Real.sqrt (2 * p.1) := by
      rw [heq, Real.sqrt_sq (add_nonneg hp1 hp2)]
    have hsq : p.1 ^ 2 ≤ 2 * p.1 := by
      have : p.1 ≤ Real.sqrt (2 * p.1) := by linarith
      calc
        p.1 ^ 2 ≤ (Real.sqrt (2 * p.1)) ^ 2 := by nlinarith
        _ = 2 * p.1 := Real.sq_sqrt (by linarith)
    exact ⟨⟨hp1, by nlinarith [sq_nonneg p.1]⟩, by linarith⟩
  · rintro ⟨⟨hp1, hp1_le⟩, hp2_eq⟩
    have hle : p.1 ≤ Real.sqrt (2 * p.1) := by
      nth_rw 1 [← Real.sqrt_sq hp1]
      exact Real.sqrt_le_sqrt (by nlinarith)
    refine ⟨⟨hp1, ?_⟩, by linarith⟩
    rw [hp2_eq, add_sub_cancel, Real.sq_sqrt (by linarith)]

/-- The frontier curve `σ ↦ √(2 * σ) - σ` is strictly concave on `Set.Ici 0`. -/
theorem strictConcaveOn_frontierCurve :
    StrictConcaveOn ℝ (Set.Ici 0) (fun σ ↦ Real.sqrt (2 * σ) - σ) := by
  have hsqrt2 : StrictConcaveOn ℝ (Set.Ici 0) (fun σ ↦ Real.sqrt (2 * σ)) := by
    refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have hlt := Real.strictConcaveOn_sqrt.2 (mul_nonneg zero_le_two hx)
      (mul_nonneg zero_le_two hy) (fun h ↦ hxy (by linarith)) ha hb hab
    have hlin : a • (2 * x) + b • (2 * y) = 2 * (a • x + b • y) := by
      simp only [smul_eq_mul]; ring
    rwa [hlin] at hlt
  simpa only [Pi.sub_def, id_eq] using hsqrt2.sub_convexOn (convexOn_id (convex_Ici 0))

/-- The frontier curve `σ ↦ √(2 * σ) - σ` is concave on `Set.Ici 0`. -/
theorem concaveOn_frontierCurve :
    ConcaveOn ℝ (Set.Ici 0) (fun σ ↦ Real.sqrt (2 * σ) - σ) :=
  strictConcaveOn_frontierCurve.concaveOn

/-- Value of the frontier curve at `σ = 1 / 2`. -/
theorem frontierCurve_at_half : Real.sqrt (2 * (1 / 2 : ℝ)) - (1 / 2 : ℝ) = 1 / 2 := by
  norm_num

/-- The frontier curve attains its unique global maximum `1 / 2` on `Set.Ici 0` at `σ = 1 / 2`. -/
theorem isMaxOn_frontierCurve :
    IsMaxOn (fun σ ↦ Real.sqrt (2 * σ) - σ) (Set.Ici 0) (1 / 2) := by
  rw [isMaxOn_iff]
  intro σ hσ
  have hid : Real.sqrt (2 * σ) - σ = 1 / 2 - (Real.sqrt (2 * σ) - 1) ^ 2 / 2 := by
    have hsq := Real.sq_sqrt (mul_nonneg zero_le_two (Set.mem_Ici.mp hσ))
    linarith [show (Real.sqrt (2 * σ) - 1) ^ 2 = (Real.sqrt (2 * σ)) ^ 2 - 2 * Real.sqrt (2 * σ) + 1
      from by ring]
  rw [frontierCurve_at_half, hid]
  exact sub_le_self _ (div_nonneg (sq_nonneg _) (by norm_num))

/-- Uniqueness of the maximizer `σ = 1 / 2` for `σ ↦ √(2 * σ) - σ` on `Set.Ici 0`. -/
theorem eq_half_of_isMaxOn_frontierCurve {σ : ℝ} (hσ : 0 ≤ σ)
    (hmax : IsMaxOn (fun s ↦ Real.sqrt (2 * s) - s) (Set.Ici 0) σ) : σ = 1 / 2 :=
  strictConcaveOn_frontierCurve.eq_of_isMaxOn hmax isMaxOn_frontierCurve hσ (by norm_num)

/-- The efficient frontier coincides with the image of `Set.Icc 0 1` under
`β ↦ (β^2 / 2, β * (1 - β / 2))`. -/
theorem efficientFrontier_eq_image :
    efficientFrontier = (fun β ↦ (β ^ 2 / 2, β * (1 - β / 2))) '' Set.Icc 0 1 := by
  ext p
  constructor
  · rintro ⟨hp1, hp1_le, hp2, heq⟩
    refine ⟨p.1 + p.2, ⟨add_nonneg hp1 hp2, ?_⟩, ?_⟩
    · have hsq : (p.1 + p.2) ^ 2 ≤ 1 ^ 2 := by linarith
      nlinarith [add_nonneg hp1 hp2]
    · ext <;> dsimp <;> linarith
  · rintro ⟨β, ⟨hβ0, hβ1⟩, rfl⟩
    refine ⟨div_nonneg (sq_nonneg _) (by norm_num), ?_, mul_nonneg hβ0 (by linarith), ?_⟩
    · have : β ^ 2 ≤ 1 := by nlinarith
      linarith
    · ring

/-- Points of `normalizedFrontierParabola` in the first quadrant with `σ̃_u > 1 / 2` correspond
to `β > 1`, outside the admissible tax range `[0, 1]`. -/
theorem normalizedFrontierParabola_gt_half_corresponds {p : ℝ × ℝ}
    (hp : p ∈ normalizedFrontierParabola) (hp2 : 0 ≤ p.2) (hp1 : 1 / 2 < p.1) :
    ∃ β > 1, p = (β ^ 2 / 2, β * (1 - β / 2)) := by
  refine ⟨p.1 + p.2, ?_, ?_⟩
  · have hsq : 1 < (p.1 + p.2) ^ 2 := by linarith [hp.2]
    nlinarith [add_nonneg hp.1 hp2]
  · ext <;> dsimp <;> linarith [hp.2]

/-- Dual problem 1: for a target utility `U₀ ∈ [0, E[N^2] / 2]`,
`β₀ = 1 - √(1 - 2 * U₀ / E[N^2])` uniquely minimizes `linearUtilityStd N μ` subject to
`β ∈ [0, 1]` and `U₀ ≤ linearExpectedUtility N μ β`, and satisfies the frontier relation. -/
theorem linear_dualMinStd_isMinOn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {N : Ω → ℝ} {μ : Measure Ω}
    (hE : 0 < ∫ ω, N ω ^ 2 ∂μ)
    (hVar : 0 < ProbabilityTheory.variance (fun ω ↦ N ω ^ 2) μ)
    {U₀ : ℝ} (hU₀ : U₀ ∈ Set.Icc 0 ((∫ ω, N ω ^ 2 ∂μ) / 2)) :
    let E := ∫ ω, N ω ^ 2 ∂μ
    let β₀ := 1 - Real.sqrt (1 - 2 * U₀ / E)
    β₀ ∈ {β ∈ Set.Icc 0 1 | U₀ ≤ linearExpectedUtility N μ β} ∧
      linearExpectedUtility N μ β₀ = U₀ ∧
      IsMinOn (linearUtilityStd N μ)
        {β ∈ Set.Icc 0 1 | U₀ ≤ linearExpectedUtility N μ β} β₀ ∧
      (∀ β ∈ {β ∈ Set.Icc 0 1 | U₀ ≤ linearExpectedUtility N μ β},
        linearUtilityStd N μ β = linearUtilityStd N μ β₀ → β = β₀) ∧
      (Real.sqrt (2 * linearUtilityStd N μ β₀ /
          Real.sqrt (ProbabilityTheory.variance (fun ω ↦ N ω ^ 2) μ)) -
        linearUtilityStd N μ β₀ / Real.sqrt (ProbabilityTheory.variance (fun ω ↦ N ω ^ 2) μ) -
        linearExpectedUtility N μ β₀ / E = 0) := by
  intro E β₀
  have h1sub_nn : 0 ≤ 1 - 2 * U₀ / E := by rw [sub_nonneg, div_le_one hE]; linarith [hU₀.2]
  have h1sub_le : 1 - 2 * U₀ / E ≤ 1 := by
    linarith [div_nonneg (mul_nonneg zero_le_two hU₀.1) hE.le]
  have hsqrt_le : Real.sqrt (1 - 2 * U₀ / E) ≤ 1 := by
    nth_rw 2 [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt h1sub_le
  have hβ₀_mem : β₀ ∈ Set.Icc 0 1 := ⟨by linarith, by linarith [Real.sqrt_nonneg (1 - 2 * U₀ / E)]⟩
  have hsq_β₀ : (1 - β₀) ^ 2 = 1 - 2 * U₀ / E := by
    have : 1 - β₀ = Real.sqrt (1 - 2 * U₀ / E) := by simp only [β₀]; ring
    rw [this, Real.sq_sqrt h1sub_nn]
  have hU_β₀ : linearExpectedUtility N μ β₀ = U₀ := by
    have hquad : β₀ * (1 - β₀ / 2) = (1 - (1 - β₀) ^ 2) / 2 := by ring
    simp only [linearExpectedUtility]
    change β₀ * (1 - β₀ / 2) * E = U₀
    rw [hquad, hsq_β₀]
    calc
      (1 - (1 - 2 * U₀ / E)) / 2 * E = (U₀ / E) * E := by ring
      _ = U₀ := div_mul_cancel₀ U₀ hE.ne'
  have hmin : IsMinOn (linearUtilityStd N μ)
      {β ∈ Set.Icc 0 1 | U₀ ≤ linearExpectedUtility N μ β} β₀ := by
    rw [isMinOn_iff]
    rintro β ⟨⟨hβ0, hβ1⟩, hUβ⟩
    have hU_eq : linearExpectedUtility N μ β = ((1 - (1 - β) ^ 2) / 2) * E := by
      simp only [linearExpectedUtility]; ring
    have hdiv : U₀ / E ≤ (1 - (1 - β) ^ 2) / 2 := (div_le_iff₀ hE).mpr (hU_eq ▸ hUβ)
    have hmul : 2 * U₀ / E = 2 * (U₀ / E) := mul_div_assoc 2 U₀ E
    have hsq_le : (1 - β) ^ 2 ≤ (1 - β₀) ^ 2 := by rw [hsq_β₀]; linarith
    have hβ₀_le_β : β₀ ≤ β := by
      have hsub : 1 - β ≤ 1 - β₀ := by nlinarith [sub_nonneg.mpr hβ1, sub_nonneg.mpr hβ₀_mem.2]
      linarith
    exact monotoneOn_linearUtilityStd N μ hβ₀_mem.1 hβ0 hβ₀_le_β
  refine ⟨⟨hβ₀_mem, hU_β₀.ge⟩, hU_β₀, hmin, ?_,
    linear_expectation_variance_relation hβ₀_mem.1 hE hVar⟩
  rintro β ⟨⟨hβ0, _⟩, _⟩ heq
  rw [linearUtilityStd_eq, linearUtilityStd_eq] at heq
  have hS_pos := Real.sqrt_pos.mpr hVar
  have hsq : β ^ 2 = β₀ ^ 2 := by
    have : ((1 / 2) * β ^ 2 - (1 / 2) * β₀ ^ 2) *
        Real.sqrt (ProbabilityTheory.variance (fun ω ↦ N ω ^ 2) μ) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith [hS_pos.ne']
  nlinarith [hβ0, hβ₀_mem.1]

/-- Dual problem 2: for a target risk `σ₀ ∈ [0, √Var(N^2) / 2]`,
`β₁ = √(2 * σ₀ / √Var(N^2))` uniquely maximizes `linearExpectedUtility N μ` subject to
`β ∈ [0, 1]` and `linearUtilityStd N μ β ≤ σ₀`, and satisfies the frontier relation. -/
theorem linear_dualMaxUtility_isMaxOn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {N : Ω → ℝ} {μ : Measure Ω}
    (hE : 0 < ∫ ω, N ω ^ 2 ∂μ)
    (hVar : 0 < ProbabilityTheory.variance (fun ω ↦ N ω ^ 2) μ)
    {σ₀ : ℝ}
    (hσ₀ : σ₀ ∈ Set.Icc 0 (Real.sqrt (ProbabilityTheory.variance (fun ω ↦ N ω ^ 2) μ) / 2)) :
    let S := Real.sqrt (ProbabilityTheory.variance (fun ω ↦ N ω ^ 2) μ)
    let β₁ := Real.sqrt (2 * σ₀ / S)
    β₁ ∈ {β ∈ Set.Icc 0 1 | linearUtilityStd N μ β ≤ σ₀} ∧
      linearUtilityStd N μ β₁ = σ₀ ∧
      IsMaxOn (linearExpectedUtility N μ)
        {β ∈ Set.Icc 0 1 | linearUtilityStd N μ β ≤ σ₀} β₁ ∧
      (∀ β ∈ {β ∈ Set.Icc 0 1 | linearUtilityStd N μ β ≤ σ₀},
        linearExpectedUtility N μ β = linearExpectedUtility N μ β₁ → β = β₁) ∧
      (Real.sqrt (2 * linearUtilityStd N μ β₁ / S) - linearUtilityStd N μ β₁ / S -
        linearExpectedUtility N μ β₁ / ∫ ω, N ω ^ 2 ∂μ = 0) := by
  intro S β₁
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hVar
  have harg_nn : 0 ≤ 2 * σ₀ / S := div_nonneg (mul_nonneg zero_le_two hσ₀.1) hS_pos.le
  have harg_le : 2 * σ₀ / S ≤ 1 := by rw [div_le_one hS_pos]; linarith [hσ₀.2]
  have hβ₁_mem : β₁ ∈ Set.Icc 0 1 :=
    ⟨Real.sqrt_nonneg _, by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt harg_le⟩
  have hstd_β₁ : linearUtilityStd N μ β₁ = σ₀ := by
    rw [linearUtilityStd_eq]
    change (1 / 2) * β₁ ^ 2 * S = σ₀
    rw [Real.sq_sqrt harg_nn]
    field_simp [hS_pos.ne']
  have hle_of_mem : ∀ β ∈ {β ∈ Set.Icc 0 1 | linearUtilityStd N μ β ≤ σ₀}, β ≤ β₁ := by
    rintro β ⟨⟨hβ0, _⟩, hσβ⟩
    rw [linearUtilityStd_eq] at hσβ
    have hsq : β ^ 2 ≤ β₁ ^ 2 := by
      rw [Real.sq_sqrt harg_nn, le_div_iff₀ hS_pos]; linarith
    nlinarith [hβ0, hβ₁_mem.1]
  have hmax : IsMaxOn (linearExpectedUtility N μ)
      {β ∈ Set.Icc 0 1 | linearUtilityStd N μ β ≤ σ₀} β₁ := by
    rw [isMaxOn_iff]
    intro β hβ
    have hβ_le := hle_of_mem β hβ
    have hdiff : linearExpectedUtility N μ β₁ - linearExpectedUtility N μ β =
        ((β₁ - β) * (2 - β - β₁) / 2) * ∫ ω, N ω ^ 2 ∂μ := by
      simp only [linearExpectedUtility]; ring
    have hnn : 0 ≤ ((β₁ - β) * (2 - β - β₁) / 2) * ∫ ω, N ω ^ 2 ∂μ :=
      mul_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith [hβ.1.2, hβ₁_mem.2]))
        (by norm_num)) hE.le
    linarith
  refine ⟨⟨hβ₁_mem, hstd_β₁.le⟩, hstd_β₁, hmax, ?_,
    linear_expectation_variance_relation hβ₁_mem.1 hE hVar⟩
  intro β hβ heq
  have hdiff : ((β₁ - β) * (2 - β - β₁) / 2) * ∫ ω, N ω ^ 2 ∂μ = 0 := by
    have h0 : linearExpectedUtility N μ β₁ - linearExpectedUtility N μ β = 0 := by linarith
    rw [← h0]; simp only [linearExpectedUtility]; ring
  rcases mul_eq_zero.mp hdiff with h | h
  · rcases mul_eq_zero.mp (by linarith : (β₁ - β) * (2 - β - β₁) = 0) with h1 | h2
    · linarith
    · linarith [hβ.1.2, hβ₁_mem.2]
  · linarith

/-! ### Two-Criteria Optimization `V = U - c * σ_u` -/

/-- The point `(1 / (2 * (c + 1)^2), (2 * c + 1) / (2 * (c + 1)^2))` lies on
`efficientFrontier` for any `c ≥ 0`. -/
theorem linear_twoCriteria_normalized_mem {c : ℝ} (hc : 0 ≤ c) :
    ((1 / (2 * (c + 1) ^ 2), (2 * c + 1) / (2 * (c + 1) ^ 2)) : ℝ × ℝ) ∈ efficientFrontier := by
  have hc1 : 1 ≤ c + 1 := by linarith
  have hc1_ne : c + 1 ≠ 0 := by linarith
  refine ⟨by positivity, ?_, by positivity, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · field_simp [hc1_ne]
    ring

/-- For `c ≥ 0`, `(1 / (2 * (c + 1)^2), (2 * c + 1) / (2 * (c + 1)^2))` uniquely maximizes
`p.2 - c * p.1` over both `efficientFrontier` and `normalizedFrontierParabola`, with maximum value
`1 / (2 * (c + 1))`, corresponding to `β = (1 + c)⁻¹ ∈ Set.Ioc 0 1` and geometric tangency of
slope `c`. -/
theorem linear_twoCriteria_normalized_max {c : ℝ} (hc : 0 ≤ c) :
    let pStar : ℝ × ℝ := (1 / (2 * (c + 1) ^ 2), (2 * c + 1) / (2 * (c + 1) ^ 2))
    let βStar : ℝ := (1 + c)⁻¹
    pStar ∈ efficientFrontier ∧
      pStar ∈ normalizedFrontierParabola ∧
      pStar.2 - c * pStar.1 = 1 / (2 * (c + 1)) ∧
      βStar ∈ Set.Ioc 0 1 ∧
      (βStar ^ 2 / 2, βStar * (1 - βStar / 2)) = pStar ∧
      IsMaxOn (fun p : ℝ × ℝ ↦ p.2 - c * p.1) efficientFrontier pStar ∧
      IsMaxOn (fun p : ℝ × ℝ ↦ p.2 - c * p.1) normalizedFrontierParabola pStar ∧
      (∀ p ∈ normalizedFrontierParabola,
        p.2 - c * p.1 = 1 / (2 * (c + 1)) → p = pStar) ∧
      HasDerivAt (fun σ ↦ Real.sqrt (2 * σ) - σ) c pStar.1 := by
  intro pStar βStar
  have hc1 : 0 < c + 1 := by linarith
  have h1c_eq : (1 + c)⁻¹ = 1 / (c + 1) := by rw [one_div, add_comm]
  have hmem := linear_twoCriteria_normalized_mem hc
  have hpara : pStar ∈ normalizedFrontierParabola := ⟨hmem.1, hmem.2.2.2⟩
  have hval : pStar.2 - c * pStar.1 = 1 / (2 * (c + 1)) := by
    simp only [pStar]; field_simp [hc1.ne']; ring
  have hβ_mem : βStar ∈ Set.Ioc 0 1 :=
    ⟨inv_pos.mpr (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩
  have hβ_pt : (βStar ^ 2 / 2, βStar * (1 - βStar / 2)) = pStar := by
    refine Prod.ext ?_ ?_
    · dsimp [βStar, pStar]; rw [h1c_eq]; field_simp [hc1.ne']
    · dsimp [βStar, pStar]; rw [h1c_eq]; field_simp [hc1.ne']; ring
  have hquad : ∀ p ∈ normalizedFrontierParabola,
      1 / (2 * (c + 1)) - (p.2 - c * p.1) =
        ((c + 1) / 2) * (p.1 + p.2 - (1 + c)⁻¹) ^ 2 := by
    intro p hp
    have h2p : p.1 = (p.1 + p.2) ^ 2 / 2 := by linarith [hp.2]
    have hp2 : p.2 = (p.1 + p.2) - (p.1 + p.2) ^ 2 / 2 := by linarith [hp.2]
    have hmul : c * p.1 = c * ((p.1 + p.2) ^ 2 / 2) := congrArg (c * ·) h2p
    have hobj : p.2 - c * p.1 =
        (p.1 + p.2) - (p.1 + p.2) ^ 2 / 2 - c * ((p.1 + p.2) ^ 2 / 2) := by linarith
    calc
      1 / (2 * (c + 1)) - (p.2 - c * p.1)
          = 1 / (2 * (c + 1)) -
              ((p.1 + p.2) - (p.1 + p.2) ^ 2 / 2 - c * ((p.1 + p.2) ^ 2 / 2)) := by
            rw [hobj]
      _ = ((c + 1) / 2) * (p.1 + p.2 - 1 / (c + 1)) ^ 2 := by field_simp [hc1.ne']; ring
      _ = ((c + 1) / 2) * (p.1 + p.2 - (1 + c)⁻¹) ^ 2 := by rw [h1c_eq]
  have hmax_para : IsMaxOn (fun p : ℝ × ℝ ↦ p.2 - c * p.1) normalizedFrontierParabola pStar := by
    rw [isMaxOn_iff]
    intro p hp
    rw [hval]
    have hnn : 0 ≤ ((c + 1) / 2) * (p.1 + p.2 - (1 + c)⁻¹) ^ 2 := by positivity
    linarith [hquad p hp]
  have hmax_eff : IsMaxOn (fun p : ℝ × ℝ ↦ p.2 - c * p.1) efficientFrontier pStar :=
    hmax_para.of_subset fun p hp ↦ ⟨hp.1, hp.2.2.2⟩
  have huniq : ∀ p ∈ normalizedFrontierParabola,
      p.2 - c * p.1 = 1 / (2 * (c + 1)) → p = pStar := by
    intro p hp heq
    have hzero : ((c + 1) / 2) * (p.1 + p.2 - (1 + c)⁻¹) ^ 2 = 0 := by linarith [hquad p hp]
    have hsq : (p.1 + p.2 - (1 + c)⁻¹) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hzero with h | h
      · linarith
      · exact h
    have hsum : p.1 + p.2 = (1 + c)⁻¹ := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hp1 : p.1 = pStar.1 := by
      have : p.1 = (p.1 + p.2) ^ 2 / 2 := by linarith [hp.2]
      rw [this, hsum, h1c_eq]
      simp only [pStar]; field_simp [hc1.ne']
    have hp2 : p.2 = pStar.2 := by
      have : p.2 = (p.1 + p.2) - p.1 := by ring
      rw [this, hsum, hp1, h1c_eq]
      simp only [pStar]; field_simp [hc1.ne']; ring
    exact Prod.ext hp1 hp2
  have hderiv : HasDerivAt (fun σ ↦ Real.sqrt (2 * σ) - σ) c pStar.1 := by
    have hne : (2 : ℝ) * pStar.1 ≠ 0 := by simp only [pStar]; positivity
    have hsqrt_val : Real.sqrt (2 * pStar.1) = (c + 1)⁻¹ := by
      have : 2 * pStar.1 = ((c + 1)⁻¹) ^ 2 := by
        simp only [pStar]; field_simp [hc1.ne']
      rw [this, Real.sqrt_sq (inv_nonneg.mpr hc1.le)]
    have hd1 : HasDerivAt (fun σ : ℝ ↦ 2 * σ) 2 pStar.1 := hasDerivAt_const_mul (2 : ℝ)
    have hd_sub : HasDerivAt (fun σ : ℝ ↦ Real.sqrt (2 * σ) - σ)
        (2 / (2 * Real.sqrt (2 * pStar.1)) - 1) pStar.1 :=
      (hd1.sqrt hne).sub (hasDerivAt_id pStar.1)
    have hd_val : 2 / (2 * Real.sqrt (2 * pStar.1)) - 1 = c := by
      rw [hsqrt_val]; field_simp [hc1.ne']; ring
    exact hd_sub.congr_deriv hd_val
  exact ⟨hmem, hpara, hval, hβ_mem, hβ_pt, hmax_eff, hmax_para, huniq, hderiv⟩

/-- Direct maximization over `β ∈ Set.Icc 0 1` of `β * (1 - β / 2) - c * (β^2 / 2)` yields
the unique maximizer `β = (1 + c)⁻¹`. -/
theorem linear_twoCriteria_remark1_max {c : ℝ} (hc : 0 ≤ c) :
    let βStar : ℝ := (1 + c)⁻¹
    βStar ∈ Set.Icc 0 1 ∧
      βStar * (1 - βStar / 2) - c * (βStar ^ 2 / 2) = 1 / (2 * (c + 1)) ∧
      IsMaxOn (fun β ↦ β * (1 - β / 2) - c * (β ^ 2 / 2)) (Set.Icc 0 1) βStar ∧
      (∀ β : ℝ, β * (1 - β / 2) - c * (β ^ 2 / 2) = 1 / (2 * (c + 1)) → β = βStar) := by
  intro βStar
  have hc1 : 0 < c + 1 := by linarith
  have h1c_eq : (1 + c)⁻¹ = 1 / (c + 1) := by rw [one_div, add_comm]
  have hmem : βStar ∈ Set.Icc 0 1 :=
    ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩
  have hval : βStar * (1 - βStar / 2) - c * (βStar ^ 2 / 2) = 1 / (2 * (c + 1)) := by
    simp only [βStar]; rw [h1c_eq]; field_simp [hc1.ne']; ring
  have hquad : ∀ β : ℝ, 1 / (2 * (c + 1)) - (β * (1 - β / 2) - c * (β ^ 2 / 2)) =
      ((c + 1) / 2) * (β - βStar) ^ 2 := by
    intro β
    simp only [βStar]; rw [h1c_eq]; field_simp [hc1.ne']; ring
  have hmax : IsMaxOn (fun β ↦ β * (1 - β / 2) - c * (β ^ 2 / 2)) (Set.Icc 0 1) βStar := by
    rw [isMaxOn_iff]
    intro β _
    rw [hval]
    have hnn : 0 ≤ ((c + 1) / 2) * (β - βStar) ^ 2 := by positivity
    linarith [hquad β]
  refine ⟨hmem, hval, hmax, fun β heq ↦ ?_⟩
  have hzero : ((c + 1) / 2) * (β - βStar) ^ 2 = 0 := by linarith [hquad β]
  rcases mul_eq_zero.mp hzero with h | h
  · linarith
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)

/-- General two-criteria optimization: for `c ≥ 0` and any `N` with `0 < E[N^2]`,
`β*(c) = E[N^2] / (E[N^2] + c * √Var(N^2))` is the unique maximizer of
`linearExpectedUtility N μ β - c * linearUtilityStd N μ β` on `Set.Icc 0 1`. -/
theorem linear_twoCriteria_general_max {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {N : Ω → ℝ} {μ : Measure Ω} {c : ℝ} (hc : 0 ≤ c)
    (hE : 0 < ∫ ω, N ω ^ 2 ∂μ) :
    let E := ∫ ω, N ω ^ 2 ∂μ
    let S := Real.sqrt (ProbabilityTheory.variance (fun ω ↦ N ω ^ 2) μ)
    let βStar := E / (E + c * S)
    βStar ∈ Set.Icc 0 1 ∧
      IsMaxOn (fun β ↦ linearExpectedUtility N μ β - c * linearUtilityStd N μ β)
        (Set.Icc 0 1) βStar ∧
      (∀ β : ℝ, IsMaxOn (fun x ↦ linearExpectedUtility N μ x - c * linearUtilityStd N μ x)
        (Set.Icc 0 1) β → β ∈ Set.Icc 0 1 → β = βStar) := by
  intro E S βStar
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  have hden : 0 < E + c * S := by positivity
  have hβ_mem : βStar ∈ Set.Icc 0 1 :=
    ⟨div_nonneg hE.le hden.le, (div_le_one hden).mpr (by linarith [mul_nonneg hc hS_nn])⟩
  have hval : linearExpectedUtility N μ βStar - c * linearUtilityStd N μ βStar =
      E ^ 2 / (2 * (E + c * S)) := by
    rw [linearUtilityStd_eq]
    simp only [linearExpectedUtility]
    change βStar * (1 - βStar / 2) * E - c * ((1 / 2) * βStar ^ 2 * S) = E ^ 2 / (2 * (E + c * S))
    simp only [βStar]; field_simp [hden.ne']; ring
  have hquad : ∀ β : ℝ, E ^ 2 / (2 * (E + c * S)) -
      (linearExpectedUtility N μ β - c * linearUtilityStd N μ β) =
      ((E + c * S) / 2) * (β - βStar) ^ 2 := by
    intro β
    rw [linearUtilityStd_eq]
    simp only [linearExpectedUtility]
    change E ^ 2 / (2 * (E + c * S)) - (β * (1 - β / 2) * E - c * ((1 / 2) * β ^ 2 * S)) =
      ((E + c * S) / 2) * (β - E / (E + c * S)) ^ 2
    field_simp [hden.ne']; ring
  have hmax : IsMaxOn (fun β ↦ linearExpectedUtility N μ β - c * linearUtilityStd N μ β)
      (Set.Icc 0 1) βStar := by
    rw [isMaxOn_iff]
    intro β _
    rw [hval]
    have hnn : 0 ≤ ((E + c * S) / 2) * (β - βStar) ^ 2 := by positivity
    linarith [hquad β]
  refine ⟨hβ_mem, hmax, fun β hβ_max hβ_in ↦ ?_⟩
  have h1 : linearExpectedUtility N μ β - c * linearUtilityStd N μ β ≤
      E ^ 2 / (2 * (E + c * S)) := by
    rw [← hval]
    exact hmax hβ_in
  have h2 : E ^ 2 / (2 * (E + c * S)) ≤
      linearExpectedUtility N μ β - c * linearUtilityStd N μ β := by
    rw [← hval]
    exact hβ_max hβ_mem
  have hzero : ((E + c * S) / 2) * (β - βStar) ^ 2 = 0 := by linarith [hquad β]
  rcases mul_eq_zero.mp hzero with h | h
  · linarith
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)

/-- At `c = 0`, the normalized optimal retention rate reduces to `1` (no taxation). -/
theorem linear_optimal_beta_zero : (1 + (0 : ℝ))⁻¹ = 1 := by norm_num

/-- As risk/inequality aversion `c → +∞`, the normalized optimal retention rate `(1 + c)⁻¹`
tends to `0`. -/
theorem tendsto_linear_optimal_beta_atTop :
    Filter.Tendsto (fun c : ℝ ↦ (1 + c)⁻¹) Filter.atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop tendsto_id)

/-- For a general skill distribution with `0 < E[N^2]` and `0 < Var(N^2)`, the optimal retention
rate `β*(c)` equals `1` at `c = 0` and tends to `0` as `c → +∞`. -/
theorem tendsto_linear_optimal_beta_general_atTop {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {N : Ω → ℝ} {μ : Measure Ω} (hE : 0 < ∫ ω, N ω ^ 2 ∂μ)
    (hVar : 0 < ProbabilityTheory.variance (fun ω ↦ N ω ^ 2) μ) :
    let E := ∫ ω, N ω ^ 2 ∂μ
    let S := Real.sqrt (ProbabilityTheory.variance (fun ω ↦ N ω ^ 2) μ)
    E / (E + 0 * S) = 1 ∧
      Filter.Tendsto (fun c : ℝ ↦ E / (E + c * S)) Filter.atTop (nhds 0) := by
  intro E S
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hVar
  refine ⟨by rw [zero_mul, add_zero, div_self hE.ne'], ?_⟩
  have hlin : Filter.Tendsto (fun c : ℝ ↦ E + c * S) Filter.atTop Filter.atTop :=
    tendsto_const_nhds.add_atTop (tendsto_id.atTop_mul_const hS_pos)
  have hinv := tendsto_inv_atTop_zero.comp hlin
  simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using
    (tendsto_const_nhds (x := E)).mul hinv

end Papers.arxiv_2408_14476
