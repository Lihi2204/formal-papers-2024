module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Holden, "Some properties of Euler
   capital allocation", arXiv:2405.00606 (v1), https://arxiv.org/abs/2405.00606. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00606.Defs
public import TauCeti.Probability.Distributions.Uniform.Quantile
import PaperLib.Probability.Decision.DisutilityRisk

/-!
# Example 2: Continuous Dependent Non-Monotonicity of VaR Euler Allocation

This module formalizes Section 3, Example 2 of Lars Holden, *Some properties of Euler capital
allocation* (`arXiv:2405.00606v1`): a symmetric atomless-at-zero cash flow `X₁` and dependent
hedge `X₂ = if X₁ ≤ 0 then -X₁ else -2 * X₁` in the portfolio `X = 3 • X₁ + X₂`, where `X₂`
stochastically dominates `X₁`, `X` has the same marginal distribution as `X₂`, and for
`α ∈ (1/2, 1)` the Euler allocations satisfy
`VaR_α(X₂, X) = -VaR_α(X₁) < 0 < 3 * VaR_α(X₁) = VaR_α(3 X₁, X)` (and `VaR_α(X₁)` in unit
weight coordinates), instantiated concretely on `uniformMeasure (-1) 1`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2405_00606

section Example2

private lemma cdf_map_neg_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (z : ℝ) :
    cdf (P.map (-X)) z = P.real {ω | -X ω ≤ z} := by
  rw [Measure.cdf_map P (-X) hX.neg z]
  rfl

private lemma cashFlowVaR_eq_quantile_neg {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    cashFlowVaR P α X = (P.map (-X)).quantile α := by
  rw [cashFlowVaR_apply, rvValueAtRisk_apply, valueAtRisk_apply]

/-- Dependent second asset `X₂ = if X₁ ≤ 0 then -X₁ else -2 * X₁` in Example 2. -/
noncomputable def ex2X2 {Ω : Type*} (X₁ : Ω → ℝ) (ω : Ω) : ℝ :=
  if X₁ ω ≤ 0 then -X₁ ω else -2 * X₁ ω

/-- Definitional equality for `ex2X2`. -/
lemma ex2X2_def {Ω : Type*} (X₁ : Ω → ℝ) :
    ex2X2 X₁ = fun ω ↦ if X₁ ω ≤ 0 then -X₁ ω else -2 * X₁ ω := by
  unfold ex2X2; rfl

/-- Pointwise evaluation of `ex2X2`. -/
@[simp] lemma ex2X2_apply {Ω : Type*} (X₁ : Ω → ℝ) (ω : Ω) :
    ex2X2 X₁ ω = if X₁ ω ≤ 0 then -X₁ ω else -2 * X₁ ω := by
  unfold ex2X2; rfl

/-- Portfolio `X = 3 • X₁ + X₂` in Example 2. -/
noncomputable def ex2Portfolio {Ω : Type*} (X₁ : Ω → ℝ) : Ω → ℝ :=
  (3 : ℝ) • X₁ + ex2X2 X₁

/-- Definitional equality for `ex2Portfolio`. -/
lemma ex2Portfolio_def {Ω : Type*} (X₁ : Ω → ℝ) :
    ex2Portfolio X₁ = (3 : ℝ) • X₁ + ex2X2 X₁ := by
  unfold ex2Portfolio; rfl

/-- Pointwise evaluation of `ex2Portfolio`. -/
@[simp] lemma ex2Portfolio_apply {Ω : Type*} (X₁ : Ω → ℝ) (ω : Ω) :
    ex2Portfolio X₁ ω = 3 * X₁ ω + ex2X2 X₁ ω := by
  rw [ex2Portfolio_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- Pointwise piecewise formula `X = if X₁ ≤ 0 then 2 * X₁ else X₁` in Example 2. -/
theorem ex2Portfolio_eq {Ω : Type*} (X₁ : Ω → ℝ) (ω : Ω) :
    ex2Portfolio X₁ ω = if X₁ ω ≤ 0 then 2 * X₁ ω else X₁ ω := by
  simp only [ex2Portfolio_apply, ex2X2_apply]
  split_ifs <;> ring

private lemma measurable_ex2X2 {Ω : Type*} [MeasurableSpace Ω] {X₁ : Ω → ℝ}
    (hX₁ : Measurable X₁) : Measurable (ex2X2 X₁) := by
  rw [ex2X2_def]
  exact Measurable.ite (measurableSet_le hX₁ measurable_const) hX₁.neg (measurable_const.mul hX₁)

/-- For `z ≥ 0` and symmetric `X₁`, `P(X₂ ≤ z) = P(X₁ ≤ z)`. -/
theorem ex2X2_cdf_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X₁ : Ω → ℝ}
    (hsym : ∀ z : ℝ, P.real {ω | -X₁ ω ≤ z} = P.real {ω | X₁ ω ≤ z})
    {z : ℝ} (hz : 0 ≤ z) :
    P.real {ω | ex2X2 X₁ ω ≤ z} = P.real {ω | X₁ ω ≤ z} := by
  have hset : {ω | ex2X2 X₁ ω ≤ z} = {ω | -X₁ ω ≤ z} := by
    ext ω
    simp only [mem_ofPred_eq, ex2X2_apply]
    split_ifs with h1 <;> constructor <;> intro h <;> linarith
  rw [hset, hsym z]

/-- For `z < 0` and symmetric `X₁`, `P(X₂ ≤ z) = P(X₁ ≤ z / 2)`. -/
theorem ex2X2_cdf_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X₁ : Ω → ℝ}
    (hsym : ∀ z : ℝ, P.real {ω | -X₁ ω ≤ z} = P.real {ω | X₁ ω ≤ z})
    {z : ℝ} (hz : z < 0) :
    P.real {ω | ex2X2 X₁ ω ≤ z} = P.real {ω | X₁ ω ≤ z / 2} := by
  have hset : {ω | ex2X2 X₁ ω ≤ z} = {ω | -X₁ ω ≤ z / 2} := by
    ext ω
    simp only [mem_ofPred_eq, ex2X2_apply]
    split_ifs with h1 <;> constructor <;> intro h <;> linarith
  rw [hset, hsym (z / 2)]

/-- First-order stochastic dominance in Example 2: `P(X₁ ≤ z) ≤ P(X₂ ≤ z)` for all `z : ℝ`. -/
theorem ex2_stoch_dom {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X₁ : Ω → ℝ} (hsym : ∀ z : ℝ, P.real {ω | -X₁ ω ≤ z} = P.real {ω | X₁ ω ≤ z})
    (z : ℝ) :
    P.real {ω | X₁ ω ≤ z} ≤ P.real {ω | ex2X2 X₁ ω ≤ z} := by
  rcases le_or_gt 0 z with hz | hz
  · rw [ex2X2_cdf_nonneg hsym hz]
  · rw [ex2X2_cdf_neg hsym hz]
    refine measureReal_mono fun ω (hω : X₁ ω ≤ z) ↦ ?_
    change X₁ ω ≤ z / 2
    linarith

/-- The portfolio `X = 3 • X₁ + X₂` has the exact same cumulative distribution function as `X₂`. -/
theorem ex2Portfolio_same_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X₁ : Ω → ℝ}
    (hsym : ∀ z : ℝ, P.real {ω | -X₁ ω ≤ z} = P.real {ω | X₁ ω ≤ z}) (z : ℝ) :
    P.real {ω | ex2Portfolio X₁ ω ≤ z} = P.real {ω | ex2X2 X₁ ω ≤ z} := by
  rcases le_or_gt 0 z with hz | hz
  · have hset : {ω | ex2Portfolio X₁ ω ≤ z} = {ω | X₁ ω ≤ z} := by
      ext ω
      simp only [mem_ofPred_eq, ex2Portfolio_eq]
      split_ifs <;> constructor <;> intro h <;> linarith
    rw [hset, ex2X2_cdf_nonneg hsym hz]
  · have hset : {ω | ex2Portfolio X₁ ω ≤ z} = {ω | X₁ ω ≤ z / 2} := by
      ext ω
      simp only [mem_ofPred_eq, ex2Portfolio_eq]
      split_ifs <;> constructor <;> intro h <;> linarith
    rw [hset, ex2X2_cdf_neg hsym hz]

private lemma ex2_cdf_neg_zero_eq_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ : Ω → ℝ} (hX₁ : Measurable X₁)
    (hsym : ∀ z : ℝ, P.real {ω | -X₁ ω ≤ z} = P.real {ω | X₁ ω ≤ z})
    (hzero : P {ω | X₁ ω = 0} = 0) :
    cdf (P.map (-X₁)) 0 = 1 / 2 := by
  have hunion : {ω | X₁ ω ≤ 0} ∪ {ω | -X₁ ω ≤ 0} = Set.univ := by
    ext ω
    simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]
    rcases le_total (X₁ ω) 0 with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hinter : {ω | X₁ ω ≤ 0} ∩ {ω | -X₁ ω ≤ 0} = {ω | X₁ ω = 0} := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩; linarith
    · intro h; simp [h]
  have hmeas1 : MeasurableSet {ω | X₁ ω ≤ 0} := measurableSet_le hX₁ measurable_const
  have hadd := measureReal_union_add_inter (s := {ω | -X₁ ω ≤ 0}) (μ := P) hmeas1
  rw [Set.union_comm, hunion, Set.inter_comm, hinter, probReal_univ, hsym 0, measureReal_def,
    hzero, ENNReal.toReal_zero, add_zero] at hadd
  let _ : IsProbabilityMeasure (P.map (-X₁)) :=
    (Measure.isProbabilityMeasure_map_iff hX₁.neg.aemeasurable).mpr ‹_›
  rw [cdf_eq_real, measureReal_def,
    Measure.map_apply_of_aemeasurable hX₁.neg.aemeasurable measurableSet_Iic, ← measureReal_def]
  change P.real {ω | -X₁ ω ≤ 0} = 1 / 2
  rw [hsym 0]
  linarith

private lemma ex2_cashFlowVaR_X1_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ : Ω → ℝ} (hX₁ : Measurable X₁)
    (hsym : ∀ z : ℝ, P.real {ω | -X₁ ω ≤ z} = P.real {ω | X₁ ω ≤ z})
    (hzero : P {ω | X₁ ω = 0} = 0)
    {α : ℝ} (hα : α ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    0 < cashFlowVaR P α X₁ := by
  rw [cashFlowVaR_eq_quantile_neg,
    Measure.lt_quantile_iff (P.map (-X₁)) (by linarith [hα.1]) hα.2,
    ex2_cdf_neg_zero_eq_half hX₁ hsym hzero]
  exact hα.1

/-- Exact bivariate weighted VaR formula in Example 2: when `0 < 3 * u₁ - u₂` and
`0 < 3 * u₁ - 2 * u₂`, `VaR_α(u₁ (3 X₁) + u₂ X₂) = (3 * u₁ - u₂) * VaR_α(X₁)`. -/
theorem ex2_var_weighted {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ : Ω → ℝ} (hX₁ : Measurable X₁)
    (hsym : ∀ z : ℝ, P.real {ω | -X₁ ω ≤ z} = P.real {ω | X₁ ω ≤ z})
    (hzero : P {ω | X₁ ω = 0} = 0)
    {α : ℝ} (hα : α ∈ Set.Ioo (1 / 2 : ℝ) 1)
    {u₁ u₂ : ℝ} (hu₁ : 0 < 3 * u₁ - u₂) (hu₂ : 0 < 3 * u₁ - 2 * u₂) :
    cashFlowVaR P α (u₁ • ((3 : ℝ) • X₁) + u₂ • ex2X2 X₁) =
      (3 * u₁ - u₂) * cashFlowVaR P α X₁ := by
  have hα0 : 0 < α := by linarith [hα.1]
  have hq_pos : 0 < (P.map (-X₁)).quantile α := by
    simpa [cashFlowVaR_eq_quantile_neg] using ex2_cashFlowVaR_X1_pos hX₁ hsym hzero hα
  have hW_meas : Measurable (u₁ • ((3 : ℝ) • X₁) + u₂ • ex2X2 X₁) :=
    ((hX₁.const_smul (3 : ℝ)).const_smul u₁).add ((measurable_ex2X2 hX₁).const_smul u₂)
  rw [cashFlowVaR_eq_quantile_neg, cashFlowVaR_eq_quantile_neg]
  conv_lhs => rw [Measure.quantile_def]
  have hset : {z : ℝ | α ≤ cdf (P.map (-(u₁ • ((3 : ℝ) • X₁) + u₂ • ex2X2 X₁))) z} =
      Set.Ici ((3 * u₁ - u₂) * (P.map (-X₁)).quantile α) := by
    ext z
    simp only [mem_ofPred_eq, mem_Ici]
    rw [cdf_map_neg_eq hW_meas.aemeasurable z]
    rcases le_or_gt 0 z with hz | hz
    · have hpre : {ω | -(u₁ • ((3 : ℝ) • X₁) + u₂ • ex2X2 X₁) ω ≤ z} =
          {ω | -X₁ ω ≤ z / (3 * u₁ - u₂)} := by
        ext ω
        simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          ex2X2_apply, le_div_iff₀ hu₁]
        split_ifs with h1
        · constructor <;> intro h <;> linarith
        · have hz_neg : -z ≤ 0 := by linarith
          constructor <;> intro h
          · nlinarith
          · nlinarith
      rw [hpre, ← cdf_map_neg_eq hX₁.aemeasurable (z / (3 * u₁ - u₂)),
        ← Measure.quantile_le_iff (P.map (-X₁)) hα0 hα.2, le_div_iff₀' hu₁]
    · have hpre : {ω | -(u₁ • ((3 : ℝ) • X₁) + u₂ • ex2X2 X₁) ω ≤ z} =
          {ω | -X₁ ω ≤ z / (3 * u₁ - 2 * u₂)} := by
        ext ω
        simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          ex2X2_apply, le_div_iff₀ hu₂]
        split_ifs with h1
        · constructor <;> intro h
          · nlinarith
          · nlinarith
        · constructor <;> intro h <;> linarith
      rw [hpre, ← cdf_map_neg_eq hX₁.aemeasurable (z / (3 * u₁ - 2 * u₂))]
      have hcdf_le : cdf (P.map (-X₁)) (z / (3 * u₁ - 2 * u₂)) ≤ 1 / 2 := by
        calc cdf (P.map (-X₁)) (z / (3 * u₁ - 2 * u₂))
            ≤ cdf (P.map (-X₁)) 0 :=
              monotone_cdf (P.map (-X₁)) (div_nonpos_of_nonpos_of_nonneg hz.le hu₂.le)
          _ = 1 / 2 := ex2_cdf_neg_zero_eq_half hX₁ hsym hzero
      have hnot1 : ¬ (α ≤ cdf (P.map (-X₁)) (z / (3 * u₁ - 2 * u₂))) := by linarith [hα.1]
      have hnot2 : ¬ ((3 * u₁ - u₂) * (P.map (-X₁)).quantile α ≤ z) := by nlinarith
      exact iff_of_false hnot1 hnot2
  rw [hset, csInf_Ici]

private noncomputable def ex2Deriv (q : ℝ) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  q • ((3 : ℝ) • ContinuousLinearMap.proj (0 : Fin 2) - ContinuousLinearMap.proj (1 : Fin 2))

private lemma ex2_hasFDerivAt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ : Ω → ℝ} (hX₁ : Measurable X₁)
    (hsym : ∀ z : ℝ, P.real {ω | -X₁ ω ≤ z} = P.real {ω | X₁ ω ≤ z})
    (hzero : P {ω | X₁ ω = 0} = 0)
    {α : ℝ} (hα : α ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    HasFDerivAt (portfolioRisk (cashFlowVaR P α) ![(3 : ℝ) • X₁, ex2X2 X₁])
      (ex2Deriv (cashFlowVaR P α X₁)) (fun _ ↦ 1) := by
  refine (ex2Deriv (cashFlowVaR P α X₁)).hasFDerivAt.congr_of_eventuallyEq ?_
  let U : Set (Fin 2 → ℝ) := {u | 0 < 3 * u 0 - u 1 ∧ 0 < 3 * u 0 - 2 * u 1}
  have hopen : IsOpen U :=
    (isOpen_lt continuous_const
        ((continuous_const.mul (continuous_apply 0)).sub (continuous_apply 1))).inter
      (isOpen_lt continuous_const
        ((continuous_const.mul (continuous_apply 0)).sub
          (continuous_const.mul (continuous_apply 1))))
  have hmem : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ U := by
    simp only [U, mem_ofPred_eq]
    constructor <;> norm_num
  filter_upwards [hopen.mem_nhds hmem] with u hu
  have hfun : (fun ω ↦ ∑ i : Fin 2, u i * (![(3 : ℝ) • X₁, ex2X2 X₁] i ω)) =
      u 0 • ((3 : ℝ) • X₁) + u 1 • ex2X2 X₁ := by
    ext ω
    simp [Fin.sum_univ_two]
  rw [portfolioRisk_apply, hfun, ex2_var_weighted hX₁ hsym hzero hα hu.1 hu.2]
  simp only [ex2Deriv, smul_apply, sub_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

/-- Euler capital allocation to `3 • X₁` at `(1, 1)` in Example 2:
`VaR_α(3 X₁, 3 X₁ + X₂) = 3 * VaR_α(X₁)`. -/
theorem ex2_euler_X1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ : Ω → ℝ} (hX₁ : Measurable X₁)
    (hsym : ∀ z : ℝ, P.real {ω | -X₁ ω ≤ z} = P.real {ω | X₁ ω ≤ z})
    (hzero : P {ω | X₁ ω = 0} = 0)
    {α : ℝ} (hα : α ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    eulerAllocation (cashFlowVaR P α) ![(3 : ℝ) • X₁, ex2X2 X₁] 0 = 3 * cashFlowVaR P α X₁ := by
  rw [eulerAllocation_apply, (ex2_hasFDerivAt hX₁ hsym hzero hα).fderiv]
  simp [ex2Deriv, mul_comm]

/-- Euler capital allocation to `X₂` at `(1, 1)` in Example 2:
`VaR_α(X₂, 3 X₁ + X₂) = -VaR_α(X₁)`. -/
theorem ex2_euler_X2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ : Ω → ℝ} (hX₁ : Measurable X₁)
    (hsym : ∀ z : ℝ, P.real {ω | -X₁ ω ≤ z} = P.real {ω | X₁ ω ≤ z})
    (hzero : P {ω | X₁ ω = 0} = 0)
    {α : ℝ} (hα : α ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    eulerAllocation (cashFlowVaR P α) ![(3 : ℝ) • X₁, ex2X2 X₁] 1 = -cashFlowVaR P α X₁ := by
  rw [eulerAllocation_apply, (ex2_hasFDerivAt hX₁ hsym hzero hα).fderiv]
  simp [ex2Deriv]

/-- Strict non-monotonicity of VaR Euler allocation in Example 2:
`VaR_α(X₂, 3 X₁ + X₂) < 0 < VaR_α(3 X₁, 3 X₁ + X₂)`. -/
theorem ex2_euler_nonmonotone {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ : Ω → ℝ} (hX₁ : Measurable X₁)
    (hsym : ∀ z : ℝ, P.real {ω | -X₁ ω ≤ z} = P.real {ω | X₁ ω ≤ z})
    (hzero : P {ω | X₁ ω = 0} = 0)
    {α : ℝ} (hα : α ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    eulerAllocation (cashFlowVaR P α) ![(3 : ℝ) • X₁, ex2X2 X₁] 1 < 0 ∧
      0 < eulerAllocation (cashFlowVaR P α) ![(3 : ℝ) • X₁, ex2X2 X₁] 0 := by
  have hpos := ex2_cashFlowVaR_X1_pos hX₁ hsym hzero hα
  rw [ex2_euler_X2 hX₁ hsym hzero hα, ex2_euler_X1 hX₁ hsym hzero hα]
  exact ⟨by linarith, by linarith⟩

/-- The uniform distribution on `(-1, 1)` is symmetric around `0`. -/
theorem uniform_neg_one_one_symm (z : ℝ) :
    (TauCeti.Probability.uniformMeasure (-1) 1).real {x : ℝ | -x ≤ z} =
      (TauCeti.Probability.uniformMeasure (-1) 1).real {x : ℝ | x ≤ z} := by
  have h1 : {x : ℝ | -x ≤ z} = Set.Ici (-z) := by ext x; simp [neg_le]
  have h2 : {x : ℝ | x ≤ z} = Set.Iic z := rfl
  have hab : (-1 : ℝ) < 1 := by norm_num
  have := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  rw [h1, h2, ← cdf_eq_real, TauCeti.Probability.cdf_uniformMeasure hab z]
  by_cases hz1 : z ≤ -1
  · have hsub : Set.Ici (-z) ⊆ Set.Ici (1 : ℝ) := Set.Ici_subset_Ici.mpr (by linarith)
    have hzero1 : TauCeti.Probability.uniformMeasure (-1) 1 (Set.Ici (1 : ℝ)) = 0 := by
      rw [TauCeti.Probability.uniformMeasure_Ici hab (by norm_num : (-1 : ℝ) ≤ 1)]
      norm_num
    simp only [hz1, ↓reduceIte, measureReal_def, measure_mono_null hsub hzero1, ENNReal.toReal_zero]
  · push Not at hz1
    simp only [hz1.not_ge, ↓reduceIte]
    by_cases hz2 : 1 ≤ z
    · have hsub : Set.Ioc (-1 : ℝ) 1 ⊆ Set.Ici (-z) := by
        intro x hx
        simp only [mem_Ioc, mem_Ici] at hx ⊢
        linarith
      have hinter : Set.Ici (-z) ∩ Set.Ioc (-1 : ℝ) 1 = Set.Ioc (-1 : ℝ) 1 :=
        Set.inter_eq_right.mpr hsub
      simp only [hz2, ↓reduceIte, measureReal_def, TauCeti.Probability.uniformMeasure_apply,
        hinter, Real.volume_Ioc, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - -1)]
      norm_num
    · push Not at hz2
      simp only [hz2.not_ge, ↓reduceIte, measureReal_def,
        TauCeti.Probability.uniformMeasure_Ici hab (by linarith : (-1 : ℝ) ≤ -z),
        ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ (1 - -z) / (1 - -1))]
      ring

/-- The uniform distribution on `(-1, 1)` gives zero mass to `{0}`. -/
theorem uniform_neg_one_one_singleton_zero :
    TauCeti.Probability.uniformMeasure (-1) 1 {x : ℝ | x = 0} = 0 := by
  have hset : {x : ℝ | x = 0} = ({0} : Set ℝ) := rfl
  rw [hset, TauCeti.Probability.uniformMeasure_apply]
  have hinter : ({0} : Set ℝ) ∩ Set.Ioc (-1 : ℝ) 1 = {0} := by
    ext x; simp only [mem_inter_iff, mem_singleton_iff, mem_Ioc, and_iff_left_iff_imp]
    rintro rfl; constructor <;> norm_num
  rw [hinter, Real.volume_singleton, mul_zero]

/-- Concrete continuous witness for Example 2 on `uniformMeasure (-1) 1` at `α = 3 / 4`:
`X₂` stochastically dominates `id`, yet `VaR_{3/4}(X₂, 3 • id + X₂) = -1/2 < 0 < 3/2 =
VaR_{3/4}(3 • id, 3 • id + X₂)`. -/
theorem ex2_uniform_witness :
    let P := TauCeti.Probability.uniformMeasure (-1) 1
    (∀ z : ℝ, P.real {x | x ≤ z} ≤ P.real {x | ex2X2 id x ≤ z}) ∧
      eulerAllocation (cashFlowVaR P (3 / 4)) ![(3 : ℝ) • id, ex2X2 id] 1 = -(1 / 2) ∧
      eulerAllocation (cashFlowVaR P (3 / 4)) ![(3 : ℝ) • id, ex2X2 id] 0 = 3 / 2 := by
  dsimp only
  have hab : (-1 : ℝ) < 1 := by norm_num
  have := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have hα : (3 / 4 : ℝ) ∈ Set.Ioo (1 / 2 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hα01 : (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hvar_id : cashFlowVaR (TauCeti.Probability.uniformMeasure (-1) 1) (3 / 4) id = 1 / 2 := by
    rw [cashFlowVaR_eq_quantile_neg,
      Measure.quantile_eq_of_le_cdf_iff ((TauCeti.Probability.uniformMeasure (-1) 1).map (-id))
        (TauCeti.Probability.uniformMeasure (-1) 1) fun z ↦ ?_,
      TauCeti.Probability.quantile_uniformMeasure hab hα01]
    · norm_num
    · rw [cdf_map_neg_eq measurable_id.aemeasurable z]
      change 3 / 4 ≤ (TauCeti.Probability.uniformMeasure (-1) 1).real {x : ℝ | -x ≤ z} ↔
        3 / 4 ≤ cdf (TauCeti.Probability.uniformMeasure (-1) 1) z
      rw [uniform_neg_one_one_symm z, cdf_eq_real]
      rfl
  refine ⟨ex2_stoch_dom uniform_neg_one_one_symm, ?_, ?_⟩
  · rw [ex2_euler_X2 measurable_id uniform_neg_one_one_symm uniform_neg_one_one_singleton_zero hα,
      hvar_id]
  · rw [ex2_euler_X1 measurable_id uniform_neg_one_one_symm uniform_neg_one_one_singleton_zero hα,
      hvar_id]
    norm_num

/-- Partial derivatives of `portfolioRisk (cashFlowVaR P α) ![X₁, ex2X2 X₁]` at weights `![3, 1]`
equal `VaR_α(X₁)` in coordinate `0` and `-VaR_α(X₁)` in coordinate `1`. -/
theorem ex2_euler_X1_unit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ : Ω → ℝ} (hX₁ : Measurable X₁)
    (hsym : ∀ z : ℝ, P.real {ω | -X₁ ω ≤ z} = P.real {ω | X₁ ω ≤ z})
    (hzero : P {ω | X₁ ω = 0} = 0)
    {α : ℝ} (hα : α ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    fderiv ℝ (portfolioRisk (cashFlowVaR P α) ![X₁, ex2X2 X₁]) ![3, 1] (Pi.single 0 1) =
        cashFlowVaR P α X₁ ∧
      fderiv ℝ (portfolioRisk (cashFlowVaR P α) ![X₁, ex2X2 X₁]) ![3, 1] (Pi.single 1 1) =
        -cashFlowVaR P α X₁ := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 2)
  let D : (Fin 2 → ℝ) →L[ℝ] ℝ := (cashFlowVaR P α X₁) • (p0 - p1)
  have hderiv : HasFDerivAt (portfolioRisk (cashFlowVaR P α) ![X₁, ex2X2 X₁]) D ![3, 1] := by
    refine D.hasFDerivAt.congr_of_eventuallyEq ?_
    let U : Set (Fin 2 → ℝ) := {u | 0 < u 0 - u 1 ∧ 0 < u 0 - 2 * u 1}
    have hopen : IsOpen U :=
      (isOpen_lt continuous_const ((continuous_apply 0).sub (continuous_apply 1))).inter
        (isOpen_lt continuous_const
          ((continuous_apply 0).sub (continuous_const.mul (continuous_apply 1))))
    have hmem : (![3, 1] : Fin 2 → ℝ) ∈ U := by
      simp only [U, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor <;> norm_num
    filter_upwards [hopen.mem_nhds hmem] with u hu
    have hfun : (fun ω ↦ ∑ i : Fin 2, u i * (![X₁, ex2X2 X₁] i ω)) =
        (u 0 / 3) • ((3 : ℝ) • X₁) + u 1 • ex2X2 X₁ := by
      ext ω
      simp [Fin.sum_univ_two]
      ring
    have hu₁ : 0 < 3 * (u 0 / 3) - u 1 := by linarith [hu.1]
    have hu₂ : 0 < 3 * (u 0 / 3) - 2 * u 1 := by linarith [hu.2]
    rw [portfolioRisk_apply, hfun, ex2_var_weighted hX₁ hsym hzero hα hu₁ hu₂]
    simp only [D, p0, p1, smul_apply, sub_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  rw [hderiv.fderiv]
  simp [D, p0, p1]

end Example2

end Papers.arxiv_2405_00606
