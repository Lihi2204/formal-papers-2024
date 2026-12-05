module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Idir Arab, Milto Hadjikyriakou, Paulo
   Eduardo Oliveira, "Stochastic orders and shape properties for a new distorted proportional
   odds model", arXiv:2411.03828, https://arxiv.org/abs/2411.03828. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03828.Preliminaries
public import TauCeti.Probability.Distributions.GeneralizedPareto.Relations

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Distributions.GeneralizedPareto.Cdf

/-!
# Enlarged Log-Logistic Family of Distributions

Formalization of the first part of Section 5 (`sec:GLL`) of *Stochastic orders and shape
properties for a new distorted proportional odds model* (`arXiv:2411.03828`), introducing the
enlarged log-logistic distribution $\mathrm{ELL}(\alpha, \beta, \theta)$ under standard Lean axioms
and establishing its aging properties and usual stochastic orderings.

## Main declarations

- `Papers.arxiv_2411_03828.ellCdf`, `Papers.arxiv_2411_03828.ellMeasure`,
  `Papers.arxiv_2411_03828.ellDensity`, `Papers.arxiv_2411_03828.ellHazardRate`,
  `Papers.arxiv_2411_03828.ellQuantile`: CDF, probability measure, Lebesgue density, hazard rate,
  and quantile function of $\mathrm{ELL}(\alpha, \beta, \theta)$, together with special cases
  `ellMeasure_zero_eq_logLogisticMeasure`, `ellMeasure_zero_one_one_eq_stdLogLogisticMeasure`,
  `ellMeasure_one_eq_generalizedPareto`, `ellMeasure_one_eq_pareto`, and `oddsFun_ellMeasure`.
- `Papers.arxiv_2411_03828.isDFR_ellMeasure`, `Papers.arxiv_2411_03828.isIOR_ellMeasure`,
  `Papers.arxiv_2411_03828.isDOR_ellMeasure`: DFR (`1 < α + θ`), IOR (`θ ≤ 1`), and DOR
  (`1 ≤ θ`) aging classifications.
- `Papers.arxiv_2411_03828.stochOrderLe_ellMeasure_of_st1`,
  `Papers.arxiv_2411_03828.stochOrderLe_ellMeasure_of_st2`,
  `Papers.arxiv_2411_03828.stochOrderLe_ellMeasure`: general usual stochastic order comparisons
  under `(ST1)` and `(ST2)`.
- `Papers.arxiv_2411_03828.stochOrderLe_ellMeasure_of_alpha_le`,
  `Papers.arxiv_2411_03828.stochOrderLe_ellMeasure_of_beta_le`,
  `Papers.arxiv_2411_03828.stochOrderLe_ellMeasure_of_theta_lt`: one-parameter usual stochastic
  order comparisons.

## Source correspondence

Formalizes Section 5 (`sec:GLL`, `def:GLL`, `thm:GLL-IHRIOR`, `thm:genGLLst`, `cor:genGLLst`,
lines 603–749) of `arXiv:2411.03828` (`ModPropOddsREV1_v5.tex`):
- `def:GLL` (`eq:GLL`) and explicit functionals: `ellCdf`, `ellMeasure`, `ellDensity`,
  `ellHazardRate`, `ellQuantile`, `oddsFun_ellMeasure`, `ellMeasure_zero_eq_logLogisticMeasure`,
  `ellMeasure_zero_one_one_eq_stdLogLogisticMeasure`, `ellMeasure_one_eq_generalizedPareto`,
  `ellMeasure_one_eq_pareto`.
- `thm:GLL-IHRIOR`: `isDFR_ellMeasure`, `isIOR_ellMeasure`, `isDOR_ellMeasure`.
- `thm:genGLLst`: `stochOrderLe_ellMeasure_of_st1`, `stochOrderLe_ellMeasure_of_st2`,
  `stochOrderLe_ellMeasure`.
- `cor:genGLLst`: `stochOrderLe_ellMeasure_of_alpha_le`, `stochOrderLe_ellMeasure_of_beta_le`,
  `stochOrderLe_ellMeasure_of_theta_lt`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2411_03828

/-! ### Definition and elementary functionals of the enlarged log-logistic family -/

section EllDistribution

/-- Cumulative distribution function of the enlarged log-logistic law
$\mathrm{ELL}(\alpha, \beta, \theta)$: `1 - 1 / ((x / β + α ^ θ) ^ (1 / θ) + 1 - α)` for `0 ≤ x`
and `0` for `x < 0`. -/
@[expose] noncomputable def ellCdf (α β θ x : ℝ) : ℝ :=
  if 0 ≤ x then 1 - 1 / ((x / β + α ^ θ) ^ (1 / θ) + 1 - α) else 0

/-- Definitional expansion of `ellCdf`. -/
theorem ellCdf_def (α β θ x : ℝ) :
    ellCdf α β θ x = if 0 ≤ x then 1 - 1 / ((x / β + α ^ θ) ^ (1 / θ) + 1 - α) else 0 := rfl

/-- Pointwise evaluation of `ellCdf`. -/
@[simp, grind =]
theorem ellCdf_apply (α β θ x : ℝ) :
    ellCdf α β θ x = if 0 ≤ x then 1 - 1 / ((x / β + α ^ θ) ^ (1 / θ) + 1 - α) else 0 := rfl

private theorem rpow_theta_inv_theta {α θ : ℝ} (hα : 0 ≤ α) (hθ : 0 < θ) :
    (α ^ θ) ^ (1 / θ) = α := by
  rw [← Real.rpow_mul hα, mul_one_div_cancel hθ.ne', Real.rpow_one]

private theorem rpow_inv_theta_theta {u θ : ℝ} (hu : 0 ≤ u) (hθ : 0 < θ) :
    (u ^ (1 / θ)) ^ θ = u := by
  rw [← Real.rpow_mul hu, one_div_mul_cancel hθ.ne', Real.rpow_one]

private theorem one_le_ellDenom {α β θ x : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (hx : 0 ≤ x) :
    1 ≤ (x / β + α ^ θ) ^ (1 / θ) + 1 - α := by
  have hbase : α ^ θ ≤ x / β + α ^ θ := le_add_of_nonneg_left (div_nonneg hx hβ.le)
  have hrpow : (α ^ θ) ^ (1 / θ) ≤ (x / β + α ^ θ) ^ (1 / θ) :=
    Real.rpow_le_rpow (Real.rpow_nonneg hα θ) hbase (one_div_nonneg.mpr hθ.le)
  rw [rpow_theta_inv_theta hα hθ] at hrpow
  linarith

private theorem ellDenom_pos {α β θ x : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (hx : 0 ≤ x) :
    0 < (x / β + α ^ θ) ^ (1 / θ) + 1 - α :=
  zero_lt_one.trans_le (one_le_ellDenom hα hβ hθ hx)

/-- At `x = 0`, `ellCdf α β θ 0 = 0` for all valid parameters `0 ≤ α`, `0 < β`, `0 < θ`. -/
theorem ellCdf_zero (α β θ : ℝ) (hα : 0 ≤ α) (hθ : 0 < θ) :
    ellCdf α β θ 0 = 0 := by
  rw [ellCdf_apply, ite_eq_left le_rfl, zero_div, zero_add, rpow_theta_inv_theta hα hθ]
  norm_num

/-- Strict monotonicity of `ellCdf α β θ` on `[0, ∞)`. -/
theorem strictMonoOn_ellCdf {α β θ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) :
    StrictMonoOn (ellCdf α β θ) (Set.Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  rw [ellCdf_apply, ite_eq_left hx, ellCdf_apply, ite_eq_left hy]
  have hbase_nn : 0 ≤ x / β + α ^ θ := add_nonneg (div_nonneg hx hβ.le) (Real.rpow_nonneg hα θ)
  have hbase_lt : x / β + α ^ θ < y / β + α ^ θ :=
    add_lt_add_left (div_lt_div_of_pos_right hxy hβ) (α ^ θ)
  have hrpow_lt : (x / β + α ^ θ) ^ (1 / θ) < (y / β + α ^ θ) ^ (1 / θ) :=
    Real.rpow_lt_rpow hbase_nn hbase_lt (one_div_pos.mpr hθ)
  have hden_lt : (x / β + α ^ θ) ^ (1 / θ) + 1 - α < (y / β + α ^ θ) ^ (1 / θ) + 1 - α := by
    linarith
  have hinv_lt :
      1 / ((y / β + α ^ θ) ^ (1 / θ) + 1 - α) < 1 / ((x / β + α ^ θ) ^ (1 / θ) + 1 - α) :=
    one_div_lt_one_div_of_lt (ellDenom_pos hα hβ hθ hx) hden_lt
  linarith

/-- Global monotonicity of `ellCdf α β θ` on `ℝ`. -/
theorem monotone_ellCdf {α β θ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) :
    Monotone (ellCdf α β θ) := by
  intro x y hxy
  rcases le_or_gt 0 x with hx | hx
  · exact (strictMonoOn_ellCdf hα hβ hθ).monotoneOn hx (hx.trans hxy) hxy
  · rw [ellCdf_apply, ite_eq_right hx.not_ge]
    rcases le_or_gt 0 y with hy | hy
    · rw [← ellCdf_zero α β θ hα hθ]
      exact (strictMonoOn_ellCdf hα hβ hθ).monotoneOn le_rfl hy hy
    · rw [ellCdf_apply, ite_eq_right hy.not_ge]

/-- Global continuity of `ellCdf α β θ` on `ℝ`. -/
theorem continuous_ellCdf {α β θ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) :
    Continuous (ellCdf α β θ) := by
  let f : ℝ → ℝ := fun x ↦ 1 - 1 / ((x / β + α ^ θ) ^ (1 / θ) + 1 - α)
  have hden_cont : Continuous fun x : ℝ ↦ (x / β + α ^ θ) ^ (1 / θ) + 1 - α :=
    (((continuous_id.div_const β).add continuous_const).rpow_const
      fun _ ↦ Or.inr (one_div_nonneg.mpr hθ.le)).add continuous_const |>.sub continuous_const
  have hf_cont : ContinuousOn f (Set.Ici 0) :=
    continuousOn_const.sub
      (continuousOn_const.div hden_cont.continuousOn fun x hx ↦ (ellDenom_pos hα hβ hθ hx).ne')
  have hcont_pos : ContinuousOn (fun x : ℝ ↦ if x ≤ 0 then (0 : ℝ) else f x) (Set.Ici 0) := by
    refine hf_cont.congr fun x (hx : 0 ≤ x) ↦ ?_
    rcases hx.eq_or_lt with rfl | hx_pos
    · rw [ite_eq_left le_rfl]
      have h0 := ellCdf_zero α β θ hα hθ
      rw [ellCdf_apply, ite_eq_left le_rfl] at h0
      exact h0.symm
    · rw [ite_eq_right hx_pos.not_ge]
  have hcont_neg : ContinuousOn (fun x : ℝ ↦ if x ≤ 0 then (0 : ℝ) else f x) (Set.Iic 0) :=
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Iic 0)).congr
      fun x (hx : x ≤ 0) ↦ ite_eq_left hx
  have hglue : (fun x : ℝ ↦ if x ≤ 0 then (0 : ℝ) else f x) = ellCdf α β θ := by
    ext x
    rcases le_or_gt 0 x with hx | hx
    · rcases hx.eq_or_lt with rfl | hx_pos
      · rw [ite_eq_left le_rfl, ellCdf_zero α β θ hα hθ]
      · rw [ite_eq_right hx_pos.not_ge, ellCdf_apply, ite_eq_left hx_pos.le]
    · rw [ite_eq_left hx.le, ellCdf_apply, ite_eq_right hx.not_ge]
  rw [← hglue, ← continuousOn_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
  exact hcont_neg.union_of_isClosed hcont_pos isClosed_Iic isClosed_Ici

/-- Lower tail limit `ellCdf α β θ x → 0` as `x → -∞`. -/
theorem tendsto_ellCdf_atBot (α β θ : ℝ) :
    Tendsto (ellCdf α β θ) atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_lt_atBot 0] with x hx
  rw [ellCdf_apply, ite_eq_right hx.not_ge]

/-- Upper tail limit `ellCdf α β θ x → 1` as `x → +∞`. -/
theorem tendsto_ellCdf_atTop {β θ : ℝ} (α : ℝ) (hβ : 0 < β) (hθ : 0 < θ) :
    Tendsto (ellCdf α β θ) atTop (𝓝 1) := by
  have hlin : Tendsto (fun x : ℝ ↦ x / β + α ^ θ) atTop atTop :=
    (tendsto_id.atTop_div_const hβ).atTop_add tendsto_const_nhds
  have hrpow : Tendsto (fun x : ℝ ↦ (x / β + α ^ θ) ^ (1 / θ)) atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.mpr hθ)).comp hlin
  have hden : Tendsto (fun x : ℝ ↦ (x / β + α ^ θ) ^ (1 / θ) + 1 - α) atTop atTop := by
    simpa [sub_eq_add_neg, add_assoc] using hrpow.atTop_add tendsto_const_nhds
  have hinv : Tendsto (fun x : ℝ ↦ 1 / ((x / β + α ^ θ) ^ (1 / θ) + 1 - α)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hlim : Tendsto (fun x : ℝ ↦ 1 - 1 / ((x / β + α ^ θ) ^ (1 / θ) + 1 - α)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hinv
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [ellCdf_apply, ite_eq_left hx]

/-- Enlarged log-logistic probability measure $\mathrm{ELL}(\alpha, \beta, \theta)$ on `ℝ` for
`0 ≤ α`, `0 < β`, `0 < θ` (and `0` outside the valid parameter domain). -/
@[expose] noncomputable def ellMeasure (α β θ : ℝ) : Measure ℝ :=
  if h : 0 ≤ α ∧ 0 < β ∧ 0 < θ then
    measureOfCdf (ellCdf α β θ) (monotone_ellCdf h.1 h.2.1 h.2.2)
      (fun _ ↦ (continuous_ellCdf h.1 h.2.1 h.2.2).continuousAt.continuousWithinAt)
  else 0

/-- Definitional expansion of `ellMeasure`. -/
theorem ellMeasure_def (α β θ : ℝ) :
    ellMeasure α β θ =
      if h : 0 ≤ α ∧ 0 < β ∧ 0 < θ then
        measureOfCdf (ellCdf α β θ) (monotone_ellCdf h.1 h.2.1 h.2.2)
          (fun _ ↦ (continuous_ellCdf h.1 h.2.1 h.2.2).continuousAt.continuousWithinAt)
      else 0 := rfl

/-- Evaluation of `ellMeasure` on valid parameters `0 ≤ α`, `0 < β`, `0 < θ`. -/
theorem ellMeasure_apply {α β θ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) :
    ellMeasure α β θ =
      measureOfCdf (ellCdf α β θ) (monotone_ellCdf hα hβ hθ)
        (fun _ ↦ (continuous_ellCdf hα hβ hθ).continuousAt.continuousWithinAt) := by
  rw [ellMeasure_def, dite_eq_left ⟨hα, hβ, hθ⟩]

/-- For `0 ≤ α`, `0 < β`, `0 < θ`, `ellMeasure α β θ` is a probability measure. -/
theorem isProbabilityMeasure_ellMeasure {α β θ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) :
    IsProbabilityMeasure (ellMeasure α β θ) := by
  rw [ellMeasure_apply hα hβ hθ]
  exact isProbabilityMeasure_measureOfCdf (ellCdf α β θ) (monotone_ellCdf hα hβ hθ) _
    (tendsto_ellCdf_atBot α β θ) (tendsto_ellCdf_atTop α hβ hθ)

/-- Pointwise CDF of `ellMeasure α β θ` equals `ellCdf α β θ`. -/
@[simp]
theorem cdf_ellMeasure_eq {α β θ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) (x : ℝ) :
    cdf (ellMeasure α β θ) x = ellCdf α β θ x := by
  rw [ellMeasure_apply hα hβ hθ]
  exact cdf_measureOfCdf (ellCdf α β θ) (monotone_ellCdf hα hβ hθ) _
    (tendsto_ellCdf_atBot α β θ) (tendsto_ellCdf_atTop α hβ hθ) x

/-- CDF of `ellMeasure α β θ` on `[0, ∞)`. -/
theorem cdf_ellMeasure_of_nonneg {α β θ x : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (hx : 0 ≤ x) :
    cdf (ellMeasure α β θ) x = 1 - 1 / ((x / β + α ^ θ) ^ (1 / θ) + 1 - α) := by
  rw [cdf_ellMeasure_eq hα hβ hθ x, ellCdf_apply, ite_eq_left hx]

/-- CDF of `ellMeasure α β θ` on `(-∞, 0]`. -/
theorem cdf_ellMeasure_of_nonpos {α β θ x : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (hx : x ≤ 0) :
    cdf (ellMeasure α β θ) x = 0 := by
  rcases hx.eq_or_lt with rfl | hlt
  · rw [cdf_ellMeasure_eq hα hβ hθ 0, ellCdf_zero α β θ hα hθ]
  · rw [cdf_ellMeasure_eq hα hβ hθ x, ellCdf_apply, ite_eq_right hlt.not_ge]

/-- Continuity of `cdf (ellMeasure α β θ)`. -/
theorem continuous_cdf_ellMeasure {α β θ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) :
    Continuous (cdf (ellMeasure α β θ)) := by
  have heq : cdf (ellMeasure α β θ) = ellCdf α β θ := funext (cdf_ellMeasure_eq hα hβ hθ)
  rw [heq]
  exact continuous_ellCdf hα hβ hθ

/-- Survival function of `ellMeasure α β θ` on `[0, ∞)`. -/
@[simp]
theorem survivalFun_ellMeasure_of_nonneg {α β θ x : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (hx : 0 ≤ x) :
    survivalFun (ellMeasure α β θ) x = 1 / ((x / β + α ^ θ) ^ (1 / θ) + 1 - α) := by
  rw [survivalFun_def, cdf_ellMeasure_of_nonneg hα hβ hθ hx, sub_sub_cancel]

/-- Survival function of `ellMeasure α β θ` on `(-∞, 0]`. -/
@[simp]
theorem survivalFun_ellMeasure_of_nonpos {α β θ x : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (hx : x ≤ 0) :
    survivalFun (ellMeasure α β θ) x = 1 := by
  rw [survivalFun_def, cdf_ellMeasure_of_nonpos hα hβ hθ hx, sub_zero]

/-- Strict positivity of `survivalFun (ellMeasure α β θ)` everywhere on `ℝ`. -/
theorem survivalFun_ellMeasure_pos {α β θ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) (x : ℝ) :
    0 < survivalFun (ellMeasure α β θ) x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [survivalFun_ellMeasure_of_nonneg hα hβ hθ hx]
    exact one_div_pos.mpr (ellDenom_pos hα hβ hθ hx)
  · rw [survivalFun_ellMeasure_of_nonpos hα hβ hθ hx.le]
    exact zero_lt_one

/-- `ellMeasure α β θ` assigns zero mass to `(-∞, 0]`. -/
theorem ellMeasure_Iic_zero {α β θ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) :
    ellMeasure α β θ (Set.Iic 0) = 0 := by
  rw [ellMeasure_apply hα hβ hθ]
  exact measureOfCdf_Iic_zero (ellCdf α β θ) (monotone_ellCdf hα hβ hθ) _
    (tendsto_ellCdf_atBot α β θ) (ellCdf_zero α β θ hα hθ)

/-- `ellMeasure α β θ` assigns zero mass to `(-∞, 0)`. -/
theorem ellMeasure_Iio_zero {α β θ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) :
    ellMeasure α β θ (Set.Iio 0) = 0 :=
  measure_mono_null Set.Iio_subset_Iic_self (ellMeasure_Iic_zero hα hβ hθ)

/-- Lebesgue density $k_{\alpha,\beta,\theta}(x)$ of $\mathrm{ELL}(\alpha, \beta, \theta)$ on
`(0, ∞)` (extended by `0` on `(-∞, 0]`). -/
@[expose] noncomputable def ellDensity (α β θ x : ℝ) : ℝ :=
  if 0 < x then
    (x / β + α ^ θ) ^ (1 / θ - 1) / (β * θ * ((x / β + α ^ θ) ^ (1 / θ) + 1 - α) ^ 2)
  else 0

/-- Definitional expansion of `ellDensity`. -/
theorem ellDensity_def (α β θ x : ℝ) :
    ellDensity α β θ x =
      if 0 < x then
        (x / β + α ^ θ) ^ (1 / θ - 1) / (β * θ * ((x / β + α ^ θ) ^ (1 / θ) + 1 - α) ^ 2)
      else 0 := rfl

/-- Pointwise evaluation of `ellDensity` on `(0, ∞)`. -/
@[simp]
theorem ellDensity_of_pos {α β θ x : ℝ} (hx : 0 < x) :
    ellDensity α β θ x =
      (x / β + α ^ θ) ^ (1 / θ - 1) / (β * θ * ((x / β + α ^ θ) ^ (1 / θ) + 1 - α) ^ 2) := by
  rw [ellDensity_def, ite_eq_left hx]

/-- Pointwise evaluation of `ellDensity` on `(-∞, 0]`. -/
@[simp]
theorem ellDensity_of_nonpos {α β θ x : ℝ} (hx : x ≤ 0) :
    ellDensity α β θ x = 0 := by
  rw [ellDensity_def, ite_eq_right hx.not_gt]

/-- Nonnegativity of `ellDensity α β θ` everywhere on `ℝ`. -/
theorem ellDensity_nonneg {α β θ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) (x : ℝ) :
    0 ≤ ellDensity α β θ x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [ellDensity_of_nonpos hx]
  · rw [ellDensity_of_pos hx]
    have hw : 0 < x / β + α ^ θ := add_pos_of_pos_of_nonneg (div_pos hx hβ) (Real.rpow_nonneg hα θ)
    positivity

/-- Derivative of `ellCdf α β θ` at every `x > 0` equals `ellDensity α β θ x`. -/
theorem hasDerivAt_ellCdf {α β θ x : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) (hx : 0 < x) :
    HasDerivAt (ellCdf α β θ) (ellDensity α β θ x) x := by
  have hw_pos : 0 < x / β + α ^ θ :=
    add_pos_of_pos_of_nonneg (div_pos hx hβ) (Real.rpow_nonneg hα θ)
  have hden_pos : 0 < (x / β + α ^ θ) ^ (1 / θ) + 1 - α := ellDenom_pos hα hβ hθ hx.le
  have hw : HasDerivAt (fun t : ℝ ↦ t / β + α ^ θ) (1 / β) x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).mul_const β⁻¹).add_const (α ^ θ)
  have hrpow :
      HasDerivAt (fun t : ℝ ↦ (t / β + α ^ θ) ^ (1 / θ))
        ((1 / θ) * (x / β + α ^ θ) ^ (1 / θ - 1) * (1 / β)) x :=
    (hw.rpow_const (Or.inl hw_pos.ne')).congr_deriv (by ring)
  have hden :
      HasDerivAt (fun t : ℝ ↦ (t / β + α ^ θ) ^ (1 / θ) + 1 - α)
        ((1 / θ) * (x / β + α ^ θ) ^ (1 / θ - 1) * (1 / β)) x := by
    simpa [sub_eq_add_neg, add_assoc] using hrpow.add_const (1 - α)
  have hinv := hden.inv hden_pos.ne'
  have h1 : (fun t : ℝ ↦ 1 - 1 / ((t / β + α ^ θ) ^ (1 / θ) + 1 - α)) =
      fun t : ℝ ↦ 1 - ((t / β + α ^ θ) ^ (1 / θ) + 1 - α)⁻¹ := by
    simp_rw [one_div]
  have hsub :
      HasDerivAt (fun t : ℝ ↦ 1 - 1 / ((t / β + α ^ θ) ^ (1 / θ) + 1 - α))
        (0 - (-((1 / θ) * (x / β + α ^ θ) ^ (1 / θ - 1) * (1 / β)) /
          ((x / β + α ^ θ) ^ (1 / θ) + 1 - α) ^ 2)) x := by
    rw [h1]
    exact (hasDerivAt_const x 1).sub hinv
  have hev : ellCdf α β θ =ᶠ[𝓝 x] fun t : ℝ ↦ 1 - 1 / ((t / β + α ^ θ) ^ (1 / θ) + 1 - α) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    rw [ellCdf_apply, ite_eq_left (le_of_lt ht)]
  refine (hsub.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [ellDensity_of_pos hx]
  field_simp
  ring

/-- Derivative of `cdf (ellMeasure α β θ)` at every `x > 0` equals `ellDensity α β θ x`. -/
theorem hasDerivAt_cdf_ellMeasure {α β θ x : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (hx : 0 < x) :
    HasDerivAt (cdf (ellMeasure α β θ)) (ellDensity α β θ x) x := by
  have heq : cdf (ellMeasure α β θ) = ellCdf α β θ := funext (cdf_ellMeasure_eq hα hβ hθ)
  rw [heq]
  exact hasDerivAt_ellCdf hα hβ hθ hx

/-- Density representation `ellMeasure α β θ = volume.withDensity (ENNReal.ofReal ∘ ellDensity)`. -/
theorem ellMeasure_eq_withDensity {α β θ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) :
    ellMeasure α β θ = volume.withDensity fun x ↦ ENNReal.ofReal (ellDensity α β θ x) := by
  rw [ellMeasure_apply hα hβ hθ]
  have hU_eq : {y : ℝ | 0 < ellCdf α β θ y ∧ ellCdf α β θ y < 1} = Set.Ioi 0 := by
    ext y
    rcases le_or_gt y 0 with hy | hy
    · have hle : ellCdf α β θ y ≤ 0 := by
        rw [← ellCdf_zero α β θ hα hθ]
        exact monotone_ellCdf hα hβ hθ hy
      exact ⟨fun h ↦ False.elim (hle.not_gt h.1), fun h ↦ False.elim (hy.not_gt h)⟩
    · rw [Set.mem_ofPred_eq, ellCdf_apply, ite_eq_left hy.le]
      have hden : 0 < (y / β + α ^ θ) ^ (1 / θ) + 1 - α := ellDenom_pos hα hβ hθ hy.le
      have h0 : 0 < 1 - 1 / ((y / β + α ^ θ) ^ (1 / θ) + 1 - α) := by
        have hlt := strictMonoOn_ellCdf hα hβ hθ le_rfl hy.le hy
        rw [ellCdf_zero α β θ hα hθ, ellCdf_apply, ite_eq_left hy.le] at hlt
        exact hlt
      exact ⟨fun _ ↦ hy, fun _ ↦ ⟨h0, by linarith [one_div_pos.mpr hden]⟩⟩
  refine measureOfCdf_eq_withDensity (ellCdf α β θ) (ellDensity α β θ)
    (monotone_ellCdf hα hβ hθ) (continuous_ellCdf hα hβ hθ)
    (tendsto_ellCdf_atBot α β θ) (tendsto_ellCdf_atTop α hβ hθ)
    (ellDensity_nonneg hα hβ hθ) ?_ ?_ ?_
  · intro x hx
    rw [hU_eq, Set.mem_Ioi, not_lt] at hx
    exact ellDensity_of_nonpos hx
  · rw [hU_eq]
    have hnum : ContinuousOn (fun x : ℝ ↦ (x / β + α ^ θ) ^ (1 / θ - 1)) (Set.Ioi 0) :=
      ((continuous_id.div_const β).add continuous_const).continuousOn.rpow_const
        fun x (hx : 0 < x) ↦ Or.inl
          (add_pos_of_pos_of_nonneg (div_pos hx hβ) (Real.rpow_nonneg hα θ)).ne'
    have hden_cont : Continuous fun x : ℝ ↦ (x / β + α ^ θ) ^ (1 / θ) + 1 - α :=
      (((continuous_id.div_const β).add continuous_const).rpow_const
        fun _ ↦ Or.inr (one_div_nonneg.mpr hθ.le)).add continuous_const |>.sub continuous_const
    have hden : ContinuousOn
        (fun x : ℝ ↦ β * θ * ((x / β + α ^ θ) ^ (1 / θ) + 1 - α) ^ 2) (Set.Ioi 0) :=
      continuousOn_const.mul (hden_cont.pow 2).continuousOn
    refine (hnum.div hden fun x (hx : 0 < x) ↦ ?_).congr fun x (hx : 0 < x) ↦ ellDensity_of_pos hx
    have hd := ellDenom_pos hα hβ hθ hx.le
    positivity
  · rw [hU_eq]
    exact fun x hx ↦ hasDerivAt_ellCdf hα hβ hθ hx

/-- Hazard rate $h_{\alpha,\beta,\theta}(x)$ of $\mathrm{ELL}(\alpha, \beta, \theta)$ on `[0, ∞)`
(extended by `0` on `(-∞, 0)`). -/
@[expose] noncomputable def ellHazardRate (α β θ x : ℝ) : ℝ :=
  if 0 ≤ x then
    (x / β + α ^ θ) ^ (1 / θ - 1) / (β * θ * ((x / β + α ^ θ) ^ (1 / θ) + 1 - α))
  else 0

/-- Definitional expansion of `ellHazardRate`. -/
theorem ellHazardRate_def (α β θ x : ℝ) :
    ellHazardRate α β θ x =
      if 0 ≤ x then
        (x / β + α ^ θ) ^ (1 / θ - 1) / (β * θ * ((x / β + α ^ θ) ^ (1 / θ) + 1 - α))
      else 0 := rfl

/-- Pointwise evaluation of `ellHazardRate` on `[0, ∞)`. -/
@[simp]
theorem ellHazardRate_of_nonneg {α β θ x : ℝ} (hx : 0 ≤ x) :
    ellHazardRate α β θ x =
      (x / β + α ^ θ) ^ (1 / θ - 1) / (β * θ * ((x / β + α ^ θ) ^ (1 / θ) + 1 - α)) := by
  rw [ellHazardRate_def, ite_eq_left hx]

/-- Pointwise evaluation of `ellHazardRate` on `(-∞, 0)`. -/
@[simp]
theorem ellHazardRate_of_neg {α β θ x : ℝ} (hx : x < 0) :
    ellHazardRate α β θ x = 0 := by
  rw [ellHazardRate_def, ite_eq_right hx.not_ge]

/-- On `(0, ∞)`, `ellHazardRate α β θ` equals
`InformationTheory.hazardRate (ellMeasure α β θ) (ellDensity α β θ)`. -/
theorem ellHazardRate_eq_hazardRate {α β θ x : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (hx : 0 < x) :
    ellHazardRate α β θ x =
      InformationTheory.hazardRate (ellMeasure α β θ) (ellDensity α β θ) x := by
  rw [ellHazardRate_of_nonneg hx.le, InformationTheory.hazardRate_def, ellDensity_of_pos hx,
    survivalFun_ellMeasure_of_nonneg hα hβ hθ hx.le]
  have hden : (x / β + α ^ θ) ^ (1 / θ) + 1 - α ≠ 0 := (ellDenom_pos hα hβ hθ hx.le).ne'
  field_simp

/-- Strict positivity of `ellHazardRate α β θ x` for `x > 0`. -/
theorem ellHazardRate_pos {α β θ x : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) (hx : 0 < x) :
    0 < ellHazardRate α β θ x := by
  rw [ellHazardRate_of_nonneg hx.le]
  have hw : 0 < x / β + α ^ θ := add_pos_of_pos_of_nonneg (div_pos hx hβ) (Real.rpow_nonneg hα θ)
  have hden := ellDenom_pos hα hβ hθ hx.le
  positivity

/-- Quantile function $K_{\alpha,\beta,\theta}^{-1}(u)$ of $\mathrm{ELL}(\alpha, \beta, \theta)$.
-/
@[expose] noncomputable def ellQuantile (α β θ u : ℝ) : ℝ :=
  β * ((1 / (1 - u) + α - 1) ^ θ - α ^ θ)

/-- Definitional expansion of `ellQuantile`. -/
theorem ellQuantile_def (α β θ u : ℝ) :
    ellQuantile α β θ u = β * ((1 / (1 - u) + α - 1) ^ θ - α ^ θ) := rfl

/-- Pointwise evaluation of `ellQuantile`. -/
@[simp, grind =]
theorem ellQuantile_apply (α β θ u : ℝ) :
    ellQuantile α β θ u = β * ((1 / (1 - u) + α - 1) ^ θ - α ^ θ) := rfl

/-- On `(0, 1)`, the measure quantile `(ellMeasure α β θ).quantile u` equals `ellQuantile α β θ u`.
-/
theorem quantile_ellMeasure {α β θ u : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (ellMeasure α β θ).quantile u = ellQuantile α β θ u := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hgt1 : 1 < 1 / (1 - u) := one_lt_one_div h1u (by linarith [hu.1])
  have hbase_gt : α < 1 / (1 - u) + α - 1 := by linarith
  have hbase_nn : 0 ≤ 1 / (1 - u) + α - 1 := hα.trans hbase_gt.le
  have hrpow_gt : α ^ θ < (1 / (1 - u) + α - 1) ^ θ := Real.rpow_lt_rpow hα hbase_gt hθ
  set x : ℝ := ellQuantile α β θ u
  have hx_pos : 0 < x := mul_pos hβ (sub_pos.mpr hrpow_gt)
  have hx_div : x / β + α ^ θ = (1 / (1 - u) + α - 1) ^ θ := by
    simp only [x, ellQuantile_apply]
    field_simp
    ring
  have hcdf_x : cdf (ellMeasure α β θ) x = u := by
    rw [cdf_ellMeasure_of_nonneg hα hβ hθ hx_pos.le, hx_div, rpow_theta_inv_theta hbase_nn hθ]
    have hden_eq : 1 / (1 - u) + α - 1 + 1 - α = 1 / (1 - u) := by ring
    rw [hden_eq, one_div_one_div, sub_sub_cancel]
  have hstrict : StrictMonoOn (cdf (ellMeasure α β θ))
      {y : ℝ | 0 < cdf (ellMeasure α β θ) y ∧ cdf (ellMeasure α β θ) y < 1} := by
    intro y₁ hy₁ y₂ hy₂ hy
    have hy₁_pos : 0 < y₁ := by
      by_contra hle
      have h0 : 0 < cdf (ellMeasure α β θ) y₁ := hy₁.1
      rw [cdf_ellMeasure_of_nonpos hα hβ hθ (not_lt.mp hle)] at h0
      exact lt_irrefl 0 h0
    rw [cdf_ellMeasure_eq hα hβ hθ y₁, cdf_ellMeasure_eq hα hβ hθ y₂]
    exact strictMonoOn_ellCdf hα hβ hθ hy₁_pos.le (hy₁_pos.le.trans hy.le) hy
  have hx_mem : x ∈ {y : ℝ | 0 < cdf (ellMeasure α β θ) y ∧ cdf (ellMeasure α β θ) y < 1} := by
    rw [Set.mem_ofPred_eq, hcdf_x]
    exact hu
  calc (ellMeasure α β θ).quantile u
      = (ellMeasure α β θ).quantile (cdf (ellMeasure α β θ) x) := by rw [hcdf_x]
    _ = x := Measure.quantile_cdf (ellMeasure α β θ) hstrict hx_mem

/-- At `α = 0`, `ellMeasure 0 β θ` coincides with `TauCeti.Probability.logLogisticMeasure β θ⁻¹`.
-/
theorem ellMeasure_zero_eq_logLogisticMeasure {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) :
    ellMeasure 0 β θ = TauCeti.Probability.logLogisticMeasure β θ⁻¹ := by
  let _ := isProbabilityMeasure_ellMeasure le_rfl hβ hθ
  let _ := TauCeti.Probability.isProbabilityMeasure_logLogisticMeasure hβ (inv_pos.mpr hθ)
  apply Measure.eq_of_cdf
  ext x
  rw [TauCeti.Probability.cdf_logLogisticMeasure_eq hβ (inv_pos.mpr hθ) x]
  rcases le_or_gt x 0 with hx | hx
  · rw [cdf_ellMeasure_of_nonpos le_rfl hβ hθ hx, ite_eq_left hx]
  · rw [cdf_ellMeasure_of_nonneg le_rfl hβ hθ hx.le, ite_eq_right hx.not_ge,
      Real.zero_rpow hθ.ne', add_zero, sub_zero, one_div]
    have hpos : 0 < (x / β) ^ θ⁻¹ := Real.rpow_pos_of_pos (div_pos hx hβ) θ⁻¹
    rw [Real.rpow_neg (div_pos hx hβ).le, ← one_div]
    field_simp
    ring

/-- At `α = 1`, `ellMeasure 1 β θ` coincides with
`TauCeti.Probability.generalizedParetoMeasure (β * θ) θ`. -/
theorem ellMeasure_one_eq_generalizedPareto {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) :
    ellMeasure 1 β θ = TauCeti.Probability.generalizedParetoMeasure (β * θ) θ := by
  let _ := isProbabilityMeasure_ellMeasure zero_le_one hβ hθ
  let _ := TauCeti.Probability.isProbabilityMeasure_generalizedParetoMeasure (mul_pos hβ hθ) θ
  apply Measure.eq_of_cdf
  ext x
  rw [TauCeti.Probability.cdf_generalizedParetoMeasure_eq (mul_pos hβ hθ) θ x]
  rcases le_or_gt x 0 with hx | hx
  · rw [cdf_ellMeasure_of_nonpos zero_le_one hβ hθ hx, ite_eq_left hx]
  · have hw : 0 < 1 + θ * x / (β * θ) := by positivity
    rw [cdf_ellMeasure_of_nonneg zero_le_one hβ hθ hx.le, ite_eq_right hx.not_ge,
      ite_eq_right hθ.ne', ite_eq_left hw, Real.one_rpow, add_sub_cancel_right]
    have heq1 : x / β + 1 = 1 + θ * x / (β * θ) := by field_simp; ring
    rw [heq1, one_div, ← Real.rpow_neg hw.le]
    congr 2
    ring

/-- At `α = 1`, `ellMeasure 1 β θ` coincides with the threshold-shifted Pareto distribution
`(paretoMeasure β θ⁻¹).map (· - β)`. -/
theorem ellMeasure_one_eq_pareto {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) :
    ellMeasure 1 β θ = (paretoMeasure β θ⁻¹).map (· - β) := by
  rw [ellMeasure_one_eq_generalizedPareto hβ hθ,
    TauCeti.Probability.map_sub_paretoMeasure_eq_generalizedParetoMeasure hβ (inv_pos.mpr hθ)]
  have h1 : β / θ⁻¹ = β * θ := by field_simp
  have h2 : 1 / θ⁻¹ = θ := by field_simp
  rw [h1, h2]

/-- At `(α, β, θ) = (0, 1, 1)`, `ellMeasure 0 1 1` coincides with the standard log-logistic law
`stdLogLogisticMeasure`. -/
theorem ellMeasure_zero_one_one_eq_stdLogLogisticMeasure :
    ellMeasure 0 1 1 = stdLogLogisticMeasure := by
  rw [ellMeasure_zero_eq_logLogisticMeasure one_pos one_pos, inv_one, stdLogLogisticMeasure_def]

/-- On `[0, ∞)`, the odds function of `ellMeasure α β θ` equals
`(x / β + α ^ θ) ^ (1 / θ) - α` (and vanishes on `(-∞, 0]`). -/
theorem oddsFun_ellMeasure {α β θ x : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) (hx : 0 ≤ x) :
    oddsFun (ellMeasure α β θ) x = (x / β + α ^ θ) ^ (1 / θ) - α := by
  rw [oddsFun_eq_inv_survivalFun_sub_one (survivalFun_ellMeasure_pos hα hβ hθ x),
    survivalFun_ellMeasure_of_nonneg hα hβ hθ hx, one_div, inv_inv]
  ring

/-- At `α = 1`, `ellMeasure 1 β θ` has Pareto tail `survivalFun (ellMeasure 1 β θ) x =
(x / β + 1) ^ (-1 / θ)` on `[0, ∞)`. -/
theorem survivalFun_ellMeasure_one {β θ x : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hx : 0 ≤ x) :
    survivalFun (ellMeasure 1 β θ) x = (x / β + 1) ^ (-1 / θ) := by
  rw [survivalFun_ellMeasure_of_nonneg zero_le_one hβ hθ hx, Real.one_rpow, add_sub_cancel_right,
    one_div, ← Real.rpow_neg (by positivity)]
  ring_nf

end EllDistribution

/-! ### Aging classifications and usual stochastic orderings -/

section EllAgingAndStochOrder

private theorem hasDerivAt_ellHazardRate {α β θ x : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (hx : 0 < x) :
    HasDerivAt (ellHazardRate α β θ)
      (-((x / β + α ^ θ) ^ (1 / θ - 2) *
        (θ * (x / β + α ^ θ) ^ (1 / θ) + (1 - α) * (θ - 1))) /
        (β ^ 2 * θ ^ 2 * ((x / β + α ^ θ) ^ (1 / θ) + 1 - α) ^ 2)) x := by
  have hw_pos : 0 < x / β + α ^ θ :=
    add_pos_of_pos_of_nonneg (div_pos hx hβ) (Real.rpow_nonneg hα θ)
  have hden_pos : 0 < (x / β + α ^ θ) ^ (1 / θ) + 1 - α := ellDenom_pos hα hβ hθ hx.le
  have hw : HasDerivAt (fun t : ℝ ↦ t / β + α ^ θ) (1 / β) x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).mul_const β⁻¹).add_const (α ^ θ)
  have hnum :
      HasDerivAt (fun t : ℝ ↦ (t / β + α ^ θ) ^ (1 / θ - 1))
        ((1 / θ - 1) * (x / β + α ^ θ) ^ (1 / θ - 2) * (1 / β)) x := by
    have hexp : (1 / θ - 1 : ℝ) - 1 = 1 / θ - 2 := by ring
    exact (hw.rpow_const (Or.inl hw_pos.ne')).congr_deriv (by rw [hexp]; ring)
  have hrpow :
      HasDerivAt (fun t : ℝ ↦ (t / β + α ^ θ) ^ (1 / θ))
        ((1 / θ) * (x / β + α ^ θ) ^ (1 / θ - 1) * (1 / β)) x :=
    (hw.rpow_const (Or.inl hw_pos.ne')).congr_deriv (by ring)
  have hden :
      HasDerivAt (fun t : ℝ ↦ β * θ * ((t / β + α ^ θ) ^ (1 / θ) + 1 - α))
        (β * θ * ((1 / θ) * (x / β + α ^ θ) ^ (1 / θ - 1) * (1 / β))) x := by
    simpa [sub_eq_add_neg, add_assoc] using (hrpow.add_const (1 - α)).const_mul (β * θ)
  have hden_ne : β * θ * ((x / β + α ^ θ) ^ (1 / θ) + 1 - α) ≠ 0 := by positivity
  have hdiv := hnum.div hden hden_ne
  have hev : ellHazardRate α β θ =ᶠ[𝓝 x]
      fun t : ℝ ↦ (t / β + α ^ θ) ^ (1 / θ - 1) /
        (β * θ * ((t / β + α ^ θ) ^ (1 / θ) + 1 - α)) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    rw [ellHazardRate_of_nonneg (le_of_lt ht)]
  refine (hdiv.congr_of_eventuallyEq hev).congr_deriv ?_
  have hpow_eq : (x / β + α ^ θ) ^ (1 / θ - 1) * (x / β + α ^ θ) ^ (1 / θ - 1) =
      (x / β + α ^ θ) ^ (1 / θ) * (x / β + α ^ θ) ^ (1 / θ - 2) := by
    rw [← Real.rpow_add hw_pos, ← Real.rpow_add hw_pos]
    congr 1
    ring
  have h1 : ((1 / θ - 1) * (x / β + α ^ θ) ^ (1 / θ - 2) * (1 / β) *
      (β * θ * ((x / β + α ^ θ) ^ (1 / θ) + 1 - α)) -
      (x / β + α ^ θ) ^ (1 / θ - 1) *
        (β * θ * ((1 / θ) * (x / β + α ^ θ) ^ (1 / θ - 1) * (1 / β)))) =
      -((x / β + α ^ θ) ^ (1 / θ - 2) *
        (θ * (x / β + α ^ θ) ^ (1 / θ) + (1 - α) * (θ - 1))) := by
    calc ((1 / θ - 1) * (x / β + α ^ θ) ^ (1 / θ - 2) * (1 / β) *
          (β * θ * ((x / β + α ^ θ) ^ (1 / θ) + 1 - α)) -
          (x / β + α ^ θ) ^ (1 / θ - 1) *
            (β * θ * ((1 / θ) * (x / β + α ^ θ) ^ (1 / θ - 1) * (1 / β))))
        = (1 - θ) * (x / β + α ^ θ) ^ (1 / θ - 2) * ((x / β + α ^ θ) ^ (1 / θ) + 1 - α) -
            ((x / β + α ^ θ) ^ (1 / θ - 1) * (x / β + α ^ θ) ^ (1 / θ - 1)) := by
          field_simp
      _ = (1 - θ) * (x / β + α ^ θ) ^ (1 / θ - 2) * ((x / β + α ^ θ) ^ (1 / θ) + 1 - α) -
            (x / β + α ^ θ) ^ (1 / θ) * (x / β + α ^ θ) ^ (1 / θ - 2) := by
          rw [hpow_eq]
      _ = -((x / β + α ^ θ) ^ (1 / θ - 2) *
            (θ * (x / β + α ^ θ) ^ (1 / θ) + (1 - α) * (θ - 1))) := by
          ring
  rw [h1]
  field_simp

private theorem ellHazardRate_deriv_neg {α β θ x : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (hsum : 1 < α + θ) (hx : 0 < x) :
    ∃ d : ℝ, HasDerivAt (ellHazardRate α β θ) d x ∧ d < 0 := by
  refine ⟨_, hasDerivAt_ellHazardRate hα hβ hθ hx, ?_⟩
  have hw_pos : 0 < x / β + α ^ θ :=
    add_pos_of_pos_of_nonneg (div_pos hx hβ) (Real.rpow_nonneg hα θ)
  have hw_lt : α < (x / β + α ^ θ) ^ (1 / θ) := by
    have hlt := Real.rpow_lt_rpow (Real.rpow_nonneg hα θ)
      (lt_add_of_pos_left (α ^ θ) (div_pos hx hβ)) (one_div_pos.mpr hθ)
    rwa [rpow_theta_inv_theta hα hθ] at hlt
  have hlin : 0 < θ * (x / β + α ^ θ) ^ (1 / θ) + (1 - α) * (θ - 1) := by
    have h1 : θ * α < θ * (x / β + α ^ θ) ^ (1 / θ) := mul_lt_mul_of_pos_left hw_lt hθ
    linarith
  have hpow_pos : 0 < (x / β + α ^ θ) ^ (1 / θ - 2) := Real.rpow_pos_of_pos hw_pos _
  have hden_pos : 0 < β ^ 2 * θ ^ 2 * ((x / β + α ^ θ) ^ (1 / θ) + 1 - α) ^ 2 := by
    have hd := ellDenom_pos hα hβ hθ hx.le
    positivity
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hpow_pos hlin)) hden_pos

/-- Strict antitonicity of `ellHazardRate α β θ` on `(0, ∞)` whenever `1 < α + θ`. -/
theorem strictAntiOn_ellHazardRate_Ioi {α β θ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (hsum : 1 < α + θ) :
    StrictAntiOn (ellHazardRate α β θ) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ fun x hx ↦ ?_
  · exact fun x (hx : 0 < x) ↦
      (hasDerivAt_ellHazardRate hα hβ hθ hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi] at hx
    obtain ⟨d, hd, hd_neg⟩ := ellHazardRate_deriv_neg hα hβ hθ hsum hx
    rwa [hd.deriv]

/-- Strict antitonicity of `ellHazardRate α β θ` on `[0, ∞)` when `0 < α` and `1 < α + θ`. -/
theorem strictAntiOn_ellHazardRate_Ici {α β θ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ)
    (hsum : 1 < α + θ) :
    StrictAntiOn (ellHazardRate α β θ) (Set.Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) ?_ fun x hx ↦ ?_
  · have hnum : ContinuousOn (fun x : ℝ ↦ (x / β + α ^ θ) ^ (1 / θ - 1)) (Set.Ici 0) :=
      ((continuous_id.div_const β).add continuous_const).continuousOn.rpow_const
        fun x (hx : 0 ≤ x) ↦ Or.inl
          (add_pos_of_nonneg_of_pos (div_nonneg hx hβ.le) (Real.rpow_pos_of_pos hα θ)).ne'
    have hden_cont : Continuous fun x : ℝ ↦ (x / β + α ^ θ) ^ (1 / θ) + 1 - α :=
      (((continuous_id.div_const β).add continuous_const).rpow_const
        fun _ ↦ Or.inr (one_div_nonneg.mpr hθ.le)).add continuous_const |>.sub continuous_const
    have hden : ContinuousOn
        (fun x : ℝ ↦ β * θ * ((x / β + α ^ θ) ^ (1 / θ) + 1 - α)) (Set.Ici 0) :=
      continuousOn_const.mul hden_cont.continuousOn
    refine (hnum.div hden fun x (hx : 0 ≤ x) ↦ ?_).congr
      fun x (hx : 0 ≤ x) ↦ ellHazardRate_of_nonneg hx
    have hd := ellDenom_pos hα.le hβ hθ hx
    positivity
  · rw [interior_Ici] at hx
    obtain ⟨d, hd, hd_neg⟩ := ellHazardRate_deriv_neg hα.le hβ hθ hsum hx
    rwa [hd.deriv]

private theorem continuousOn_survivalFun_ellMeasure {α β θ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) (s : Set ℝ) :
    ContinuousOn (survivalFun (ellMeasure α β θ)) s :=
  (continuous_const.sub (continuous_cdf_ellMeasure hα hβ hθ)).continuousOn.congr
    fun t _ ↦ survivalFun_def _ t

/-- The enlarged log-logistic law $\mathrm{ELL}(\alpha, \beta, \theta)$ is DFR whenever
`1 < α + θ`. -/
theorem isDFR_ellMeasure {α β θ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) (hsum : 1 < α + θ) :
    IsDFR (ellMeasure α β θ) := by
  refine (isDFR_iff_antitoneOn_hazard
    (fun t _ ↦ survivalFun_ellMeasure_pos hα hβ hθ t)
    (continuousOn_survivalFun_ellMeasure hα hβ hθ (Set.Ici 0))
    (fun t ht ↦ hasDerivAt_cdf_ellMeasure hα hβ hθ ht)).mpr ?_
  have hcongr : Set.EqOn
      (fun t ↦ ellDensity α β θ t / survivalFun (ellMeasure α β θ) t)
      (ellHazardRate α β θ) (Set.Ioi 0) := fun t (ht : 0 < t) ↦ by
    dsimp only
    rw [← InformationTheory.hazardRate_def, ← ellHazardRate_eq_hazardRate hα hβ hθ ht]
  exact (strictAntiOn_ellHazardRate_Ioi hα hβ hθ hsum).antitoneOn.congr hcongr.symm

private theorem ell_oddsRate_eq {α β θ x : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (hx : 0 < x) :
    ellDensity α β θ x / survivalFun (ellMeasure α β θ) x ^ 2 =
      (β * θ)⁻¹ * (x / β + α ^ θ) ^ (1 / θ - 1) := by
  rw [ellDensity_of_pos hx, survivalFun_ellMeasure_of_nonneg hα hβ hθ hx.le]
  set D : ℝ := (x / β + α ^ θ) ^ (1 / θ) + 1 - α
  have hdx : D ≠ 0 := (ellDenom_pos hα hβ hθ hx.le).ne'
  field_simp

/-- The enlarged log-logistic law $\mathrm{ELL}(\alpha, \beta, \theta)$ is IOR whenever `θ ≤ 1`. -/
theorem isIOR_ellMeasure {α β θ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    IsIOR (ellMeasure α β θ) := by
  refine (isIOR_iff_monotoneOn_oddsRate
    (continuousOn_survivalFun_ellMeasure hα hβ hθ _)
    (fun t ht _ ↦ hasDerivAt_cdf_ellMeasure hα hβ hθ ht)).mpr ?_
  intro x hx y hy hxy
  dsimp only
  rw [ell_oddsRate_eq hα hβ hθ hx.1, ell_oddsRate_eq hα hβ hθ hy.1]
  have hwx : 0 ≤ x / β + α ^ θ := add_nonneg (div_nonneg hx.1.le hβ.le) (Real.rpow_nonneg hα θ)
  have hwxy : x / β + α ^ θ ≤ y / β + α ^ θ :=
    add_le_add_left (div_le_div_of_nonneg_right hxy hβ.le) (α ^ θ)
  have hexp : 0 ≤ 1 / θ - 1 := sub_nonneg.mpr (one_le_one_div hθ hθ1)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hwx hwxy hexp) (by positivity)

/-- The enlarged log-logistic law $\mathrm{ELL}(\alpha, \beta, \theta)$ is DOR whenever `1 ≤ θ`. -/
theorem isDOR_ellMeasure {α β θ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) (h1θ : 1 ≤ θ) :
    IsDOR (ellMeasure α β θ) := by
  refine (isDOR_iff_antitoneOn_oddsRate
    (continuousOn_survivalFun_ellMeasure hα hβ hθ _)
    (fun t ht _ ↦ hasDerivAt_cdf_ellMeasure hα hβ hθ ht)).mpr ?_
  intro x hx y hy hxy
  dsimp only
  rw [ell_oddsRate_eq hα hβ hθ hx.1, ell_oddsRate_eq hα hβ hθ hy.1]
  have hwx : 0 < x / β + α ^ θ :=
    add_pos_of_pos_of_nonneg (div_pos hx.1 hβ) (Real.rpow_nonneg hα θ)
  have hwxy : x / β + α ^ θ ≤ y / β + α ^ θ :=
    add_le_add_left (div_le_div_of_nonneg_right hxy hβ.le) (α ^ θ)
  have hexp : 1 / θ - 1 ≤ 0 := sub_nonpos.mpr (div_le_one_of_le₀ h1θ hθ.le)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hwx hwxy hexp) (by positivity)

private theorem stochOrderLe_ellMeasure_of_deriv_nonneg
    {α β θ α₁ β₁ θ₁ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) (hθ₁ : 0 < θ₁)
    (hderiv_le : ∀ x : ℝ, 0 < x →
      (1 / (β₁ * θ₁)) * (x / β₁ + α₁ ^ θ₁) ^ (1 / θ₁ - 1) ≤
        (1 / (β * θ)) * (x / β + α ^ θ) ^ (1 / θ - 1)) :
    StochOrderLe (ellMeasure α β θ) (ellMeasure α₁ β₁ θ₁) := by
  rw [stochOrderLe_iff]
  intro x
  rcases le_or_gt x 0 with hx | hx
  · rw [survivalFun_ellMeasure_of_nonpos hα hβ hθ hx,
      survivalFun_ellMeasure_of_nonpos hα₁ hβ₁ hθ₁ hx]
  · rw [survivalFun_ellMeasure_of_nonneg hα hβ hθ hx.le,
      survivalFun_ellMeasure_of_nonneg hα₁ hβ₁ hθ₁ hx.le]
    refine one_div_le_one_div_of_le (ellDenom_pos hα₁ hβ₁ hθ₁ hx.le) ?_
    let V : ℝ → ℝ := fun t ↦
      (t / β + α ^ θ) ^ (1 / θ) - (t / β₁ + α₁ ^ θ₁) ^ (1 / θ₁) + α₁ - α
    have hcont : ContinuousOn V (Set.Ici 0) := by
      have hc1 : Continuous fun t : ℝ ↦ (t / β + α ^ θ) ^ (1 / θ) :=
        ((continuous_id.div_const β).add continuous_const).rpow_const
          fun _ ↦ Or.inr (one_div_nonneg.mpr hθ.le)
      have hc2 : Continuous fun t : ℝ ↦ (t / β₁ + α₁ ^ θ₁) ^ (1 / θ₁) :=
        ((continuous_id.div_const β₁).add continuous_const).rpow_const
          fun _ ↦ Or.inr (one_div_nonneg.mpr hθ₁.le)
      exact (((hc1.sub hc2).add continuous_const).sub continuous_const).continuousOn
    have hhas : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
        HasDerivAt V ((1 / (β * θ)) * (t / β + α ^ θ) ^ (1 / θ - 1) -
          (1 / (β₁ * θ₁)) * (t / β₁ + α₁ ^ θ₁) ^ (1 / θ₁ - 1)) t := by
      intro t ht
      rw [interior_Ici] at ht
      change 0 < t at ht
      have hw : 0 < t / β + α ^ θ :=
        add_pos_of_pos_of_nonneg (div_pos ht hβ) (Real.rpow_nonneg hα θ)
      have hw₁ : 0 < t / β₁ + α₁ ^ θ₁ :=
        add_pos_of_pos_of_nonneg (div_pos ht hβ₁) (Real.rpow_nonneg hα₁ θ₁)
      have hd1 : HasDerivAt (fun s : ℝ ↦ (s / β + α ^ θ) ^ (1 / θ))
          ((1 / (β * θ)) * (t / β + α ^ θ) ^ (1 / θ - 1)) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ s / β + α ^ θ) (1 / β) t := by
          simpa [div_eq_mul_inv] using ((hasDerivAt_id t).mul_const β⁻¹).add_const (α ^ θ)
        exact (hlin.rpow_const (Or.inl hw.ne')).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun s : ℝ ↦ (s / β₁ + α₁ ^ θ₁) ^ (1 / θ₁))
          ((1 / (β₁ * θ₁)) * (t / β₁ + α₁ ^ θ₁) ^ (1 / θ₁ - 1)) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ s / β₁ + α₁ ^ θ₁) (1 / β₁) t := by
          simpa [div_eq_mul_inv] using ((hasDerivAt_id t).mul_const β₁⁻¹).add_const (α₁ ^ θ₁)
        exact (hlin.rpow_const (Or.inl hw₁.ne')).congr_deriv (by ring)
      simpa [V, sub_eq_add_neg, add_assoc] using ((hd1.sub hd2).add_const α₁).sub_const α
    have hmono : MonotoneOn V (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
        (fun t ht ↦ (hhas t ht).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [(hhas t ht).deriv]
          rw [interior_Ici] at ht
          exact sub_nonneg.mpr (hderiv_le t ht))
    have h0x := hmono le_rfl hx.le hx.le
    have hV0 : V 0 = 0 := by
      simp only [V, zero_div, zero_add, rpow_theta_inv_theta hα hθ,
        rpow_theta_inv_theta hα₁ hθ₁]
      ring
    linarith

private theorem bernoulli_affine_le_rpow {a b : ℝ} (θ : ℝ) {q x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hq : 1 ≤ q) (hx : 0 ≤ x) :
    a ^ (θ * q) + (q * a ^ (θ * q) / (b * a ^ θ)) * x ≤ (x / b + a ^ θ) ^ q := by
  have ha_pow : 0 < a ^ θ := Real.rpow_pos_of_pos ha θ
  have hbern := one_add_mul_le_rpow_of_nonneg (div_nonneg hx (mul_pos hb ha_pow).le) hq
  have hmul := mul_le_mul_of_nonneg_left hbern (Real.rpow_nonneg ha_pow.le q)
  have h1 : (a ^ θ) ^ q * (1 + q * (x / (b * a ^ θ))) =
      a ^ (θ * q) + (q * a ^ (θ * q) / (b * a ^ θ)) * x := by
    rw [← Real.rpow_mul ha.le]
    ring
  have h2 : (a ^ θ) ^ q * (1 + x / (b * a ^ θ)) ^ q = (x / b + a ^ θ) ^ q := by
    rw [← Real.mul_rpow ha_pow.le (by positivity)]
    congr 1
    field_simp
    ring
  linarith

private theorem st1_deriv_le {α β θ α₁ β₁ θ₁ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁)
    (hθ_lt : θ < θ₁) (hα_pos : θ < 1 → 0 < α)
    (hprod : α ^ (θ - 1) * β * θ < α₁ ^ (θ₁ - 1) * β₁ * θ₁)
    (hlin : 0 ≤ α₁ * (1 - θ) - α * (1 - θ₁)) (x : ℝ) (hx : 0 < x) :
    (1 / (β₁ * θ₁)) * (x / β₁ + α₁ ^ θ₁) ^ (1 / θ₁ - 1) ≤
      (1 / (β * θ)) * (x / β + α ^ θ) ^ (1 / θ - 1) := by
  have hθ₁ : 0 < θ₁ := hθ.trans hθ_lt
  by_cases hθ₁_eq1 : θ₁ = 1
  · subst hθ₁_eq1
    have ha0 : 0 < α := hα_pos hθ_lt
    simp only [sub_self, Real.rpow_zero, one_mul, mul_one] at hprod
    have hexp : 0 < 1 / θ - 1 := sub_pos.mpr (one_lt_one_div hθ hθ_lt)
    have hrpow : α ^ (1 - θ) ≤ (x / β + α ^ θ) ^ (1 / θ - 1) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg ha0.le θ)
        (le_add_of_nonneg_left (div_pos hx hβ).le : α ^ θ ≤ x / β + α ^ θ) hexp.le
      rwa [← Real.rpow_mul ha0.le, show θ * (1 / θ - 1) = 1 - θ by field_simp] at h1
    have hinv : 1 / β₁ ≤ (1 / (β * θ)) * α ^ (1 - θ) := by
      rw [div_le_iff₀ hβ₁]
      have h1 : α ^ (1 - θ) = (α ^ (θ - 1))⁻¹ := by rw [← Real.rpow_neg ha0.le]; ring_nf
      rw [h1]
      have hpos_p : 0 < α ^ (θ - 1) := Real.rpow_pos_of_pos ha0 _
      calc (1 : ℝ) = (α ^ (θ - 1) * β * θ) * ((β * θ)⁻¹ * (α ^ (θ - 1))⁻¹) := by field_simp
        _ ≤ β₁ * ((β * θ)⁻¹ * (α ^ (θ - 1))⁻¹) :=
            mul_le_mul_of_nonneg_right hprod.le (by positivity)
        _ = 1 / (β * θ) * (α ^ (θ - 1))⁻¹ * β₁ := by rw [one_div]; ring
    calc (1 / (β₁ * 1)) * (x / β₁ + α₁ ^ (1 : ℝ)) ^ (1 / (1 : ℝ) - 1)
        = 1 / β₁ := by rw [mul_one, div_one, sub_self, Real.rpow_zero, mul_one]
      _ ≤ (1 / (β * θ)) * α ^ (1 - θ) := hinv
      _ ≤ (1 / (β * θ)) * (x / β + α ^ θ) ^ (1 / θ - 1) := by gcongr
  · have hprod_pos : 0 < α₁ ^ (θ₁ - 1) * β₁ * θ₁ :=
      lt_of_le_of_lt (by positivity) hprod
    have hα₁_pos : 0 < α₁ := by
      by_contra hle
      have h0 : α₁ = 0 := le_antisymm (not_lt.mp hle) hα₁
      rw [h0, Real.zero_rpow (sub_ne_zero.mpr hθ₁_eq1), zero_mul, zero_mul] at hprod_pos
      exact lt_irrefl 0 hprod_pos
    rcases le_or_gt θ 1 with hθ1 | h1θ
    · rcases lt_or_ge 1 θ₁ with h1θ₁ | hθ₁1
      · have hexp₁ : 1 / θ₁ - 1 ≤ 0 := sub_nonpos.mpr (div_le_one_of_le₀ h1θ₁.le hθ₁.le)
        have hle₁ : (x / β₁ + α₁ ^ θ₁) ^ (1 / θ₁ - 1) ≤ α₁ ^ (1 - θ₁) := by
          have h1 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hα₁_pos θ₁)
            (le_add_of_nonneg_left (div_pos hx hβ₁).le : α₁ ^ θ₁ ≤ x / β₁ + α₁ ^ θ₁) hexp₁
          rwa [← Real.rpow_mul hα₁_pos.le, show θ₁ * (1 / θ₁ - 1) = 1 - θ₁ by field_simp] at h1
        rcases hθ1.eq_or_lt with rfl | hθ_lt1
        · simp only [sub_self, Real.rpow_zero, one_mul, div_one, mul_one] at hprod ⊢
          have h1 : α₁ ^ (1 - θ₁) = (α₁ ^ (θ₁ - 1))⁻¹ := by
            rw [← Real.rpow_neg hα₁_pos.le]; ring_nf
          have hpos_p : 0 < α₁ ^ (θ₁ - 1) := Real.rpow_pos_of_pos hα₁_pos _
          calc (1 / (β₁ * θ₁)) * (x / β₁ + α₁ ^ θ₁) ^ (1 / θ₁ - 1)
              ≤ (1 / (β₁ * θ₁)) * α₁ ^ (1 - θ₁) := by gcongr
            _ = 1 / (α₁ ^ (θ₁ - 1) * β₁ * θ₁) := by rw [h1]; field_simp
            _ ≤ 1 / β := one_div_le_one_div_of_le hβ hprod.le
        · have ha0 : 0 < α := hα_pos hθ_lt1
          have hexp : 0 ≤ 1 / θ - 1 := sub_nonneg.mpr (one_le_one_div hθ hθ_lt1.le)
          have hle : α ^ (1 - θ) ≤ (x / β + α ^ θ) ^ (1 / θ - 1) := by
            have h1 := Real.rpow_le_rpow (Real.rpow_nonneg ha0.le θ)
              (le_add_of_nonneg_left (div_pos hx hβ).le : α ^ θ ≤ x / β + α ^ θ) hexp
            rwa [← Real.rpow_mul ha0.le, show θ * (1 / θ - 1) = 1 - θ by field_simp] at h1
          have h1 : α₁ ^ (1 - θ₁) = (α₁ ^ (θ₁ - 1))⁻¹ := by
            rw [← Real.rpow_neg hα₁_pos.le]; ring_nf
          have h2 : α ^ (1 - θ) = (α ^ (θ - 1))⁻¹ := by
            rw [← Real.rpow_neg ha0.le]; ring_nf
          have hpos_p : 0 < α ^ (θ - 1) := Real.rpow_pos_of_pos ha0 _
          have hpos_p₁ : 0 < α₁ ^ (θ₁ - 1) := Real.rpow_pos_of_pos hα₁_pos _
          calc (1 / (β₁ * θ₁)) * (x / β₁ + α₁ ^ θ₁) ^ (1 / θ₁ - 1)
              ≤ (1 / (β₁ * θ₁)) * α₁ ^ (1 - θ₁) := by gcongr
            _ = 1 / (α₁ ^ (θ₁ - 1) * β₁ * θ₁) := by rw [h1]; field_simp
            _ ≤ 1 / (α ^ (θ - 1) * β * θ) :=
                one_div_le_one_div_of_le (by positivity) hprod.le
            _ = (1 / (β * θ)) * α ^ (1 - θ) := by rw [h2]; field_simp
            _ ≤ (1 / (β * θ)) * (x / β + α ^ θ) ^ (1 / θ - 1) := by gcongr
      · have hθ₁_lt1 : θ₁ < 1 := lt_of_le_of_ne hθ₁1 hθ₁_eq1
        have ha0 : 0 < α := hα_pos (hθ_lt.trans hθ₁_lt1)
        -- Case: `θ < θ₁ < 1`
        set q : ℝ := (θ₁ * (1 - θ)) / (θ * (1 - θ₁))
        have hq_gt : 1 < q := by
          rw [one_lt_div (mul_pos hθ (sub_pos.mpr hθ₁_lt1))]
          nlinarith
        have hbern := bernoulli_affine_le_rpow θ ha0 hβ hq_gt.le hx.le
        have hθq : θ * q = θ₁ * (1 - θ) / (1 - θ₁) := by simp only [q]; field_simp
        rw [hθq] at hbern
        set C : ℝ := ((β * θ) / (β₁ * θ₁)) ^ (θ₁ / (1 - θ₁))
        have hC_pos : 0 < C := by positivity
        have hconst_le : C * α₁ ^ θ₁ ≤ α ^ (θ₁ * (1 - θ) / (1 - θ₁)) := by
          have hexp_pos : 0 < (1 - θ₁) / θ₁ := div_pos (sub_pos.mpr hθ₁_lt1) hθ₁
          rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) hexp_pos,
            Real.mul_rpow hC_pos.le (Real.rpow_nonneg hα₁_pos.le θ₁)]
          dsimp only [C]
          rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul hα₁_pos.le, ← Real.rpow_mul ha0.le]
          have he1 : (θ₁ / (1 - θ₁)) * ((1 - θ₁) / θ₁) = 1 := by field_simp
          have he2 : θ₁ * ((1 - θ₁) / θ₁) = 1 - θ₁ := by field_simp
          have he3 : (θ₁ * (1 - θ) / (1 - θ₁)) * ((1 - θ₁) / θ₁) = 1 - θ := by field_simp
          rw [he1, he2, he3, Real.rpow_one]
          have h1 : α₁ ^ (1 - θ₁) = (α₁ ^ (θ₁ - 1))⁻¹ := by
            rw [← Real.rpow_neg hα₁_pos.le]; ring_nf
          have h2 : α ^ (1 - θ) = (α ^ (θ - 1))⁻¹ := by
            rw [← Real.rpow_neg ha0.le]; ring_nf
          have hα₁_p : 0 < α₁ ^ (θ₁ - 1) := Real.rpow_pos_of_pos hα₁_pos _
          have hα_p : 0 < α ^ (θ - 1) := Real.rpow_pos_of_pos ha0 _
          rw [h1, h2,
            show (β * θ) / (β₁ * θ₁) * (α₁ ^ (θ₁ - 1))⁻¹ =
              (β * θ) / (α₁ ^ (θ₁ - 1) * β₁ * θ₁) by field_simp,
            ← one_div, div_le_div_iff₀ (by positivity) hα_p]
          linarith
        have hslope_le : C / β₁ ≤ q * α ^ (θ₁ * (1 - θ) / (1 - θ₁)) / (β * α ^ θ) := by
          have hexp_pos : 0 < 1 - θ₁ := sub_pos.mpr hθ₁_lt1
          have hrhs_eq : q * α ^ (θ₁ * (1 - θ) / (1 - θ₁)) / (β * α ^ θ) =
              α ^ ((θ₁ - θ) / (1 - θ₁)) * ((1 - θ) / (1 - θ₁)) * (θ₁ / (β * θ)) := by
            have hdiv : α ^ (θ₁ * (1 - θ) / (1 - θ₁)) / α ^ θ = α ^ ((θ₁ - θ) / (1 - θ₁)) := by
              rw [← Real.rpow_sub ha0]
              congr 1
              field_simp
              ring
            calc q * α ^ (θ₁ * (1 - θ) / (1 - θ₁)) / (β * α ^ θ)
                = (α ^ (θ₁ * (1 - θ) / (1 - θ₁)) / α ^ θ) * (q / β) := by ring
              _ = α ^ ((θ₁ - θ) / (1 - θ₁)) * ((1 - θ) / (1 - θ₁)) * (θ₁ / (β * θ)) := by
                  rw [hdiv]; simp only [q]; field_simp
          rw [hrhs_eq]
          have hC_eq : C / β₁ = (θ₁ / (β * θ)) * ((β * θ) / (β₁ * θ₁)) ^ (1 / (1 - θ₁)) := by
            have hpow : ((β * θ) / (β₁ * θ₁)) ^ (θ₁ / (1 - θ₁)) =
                ((β * θ) / (β₁ * θ₁)) ^ (1 / (1 - θ₁)) * ((β * θ) / (β₁ * θ₁)) ^ (-1 : ℝ) := by
              rw [← Real.rpow_add (by positivity)]
              congr 1
              field_simp
              ring
            simp only [C]
            rw [hpow, Real.rpow_neg_one]
            field_simp
          rw [hC_eq, mul_comm (θ₁ / (β * θ))]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) hexp_pos,
            ← Real.rpow_mul (by positivity), one_div_mul_cancel hexp_pos.ne', Real.rpow_one,
            Real.mul_rpow (Real.rpow_nonneg ha0.le _) (by positivity), ← Real.rpow_mul ha0.le,
            div_mul_cancel₀ _ hexp_pos.ne']
          have hratio : (α / α₁) ^ (1 - θ₁) ≤ ((1 - θ) / (1 - θ₁)) ^ (1 - θ₁) := by
            refine Real.rpow_le_rpow (by positivity) ?_ hexp_pos.le
            rw [div_le_div_iff₀ hα₁_pos hexp_pos]
            linarith
          have h1 : α₁ ^ (θ₁ - 1) = (α₁ ^ (1 - θ₁))⁻¹ := by
            rw [← Real.rpow_neg hα₁_pos.le]; ring_nf
          have h2 : α ^ (θ - 1) = (α ^ (1 - θ))⁻¹ := by
            rw [← Real.rpow_neg ha0.le]; ring_nf
          have hprod' : (β * θ) / (β₁ * θ₁) < α₁ ^ (θ₁ - 1) / α ^ (θ - 1) := by
            rw [div_lt_div_iff₀ (mul_pos hβ₁ hθ₁) (Real.rpow_pos_of_pos ha0 _)]
            linarith
          calc (β * θ) / (β₁ * θ₁) ≤ α₁ ^ (θ₁ - 1) / α ^ (θ - 1) := hprod'.le
            _ = α ^ (1 - θ) / α₁ ^ (1 - θ₁) := by rw [h1, h2]; field_simp
            _ = α ^ (θ₁ - θ) * (α / α₁) ^ (1 - θ₁) := by
                rw [Real.div_rpow ha0.le hα₁_pos.le,
                  show (1 - θ : ℝ) = (θ₁ - θ) + (1 - θ₁) by ring, Real.rpow_add ha0]
                ring
            _ ≤ α ^ (θ₁ - θ) * ((1 - θ) / (1 - θ₁)) ^ (1 - θ₁) := by gcongr
        have hlin_q : C * (x / β₁ + α₁ ^ θ₁) ≤ (x / β + α ^ θ) ^ q := by
          have hcomb : C * α₁ ^ θ₁ + (C / β₁) * x ≤
              α ^ (θ₁ * (1 - θ) / (1 - θ₁)) +
                (q * α ^ (θ₁ * (1 - θ) / (1 - θ₁)) / (β * α ^ θ)) * x :=
            add_le_add hconst_le (mul_le_mul_of_nonneg_right hslope_le hx.le)
          calc C * (x / β₁ + α₁ ^ θ₁) = C * α₁ ^ θ₁ + (C / β₁) * x := by ring
            _ ≤ α ^ (θ₁ * (1 - θ) / (1 - θ₁)) +
                  (q * α ^ (θ₁ * (1 - θ) / (1 - θ₁)) / (β * α ^ θ)) * x := hcomb
            _ ≤ (x / β + α ^ θ) ^ q := hbern
        have hexp₁ : 0 < 1 / θ₁ - 1 := sub_pos.mpr (one_lt_one_div hθ₁ hθ₁_lt1)
        have hrpow := Real.rpow_le_rpow (by positivity) hlin_q hexp₁.le
        rw [Real.mul_rpow hC_pos.le (by positivity)] at hrpow
        dsimp only [C] at hrpow
        rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)] at hrpow
        have heC : (θ₁ / (1 - θ₁)) * (1 / θ₁ - 1) = 1 := by field_simp
        have heq : q * (1 / θ₁ - 1) = 1 / θ - 1 := by simp only [q]; field_simp
        rw [heC, Real.rpow_one, heq] at hrpow
        calc (1 / (β₁ * θ₁)) * (x / β₁ + α₁ ^ θ₁) ^ (1 / θ₁ - 1)
            = (1 / (β * θ)) * (((β * θ) / (β₁ * θ₁)) * (x / β₁ + α₁ ^ θ₁) ^ (1 / θ₁ - 1)) := by
                field_simp
          _ ≤ (1 / (β * θ)) * (x / β + α ^ θ) ^ (1 / θ - 1) := by gcongr
    · -- Case: `1 < θ < θ₁`
      have ha0 : 0 < α := by nlinarith
      set q : ℝ := (θ * (θ₁ - 1)) / (θ₁ * (θ - 1))
      have hq_gt : 1 < q := by
        rw [one_lt_div (mul_pos hθ₁ (sub_pos.mpr h1θ))]
        nlinarith
      have hbern := bernoulli_affine_le_rpow θ₁ hα₁_pos hβ₁ hq_gt.le hx.le
      have hθq : θ₁ * q = θ * (θ₁ - 1) / (θ - 1) := by simp only [q]; field_simp
      rw [hθq] at hbern
      set C : ℝ := ((β * θ) / (β₁ * θ₁)) ^ (θ / (θ - 1))
      have hC_pos : 0 < C := by positivity
      have hconst_le : C * α ^ θ ≤ α₁ ^ (θ * (θ₁ - 1) / (θ - 1)) := by
        have hexp_pos : 0 < (θ - 1) / θ := div_pos (sub_pos.mpr h1θ) hθ
        rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) hexp_pos,
          Real.mul_rpow hC_pos.le (Real.rpow_nonneg ha0.le θ)]
        dsimp only [C]
        rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul ha0.le, ← Real.rpow_mul hα₁_pos.le]
        have he1 : (θ / (θ - 1)) * ((θ - 1) / θ) = 1 := by field_simp
        have he2 : θ * ((θ - 1) / θ) = θ - 1 := by field_simp
        have he3 : (θ * (θ₁ - 1) / (θ - 1)) * ((θ - 1) / θ) = θ₁ - 1 := by field_simp
        rw [he1, he2, he3, Real.rpow_one, div_mul_eq_mul_div, div_le_iff₀ (mul_pos hβ₁ hθ₁)]
        linarith
      have hslope_le : C / β ≤ q * α₁ ^ (θ * (θ₁ - 1) / (θ - 1)) / (β₁ * α₁ ^ θ₁) := by
        have hexp_pos : 0 < θ - 1 := sub_pos.mpr h1θ
        have hrhs_eq : q * α₁ ^ (θ * (θ₁ - 1) / (θ - 1)) / (β₁ * α₁ ^ θ₁) =
            α₁ ^ ((θ₁ - θ) / (θ - 1)) * ((θ₁ - 1) / (θ - 1)) * (θ / (β₁ * θ₁)) := by
          have hdiv : α₁ ^ (θ * (θ₁ - 1) / (θ - 1)) / α₁ ^ θ₁ = α₁ ^ ((θ₁ - θ) / (θ - 1)) := by
            rw [← Real.rpow_sub hα₁_pos]
            congr 1
            field_simp
            ring
          calc q * α₁ ^ (θ * (θ₁ - 1) / (θ - 1)) / (β₁ * α₁ ^ θ₁)
              = (α₁ ^ (θ * (θ₁ - 1) / (θ - 1)) / α₁ ^ θ₁) * (q / β₁) := by ring
            _ = α₁ ^ ((θ₁ - θ) / (θ - 1)) * ((θ₁ - 1) / (θ - 1)) * (θ / (β₁ * θ₁)) := by
                rw [hdiv]; simp only [q]; field_simp
        rw [hrhs_eq]
        have hC_eq : C / β = (θ / (β₁ * θ₁)) * ((β * θ) / (β₁ * θ₁)) ^ (1 / (θ - 1)) := by
          have hpow : ((β * θ) / (β₁ * θ₁)) ^ (θ / (θ - 1)) =
              ((β * θ) / (β₁ * θ₁)) ^ (1 / (θ - 1)) * ((β * θ) / (β₁ * θ₁)) ^ (1 : ℝ) := by
            rw [← Real.rpow_add (by positivity)]
            congr 1
            field_simp
            ring
          simp only [C]
          rw [hpow, Real.rpow_one]
          field_simp
        rw [hC_eq, mul_comm (θ / (β₁ * θ₁))]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hbase_nn : 0 ≤ (β * θ) / (β₁ * θ₁) :=
          div_nonneg (mul_pos hβ hθ).le (mul_pos hβ₁ hθ₁).le
        have hq1_nn : 0 ≤ (θ₁ - 1) / (θ - 1) :=
          div_nonneg (sub_pos.mpr (h1θ.trans hθ_lt)).le hexp_pos.le
        have hrhs_nn : 0 ≤ α₁ ^ ((θ₁ - θ) / (θ - 1)) * ((θ₁ - 1) / (θ - 1)) :=
          mul_nonneg (Real.rpow_nonneg hα₁_pos.le _) hq1_nn
        rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg hbase_nn _) hrhs_nn hexp_pos,
          ← Real.rpow_mul hbase_nn, one_div_mul_cancel hexp_pos.ne', Real.rpow_one,
          Real.mul_rpow (Real.rpow_nonneg hα₁_pos.le _) hq1_nn,
          ← Real.rpow_mul hα₁_pos.le, div_mul_cancel₀ _ hexp_pos.ne']
        have hratio : (α₁ / α) ^ (θ - 1) ≤ ((θ₁ - 1) / (θ - 1)) ^ (θ - 1) := by
          refine Real.rpow_le_rpow (by positivity) ?_ hexp_pos.le
          rw [div_le_div_iff₀ ha0 hexp_pos]
          linarith
        have hprod' : (β * θ) / (β₁ * θ₁) < α₁ ^ (θ₁ - 1) / α ^ (θ - 1) := by
          rw [div_lt_div_iff₀ (mul_pos hβ₁ hθ₁) (Real.rpow_pos_of_pos ha0 _)]
          linarith
        calc (β * θ) / (β₁ * θ₁) ≤ α₁ ^ (θ₁ - 1) / α ^ (θ - 1) := hprod'.le
          _ = α₁ ^ (θ₁ - θ) * (α₁ / α) ^ (θ - 1) := by
              rw [Real.div_rpow hα₁_pos.le ha0.le,
                show (θ₁ - 1 : ℝ) = (θ₁ - θ) + (θ - 1) by ring, Real.rpow_add hα₁_pos]
              ring
          _ ≤ α₁ ^ (θ₁ - θ) * ((θ₁ - 1) / (θ - 1)) ^ (θ - 1) := by gcongr
      have hlin_q : C * (x / β + α ^ θ) ≤ (x / β₁ + α₁ ^ θ₁) ^ q := by
        have hcomb : C * α ^ θ + (C / β) * x ≤
            α₁ ^ (θ * (θ₁ - 1) / (θ - 1)) +
              (q * α₁ ^ (θ * (θ₁ - 1) / (θ - 1)) / (β₁ * α₁ ^ θ₁)) * x :=
          add_le_add hconst_le (mul_le_mul_of_nonneg_right hslope_le hx.le)
        calc C * (x / β + α ^ θ) = C * α ^ θ + (C / β) * x := by ring
          _ ≤ α₁ ^ (θ * (θ₁ - 1) / (θ - 1)) +
                (q * α₁ ^ (θ * (θ₁ - 1) / (θ - 1)) / (β₁ * α₁ ^ θ₁)) * x := hcomb
          _ ≤ (x / β₁ + α₁ ^ θ₁) ^ q := hbern
      have hexp_pos : 0 < (θ - 1) / θ := div_pos (sub_pos.mpr h1θ) hθ
      have hrpow := Real.rpow_le_rpow (by positivity) hlin_q hexp_pos.le
      rw [Real.mul_rpow hC_pos.le (by positivity)] at hrpow
      dsimp only [C] at hrpow
      rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)] at hrpow
      have heC : (θ / (θ - 1)) * ((θ - 1) / θ) = 1 := by field_simp
      have heq : q * ((θ - 1) / θ) = (θ₁ - 1) / θ₁ := by simp only [q]; field_simp
      rw [heC, Real.rpow_one, heq] at hrpow
      have hinv_le := one_div_le_one_div_of_le (by positivity) hrpow
      have hpow_neg : ∀ u θ₀ : ℝ, 0 < u → θ₀ ≠ 0 →
          (u ^ ((θ₀ - 1) / θ₀))⁻¹ = u ^ (1 / θ₀ - 1) := by
        intro u θ₀ hu h0
        rw [← Real.rpow_neg hu.le]
        congr 1
        field_simp
        ring
      have hw : 0 < x / β + α ^ θ := by positivity
      have hw₁ : 0 < x / β₁ + α₁ ^ θ₁ := by positivity
      rw [one_div, one_div, mul_inv, hpow_neg _ θ hw hθ.ne',
        hpow_neg _ θ₁ hw₁ hθ₁.ne'] at hinv_le
      calc (1 / (β₁ * θ₁)) * (x / β₁ + α₁ ^ θ₁) ^ (1 / θ₁ - 1)
          = (1 / (β * θ)) * (((β * θ) / (β₁ * θ₁)) * (x / β₁ + α₁ ^ θ₁) ^ (1 / θ₁ - 1)) := by
              field_simp
        _ ≤ (1 / (β * θ)) * (x / β + α ^ θ) ^ (1 / θ - 1) := by
            have hle' : (x / β₁ + α₁ ^ θ₁) ^ (1 / θ₁ - 1) ≤
                ((β * θ) / (β₁ * θ₁))⁻¹ * (x / β + α ^ θ) ^ (1 / θ - 1) := by
              simpa [one_div] using hinv_le
            have hle'' := mul_le_mul_of_nonneg_left hle'
              (div_pos (mul_pos hβ hθ) (mul_pos hβ₁ hθ₁)).le
            rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hle''
            exact mul_le_mul_of_nonneg_left hle'' (by positivity)

/-- Usual stochastic ordering $\mathrm{ELL}(\alpha, \beta, \theta) \le_{st}
\mathrm{ELL}(\alpha_1, \beta_1, \theta_1)$ under condition `(ST1)`. -/
theorem stochOrderLe_ellMeasure_of_st1 {α β θ α₁ β₁ θ₁ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) (hθ₁ : 0 < θ₁)
    (hθ_lt : θ < θ₁) (hα_pos : θ < 1 → 0 < α)
    (hprod : α ^ (θ - 1) * β * θ < α₁ ^ (θ₁ - 1) * β₁ * θ₁)
    (hlin : 0 ≤ α₁ * (1 - θ) - α * (1 - θ₁)) :
    StochOrderLe (ellMeasure α β θ) (ellMeasure α₁ β₁ θ₁) :=
  stochOrderLe_ellMeasure_of_deriv_nonneg hα hβ hθ hα₁ hβ₁ hθ₁
    (st1_deriv_le hα hβ hθ hα₁ hβ₁ hθ_lt hα_pos hprod hlin)

/-- Usual stochastic ordering $\mathrm{ELL}(\alpha, \beta, \theta) \le_{st}
\mathrm{ELL}(\alpha_1, \beta_1, \theta_1)$ under condition `(ST2)`. -/
theorem stochOrderLe_ellMeasure_of_st2 {α β θ α₁ β₁ θ₁ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁)
    (hθ_eq : θ = θ₁) (hβ_lt : β < β₁) (hα_pos : θ < 1 → 0 < α)
    (hprod : α ^ (θ - 1) * β < α₁ ^ (θ₁ - 1) * β₁)
    (hdiff : 0 < (1 - θ) * (α₁ ^ θ * β₁ - α ^ θ * β)) :
    StochOrderLe (ellMeasure α β θ) (ellMeasure α₁ β₁ θ₁) := by
  subst hθ_eq
  refine stochOrderLe_ellMeasure_of_deriv_nonneg hα hβ hθ hα₁ hβ₁ hθ fun x hx ↦ ?_
  rcases lt_trichotomy θ 1 with hθ_lt | rfl | h1θ
  · have ha0 : 0 < α := hα_pos hθ_lt
    have ha₁0 : 0 < α₁ := by
      have hpos_diff : 0 < α₁ ^ θ * β₁ - α ^ θ * β :=
        pos_of_mul_pos_right hdiff (sub_pos.mpr hθ_lt).le
      by_contra hle
      have h0 : α₁ = 0 := le_antisymm (not_lt.mp hle) hα₁
      rw [h0, Real.zero_rpow hθ.ne', zero_mul] at hpos_diff
      linarith [mul_pos (Real.rpow_pos_of_pos ha0 θ) hβ]
    have hexp_pos : 0 < θ / (1 - θ) := div_pos hθ (sub_pos.mpr hθ_lt)
    rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) hexp_pos,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg (by positivity) _),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    have heq : (1 / θ - 1) * (θ / (1 - θ)) = 1 := by field_simp
    rw [heq, Real.rpow_one, Real.rpow_one]
    have hb_lt : β ^ (1 / (1 - θ)) < β₁ ^ (1 / (1 - θ)) :=
      Real.rpow_lt_rpow hβ.le hβ_lt (one_div_pos.mpr (sub_pos.mpr hθ_lt))
    have hsplit : ∀ b : ℝ, 0 < b →
        (1 / (b * θ)) ^ (θ / (1 - θ)) = (1 / θ) ^ (θ / (1 - θ)) * (1 / b) ^ (θ / (1 - θ)) :=
      fun b hb ↦ by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        field_simp
    rw [hsplit β₁ hβ₁, hsplit β hβ]
    have hcoeff : β₁ ^ (-(θ / (1 - θ))) * (1 / β₁) < β ^ (-(θ / (1 - θ))) * (1 / β) := by
      have h1 : ∀ b : ℝ, 0 < b → b ^ (-(θ / (1 - θ))) * (1 / b) = 1 / b ^ (1 / (1 - θ)) :=
        fun b hb ↦ by
          rw [one_div, ← Real.rpow_neg_one b, ← Real.rpow_add hb, one_div, ← Real.rpow_neg hb.le]
          congr 1
          field_simp
          ring
      rw [h1 β₁ hβ₁, h1 β hβ]
      exact one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos hβ _) hb_lt
    have hconst : β₁ ^ (-(θ / (1 - θ))) * α₁ ^ θ ≤ β ^ (-(θ / (1 - θ))) * α ^ θ := by
      have hexp2 : 0 < (1 - θ) / θ := div_pos (sub_pos.mpr hθ_lt) hθ
      rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) hexp2,
        Real.mul_rpow (by positivity) (Real.rpow_nonneg ha₁0.le θ),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg ha0.le θ),
        ← Real.rpow_mul hβ₁.le, ← Real.rpow_mul hβ.le,
        ← Real.rpow_mul ha₁0.le, ← Real.rpow_mul ha0.le]
      have he1 : -(θ / (1 - θ)) * ((1 - θ) / θ) = -1 := by field_simp
      have he2 : θ * ((1 - θ) / θ) = 1 - θ := by field_simp
      rw [he1, he2, Real.rpow_neg_one, Real.rpow_neg_one]
      have h1 : α₁ ^ (1 - θ) = (α₁ ^ (θ - 1))⁻¹ := by rw [← Real.rpow_neg ha₁0.le]; ring_nf
      have h2 : α ^ (1 - θ) = (α ^ (θ - 1))⁻¹ := by rw [← Real.rpow_neg ha0.le]; ring_nf
      rw [h1, h2, ← mul_inv, ← mul_inv, inv_le_inv₀
        (mul_pos hβ₁ (Real.rpow_pos_of_pos ha₁0 _)) (mul_pos hβ (Real.rpow_pos_of_pos ha0 _))]
      linarith
    have hsum_le : β₁ ^ (-(θ / (1 - θ))) * (x / β₁ + α₁ ^ θ) ≤
        β ^ (-(θ / (1 - θ))) * (x / β + α ^ θ) := by
      calc β₁ ^ (-(θ / (1 - θ))) * (x / β₁ + α₁ ^ θ)
          = β₁ ^ (-(θ / (1 - θ))) * α₁ ^ θ +
              (β₁ ^ (-(θ / (1 - θ))) * (1 / β₁)) * x := by ring
        _ ≤ β ^ (-(θ / (1 - θ))) * α ^ θ +
              (β ^ (-(θ / (1 - θ))) * (1 / β)) * x :=
            add_le_add hconst (mul_le_mul_of_nonneg_right hcoeff.le hx.le)
        _ = β ^ (-(θ / (1 - θ))) * (x / β + α ^ θ) := by ring
    have hrew : ∀ b : ℝ, 0 < b → (1 / b) ^ (θ / (1 - θ)) = b ^ (-(θ / (1 - θ))) :=
      fun b hb ↦ by rw [one_div, Real.inv_rpow hb.le, ← Real.rpow_neg hb.le]
    rw [hrew β₁ hβ₁, hrew β hβ]
    calc (1 / θ) ^ (θ / (1 - θ)) * β₁ ^ (-(θ / (1 - θ))) * (x / β₁ + α₁ ^ θ)
        = (1 / θ) ^ (θ / (1 - θ)) * (β₁ ^ (-(θ / (1 - θ))) * (x / β₁ + α₁ ^ θ)) := by ring
      _ ≤ (1 / θ) ^ (θ / (1 - θ)) * (β ^ (-(θ / (1 - θ))) * (x / β + α ^ θ)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (1 / θ) ^ (θ / (1 - θ)) * β ^ (-(θ / (1 - θ))) * (x / β + α ^ θ) := by ring
  · simp at hdiff
  · have hneg_diff : α₁ ^ θ * β₁ < α ^ θ * β := by nlinarith
    have ha0 : 0 < α := by
      by_contra hle
      have h0 : α = 0 := le_antisymm (not_lt.mp hle) hα
      rw [h0, Real.zero_rpow hθ.ne', zero_mul] at hneg_diff
      have hnn : 0 ≤ α₁ ^ θ * β₁ := mul_nonneg (Real.rpow_nonneg hα₁ θ) hβ₁.le
      linarith
    have ha₁0 : 0 < α₁ := by
      by_contra hle
      have h0 : α₁ = 0 := le_antisymm (not_lt.mp hle) hα₁
      rw [h0, Real.zero_rpow (sub_ne_zero.mpr h1θ.ne'), zero_mul] at hprod
      have hpos : 0 < α ^ (θ - 1) * β := mul_pos (Real.rpow_pos_of_pos ha0 _) hβ
      linarith
    have hexp_pos : 0 < θ / (θ - 1) := div_pos hθ (sub_pos.mpr h1θ)
    have hpow_eq : ∀ u : ℝ, 0 < u → u ^ (1 / θ - 1) = (u ^ ((θ - 1) / θ))⁻¹ := fun u hu ↦ by
      rw [← Real.rpow_neg hu.le]
      congr 1
      field_simp
      ring
    have hw : 0 < x / β + α ^ θ := by positivity
    have hw₁ : 0 < x / β₁ + α₁ ^ θ := by positivity
    rw [hpow_eq _ hw, hpow_eq _ hw₁, ← one_div, ← one_div,
      one_div_mul_one_div, one_div_mul_one_div]
    refine one_div_le_one_div_of_le (mul_pos (by positivity) (Real.rpow_pos_of_pos hw _)) ?_
    rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) hexp_pos,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hw.le ((θ - 1) / θ)),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hw₁.le ((θ - 1) / θ)),
      ← Real.rpow_mul hw.le ((θ - 1) / θ), ← Real.rpow_mul hw₁.le ((θ - 1) / θ)]
    have heq : ((θ - 1) / θ) * (θ / (θ - 1)) = 1 := by field_simp
    rw [heq, Real.rpow_one, Real.rpow_one]
    have hb_lt : β ^ (1 / (θ - 1)) < β₁ ^ (1 / (θ - 1)) :=
      Real.rpow_lt_rpow hβ.le hβ_lt (one_div_pos.mpr (sub_pos.mpr h1θ))
    have hcoeff : β ^ (θ / (θ - 1)) * (1 / β) ≤ β₁ ^ (θ / (θ - 1)) * (1 / β₁) := by
      have h1 : ∀ b : ℝ, 0 < b → b ^ (θ / (θ - 1)) * (1 / b) = b ^ (1 / (θ - 1)) := fun b hb ↦ by
        rw [one_div, ← Real.rpow_neg_one b, ← Real.rpow_add hb]
        congr 1
        field_simp
        ring
      rw [h1 β hβ, h1 β₁ hβ₁]
      exact hb_lt.le
    have hconst : β ^ (θ / (θ - 1)) * α ^ θ ≤ β₁ ^ (θ / (θ - 1)) * α₁ ^ θ := by
      have hexp2 : 0 < (θ - 1) / θ := div_pos (sub_pos.mpr h1θ) hθ
      rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) hexp2,
        Real.mul_rpow (by positivity) (Real.rpow_nonneg ha0.le θ),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg ha₁0.le θ),
        ← Real.rpow_mul hβ.le, ← Real.rpow_mul hβ₁.le,
        ← Real.rpow_mul ha0.le, ← Real.rpow_mul ha₁0.le]
      have he1 : (θ / (θ - 1)) * ((θ - 1) / θ) = 1 := by field_simp
      have he2 : θ * ((θ - 1) / θ) = θ - 1 := by field_simp
      rw [he1, he2, Real.rpow_one, Real.rpow_one]
      linarith
    have hsum_le : β ^ (θ / (θ - 1)) * (x / β + α ^ θ) ≤
        β₁ ^ (θ / (θ - 1)) * (x / β₁ + α₁ ^ θ) := by
      calc β ^ (θ / (θ - 1)) * (x / β + α ^ θ)
          = β ^ (θ / (θ - 1)) * α ^ θ + (β ^ (θ / (θ - 1)) * (1 / β)) * x := by ring
        _ ≤ β₁ ^ (θ / (θ - 1)) * α₁ ^ θ + (β₁ ^ (θ / (θ - 1)) * (1 / β₁)) * x :=
            add_le_add hconst (mul_le_mul_of_nonneg_right hcoeff hx.le)
        _ = β₁ ^ (θ / (θ - 1)) * (x / β₁ + α₁ ^ θ) := by ring
    calc (β * θ) ^ (θ / (θ - 1)) * (x / β + α ^ θ)
        = θ ^ (θ / (θ - 1)) * (β ^ (θ / (θ - 1)) * (x / β + α ^ θ)) := by
            rw [Real.mul_rpow hβ.le hθ.le]; ring
      _ ≤ θ ^ (θ / (θ - 1)) * (β₁ ^ (θ / (θ - 1)) * (x / β₁ + α₁ ^ θ)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (β₁ * θ) ^ (θ / (θ - 1)) * (x / β₁ + α₁ ^ θ) := by
          rw [Real.mul_rpow hβ₁.le hθ.le]; ring

/-- Usual stochastic ordering $\mathrm{ELL}(\alpha, \beta, \theta) \le_{st}
\mathrm{ELL}(\alpha_1, \beta_1, \theta_1)$ under `(ST1)` or `(ST2)`. -/
theorem stochOrderLe_ellMeasure {α β θ α₁ β₁ θ₁ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) (hθ₁ : 0 < θ₁)
    (hst : (θ < θ₁ ∧ (θ < 1 → 0 < α) ∧
        α ^ (θ - 1) * β * θ < α₁ ^ (θ₁ - 1) * β₁ * θ₁ ∧
        0 ≤ α₁ * (1 - θ) - α * (1 - θ₁)) ∨
      (θ = θ₁ ∧ β < β₁ ∧ (θ < 1 → 0 < α) ∧
        α ^ (θ - 1) * β < α₁ ^ (θ₁ - 1) * β₁ ∧
        0 < (1 - θ) * (α₁ ^ θ * β₁ - α ^ θ * β))) :
    StochOrderLe (ellMeasure α β θ) (ellMeasure α₁ β₁ θ₁) := by
  rcases hst with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩
  · exact stochOrderLe_ellMeasure_of_st1 hα hβ hθ hα₁ hβ₁ hθ₁ h1 h2 h3 h4
  · exact stochOrderLe_ellMeasure_of_st2 hα hβ hθ hα₁ hβ₁ h1 h2 h3 h4 h5

/-- One-parameter usual stochastic monotonicity of $\mathrm{ELL}(\alpha, \beta, \theta)$ in `α`
for `θ ≤ 1`. -/
theorem stochOrderLe_ellMeasure_of_alpha_le {α α₁ β θ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα : α₁ ≤ α) (hβ : 0 < β) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    StochOrderLe (ellMeasure α β θ) (ellMeasure α₁ β θ) := by
  rw [stochOrderLe_iff]
  intro x
  rcases le_or_gt x 0 with hx | hx
  · rw [survivalFun_ellMeasure_of_nonpos (hα₁.trans hα) hβ hθ hx,
      survivalFun_ellMeasure_of_nonpos hα₁ hβ hθ hx]
  · rw [survivalFun_ellMeasure_of_nonneg (hα₁.trans hα) hβ hθ hx.le,
      survivalFun_ellMeasure_of_nonneg hα₁ hβ hθ hx.le]
    refine one_div_le_one_div_of_le (ellDenom_pos hα₁ hβ hθ hx.le) ?_
    let g : ℝ → ℝ := fun a ↦ (x / β + a ^ θ) ^ (1 / θ) - a
    have hcont : ContinuousOn g (Set.Ici 0) :=
      ((((continuous_const.add (continuous_id.rpow_const
        fun _ ↦ Or.inr hθ.le)).rpow_const
        fun _ ↦ Or.inr (one_div_nonneg.mpr hθ.le))).sub continuous_id).continuousOn
    have hhas : ∀ a ∈ interior (Set.Ici (0 : ℝ)),
        HasDerivAt g ((x / β + a ^ θ) ^ (1 / θ - 1) * a ^ (θ - 1) - 1) a := by
      intro a ha
      rw [interior_Ici] at ha
      change 0 < a at ha
      have ha_pow : HasDerivAt (fun t : ℝ ↦ t ^ θ) (θ * a ^ (θ - 1)) a :=
        ((hasDerivAt_id a).rpow_const (Or.inl ha.ne')).congr_deriv (by simp [mul_comm])
      have hbase_pos : 0 < x / β + a ^ θ := add_pos (div_pos hx hβ) (Real.rpow_pos_of_pos ha θ)
      have hrpow : HasDerivAt (fun t : ℝ ↦ (x / β + t ^ θ) ^ (1 / θ))
          ((1 / θ) * (x / β + a ^ θ) ^ (1 / θ - 1) * (θ * a ^ (θ - 1))) a :=
        ((ha_pow.const_add (x / β)).rpow_const (Or.inl hbase_pos.ne')).congr_deriv (by ring)
      refine (hrpow.sub (hasDerivAt_id a)).congr_deriv ?_
      field_simp
    have hmono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
        (fun a ha ↦ (hhas a ha).differentiableAt.differentiableWithinAt)
        (fun a ha ↦ by
          rw [(hhas a ha).deriv]
          rw [interior_Ici] at ha
          change 0 < a at ha
          have ha_pos : 0 < a ^ θ := Real.rpow_pos_of_pos ha θ
          have h1 : 1 ≤ (x / β + a ^ θ) / a ^ θ := by
            rw [le_div_iff₀ ha_pos]
            linarith [div_pos hx hβ]
          have hexp : 0 ≤ 1 / θ - 1 := sub_nonneg.mpr (one_le_one_div hθ hθ1)
          have h2 : 1 ≤ ((x / β + a ^ θ) / a ^ θ) ^ (1 / θ - 1) := Real.one_le_rpow h1 hexp
          rw [Real.div_rpow (add_pos (div_pos hx hβ) ha_pos).le ha_pos.le,
            ← Real.rpow_mul ha.le, show θ * (1 / θ - 1) = 1 - θ by field_simp] at h2
          have h3 : (x / β + a ^ θ) ^ (1 / θ - 1) / a ^ (1 - θ) =
              (x / β + a ^ θ) ^ (1 / θ - 1) * a ^ (θ - 1) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg ha.le]
            congr 2
            ring
          linarith)
    have hle := hmono hα₁ (hα₁.trans hα) hα
    simp only [g] at hle
    linarith

/-- One-parameter usual stochastic monotonicity of $\mathrm{ELL}(\alpha, \beta, \theta)$ in `β`
for all `0 < θ` (hence in particular `θ ≤ 1`). -/
theorem stochOrderLe_ellMeasure_of_beta_le {α β β₁ θ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hβ₁ : β ≤ β₁) (hθ : 0 < θ) :
    StochOrderLe (ellMeasure α β θ) (ellMeasure α β₁ θ) := by
  have hβ₁_pos : 0 < β₁ := hβ.trans_le hβ₁
  rw [stochOrderLe_iff]
  intro x
  rcases le_or_gt x 0 with hx | hx
  · rw [survivalFun_ellMeasure_of_nonpos hα hβ hθ hx,
      survivalFun_ellMeasure_of_nonpos hα hβ₁_pos hθ hx]
  · rw [survivalFun_ellMeasure_of_nonneg hα hβ hθ hx.le,
      survivalFun_ellMeasure_of_nonneg hα hβ₁_pos hθ hx.le]
    refine one_div_le_one_div_of_le (ellDenom_pos hα hβ₁_pos hθ hx.le) ?_
    have hdiv : x / β₁ ≤ x / β := div_le_div_of_nonneg_left hx.le hβ hβ₁
    have hpow := Real.rpow_le_rpow
      (add_nonneg (div_nonneg hx.le hβ₁_pos.le) (Real.rpow_nonneg hα θ))
      (add_le_add_left hdiv (α ^ θ)) (one_div_nonneg.mpr hθ.le)
    linarith

/-- One-parameter usual stochastic monotonicity of $\mathrm{ELL}(\alpha, \beta, \theta)$ in `θ`
for `θ < θ₁` (hence in particular `θ < θ₁ ≤ 1`) with `0 < α`. -/
theorem stochOrderLe_ellMeasure_of_theta_lt {α β θ θ₁ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hθ_lt : θ < θ₁)
    (hpow : θ / θ₁ < α ^ (θ₁ - θ)) :
    StochOrderLe (ellMeasure α β θ) (ellMeasure α β θ₁) := by
  have hθ₁ : 0 < θ₁ := hθ.trans hθ_lt
  refine stochOrderLe_ellMeasure_of_st1 hα.le hβ hθ hα.le hβ hθ₁ hθ_lt (fun _ ↦ hα) ?_ ?_
  · have h1 : α ^ (θ - 1) * θ < α ^ (θ₁ - 1) * θ₁ := by
      have hdiv : θ / θ₁ < α ^ (θ₁ - 1) / α ^ (θ - 1) := by
        rw [← Real.rpow_sub hα]
        convert hpow using 2
        ring
      rw [div_lt_div_iff₀ hθ₁ (Real.rpow_pos_of_pos hα _)] at hdiv
      linarith
    calc α ^ (θ - 1) * β * θ = β * (α ^ (θ - 1) * θ) := by ring
      _ < β * (α ^ (θ₁ - 1) * θ₁) := mul_lt_mul_of_pos_left h1 hβ
      _ = α ^ (θ₁ - 1) * β * θ₁ := by ring
  · have h1 : α * (1 - θ) - α * (1 - θ₁) = α * (θ₁ - θ) := by ring
    rw [h1]
    exact mul_nonneg hα.le (sub_nonneg.mpr hθ_lt.le)

end EllAgingAndStochOrder

end Papers.arxiv_2411_03828
