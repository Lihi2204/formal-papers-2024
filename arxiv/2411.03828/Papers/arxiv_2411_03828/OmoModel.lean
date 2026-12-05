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
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Probability.Distributions.Gamma.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# The Odds-Marshall-Olkin (oMO) Model

Formalization of Section 3 (`sec:firstmodel`) of *Stochastic orders and shape properties for a new
distorted proportional odds model* (`arXiv:2411.03828`), introducing the odds-Marshall-Olkin
family $G_{\beta,\theta}$ with $\Lambda_{G_{\beta,\theta}}(x) = \beta \Lambda_F^\theta(x)$ for
$\beta, \theta > 0$ and establishing its distributional properties, aging preservation, likelihood
ratio and hazard/reversed-hazard/stochastic orderings, non-comparability for $\theta \ne 1$, and
the Prentice--Bennett Gamma baseline example.

## Main declarations

- `Papers.arxiv_2411_03828.oMoCdf`, `Papers.arxiv_2411_03828.oMoMeasure`,
  `Papers.arxiv_2411_03828.oMoDensity`: oMO cumulative distribution function, Borel probability
  measure via `measureOfCdf`, and Lebesgue density, together with `cdf_oMoMeasure`,
  `survivalFun_oMoMeasure`, `oddsFun_oMoMeasure`, `oMoMeasure_Iic_zero`,
  `continuous_cdf_oMoMeasure`, `strictMonoOn_cdf_oMoMeasure`, `oMoMeasure_eq_withDensity`, and
  `hazardRate_oMoMeasure`.
- `Papers.arxiv_2411_03828.concaveOn_cdf_oMoMeasure`,
  `Papers.arxiv_2411_03828.convexOn_cdf_oMoMeasure`: Proposition 3.2 (`prop:conv`) on concavity
  ($\beta \ge 1$) and convexity ($\beta \le 1$) preservation for $\theta = 1$.
- `Papers.arxiv_2411_03828.isIFR_oMoMeasure`, `Papers.arxiv_2411_03828.isDFR_oMoMeasure`,
  `Papers.arxiv_2411_03828.isIOR_oMoMeasure`,
  `Papers.arxiv_2411_03828.isLogOddsConvex_oMoMeasure`,
  `Papers.arxiv_2411_03828.isLogOddsConcave_oMoMeasure`,
  `Papers.arxiv_2411_03828.isLogOdds_oMoMeasure_witnesses`: Theorem 3.3 (`thm:classes`) on IFR,
  DFR, IOR, and log-odds convexity/concavity preservation with concrete witnesses.
- `Papers.arxiv_2411_03828.isLikelihoodRatioDominated_oMoDensity_of_le_one`,
  `Papers.arxiv_2411_03828.isLikelihoodRatioDominated_oMoDensity_of_one_le`: Theorem 3.4
  (`thm:lr`) on likelihood-ratio ordering for $\theta = 1$.
- `Papers.arxiv_2411_03828.orders_oMoMeasure_of_le_one`,
  `Papers.arxiv_2411_03828.orders_oMoMeasure_of_one_le`,
  `Papers.arxiv_2411_03828.hazardRate_oMoMeasure_bounds_of_le_one`,
  `Papers.arxiv_2411_03828.hazardRate_oMoMeasure_bounds_of_one_le`,
  `Papers.arxiv_2411_03828.not_literalRevHazardRateLe_oMoMeasure_stdExp`: Corollary 3.5
  (`cor:hr+`), explicit hazard-rate bounds, and the reversed hazard-rate inequality counterexample.
- `Papers.arxiv_2411_03828.not_stochOrderLe_oMoMeasure`,
  `Papers.arxiv_2411_03828.not_revHazardRateLe_oMoMeasure`,
  `Papers.arxiv_2411_03828.not_hazardRateLe_oMoMeasure`,
  `Papers.arxiv_2411_03828.not_isLikelihoodRatioDominated_oMoDensity`: Corollary 3.6
  (`cor:noncomp`) on stochastic, hazard-rate, reversed-hazard-rate, and likelihood-ratio
  incomparability when $\theta \ne 1$.
- `Papers.arxiv_2411_03828.prenticeBaseline`, `Papers.arxiv_2411_03828.prenticeMeasure`,
  `Papers.arxiv_2411_03828.isIFR_gammaMeasure`, `Papers.arxiv_2411_03828.isIOR_gammaMeasure`,
  `Papers.arxiv_2411_03828.prenticeDensity_eq`,
  `Papers.arxiv_2411_03828.isIFR_prenticeBaseline`,
  `Papers.arxiv_2411_03828.isIOR_prenticeBaseline`: Example 3.1 (`ex:Prentice`) with Gamma
  baseline $\Gamma(1.13, 116.6)$ and $(\beta, \theta) = (4.4324, 0.6822)$.

## Source correspondence

Formalizes Section 3 (`sec:firstmodel`, `def:model1`, `prop:conv`, `thm:classes`, `thm:lr`,
`cor:hr+`, `cor:noncomp`, `ex:Prentice`) of `arXiv:2411.03828` (`ModPropOddsREV1_v5.tex`, lines
263–415).

## Formalization Notes

In Corollary 3.5 (`cor:hr+`, `ModPropOddsREV1_v5.tex`, line 365), `F \le_{rh} G_{\beta, 1}` is
proved under the standard reversed hazard-rate order `ProbabilityTheory.RevHazardRateLe`,
which corresponds to $\widetilde{h}_F(x) \le \widetilde{h}_{G_{\beta,1}}(x)$ rather than the
reversed inequality written in `def:order1` item 3;
`Papers.arxiv_2411_03828.not_literalRevHazardRateLe_oMoMeasure_stdExp` gives an explicit
counterexample to `LiteralRevHazardRateLe` for the unit exponential baseline with $\beta = 1/2$.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2411_03828

open InformationTheory (hazardRate hazardRate_def hazardRate_nonneg)

/-! ### Definition and distributional properties of the oMO model -/

section OmoDefinition

/-- Cumulative distribution function of the odds-Marshall-Olkin (oMO) model:
$G_{\beta,\theta}(x) = \frac{\beta F(x)^\theta}{\beta F(x)^\theta + \overline{F}(x)^\theta}$. -/
@[expose] noncomputable def oMoCdf (μ : Measure ℝ) (β θ x : ℝ) : ℝ :=
  (β * cdf μ x ^ θ) / (β * cdf μ x ^ θ + survivalFun μ x ^ θ)

/-- Definitional expansion of `oMoCdf`. -/
theorem oMoCdf_def (μ : Measure ℝ) (β θ x : ℝ) :
    oMoCdf μ β θ x = (β * cdf μ x ^ θ) / (β * cdf μ x ^ θ + survivalFun μ x ^ θ) := rfl

/-- Pointwise evaluation of `oMoCdf`. -/
@[simp, grind =]
theorem oMoCdf_apply (μ : Measure ℝ) (β θ x : ℝ) :
    oMoCdf μ β θ x = (β * cdf μ x ^ θ) / (β * cdf μ x ^ θ + survivalFun μ x ^ θ) := rfl

private theorem oMoCdf_denom_pos (μ : Measure ℝ) {β : ℝ} (hβ : 0 < β) (θ x : ℝ) :
    0 < β * cdf μ x ^ θ + survivalFun μ x ^ θ := by
  rcases (cdf_nonneg μ x).eq_or_lt with hF | hF
  · rw [show survivalFun μ x = 1 by rw [survivalFun_def, ← hF, sub_zero], Real.one_rpow]
    linarith [mul_nonneg hβ.le (Real.rpow_nonneg (cdf_nonneg μ x) θ)]
  · linarith [mul_pos hβ (Real.rpow_pos_of_pos hF θ),
      Real.rpow_nonneg (survivalFun_nonneg μ x) θ]

/-- Nonnegativity of `oMoCdf` for `0 < β`. -/
theorem oMoCdf_nonneg (μ : Measure ℝ) {β : ℝ} (hβ : 0 < β) (θ x : ℝ) :
    0 ≤ oMoCdf μ β θ x :=
  div_nonneg (mul_nonneg hβ.le (Real.rpow_nonneg (cdf_nonneg μ x) θ))
    (oMoCdf_denom_pos μ hβ θ x).le

/-- Upper bound `oMoCdf μ β θ x ≤ 1` for `0 < β`. -/
theorem oMoCdf_le_one (μ : Measure ℝ) {β : ℝ} (hβ : 0 < β) (θ x : ℝ) :
    oMoCdf μ β θ x ≤ 1 :=
  div_le_one_of_le₀
    (le_add_of_nonneg_right (Real.rpow_nonneg (survivalFun_nonneg μ x) θ))
    (oMoCdf_denom_pos μ hβ θ x).le

/-- Complementary formula `1 - oMoCdf μ β θ x`. -/
theorem one_sub_oMoCdf (μ : Measure ℝ) {β : ℝ} (hβ : 0 < β) (θ x : ℝ) :
    1 - oMoCdf μ β θ x =
      survivalFun μ x ^ θ / (β * cdf μ x ^ θ + survivalFun μ x ^ θ) := by
  rw [oMoCdf_apply, one_sub_div (oMoCdf_denom_pos μ hβ θ x).ne', add_sub_cancel_left]

/-- Positivity equivalence `0 < oMoCdf μ β θ x ↔ 0 < cdf μ x` for `0 < β` and `0 < θ`. -/
theorem oMoCdf_pos_iff (μ : Measure ℝ) {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (x : ℝ) :
    0 < oMoCdf μ β θ x ↔ 0 < cdf μ x := by
  rw [oMoCdf_apply, div_pos_iff_of_pos_right (oMoCdf_denom_pos μ hβ θ x),
    mul_pos_iff_of_pos_left hβ]
  exact ⟨fun h ↦ lt_of_le_of_ne (cdf_nonneg μ x)
    fun h0 ↦ by rw [← h0, Real.zero_rpow hθ.ne'] at h; exact lt_irrefl 0 h,
    fun h ↦ Real.rpow_pos_of_pos h θ⟩

/-- Strict upper bound equivalence `oMoCdf μ β θ x < 1 ↔ 0 < survivalFun μ x` for `0 < β` and
`0 < θ`. -/
theorem oMoCdf_lt_one_iff (μ : Measure ℝ) {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (x : ℝ) :
    oMoCdf μ β θ x < 1 ↔ 0 < survivalFun μ x := by
  rw [← sub_pos, one_sub_oMoCdf μ hβ θ x,
    div_pos_iff_of_pos_right (oMoCdf_denom_pos μ hβ θ x)]
  exact ⟨fun h ↦ lt_of_le_of_ne (survivalFun_nonneg μ x)
    fun h0 ↦ by rw [← h0, Real.zero_rpow hθ.ne'] at h; exact lt_irrefl 0 h,
    fun h ↦ Real.rpow_pos_of_pos h θ⟩

/-- Monotonicity of `oMoCdf μ β θ` on `ℝ` for `0 < β` and `0 < θ`. -/
theorem monotone_oMoCdf (μ : Measure ℝ) {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) :
    Monotone (oMoCdf μ β θ) := by
  intro x y hxy
  rw [oMoCdf_apply, oMoCdf_apply,
    div_le_div_iff₀ (oMoCdf_denom_pos μ hβ θ x) (oMoCdf_denom_pos μ hβ θ y)]
  have hF := Real.rpow_le_rpow (cdf_nonneg μ x) (monotone_cdf μ hxy) hθ.le
  have hS := Real.rpow_le_rpow (survivalFun_nonneg μ y) (antitone_survivalFun μ hxy) hθ.le
  have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hF hβ.le) hS
    (Real.rpow_nonneg (survivalFun_nonneg μ y) θ)
    (mul_nonneg hβ.le (Real.rpow_nonneg (cdf_nonneg μ y) θ))
  linarith

/-- Right-continuity of `oMoCdf μ β θ` everywhere on `ℝ` for `0 < β` and `0 < θ`. -/
theorem rightContinuous_oMoCdf (μ : Measure ℝ) {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (x : ℝ) :
    ContinuousWithinAt (oMoCdf μ β θ) (Set.Ici x) x := by
  have hF := (Real.continuousAt_rpow_const (cdf μ x) θ (Or.inr hθ.le)).comp_continuousWithinAt
    ((cdf μ).right_continuous x)
  have hS := (Real.continuousAt_rpow_const (survivalFun μ x) θ
    (Or.inr hθ.le)).comp_continuousWithinAt (rightContinuous_survivalFun μ x)
  exact (continuousWithinAt_const.mul hF).div ((continuousWithinAt_const.mul hF).add hS)
    (oMoCdf_denom_pos μ hβ θ x).ne'

/-- Limit of `oMoCdf μ β θ` at `-∞` is `0`. -/
theorem tendsto_oMoCdf_atBot (μ : Measure ℝ) {β θ : ℝ} (hθ : 0 < θ) :
    Tendsto (oMoCdf μ β θ) atBot (𝓝 0) := by
  have hF : Tendsto (fun x ↦ cdf μ x ^ θ) atBot (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow hθ.ne'] using
      (Real.continuousAt_rpow_const 0 θ (Or.inr hθ.le)).tendsto.comp (tendsto_cdf_atBot μ)
  have hS : Tendsto (fun x ↦ survivalFun μ x ^ θ) atBot (𝓝 1) := by
    simpa [Function.comp_def] using
      (Real.continuousAt_rpow_const 1 θ (Or.inr hθ.le)).tendsto.comp (tendsto_survivalFun_atBot μ)
  have hnum : Tendsto (fun x ↦ β * cdf μ x ^ θ) atBot (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hF
  have hden : Tendsto (fun x ↦ β * cdf μ x ^ θ + survivalFun μ x ^ θ) atBot (𝓝 1) := by
    simpa using hnum.add hS
  rw [show oMoCdf μ β θ =
      (fun x ↦ β * cdf μ x ^ θ) / (fun x ↦ β * cdf μ x ^ θ + survivalFun μ x ^ θ) from rfl]
  simpa using hnum.div hden one_ne_zero

/-- Limit of `oMoCdf μ β θ` at `+∞` is `1` for any probability measure `μ`. -/
theorem tendsto_oMoCdf_atTop (μ : Measure ℝ) {β θ : ℝ}
    (hβ : 0 < β) (hθ : 0 < θ) :
    Tendsto (oMoCdf μ β θ) atTop (𝓝 1) := by
  have hF : Tendsto (fun x ↦ cdf μ x ^ θ) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      (Real.continuousAt_rpow_const 1 θ (Or.inr hθ.le)).tendsto.comp (tendsto_cdf_atTop μ)
  have hS : Tendsto (fun x ↦ survivalFun μ x ^ θ) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow hθ.ne'] using
      (Real.continuousAt_rpow_const 0 θ (Or.inr hθ.le)).tendsto.comp (tendsto_survivalFun_atTop μ)
  have hnum : Tendsto (fun x ↦ β * cdf μ x ^ θ) atTop (𝓝 β) := by
    simpa using tendsto_const_nhds.mul hF
  have hden : Tendsto (fun x ↦ β * cdf μ x ^ θ + survivalFun μ x ^ θ) atTop (𝓝 β) := by
    simpa using hnum.add hS
  rw [show oMoCdf μ β θ =
      (fun x ↦ β * cdf μ x ^ θ) / (fun x ↦ β * cdf μ x ^ θ + survivalFun μ x ^ θ) from rfl]
  simpa [div_self hβ.ne'] using hnum.div hden hβ.ne'

/-- The odds-Marshall-Olkin (oMO) probability measure associated with baseline `μ` and positive
parameters `β, θ > 0`. -/
@[expose] noncomputable def oMoMeasure (μ : Measure ℝ) (β θ : ℝ)
    (hβ : 0 < β) (hθ : 0 < θ) : Measure ℝ :=
  measureOfCdf (oMoCdf μ β θ) (monotone_oMoCdf μ hβ hθ) (rightContinuous_oMoCdf μ hβ hθ)

/-- Definitional expansion of `oMoMeasure`. -/
theorem oMoMeasure_def (μ : Measure ℝ) (β θ : ℝ)
    (hβ : 0 < β) (hθ : 0 < θ) :
    oMoMeasure μ β θ hβ hθ =
      measureOfCdf (oMoCdf μ β θ) (monotone_oMoCdf μ hβ hθ) (rightContinuous_oMoCdf μ hβ hθ) :=
  rfl

/-- `oMoMeasure` is a probability measure for all `0 < β` and `0 < θ`. -/
instance instIsProbabilityMeasureOMoMeasure (μ : Measure ℝ)
    (β θ : ℝ) (hβ : 0 < β) (hθ : 0 < θ) :
    IsProbabilityMeasure (oMoMeasure μ β θ hβ hθ) :=
  isProbabilityMeasure_measureOfCdf (oMoCdf μ β θ) (monotone_oMoCdf μ hβ hθ)
    (rightContinuous_oMoCdf μ hβ hθ) (tendsto_oMoCdf_atBot μ hθ)
    (tendsto_oMoCdf_atTop μ hβ hθ)

/-- Cumulative distribution function of `oMoMeasure` equals `oMoCdf`. -/
@[simp]
theorem cdf_oMoMeasure (μ : Measure ℝ) (β θ : ℝ)
    (hβ : 0 < β) (hθ : 0 < θ) (x : ℝ) :
    cdf (oMoMeasure μ β θ hβ hθ) x = oMoCdf μ β θ x :=
  cdf_measureOfCdf (oMoCdf μ β θ) (monotone_oMoCdf μ hβ hθ) (rightContinuous_oMoCdf μ hβ hθ)
    (tendsto_oMoCdf_atBot μ hθ) (tendsto_oMoCdf_atTop μ hβ hθ) x

/-- Pointwise evaluation of `oMoMeasure` on lower rays `(-∞, x]`. -/
@[simp, grind =]
theorem oMoMeasure_apply (μ : Measure ℝ) (β θ : ℝ)
    (hβ : 0 < β) (hθ : 0 < θ) (x : ℝ) :
    oMoMeasure μ β θ hβ hθ (Set.Iic x) = ENNReal.ofReal (oMoCdf μ β θ x) := by
  rw [← cdf_oMoMeasure μ β θ hβ hθ x, cdf_eq_real, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Survival function of `oMoMeasure`. -/
@[simp]
theorem survivalFun_oMoMeasure (μ : Measure ℝ) (β θ : ℝ)
    (hβ : 0 < β) (hθ : 0 < θ) (x : ℝ) :
    survivalFun (oMoMeasure μ β θ hβ hθ) x =
      survivalFun μ x ^ θ / (β * cdf μ x ^ θ + survivalFun μ x ^ θ) := by
  rw [survivalFun_def, cdf_oMoMeasure, one_sub_oMoCdf μ hβ θ x]

/-- Odds function of `oMoMeasure`: $\Lambda_{G_{\beta,\theta}}(x) = \beta \Lambda_F^\theta(x)$. -/
theorem oddsFun_oMoMeasure (μ : Measure ℝ) (β θ : ℝ)
    (hβ : 0 < β) (hθ : 0 < θ) (x : ℝ) :
    oddsFun (oMoMeasure μ β θ hβ hθ) x = β * oddsFun μ x ^ θ := by
  rw [oddsFun_apply, cdf_oMoMeasure, oMoCdf_apply, survivalFun_oMoMeasure, oddsFun_apply,
    Real.div_rpow (cdf_nonneg μ x) (survivalFun_nonneg μ x)]
  rcases (survivalFun_nonneg μ x).eq_or_lt with hS | hS
  · simp [← hS, Real.zero_rpow hθ.ne']
  · have hSpow : survivalFun μ x ^ θ ≠ 0 := (Real.rpow_pos_of_pos hS θ).ne'
    have hden : β * cdf μ x ^ θ + survivalFun μ x ^ θ ≠ 0 :=
      (oMoCdf_denom_pos μ hβ θ x).ne'
    field_simp

/-- If `μ (Set.Iic 0) = 0`, then `oMoMeasure μ β θ` assigns zero mass to `(-∞, 0]`. -/
theorem oMoMeasure_Iic_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] (β θ : ℝ)
    (hβ : 0 < β) (hθ : 0 < θ) (h0 : μ (Set.Iic 0) = 0) :
    oMoMeasure μ β θ hβ hθ (Set.Iic 0) = 0 := by
  have hcdf0 : cdf μ 0 = 0 := by rw [cdf_eq_real, measureReal_def, h0, ENNReal.toReal_zero]
  rw [oMoMeasure_apply, oMoCdf_apply, hcdf0, Real.zero_rpow hθ.ne', mul_zero, zero_div,
    ENNReal.ofReal_zero]

/-- Continuity of `cdf (oMoMeasure μ β θ)` when `cdf μ` is continuous. -/
theorem continuous_cdf_oMoMeasure (μ : Measure ℝ) (β θ : ℝ)
    (hβ : 0 < β) (hθ : 0 < θ) (hcont : Continuous (cdf μ)) :
    Continuous (cdf (oMoMeasure μ β θ hβ hθ)) := by
  rw [show ⇑(cdf (oMoMeasure μ β θ hβ hθ)) = oMoCdf μ β θ from
    funext (cdf_oMoMeasure μ β θ hβ hθ)]
  have hS_cont : Continuous (survivalFun μ) := by
    rw [show survivalFun μ = fun t ↦ 1 - cdf μ t from funext (survivalFun_def μ)]
    exact continuous_const.sub hcont
  have hFpow : Continuous (fun t ↦ cdf μ t ^ θ) := continuous_iff_continuousAt.mpr fun t ↦
    (Real.continuousAt_rpow_const (cdf μ t) θ (Or.inr hθ.le)).comp hcont.continuousAt
  have hSpow : Continuous (fun t ↦ survivalFun μ t ^ θ) := continuous_iff_continuousAt.mpr fun t ↦
    (Real.continuousAt_rpow_const (survivalFun μ t) θ (Or.inr hθ.le)).comp hS_cont.continuousAt
  exact (continuous_const.mul hFpow).div ((continuous_const.mul hFpow).add hSpow)
    fun t ↦ (oMoCdf_denom_pos μ hβ θ t).ne'

/-- Open CDF domain equality `{x | 0 < cdf G x ∧ cdf G x < 1} = {x | 0 < cdf μ x ∧ cdf μ x < 1}`
for `G = oMoMeasure μ β θ`. -/
theorem openCdfDomain_oMoMeasure (μ : Measure ℝ) (β θ : ℝ)
    (hβ : 0 < β) (hθ : 0 < θ) :
    {x : ℝ | 0 < cdf (oMoMeasure μ β θ hβ hθ) x ∧ cdf (oMoMeasure μ β θ hβ hθ) x < 1} =
      {x : ℝ | 0 < cdf μ x ∧ cdf μ x < 1} := by
  ext x
  simp only [Set.mem_ofPred_eq, cdf_oMoMeasure, oMoCdf_pos_iff μ hβ hθ x,
    oMoCdf_lt_one_iff μ hβ hθ x, survivalFun_pos_iff_cdf_lt_one]

/-- Strict monotonicity of `cdf (oMoMeasure μ β θ)` on its open CDF domain when `cdf μ` is
strictly monotone on its open CDF domain. -/
theorem strictMonoOn_cdf_oMoMeasure (μ : Measure ℝ) (β θ : ℝ)
    (hβ : 0 < β) (hθ : 0 < θ)
    (hstrict : StrictMonoOn (cdf μ) {x : ℝ | 0 < cdf μ x ∧ cdf μ x < 1}) :
    StrictMonoOn (cdf (oMoMeasure μ β θ hβ hθ))
      {x : ℝ | 0 < cdf (oMoMeasure μ β θ hβ hθ) x ∧ cdf (oMoMeasure μ β θ hβ hθ) x < 1} := by
  rw [openCdfDomain_oMoMeasure]
  intro x hx y hy hxy
  rw [cdf_oMoMeasure, cdf_oMoMeasure, oMoCdf_apply, oMoCdf_apply,
    div_lt_div_iff₀ (oMoCdf_denom_pos μ hβ θ x) (oMoCdf_denom_pos μ hβ θ y)]
  have hFlt := Real.rpow_lt_rpow (cdf_nonneg μ x) (hstrict hx hy hxy) hθ
  have hSlt : survivalFun μ y ^ θ < survivalFun μ x ^ θ := by
    refine Real.rpow_lt_rpow (survivalFun_nonneg μ y) ?_ hθ
    rw [survivalFun_def, survivalFun_def]
    exact sub_lt_sub_left (hstrict hx hy hxy) 1
  have hS1pos : 0 < survivalFun μ x ^ θ := by
    rw [survivalFun_def]
    exact Real.rpow_pos_of_pos (sub_pos.mpr hx.2) θ
  have hF1nn := Real.rpow_nonneg (cdf_nonneg μ x) θ
  have hdiff : 0 < (cdf μ y ^ θ - cdf μ x ^ θ) * survivalFun μ x ^ θ +
      cdf μ x ^ θ * (survivalFun μ x ^ θ - survivalFun μ y ^ θ) :=
    add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hFlt) hS1pos)
      (mul_nonneg hF1nn (sub_pos.mpr hSlt).le)
  nlinarith

/-- Lebesgue density of the oMO model:
$g_{\beta,\theta}(x) = \beta \theta f(x) \frac{F(x)^{\theta-1} \overline{F}(x)^{\theta-1}}
{(\beta F(x)^\theta + \overline{F}(x)^\theta)^2}$. -/
@[expose] noncomputable def oMoDensity (μ : Measure ℝ) (f : ℝ → ℝ) (β θ x : ℝ) : ℝ :=
  β * θ * f x * (cdf μ x ^ (θ - 1) * survivalFun μ x ^ (θ - 1)) /
    (β * cdf μ x ^ θ + survivalFun μ x ^ θ) ^ 2

/-- Definitional expansion of `oMoDensity`. -/
theorem oMoDensity_def (μ : Measure ℝ) (f : ℝ → ℝ) (β θ x : ℝ) :
    oMoDensity μ f β θ x =
      β * θ * f x * (cdf μ x ^ (θ - 1) * survivalFun μ x ^ (θ - 1)) /
        (β * cdf μ x ^ θ + survivalFun μ x ^ θ) ^ 2 := rfl

/-- Pointwise evaluation of `oMoDensity`. -/
@[simp, grind =]
theorem oMoDensity_apply (μ : Measure ℝ) (f : ℝ → ℝ) (β θ x : ℝ) :
    oMoDensity μ f β θ x =
      β * θ * f x * (cdf μ x ^ (θ - 1) * survivalFun μ x ^ (θ - 1)) /
        (β * cdf μ x ^ θ + survivalFun μ x ^ θ) ^ 2 := rfl

/-- Nonnegativity of `oMoDensity` for `0 ≤ β`, `0 ≤ θ`, and `0 ≤ f x`. -/
theorem oMoDensity_nonneg (μ : Measure ℝ) {f : ℝ → ℝ} {β θ x : ℝ}
    (hβ : 0 ≤ β) (hθ : 0 ≤ θ) (hf : 0 ≤ f x) :
    0 ≤ oMoDensity μ f β θ x := by
  rw [oMoDensity_apply]
  have h1 : 0 ≤ cdf μ x ^ (θ - 1) := Real.rpow_nonneg (cdf_nonneg μ x) (θ - 1)
  have h2 : 0 ≤ survivalFun μ x ^ (θ - 1) := Real.rpow_nonneg (survivalFun_nonneg μ x) (θ - 1)
  positivity

private theorem measure_openCdfDomain_compl_eq_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] :
    μ {y : ℝ | 0 < cdf μ y ∧ cdf μ y < 1}ᶜ = 0 := by
  have hcont : Continuous (cdf μ) := Measure.continuous_cdf_of_noAtoms μ
  set A : Set ℝ := {y : ℝ | cdf μ y ≤ 0}
  set B : Set ℝ := {y : ℝ | 1 ≤ cdf μ y}
  have hsub : {y : ℝ | 0 < cdf μ y ∧ cdf μ y < 1}ᶜ ⊆ A ∪ B := fun y hy ↦ by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_lt] at hy
    exact (le_or_gt (cdf μ y) 0).imp id hy
  have hA : μ A = 0 := by
    rcases A.eq_empty_or_nonempty with hAe | hAne
    · rw [hAe, measure_empty]
    · have hbdd : BddAbove A := by
        obtain ⟨M, hM⟩ := eventually_atTop.mp
          ((tendsto_cdf_atTop μ).eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
        exact ⟨M, fun y hy ↦ not_lt.mp fun hMy ↦ by
          linarith [(hM M le_rfl).trans_le (monotone_cdf μ hMy.le), show cdf μ y ≤ 0 from hy]⟩
      have hcdf_sSup : cdf μ (sSup A) = 0 :=
        le_antisymm ((isClosed_Iic.preimage hcont).csSup_mem hAne hbdd) (cdf_nonneg μ _)
      have hsubA : A ⊆ Set.Iic (sSup A) := fun y hy ↦ le_csSup hbdd hy
      refine measure_mono_null hsubA ?_
      rw [← ENNReal.ofReal_zero, ← hcdf_sSup, cdf_eq_real, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hB : μ B = 0 := by
    rcases B.eq_empty_or_nonempty with hBe | hBne
    · rw [hBe, measure_empty]
    · have hbdd : BddBelow B := by
        obtain ⟨M, hM⟩ := eventually_atBot.mp
          ((tendsto_cdf_atBot μ).eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
        exact ⟨M, fun y hy ↦ not_lt.mp fun hyM ↦ by
          linarith [(monotone_cdf μ hyM.le).trans_lt (hM M le_rfl), show (1 : ℝ) ≤ cdf μ y from hy]⟩
      have hcdf_sInf : cdf μ (sInf B) = 1 :=
        le_antisymm (cdf_le_one μ _) ((isClosed_Ici.preimage hcont).csInf_mem hBne hbdd)
      have hIci_eq : Set.Ici (sInf B) = {sInf B} ∪ Set.Ioi (sInf B) := by
        ext y; simp [le_iff_lt_or_eq, eq_comm, or_comm]
      have hIoi : μ (Set.Ioi (sInf B)) = 0 := by
        have hS : survivalFun μ (sInf B) = 0 := by rw [survivalFun_def, hcdf_sInf, sub_self]
        rw [← ENNReal.ofReal_zero, ← hS, survivalFun_eq_measureReal_Ioi, measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
      have hsubB : B ⊆ Set.Ici (sInf B) := fun y hy ↦ csInf_le hbdd hy
      refine measure_mono_null hsubB ?_
      rw [hIci_eq, measure_union_null (measure_singleton (sInf B)) hIoi]
  exact measure_mono_null hsub (measure_union_null hA hB)

private theorem hasDerivAt_oMoCdf {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hf_meas : Measurable f) (hf_nn : ∀ x : ℝ, 0 ≤ f x)
    {β θ x : ℝ} (hβ : 0 < β) (hfx : ContinuousAt f x)
    (hxF : 0 < cdf μ x) (hxS : 0 < survivalFun μ x) :
    HasDerivAt (oMoCdf μ β θ) (oMoDensity μ f β θ x) x := by
  have hdF : HasDerivAt (cdf μ) (f x) x :=
    TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hμ hf_meas.aemeasurable
      (ae_of_all _ hf_nn) hfx
  have hdS : HasDerivAt (survivalFun μ) (-f x) x := by
    rw [show survivalFun μ = fun t ↦ 1 - cdf μ t from funext (survivalFun_def μ)]
    exact hdF.const_sub 1
  have hdNum := (hdF.rpow_const (p := θ) (Or.inl hxF.ne')).const_mul β
  have hdDen := hdNum.add (hdS.rpow_const (p := θ) (Or.inl hxS.ne'))
  have hquot := (hdNum.div hdDen (oMoCdf_denom_pos μ hβ θ x).ne').congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)
  have hF1 : cdf μ x ^ θ = cdf μ x ^ (θ - 1) * cdf μ x := by
    rw [Real.rpow_sub_one hxF.ne' θ, div_mul_cancel₀ _ hxF.ne']
  have hS1 : survivalFun μ x ^ θ = survivalFun μ x ^ (θ - 1) * survivalFun μ x := by
    rw [Real.rpow_sub_one hxS.ne' θ, div_mul_cancel₀ _ hxS.ne']
  have hFS : cdf μ x + survivalFun μ x = 1 := by rw [survivalFun_def]; ring
  refine hquot.congr_deriv ?_
  rw [oMoDensity_apply]
  calc (β * (f x * θ * cdf μ x ^ (θ - 1)) * (β * cdf μ x ^ θ + survivalFun μ x ^ θ) -
          β * cdf μ x ^ θ *
            (β * (f x * θ * cdf μ x ^ (θ - 1)) + -f x * θ * survivalFun μ x ^ (θ - 1))) /
          (β * cdf μ x ^ θ + survivalFun μ x ^ θ) ^ 2
      = (β * (f x * θ * cdf μ x ^ (θ - 1)) *
            (β * (cdf μ x ^ (θ - 1) * cdf μ x) + survivalFun μ x ^ (θ - 1) * survivalFun μ x) -
          β * (cdf μ x ^ (θ - 1) * cdf μ x) *
            (β * (f x * θ * cdf μ x ^ (θ - 1)) + -f x * θ * survivalFun μ x ^ (θ - 1))) /
          (β * cdf μ x ^ θ + survivalFun μ x ^ θ) ^ 2 := by rw [hF1, hS1]
    _ = β * θ * f x * (cdf μ x ^ (θ - 1) * survivalFun μ x ^ (θ - 1)) *
          (cdf μ x + survivalFun μ x) / (β * cdf μ x ^ θ + survivalFun μ x ^ θ) ^ 2 := by ring
    _ = β * θ * f x * (cdf μ x ^ (θ - 1) * survivalFun μ x ^ (θ - 1)) /
          (β * cdf μ x ^ θ + survivalFun μ x ^ θ) ^ 2 := by rw [hFS, mul_one]

/-- Density identification for `oMoMeasure`: if `μ` has measurable nonnegative density `f`
continuous on `{y | 0 < cdf μ y ∧ cdf μ y < 1}`, then `oMoMeasure μ β θ` has density
`oMoDensity μ f β θ` with respect to Lebesgue measure. -/
theorem oMoMeasure_eq_withDensity {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hf_meas : Measurable f) (hf_nn : ∀ x : ℝ, 0 ≤ f x)
    (hf_cont : ContinuousOn f {y : ℝ | 0 < cdf μ y ∧ cdf μ y < 1})
    {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) :
    oMoMeasure μ β θ hβ hθ =
      volume.withDensity fun x ↦ ENNReal.ofReal (oMoDensity μ f β θ x) := by
  let _ : NullSingletonClass μ := by rw [hμ]; infer_instance
  have hcont_μ : Continuous (cdf μ) := Measure.continuous_cdf_of_noAtoms μ
  have hcont_S : Continuous (survivalFun μ) := by
    rw [show survivalFun μ = fun t ↦ 1 - cdf μ t from funext (survivalFun_def μ)]
    exact continuous_const.sub hcont_μ
  have hcont_G : Continuous (oMoCdf μ β θ) := by
    rw [show oMoCdf μ β θ = cdf (oMoMeasure μ β θ hβ hθ) from
      (funext (cdf_oMoMeasure μ β θ hβ hθ)).symm]
    exact continuous_cdf_oMoMeasure μ β θ hβ hθ hcont_μ
  set U : Set ℝ := {y : ℝ | 0 < cdf μ y ∧ cdf μ y < 1}
  have hU_open : IsOpen U := (isOpen_Ioi.preimage hcont_μ).inter (isOpen_Iio.preimage hcont_μ)
  have hU_eq : {y : ℝ | 0 < oMoCdf μ β θ y ∧ oMoCdf μ β θ y < 1} = U := by
    ext y
    simp only [U, Set.mem_ofPred_eq, oMoCdf_pos_iff μ hβ hθ y,
      oMoCdf_lt_one_iff μ hβ hθ y, survivalFun_pos_iff_cdf_lt_one]
  set g : ℝ → ℝ := U.indicator (oMoDensity μ f β θ)
  have hg_cont : ContinuousOn g {y : ℝ | 0 < oMoCdf μ β θ y ∧ oMoCdf μ β θ y < 1} := by
    rw [hU_eq]
    refine ContinuousOn.congr ?_ fun x hx ↦ Set.indicator_of_mem hx _
    have hFpow1 : ContinuousOn (fun y ↦ cdf μ y ^ (θ - 1)) U := fun y hy ↦
      ((Real.continuousAt_rpow_const (cdf μ y) (θ - 1) (Or.inl hy.1.ne')).comp
        hcont_μ.continuousAt).continuousWithinAt
    have hSpow1 : ContinuousOn (fun y ↦ survivalFun μ y ^ (θ - 1)) U := fun y hy ↦
      ((Real.continuousAt_rpow_const (survivalFun μ y) (θ - 1)
        (Or.inl (survivalFun_pos_iff_cdf_lt_one.mpr hy.2).ne')).comp
        hcont_S.continuousAt).continuousWithinAt
    have hFpow : ContinuousOn (fun y ↦ cdf μ y ^ θ) U := fun y _ ↦
      ((Real.continuousAt_rpow_const (cdf μ y) θ (Or.inr hθ.le)).comp
        hcont_μ.continuousAt).continuousWithinAt
    have hSpow : ContinuousOn (fun y ↦ survivalFun μ y ^ θ) U := fun y _ ↦
      ((Real.continuousAt_rpow_const (survivalFun μ y) θ (Or.inr hθ.le)).comp
        hcont_S.continuousAt).continuousWithinAt
    rw [show oMoDensity μ f β θ = fun y ↦
        β * θ * f y * (cdf μ y ^ (θ - 1) * survivalFun μ y ^ (θ - 1)) /
          (β * cdf μ y ^ θ + survivalFun μ y ^ θ) ^ 2 from rfl]
    exact ((continuousOn_const.mul hf_cont).mul (hFpow1.mul hSpow1)).div
      (((continuousOn_const.mul hFpow).add hSpow).pow 2)
      fun y _ ↦ pow_ne_zero 2 (oMoCdf_denom_pos μ hβ θ y).ne'
  have hg_deriv : ∀ x ∈ {y : ℝ | 0 < oMoCdf μ β θ y ∧ oMoCdf μ β θ y < 1},
      HasDerivAt (oMoCdf μ β θ) (g x) x := by
    rw [hU_eq]; intro x hx; dsimp only [g]; rw [Set.indicator_of_mem hx]
    exact hasDerivAt_oMoCdf hμ hf_meas hf_nn hβ (hf_cont.continuousAt (hU_open.mem_nhds hx))
      hx.1 (survivalFun_pos_iff_cdf_lt_one.mpr hx.2)
  rw [oMoMeasure_def, measureOfCdf_eq_withDensity (oMoCdf μ β θ) g (monotone_oMoCdf μ hβ hθ) hcont_G
    (tendsto_oMoCdf_atBot μ hθ) (tendsto_oMoCdf_atTop μ hβ hθ)
    (Set.indicator_nonneg fun x _ ↦ oMoDensity_nonneg μ hβ.le hθ.le (hf_nn x))
    (fun x hx ↦ Set.indicator_of_notMem (hU_eq ▸ hx) _) hg_cont hg_deriv]
  refine withDensity_congr_ae ?_
  have hcompl0 : μ Uᶜ = 0 := measure_openCdfDomain_compl_eq_zero μ
  rw [hμ, withDensity_apply _ hU_open.isClosed_compl.measurableSet] at hcompl0
  filter_upwards [(setLIntegral_eq_zero_iff' hU_open.isClosed_compl.measurableSet
    hf_meas.ennreal_ofReal.aemeasurable.restrict).mp hcompl0] with x hx
  by_cases hxU : x ∈ U
  · simp [g, hxU]
  · simp [g, hxU, oMoDensity_apply, le_antisymm (ENNReal.ofReal_eq_zero.mp (hx hxU)) (hf_nn x)]

/-- Hazard rate of `oMoMeasure`:
$h_{G_{\beta,\theta}}(x) = \beta \theta h_F(x) \frac{F^{\theta-1}(x)}
{\beta F^\theta(x) + \overline{F}^\theta(x)}$ whenever `0 < survivalFun μ x`. -/
theorem hazardRate_oMoMeasure (μ : Measure ℝ) (f : ℝ → ℝ)
    (β θ : ℝ) (hβ : 0 < β) (hθ : 0 < θ) {x : ℝ} (hxS : 0 < survivalFun μ x) :
    hazardRate (oMoMeasure μ β θ hβ hθ) (oMoDensity μ f β θ) x =
      β * θ * hazardRate μ f x * cdf μ x ^ (θ - 1) /
        (β * cdf μ x ^ θ + survivalFun μ x ^ θ) := by
  rw [hazardRate_def, oMoDensity_apply, survivalFun_oMoMeasure, hazardRate_def]
  have hden := (oMoCdf_denom_pos μ hβ θ x).ne'
  have hSpow := (Real.rpow_pos_of_pos hxS θ).ne'
  rw [show survivalFun μ x ^ θ = survivalFun μ x ^ (θ - 1) * survivalFun μ x by
    rw [Real.rpow_sub_one hxS.ne' θ, div_mul_cancel₀ _ hxS.ne']]
  field_simp

/-- Odds-form hazard rate identity for `oMoMeasure`:
$h_{G_{\beta,\theta}}(x) = \beta \theta h_F(x) \left(\frac{F(x)}{\overline{F}(x)}\right)^{\theta-1}
\frac{\overline{G}_{\beta,\theta}(x)}{\overline{F}(x)}$ whenever `0 < cdf μ x` and
`0 < survivalFun μ x`. -/
theorem hazardRate_oMoMeasure_eq_odds (μ : Measure ℝ) (f : ℝ → ℝ)
    (β θ : ℝ) (hβ : 0 < β) (hθ : 0 < θ) {x : ℝ}
    (hxF : 0 < cdf μ x) (hxS : 0 < survivalFun μ x) :
    hazardRate (oMoMeasure μ β θ hβ hθ) (oMoDensity μ f β θ) x =
      β * θ * hazardRate μ f x * (cdf μ x / survivalFun μ x) ^ (θ - 1) *
        (survivalFun (oMoMeasure μ β θ hβ hθ) x / survivalFun μ x) := by
  rw [hazardRate_oMoMeasure μ f β θ hβ hθ hxS, survivalFun_oMoMeasure,
    Real.div_rpow hxF.le hxS.le]
  have hSpow1 := (Real.rpow_pos_of_pos hxS (θ - 1)).ne'
  have hden := (oMoCdf_denom_pos μ hβ θ x).ne'
  rw [show survivalFun μ x ^ θ = survivalFun μ x ^ (θ - 1) * survivalFun μ x by
    rw [Real.rpow_sub_one hxS.ne' θ, div_mul_cancel₀ _ hxS.ne']]
  field_simp

/-- Simplified hazard rate of `oMoMeasure` for $\theta = 1$:
$h_{G_{\beta,1}}(x) = \frac{\beta h_F(x)}{\beta F(x) + \overline{F}(x)}$ whenever
`0 < survivalFun μ x`. -/
theorem hazardRate_oMoMeasure_one (μ : Measure ℝ) (f : ℝ → ℝ)
    (β : ℝ) (hβ : 0 < β) {x : ℝ} (hxS : 0 < survivalFun μ x) :
    hazardRate (oMoMeasure μ β 1 hβ one_pos) (oMoDensity μ f β 1) x =
      β * hazardRate μ f x / (β * cdf μ x + survivalFun μ x) := by
  rw [hazardRate_oMoMeasure μ f β 1 hβ one_pos hxS]; simp

end OmoDefinition

/-! ### Proposition 3.2 and Theorem 3.3: convexity and aging-class preservation -/

section ConvexityAndAging

private theorem oMoTransform_denom_pos {β u : ℝ} (hβ : 0 < β) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 < β * u + (1 - u) := by
  rcases hu0.eq_or_lt with rfl | hu_pos
  · linarith
  · linarith [mul_pos hβ hu_pos]

private theorem oMoTransform_monotoneOn {β : ℝ} (hβ : 0 < β) :
    MonotoneOn (fun u : ℝ ↦ β * u / (β * u + (1 - u))) (Set.Icc 0 1) := by
  intro u hu v hv huv
  rw [div_le_div_iff₀ (oMoTransform_denom_pos hβ hu.1 hu.2) (oMoTransform_denom_pos hβ hv.1 hv.2)]
  have hdiff : β * v * (β * u + (1 - u)) - β * u * (β * v + (1 - v)) = β * (v - u) := by ring
  linarith [mul_nonneg hβ.le (sub_nonneg.mpr huv)]

private theorem oMoTransform_convex_combination_identity (β u v a b : ℝ) (hab : a + b = 1)
    (hDu : β * u + (1 - u) ≠ 0) (hDv : β * v + (1 - v) ≠ 0)
    (hDw0 : β * (a * u + b * v) + (1 - (a * u + b * v)) ≠ 0) :
    (a * (β * u / (β * u + (1 - u))) + b * (β * v / (β * v + (1 - v))) -
      β * (a * u + b * v) / (β * (a * u + b * v) + (1 - (a * u + b * v)))) *
        ((β * u + (1 - u)) * (β * v + (1 - v)) *
          (β * (a * u + b * v) + (1 - (a * u + b * v)))) =
      a * b * β * (1 - β) * (u - v) ^ 2 := by
  set Du : ℝ := β * u + (1 - u)
  set Dv : ℝ := β * v + (1 - v)
  set Dw : ℝ := β * (a * u + b * v) + (1 - (a * u + b * v))
  have hDw : Dw = a * Du + b * Dv := by
    dsimp only [Du, Dv, Dw]
    calc β * (a * u + b * v) + (1 - (a * u + b * v))
        = β * (a * u + b * v) + ((a + b) - (a * u + b * v)) := by rw [hab]
      _ = a * (β * u + (1 - u)) + b * (β * v + (1 - v)) := by ring
  have hclear : (a * (β * u / Du) + b * (β * v / Dv) - β * (a * u + b * v) / Dw) *
      (Du * Dv * Dw) =
      a * β * u * Dv * Dw + b * β * v * Du * Dw - β * (a * u + b * v) * Du * Dv := by
    field_simp
  rw [hclear, hDw]
  have ha2 : a = a ^ 2 + a * b := by
    calc a = a * (a + b) := by rw [hab, mul_one]
      _ = a ^ 2 + a * b := by ring
  have hb2 : b = a * b + b ^ 2 := by
    calc b = (a + b) * b := by rw [hab, one_mul]
      _ = a * b + b ^ 2 := by ring
  calc a * β * u * Dv * (a * Du + b * Dv) + b * β * v * Du * (a * Du + b * Dv) -
        β * (a * u + b * v) * Du * Dv
      = a ^ 2 * β * u * Du * Dv + a * b * β * u * Dv ^ 2 + a * b * β * v * Du ^ 2 +
          b ^ 2 * β * v * Du * Dv -
        (a ^ 2 + a * b) * β * u * Du * Dv - (a * b + b ^ 2) * β * v * Du * Dv := by
          rw [← ha2, ← hb2]; ring
    _ = a * b * β * ((u * Dv - v * Du) * (Dv - Du)) := by ring
    _ = a * b * β * (1 - β) * (u - v) ^ 2 := by
          have huv1 : u * Dv - v * Du = u - v := by dsimp only [Du, Dv]; ring
          have huv2 : Dv - Du = (1 - β) * (u - v) := by dsimp only [Du, Dv]; ring
          rw [huv1, huv2]; ring

/-- Proposition 3.2(1) (`prop:conv`): if `cdf μ` is concave on a convex set `I` and `1 ≤ β`, then
`cdf (oMoMeasure μ β 1)` is also concave on `I`. -/
theorem concaveOn_cdf_oMoMeasure (μ : Measure ℝ) {I : Set ℝ}
    (hI : Convex ℝ I) {β : ℝ} (hβ : 0 < β) (hβ1 : 1 ≤ β) (hconc : ConcaveOn ℝ I (cdf μ)) :
    ConcaveOn ℝ I (cdf (oMoMeasure μ β 1 hβ one_pos)) := by
  refine ⟨hI, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [cdf_oMoMeasure, oMoCdf_apply, Real.rpow_one, survivalFun_def, smul_eq_mul]
  set u : ℝ := cdf μ x
  set v : ℝ := cdf μ y
  set w : ℝ := a * u + b * v
  have hw0 : 0 ≤ w := add_nonneg (mul_nonneg ha (cdf_nonneg μ x)) (mul_nonneg hb (cdf_nonneg μ y))
  have hw1 : w ≤ 1 := by nlinarith [cdf_le_one μ x, cdf_le_one μ y]
  have hconc_xy : w ≤ cdf μ (a * x + b * y) := by
    simpa only [smul_eq_mul, u, v, w] using hconc.2 hx hy ha hb hab
  have hmono := oMoTransform_monotoneOn hβ ⟨hw0, hw1⟩ ⟨cdf_nonneg μ _, cdf_le_one μ _⟩ hconc_xy
  have hdu := oMoTransform_denom_pos hβ (cdf_nonneg μ x) (cdf_le_one μ x)
  have hdv := oMoTransform_denom_pos hβ (cdf_nonneg μ y) (cdf_le_one μ y)
  have hdw := oMoTransform_denom_pos hβ hw0 hw1
  have hden := mul_pos (mul_pos hdu hdv) hdw
  have hid := oMoTransform_convex_combination_identity β u v a b hab hdu.ne' hdv.ne' hdw.ne'
  have hrhs : a * b * β * (1 - β) * (u - v) ^ 2 ≤ 0 := by
    rw [mul_assoc (a * b * β), mul_comm (1 - β), ← mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hβ1)
  have hdiff : a * (β * u / (β * u + (1 - u))) + b * (β * v / (β * v + (1 - v))) -
      β * w / (β * w + (1 - w)) ≤ 0 := by
    by_contra! hpos; linarith [mul_pos hpos hden]
  linarith

/-- Proposition 3.2(2) (`prop:conv`): if `cdf μ` is convex on a convex set `I` and `0 < β ≤ 1`,
then `cdf (oMoMeasure μ β 1)` is also convex on `I`. -/
theorem convexOn_cdf_oMoMeasure (μ : Measure ℝ) {I : Set ℝ}
    (hI : Convex ℝ I) {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hconv : ConvexOn ℝ I (cdf μ)) :
    ConvexOn ℝ I (cdf (oMoMeasure μ β 1 hβ one_pos)) := by
  refine ⟨hI, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [cdf_oMoMeasure, oMoCdf_apply, Real.rpow_one, survivalFun_def, smul_eq_mul]
  set u : ℝ := cdf μ x
  set v : ℝ := cdf μ y
  set w : ℝ := a * u + b * v
  have hw0 : 0 ≤ w := add_nonneg (mul_nonneg ha (cdf_nonneg μ x)) (mul_nonneg hb (cdf_nonneg μ y))
  have hw1 : w ≤ 1 := by nlinarith [cdf_le_one μ x, cdf_le_one μ y]
  have hconv_xy : cdf μ (a * x + b * y) ≤ w := by
    simpa only [smul_eq_mul, u, v, w] using hconv.2 hx hy ha hb hab
  have hmono := oMoTransform_monotoneOn hβ ⟨cdf_nonneg μ _, cdf_le_one μ _⟩ ⟨hw0, hw1⟩ hconv_xy
  have hdu := oMoTransform_denom_pos hβ (cdf_nonneg μ x) (cdf_le_one μ x)
  have hdv := oMoTransform_denom_pos hβ (cdf_nonneg μ y) (cdf_le_one μ y)
  have hdw := oMoTransform_denom_pos hβ hw0 hw1
  have hden := mul_pos (mul_pos hdu hdv) hdw
  have hid := oMoTransform_convex_combination_identity β u v a b hab hdu.ne' hdv.ne' hdw.ne'
  have hrhs : 0 ≤ a * b * β * (1 - β) * (u - v) ^ 2 := by
    rw [mul_assoc (a * b * β), mul_comm (1 - β), ← mul_assoc]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hβ1)
  have hdiff : 0 ≤ a * (β * u / (β * u + (1 - u))) + b * (β * v / (β * v + (1 - v))) -
      β * w / (β * w + (1 - w)) := by
    by_contra! hneg; linarith [mul_neg_of_neg_of_pos hneg hden]
  linarith

private theorem survivalFun_oMoMeasure_one_eq (μ : Measure ℝ)
    {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    survivalFun (oMoMeasure μ β 1 hβ one_pos) x =
      survivalFun μ x / (β + (1 - β) * survivalFun μ x) := by
  rw [survivalFun_oMoMeasure, Real.rpow_one, Real.rpow_one]
  have hF : cdf μ x = 1 - survivalFun μ x := by rw [survivalFun_def, sub_sub_cancel]
  rw [hF]
  ring_nf

private theorem denom_survivalFun_pos {β s : ℝ} (hβ : 0 < β) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < β + (1 - β) * s := by
  have heq : β + (1 - β) * s = β * (1 - s) + s := by ring
  rw [heq]
  rcases hs0.eq_or_lt with rfl | hs_pos
  · linarith
  · linarith [mul_nonneg hβ.le (sub_nonneg.mpr hs1)]

/-- Theorem 3.3(1) (`thm:classes`): if `μ` is `IsIFR` and `0 < β ≤ 1`, then
`oMoMeasure μ β 1` is also `IsIFR`. -/
theorem isIFR_oMoMeasure (μ : Measure ℝ) [IsIFR μ]
    {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) :
    IsIFR (oMoMeasure μ β 1 hβ one_pos) := by
  rw [isIFR_iff]
  intro s t δ hs hst hδ
  rw [survivalFun_oMoMeasure_one_eq μ hβ (t + δ), survivalFun_oMoMeasure_one_eq μ hβ s,
    survivalFun_oMoMeasure_one_eq μ hβ (s + δ), survivalFun_oMoMeasure_one_eq μ hβ t]
  set a : ℝ := survivalFun μ (t + δ)
  set b : ℝ := survivalFun μ s
  set c : ℝ := survivalFun μ (s + δ)
  set d : ℝ := survivalFun μ t
  have hden_ab := mul_pos
    (denom_survivalFun_pos hβ (survivalFun_nonneg μ (t + δ)) (survivalFun_le_one μ (t + δ)))
    (denom_survivalFun_pos hβ (survivalFun_nonneg μ s) (survivalFun_le_one μ s))
  have hden_cd := mul_pos
    (denom_survivalFun_pos hβ (survivalFun_nonneg μ (s + δ)) (survivalFun_le_one μ (s + δ)))
    (denom_survivalFun_pos hβ (survivalFun_nonneg μ t) (survivalFun_le_one μ t))
  rw [div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ hden_ab hden_cd]
  have hifr : a * b ≤ c * d := survivalFun_add_mul_le μ hs hst hδ
  have hcross_nn : 0 ≤ c * d * (a + b) - a * b * (c + d) := by
    rw [show c * d * (a + b) - a * b * (c + d) =
      (c - a) * (d - a) * b + a * (c * d - a * b) by ring]
    exact add_nonneg
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr (antitone_survivalFun μ (by linarith)))
        (sub_nonneg.mpr (antitone_survivalFun μ (le_add_of_nonneg_right hδ))))
        (survivalFun_nonneg μ s))
      (mul_nonneg (survivalFun_nonneg μ (t + δ)) (sub_nonneg.mpr hifr))
  have hid : c * d * ((β + (1 - β) * a) * (β + (1 - β) * b)) -
      a * b * ((β + (1 - β) * c) * (β + (1 - β) * d)) =
      β ^ 2 * (c * d - a * b) + β * (1 - β) * (c * d * (a + b) - a * b * (c + d)) := by ring
  nlinarith [sq_nonneg β, mul_nonneg (mul_nonneg hβ.le (sub_nonneg.mpr hβ1)) hcross_nn]

/-- Theorem 3.3(2) (`thm:classes`): if `μ` is `IsDFR` and `1 ≤ β`, then
`oMoMeasure μ β 1` is also `IsDFR`. -/
theorem isDFR_oMoMeasure (μ : Measure ℝ) [IsDFR μ]
    {β : ℝ} (hβ : 1 ≤ β) :
    IsDFR (oMoMeasure μ β 1 (zero_lt_one.trans_le hβ) one_pos) := by
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ
  rw [isDFR_iff]
  intro s t δ hs hst hδ
  rw [survivalFun_oMoMeasure_one_eq μ hβ0 (s + δ), survivalFun_oMoMeasure_one_eq μ hβ0 t,
    survivalFun_oMoMeasure_one_eq μ hβ0 (t + δ), survivalFun_oMoMeasure_one_eq μ hβ0 s]
  set a : ℝ := survivalFun μ (t + δ)
  set b : ℝ := survivalFun μ s
  set c : ℝ := survivalFun μ (s + δ)
  set d : ℝ := survivalFun μ t
  have hden_ab := mul_pos
    (denom_survivalFun_pos hβ0 (survivalFun_nonneg μ (t + δ)) (survivalFun_le_one μ (t + δ)))
    (denom_survivalFun_pos hβ0 (survivalFun_nonneg μ s) (survivalFun_le_one μ s))
  have hden_cd := mul_pos
    (denom_survivalFun_pos hβ0 (survivalFun_nonneg μ (s + δ)) (survivalFun_le_one μ (s + δ)))
    (denom_survivalFun_pos hβ0 (survivalFun_nonneg μ t) (survivalFun_le_one μ t))
  rw [div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ hden_cd hden_ab]
  have hdfr : c * d ≤ a * b := survivalFun_mul_le_add_mul μ hs hst hδ
  have hbc : c ≤ b := antitone_survivalFun μ (le_add_of_nonneg_right hδ)
  have hbd : d ≤ b := antitone_survivalFun μ hst
  have hcross_nonpos : c * d * (1 - a - b) - a * b * (1 - c - d) ≤ 0 := by
    rw [show c * d * (1 - a - b) - a * b * (1 - c - d) =
      (1 - b) * (c * d - a * b) - a * (b - c) * (b - d) by ring]
    linarith [mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (survivalFun_le_one μ s)) (sub_nonpos.mpr hdfr),
      mul_nonneg (mul_nonneg (survivalFun_nonneg μ (t + δ)) (sub_nonneg.mpr hbc))
        (sub_nonneg.mpr hbd)]
  have hid : c * d * ((β + (1 - β) * a) * (β + (1 - β) * b)) -
      a * b * ((β + (1 - β) * c) * (β + (1 - β) * d)) =
      β * ((c * d - a * b) + (β - 1) * (c * d * (1 - a - b) - a * b * (1 - c - d))) := by ring
  linarith [mul_nonpos_of_nonneg_of_nonpos hβ0.le
    (add_nonpos (sub_nonpos.mpr hdfr)
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hβ) hcross_nonpos))]

/-- Theorem 3.3(3) (`thm:classes`): if `μ` is `IsIOR`, `0 < β`, and `1 ≤ θ`, then
`oMoMeasure μ β θ` is also `IsIOR`. -/
theorem isIOR_oMoMeasure (μ : Measure ℝ) [IsIOR μ]
    {β θ : ℝ} (hβ : 0 < β) (hθ : 1 ≤ θ) :
    IsIOR (oMoMeasure μ β θ hβ (zero_lt_one.trans_le hθ)) := by
  have hθ0 : 0 < θ := zero_lt_one.trans_le hθ
  rw [isIOR_iff]
  have hdom : {t : ℝ | 0 ≤ t ∧ 0 < survivalFun (oMoMeasure μ β θ hβ hθ0) t} =
      {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t} := by
    ext t
    simp only [Set.mem_ofPred_eq, survivalFun_oMoMeasure,
      div_pos_iff_of_pos_right (oMoCdf_denom_pos μ hβ θ t)]
    exact and_congr_right fun _ ↦
      ⟨fun h ↦ lt_of_le_of_ne (survivalFun_nonneg μ t)
        fun h0 ↦ by rw [← h0, Real.zero_rpow hθ0.ne'] at h; exact lt_irrefl 0 h,
        fun h ↦ Real.rpow_pos_of_pos h θ⟩
  rw [hdom]
  have hior := convexOn_oddsFun_of_isIOR μ
  refine ⟨hior.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [oddsFun_oMoMeasure, smul_eq_mul]
  have hconv_odds : oddsFun μ (a * x + b * y) ≤ a * oddsFun μ x + b * oddsFun μ y := by
    simpa only [smul_eq_mul] using hior.2 hx hy ha hb hab
  have hrpow_mono := Real.rpow_le_rpow (oddsFun_nonneg μ _) hconv_odds hθ0.le
  have hrpow_conv : (a * oddsFun μ x + b * oddsFun μ y) ^ θ ≤
      a * oddsFun μ x ^ θ + b * oddsFun μ y ^ θ := by
    simpa only [smul_eq_mul] using
      (convexOn_rpow hθ).2 (oddsFun_nonneg μ x) (oddsFun_nonneg μ y) ha hb hab
  linarith [mul_le_mul_of_nonneg_left (hrpow_mono.trans hrpow_conv) hβ.le]

private theorem openOddsDomain_oMoMeasure (μ : Measure ℝ) (β θ : ℝ)
    (hβ : 0 < β) (hθ : 0 < θ) :
    openOddsDomain (oMoMeasure μ β θ hβ hθ) = openOddsDomain μ := by
  ext x
  simp only [openOddsDomain_def, Set.mem_ofPred_eq, cdf_oMoMeasure, oMoCdf_pos_iff μ hβ hθ x,
    survivalFun_oMoMeasure, div_pos_iff_of_pos_right (oMoCdf_denom_pos μ hβ θ x)]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ lt_of_le_of_ne (survivalFun_nonneg μ x)
      fun h0 ↦ by rw [← h0, Real.zero_rpow hθ.ne'] at h; exact lt_irrefl 0 h,
      fun h ↦ Real.rpow_pos_of_pos h θ⟩

/-- Preservation of `IsLogOddsConvex` under the oMO transformation for all `0 < β` and `0 < θ`. -/
theorem isLogOddsConvex_oMoMeasure (μ : Measure ℝ) [IsLogOddsConvex μ]
    (β θ : ℝ) (hβ : 0 < β) (hθ : 0 < θ) :
    IsLogOddsConvex (oMoMeasure μ β θ hβ hθ) := by
  rw [isLogOddsConvex_iff, openOddsDomain_oMoMeasure]
  have hconv := IsLogOddsConvex.convexOn_log_oddsFun (μ := μ)
  refine ((convexOn_const (Real.log β) hconv.1).add (hconv.smul hθ.le)).congr fun x hx ↦ ?_
  have hodds : 0 < oddsFun μ x := by rw [oddsFun_apply]; exact div_pos hx.1 hx.2
  simp only [Pi.add_apply, smul_eq_mul]
  rw [oddsFun_oMoMeasure, Real.log_mul hβ.ne' (Real.rpow_pos_of_pos hodds θ).ne',
    Real.log_rpow hodds θ]

/-- Preservation of `IsLogOddsConcave` under the oMO transformation for all `0 < β` and `0 < θ`.
-/
theorem isLogOddsConcave_oMoMeasure (μ : Measure ℝ) [IsLogOddsConcave μ]
    (β θ : ℝ) (hβ : 0 < β) (hθ : 0 < θ) :
    IsLogOddsConcave (oMoMeasure μ β θ hβ hθ) := by
  rw [isLogOddsConcave_iff, openOddsDomain_oMoMeasure]
  have hconc := IsLogOddsConcave.concaveOn_log_oddsFun (μ := μ)
  refine ((concaveOn_const (Real.log β) hconc.1).add (hconc.smul hθ.le)).congr fun x hx ↦ ?_
  have hodds : 0 < oddsFun μ x := by rw [oddsFun_apply]; exact div_pos hx.1 hx.2
  simp only [Pi.add_apply, smul_eq_mul]
  rw [oddsFun_oMoMeasure, Real.log_mul hβ.ne' (Real.rpow_pos_of_pos hodds θ).ne',
    Real.log_rpow hodds θ]

/-- Concrete non-vacuous witnesses for `IsLogOddsConvex` and `IsLogOddsConcave` under
`oMoMeasure` (showing `oMoMeasure stdLogisticMeasure 2 3` is `IsLogOddsConvex` while
`oMoMeasure stdLogLogisticMeasure 2 3` is `IsLogOddsConcave` and `¬ IsLogOddsConvex`). -/
theorem isLogOdds_oMoMeasure_witnesses :
    IsLogOddsConvex (oMoMeasure stdLogisticMeasure 2 3 two_pos (by norm_num)) ∧
      IsLogOddsConcave (oMoMeasure stdLogLogisticMeasure 2 3 two_pos (by norm_num)) ∧
      ¬ IsLogOddsConvex (oMoMeasure stdLogLogisticMeasure 2 3 two_pos (by norm_num)) := by
  refine ⟨isLogOddsConvex_oMoMeasure stdLogisticMeasure 2 3 two_pos (by norm_num),
    isLogOddsConcave_oMoMeasure stdLogLogisticMeasure 2 3 two_pos (by norm_num), fun h ↦ ?_⟩
  have hconv := (isLogOddsConvex_iff.mp h).2
  rw [openOddsDomain_oMoMeasure, openOddsDomain_stdLogLogisticMeasure] at hconv
  have hmid := hconv (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (3 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, oddsFun_oMoMeasure] at hmid
  rw [show (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 3 = 2 by norm_num,
    oddsFun_stdLogLogisticMeasure (by norm_num), oddsFun_stdLogLogisticMeasure (by norm_num),
    oddsFun_stdLogLogisticMeasure (by norm_num),
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast,
    Real.rpow_natCast] at hmid
  norm_num at hmid
  have hlog : Real.log ((16 : ℝ) ^ (2 : ℕ)) ≤ Real.log (2 * 54) := by
    rw [Real.log_pow, Real.log_mul (by norm_num) (by norm_num)]; push_cast; linarith
  exact absurd ((Real.log_le_log_iff (by norm_num) (by norm_num)).mp hlog) (by norm_num)

end ConvexityAndAging

/-! ### Theorem 3.4 and Corollary 3.5: likelihood-ratio, hazard-rate, and stochastic orders -/

section StochasticOrdersAndBounds

private theorem oMoDensity_one_eq (μ : Measure ℝ) (f : ℝ → ℝ) (β x : ℝ) :
    oMoDensity μ f β 1 x = β * f x / (β * cdf μ x + survivalFun μ x) ^ 2 := by
  simp [oMoDensity_apply]

private theorem oMoCdf_one_denom_pos (μ : Measure ℝ) {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    0 < β * cdf μ x + survivalFun μ x := by
  simpa using oMoCdf_denom_pos μ hβ 1 x

private theorem measurable_oMoDensity (μ : Measure ℝ) {f : ℝ → ℝ} (hf : Measurable f)
    (β θ : ℝ) : Measurable (oMoDensity μ f β θ) := by
  have hF : Measurable (fun x : ℝ ↦ cdf μ x) := (monotone_cdf μ).measurable
  have hS : Measurable (survivalFun μ) := measurable_survivalFun μ
  rw [show oMoDensity μ f β θ = fun x ↦
      β * θ * f x * (cdf μ x ^ (θ - 1) * survivalFun μ x ^ (θ - 1)) /
        (β * cdf μ x ^ θ + survivalFun μ x ^ θ) ^ 2 from rfl]
  exact ((measurable_const.mul hf).mul
    (((by fun_prop : Measurable fun t : ℝ ↦ t ^ (θ - 1)).comp hF).mul
      ((by fun_prop : Measurable fun t : ℝ ↦ t ^ (θ - 1)).comp hS))).div
    (((measurable_const.mul ((by fun_prop : Measurable fun t : ℝ ↦ t ^ θ).comp hF)).add
      ((by fun_prop : Measurable fun t : ℝ ↦ t ^ θ).comp hS)).pow_const 2)

private theorem measurable_oMoDensity_one (μ : Measure ℝ) {f : ℝ → ℝ} (hf : Measurable f)
    (β : ℝ) : Measurable (oMoDensity μ f β 1) :=
  measurable_oMoDensity μ hf β 1

/-- Theorem 3.4(1) (`thm:lr`): if `0 < β ≤ 1` and `0 ≤ f x` everywhere, then `f` is
likelihood-ratio dominated by `oMoDensity μ f β 1`. -/
theorem isLikelihoodRatioDominated_oMoDensity_of_le_one (μ : Measure ℝ) {f : ℝ → ℝ}
    {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hf : ∀ x : ℝ, 0 ≤ f x) :
    IsLikelihoodRatioDominated f (oMoDensity μ f β 1) := by
  refine isLikelihoodRatioDominated_iff.mpr
    ⟨hf, fun x ↦ oMoDensity_nonneg μ hβ.le zero_le_one (hf x), fun x y hxy ↦ ?_⟩
  rw [oMoDensity_one_eq, oMoDensity_one_eq]
  have hDx := oMoCdf_one_denom_pos μ hβ x
  have hDy := oMoCdf_one_denom_pos μ hβ y
  rw [mul_div_assoc', mul_div_assoc',
    div_le_div_iff₀ (sq_pos_of_pos hDx) (sq_pos_of_pos hDy)]
  have hsub : (β * cdf μ x + survivalFun μ x) - (β * cdf μ y + survivalFun μ y) =
      (1 - β) * (cdf μ y - cdf μ x) := by rw [survivalFun_def, survivalFun_def]; ring
  have hdiff_sq : 0 ≤ (β * cdf μ x + survivalFun μ x) ^ 2 -
      (β * cdf μ y + survivalFun μ y) ^ 2 := by
    rw [sq_sub_sq, hsub]
    exact mul_nonneg (add_pos hDx hDy).le
      (mul_nonneg (sub_nonneg.mpr hβ1) (sub_nonneg.mpr (monotone_cdf μ hxy)))
  linarith [mul_nonneg (mul_nonneg (mul_nonneg hβ.le (hf x)) (hf y)) hdiff_sq]

/-- Theorem 3.4(2) (`thm:lr`): if `1 ≤ β` and `0 ≤ f x` everywhere, then `oMoDensity μ f β 1`
is likelihood-ratio dominated by `f`. -/
theorem isLikelihoodRatioDominated_oMoDensity_of_one_le (μ : Measure ℝ) {f : ℝ → ℝ}
    {β : ℝ} (hβ : 1 ≤ β) (hf : ∀ x : ℝ, 0 ≤ f x) :
    IsLikelihoodRatioDominated (oMoDensity μ f β 1) f := by
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ
  refine isLikelihoodRatioDominated_iff.mpr
    ⟨fun x ↦ oMoDensity_nonneg μ hβ0.le zero_le_one (hf x), hf, fun x y hxy ↦ ?_⟩
  rw [oMoDensity_one_eq, oMoDensity_one_eq]
  have hDx := oMoCdf_one_denom_pos μ hβ0 x
  have hDy := oMoCdf_one_denom_pos μ hβ0 y
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_le_div_iff₀ (sq_pos_of_pos hDy) (sq_pos_of_pos hDx)]
  have hsub : (β * cdf μ y + survivalFun μ y) - (β * cdf μ x + survivalFun μ x) =
      (β - 1) * (cdf μ y - cdf μ x) := by rw [survivalFun_def, survivalFun_def]; ring
  have hdiff_sq : 0 ≤ (β * cdf μ y + survivalFun μ y) ^ 2 -
      (β * cdf μ x + survivalFun μ x) ^ 2 := by
    rw [sq_sub_sq, hsub]
    exact mul_nonneg (add_pos hDy hDx).le
      (mul_nonneg (sub_nonneg.mpr hβ) (sub_nonneg.mpr (monotone_cdf μ hxy)))
  linarith [mul_nonneg (mul_nonneg (mul_nonneg hβ0.le (hf x)) (hf y)) hdiff_sq]

private theorem oMo_one_denom_sub (μ : Measure ℝ) (β s t : ℝ) :
    (β * cdf μ t + survivalFun μ t) - (β * cdf μ s + survivalFun μ s) =
      (β - 1) * (cdf μ t - cdf μ s) := by
  rw [survivalFun_def, survivalFun_def]; ring

/-- Corollary 3.5(1) (`cor:hr+`, reversed hazard rate): for any probability measure `μ` and
`0 < β ≤ 1`, `RevHazardRateLe μ (oMoMeasure μ β 1)`. -/
theorem revHazardRateLe_oMoMeasure_of_le_one (μ : Measure ℝ)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) :
    RevHazardRateLe μ (oMoMeasure μ β 1 hβ one_pos) := by
  rw [revHazardRateLe_iff]
  intro s t hst
  simp only [cdf_oMoMeasure, oMoCdf_apply, Real.rpow_one]
  rw [mul_div_assoc', mul_div_assoc',
    div_le_div_iff₀ (oMoCdf_one_denom_pos μ hβ s) (oMoCdf_one_denom_pos μ hβ t)]
  linarith [mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg hβ.le (cdf_nonneg μ s)) (cdf_nonneg μ t))
    ((oMo_one_denom_sub μ β s t) ▸ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hβ1)
      (sub_nonneg.mpr (monotone_cdf μ hst)))]

/-- Corollary 3.5(1) (`cor:hr+`, hazard rate): for any probability measure `μ` and `0 < β ≤ 1`,
`HazardRateLe μ (oMoMeasure μ β 1)`. -/
theorem hazardRateLe_oMoMeasure_of_le_one (μ : Measure ℝ)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) :
    HazardRateLe μ (oMoMeasure μ β 1 hβ one_pos) := by
  rw [hazardRateLe_iff]
  intro s t _ hst
  simp only [survivalFun_oMoMeasure, Real.rpow_one]
  rw [mul_div_assoc', mul_div_assoc',
    div_le_div_iff₀ (oMoCdf_one_denom_pos μ hβ s) (oMoCdf_one_denom_pos μ hβ t)]
  linarith [mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (survivalFun_nonneg μ t) (survivalFun_nonneg μ s))
    ((oMo_one_denom_sub μ β s t) ▸ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hβ1)
      (sub_nonneg.mpr (monotone_cdf μ hst)))]

/-- Corollary 3.5(1) (`cor:hr+`, usual stochastic order): for any probability measure `μ` and
`0 < β ≤ 1`, `StochOrderLe μ (oMoMeasure μ β 1)`. -/
theorem stochOrderLe_oMoMeasure_of_le_one (μ : Measure ℝ)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) :
    StochOrderLe μ (oMoMeasure μ β 1 hβ one_pos) :=
  stochOrderLe_of_revHazardRateLe (revHazardRateLe_oMoMeasure_of_le_one μ hβ hβ1)

/-- Corollary 3.5(1) (`cor:hr+`): for any probability measure `μ` and `0 < β ≤ 1`,
`μ ≤_rh G_{β,1}`, `μ ≤_hr G_{β,1}`, and `μ ≤_st G_{β,1}`. -/
theorem orders_oMoMeasure_of_le_one (μ : Measure ℝ)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) :
    RevHazardRateLe μ (oMoMeasure μ β 1 hβ one_pos) ∧
      HazardRateLe μ (oMoMeasure μ β 1 hβ one_pos) ∧
      StochOrderLe μ (oMoMeasure μ β 1 hβ one_pos) :=
  ⟨revHazardRateLe_oMoMeasure_of_le_one μ hβ hβ1,
    hazardRateLe_oMoMeasure_of_le_one μ hβ hβ1,
    stochOrderLe_oMoMeasure_of_le_one μ hβ hβ1⟩

/-- Corollary 3.5(2) (`cor:hr+`, reversed hazard rate): for any probability measure `μ` and
`1 ≤ β`, `RevHazardRateLe (oMoMeasure μ β 1) μ`. -/
theorem revHazardRateLe_oMoMeasure_of_one_le (μ : Measure ℝ)
    {β : ℝ} (hβ : 1 ≤ β) :
    RevHazardRateLe (oMoMeasure μ β 1 (zero_lt_one.trans_le hβ) one_pos) μ := by
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ
  rw [revHazardRateLe_iff]
  intro s t hst
  simp only [cdf_oMoMeasure, oMoCdf_apply, Real.rpow_one]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_le_div_iff₀ (oMoCdf_one_denom_pos μ hβ0 t) (oMoCdf_one_denom_pos μ hβ0 s)]
  linarith [mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg (mul_nonneg hβ0.le (cdf_nonneg μ s)) (cdf_nonneg μ t)))
    ((oMo_one_denom_sub μ β s t) ▸ mul_nonneg (sub_nonneg.mpr hβ)
      (sub_nonneg.mpr (monotone_cdf μ hst)))]

/-- Corollary 3.5(2) (`cor:hr+`, hazard rate): for any probability measure `μ` and `1 ≤ β`,
`HazardRateLe (oMoMeasure μ β 1) μ`. -/
theorem hazardRateLe_oMoMeasure_of_one_le (μ : Measure ℝ)
    {β : ℝ} (hβ : 1 ≤ β) :
    HazardRateLe (oMoMeasure μ β 1 (zero_lt_one.trans_le hβ) one_pos) μ := by
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ
  rw [hazardRateLe_iff]
  intro s t _ hst
  simp only [survivalFun_oMoMeasure, Real.rpow_one]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_le_div_iff₀ (oMoCdf_one_denom_pos μ hβ0 t) (oMoCdf_one_denom_pos μ hβ0 s)]
  linarith [mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg (survivalFun_nonneg μ t) (survivalFun_nonneg μ s)))
    ((oMo_one_denom_sub μ β s t) ▸ mul_nonneg (sub_nonneg.mpr hβ)
      (sub_nonneg.mpr (monotone_cdf μ hst)))]

/-- Corollary 3.5(2) (`cor:hr+`, usual stochastic order): for any probability measure `μ` and
`1 ≤ β`, `StochOrderLe (oMoMeasure μ β 1) μ`. -/
theorem stochOrderLe_oMoMeasure_of_one_le (μ : Measure ℝ)
    {β : ℝ} (hβ : 1 ≤ β) :
    StochOrderLe (oMoMeasure μ β 1 (zero_lt_one.trans_le hβ) one_pos) μ :=
  stochOrderLe_of_revHazardRateLe (revHazardRateLe_oMoMeasure_of_one_le μ hβ)

/-- Corollary 3.5(2) (`cor:hr+`): for any probability measure `μ` and `1 ≤ β`,
`G_{β,1} ≤_rh μ`, `G_{β,1} ≤_hr μ`, and `G_{β,1} ≤_st μ`. -/
theorem orders_oMoMeasure_of_one_le (μ : Measure ℝ)
    {β : ℝ} (hβ : 1 ≤ β) :
    RevHazardRateLe (oMoMeasure μ β 1 (zero_lt_one.trans_le hβ) one_pos) μ ∧
      HazardRateLe (oMoMeasure μ β 1 (zero_lt_one.trans_le hβ) one_pos) μ ∧
      StochOrderLe (oMoMeasure μ β 1 (zero_lt_one.trans_le hβ) one_pos) μ :=
  ⟨revHazardRateLe_oMoMeasure_of_one_le μ hβ,
    hazardRateLe_oMoMeasure_of_one_le μ hβ,
    stochOrderLe_oMoMeasure_of_one_le μ hβ⟩

/-- Density-based derivation of Corollary 3.5(1) (`cor:hr+`) via Theorem 3.4
(`IsLikelihoodRatioDominated`) when `μ` has measurable nonnegative density `f` continuous on its
open CDF domain. -/
theorem orders_oMoMeasure_withDensity_of_le_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hf_meas : Measurable f) (hf_nn : ∀ x : ℝ, 0 ≤ f x)
    (hf_cont : ContinuousOn f {y : ℝ | 0 < cdf μ y ∧ cdf μ y < 1})
    {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) :
    RevHazardRateLe μ (oMoMeasure μ β 1 hβ one_pos) ∧
      HazardRateLe μ (oMoMeasure μ β 1 hβ one_pos) ∧
      StochOrderLe μ (oMoMeasure μ β 1 hβ one_pos) := by
  have hG := oMoMeasure_eq_withDensity hμ hf_meas hf_nn hf_cont hβ one_pos
  have hg_meas := measurable_oMoDensity_one μ hf_meas β
  let _ : IsProbabilityMeasure (volume.withDensity fun x ↦
      ENNReal.ofReal (oMoDensity μ f β 1 x)) := hG ▸ inferInstance
  let _ : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :=
    hμ ▸ inferInstance
  have hlr := isLikelihoodRatioDominated_oMoDensity_of_le_one μ hβ hβ1 hf_nn
  exact ⟨by simpa only [← hμ, ← hG] using hlr.revHazardRateLe_withDensity hf_meas hg_meas,
    by simpa only [← hμ, ← hG] using hlr.hazardRateLe_withDensity hf_meas hg_meas,
    by simpa only [← hμ, ← hG] using hlr.stochOrderLe_withDensity hf_meas hg_meas⟩

/-- Density-based derivation of Corollary 3.5(2) (`cor:hr+`) via Theorem 3.4
(`IsLikelihoodRatioDominated`) when `μ` has measurable nonnegative density `f` continuous on its
open CDF domain. -/
theorem orders_oMoMeasure_withDensity_of_one_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hf_meas : Measurable f) (hf_nn : ∀ x : ℝ, 0 ≤ f x)
    (hf_cont : ContinuousOn f {y : ℝ | 0 < cdf μ y ∧ cdf μ y < 1})
    {β : ℝ} (hβ : 1 ≤ β) :
    RevHazardRateLe (oMoMeasure μ β 1 (zero_lt_one.trans_le hβ) one_pos) μ ∧
      HazardRateLe (oMoMeasure μ β 1 (zero_lt_one.trans_le hβ) one_pos) μ ∧
      StochOrderLe (oMoMeasure μ β 1 (zero_lt_one.trans_le hβ) one_pos) μ := by
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ
  have hG := oMoMeasure_eq_withDensity hμ hf_meas hf_nn hf_cont hβ0 one_pos
  have hg_meas := measurable_oMoDensity_one μ hf_meas β
  let _ : IsProbabilityMeasure (volume.withDensity fun x ↦
      ENNReal.ofReal (oMoDensity μ f β 1 x)) := hG ▸ inferInstance
  let _ : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :=
    hμ ▸ inferInstance
  have hlr := isLikelihoodRatioDominated_oMoDensity_of_one_le μ hβ hf_nn
  exact ⟨by simpa only [← hμ, ← hG] using hlr.revHazardRateLe_withDensity hg_meas hf_meas,
    by simpa only [← hμ, ← hG] using hlr.hazardRateLe_withDensity hg_meas hf_meas,
    by simpa only [← hμ, ← hG] using hlr.stochOrderLe_withDensity hg_meas hf_meas⟩

/-- Explicit hazard-rate bounds for $\theta = 1$ and $0 < \beta \le 1$:
$\beta h_F(x) \le h_{G_{\beta,1}}(x) \le h_F(x)$ for all $x \in \mathbb{R}$. -/
theorem hazardRate_oMoMeasure_bounds_of_le_one (μ : Measure ℝ)
    {f : ℝ → ℝ} {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) {x : ℝ} (hx : 0 ≤ f x) :
    β * hazardRate μ f x ≤
        hazardRate (oMoMeasure μ β 1 hβ one_pos) (oMoDensity μ f β 1) x ∧
      hazardRate (oMoMeasure μ β 1 hβ one_pos) (oMoDensity μ f β 1) x ≤
        hazardRate μ f x := by
  rcases (survivalFun_nonneg μ x).eq_or_lt with hS | hS
  · have hSG : survivalFun (oMoMeasure μ β 1 hβ one_pos) x = 0 := by
      rw [survivalFun_oMoMeasure, ← hS, Real.rpow_one, zero_div]
    simp [hazardRate_def, ← hS, hSG]
  · rw [hazardRate_oMoMeasure_one μ f β hβ hS]
    set D : ℝ := β * cdf μ x + survivalFun μ x
    have hD_pos : 0 < D := oMoCdf_one_denom_pos μ hβ x
    have hFS : cdf μ x + survivalFun μ x = 1 := by rw [survivalFun_def]; ring
    have hβ_le_D : β ≤ D := by nlinarith [mul_le_mul_of_nonneg_right hβ1 hS.le]
    have hD_le_one : D ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hβ1 (cdf_nonneg μ x)]
    have hh_nn : 0 ≤ hazardRate μ f x := hazardRate_nonneg hx
    refine ⟨(le_div_iff₀ hD_pos).mpr (by
        simpa using mul_le_mul_of_nonneg_left hD_le_one (mul_nonneg hβ.le hh_nn)),
      (div_le_iff₀ hD_pos).mpr (by rw [mul_comm (hazardRate μ f x) D]; gcongr)⟩

/-- Explicit hazard-rate bounds for $\theta = 1$ and $1 \le \beta$:
$h_F(x) \le h_{G_{\beta,1}}(x) \le \beta h_F(x)$ for all $x \in \mathbb{R}$. -/
theorem hazardRate_oMoMeasure_bounds_of_one_le (μ : Measure ℝ)
    {f : ℝ → ℝ} {β : ℝ} (hβ : 1 ≤ β) {x : ℝ} (hx : 0 ≤ f x) :
    hazardRate μ f x ≤
        hazardRate (oMoMeasure μ β 1 (zero_lt_one.trans_le hβ) one_pos)
          (oMoDensity μ f β 1) x ∧
      hazardRate (oMoMeasure μ β 1 (zero_lt_one.trans_le hβ) one_pos)
          (oMoDensity μ f β 1) x ≤
        β * hazardRate μ f x := by
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ
  rcases (survivalFun_nonneg μ x).eq_or_lt with hS | hS
  · have hSG : survivalFun (oMoMeasure μ β 1 hβ0 one_pos) x = 0 := by
      rw [survivalFun_oMoMeasure, ← hS, Real.rpow_one, zero_div]
    simp [hazardRate_def, ← hS, hSG]
  · rw [hazardRate_oMoMeasure_one μ f β hβ0 hS]
    set D : ℝ := β * cdf μ x + survivalFun μ x
    have hD_pos : 0 < D := by simpa [D] using oMoCdf_denom_pos μ hβ0 1 x
    have hFS : cdf μ x + survivalFun μ x = 1 := by rw [survivalFun_def]; ring
    have hone_le_D : 1 ≤ D := by nlinarith [mul_le_mul_of_nonneg_right hβ (cdf_nonneg μ x)]
    have hD_le_β : D ≤ β := by nlinarith [mul_le_mul_of_nonneg_right hβ hS.le]
    have hh_nn : 0 ≤ hazardRate μ f x := hazardRate_nonneg hx
    refine ⟨(le_div_iff₀ hD_pos).mpr (by rw [mul_comm]; gcongr),
      (div_le_iff₀ hD_pos).mpr (by
        simpa using mul_le_mul_of_nonneg_left hone_le_D (mul_nonneg hβ0.le hh_nn))⟩

/-- Counterexample to `LiteralRevHazardRateLe` for Corollary 3.5(1) (`cor:hr+`): for the unit
exponential baseline `stdExpMeasure` and $\beta = 1/2$, standard `RevHazardRateLe` holds,
whereas `LiteralRevHazardRateLe` fails at $x = 1$. -/
theorem not_literalRevHazardRateLe_oMoMeasure_stdExp :
    RevHazardRateLe stdExpMeasure
        (oMoMeasure stdExpMeasure (1 / 2) 1 (by norm_num) one_pos) ∧
      ¬ LiteralRevHazardRateLe stdExpMeasure
        (oMoMeasure stdExpMeasure (1 / 2) 1 (by norm_num) one_pos)
        (exponentialPDFReal 1) (oMoDensity stdExpMeasure (exponentialPDFReal 1) (1 / 2) 1) := by
  refine ⟨revHazardRateLe_oMoMeasure_of_le_one stdExpMeasure (by norm_num) (by norm_num),
    fun h ↦ ?_⟩
  have h1 := h 1
  rw [ProbabilityTheory.revHazardRate_def, ProbabilityTheory.revHazardRate_def, cdf_oMoMeasure,
    oMoCdf_apply, oMoDensity_apply, cdf_stdExpMeasure_of_nonneg zero_le_one,
    survivalFun_stdExpMeasure_of_nonneg zero_le_one,
    show exponentialPDFReal 1 1 = Real.exp (-1) from by rw [exponentialPDFReal, gammaPDFReal]; simp]
    at h1
  simp only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one] at h1
  set e : ℝ := Real.exp (-1)
  have he_pos : 0 < e := Real.exp_pos (-1)
  have he_lt : e < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hden1 : 0 < (1 / 2 : ℝ) * (1 - e) + e := by linarith
  have hden2 : 0 < 1 - e := by linarith
  have h1' : e / (((1 / 2 : ℝ) * (1 - e) + e) * (1 - e)) ≤ e / (1 - e) :=
    (le_of_eq (by field_simp [hden1.ne', hden2.ne'])).trans h1
  rw [div_le_div_iff₀ (mul_pos hden1 hden2) hden2] at h1'
  nlinarith [mul_pos he_pos (sq_pos_of_pos hden2)]

end StochasticOrdersAndBounds

/-! ### Corollary 3.6: incomparability for `θ ≠ 1` -/

section Incomparability

private theorem exists_rpow_gt_of_pos {β p : ℝ} (hp : 0 < p) : ∃ r > 0, β < r ^ p := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hp
  obtain ⟨k, hk⟩ := exists_nat_gt β
  set m : ℕ := n + 1
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hmp : 1 ≤ (m : ℝ) * p := by
    rw [← div_le_iff₀' hm_pos]; exact (by simpa [m] using hn : 1 / (m : ℝ) < p).le
  refine ⟨(2 : ℝ) ^ (k * m), by positivity, ?_⟩
  have hpow_le : (2 : ℝ) ^ (k : ℝ) ≤ ((2 : ℝ) ^ (k * m)) ^ p := by
    rw [← Real.rpow_natCast (2 : ℝ) (k * m), ← Real.rpow_mul (by norm_num), Nat.cast_mul, mul_assoc]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (le_mul_of_one_le_right (Nat.cast_nonneg k) hmp)
  have hk2 : (k : ℝ) < (2 : ℝ) ^ (k : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast Nat.lt_two_pow_self
  linarith

private theorem exists_rpow_gt_and_lt {β p : ℝ} (hβ : 0 < β) (hp : p ≠ 0) :
    (∃ r > 0, β < r ^ p) ∧ (∃ r > 0, r ^ p < β) := by
  rcases hp.lt_or_gt with hp_neg | hp_pos
  · obtain ⟨r₁, hr₁, hlt₁⟩ := exists_rpow_gt_of_pos (β := β) (neg_pos.mpr hp_neg)
    obtain ⟨r₂, hr₂, hlt₂⟩ := exists_rpow_gt_of_pos (β := β⁻¹) (neg_pos.mpr hp_neg)
    refine ⟨⟨r₁⁻¹, inv_pos.mpr hr₁, ?_⟩, ⟨r₂, hr₂, ?_⟩⟩
    · rwa [Real.inv_rpow hr₁.le, ← Real.rpow_neg hr₁.le]
    · rw [show r₂ ^ p = (r₂ ^ (-p))⁻¹ by rw [Real.rpow_neg hr₂.le, inv_inv], ← inv_inv β]
      exact inv_strictAnti₀ (inv_pos.mpr hβ) hlt₂
  · obtain ⟨r₁, hr₁, hlt₁⟩ := exists_rpow_gt_of_pos (β := β) hp_pos
    obtain ⟨r₂, hr₂, hlt₂⟩ := exists_rpow_gt_of_pos (β := β⁻¹) hp_pos
    refine ⟨⟨r₁, hr₁, hlt₁⟩, ⟨r₂⁻¹, inv_pos.mpr hr₂, ?_⟩⟩
    rw [Real.inv_rpow hr₂.le, ← inv_inv β]
    exact inv_strictAnti₀ (inv_pos.mpr hβ) hlt₂

private theorem exists_cdf_eq_of_continuous {μ : Measure ℝ}
    (hcont : Continuous (cdf μ)) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    ∃ x : ℝ, cdf μ x = u := by
  obtain ⟨a, ha⟩ := eventually_atBot.mp
    ((tendsto_cdf_atBot μ).eventually (eventually_lt_nhds hu0))
  obtain ⟨b, hb⟩ := eventually_atTop.mp
    ((tendsto_cdf_atTop μ).eventually (eventually_gt_nhds hu1))
  have hab : a ≤ b := le_of_not_gt fun hba ↦
    by linarith [monotone_cdf μ hba.le, ha a le_rfl, hb b le_rfl]
  obtain ⟨x, _, hx⟩ :=
    intermediate_value_Icc hab hcont.continuousOn ⟨(ha a le_rfl).le, (hb b le_rfl).le⟩
  exact ⟨x, hx⟩

private theorem survivalFun_oMoMeasure_sub_eq (μ : Measure ℝ)
    {β θ r x : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hr : 0 < r) (hx : cdf μ x = 1 / (r + 1)) :
    survivalFun (oMoMeasure μ β θ hβ hθ) x - survivalFun μ x =
      (cdf μ x ^ θ * survivalFun μ x / (β * cdf μ x ^ θ + survivalFun μ x ^ θ)) *
        (r ^ (θ - 1) - β) := by
  let u : ℝ := cdf μ x
  let s : ℝ := survivalFun μ x
  have hu : 0 < u := by dsimp only [u]; rw [hx]; positivity
  have hs_eq : s = r / (r + 1) := by dsimp only [s]; rw [survivalFun_def, hx]; field_simp; ring
  have hs : 0 < s := by rw [hs_eq]; positivity
  have hr_eq : r = s / u := by dsimp only [u]; rw [hs_eq, hx]; field_simp
  have hs_pow : s ^ θ = s * s ^ (θ - 1) := by rw [Real.rpow_sub_one hs.ne' θ]; field_simp
  have hu_pow : u = u ^ θ * u ^ (1 - θ) := by rw [← Real.rpow_add hu]; simp
  have hr_pow : r ^ (θ - 1) = s ^ (θ - 1) * u ^ (1 - θ) := by
    rw [hr_eq, Real.div_rpow hs.le hu.le, div_eq_mul_inv, ← Real.rpow_neg hu.le, neg_sub]
  have hden : β * u ^ θ + s ^ θ ≠ 0 := (oMoCdf_denom_pos μ hβ θ x).ne'
  rw [survivalFun_oMoMeasure]
  change s ^ θ / (β * u ^ θ + s ^ θ) - s =
    (u ^ θ * s / (β * u ^ θ + s ^ θ)) * (r ^ (θ - 1) - β)
  have h1 : s ^ θ / (β * u ^ θ + s ^ θ) - s =
      (u * s ^ θ - β * u ^ θ * s) / (β * u ^ θ + s ^ θ) := by
    have h1_u : 1 - s = u := by dsimp only [u, s]; rw [survivalFun_def, sub_sub_cancel]
    rw [div_sub' hden]; congr 1
    calc s ^ θ - (β * u ^ θ + s ^ θ) * s = (1 - s) * s ^ θ - β * u ^ θ * s := by ring
      _ = u * s ^ θ - β * u ^ θ * s := by rw [h1_u]
  rw [h1, div_mul_eq_mul_div]; congr 1
  calc u * s ^ θ - β * u ^ θ * s
      = (u ^ θ * u ^ (1 - θ)) * (s * s ^ (θ - 1)) - β * u ^ θ * s := by rw [← hs_pow, ← hu_pow]
    _ = u ^ θ * s * (s ^ (θ - 1) * u ^ (1 - θ) - β) := by ring
    _ = u ^ θ * s * (r ^ (θ - 1) - β) := by rw [hr_pow]

/-- Corollary 3.6 (`cor:noncomp`, usual stochastic order): if `cdf μ` is continuous, `0 < β`,
`0 < θ`, and `θ ≠ 1`, then `μ` and `oMoMeasure μ β θ` are incomparable under `StochOrderLe`. -/
theorem not_stochOrderLe_oMoMeasure (μ : Measure ℝ)
    (hcont : Continuous (cdf μ)) {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hθ1 : θ ≠ 1) :
    ¬ StochOrderLe μ (oMoMeasure μ β θ hβ hθ) ∧
      ¬ StochOrderLe (oMoMeasure μ β θ hβ hθ) μ := by
  obtain ⟨⟨r₁, hr₁, hgt⟩, ⟨r₂, hr₂, hlt⟩⟩ := exists_rpow_gt_and_lt hβ (sub_ne_zero.mpr hθ1)
  have hu₁0 : (0 : ℝ) < 1 / (r₁ + 1) := by positivity
  have hu₁1 : (1 / (r₁ + 1) : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hu₂0 : (0 : ℝ) < 1 / (r₂ + 1) := by positivity
  have hu₂1 : (1 / (r₂ + 1) : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  obtain ⟨x₁, hx₁⟩ := exists_cdf_eq_of_continuous hcont hu₁0 hu₁1
  obtain ⟨x₂, hx₂⟩ := exists_cdf_eq_of_continuous hcont hu₂0 hu₂1
  have hdiff₁ : 0 < survivalFun (oMoMeasure μ β θ hβ hθ) x₁ - survivalFun μ x₁ := by
    rw [survivalFun_oMoMeasure_sub_eq μ hβ hθ hr₁ hx₁]
    exact mul_pos (div_pos (mul_pos (Real.rpow_pos_of_pos (hx₁ ▸ hu₁0) θ)
      (survivalFun_pos_iff_cdf_lt_one.mpr (hx₁ ▸ hu₁1))) (oMoCdf_denom_pos μ hβ θ x₁))
      (sub_pos.mpr hgt)
  have hdiff₂ : survivalFun (oMoMeasure μ β θ hβ hθ) x₂ - survivalFun μ x₂ < 0 := by
    rw [survivalFun_oMoMeasure_sub_eq μ hβ hθ hr₂ hx₂]
    exact mul_neg_of_pos_of_neg (div_pos (mul_pos (Real.rpow_pos_of_pos (hx₂ ▸ hu₂0) θ)
      (survivalFun_pos_iff_cdf_lt_one.mpr (hx₂ ▸ hu₂1))) (oMoCdf_denom_pos μ hβ θ x₂))
      (sub_neg.mpr hlt)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [stochOrderLe_iff] at h; linarith [h x₂]
  · rw [stochOrderLe_iff] at h; linarith [h x₁]

/-- Corollary 3.6 (`cor:noncomp`, reversed hazard rate): if `cdf μ` is continuous, `0 < β`,
`0 < θ`, and `θ ≠ 1`, then `μ` and `oMoMeasure μ β θ` are incomparable under
`RevHazardRateLe`. -/
theorem not_revHazardRateLe_oMoMeasure (μ : Measure ℝ)
    (hcont : Continuous (cdf μ)) {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hθ1 : θ ≠ 1) :
    ¬ RevHazardRateLe μ (oMoMeasure μ β θ hβ hθ) ∧
      ¬ RevHazardRateLe (oMoMeasure μ β θ hβ hθ) μ :=
  ⟨fun h ↦ (not_stochOrderLe_oMoMeasure μ hcont hβ hθ hθ1).1 (stochOrderLe_of_revHazardRateLe h),
    fun h ↦ (not_stochOrderLe_oMoMeasure μ hcont hβ hθ hθ1).2 (stochOrderLe_of_revHazardRateLe h)⟩

/-- Corollary 3.6 (`cor:noncomp`, hazard rate): for any lifetime probability measure `μ` on
`[0, ∞)` with continuous CDF, `0 < β`, `0 < θ`, and `θ ≠ 1`, `μ` and `oMoMeasure μ β θ` are
incomparable under `HazardRateLe`. -/
theorem not_hazardRateLe_oMoMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hcont : Continuous (cdf μ))
    {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hθ1 : θ ≠ 1) :
    ¬ HazardRateLe μ (oMoMeasure μ β θ hβ hθ) ∧
      ¬ HazardRateLe (oMoMeasure μ β θ hβ hθ) μ := by
  let _ : NullSingletonClass μ := ⟨fun t ↦ (Measure.continuousAt_cdf_iff μ t).mp hcont.continuousAt⟩
  let _ : NullSingletonClass (oMoMeasure μ β θ hβ hθ) := ⟨fun t ↦
    (Measure.continuousAt_cdf_iff _ t).mp
      (continuous_cdf_oMoMeasure μ β θ hβ hθ hcont).continuousAt⟩
  have hIic0 : μ (Set.Iic 0) = 0 := by
    rw [show Set.Iic (0 : ℝ) = Set.Iio 0 ∪ {0} by ext y; simp [le_iff_lt_or_eq]]
    exact measure_union_null h0 (measure_singleton 0)
  have hG0 : oMoMeasure μ β θ hβ hθ (Set.Iio 0) = 0 :=
    measure_mono_null Set.Iio_subset_Iic_self (oMoMeasure_Iic_zero μ β θ hβ hθ hIic0)
  obtain ⟨hn1, hn2⟩ := not_stochOrderLe_oMoMeasure μ hcont hβ hθ hθ1
  exact ⟨fun h ↦ hn1 (stochOrderLe_of_hazardRateLe h0 hG0
      (survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0)
      (survivalFun_zero_eq_one_of_measure_Iio_eq_zero hG0) h),
    fun h ↦ hn2 (stochOrderLe_of_hazardRateLe hG0 h0
      (survivalFun_zero_eq_one_of_measure_Iio_eq_zero hG0)
      (survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0) h)⟩

/-- Corollary 3.6 (`cor:noncomp`, likelihood-ratio order): when `μ` has measurable nonnegative
density `f` continuous on its open CDF domain, `0 < β`, `0 < θ`, and `θ ≠ 1`, `f` and
`oMoDensity μ f β θ` are incomparable under `IsLikelihoodRatioDominated`. -/
theorem not_isLikelihoodRatioDominated_oMoDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hf_meas : Measurable f) (hf_nn : ∀ x : ℝ, 0 ≤ f x)
    (hf_cont : ContinuousOn f {y : ℝ | 0 < cdf μ y ∧ cdf μ y < 1})
    {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hθ1 : θ ≠ 1) :
    ¬ IsLikelihoodRatioDominated f (oMoDensity μ f β θ) ∧
      ¬ IsLikelihoodRatioDominated (oMoDensity μ f β θ) f := by
  let _ : NullSingletonClass μ := by rw [hμ]; infer_instance
  have hcont : Continuous (cdf μ) := Measure.continuous_cdf_of_noAtoms μ
  have hG := oMoMeasure_eq_withDensity hμ hf_meas hf_nn hf_cont hβ hθ
  have hg_meas := measurable_oMoDensity μ hf_meas β θ
  let _ : IsProbabilityMeasure
      (volume.withDensity fun x ↦ ENNReal.ofReal (oMoDensity μ f β θ x)) := hG ▸ inferInstance
  let _ : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :=
    hμ ▸ inferInstance
  obtain ⟨hn1, hn2⟩ := not_stochOrderLe_oMoMeasure μ hcont hβ hθ hθ1
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hst := h.stochOrderLe_withDensity hf_meas hg_meas
    rw [← hμ, ← hG] at hst; exact hn1 hst
  · have hst := h.stochOrderLe_withDensity hg_meas hf_meas
    rw [← hμ, ← hG] at hst; exact hn2 hst

end Incomparability

/-! ### Example 3.1: Prentice--Bennett Gamma baseline -/

section PrenticeExample

/-- Baseline Gamma shape parameter $a = 1.13 = 113/100$ in Example 3.1 (`ex:Prentice`). -/
@[expose] noncomputable def prenticeShape : ℝ := 113 / 100

/-- Baseline Gamma rate parameter $r = 1 / 116.6 = (1166/10)^{-1}$ in `ex:Prentice`. -/
@[expose] noncomputable def prenticeRate : ℝ := (1166 / 10)⁻¹

/-- Estimated oMO parameter $\beta = 4.4324 = 44324/10000$ in Example 3.1 (`ex:Prentice`). -/
@[expose] noncomputable def prenticeBeta : ℝ := 44324 / 10000

/-- Estimated oMO parameter $\theta = 0.6822 = 6822/10000$ in Example 3.1 (`ex:Prentice`). -/
@[expose] noncomputable def prenticeTheta : ℝ := 6822 / 10000

theorem prenticeBeta_pos : 0 < prenticeBeta := by norm_num [prenticeBeta]
theorem prenticeTheta_pos : 0 < prenticeTheta := by norm_num [prenticeTheta]

/-- Baseline $\Gamma(1.13, 116.6)$ probability measure in Example 3.1 (`ex:Prentice`). -/
@[expose] noncomputable def prenticeBaseline : Measure ℝ := gammaMeasure prenticeShape prenticeRate

/-- `prenticeBaseline` is a probability measure. -/
instance instIsProbabilityMeasurePrenticeBaseline : IsProbabilityMeasure prenticeBaseline :=
  isProbabilityMeasure_gammaMeasure (by norm_num [prenticeShape]) (by norm_num [prenticeRate])

/-- Fitted oMO probability measure for low performance status in `ex:Prentice`. -/
@[expose] noncomputable def prenticeMeasure : Measure ℝ :=
  oMoMeasure prenticeBaseline prenticeBeta prenticeTheta prenticeBeta_pos prenticeTheta_pos

/-- `prenticeMeasure` is a probability measure. -/
instance instIsProbabilityMeasurePrenticeMeasure : IsProbabilityMeasure prenticeMeasure :=
  instIsProbabilityMeasureOMoMeasure prenticeBaseline prenticeBeta prenticeTheta
    prenticeBeta_pos prenticeTheta_pos

/-- Explicit density formula for `prenticeMeasure` on `[0, ∞)` in Example 3.1 (`ex:Prentice`):
$g_{4.4324, 0.6822}(x) = 4.4324 \times 0.6822 \frac{f(x) F^{-0.3178}(x) \overline{F}^{-0.3178}(x)}
{\left(4.4324 F^{0.6822}(x) + \overline{F}^{0.6822}(x)\right)^2}$. -/
theorem prenticeDensity_eq {x : ℝ} (hx : 0 ≤ x) :
    oMoDensity prenticeBaseline (gammaPDFReal prenticeShape prenticeRate)
        prenticeBeta prenticeTheta x =
      (44324 / 10000 : ℝ) * (6822 / 10000) *
          (((1166 / 10)⁻¹ ^ (113 / 100 : ℝ) / Real.Gamma (113 / 100)) *
            x ^ (13 / 100 : ℝ) * Real.exp (-((1166 / 10)⁻¹ * x))) *
          (TauCeti.regularizedGamma (113 / 100) ((1166 / 10)⁻¹ * x) ^ (-3178 / 10000 : ℝ) *
            (1 - TauCeti.regularizedGamma (113 / 100) ((1166 / 10)⁻¹ * x)) ^
              (-3178 / 10000 : ℝ)) /
        ((44324 / 10000 : ℝ) *
            TauCeti.regularizedGamma (113 / 100) ((1166 / 10)⁻¹ * x) ^ (6822 / 10000 : ℝ) +
          (1 - TauCeti.regularizedGamma (113 / 100) ((1166 / 10)⁻¹ * x)) ^
            (6822 / 10000 : ℝ)) ^ 2 := by
  have ha : 0 < prenticeShape := by norm_num [prenticeShape]
  have hr : 0 < prenticeRate := by norm_num [prenticeRate]
  have hpdf : gammaPDFReal prenticeShape prenticeRate x =
      ((1166 / 10)⁻¹ ^ (113 / 100 : ℝ) / Real.Gamma (113 / 100)) *
        x ^ (13 / 100 : ℝ) * Real.exp (-((1166 / 10)⁻¹ * x)) := by
    rw [gammaPDFReal, ite_eq_left hx, prenticeShape, prenticeRate]; norm_num
  rw [oMoDensity_apply, survivalFun_def, prenticeBaseline,
    TauCeti.Probability.cdf_gammaMeasure_eq ha hr x, hpdf, prenticeShape, prenticeRate,
    show prenticeTheta - 1 = -3178 / 10000 by norm_num [prenticeTheta], prenticeBeta, prenticeTheta]

/-- `prenticeMeasure` has Lebesgue density `oMoDensity prenticeBaseline (gammaPDFReal ...)`. -/
theorem prenticeMeasure_eq_withDensity :
    prenticeMeasure =
      volume.withDensity fun x ↦
        ENNReal.ofReal
          (oMoDensity prenticeBaseline (gammaPDFReal prenticeShape prenticeRate)
            prenticeBeta prenticeTheta x) := by
  have ha : 0 < prenticeShape := by norm_num [prenticeShape]
  have hr : 0 < prenticeRate := by norm_num [prenticeRate]
  rw [prenticeMeasure]
  refine oMoMeasure_eq_withDensity (rfl : prenticeBaseline = volume.withDensity fun x ↦
      ENNReal.ofReal (gammaPDFReal prenticeShape prenticeRate x))
    (measurable_gammaPDFReal prenticeShape prenticeRate)
    (gammaPDFReal_nonneg ha hr) ?_ prenticeBeta_pos prenticeTheta_pos
  refine (TauCeti.Probability.continuousOn_gammaPDFReal
    prenticeShape prenticeRate).mono fun y hy ↦ ?_
  change 0 < cdf (gammaMeasure prenticeShape prenticeRate) y ∧ _ at hy
  rw [TauCeti.Probability.cdf_gammaMeasure_eq ha hr y, TauCeti.regularizedGamma_pos_iff ha] at hy
  exact (mul_pos_iff_of_pos_left hr).mp hy.1

/-- Every Gamma distribution `gammaMeasure a r` with shape `1 ≤ a` and rate `0 < r` has
increasing failure rate (`IsIFR`). -/
theorem isIFR_gammaMeasure {a r : ℝ} (ha : 1 ≤ a) (hr : 0 < r) :
    IsIFR (gammaMeasure a r) := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  let hprob : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha0 hr
  have hS_cont : ContinuousOn (survivalFun (gammaMeasure a r))
      {t : ℝ | 0 ≤ t ∧ 0 < survivalFun (gammaMeasure a r) t} := by
    rw [show survivalFun (gammaMeasure a r) = fun t ↦ 1 - cdf (gammaMeasure a r) t from
      funext (survivalFun_def _)]
    exact (continuous_const.sub
      (TauCeti.Probability.continuous_cdf_gammaMeasure ha0 hr)).continuousOn
  have hderiv : ∀ t : ℝ, 0 < t → 0 < survivalFun (gammaMeasure a r) t →
      HasDerivAt (cdf (gammaMeasure a r)) (gammaPDFReal a r t) t := fun t ht _ ↦ by
    let _ : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal
        (gammaPDFReal a r x)) := hprob
    exact TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity rfl
      (measurable_gammaPDFReal a r).aemeasurable (ae_of_all _ (gammaPDFReal_nonneg ha0 hr))
      ((TauCeti.Probability.continuousOn_gammaPDFReal a r t ht).continuousAt
        (isOpen_Ioi.mem_nhds ht))
  rw [isIFR_iff_monotoneOn_hazard hS_cont hderiv]
  intro s hs_mem t ht_mem hst
  have hs : 0 < s := hs_mem.1
  have ht : 0 < t := ht_mem.1
  set g : ℝ → ℝ → ℝ := fun u v ↦ (1 + v / u) ^ (a - 1) * Real.exp (-(r * v))
  have hg_eq : ∀ {u v : ℝ}, 0 < u → 0 < v →
      gammaPDFReal a r (u + v) = gammaPDFReal a r u * g u v := fun {u v} hu hv ↦ by
    rw [gammaPDFReal, ite_eq_left (add_pos hu hv).le, gammaPDFReal, ite_eq_left hu.le,
      show (u + v) ^ (a - 1) = u ^ (a - 1) * (1 + v / u) ^ (a - 1) by
        rw [← Real.mul_rpow hu.le (by positivity)]; congr 1; field_simp,
      show Real.exp (-(r * (u + v))) = Real.exp (-(r * u)) * Real.exp (-(r * v)) by
        rw [← Real.exp_add]; congr 1; ring]
    dsimp only [g]; ring
  have hS_eq : ∀ {u : ℝ}, 0 < u →
      survivalFun (gammaMeasure a r) u / gammaPDFReal a r u = ∫ v in Set.Ioi (0 : ℝ), g u v := by
    intro u hu
    have hS_int : survivalFun (gammaMeasure a r) u = ∫ x in Set.Ioi u, gammaPDFReal a r x := by
      rw [survivalFun_eq_measureReal_Ioi, Measure.real_def,
        show (gammaMeasure a r) (Set.Ioi u) =
            ∫⁻ x in Set.Ioi u, ENNReal.ofReal (gammaPDFReal a r x) from
          withDensity_apply _ measurableSet_Ioi,
        ← ofReal_integral_eq_lintegral_ofReal
          (TauCeti.Probability.integrable_gammaPDFReal ha0 hr).integrableOn
          (ae_restrict_of_ae (ae_of_all _ (gammaPDFReal_nonneg ha0 hr)))]
      exact ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ gammaPDFReal_nonneg ha0 hr _)
    have hshift : ∫ x in Set.Ioi u, gammaPDFReal a r x =
        ∫ v in Set.Ioi (0 : ℝ), gammaPDFReal a r (u + v) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
        ← integral_add_left_eq_self
          (fun v ↦ (Set.Ioi (0 : ℝ)).indicator (fun v ↦ gammaPDFReal a r (u + v)) v) (-u)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hx : u < x <;> simp [Set.mem_Ioi, hx, neg_add_eq_sub, sub_pos]
    rw [hS_int, hshift, setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ hg_eq hu hv,
      integral_const_mul, mul_div_cancel_left₀ _ (gammaPDFReal_pos ha0 hr hu).ne']
  have hg_int : ∀ {u : ℝ}, 0 < u → IntegrableOn (g u) (Set.Ioi (0 : ℝ)) := fun {u} hu ↦
    IntegrableOn.congr_fun (((TauCeti.Probability.integrable_gammaPDFReal ha0 hr).comp_add_left
        u).integrableOn.const_mul (gammaPDFReal a r u)⁻¹)
      (fun v hv ↦ by rw [hg_eq hu hv, inv_mul_cancel_left₀ (gammaPDFReal_pos ha0 hr hu).ne'])
      measurableSet_Ioi
  have hmono_int : survivalFun (gammaMeasure a r) t / gammaPDFReal a r t ≤
      survivalFun (gammaMeasure a r) s / gammaPDFReal a r s := by
    rw [hS_eq ht, hS_eq hs]
    refine setIntegral_mono_on (hg_int ht) (hg_int hs) measurableSet_Ioi fun v hv ↦ by
      have hv0 : 0 ≤ v := (Set.mem_Ioi.mp hv).le
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) (by gcongr) (sub_nonneg.mpr ha)) (Real.exp_pos _).le
  dsimp only
  rw [show gammaPDFReal a r s / survivalFun (gammaMeasure a r) s =
      (survivalFun (gammaMeasure a r) s / gammaPDFReal a r s)⁻¹ by field_simp,
    show gammaPDFReal a r t / survivalFun (gammaMeasure a r) t =
      (survivalFun (gammaMeasure a r) t / gammaPDFReal a r t)⁻¹ by field_simp]
  exact inv_anti₀ (div_pos ht_mem.2 (gammaPDFReal_pos ha0 hr ht)) hmono_int

/-- Every Gamma distribution `gammaMeasure a r` with shape `1 ≤ a` and rate `0 < r` has
increasing odds rate (`IsIOR`). -/
theorem isIOR_gammaMeasure {a r : ℝ} (ha : 1 ≤ a) (hr : 0 < r) : IsIOR (gammaMeasure a r) :=
  let _ := isProbabilityMeasure_gammaMeasure (zero_lt_one.trans_le ha) hr
  let _ := isIFR_gammaMeasure ha hr
  isIOR_of_isIFR

/-- The $\Gamma(1.13, 116.6)$ baseline in Example 3.1 (`ex:Prentice`) is `IsIFR`. -/
theorem isIFR_prenticeBaseline : IsIFR prenticeBaseline :=
  isIFR_gammaMeasure (by norm_num [prenticeShape]) (by norm_num [prenticeRate])

/-- The $\Gamma(1.13, 116.6)$ baseline in Example 3.1 (`ex:Prentice`) is `IsIOR`. -/
theorem isIOR_prenticeBaseline : IsIOR prenticeBaseline :=
  isIOR_gammaMeasure (by norm_num [prenticeShape]) (by norm_num [prenticeRate])

end PrenticeExample

end Papers.arxiv_2411_03828
