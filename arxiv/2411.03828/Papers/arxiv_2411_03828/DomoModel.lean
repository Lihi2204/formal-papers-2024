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

public import Papers.arxiv_2411_03828.OmoModel
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# The Distorted Odds-Marshall-Olkin (d-oMO) Model

Formalization of the definitions, special cases, density, hazard-rate factorization, and geometric
extreme stability from Section 4 (`sec:distmodel`) of *Stochastic orders and shape properties for
a new distorted proportional odds model* (`arXiv:2411.03828`, `ModPropOddsREV1_v5.tex`, lines
417–507) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_03828.dOmoCdf`, `Papers.arxiv_2411_03828.dOmoMeasure`,
  `Papers.arxiv_2411_03828.dOmoDensity`, `Papers.arxiv_2411_03828.dOmoT`,
  `Papers.arxiv_2411_03828.dOmoD`: cumulative distribution function, Borel probability measure,
  Lebesgue density, hazard-ratio multiplier $T_{\alpha,\beta,\theta}$, and auxiliary function
  $D_{\alpha,\beta,\theta}$ of the distorted odds-Marshall-Olkin family.
- `Papers.arxiv_2411_03828.oddsFun_dOmoMeasure`,
  `Papers.arxiv_2411_03828.dOmoMeasure_zero_eq_oMoMeasure`,
  `Papers.arxiv_2411_03828.survivalFun_dOmoMeasure_one_one`,
  `Papers.arxiv_2411_03828.survivalFun_dOmoMeasure_one`,
  `Papers.arxiv_2411_03828.dOmoMeasure_eq_withDensity`,
  `Papers.arxiv_2411_03828.hazardRate_dOmoMeasure`: closed-form odds, special-case
  identifications (oMO at $\alpha = 0$, PHR at $(\alpha, \beta) = (1, 1)$, MPHR at $\alpha = 1$),
  density representation, and hazard-rate factorization.
- `Papers.arxiv_2411_03828.geomMinRV`, `Papers.arxiv_2411_03828.geomMaxRV`,
  `Papers.arxiv_2411_03828.dOmoMeasure_geomMin`,
  `Papers.arxiv_2411_03828.dOmoMeasure_geomMax`,
  `Papers.arxiv_2411_03828.dOmoMeasure_geomStab`: geometric extreme stability on the infinite
  product probability space `Measure.infinitePi` for every $p \in (0, 1]$.

## Source correspondence

Formalizes the foundational portion of Section 4 (`sec:distmodel`) of `arXiv:2411.03828`
(`ModPropOddsREV1_v5.tex`, lines 417–507):
- `def:model2` (`eq:def2`, `eq:nGbar12`, `eq:nGbar12alt`, Remark at line 457): `dOmoCdf`,
  `dOmoMeasure`, `oddsFun_dOmoMeasure`, `dOmoMeasure_zero_eq_oMoMeasure`,
  `survivalFun_dOmoMeasure_one_one`, `survivalFun_dOmoMeasure_one`, `dOmoDensity`,
  `dOmoMeasure_eq_withDensity`.
- `thm:geomstab`: `geomMinRV`, `geomMaxRV`, `dOmoMeasure_geomMin`, `dOmoMeasure_geomMax`,
  `dOmoMeasure_geomStab`.
- `eq:W` and `D_{\alpha,\beta,\theta}`: `dOmoT`, `dOmoD`, `hazardRate_dOmoMeasure`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2411_03828

/-! ### Definition, Stieltjes construction, special cases, odds, density, and hazard rate -/

section DefinitionAndDensity

/-- Cumulative distribution function of the distorted odds-Marshall-Olkin (d-oMO) model with
baseline measure `μ` and parameters `α ≥ 0`, `β > 0`, `θ > 0`. -/
@[expose] noncomputable def dOmoCdf (μ : Measure ℝ) (α β θ x : ℝ) : ℝ :=
  (β * ((α * survivalFun μ x + cdf μ x) ^ θ - (α * survivalFun μ x) ^ θ)) /
    (survivalFun μ x ^ θ +
      β * ((α * survivalFun μ x + cdf μ x) ^ θ - (α * survivalFun μ x) ^ θ))

/-- Definitional expansion of `dOmoCdf`. -/
theorem dOmoCdf_def (μ : Measure ℝ) (α β θ x : ℝ) :
    dOmoCdf μ α β θ x =
      (β * ((α * survivalFun μ x + cdf μ x) ^ θ - (α * survivalFun μ x) ^ θ)) /
        (survivalFun μ x ^ θ +
          β * ((α * survivalFun μ x + cdf μ x) ^ θ - (α * survivalFun μ x) ^ θ)) :=
  rfl

/-- Pointwise evaluation of `dOmoCdf`. -/
@[simp, grind =]
theorem dOmoCdf_apply (μ : Measure ℝ) (α β θ x : ℝ) :
    dOmoCdf μ α β θ x =
      (β * ((α * survivalFun μ x + cdf μ x) ^ θ - (α * survivalFun μ x) ^ θ)) /
        (survivalFun μ x ^ θ +
          β * ((α * survivalFun μ x + cdf μ x) ^ θ - (α * survivalFun μ x) ^ θ)) :=
  rfl

/-- Alternative form of `dOmoCdf` rewriting `α * S + F` as `α + (1 - α) * F`. -/
theorem dOmoCdf_eq_alt (μ : Measure ℝ) (α β θ x : ℝ) :
    dOmoCdf μ α β θ x =
      (β * ((α + (1 - α) * cdf μ x) ^ θ - (α * survivalFun μ x) ^ θ)) /
        (survivalFun μ x ^ θ +
          β * ((α + (1 - α) * cdf μ x) ^ θ - (α * survivalFun μ x) ^ θ)) := by
  have hlin : α * survivalFun μ x + cdf μ x = α + (1 - α) * cdf μ x := by
    rw [survivalFun_def]; ring
  rw [dOmoCdf_apply, hlin]

private lemma dOmoCdf_num_nonneg (μ : Measure ℝ) {α β θ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 ≤ θ) (x : ℝ) :
    0 ≤ β * ((α * survivalFun μ x + cdf μ x) ^ θ - (α * survivalFun μ x) ^ θ) :=
  mul_nonneg hβ.le (sub_nonneg.mpr (Real.rpow_le_rpow
    (mul_nonneg hα (survivalFun_nonneg μ x)) (le_add_of_nonneg_right (cdf_nonneg μ x)) hθ))

/-- Positivity of the denominator appearing in `dOmoCdf`. -/
theorem dOmoCdf_denom_pos (μ : Measure ℝ) {α β θ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) (x : ℝ) :
    0 < survivalFun μ x ^ θ +
      β * ((α * survivalFun μ x + cdf μ x) ^ θ - (α * survivalFun μ x) ^ θ) := by
  have hS := survivalFun_nonneg μ x
  have hpow := Real.rpow_nonneg hS θ
  have hnum := dOmoCdf_num_nonneg μ hα hβ hθ.le x
  refine lt_of_le_of_ne (add_nonneg hpow hnum) fun heq ↦ ?_
  have hS_eq : survivalFun μ x = 0 := (Real.rpow_eq_zero hS hθ.ne').mp (by linarith)
  have hF_eq : cdf μ x = 1 := by rw [survivalFun_def] at hS_eq; linarith
  rw [hS_eq, hF_eq, mul_zero, zero_add, Real.one_rpow, Real.zero_rpow hθ.ne', sub_zero, mul_one,
    zero_add] at heq
  exact hβ.ne' heq.symm

/-- Nonnegativity of `dOmoCdf` for `α ≥ 0`, `β > 0`, `θ > 0`. -/
theorem dOmoCdf_nonneg (μ : Measure ℝ) {α β θ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) (x : ℝ) :
    0 ≤ dOmoCdf μ α β θ x :=
  div_nonneg (dOmoCdf_num_nonneg μ hα hβ hθ.le x) (dOmoCdf_denom_pos μ hα hβ hθ x).le

/-- Upper bound `dOmoCdf ≤ 1` for `α ≥ 0`, `β > 0`, `θ > 0`. -/
theorem dOmoCdf_le_one (μ : Measure ℝ) {α β θ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) (x : ℝ) :
    dOmoCdf μ α β θ x ≤ 1 := by
  rw [dOmoCdf_apply, div_le_one (dOmoCdf_denom_pos μ hα hβ hθ x)]
  exact le_add_of_nonneg_left (Real.rpow_nonneg (survivalFun_nonneg μ x) θ)

private lemma dOmoCdf_eq_of_survivalFun_pos (μ : Measure ℝ) {α β θ : ℝ}
    (hα : 0 ≤ α) {x : ℝ} (hx : 0 < survivalFun μ x) :
    dOmoCdf μ α β θ x =
      (β * ((α + oddsFun μ x) ^ θ - α ^ θ)) /
        (1 + β * ((α + oddsFun μ x) ^ θ - α ^ θ)) := by
  have hS_pow : 0 < survivalFun μ x ^ θ := Real.rpow_pos_of_pos hx θ
  have h1 : (α * survivalFun μ x + cdf μ x) ^ θ =
      survivalFun μ x ^ θ * (α + oddsFun μ x) ^ θ := by
    rw [show α * survivalFun μ x + cdf μ x = survivalFun μ x * (α + oddsFun μ x) by
      rw [oddsFun_apply]; field_simp]
    exact Real.mul_rpow hx.le (add_nonneg hα (oddsFun_nonneg μ x))
  have h2 : (α * survivalFun μ x) ^ θ = survivalFun μ x ^ θ * α ^ θ := by
    rw [mul_comm α (survivalFun μ x), Real.mul_rpow hx.le hα]
  rw [dOmoCdf_apply, h1, h2]
  have hden : survivalFun μ x ^ θ +
      β * (survivalFun μ x ^ θ * (α + oddsFun μ x) ^ θ - survivalFun μ x ^ θ * α ^ θ) =
      survivalFun μ x ^ θ * (1 + β * ((α + oddsFun μ x) ^ θ - α ^ θ)) := by ring
  have hnum : β * (survivalFun μ x ^ θ * (α + oddsFun μ x) ^ θ - survivalFun μ x ^ θ * α ^ θ) =
      survivalFun μ x ^ θ * (β * ((α + oddsFun μ x) ^ θ - α ^ θ)) := by ring
  rw [hden, hnum, mul_div_mul_left _ _ hS_pow.ne']

/-- Monotonicity of `dOmoCdf` on `ℝ` for `α ≥ 0`, `β > 0`, `θ > 0`. -/
theorem monotone_dOmoCdf (μ : Measure ℝ) {α β θ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) :
    Monotone (dOmoCdf μ α β θ) := by
  intro x y hxy
  rcases (survivalFun_nonneg μ y).eq_or_lt with hy0 | hy_pos
  · have hSy : survivalFun μ y = 0 := hy0.symm
    have hFy : cdf μ y = 1 := by rw [survivalFun_def] at hSy; linarith
    have hy1 : dOmoCdf μ α β θ y = 1 := by
      rw [dOmoCdf_apply, hSy, hFy, mul_zero, zero_add, Real.one_rpow,
        Real.zero_rpow hθ.ne', sub_zero, mul_one, zero_add, div_self hβ.ne']
    exact hy1 ▸ dOmoCdf_le_one μ hα hβ hθ x
  · have hx_pos : 0 < survivalFun μ x := hy_pos.trans_le (antitone_survivalFun μ hxy)
    rw [dOmoCdf_eq_of_survivalFun_pos μ hα hx_pos,
      dOmoCdf_eq_of_survivalFun_pos μ hα hy_pos]
    set A : ℝ := β * ((α + oddsFun μ x) ^ θ - α ^ θ)
    set B : ℝ := β * ((α + oddsFun μ y) ^ θ - α ^ θ)
    have hOxy : oddsFun μ x ≤ oddsFun μ y := monotoneOn_oddsFun μ hx_pos hy_pos hxy
    have hA0 : 0 ≤ A :=
      mul_nonneg hβ.le (sub_nonneg.mpr (Real.rpow_le_rpow hα
        (le_add_of_nonneg_right (oddsFun_nonneg μ x)) hθ.le))
    have hAB : A ≤ B := mul_le_mul_of_nonneg_left
      (sub_le_sub_right (Real.rpow_le_rpow (add_nonneg hα (oddsFun_nonneg μ x))
        (add_le_add_right hOxy α) hθ.le) (α ^ θ)) hβ.le
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

/-- Right-continuity of `dOmoCdf` everywhere on `ℝ` for `α ≥ 0`, `β > 0`, `θ > 0`. -/
theorem rightContinuous_dOmoCdf (μ : Measure ℝ) {α β θ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) (x : ℝ) :
    ContinuousWithinAt (dOmoCdf μ α β θ) (Set.Ici x) x := by
  have hS := rightContinuous_survivalFun μ x
  have hF := (cdf μ).right_continuous x
  have h1 : ContinuousWithinAt (fun t ↦ (α * survivalFun μ t + cdf μ t) ^ θ) (Set.Ici x) x :=
    ((continuousWithinAt_const.mul hS).add hF).rpow_const (Or.inr hθ.le)
  have h2 : ContinuousWithinAt (fun t ↦ (α * survivalFun μ t) ^ θ) (Set.Ici x) x :=
    (continuousWithinAt_const.mul hS).rpow_const (Or.inr hθ.le)
  have h3 : ContinuousWithinAt (fun t ↦ survivalFun μ t ^ θ) (Set.Ici x) x :=
    hS.rpow_const (Or.inr hθ.le)
  have hnum : ContinuousWithinAt
      (fun t ↦ β * ((α * survivalFun μ t + cdf μ t) ^ θ - (α * survivalFun μ t) ^ θ))
      (Set.Ici x) x :=
    continuousWithinAt_const.mul (h1.sub h2)
  exact hnum.div (h3.add hnum) (dOmoCdf_denom_pos μ hα hβ hθ x).ne'

/-- Left tail limit `dOmoCdf → 0` at `-∞` for probability measures. -/
theorem tendsto_dOmoCdf_atBot (μ : Measure ℝ)
    {α β θ : ℝ} (hθ : 0 < θ) :
    Tendsto (dOmoCdf μ α β θ) atBot (𝓝 0) := by
  have hF := tendsto_cdf_atBot μ
  have hS := tendsto_survivalFun_atBot μ
  have hrpow : Continuous fun t : ℝ ↦ t ^ θ := Real.continuous_rpow_const hθ.le
  have h1 : Tendsto (fun t ↦ (α * survivalFun μ t + cdf μ t) ^ θ) atBot (𝓝 (α ^ θ)) := by
    have hc := (hrpow.tendsto (α * 1 + 0)).comp ((tendsto_const_nhds.mul hS).add hF)
    simpa only [Function.comp_def, mul_one, add_zero] using hc
  have h2 : Tendsto (fun t ↦ (α * survivalFun μ t) ^ θ) atBot (𝓝 (α ^ θ)) := by
    have hc := (hrpow.tendsto (α * 1)).comp (tendsto_const_nhds.mul hS)
    simpa only [Function.comp_def, mul_one] using hc
  have h3 : Tendsto (fun t ↦ survivalFun μ t ^ θ) atBot (𝓝 1) := by
    have hc := (hrpow.tendsto 1).comp hS
    simpa only [Function.comp_def, Real.one_rpow] using hc
  have hnum : Tendsto
      (fun t ↦ β * ((α * survivalFun μ t + cdf μ t) ^ θ - (α * survivalFun μ t) ^ θ))
      atBot (𝓝 0) := by
    simpa only [sub_self, mul_zero] using tendsto_const_nhds.mul (h1.sub h2)
  have hden : Tendsto (fun t ↦ survivalFun μ t ^ θ +
      β * ((α * survivalFun μ t + cdf μ t) ^ θ - (α * survivalFun μ t) ^ θ)) atBot (𝓝 1) := by
    simpa only [add_zero] using h3.add hnum
  have hdiv : Tendsto (dOmoCdf μ α β θ) atBot (𝓝 (0 / 1)) :=
    (hnum.div hden one_ne_zero).congr fun t ↦ (dOmoCdf_apply μ α β θ t).symm
  simpa only [zero_div] using hdiv

/-- Right tail limit `dOmoCdf → 1` at `+∞` for probability measures. -/
theorem tendsto_dOmoCdf_atTop (μ : Measure ℝ)
    {α β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) :
    Tendsto (dOmoCdf μ α β θ) atTop (𝓝 1) := by
  have hF := tendsto_cdf_atTop μ
  have hS := tendsto_survivalFun_atTop μ
  have hrpow : Continuous fun t : ℝ ↦ t ^ θ := Real.continuous_rpow_const hθ.le
  have h1 : Tendsto (fun t ↦ (α * survivalFun μ t + cdf μ t) ^ θ) atTop (𝓝 1) := by
    have hc := (hrpow.tendsto (α * 0 + 1)).comp ((tendsto_const_nhds.mul hS).add hF)
    simpa only [Function.comp_def, mul_zero, zero_add, Real.one_rpow] using hc
  have h2 : Tendsto (fun t ↦ (α * survivalFun μ t) ^ θ) atTop (𝓝 0) := by
    have hc := (hrpow.tendsto (α * 0)).comp (tendsto_const_nhds.mul hS)
    simpa only [Function.comp_def, mul_zero, Real.zero_rpow hθ.ne'] using hc
  have h3 : Tendsto (fun t ↦ survivalFun μ t ^ θ) atTop (𝓝 0) := by
    have hc := (hrpow.tendsto 0).comp hS
    simpa only [Function.comp_def, Real.zero_rpow hθ.ne'] using hc
  have hnum : Tendsto
      (fun t ↦ β * ((α * survivalFun μ t + cdf μ t) ^ θ - (α * survivalFun μ t) ^ θ))
      atTop (𝓝 β) := by
    simpa only [sub_zero, mul_one] using tendsto_const_nhds.mul (h1.sub h2)
  have hden : Tendsto (fun t ↦ survivalFun μ t ^ θ +
      β * ((α * survivalFun μ t + cdf μ t) ^ θ - (α * survivalFun μ t) ^ θ)) atTop (𝓝 β) := by
    simpa only [zero_add] using h3.add hnum
  have hdiv : Tendsto (dOmoCdf μ α β θ) atTop (𝓝 (β / β)) :=
    (hnum.div hden hβ.ne').congr fun t ↦ (dOmoCdf_apply μ α β θ t).symm
  simpa only [div_self hβ.ne'] using hdiv

/-- Global continuity of `dOmoCdf` whenever `cdf μ` is continuous. -/
theorem continuous_dOmoCdf {μ : Measure ℝ} (hcont : Continuous (cdf μ))
    {α β θ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) :
    Continuous (dOmoCdf μ α β θ) := by
  have hS : Continuous (survivalFun μ) := by
    rw [show survivalFun μ = fun t ↦ 1 - cdf μ t from funext (survivalFun_def μ)]
    exact continuous_const.sub hcont
  have hrpow : Continuous fun t : ℝ ↦ t ^ θ := Real.continuous_rpow_const hθ.le
  have hnum : Continuous fun t ↦
      β * ((α * survivalFun μ t + cdf μ t) ^ θ - (α * survivalFun μ t) ^ θ) :=
    continuous_const.mul
      ((hrpow.comp ((continuous_const.mul hS).add hcont)).sub
        (hrpow.comp (continuous_const.mul hS)))
  exact hnum.div ((hrpow.comp hS).add hnum) fun x ↦ (dOmoCdf_denom_pos μ hα hβ hθ x).ne'

/-- The distorted odds-Marshall-Olkin (d-oMO) Borel measure on `ℝ` associated with baseline `μ`
and parameters `α ≥ 0`, `β > 0`, `θ > 0`. -/
@[expose] noncomputable def dOmoMeasure (μ : Measure ℝ) (α β θ : ℝ)
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) : Measure ℝ :=
  measureOfCdf (dOmoCdf μ α β θ)
    (monotone_dOmoCdf μ hα hβ hθ) (rightContinuous_dOmoCdf μ hα hβ hθ)

/-- Definitional expansion of `dOmoMeasure`. -/
theorem dOmoMeasure_def (μ : Measure ℝ) (α β θ : ℝ)
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) :
    dOmoMeasure μ α β θ hα hβ hθ =
      measureOfCdf (dOmoCdf μ α β θ)
        (monotone_dOmoCdf μ hα hβ hθ) (rightContinuous_dOmoCdf μ hα hβ hθ) :=
  rfl

/-- `dOmoMeasure` is a probability measure whenever `μ` is a probability measure. -/
instance instIsProbabilityMeasureDOmoMeasure (μ : Measure ℝ)
    (α β θ : ℝ) (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) :
    IsProbabilityMeasure (dOmoMeasure μ α β θ hα hβ hθ) :=
  isProbabilityMeasure_measureOfCdf _ _ _
    (tendsto_dOmoCdf_atBot μ hθ) (tendsto_dOmoCdf_atTop μ hβ hθ)

/-- Cumulative distribution function of `dOmoMeasure`. -/
@[simp]
theorem cdf_dOmoMeasure (μ : Measure ℝ) (α β θ : ℝ)
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) (x : ℝ) :
    cdf (dOmoMeasure μ α β θ hα hβ hθ) x =
      (β * ((α * survivalFun μ x + cdf μ x) ^ θ - (α * survivalFun μ x) ^ θ)) /
        (survivalFun μ x ^ θ +
          β * ((α * survivalFun μ x + cdf μ x) ^ θ - (α * survivalFun μ x) ^ θ)) := by
  rw [dOmoMeasure_def, cdf_measureOfCdf _ _ _
    (tendsto_dOmoCdf_atBot μ hθ) (tendsto_dOmoCdf_atTop μ hβ hθ), dOmoCdf_apply]

/-- Identification of `cdf (dOmoMeasure ...)` with `dOmoCdf`. -/
theorem cdf_dOmoMeasure_eq_dOmoCdf (μ : Measure ℝ) (α β θ : ℝ)
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) (x : ℝ) :
    cdf (dOmoMeasure μ α β θ hα hβ hθ) x = dOmoCdf μ α β θ x := by
  rw [cdf_dOmoMeasure, dOmoCdf_apply]

/-- Global continuity of `cdf (dOmoMeasure ...)` whenever `cdf μ` is continuous. -/
theorem continuous_cdf_dOmoMeasure {μ : Measure ℝ}
    (hcont : Continuous (cdf μ)) (α β θ : ℝ) (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) :
    Continuous (cdf (dOmoMeasure μ α β θ hα hβ hθ)) := by
  have heq : (cdf (dOmoMeasure μ α β θ hα hβ hθ) : ℝ → ℝ) = dOmoCdf μ α β θ :=
    funext (cdf_dOmoMeasure_eq_dOmoCdf μ α β θ hα hβ hθ)
  rw [heq]
  exact continuous_dOmoCdf hcont hα hβ hθ

/-- Survival function of `dOmoMeasure`. -/
@[simp]
theorem survivalFun_dOmoMeasure (μ : Measure ℝ) (α β θ : ℝ)
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) (x : ℝ) :
    survivalFun (dOmoMeasure μ α β θ hα hβ hθ) x =
      survivalFun μ x ^ θ /
        (survivalFun μ x ^ θ +
          β * ((α * survivalFun μ x + cdf μ x) ^ θ - (α * survivalFun μ x) ^ θ)) := by
  rw [survivalFun_def, cdf_dOmoMeasure]
  have hden := (dOmoCdf_denom_pos μ hα hβ hθ x).ne'
  field_simp
  ring

/-- Survival function of `dOmoMeasure` as `1 - dOmoCdf`. -/
theorem survivalFun_dOmoMeasure_eq_one_sub (μ : Measure ℝ) (α β θ : ℝ)
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) (x : ℝ) :
    survivalFun (dOmoMeasure μ α β θ hα hβ hθ) x = 1 - dOmoCdf μ α β θ x := by
  rw [survivalFun_def, cdf_dOmoMeasure_eq_dOmoCdf]

/-- Reciprocal-odds formula for `survivalFun (dOmoMeasure ...)` where `0 < survivalFun μ x`. -/
theorem survivalFun_dOmoMeasure_eq_inv (μ : Measure ℝ) (α β θ : ℝ)
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) {x : ℝ} (hx : 0 < survivalFun μ x) :
    survivalFun (dOmoMeasure μ α β θ hα hβ hθ) x =
      (1 + β * ((α + oddsFun μ x) ^ θ - α ^ θ))⁻¹ := by
  rw [survivalFun_dOmoMeasure_eq_one_sub, dOmoCdf_eq_of_survivalFun_pos μ hα hx]
  have hden : 1 + β * ((α + oddsFun μ x) ^ θ - α ^ θ) ≠ 0 := by
    have hle := Real.rpow_le_rpow hα (le_add_of_nonneg_right (oddsFun_nonneg μ x)) hθ.le
    linarith [mul_nonneg hβ.le (sub_nonneg.mpr hle)]
  field_simp
  ring

/-- Strict positivity of `survivalFun (dOmoMeasure ...)` coincides with strict positivity of
`survivalFun μ`. -/
theorem survivalFun_dOmoMeasure_pos_iff (μ : Measure ℝ) (α β θ : ℝ)
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) (x : ℝ) :
    0 < survivalFun (dOmoMeasure μ α β θ hα hβ hθ) x ↔ 0 < survivalFun μ x := by
  rw [survivalFun_dOmoMeasure,
    div_pos_iff_of_pos_right (dOmoCdf_denom_pos μ hα hβ hθ x)]
  refine ⟨fun h ↦ lt_of_le_of_ne (survivalFun_nonneg μ x) fun h0 ↦ ?_,
    fun h ↦ Real.rpow_pos_of_pos h θ⟩
  rw [← h0, Real.zero_rpow hθ.ne'] at h
  exact lt_irrefl 0 h

/-- Odds function of `dOmoMeasure`: $\Lambda_{\nG}(x) = \beta((\alpha + \Lambda_F(x))^\theta -
\alpha^\theta)$ everywhere on `ℝ`. -/
theorem oddsFun_dOmoMeasure (μ : Measure ℝ) (α β θ : ℝ)
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) (x : ℝ) :
    oddsFun (dOmoMeasure μ α β θ hα hβ hθ) x =
      β * ((α + oddsFun μ x) ^ θ - α ^ θ) := by
  rcases (survivalFun_nonneg μ x).eq_or_lt with hx0 | hx_pos
  · have hG0 : survivalFun (dOmoMeasure μ α β θ hα hβ hθ) x = 0 := by
      rw [survivalFun_dOmoMeasure, ← hx0, Real.zero_rpow hθ.ne', zero_div]
    rw [oddsFun_of_survivalFun_eq_zero hG0, oddsFun_of_survivalFun_eq_zero hx0.symm,
      add_zero, sub_self, mul_zero]
  · rw [oddsFun_apply, cdf_dOmoMeasure_eq_dOmoCdf, survivalFun_dOmoMeasure_eq_one_sub,
      dOmoCdf_eq_of_survivalFun_pos μ hα hx_pos]
    have hden : 1 + β * ((α + oddsFun μ x) ^ θ - α ^ θ) ≠ 0 := by
      have hle := Real.rpow_le_rpow hα (le_add_of_nonneg_right (oddsFun_nonneg μ x)) hθ.le
      linarith [mul_nonneg hβ.le (sub_nonneg.mpr hle)]
    field_simp
    ring

/-- Special case `α = 0`: `dOmoMeasure μ 0 β θ` coincides with `oMoMeasure μ β θ`. -/
theorem dOmoMeasure_zero_eq_oMoMeasure (μ : Measure ℝ)
    (β θ : ℝ) (hβ : 0 < β) (hθ : 0 < θ) :
    dOmoMeasure μ 0 β θ le_rfl hβ hθ = oMoMeasure μ β θ hβ hθ := by
  refine (survivalFun_eq_iff _ _).mp fun x ↦ ?_
  rw [survivalFun_def, survivalFun_def]
  congr 1
  rw [cdf_dOmoMeasure, cdf_oMoMeasure, oMoCdf_apply, zero_mul, zero_add,
    Real.zero_rpow hθ.ne', sub_zero]
  ring_nf

/-- Special case `α = 1`, `β = 1` (proportional hazard rates model):
`survivalFun (dOmoMeasure μ 1 1 θ) x = survivalFun μ x ^ θ`. -/
theorem survivalFun_dOmoMeasure_one_one (μ : Measure ℝ)
    (θ : ℝ) (hθ : 0 < θ) (x : ℝ) :
    survivalFun (dOmoMeasure μ 1 1 θ zero_le_one one_pos hθ) x =
      survivalFun μ x ^ θ := by
  rw [survivalFun_dOmoMeasure]
  have hSF : survivalFun μ x + cdf μ x = 1 := by rw [survivalFun_def]; ring
  simp only [one_mul, hSF, Real.one_rpow]
  ring

/-- Special case `α = 1` (modified proportional hazard rates model):
`survivalFun (dOmoMeasure μ 1 β θ) x = survivalFun μ x ^ θ / (β + (1 - β) * survivalFun μ x ^ θ)`.
-/
theorem survivalFun_dOmoMeasure_one (μ : Measure ℝ)
    (β θ : ℝ) (hβ : 0 < β) (hθ : 0 < θ) (x : ℝ) :
    survivalFun (dOmoMeasure μ 1 β θ zero_le_one hβ hθ) x =
      survivalFun μ x ^ θ / (β + (1 - β) * survivalFun μ x ^ θ) := by
  rw [survivalFun_dOmoMeasure]
  have hSF : survivalFun μ x + cdf μ x = 1 := by rw [survivalFun_def]; ring
  simp only [one_mul, hSF, Real.one_rpow]
  congr 1
  ring

/-- Special case `θ = 1`: `dOmoMeasure μ α β 1` reduces to the Marshall--Olkin proportional-odds
survival function independent of `α`. -/
theorem survivalFun_dOmoMeasure_theta_one (μ : Measure ℝ)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (x : ℝ) :
    survivalFun (dOmoMeasure μ α β 1 hα hβ one_pos) x =
      survivalFun μ x / (survivalFun μ x + β * (1 - survivalFun μ x)) := by
  rw [survivalFun_dOmoMeasure]
  have hF : cdf μ x = 1 - survivalFun μ x := by rw [survivalFun_def, sub_sub_cancel]
  simp only [Real.rpow_one, hF]
  congr 1; ring

/-- If `μ (Set.Iic 0) = 0`, then `dOmoMeasure μ α β θ` also gives zero mass to `(-∞, 0]`. -/
theorem dOmoMeasure_Iic_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] (α β θ : ℝ)
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) (h0 : μ (Set.Iic 0) = 0) :
    dOmoMeasure μ α β θ hα hβ hθ (Set.Iic 0) = 0 := by
  have hcdf0 : cdf μ 0 = 0 := by
    rw [cdf_eq_real, measureReal_def, h0, ENNReal.toReal_zero]
  have hS0 : survivalFun μ 0 = 1 := by rw [survivalFun_def, hcdf0, sub_zero]
  have hG0 : dOmoCdf μ α β θ 0 = 0 := by
    rw [dOmoCdf_apply, hS0, hcdf0, mul_one, add_zero, sub_self, mul_zero, zero_div]
  exact measureOfCdf_Iic_zero _ _ _ (tendsto_dOmoCdf_atBot μ hθ) hG0

/-- If `μ (Set.Iio 0) = 0` and `cdf μ` is continuous, then `dOmoMeasure μ α β θ` gives zero mass
to `(-∞, 0)`. -/
theorem dOmoMeasure_Iio_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hcont : Continuous (cdf μ))
    (α β θ : ℝ) (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) :
    dOmoMeasure μ α β θ hα hβ hθ (Set.Iio 0) = 0 := by
  have _ : NullSingletonClass μ :=
    ⟨fun x ↦ (Measure.continuousAt_cdf_iff μ x).mp hcont.continuousAt⟩
  have hIic : μ (Set.Iic 0) = 0 := by
    rw [show Set.Iic (0 : ℝ) = Set.Iio 0 ∪ {0} by ext t; simp [le_iff_lt_or_eq]]
    exact measure_union_null h0 (measure_singleton 0)
  exact measure_mono_null Set.Iio_subset_Iic_self (dOmoMeasure_Iic_zero μ α β θ hα hβ hθ hIic)

/-- Density function of the distorted odds-Marshall-Olkin model with respect to Lebesgue measure,
given a baseline density `f`. -/
@[expose] noncomputable def dOmoDensity (μ : Measure ℝ) (f : ℝ → ℝ) (α β θ x : ℝ) : ℝ :=
  β * θ * (α + oddsFun μ x) ^ (θ - 1) *
    ((1 + β * ((α + oddsFun μ x) ^ θ - α ^ θ))⁻¹ / survivalFun μ x) ^ 2 * f x

/-- Definitional expansion of `dOmoDensity`. -/
theorem dOmoDensity_def (μ : Measure ℝ) (f : ℝ → ℝ) (α β θ x : ℝ) :
    dOmoDensity μ f α β θ x =
      β * θ * (α + oddsFun μ x) ^ (θ - 1) *
        ((1 + β * ((α + oddsFun μ x) ^ θ - α ^ θ))⁻¹ / survivalFun μ x) ^ 2 * f x :=
  rfl

/-- Pointwise evaluation of `dOmoDensity`. -/
@[simp, grind =]
theorem dOmoDensity_apply (μ : Measure ℝ) (f : ℝ → ℝ) (α β θ x : ℝ) :
    dOmoDensity μ f α β θ x =
      β * θ * (α + oddsFun μ x) ^ (θ - 1) *
        ((1 + β * ((α + oddsFun μ x) ^ θ - α ^ θ))⁻¹ / survivalFun μ x) ^ 2 * f x :=
  rfl

/-- Nonnegativity of `dOmoDensity` when `0 ≤ α`, `0 < β`, `0 < θ`, and `0 ≤ f x`. -/
theorem dOmoDensity_nonneg (μ : Measure ℝ) {f : ℝ → ℝ} {α β θ x : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) (hf : 0 ≤ f x) :
    0 ≤ dOmoDensity μ f α β θ x := by
  rw [dOmoDensity_apply]
  have h1 := Real.rpow_nonneg (add_nonneg hα (oddsFun_nonneg μ x)) (θ - 1)
  have h2 := sq_nonneg ((1 + β * ((α + oddsFun μ x) ^ θ - α ^ θ))⁻¹ / survivalFun μ x)
  positivity

private lemma hasDerivAt_dOmoCdf {μ : Measure ℝ} {f : ℝ → ℝ}
    (α β θ : ℝ) (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    {x : ℝ} (hx0 : 0 < cdf μ x) (hx1 : cdf μ x < 1)
    (hdf : HasDerivAt (cdf μ) (f x) x) :
    HasDerivAt (dOmoCdf μ α β θ) (dOmoDensity μ f α β θ x) x := by
  set S : ℝ := survivalFun μ x
  set F : ℝ := cdf μ x
  have hS_pos : 0 < S := by rw [show S = 1 - F from survivalFun_def μ x]; exact sub_pos.mpr hx1
  have hSF : S + F = 1 := by simp [S, F, survivalFun_def]
  have hdS : HasDerivAt (survivalFun μ) (-f x) x := by
    rw [show survivalFun μ = fun t ↦ 1 - cdf μ t from funext (survivalFun_def μ)]
    exact hdf.const_sub 1
  set u₁ : ℝ → ℝ := fun t ↦ α * survivalFun μ t + cdf μ t
  have hu₁_pos : 0 < u₁ x := add_pos_of_nonneg_of_pos (mul_nonneg hα hS_pos.le) hx0
  have hdu₁_pow : HasDerivAt (fun t ↦ u₁ t ^ θ)
      (θ * u₁ x ^ (θ - 1) * ((1 - α) * f x)) x := by
    have hlin : HasDerivAt u₁ ((1 - α) * f x) x :=
      ((hdS.const_mul α).add hdf).congr_deriv (by ring)
    exact (hlin.rpow_const (Or.inl hu₁_pos.ne')).congr_deriv (by ring)
  set u₂ : ℝ → ℝ := fun t ↦ α * survivalFun μ t
  have hdu₂_pow : HasDerivAt (fun t ↦ u₂ t ^ θ)
      (θ * u₂ x ^ (θ - 1) * (-α * f x)) x := by
    rcases hα.eq_or_lt with rfl | hα_pos
    · simpa [u₂, Real.zero_rpow hθ.ne'] using hasDerivAt_const x (0 : ℝ)
    · have hlin : HasDerivAt u₂ (-α * f x) x := (hdS.const_mul α).congr_deriv (by ring)
      exact (hlin.rpow_const (Or.inl (mul_pos hα_pos hS_pos).ne')).congr_deriv (by ring)
  have hdS_pow : HasDerivAt (fun t ↦ survivalFun μ t ^ θ) (θ * S ^ (θ - 1) * (-f x)) x :=
    (hdS.rpow_const (Or.inl hS_pos.ne')).congr_deriv (by ring)
  set N : ℝ → ℝ := fun t ↦ β * (u₁ t ^ θ - u₂ t ^ θ)
  have hdN := (hdu₁_pow.sub hdu₂_pow).const_mul β
  have hden_pos : 0 < S ^ θ + N x := dOmoCdf_denom_pos μ hα hβ hθ x
  refine (hdN.div (hdS_pow.add hdN) hden_pos.ne').congr_deriv ?_
  have hu₂_self : u₂ x ^ (θ - 1) * (α * S) = u₂ x ^ θ := by
    have hmul : u₂ x ^ (θ - 1) * u₂ x = u₂ x ^ θ := by
      rcases (mul_nonneg hα hS_pos.le : 0 ≤ u₂ x).eq_or_lt with hu₂0 | hu₂_pos
      · have h0 : u₂ x = 0 := hu₂0.symm
        rw [h0, mul_zero, Real.zero_rpow hθ.ne']
      · conv_lhs => arg 2; rw [← Real.rpow_one (u₂ x)]
        rw [← Real.rpow_add hu₂_pos]; congr 1; ring
    simpa only [u₂, S] using hmul
  have hu₁_self : u₁ x ^ (θ - 1) * u₁ x = u₁ x ^ θ := by
    conv_lhs => arg 2; rw [← Real.rpow_one (u₁ x)]
    rw [← Real.rpow_add hu₁_pos]; congr 1; ring
  have hS_self : S ^ (θ - 1) * S = S ^ θ := by
    conv_lhs => arg 2; rw [← Real.rpow_one S]
    rw [← Real.rpow_add hS_pos]; congr 1; ring
  have hnum_eq : (β * (θ * u₁ x ^ (θ - 1) * ((1 - α) * f x) -
      θ * u₂ x ^ (θ - 1) * (-α * f x))) * (S ^ θ + N x) -
      N x * (θ * S ^ (θ - 1) * (-f x) +
        β * (θ * u₁ x ^ (θ - 1) * ((1 - α) * f x) - θ * u₂ x ^ (θ - 1) * (-α * f x))) =
      β * θ * f x * S ^ (θ - 1) * u₁ x ^ (θ - 1) := by
    calc _ = β * θ * f x * (S ^ (θ - 1) *
          (u₁ x ^ (θ - 1) * ((1 - α) * S) + u₂ x ^ (θ - 1) * (α * S) +
            u₁ x ^ θ - u₂ x ^ θ)) := by simp only [N]; rw [← hS_self]; ring
      _ = β * θ * f x * (S ^ (θ - 1) * (u₁ x ^ (θ - 1) * (S + F))) := by
          rw [hu₂_self, ← hu₁_self]; simp only [u₁, S, F]; ring
      _ = β * θ * f x * S ^ (θ - 1) * u₁ x ^ (θ - 1) := by rw [hSF, mul_one]; ring
  change ((β * (θ * u₁ x ^ (θ - 1) * ((1 - α) * f x) -
      θ * u₂ x ^ (θ - 1) * (-α * f x))) * (S ^ θ + N x) -
      N x * (θ * S ^ (θ - 1) * (-f x) +
        β * (θ * u₁ x ^ (θ - 1) * ((1 - α) * f x) - θ * u₂ x ^ (θ - 1) * (-α * f x)))) /
      (S ^ θ + N x) ^ 2 = dOmoDensity μ f α β θ x
  rw [hnum_eq, dOmoDensity_apply]
  have hu₁_odds : u₁ x = S * (α + oddsFun μ x) := by
    dsimp only [u₁, S]
    rw [oddsFun_apply, mul_add, mul_div_cancel₀ _ hS_pos.ne', mul_comm]
  have hu₁_pow_eq : u₁ x ^ (θ - 1) = S ^ (θ - 1) * (α + oddsFun μ x) ^ (θ - 1) := by
    rw [hu₁_odds, Real.mul_rpow hS_pos.le (add_nonneg hα (oddsFun_nonneg μ x))]
  have hden_odds : S ^ θ + N x = S ^ θ * (1 + β * ((α + oddsFun μ x) ^ θ - α ^ θ)) := by
    have h1 : u₁ x ^ θ = S ^ θ * (α + oddsFun μ x) ^ θ := by
      rw [hu₁_odds, Real.mul_rpow hS_pos.le (add_nonneg hα (oddsFun_nonneg μ x))]
    have h2 : u₂ x ^ θ = S ^ θ * α ^ θ := by
      simp only [u₂, S]; rw [mul_comm α (survivalFun μ x), Real.mul_rpow hS_pos.le hα]
    simp only [N]; rw [h1, h2]; ring
  have hden_odds_ne : 1 + β * ((α + oddsFun μ x) ^ θ - α ^ θ) ≠ 0 := by
    have hle := Real.rpow_le_rpow hα (le_add_of_nonneg_right (oddsFun_nonneg μ x)) hθ.le
    linarith [mul_nonneg hβ.le (sub_nonneg.mpr hle)]
  rw [hu₁_pow_eq, hden_odds]
  have hS_ne : survivalFun μ x ≠ 0 := hS_pos.ne'
  have hS_θ_ne : survivalFun μ x ^ θ ≠ 0 := (Real.rpow_pos_of_pos hS_pos θ).ne'
  have hS_sq_pow : (survivalFun μ x ^ (θ - 1)) ^ 2 * survivalFun μ x ^ 2 =
      (survivalFun μ x ^ θ) ^ 2 := by
    rw [← mul_pow]; simpa only [S] using congrArg (· ^ 2) hS_self
  simp only [S]
  field_simp [hS_ne, hden_odds_ne, hS_θ_ne]
  linear_combination f x * (α + oddsFun μ x) ^ (θ - 1) * hS_sq_pow

private lemma nullSingletonClass_of_eq_withDensity {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :
    NullSingletonClass μ :=
  ⟨fun x ↦ by
    rw [hμ, withDensity_apply _ (measurableSet_singleton x)]
    exact setLIntegral_measure_zero {x} _ Real.volume_singleton⟩

private lemma ae_dOmoDensity_eq_indicator {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hf_meas : Measurable f) (hf_nn : ∀ x : ℝ, 0 ≤ f x) (α β θ : ℝ) :
    ∀ᵐ x ∂volume,
      ({y : ℝ | 0 < cdf μ y ∧ cdf μ y < 1}).indicator (dOmoDensity μ f α β θ) x =
        dOmoDensity μ f α β θ x := by
  have _ : NullSingletonClass μ := nullSingletonClass_of_eq_withDensity hμ
  have hcont : Continuous (cdf μ) := Measure.continuous_cdf_of_noAtoms μ
  set Z : Set ℝ := {y : ℝ | cdf μ y = 0}
  have hZ_meas : MeasurableSet Z := (isClosed_singleton.preimage hcont).measurableSet
  have hμZ : μ Z = 0 := by
    rcases Z.eq_empty_or_nonempty with hemp | hne
    · rw [hemp, measure_empty]
    · obtain ⟨M, hM⟩ := eventually_atTop.mp
        ((tendsto_cdf_atTop μ).eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
      have hbdd : BddAbove Z := ⟨M, fun y (hy : cdf μ y = 0) ↦ by
        by_contra hMy
        have h1 : (1 / 2 : ℝ) < cdf μ y :=
          (hM M le_rfl).trans_le (monotone_cdf μ (not_le.mp hMy).le)
        linarith⟩
      have hx₀ : sSup Z ∈ Z := (isClosed_singleton.preimage hcont).csSup_mem hne hbdd
      refine le_antisymm ?_ bot_le
      calc μ Z ≤ μ (Set.Iic (sSup Z)) := measure_mono fun y hy ↦ le_csSup hbdd hy
        _ = ENNReal.ofReal (cdf μ (sSup Z)) := by
            rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Set.Iic (sSup Z))),
              ← measureReal_def, ← cdf_eq_real]
        _ = 0 := by rw [show cdf μ (sSup Z) = 0 from hx₀, ENNReal.ofReal_zero]
  have hfZ : ∀ᵐ x ∂volume, x ∈ Z → f x = 0 := by
    rw [hμ, withDensity_apply _ hZ_meas,
      show (fun x ↦ ENNReal.ofReal (f x)) = ENNReal.ofReal ∘ f from rfl,
      setLIntegral_eq_zero_iff hZ_meas (ENNReal.measurable_ofReal.comp hf_meas)] at hμZ
    filter_upwards [hμZ] with x hx hxZ
    exact (ENNReal.ofReal_eq_zero.mp (hx hxZ)).antisymm (hf_nn x)
  filter_upwards [hfZ] with x hxZ
  by_cases hxU : x ∈ {y : ℝ | 0 < cdf μ y ∧ cdf μ y < 1}
  · exact Set.indicator_of_mem hxU _
  · rw [Set.indicator_of_notMem hxU]
    simp only [Set.mem_ofPred_eq, not_and, not_lt] at hxU
    rcases (cdf_nonneg μ x).eq_or_lt with h0 | hpos
    · rw [dOmoDensity_apply, hxZ h0.symm, mul_zero]
    · have hS0 : survivalFun μ x = 0 := by
        rw [survivalFun_def, (cdf_le_one μ x).antisymm (hxU hpos), sub_self]
      rw [dOmoDensity_apply, hS0, div_zero, zero_pow two_ne_zero, mul_zero, zero_mul]

/-- Density identification for `dOmoMeasure`: when `μ` has continuous density `f` on
`{x | 0 < cdf μ x ∧ cdf μ x < 1}`, `dOmoMeasure μ α β θ` equals
`volume.withDensity (ENNReal.ofReal ∘ dOmoDensity μ f α β θ)`. -/
theorem dOmoMeasure_eq_withDensity (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ → ℝ) (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hf_meas : Measurable f) (hf_nn : ∀ x : ℝ, 0 ≤ f x)
    (hf_cont : ContinuousOn f {x : ℝ | 0 < cdf μ x ∧ cdf μ x < 1})
    (α β θ : ℝ) (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) :
    dOmoMeasure μ α β θ hα hβ hθ =
      volume.withDensity fun x ↦ ENNReal.ofReal (dOmoDensity μ f α β θ x) := by
  have _ : NullSingletonClass μ := nullSingletonClass_of_eq_withDensity hμ
  have hcont_cdf : Continuous (cdf μ) := Measure.continuous_cdf_of_noAtoms μ
  set U : Set ℝ := {x : ℝ | 0 < cdf μ x ∧ cdf μ x < 1}
  set UG : Set ℝ := {y : ℝ | 0 < dOmoCdf μ α β θ y ∧ dOmoCdf μ α β θ y < 1}
  have hU_eq : UG = U := by
    ext x
    simp only [UG, U, Set.mem_ofPred_eq]
    have hlt1 : dOmoCdf μ α β θ x < 1 ↔ cdf μ x < 1 := by
      have hsub : 1 - dOmoCdf μ α β θ x = survivalFun μ x ^ θ / (survivalFun μ x ^ θ +
          β * ((α * survivalFun μ x + cdf μ x) ^ θ - (α * survivalFun μ x) ^ θ)) := by
        rw [dOmoCdf_apply]; have hden := (dOmoCdf_denom_pos μ hα hβ hθ x).ne'; field_simp; ring
      rw [← sub_pos, hsub, div_pos_iff_of_pos_right (dOmoCdf_denom_pos μ hα hβ hθ x),
        ← survivalFun_pos_iff_cdf_lt_one]
      exact ⟨fun h ↦ lt_of_le_of_ne (survivalFun_nonneg μ x) fun h0 ↦ by
          rw [← h0, Real.zero_rpow hθ.ne'] at h; exact lt_irrefl 0 h,
        fun h ↦ Real.rpow_pos_of_pos h θ⟩
    have hgt0 : 0 < dOmoCdf μ α β θ x ↔ 0 < cdf μ x := by
      rw [dOmoCdf_apply, div_pos_iff_of_pos_right (dOmoCdf_denom_pos μ hα hβ hθ x),
        mul_pos_iff_of_pos_left hβ, sub_pos,
        Real.rpow_lt_rpow_iff (mul_nonneg hα (survivalFun_nonneg μ x))
          (add_nonneg (mul_nonneg hα (survivalFun_nonneg μ x)) (cdf_nonneg μ x)) hθ]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    exact and_congr hgt0 hlt1
  set g' : ℝ → ℝ := U.indicator (dOmoDensity μ f α β θ)
  have hg'_cont : ContinuousOn g' UG := by
    rw [hU_eq]
    refine ContinuousOn.congr ?_ fun x hx ↦ Set.indicator_of_mem hx _
    have hS_cont : ContinuousOn (survivalFun μ) U := by
      rw [show survivalFun μ = fun t ↦ 1 - cdf μ t from funext (survivalFun_def μ)]
      exact (continuous_const.sub hcont_cdf).continuousOn
    have hO_cont : ContinuousOn (oddsFun μ) U := by
      rw [show oddsFun μ = fun t ↦ cdf μ t / survivalFun μ t from funext (oddsFun_apply μ)]
      exact hcont_cdf.continuousOn.div hS_cont fun x hx ↦
        (by rw [survivalFun_def]; exact sub_pos.mpr hx.2 : 0 < survivalFun μ x).ne'
    have hpos_arg : ∀ x ∈ U, α + oddsFun μ x ≠ 0 := fun x hx ↦ by
      have hSx : 0 < survivalFun μ x := by rw [survivalFun_def]; exact sub_pos.mpr hx.2
      have : 0 < oddsFun μ x := by rw [oddsFun_apply]; exact div_pos hx.1 hSx
      linarith
    have hden_ne : ∀ x ∈ U, 1 + β * ((α + oddsFun μ x) ^ θ - α ^ θ) ≠ 0 := fun x _ ↦ by
      have hle := Real.rpow_le_rpow hα (le_add_of_nonneg_right (oddsFun_nonneg μ x)) hθ.le
      linarith [mul_nonneg hβ.le (sub_nonneg.mpr hle)]
    have hd_cont : ContinuousOn (dOmoDensity μ f α β θ) U := by
      rw [show dOmoDensity μ f α β θ = fun x ↦ β * θ * (α + oddsFun μ x) ^ (θ - 1) *
          ((1 + β * ((α + oddsFun μ x) ^ θ - α ^ θ))⁻¹ / survivalFun μ x) ^ 2 * f x from
        funext (dOmoDensity_apply μ f α β θ)]
      exact ((continuousOn_const.mul ((continuousOn_const.add hO_cont).rpow_const
        fun x hx ↦ Or.inl (hpos_arg x hx))).mul
        (((continuousOn_const.add (continuousOn_const.mul (((continuousOn_const.add
          hO_cont).rpow_const fun x hx ↦ Or.inl (hpos_arg x hx)).sub continuousOn_const))).inv₀
          hden_ne).div hS_cont (fun x hx ↦
            (by rw [survivalFun_def]; exact sub_pos.mpr hx.2 : 0 < survivalFun μ x).ne')
          |>.pow 2)).mul hf_cont
    exact hd_cont
  have hg'_deriv : ∀ x ∈ UG, HasDerivAt (dOmoCdf μ α β θ) (g' x) x := by
    intro x hx
    rw [hU_eq] at hx
    have hgx : g' x = dOmoDensity μ f α β θ x := Set.indicator_of_mem hx _
    rw [hgx]
    have hfx : ContinuousAt f x := hf_cont.continuousAt
      (((isOpen_Ioi.preimage hcont_cdf).inter (isOpen_Iio.preimage hcont_cdf)).mem_nhds hx)
    exact hasDerivAt_dOmoCdf α β θ hα hβ hθ hx.1 hx.2
      (TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hμ hf_meas.aemeasurable
        (ae_of_all _ hf_nn) hfx)
  rw [dOmoMeasure_def]
  have hmeas_eq := measureOfCdf_eq_withDensity (dOmoCdf μ α β θ) g'
    (monotone_dOmoCdf μ hα hβ hθ) (continuous_dOmoCdf hcont_cdf hα hβ hθ)
    (tendsto_dOmoCdf_atBot μ hθ) (tendsto_dOmoCdf_atTop μ hβ hθ)
    (fun x ↦ Set.indicator_nonneg (fun y _ ↦ dOmoDensity_nonneg μ hα hβ hθ (hf_nn y)) x)
    (fun x hx ↦ Set.indicator_of_notMem (hU_eq ▸ hx) _) hg'_cont hg'_deriv
  refine hmeas_eq.trans (withDensity_congr_ae ?_)
  filter_upwards [ae_dOmoDensity_eq_indicator hμ hf_meas hf_nn α β θ] with x hx
  exact congrArg ENNReal.ofReal hx

/-- Auxiliary multiplier function
$T_{\alpha,\beta,\theta}(x) = \frac{(\alpha + x)^{\theta - 1}(x + 1)}{1 + \beta((\alpha + x)^\theta
- \alpha^\theta)}$ governing the d-oMO hazard rate. -/
@[expose] noncomputable def dOmoT (α β θ x : ℝ) : ℝ :=
  ((α + x) ^ (θ - 1) * (x + 1)) / (1 + β * ((α + x) ^ θ - α ^ θ))

/-- Definitional expansion of `dOmoT`. -/
theorem dOmoT_def (α β θ x : ℝ) :
    dOmoT α β θ x =
      ((α + x) ^ (θ - 1) * (x + 1)) / (1 + β * ((α + x) ^ θ - α ^ θ)) :=
  rfl

/-- Pointwise evaluation of `dOmoT`. -/
@[simp, grind =]
theorem dOmoT_apply (α β θ x : ℝ) :
    dOmoT α β θ x =
      ((α + x) ^ (θ - 1) * (x + 1)) / (1 + β * ((α + x) ^ θ - α ^ θ)) :=
  rfl

/-- Initial value `dOmoT α β θ 0 = α ^ (θ - 1)`. -/
theorem dOmoT_zero (α β θ : ℝ) : dOmoT α β θ 0 = α ^ (θ - 1) := by
  simp [dOmoT_apply]

/-- Positivity of `dOmoT` on `[0, ∞)` when `0 < α`, `0 < β`, `0 < θ`. -/
theorem dOmoT_pos {α β θ x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hx : 0 ≤ x) :
    0 < dOmoT α β θ x := by
  rw [dOmoT_apply]
  have h1 := Real.rpow_pos_of_pos (by linarith : 0 < α + x) (θ - 1)
  have h3 := Real.rpow_le_rpow hα.le (by linarith : α ≤ α + x) hθ.le
  have hden : 0 < 1 + β * ((α + x) ^ θ - α ^ θ) := by
    linarith [mul_nonneg hβ.le (sub_nonneg.mpr h3)]
  exact div_pos (mul_pos h1 (by linarith)) hden

/-- Auxiliary function $D_{\alpha,\beta,\theta}(x) = \beta(1 - \alpha)(\alpha + x)^\theta +
(\beta \alpha^\theta - 1)(\theta x + \alpha + \theta - 1)$ determining the derivative sign of
`1 / dOmoT α β θ`. -/
@[expose] noncomputable def dOmoD (α β θ x : ℝ) : ℝ :=
  β * (1 - α) * (α + x) ^ θ + (β * α ^ θ - 1) * (θ * x + α + θ - 1)

/-- Definitional expansion of `dOmoD`. -/
theorem dOmoD_def (α β θ x : ℝ) :
    dOmoD α β θ x =
      β * (1 - α) * (α + x) ^ θ + (β * α ^ θ - 1) * (θ * x + α + θ - 1) :=
  rfl

/-- Pointwise evaluation of `dOmoD`. -/
@[simp, grind =]
theorem dOmoD_apply (α β θ x : ℝ) :
    dOmoD α β θ x =
      β * (1 - α) * (α + x) ^ θ + (β * α ^ θ - 1) * (θ * x + α + θ - 1) :=
  rfl

/-- Evaluation `dOmoD α β θ 0 = α ^ θ * β * θ - α - (θ - 1)`. -/
theorem dOmoD_zero (α β θ : ℝ) :
    dOmoD α β θ 0 = α ^ θ * β * θ - α - (θ - 1) := by
  rw [dOmoD_apply, add_zero, mul_zero, zero_add]
  ring

/-- Hazard-rate factorization for `dOmoMeasure`:
$h_{\nG}(x) = \beta \theta h_F(x) T_{\alpha,\beta,\theta}(\Lambda_F(x))$. -/
theorem hazardRate_dOmoMeasure (μ : Measure ℝ)
    (f : ℝ → ℝ) (α β θ : ℝ) (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) (x : ℝ) :
    InformationTheory.hazardRate (dOmoMeasure μ α β θ hα hβ hθ) (dOmoDensity μ f α β θ) x =
      β * θ * InformationTheory.hazardRate μ f x * dOmoT α β θ (oddsFun μ x) := by
  rcases (survivalFun_nonneg μ x).eq_or_lt with hx0 | hx_pos
  · have hG0 : survivalFun (dOmoMeasure μ α β θ hα hβ hθ) x = 0 := by
      rw [survivalFun_dOmoMeasure, ← hx0, Real.zero_rpow hθ.ne', zero_div]
    rw [InformationTheory.hazardRate_def, hG0, div_zero, InformationTheory.hazardRate_def,
      ← hx0, div_zero, mul_zero, zero_mul]
  · rw [InformationTheory.hazardRate_def, InformationTheory.hazardRate_def, dOmoDensity_apply,
      survivalFun_dOmoMeasure_eq_inv μ α β θ hα hβ hθ hx_pos, dOmoT_apply]
    have hden_ne : 1 + β * ((α + oddsFun μ x) ^ θ - α ^ θ) ≠ 0 := by
      have hle := Real.rpow_le_rpow hα (le_add_of_nonneg_right (oddsFun_nonneg μ x)) hθ.le
      linarith [mul_nonneg hβ.le (sub_nonneg.mpr hle)]
    rw [oddsFun_eq_inv_survivalFun_sub_one hx_pos, sub_add_cancel]
    field_simp [hx_pos.ne', hden_ne]

end DefinitionAndDensity

/-! ### Geometric extreme stability -/

section GeometricExtremeStability

/-- Random minimum of `N + 1` observations from an infinite sequence `ω.1 : ℕ → ℝ`, where
`ω.2 : ℕ` represents the geometric trial count minus one. -/
@[expose] noncomputable def geomMinRV (ω : (ℕ → ℝ) × ℕ) : ℝ :=
  (Finset.range (ω.2 + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos ω.2)⟩
    fun i ↦ ω.1 i

/-- Random maximum of `N + 1` observations from an infinite sequence `ω.1 : ℕ → ℝ`, where
`ω.2 : ℕ` represents the geometric trial count minus one. -/
@[expose] noncomputable def geomMaxRV (ω : (ℕ → ℝ) × ℕ) : ℝ :=
  (Finset.range (ω.2 + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos ω.2)⟩
    fun i ↦ ω.1 i

/-- Definitional expansion of `geomMinRV`. -/
theorem geomMinRV_def (ω : (ℕ → ℝ) × ℕ) :
    geomMinRV ω =
      (Finset.range (ω.2 + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos ω.2)⟩
        fun i ↦ ω.1 i :=
  rfl

/-- Definitional expansion of `geomMaxRV`. -/
theorem geomMaxRV_def (ω : (ℕ → ℝ) × ℕ) :
    geomMaxRV ω =
      (Finset.range (ω.2 + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos ω.2)⟩
        fun i ↦ ω.1 i :=
  rfl

private lemma measurable_of_prod_nat {f : (ℕ → ℝ) × ℕ → ℝ}
    (hf : ∀ n : ℕ, Measurable fun z : ℕ → ℝ ↦ f (z, n)) :
    Measurable f := by
  intro s hs
  rw [show f ⁻¹' s = ⋃ n : ℕ, ((fun z : ℕ → ℝ ↦ f (z, n)) ⁻¹' s) ×ˢ {n} by
    ext ⟨z, n⟩; simp]
  exact MeasurableSet.iUnion fun n ↦ (hf n hs).prod (measurableSet_singleton n)

/-- Borel measurability of `geomMinRV` on `(ℕ → ℝ) × ℕ`. -/
@[fun_prop]
theorem measurable_geomMinRV : Measurable geomMinRV := by
  refine measurable_of_prod_nat fun n ↦ ?_
  induction n with
  | zero => simpa [geomMinRV] using measurable_pi_apply 0
  | succ n ih =>
    have hstep : (fun z : ℕ → ℝ ↦ geomMinRV (z, n + 1)) =
        fun z ↦ min (z (n + 1)) (geomMinRV (z, n)) := by
      ext z
      refine le_antisymm (le_min ?_ ?_) ?_
      · exact Finset.inf'_le (f := fun i ↦ z i) (Finset.mem_range.mpr (Nat.lt_succ_self (n + 1)))
      · refine Finset.le_inf' _ _ fun i hi ↦ ?_
        exact Finset.inf'_le (f := fun i ↦ z i)
          (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
      · refine Finset.le_inf' _ _ fun i hi ↦ ?_
        rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hi) with hlt | rfl
        · exact (min_le_right _ _).trans (Finset.inf'_le (f := fun i ↦ z i)
            (Finset.mem_range.mpr hlt))
        · exact min_le_left _ _
    rw [hstep]
    exact (measurable_pi_apply (n + 1)).min ih

/-- Borel measurability of `geomMaxRV` on `(ℕ → ℝ) × ℕ`. -/
@[fun_prop]
theorem measurable_geomMaxRV : Measurable geomMaxRV := by
  refine measurable_of_prod_nat fun n ↦ ?_
  induction n with
  | zero => simpa [geomMaxRV] using measurable_pi_apply 0
  | succ n ih =>
    have hstep : (fun z : ℕ → ℝ ↦ geomMaxRV (z, n + 1)) =
        fun z ↦ max (z (n + 1)) (geomMaxRV (z, n)) := by
      ext z
      refine le_antisymm ?_ (max_le ?_ ?_)
      · refine Finset.sup'_le _ _ fun i hi ↦ ?_
        rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hi) with hlt | rfl
        · exact (Finset.le_sup' (f := fun i ↦ z i)
            (Finset.mem_range.mpr hlt)).trans (le_max_right _ _)
        · exact le_max_left _ _
      · exact Finset.le_sup' (f := fun i ↦ z i) (Finset.mem_range.mpr (Nat.lt_succ_self (n + 1)))
      · refine Finset.sup'_le _ _ fun i hi ↦ ?_
        exact Finset.le_sup' (f := fun i ↦ z i)
          (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
    rw [hstep]
    exact (measurable_pi_apply (n + 1)).max ih

private lemma prod_geometric_real_eq (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (p : unitInterval) (hp0 : 0 < (p : ℝ))
    {E : Set ((ℕ → ℝ) × ℕ)} (hE : MeasurableSet E) {s : Set ℝ} (hs : MeasurableSet s)
    (hslice : ∀ n : ℕ, {z : ℕ → ℝ | (z, n) ∈ E} =
      ((Finset.range (n + 1) : Finset ℕ) : Set ℕ).pi (fun _ ↦ s)) :
    ((Measure.infinitePi fun _ : ℕ ↦ ν).prod (geometricMeasure p)).real E =
      ((p : ℝ) * ν.real s) / (1 - (1 - (p : ℝ)) * ν.real s) := by
  set π : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ν
  have hp_ne : p ≠ 0 := Subtype.coe_ne_coe.mp hp0.ne'
  have hpi : ∀ n : ℕ, π {z : ℕ → ℝ | (z, n) ∈ E} = ν s ^ (n + 1) := fun n ↦ by
    rw [hslice n, Measure.infinitePi_pi (μ := fun _ : ℕ ↦ ν) (fun _ _ ↦ hs)]
    simp
  have hprod : (π.prod (geometricMeasure p)) E =
      ∑' n : ℕ, ENNReal.ofReal ((1 - (p : ℝ)) ^ n * p * ν.real s ^ (n + 1)) := by
    rw [Measure.prod_apply_symm hE, geometricMeasure_eq hp_ne, lintegral_sum_measure]
    refine tsum_congr fun n ↦ ?_
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
      show (fun x : ℕ → ℝ ↦ (x, n)) ⁻¹' E = {z : ℕ → ℝ | (z, n) ∈ E} from rfl, hpi n,
      show ν s = ENNReal.ofReal (ν.real s) from
        (ENNReal.ofReal_toReal (measure_ne_top ν s)).symm,
      ← ENNReal.ofReal_pow measureReal_nonneg, ← ENNReal.ofReal_mul (geometricMeasure_nonneg p n)]
  have h1p0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have h1p1 : 1 - (p : ℝ) < 1 := sub_lt_self 1 hp0
  have hr0 : 0 ≤ ν.real s := measureReal_nonneg
  have hr1 : ν.real s ≤ 1 := by
    rw [measureReal_def]
    exact ENNReal.toReal_mono ENNReal.one_ne_top
      ((measure_mono (Set.subset_univ s)).trans measure_univ.le)
  have hq0 : 0 ≤ (1 - (p : ℝ)) * ν.real s := mul_nonneg h1p0 hr0
  have hq1 : (1 - (p : ℝ)) * ν.real s < 1 := (mul_le_of_le_one_right h1p0 hr1).trans_lt h1p1
  have hterm : (fun n : ℕ ↦ (1 - (p : ℝ)) ^ n * p * ν.real s ^ (n + 1)) =
      fun n : ℕ ↦ ((p : ℝ) * ν.real s) * ((1 - (p : ℝ)) * ν.real s) ^ n := by
    ext n; rw [pow_succ, mul_pow]; ring
  have hsum : (∑' n : ℕ, (1 - (p : ℝ)) ^ n * p * ν.real s ^ (n + 1)) =
      ((p : ℝ) * ν.real s) / (1 - (1 - (p : ℝ)) * ν.real s) := by
    rw [hterm, ((hasSum_geometric_of_lt_one hq0 hq1).mul_left ((p : ℝ) * ν.real s)).tsum_eq,
      div_eq_mul_inv]
  have hsumm : Summable fun n : ℕ ↦ (1 - (p : ℝ)) ^ n * p * ν.real s ^ (n + 1) := by
    rw [hterm]; exact (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hnonneg : ∀ n : ℕ, 0 ≤ (1 - (p : ℝ)) ^ n * p * ν.real s ^ (n + 1) := fun n ↦
    mul_nonneg (geometricMeasure_nonneg p n) (pow_nonneg hr0 (n + 1))
  rw [measureReal_def, hprod, ← ENNReal.ofReal_tsum_of_nonneg hnonneg hsumm, hsum,
    ENNReal.toReal_ofReal (div_nonneg (mul_nonneg hp0.le hr0) (sub_pos.mpr hq1).le)]

/-- Geometric minimum stability of the d-oMO family: for independent d-oMO random variables
$X_0, X_1, \dots$ and an independent geometric count $N + 1$ with success probability
$p \in (0, 1]$, $\min_{0 \le i \le N} X_i$ follows the d-oMO distribution with parameter
$\beta / p$. -/
theorem dOmoMeasure_geomMin (μ : Measure ℝ)
    (α β θ : ℝ) (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) :
    ((Measure.infinitePi fun _ : ℕ ↦ dOmoMeasure μ α β θ hα hβ hθ).prod
        (geometricMeasure p)).map geomMinRV =
      dOmoMeasure μ α (β / p) θ hα (div_pos hβ hp0) hθ := by
  set ν := dOmoMeasure μ α β θ hα hβ hθ
  set P := (Measure.infinitePi fun _ : ℕ ↦ ν).prod (geometricMeasure p)
  have _ : IsProbabilityMeasure (P.map geomMinRV) :=
    ⟨by rw [Measure.map_apply measurable_geomMinRV MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  refine (survivalFun_eq_iff _ _).mp fun x ↦ ?_
  have hS_surv : survivalFun (P.map geomMinRV) x =
      ((p : ℝ) * survivalFun ν x) / (1 - (1 - (p : ℝ)) * survivalFun ν x) := by
    rw [survivalFun_eq_measureReal_Ioi, measureReal_def,
      Measure.map_apply measurable_geomMinRV measurableSet_Ioi, ← measureReal_def,
      survivalFun_eq_measureReal_Ioi]
    exact prod_geometric_real_eq ν p hp0 (measurable_geomMinRV measurableSet_Ioi)
      measurableSet_Ioi fun n ↦ by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, Set.mem_pi, Finset.mem_coe,
          Finset.mem_range, Nat.lt_succ_iff]
        exact ⟨fun h i hi ↦ h.trans_le (Finset.inf'_le (f := fun i ↦ z i)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))),
          fun h ↦ (Finset.lt_inf'_iff _).mpr fun i hi ↦
            h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))⟩
  rw [hS_surv, survivalFun_dOmoMeasure μ α β θ hα hβ hθ x,
    survivalFun_dOmoMeasure μ α (β / p) θ hα (div_pos hβ hp0) hθ x]
  set N : ℝ := β * ((α * survivalFun μ x + cdf μ x) ^ θ - (α * survivalFun μ x) ^ θ)
  have hden1 : survivalFun μ x ^ θ + N ≠ 0 := (dOmoCdf_denom_pos μ hα hβ hθ x).ne'
  have hden2 : survivalFun μ x ^ θ + N / p ≠ 0 := by
    convert (dOmoCdf_denom_pos μ hα (div_pos hβ hp0) hθ x).ne' using 2; simp only [N]; ring
  rw [show (β / p) * ((α * survivalFun μ x + cdf μ x) ^ θ - (α * survivalFun μ x) ^ θ) = N / p by
    simp only [N]; ring]
  have h1m : 1 - (1 - (p : ℝ)) * (survivalFun μ x ^ θ / (survivalFun μ x ^ θ + N)) =
      ((p : ℝ) * survivalFun μ x ^ θ + N) / (survivalFun μ x ^ θ + N) := by field_simp; ring
  rw [h1m]
  field_simp [hp0.ne', hden1, hden2]

/-- Geometric maximum stability of the d-oMO family: for independent d-oMO random variables
$X_0, X_1, \dots$ and an independent geometric count $N + 1$ with success probability
$p \in (0, 1]$, $\max_{0 \le i \le N} X_i$ follows the d-oMO distribution with parameter
$\beta p$. -/
theorem dOmoMeasure_geomMax (μ : Measure ℝ)
    (α β θ : ℝ) (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) :
    ((Measure.infinitePi fun _ : ℕ ↦ dOmoMeasure μ α β θ hα hβ hθ).prod
        (geometricMeasure p)).map geomMaxRV =
      dOmoMeasure μ α (β * p) θ hα (mul_pos hβ hp0) hθ := by
  set ν := dOmoMeasure μ α β θ hα hβ hθ
  set P := (Measure.infinitePi fun _ : ℕ ↦ ν).prod (geometricMeasure p)
  have _ : IsProbabilityMeasure (P.map geomMaxRV) :=
    ⟨by rw [Measure.map_apply measurable_geomMaxRV MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  refine (survivalFun_eq_iff _ _).mp fun x ↦ ?_
  rw [survivalFun_def, survivalFun_def]
  congr 1
  have hF_cdf : cdf (P.map geomMaxRV) x =
      ((p : ℝ) * cdf ν x) / (1 - (1 - (p : ℝ)) * cdf ν x) := by
    rw [cdf_eq_real, measureReal_def, Measure.map_apply measurable_geomMaxRV measurableSet_Iic,
      ← measureReal_def, cdf_eq_real]
    exact prod_geometric_real_eq ν p hp0 (measurable_geomMaxRV measurableSet_Iic)
      measurableSet_Iic fun n ↦ by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, Set.mem_pi, Finset.mem_coe,
          Finset.mem_range, Nat.lt_succ_iff]
        exact ⟨fun h i hi ↦ (Finset.le_sup' (f := fun i ↦ z i)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans h,
          fun h ↦ (Finset.sup'_le_iff _ _).mpr fun i hi ↦
            h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))⟩
  rw [hF_cdf, cdf_dOmoMeasure μ α β θ hα hβ hθ x,
    cdf_dOmoMeasure μ α (β * p) θ hα (mul_pos hβ hp0) hθ x]
  set N : ℝ := β * ((α * survivalFun μ x + cdf μ x) ^ θ - (α * survivalFun μ x) ^ θ)
  have hden1 : survivalFun μ x ^ θ + N ≠ 0 := (dOmoCdf_denom_pos μ hα hβ hθ x).ne'
  have hden2 : survivalFun μ x ^ θ + p * N ≠ 0 := by
    convert (dOmoCdf_denom_pos μ hα (mul_pos hβ hp0) hθ x).ne' using 2; simp only [N]; ring
  rw [show (β * p) * ((α * survivalFun μ x + cdf μ x) ^ θ - (α * survivalFun μ x) ^ θ) = p * N by
    simp only [N]; ring]
  have h1m : 1 - (1 - (p : ℝ)) * (N / (survivalFun μ x ^ θ + N)) =
      (survivalFun μ x ^ θ + (p : ℝ) * N) / (survivalFun μ x ^ θ + N) := by field_simp; ring
  rw [h1m]
  field_simp [hden1, hden2]

/-- Combined geometric extreme stability theorem for `dOmoMeasure` for all $p \in (0, 1]$. -/
theorem dOmoMeasure_geomStab (μ : Measure ℝ)
    (α β θ : ℝ) (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) :
    ((Measure.infinitePi fun _ : ℕ ↦ dOmoMeasure μ α β θ hα hβ hθ).prod
        (geometricMeasure p)).map geomMinRV =
      dOmoMeasure μ α (β / p) θ hα (div_pos hβ hp0) hθ ∧
    ((Measure.infinitePi fun _ : ℕ ↦ dOmoMeasure μ α β θ hα hβ hθ).prod
        (geometricMeasure p)).map geomMaxRV =
      dOmoMeasure μ α (β * p) θ hα (mul_pos hβ hp0) hθ :=
  ⟨dOmoMeasure_geomMin μ α β θ hα hβ hθ p hp0,
   dOmoMeasure_geomMax μ α β θ hα hβ hθ p hp0⟩

end GeometricExtremeStability

end Papers.arxiv_2411_03828
