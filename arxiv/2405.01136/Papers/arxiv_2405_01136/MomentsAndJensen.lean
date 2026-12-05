module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingchao Li, Mohammed El-Hajjar, Yanshi
   Sun, Ibrahim Hemadeh, Yingming Tsai, Arman Shojaeifard, Lajos Hanzo, "Achievable Rate
   Analysis of Intelligent Omni-Surface Assisted NOMA Holographic MIMO Systems",
   arXiv:2405.01136 (v1), https://arxiv.org/abs/2405.01136, DOI:
   https://doi.org/10.1109/TVT.2023.3346791. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.IntervalJensen.Basic
public import PaperLib.Probability.Distributions.GammaMomentMatching
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2405_01136.Defs
public import TauCeti.Probability.Distributions.InverseGamma.Moments
public import TauCeti.Probability.Distributions.Nakagami.Moments

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jensen Ergodic Rate Bounds, Nakagami Channel Moments (Lemma 1), and Inverse-Gamma Moment Matching

Formalizes Section III (up to Theorem 1) of `arXiv:2405.01136v1`:

1. **Jensen's Inequality Ergodic Rate Lower Bounds (Eqs. (10)–(13), `TAMS.tex:203-240`)**:
   Convexity of `z ↦ log₂(1 + a / (b + c * z))` on `(0, ∞)` and measure-theoretic Jensen lower
   bounds `ergodicRateLowerBoundUE1_le_integral_nomaRateUE1` and
   `ergodicRateLowerBoundUE2_le_integral_nomaRateUE2`.
2. **Exact Unit-Spread Nakagami-`m` Raw Moments and Variance Cumulant Positivity
   (`TAMS.tex:270-272, 314`)**:
   Derivations of `nakagamiRawMoment1`..`nakagamiRawMoment4` as Bochner integrals against
   `TauCeti.Probability.nakagamiMeasure m 1`, identification with
   `ProbabilityTheory.nakagamiFirstMoment`, and strict positivity of `nakagamiRawMoment1` and
   `nakagamiCumulant2`.
3. **Lemma 1: Second and Fourth Moments of the Co-Phased Equivalent Channel
   (Eqs. (14)–(15), `TAMS.tex:242-282`)**:
   Distinct-index multinomial summation formulas `channelSecondMomentDistinctSum` and
   `channelFourthMomentDistinctSum`, Newton--Girard power-sum polynomial reductions to
   `channelSecondMomentPoly` and `channelFourthMomentPoly` on discrete power sums
   `gammaPowerSum1`..`gammaPowerSum4`, full measure-theoretic expectation proofs for independent
   Nakagami-`m` fading variables, the single-element aperture partition identity
   `impingingEnergy_singleElement_eq_apertureIntegralA2`, and the finite-`N` discrete-to-continuous
   errata counterexample `gammaPowerSum1_ne_apertureIntegralA1_singleElement`.
4. **Gamma / Inverse-Gamma Moment Matching and Cumulant Reduction
   (Eqs. (16)–(19), `TAMS.tex:284-315`)**:
   Two-moment Gamma and Inverse-Gamma parameter definitions `momentMatchedGammaShape`,
   `momentMatchedGammaScale`, and `momentMatchedInverseGammaRate`, exact Inverse-Gamma expectation
   `integral_id_inverseGammaMeasure_momentMatched_eq`, algebraic cumulant reduction
   `channelMomentRatio_eq_etaFactor`, and closed-form rate lower-bound substitutions
   `ergodicRateLowerBoundUE1_etaFactor_eq_rateLowerBoundUE1` and
   `ergodicRateLowerBoundUE2_etaFactor_eq_rateLowerBoundUE2`.

## Main declarations

* `Papers.arxiv_2405_01136.convexOn_Ioi_logb_one_add_div`,
  `Papers.arxiv_2405_01136.ergodicRateLowerBoundUE1_le_integral_nomaRateUE1`,
  `Papers.arxiv_2405_01136.ergodicRateLowerBoundUE2_le_integral_nomaRateUE2`.
* `Papers.arxiv_2405_01136.integral_id_nakagamiMeasure_unit`,
  `Papers.arxiv_2405_01136.integral_sq_nakagamiMeasure_unit`,
  `Papers.arxiv_2405_01136.integral_cube_nakagamiMeasure_unit`,
  `Papers.arxiv_2405_01136.integral_quartic_nakagamiMeasure_unit`,
  `Papers.arxiv_2405_01136.nakagamiRawMoment1_eq_nakagamiFirstMoment`,
  `Papers.arxiv_2405_01136.nakagamiRawMoment1_pos`,
  `Papers.arxiv_2405_01136.nakagamiCumulant2_pos`.
* `Papers.arxiv_2405_01136.channelSecondMomentDistinctSum`,
  `Papers.arxiv_2405_01136.channelFourthMomentDistinctSum`,
  `Papers.arxiv_2405_01136.channelSecondMomentDistinctSum_eq_poly`,
  `Papers.arxiv_2405_01136.channelFourthMomentDistinctSum_eq_poly`,
  `Papers.arxiv_2405_01136.integral_equivalentChannel_sq_eq`,
  `Papers.arxiv_2405_01136.integral_equivalentChannel_sq_eq_poly`,
  `Papers.arxiv_2405_01136.integral_equivalentChannel_pow_four_eq`,
  `Papers.arxiv_2405_01136.integral_equivalentChannel_pow_four_eq_poly`,
  `Papers.arxiv_2405_01136.impingingEnergy_singleElement_eq_apertureIntegralA2`,
  `Papers.arxiv_2405_01136.gammaPowerSum1_ne_apertureIntegralA1_singleElement`.
* `Papers.arxiv_2405_01136.momentMatchedGammaShape`,
  `Papers.arxiv_2405_01136.momentMatchedGammaScale`,
  `Papers.arxiv_2405_01136.momentMatchedInverseGammaRate`,
  `Papers.arxiv_2405_01136.integral_id_inverseGammaMeasure_momentMatched`,
  `Papers.arxiv_2405_01136.momentMatchedInverseGammaMean_eq`,
  `Papers.arxiv_2405_01136.integral_id_inverseGammaMeasure_momentMatched_eq`,
  `Papers.arxiv_2405_01136.channelMomentRatio_eq_etaFactor`,
  `Papers.arxiv_2405_01136.ergodicRateLowerBoundUE1_etaFactor_eq_rateLowerBoundUE1`,
  `Papers.arxiv_2405_01136.ergodicRateLowerBoundUE2_etaFactor_eq_rateLowerBoundUE2`.

## Source correspondence

* `TAMS.tex` (`\label{Performance_Analysis}`, `TAMS.tex:200-315`):
  - `\label{NOMA_Design_3}`–`\label{NOMA_Design_6}` (`TAMS.tex:203-240`):
    `convexOn_Ioi_logb_one_add_div`, `ergodicRateLowerBoundUE1_le_integral_nomaRateUE1`,
    `ergodicRateLowerBoundUE2_le_integral_nomaRateUE2`.
  - `\label{lemma_1}`, `\label{NOMA_Design_8}` (`TAMS.tex:242-282`):
    `integral_id_nakagamiMeasure_unit`..`integral_quartic_nakagamiMeasure_unit`,
    `channelSecondMomentDistinctSum`, `channelFourthMomentDistinctSum`,
    `channelSecondMomentDistinctSum_eq_poly`, `channelFourthMomentDistinctSum_eq_poly`,
    `integral_equivalentChannel_sq_eq`, `integral_equivalentChannel_sq_eq_poly`,
    `integral_equivalentChannel_pow_four_eq`, `integral_equivalentChannel_pow_four_eq_poly`,
    `impingingEnergy_singleElement_eq_apertureIntegralA2`.
  - `\label{NOMA_Design_13}`–`\label{NOMA_Design_15}` (`TAMS.tex:284-315`):
    `nakagamiCumulant2_pos`, `momentMatchedGammaShape`, `momentMatchedGammaScale`,
    `momentMatchedInverseGammaRate`, `integral_id_inverseGammaMeasure_momentMatched_eq`,
    `channelMomentRatio_eq_etaFactor`,
    `ergodicRateLowerBoundUE1_etaFactor_eq_rateLowerBoundUE1`,
    `ergodicRateLowerBoundUE2_etaFactor_eq_rateLowerBoundUE2`.

## Formalization Notes

* In Lemma 1 (`\label{lemma_1}`, Eqs. and,
  `TAMS.tex:247-249, 256-275`), the algebraic transition from the distinct-index summation formulas
  to the polynomial expressions holds identically for the discrete power sums
  `(gammaPowerSum1 γ, gammaPowerSum2 γ, gammaPowerSum3 γ, gammaPowerSum4 γ)`, whereas for finite
  `N` (`p ≠ 1`) the discrete power sums `S_p` do not equal the continuous aperture integrals `A_p`
   rigorously except for `p = 1` (`S₂ = A₂`); see
  `gammaPowerSum1_ne_apertureIntegralA1_singleElement` and `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_01136

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability

/-! ### Section III.A: Convexity and Jensen Ergodic Rate Lower Bounds (Eqs. (10)–(13)) -/

private lemma hasDerivAt_log_one_add_div {a b c z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hz : 0 < z) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 + a / (b + c * t)))
      (-(a * c) / ((b + c * z) * (a + b + c * z))) z := by
  have hbz : 0 < b + c * z := by positivity
  have habz : 0 < a + b + c * z := by positivity
  have h1pos : 0 < 1 + a / (b + c * z) := by positivity
  have hlin : HasDerivAt (fun t : ℝ ↦ b + c * t) c z := by
    simpa using (hasDerivAt_id z).const_mul c |>.const_add b
  have hdiv : HasDerivAt (fun t : ℝ ↦ a / (b + c * t)) (-(a * c) / (b + c * z) ^ 2) z := by
    have hinv := hlin.inv hbz.ne'
    have hmul := hinv.const_mul a
    convert hmul using 1
    · ext t
      dsimp
      ring
    · ring
  have hadd : HasDerivAt (fun t : ℝ ↦ 1 + a / (b + c * t)) (-(a * c) / (b + c * z) ^ 2) z := by
    simpa using hdiv.const_add 1
  have hlog := hadd.log h1pos.ne'
  convert hlog using 1
  have hsum : 1 + a / (b + c * z) = (a + b + c * z) / (b + c * z) := by
    field_simp [hbz.ne']
    ring
  rw [hsum]
  field_simp [hbz.ne', habz.ne']

private lemma convexOn_Ioi_log_one_add_div {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun z : ℝ ↦ Real.log (1 + a / (b + c * z))) := by
  have hderiv_eq : ∀ z ∈ Set.Ioi (0 : ℝ),
      deriv (fun t : ℝ ↦ Real.log (1 + a / (b + c * t))) z =
        -(a * c) / ((b + c * z) * (a + b + c * z)) :=
    fun z hz ↦ (hasDerivAt_log_one_add_div ha hb hc hz).deriv
  have hdiff : DifferentiableOn ℝ (fun z : ℝ ↦ Real.log (1 + a / (b + c * z)))
      (Set.Ioi (0 : ℝ)) :=
    fun z hz ↦ (hasDerivAt_log_one_add_div ha hb hc hz).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn (deriv (fun t : ℝ ↦ Real.log (1 + a / (b + c * t))))
      (interior (Set.Ioi (0 : ℝ))) := by
    rw [interior_Ioi]
    intro x hx y hy hxy
    rw [hderiv_eq x hx, hderiv_eq y hy]
    change 0 < x at hx
    change 0 < y at hy
    have hbx : 0 < b + c * x := by positivity
    have habx : 0 < a + b + c * x := by positivity
    have hby : b + c * x ≤ b + c * y := by linarith [mul_le_mul_of_nonneg_left hxy hc.le]
    have haby : a + b + c * x ≤ a + b + c * y := by linarith
    have hprod_pos : 0 < (b + c * x) * (a + b + c * x) := mul_pos hbx habx
    have hprod_le : (b + c * x) * (a + b + c * x) ≤ (b + c * y) * (a + b + c * y) :=
      mul_le_mul hby haby habx.le (hbx.le.trans hby)
    have hdiv_le : (a * c) / ((b + c * y) * (a + b + c * y)) ≤
        (a * c) / ((b + c * x) * (a + b + c * x)) :=
      div_le_div_of_nonneg_left (mul_nonneg ha hc.le) hprod_pos hprod_le
    simpa [neg_div] using neg_le_neg hdiv_le
  exact hmono.convexOn_of_deriv (convex_Ioi 0) hdiff.continuousOn
    (by simpa [interior_Ioi] using hdiff)

/-- For non-negative signal numerator `a ≥ 0`, non-negative interference coefficient `b ≥ 0`, and
strictly positive noise variance `c > 0`, the reciprocal-channel rate function
`z ↦ log₂(1 + a / (b + c * z))` is convex on `(0, ∞)`. -/
theorem convexOn_Ioi_logb_one_add_div {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun z : ℝ ↦ Real.logb 2 (1 + a / (b + c * z))) := by
  have hlog2 : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_pos one_lt_two).le
  have hsmul := (convexOn_Ioi_log_one_add_div ha hb hc).smul hlog2
  convert hsmul using 1
  ext z
  simp [Real.logb, div_eq_inv_mul]

/-- **Jensen Ergodic Rate Lower Bound for UE-1** (Eqs. (10) and (12), `TAMS.tex:204-233`): for any
probability measure `P` and a.e.-nonzero channel gain `h₁` with `(h₁ ^ 2)⁻¹` and `nomaRateUE1`
integrable, UE-1's ergodic achievable rate is bounded below by `ergodicRateLowerBoundUE1` evaluated
at `𝔼[(h₁ ^ 2)⁻¹]`. -/
theorem ergodicRateLowerBoundUE1_le_integral_nomaRateUE1
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ κ1 κ2 εu1 εu2 εv σw1Sq : ℝ} {h1 : Ω → ℝ}
    (hρ : 0 ≤ ρ) (hκ1 : 0 ≤ κ1) (hκ2 : 0 ≤ κ2) (hκ : κ1 + κ2 = 1)
    (hεu1_0 : 0 ≤ εu1) (hεu1_1 : εu1 ≤ 1)
    (hεu2_0 : 0 ≤ εu2) (hεu2_1 : εu2 ≤ 1)
    (hεv_0 : 0 ≤ εv) (hεv_1 : εv ≤ 1) (hσ : 0 < σw1Sq)
    (hh1 : ∀ᵐ ω ∂P, h1 ω ≠ 0)
    (hint_inv : Integrable (fun ω ↦ (h1 ω ^ 2)⁻¹) P)
    (hint_rate : Integrable (fun ω ↦ nomaRateUE1 ρ κ1 κ2 εu1 εu2 εv σw1Sq (h1 ω)) P) :
    ergodicRateLowerBoundUE1 ρ κ1 κ2 εu1 εu2 εv σw1Sq (∫ ω, (h1 ω ^ 2)⁻¹ ∂P) ≤
      ∫ ω, nomaRateUE1 ρ κ1 κ2 εu1 εu2 εv σw1Sq (h1 ω) ∂P := by
  have ha : 0 ≤ ρ * κ1 * εu1 * εv := by positivity
  have h1_prod : εu1 * εv ≤ 1 := by nlinarith
  have h2_prod : εu2 * εv ≤ 1 := by nlinarith
  have hb_factor : 0 ≤ 1 - κ1 * εu1 * εv - κ2 * εu2 * εv := by
    have heq : 1 - κ1 * εu1 * εv - κ2 * εu2 * εv =
        κ1 * (1 - εu1 * εv) + κ2 * (1 - εu2 * εv) := by linarith
    rw [heq]
    exact add_nonneg (mul_nonneg hκ1 (sub_nonneg.mpr h1_prod))
      (mul_nonneg hκ2 (sub_nonneg.mpr h2_prod))
  have hb : 0 ≤ ρ * (1 - κ1 * εu1 * εv - κ2 * εu2 * εv) := mul_nonneg hρ hb_factor
  have hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ))
      (fun z : ℝ ↦ nomaRateUE1Inv ρ κ1 κ2 εu1 εu2 εv σw1Sq z) := by
    simpa only [nomaRateUE1Inv_def] using convexOn_Ioi_logb_one_add_div ha hb hσ
  have hmem : ∀ᵐ ω ∂P, (h1 ω ^ 2)⁻¹ ∈ Set.Ioi (0 : ℝ) :=
    hh1.mono fun ω hne ↦ inv_pos.mpr (sq_pos_of_ne_zero hne)
  have hae_eq : (fun ω ↦ nomaRateUE1Inv ρ κ1 κ2 εu1 εu2 εv σw1Sq (h1 ω ^ 2)⁻¹) =ᵐ[P]
      fun ω ↦ nomaRateUE1 ρ κ1 κ2 εu1 εu2 εv σw1Sq (h1 ω) :=
    hh1.mono fun ω hne ↦ (nomaRateUE1_eq_nomaRateUE1Inv hκ hne).symm
  have hint_comp : Integrable
      (fun ω ↦ nomaRateUE1Inv ρ κ1 κ2 εu1 εu2 εv σw1Sq (h1 ω ^ 2)⁻¹) P :=
    hint_rate.congr hae_eq.symm
  have hjen := PaperLib.ConvexOn.map_integral_le_real hconv hmem hint_inv hint_comp
  rwa [integral_congr_ae hae_eq] at hjen

/-- **Jensen Ergodic Rate Lower Bound for UE-2** (Eqs. (11) and (13), `TAMS.tex:216-239`): for any
probability measure `P` and a.e.-nonzero channel gain `h₂` with `(h₂ ^ 2)⁻¹` and `nomaRateUE2`
integrable, UE-2's ergodic achievable rate is bounded below by `ergodicRateLowerBoundUE2` evaluated
at `𝔼[(h₂ ^ 2)⁻¹]`. -/
theorem ergodicRateLowerBoundUE2_le_integral_nomaRateUE2
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ κ1 κ2 εu2 εv σw2Sq : ℝ} {h2 : Ω → ℝ}
    (hρ : 0 ≤ ρ) (hκ1 : 0 ≤ κ1) (hκ2 : 0 ≤ κ2) (hκ : κ1 + κ2 = 1)
    (hεu2_0 : 0 ≤ εu2) (hεu2_1 : εu2 ≤ 1)
    (hεv_0 : 0 ≤ εv) (hεv_1 : εv ≤ 1) (hσ : 0 < σw2Sq)
    (hh2 : ∀ᵐ ω ∂P, h2 ω ≠ 0)
    (hint_inv : Integrable (fun ω ↦ (h2 ω ^ 2)⁻¹) P)
    (hint_rate : Integrable (fun ω ↦ nomaRateUE2 ρ κ1 κ2 εu2 εv σw2Sq (h2 ω)) P) :
    ergodicRateLowerBoundUE2 ρ κ2 εu2 εv σw2Sq (∫ ω, (h2 ω ^ 2)⁻¹ ∂P) ≤
      ∫ ω, nomaRateUE2 ρ κ1 κ2 εu2 εv σw2Sq (h2 ω) ∂P := by
  have ha : 0 ≤ ρ * κ2 * εu2 * εv := by positivity
  have h2_prod : εu2 * εv ≤ 1 := by nlinarith
  have hb_factor : 0 ≤ 1 - κ2 * εu2 * εv := by
    have heq : 1 - κ2 * εu2 * εv = κ2 * (1 - εu2 * εv) + κ1 := by linarith
    rw [heq]
    exact add_nonneg (mul_nonneg hκ2 (sub_nonneg.mpr h2_prod)) hκ1
  have hb : 0 ≤ ρ * (1 - κ2 * εu2 * εv) := mul_nonneg hρ hb_factor
  have hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ))
      (fun z : ℝ ↦ nomaRateUE2Inv ρ κ2 εu2 εv σw2Sq z) := by
    simpa only [nomaRateUE2Inv_def] using convexOn_Ioi_logb_one_add_div ha hb hσ
  have hmem : ∀ᵐ ω ∂P, (h2 ω ^ 2)⁻¹ ∈ Set.Ioi (0 : ℝ) :=
    hh2.mono fun ω hne ↦ inv_pos.mpr (sq_pos_of_ne_zero hne)
  have hae_eq : (fun ω ↦ nomaRateUE2Inv ρ κ2 εu2 εv σw2Sq (h2 ω ^ 2)⁻¹) =ᵐ[P]
      fun ω ↦ nomaRateUE2 ρ κ1 κ2 εu2 εv σw2Sq (h2 ω) :=
    hh2.mono fun ω hne ↦ (nomaRateUE2_eq_nomaRateUE2Inv hκ hne).symm
  have hint_comp : Integrable
      (fun ω ↦ nomaRateUE2Inv ρ κ2 εu2 εv σw2Sq (h2 ω ^ 2)⁻¹) P :=
    hint_rate.congr hae_eq.symm
  have hjen := PaperLib.ConvexOn.map_integral_le_real hconv hmem hint_inv hint_comp
  rwa [integral_congr_ae hae_eq] at hjen

/-! ### Section III.B: Exact Unit-Spread Nakagami-`m` Raw Moments and Variance Positivity -/

/-- Exact first raw moment `∫ x, x ∂nakagamiMeasure m 1 = nakagamiRawMoment1 m` of a unit-spread
Nakagami-`m` law (`TAMS.tex:270-271`). -/
theorem integral_id_nakagamiMeasure_unit {m : ℝ} (hm : 0 < m) :
    ∫ x, x ∂nakagamiMeasure m 1 = nakagamiRawMoment1 m := by
  rw [TauCeti.Probability.integral_id_nakagamiMeasure hm zero_lt_one, nakagamiRawMoment1_def,
    Real.sqrt_eq_rpow]
  ring

/-- Exact second raw moment `∫ x, x ^ 2 ∂nakagamiMeasure m 1 = nakagamiRawMoment2` (`= 1`) of a
unit-spread Nakagami-`m` law (`TAMS.tex:271`). -/
theorem integral_sq_nakagamiMeasure_unit {m : ℝ} (hm : 0 < m) :
    ∫ x, x ^ 2 ∂nakagamiMeasure m 1 = nakagamiRawMoment2 := by
  rw [TauCeti.Probability.integral_sq_nakagamiMeasure hm zero_lt_one, nakagamiRawMoment2_def]

/-- Exact third raw moment `∫ x, x ^ 3 ∂nakagamiMeasure m 1 = nakagamiRawMoment3 m` of a
unit-spread Nakagami-`m` law (`TAMS.tex:271-272`). -/
theorem integral_cube_nakagamiMeasure_unit {m : ℝ} (hm : 0 < m) :
    ∫ x, x ^ 3 ∂nakagamiMeasure m 1 = nakagamiRawMoment3 m := by
  rw [TauCeti.Probability.integral_pow_nakagamiMeasure hm zero_lt_one 3, nakagamiRawMoment3_def]
  push_cast
  ring

/-- Exact fourth raw moment `∫ x, x ^ 4 ∂nakagamiMeasure m 1 = nakagamiRawMoment4 m` (`= 1 + 1 / m`)
of a unit-spread Nakagami-`m` law (`TAMS.tex:272`). -/
theorem integral_quartic_nakagamiMeasure_unit {m : ℝ} (hm : 0 < m) :
    ∫ x, x ^ 4 ∂nakagamiMeasure m 1 = nakagamiRawMoment4 m := by
  rw [TauCeti.Probability.integral_pow_nakagamiMeasure hm zero_lt_one 4, nakagamiRawMoment4_def]
  have h42 : ((4 : ℕ) : ℝ) / 2 = 2 := by norm_num
  rw [h42, Real.rpow_two]
  have hGm : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
  have hG2 : Real.Gamma (m + 2) = (m + 1) * m * Real.Gamma m := by
    rw [show m + 2 = (m + 1) + 1 by ring, Real.Gamma_add_one (by linarith),
      Real.Gamma_add_one hm.ne']
    ring
  rw [hG2]
  field_simp [hm.ne', hGm]

/-- Identification of `nakagamiRawMoment1 m` with `ProbabilityTheory.nakagamiFirstMoment m 1`. -/
theorem nakagamiRawMoment1_eq_nakagamiFirstMoment {m : ℝ} (hm : 0 < m) :
    nakagamiRawMoment1 m = ProbabilityTheory.nakagamiFirstMoment m 1 := by
  rw [← integral_id_nakagamiMeasure_unit hm,
    ProbabilityTheory.integral_id_nakagamiMeasure_eq hm zero_lt_one]

/-- Strict positivity of the first Nakagami raw moment `μ_{i,1} = nakagamiRawMoment1 m` for
`0 < m`. -/
theorem nakagamiRawMoment1_pos {m : ℝ} (hm : 0 < m) :
    0 < nakagamiRawMoment1 m := by
  rw [nakagamiRawMoment1_eq_nakagamiFirstMoment hm]
  exact ProbabilityTheory.nakagamiFirstMoment_pos hm zero_lt_one

/-- Strict positivity of the second Nakagami cumulant (variance)
`ι_{i,2} = μ_{i,2} - μ_{i,1}^2 = 1 - μ_{i,1}^2` for `0 < m` (`TAMS.tex:314`). -/
theorem nakagamiCumulant2_pos {m : ℝ} (hm : 0 < m) :
    0 < nakagamiCumulant2 m := by
  rw [nakagamiCumulant2_def, nakagamiRawMoment2_def,
    nakagamiRawMoment1_eq_nakagamiFirstMoment hm]
  exact ProbabilityTheory.sub_sq_nakagamiFirstMoment_pos hm zero_lt_one

/-! ### Section III.C: Lemma 1 — Distinct-Index Multinomial Sums and Polynomial Identities -/

/-- Exact distinct-index summation formula for the first moment `𝔼[|h_i|^2]` of the squared
equivalent channel gain (Lemma 1, Eq. (14), `TAMS.tex:247-248`). -/
def channelSecondMomentDistinctSum {N : ℕ} (ϱi βi m : ℝ) (γ : Fin N → ℝ) : ℝ :=
  ϱi * βi ^ 2 *
    (nakagamiRawMoment2 * ∑ n : Fin N, γ n +
      nakagamiRawMoment1 m ^ 2 *
        ∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1, √(γ n1) * √(γ n2))

theorem channelSecondMomentDistinctSum_def {N : ℕ} (ϱi βi m : ℝ) (γ : Fin N → ℝ) :
    channelSecondMomentDistinctSum ϱi βi m γ =
      ϱi * βi ^ 2 *
        (nakagamiRawMoment2 * ∑ n : Fin N, γ n +
          nakagamiRawMoment1 m ^ 2 *
            ∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1, √(γ n1) * √(γ n2)) := by rfl

/-- Exact distinct-index summation formula for the second moment `𝔼[|h_i|^4]` of the squared
equivalent channel gain (Lemma 1, Eq. (15), `TAMS.tex:256-264`). -/
def channelFourthMomentDistinctSum {N : ℕ} (ϱi βi m : ℝ) (γ : Fin N → ℝ) : ℝ :=
  ϱi ^ 2 * βi ^ 4 *
    (nakagamiRawMoment4 m * ∑ n : Fin N, γ n ^ 2 +
      4 * nakagamiRawMoment3 m * nakagamiRawMoment1 m *
        (∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1, √(γ n1) ^ 3 * √(γ n2)) +
      3 * nakagamiRawMoment2 ^ 2 *
        (∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1, γ n1 * γ n2) +
      6 * nakagamiRawMoment2 * nakagamiRawMoment1 m ^ 2 *
        (∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1,
          ∑ n3 ∈ (Finset.univ.erase n1).erase n2, γ n1 * √(γ n2) * √(γ n3)) +
      nakagamiRawMoment1 m ^ 4 *
        (∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1,
          ∑ n3 ∈ (Finset.univ.erase n1).erase n2,
            ∑ n4 ∈ ((Finset.univ.erase n1).erase n2).erase n3,
              √(γ n1) * √(γ n2) * √(γ n3) * √(γ n4)))

theorem channelFourthMomentDistinctSum_def {N : ℕ} (ϱi βi m : ℝ) (γ : Fin N → ℝ) :
    channelFourthMomentDistinctSum ϱi βi m γ =
      ϱi ^ 2 * βi ^ 4 *
        (nakagamiRawMoment4 m * ∑ n : Fin N, γ n ^ 2 +
          4 * nakagamiRawMoment3 m * nakagamiRawMoment1 m *
            (∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1, √(γ n1) ^ 3 * √(γ n2)) +
          3 * nakagamiRawMoment2 ^ 2 *
            (∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1, γ n1 * γ n2) +
          6 * nakagamiRawMoment2 * nakagamiRawMoment1 m ^ 2 *
            (∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1,
              ∑ n3 ∈ (Finset.univ.erase n1).erase n2, γ n1 * √(γ n2) * √(γ n3)) +
          nakagamiRawMoment1 m ^ 4 *
            (∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1,
              ∑ n3 ∈ (Finset.univ.erase n1).erase n2,
                ∑ n4 ∈ ((Finset.univ.erase n1).erase n2).erase n3,
                  √(γ n1) * √(γ n2) * √(γ n3) * √(γ n4))) := by rfl

private lemma sum_erase_mul {N : ℕ} (f g : Fin N → ℝ) :
    (∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1, f n1 * g n2) =
      (∑ n, f n) * (∑ n, g n) - ∑ n, f n * g n := by
  have h1 : ∀ n1 : Fin N,
      (∑ n2 ∈ Finset.univ.erase n1, f n1 * g n2) =
        f n1 * (∑ n, g n) - f n1 * g n1 := by
    intro n1
    rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ n1), mul_sub]
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul]

private lemma sum_erase_two_sq_one_one {N : ℕ} (a : Fin N → ℝ) :
    (∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1,
      ∑ n3 ∈ (Finset.univ.erase n1).erase n2, a n1 ^ 2 * a n2 * a n3) =
      (∑ n, a n ^ 2) * (∑ n, a n) ^ 2 -
        2 * (∑ n, a n ^ 3) * (∑ n, a n) -
        (∑ n, a n ^ 2) ^ 2 +
        2 * (∑ n, a n ^ 4) := by
  have h_inner : ∀ (n1 n2 : Fin N), n2 ∈ Finset.univ.erase n1 →
      (∑ n3 ∈ (Finset.univ.erase n1).erase n2, a n1 ^ 2 * a n2 * a n3) =
        (∑ n, a n) * (a n1 ^ 2 * a n2) - a n1 ^ 3 * a n2 - a n1 ^ 2 * a n2 ^ 2 := by
    intro n1 n2 hn2
    rw [← Finset.mul_sum, Finset.sum_erase_eq_sub hn2,
      Finset.sum_erase_eq_sub (Finset.mem_univ n1)]
    ring
  have h_mid : ∀ n1 : Fin N,
      (∑ n2 ∈ Finset.univ.erase n1,
        ∑ n3 ∈ (Finset.univ.erase n1).erase n2, a n1 ^ 2 * a n2 * a n3) =
        (∑ n, a n) * (∑ n2 ∈ Finset.univ.erase n1, a n1 ^ 2 * a n2) -
          (∑ n2 ∈ Finset.univ.erase n1, a n1 ^ 3 * a n2) -
          (∑ n2 ∈ Finset.univ.erase n1, a n1 ^ 2 * a n2 ^ 2) := by
    intro n1
    rw [Finset.sum_congr rfl (fun n2 hn2 ↦ h_inner n1 n2 hn2),
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun n1 _ ↦ h_mid n1),
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_erase_mul (fun n ↦ a n ^ 2) a,
    sum_erase_mul (fun n ↦ a n ^ 3) a,
    sum_erase_mul (fun n ↦ a n ^ 2) (fun n ↦ a n ^ 2)]
  have h21 : (∑ n, a n ^ 2 * a n) = ∑ n, a n ^ 3 :=
    Finset.sum_congr rfl (fun n _ ↦ by ring)
  have h31 : (∑ n, a n ^ 3 * a n) = ∑ n, a n ^ 4 :=
    Finset.sum_congr rfl (fun n _ ↦ by ring)
  have h22 : (∑ n, a n ^ 2 * a n ^ 2) = ∑ n, a n ^ 4 :=
    Finset.sum_congr rfl (fun n _ ↦ by ring)
  rw [h21, h31, h22]
  ring

private lemma sum_erase_three_one_one_one_one {N : ℕ} (a : Fin N → ℝ) :
    (∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1,
      ∑ n3 ∈ (Finset.univ.erase n1).erase n2,
        ∑ n4 ∈ ((Finset.univ.erase n1).erase n2).erase n3,
          a n1 * a n2 * a n3 * a n4) =
      (∑ n, a n) ^ 4 -
        6 * (∑ n, a n ^ 2) * (∑ n, a n) ^ 2 +
        3 * (∑ n, a n ^ 2) ^ 2 +
        8 * (∑ n, a n ^ 3) * (∑ n, a n) -
        6 * (∑ n, a n ^ 4) := by
  have h21 : (∑ n, a n ^ 2 * a n) = ∑ n, a n ^ 3 :=
    Finset.sum_congr rfl (fun n _ ↦ by ring)
  have h12 : (∑ n, a n * a n ^ 2) = ∑ n, a n ^ 3 :=
    Finset.sum_congr rfl (fun n _ ↦ by ring)
  have h11 : (∑ n, a n * a n) = ∑ n, a n ^ 2 :=
    Finset.sum_congr rfl (fun n _ ↦ by ring)
  have h31 : (∑ n, a n ^ 3 * a n) = ∑ n, a n ^ 4 :=
    Finset.sum_congr rfl (fun n _ ↦ by ring)
  have h13 : (∑ n, a n * a n ^ 3) = ∑ n, a n ^ 4 :=
    Finset.sum_congr rfl (fun n _ ↦ by ring)
  have h22 : (∑ n, a n ^ 2 * a n ^ 2) = ∑ n, a n ^ 4 :=
    Finset.sum_congr rfl (fun n _ ↦ by ring)
  have h_n4 : ∀ (n1 n2 n3 : Fin N),
      n2 ∈ Finset.univ.erase n1 → n3 ∈ (Finset.univ.erase n1).erase n2 →
      (∑ n4 ∈ ((Finset.univ.erase n1).erase n2).erase n3, a n1 * a n2 * a n3 * a n4) =
        a n1 * a n2 * a n3 * ((∑ n, a n) - a n1 - a n2 - a n3) := by
    intro n1 n2 n3 hn2 hn3
    rw [← Finset.mul_sum, Finset.sum_erase_eq_sub hn3,
      Finset.sum_erase_eq_sub hn2, Finset.sum_erase_eq_sub (Finset.mem_univ n1)]
  have h_n3 : ∀ (n1 n2 : Fin N), n2 ∈ Finset.univ.erase n1 →
      (∑ n3 ∈ (Finset.univ.erase n1).erase n2,
        ∑ n4 ∈ ((Finset.univ.erase n1).erase n2).erase n3, a n1 * a n2 * a n3 * a n4) =
        ((∑ n, a n) - a n1 - a n2) * (a n1 * a n2 * ((∑ n, a n) - a n1 - a n2)) -
          (a n1 * a n2 * ((∑ n, a n ^ 2) - a n1 ^ 2 - a n2 ^ 2)) := by
    intro n1 n2 hn2
    rw [Finset.sum_congr rfl (fun n3 hn3 ↦ h_n4 n1 n2 n3 hn2 hn3)]
    have hsplit : ∀ n3 : Fin N,
        a n1 * a n2 * a n3 * ((∑ n, a n) - a n1 - a n2 - a n3) =
          (a n1 * a n2 * ((∑ n, a n) - a n1 - a n2)) * a n3 -
            (a n1 * a n2) * a n3 ^ 2 := fun n3 ↦ by ring
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_erase_eq_sub hn2, Finset.sum_erase_eq_sub (Finset.mem_univ n1),
      Finset.sum_erase_eq_sub hn2, Finset.sum_erase_eq_sub (Finset.mem_univ n1)]
    ring
  have h_n2 : ∀ n1 : Fin N,
      (∑ n2 ∈ Finset.univ.erase n1,
        ∑ n3 ∈ (Finset.univ.erase n1).erase n2,
          ∑ n4 ∈ ((Finset.univ.erase n1).erase n2).erase n3, a n1 * a n2 * a n3 * a n4) =
        ((∑ n, a n) ^ 2 - (∑ n, a n ^ 2)) * (∑ n2 ∈ Finset.univ.erase n1, a n1 * a n2) -
          (2 * (∑ n, a n)) * (∑ n2 ∈ Finset.univ.erase n1, a n1 ^ 2 * a n2) -
          (2 * (∑ n, a n)) * (∑ n2 ∈ Finset.univ.erase n1, a n1 * a n2 ^ 2) +
          (2 : ℝ) * (∑ n2 ∈ Finset.univ.erase n1, a n1 ^ 3 * a n2) +
          (2 : ℝ) * (∑ n2 ∈ Finset.univ.erase n1, a n1 ^ 2 * a n2 ^ 2) +
          (2 : ℝ) * (∑ n2 ∈ Finset.univ.erase n1, a n1 * a n2 ^ 3) := by
    intro n1
    rw [Finset.sum_congr rfl (fun n2 hn2 ↦ h_n3 n1 n2 hn2),
      Finset.mul_sum (Finset.univ.erase n1), Finset.mul_sum (Finset.univ.erase n1),
      Finset.mul_sum (Finset.univ.erase n1), Finset.mul_sum (Finset.univ.erase n1),
      Finset.mul_sum (Finset.univ.erase n1), Finset.mul_sum (Finset.univ.erase n1),
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun n2 _ ↦ by ring)
  rw [Finset.sum_congr rfl (fun n1 _ ↦ h_n2 n1),
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_erase_mul a a,
    sum_erase_mul (fun n ↦ a n ^ 2) a,
    sum_erase_mul a (fun n ↦ a n ^ 2),
    sum_erase_mul (fun n ↦ a n ^ 3) a,
    sum_erase_mul (fun n ↦ a n ^ 2) (fun n ↦ a n ^ 2),
    sum_erase_mul a (fun n ↦ a n ^ 3),
    h11, h21, h12, h31, h22, h13]
  ring

/-- Polynomial power-sum reduction for `𝔼[|h_i|^2]` (Lemma 1, Eq. (14), `TAMS.tex:247-249`): for
non-negative element energies `γ n ≥ 0`, `channelSecondMomentDistinctSum` equals
`channelSecondMomentPoly` evaluated on the discrete power sums
`(gammaPowerSum1 γ, gammaPowerSum2 γ)`. -/
theorem channelSecondMomentDistinctSum_eq_poly {N : ℕ} (ϱi βi m : ℝ)
    {γ : Fin N → ℝ} (hγ : ∀ n, 0 ≤ γ n) :
    channelSecondMomentDistinctSum ϱi βi m γ =
      channelSecondMomentPoly ϱi βi m (gammaPowerSum1 γ) (gammaPowerSum2 γ) := by
  rw [channelSecondMomentDistinctSum_def, channelSecondMomentPoly_def,
    gammaPowerSum1_def, gammaPowerSum2_def, sum_erase_mul (fun n ↦ √(γ n)) (fun n ↦ √(γ n))]
  have hsq : (∑ n : Fin N, √(γ n) * √(γ n)) = ∑ n : Fin N, γ n :=
    Finset.sum_congr rfl (fun n _ ↦ Real.mul_self_sqrt (hγ n))
  rw [hsq]
  ring

/-- Polynomial power-sum reduction for `𝔼[|h_i|^4]` (Lemma 1, Eq. (15), `TAMS.tex:256-268`): for
non-negative element energies `γ n ≥ 0`, `channelFourthMomentDistinctSum` equals
`channelFourthMomentPoly` evaluated on the discrete power sums
`(gammaPowerSum1 γ, gammaPowerSum2 γ, gammaPowerSum3 γ, gammaPowerSum4 γ)`. -/
theorem channelFourthMomentDistinctSum_eq_poly {N : ℕ} (ϱi βi m : ℝ)
    {γ : Fin N → ℝ} (hγ : ∀ n, 0 ≤ γ n) :
    channelFourthMomentDistinctSum ϱi βi m γ =
      channelFourthMomentPoly ϱi βi m
        (gammaPowerSum1 γ) (gammaPowerSum2 γ) (gammaPowerSum3 γ) (gammaPowerSum4 γ) := by
  rw [channelFourthMomentDistinctSum_def, channelFourthMomentPoly_def,
    gammaPowerSum1_def, gammaPowerSum2_def, gammaPowerSum3_def, gammaPowerSum4_def]
  let a : Fin N → ℝ := fun n ↦ √(γ n)
  have ha2 : ∀ n, a n ^ 2 = γ n := fun n ↦ Real.sq_sqrt (hγ n)
  have ha4 : ∀ n, a n ^ 4 = γ n ^ 2 := fun n ↦ by
    calc a n ^ 4 = (a n ^ 2) ^ 2 := by ring
      _ = γ n ^ 2 := by rw [ha2 n]
  have hS2 : (∑ n : Fin N, γ n) = ∑ n : Fin N, a n ^ 2 :=
    Finset.sum_congr rfl (fun n _ ↦ (ha2 n).symm)
  have hS4 : (∑ n : Fin N, γ n ^ 2) = ∑ n : Fin N, a n ^ 4 :=
    Finset.sum_congr rfl (fun n _ ↦ (ha4 n).symm)
  have h_pair22 :
      (∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1, γ n1 * γ n2) =
        ∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1, a n1 ^ 2 * a n2 ^ 2 :=
    Finset.sum_congr rfl (fun n1 _ ↦
      Finset.sum_congr rfl (fun n2 _ ↦ by rw [ha2 n1, ha2 n2]))
  have h_trip :
      (∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1,
        ∑ n3 ∈ (Finset.univ.erase n1).erase n2, γ n1 * √(γ n2) * √(γ n3)) =
        ∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1,
          ∑ n3 ∈ (Finset.univ.erase n1).erase n2, a n1 ^ 2 * a n2 * a n3 :=
    Finset.sum_congr rfl (fun n1 _ ↦
      Finset.sum_congr rfl (fun n2 _ ↦
        Finset.sum_congr rfl (fun n3 _ ↦ by rw [ha2 n1])))
  change ϱi ^ 2 * βi ^ 4 *
    (nakagamiRawMoment4 m * ∑ n : Fin N, γ n ^ 2 +
      4 * nakagamiRawMoment3 m * nakagamiRawMoment1 m *
        (∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1, a n1 ^ 3 * a n2) +
      3 * nakagamiRawMoment2 ^ 2 *
        (∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1, γ n1 * γ n2) +
      6 * nakagamiRawMoment2 * nakagamiRawMoment1 m ^ 2 *
        (∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1,
          ∑ n3 ∈ (Finset.univ.erase n1).erase n2, γ n1 * √(γ n2) * √(γ n3)) +
      nakagamiRawMoment1 m ^ 4 *
        (∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1,
          ∑ n3 ∈ (Finset.univ.erase n1).erase n2,
            ∑ n4 ∈ ((Finset.univ.erase n1).erase n2).erase n3,
              a n1 * a n2 * a n3 * a n4)) =
    ϱi ^ 2 * βi ^ 4 *
      (nakagamiRawMoment4 m * ∑ n : Fin N, γ n ^ 2 +
        4 * nakagamiRawMoment3 m * nakagamiRawMoment1 m *
          ((∑ n : Fin N, a n ^ 3) * (∑ n : Fin N, a n) - ∑ n : Fin N, γ n ^ 2) +
        3 * nakagamiRawMoment2 ^ 2 *
          ((∑ n : Fin N, γ n) ^ 2 - ∑ n : Fin N, γ n ^ 2) +
        6 * nakagamiRawMoment2 * nakagamiRawMoment1 m ^ 2 *
          ((∑ n : Fin N, γ n) * (∑ n : Fin N, a n) ^ 2 -
            2 * (∑ n : Fin N, a n ^ 3) * (∑ n : Fin N, a n) -
            (∑ n : Fin N, γ n) ^ 2 +
            2 * ∑ n : Fin N, γ n ^ 2) +
        nakagamiRawMoment1 m ^ 4 *
          ((∑ n : Fin N, a n) ^ 4 -
            6 * (∑ n : Fin N, γ n) * (∑ n : Fin N, a n) ^ 2 +
            3 * (∑ n : Fin N, γ n) ^ 2 +
            8 * (∑ n : Fin N, a n ^ 3) * (∑ n : Fin N, a n) -
            6 * ∑ n : Fin N, γ n ^ 2))
  rw [h_pair22, h_trip,
    sum_erase_mul (fun n ↦ a n ^ 3) a,
    sum_erase_mul (fun n ↦ a n ^ 2) (fun n ↦ a n ^ 2),
    sum_erase_two_sq_one_one a,
    sum_erase_three_one_one_one_one a,
    hS2, hS4]
  have h31 : (∑ n : Fin N, a n ^ 3 * a n) = ∑ n : Fin N, a n ^ 4 :=
    Finset.sum_congr rfl (fun n _ ↦ by ring)
  have h22 : (∑ n : Fin N, a n ^ 2 * a n ^ 2) = ∑ n : Fin N, a n ^ 4 :=
    Finset.sum_congr rfl (fun n _ ↦ by ring)
  rw [h31, h22]
  ring

/-! ### Section III.D: Lemma 1 — Measure-Theoretic Expectation Proofs under Independent Fading -/

private lemma sum_sq_eq_distinctSum {N : ℕ} (a : Fin N → ℝ) :
    (∑ n : Fin N, a n) ^ 2 =
      (∑ n : Fin N, a n ^ 2) +
        ∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1, a n1 * a n2 := by
  rw [sum_erase_mul a a]
  have h11 : (∑ n : Fin N, a n * a n) = ∑ n : Fin N, a n ^ 2 :=
    Finset.sum_congr rfl (fun n _ ↦ by ring)
  rw [h11]
  ring

private lemma sum_pow_four_eq_distinctSum {N : ℕ} (a : Fin N → ℝ) :
    (∑ n : Fin N, a n) ^ 4 =
      (∑ n : Fin N, a n ^ 4) +
        4 * (∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1, a n1 ^ 3 * a n2) +
        3 * (∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1, a n1 ^ 2 * a n2 ^ 2) +
        6 * (∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1,
          ∑ n3 ∈ (Finset.univ.erase n1).erase n2, a n1 ^ 2 * a n2 * a n3) +
        (∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1,
          ∑ n3 ∈ (Finset.univ.erase n1).erase n2,
            ∑ n4 ∈ ((Finset.univ.erase n1).erase n2).erase n3,
              a n1 * a n2 * a n3 * a n4) := by
  rw [sum_erase_mul (fun n ↦ a n ^ 3) a,
    sum_erase_mul (fun n ↦ a n ^ 2) (fun n ↦ a n ^ 2),
    sum_erase_two_sq_one_one a,
    sum_erase_three_one_one_one_one a]
  have h31 : (∑ n : Fin N, a n ^ 3 * a n) = ∑ n : Fin N, a n ^ 4 :=
    Finset.sum_congr rfl (fun n _ ↦ by ring)
  have h22 : (∑ n : Fin N, a n ^ 2 * a n ^ 2) = ∑ n : Fin N, a n ^ 4 :=
    Finset.sum_congr rfl (fun n _ ↦ by ring)
  rw [h31, h22]
  ring

private lemma integrable_pow_of_hasLaw_nakagami {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {m : ℝ} (hX : HasLaw X (nakagamiMeasure m 1) P) (k : ℕ) :
    Integrable (fun ω ↦ X ω ^ k) P := by
  have hint : Integrable (fun x : ℝ ↦ x ^ k) (nakagamiMeasure m 1) :=
    TauCeti.Probability.integrable_pow_nakagamiMeasure m 1 k
  exact hX.integrable_comp hint

private lemma integral_pow_of_hasLaw_nakagami {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {m : ℝ} (hX : HasLaw X (nakagamiMeasure m 1) P) (k : ℕ) :
    ∫ ω, X ω ^ k ∂P = ∫ x, x ^ k ∂nakagamiMeasure m 1 := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ k) (nakagamiMeasure m 1) :=
    (TauCeti.Probability.integrable_pow_nakagamiMeasure m 1 k).aestronglyMeasurable
  exact hX.integral_comp hmeas

private lemma indepFun_pow_two_of_ne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {q : Fin N → Ω → ℝ} (hindep : iIndepFun q P)
    {n1 n2 : Fin N} (hne : n1 ≠ n2) (k1 k2 : ℕ) :
    IndepFun (fun ω ↦ q n1 ω ^ k1) (fun ω ↦ q n2 ω ^ k2) P :=
  (hindep.indepFun hne).comp (measurable_id.pow_const k1) (measurable_id.pow_const k2)

private lemma indepFun_pow_three_of_ne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {q : Fin N → Ω → ℝ} (hindep : iIndepFun q P)
    (hm : ∀ n, AEMeasurable (q n) P)
    {n1 n2 n3 : Fin N} (h13 : n1 ≠ n3) (h23 : n2 ≠ n3) (k1 k2 k3 : ℕ) :
    IndepFun (fun ω ↦ q n1 ω ^ k1 * q n2 ω ^ k2) (fun ω ↦ q n3 ω ^ k3) P := by
  have hprod := hindep.indepFun_prodMk₀ hm n1 n2 n3 h13 h23
  have hmeas12 : Measurable (fun p : ℝ × ℝ ↦ p.1 ^ k1 * p.2 ^ k2) :=
    (measurable_fst.pow_const k1).mul (measurable_snd.pow_const k2)
  exact hprod.comp hmeas12 (measurable_id.pow_const k3)

private lemma indepFun_four_of_ne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {q : Fin N → Ω → ℝ} (hindep : iIndepFun q P)
    (hm : ∀ n, AEMeasurable (q n) P)
    {n1 n2 n3 n4 : Fin N} (h13 : n1 ≠ n3) (h14 : n1 ≠ n4) (h23 : n2 ≠ n3) (h24 : n2 ≠ n4) :
    IndepFun (fun ω ↦ q n1 ω * q n2 ω) (fun ω ↦ q n3 ω * q n4 ω) P := by
  have hprod := hindep.indepFun_prodMk_prodMk₀ hm n1 n2 n3 n4 h13 h14 h23 h24
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ p.1 * p.2) := measurable_fst.mul measurable_snd
  exact hprod.comp hmeas hmeas

private lemma integrable_and_integral_pair_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {q : Fin N → Ω → ℝ} {m : ℝ}
    (hindep : iIndepFun q P) (hq : ∀ n, HasLaw (q n) (nakagamiMeasure m 1) P)
    {n1 n2 : Fin N} (hne : n1 ≠ n2) (k1 k2 : ℕ) :
    Integrable (fun ω ↦ q n1 ω ^ k1 * q n2 ω ^ k2) P ∧
      ∫ ω, q n1 ω ^ k1 * q n2 ω ^ k2 ∂P =
        (∫ x, x ^ k1 ∂nakagamiMeasure m 1) * (∫ x, x ^ k2 ∂nakagamiMeasure m 1) := by
  have hind := indepFun_pow_two_of_ne hindep hne k1 k2
  have hint1 := integrable_pow_of_hasLaw_nakagami (hq n1) k1
  have hint2 := integrable_pow_of_hasLaw_nakagami (hq n2) k2
  refine ⟨hind.integrable_mul hint1 hint2, ?_⟩
  rw [hind.integral_fun_mul_eq_mul_integral hint1.aestronglyMeasurable hint2.aestronglyMeasurable,
    integral_pow_of_hasLaw_nakagami (hq n1) k1,
    integral_pow_of_hasLaw_nakagami (hq n2) k2]

private lemma integrable_and_integral_triple_sq_one_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {q : Fin N → Ω → ℝ} {m : ℝ} (hm : 0 < m)
    (hindep : iIndepFun q P) (hq : ∀ n, HasLaw (q n) (nakagamiMeasure m 1) P)
    {n1 n2 n3 : Fin N} (h12 : n1 ≠ n2) (h13 : n1 ≠ n3) (h23 : n2 ≠ n3) :
    Integrable (fun ω ↦ q n1 ω ^ 2 * q n2 ω * q n3 ω) P ∧
      ∫ ω, q n1 ω ^ 2 * q n2 ω * q n3 ω ∂P =
        nakagamiRawMoment2 * nakagamiRawMoment1 m ^ 2 := by
  have h12_pair := integrable_and_integral_pair_pow hindep hq h12 2 1
  have hind3 := indepFun_pow_three_of_ne hindep (fun n ↦ (hq n).aemeasurable) h13 h23 2 1 1
  have hint12 : Integrable (fun ω ↦ q n1 ω ^ 2 * q n2 ω ^ 1) P := h12_pair.1
  have hint3 : Integrable (fun ω ↦ q n3 ω ^ 1) P :=
    integrable_pow_of_hasLaw_nakagami (hq n3) 1
  have hint123 := hind3.integrable_mul hint12 hint3
  have heq := hind3.integral_fun_mul_eq_mul_integral
    hint12.aestronglyMeasurable hint3.aestronglyMeasurable
  simp only [pow_one] at hint12 hint3 hint123 h12_pair heq
  refine ⟨hint123, ?_⟩
  rw [heq, h12_pair.2,
    show (∫ ω, q n3 ω ∂P) = ∫ ω, q n3 ω ^ 1 ∂P by simp,
    integral_pow_of_hasLaw_nakagami (hq n3) 1]
  simp only [pow_one, integral_id_nakagamiMeasure_unit hm, integral_sq_nakagamiMeasure_unit hm]
  ring

private lemma integrable_and_integral_quad_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {q : Fin N → Ω → ℝ} {m : ℝ} (hm : 0 < m)
    (hindep : iIndepFun q P) (hq : ∀ n, HasLaw (q n) (nakagamiMeasure m 1) P)
    {n1 n2 n3 n4 : Fin N}
    (h12 : n1 ≠ n2) (h13 : n1 ≠ n3) (h14 : n1 ≠ n4)
    (h23 : n2 ≠ n3) (h24 : n2 ≠ n4) (h34 : n3 ≠ n4) :
    Integrable (fun ω ↦ q n1 ω * q n2 ω * q n3 ω * q n4 ω) P ∧
      ∫ ω, q n1 ω * q n2 ω * q n3 ω * q n4 ω ∂P = nakagamiRawMoment1 m ^ 4 := by
  have h12_pair := integrable_and_integral_pair_pow hindep hq h12 1 1
  have h34_pair := integrable_and_integral_pair_pow hindep hq h34 1 1
  simp only [pow_one, integral_id_nakagamiMeasure_unit hm] at h12_pair h34_pair
  have hind4 := indepFun_four_of_ne hindep (fun n ↦ (hq n).aemeasurable) h13 h14 h23 h24
  have hint_prod := hind4.integrable_mul h12_pair.1 h34_pair.1
  have hassoc : (fun ω ↦ q n1 ω * q n2 ω * q n3 ω * q n4 ω) =
      fun ω ↦ (q n1 ω * q n2 ω) * (q n3 ω * q n4 ω) := by
    ext ω
    ring
  rw [hassoc]
  refine ⟨hint_prod, ?_⟩
  rw [hind4.integral_fun_mul_eq_mul_integral
    h12_pair.1.aestronglyMeasurable h34_pair.1.aestronglyMeasurable,
    h12_pair.2, h34_pair.2]
  ring

private lemma integrable_and_integral_finset_sum
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (g : ι → Ω → ℝ)
    (hg : ∀ i ∈ s, Integrable (g i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) P ∧
      ∫ ω, (∑ i ∈ s, g i ω) ∂P = ∑ i ∈ s, ∫ ω, g i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have hg_a : Integrable (g a) P := hg a (Finset.mem_insert_self a s)
    have hg_s : ∀ i ∈ s, Integrable (g i) P :=
      fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have h_ih := ih hg_s
    simp_rw [Finset.sum_insert ha]
    exact ⟨hg_a.add h_ih.1, by rw [integral_add hg_a h_ih.1, h_ih.2]⟩

private lemma integrable_and_integral_finset_sum_const_mul
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (c : ι → ℝ) (f : ι → Ω → ℝ) (hval : ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) P ∧ ∫ ω, f i ω ∂P = hval) :
    Integrable (fun ω ↦ ∑ i ∈ s, c i * f i ω) P ∧
      ∫ ω, (∑ i ∈ s, c i * f i ω) ∂P = hval * ∑ i ∈ s, c i := by
  have hsum := integrable_and_integral_finset_sum s (fun i ω ↦ c i * f i ω)
    (fun i hi ↦ (hf i hi).1.const_mul (c i))
  refine ⟨hsum.1, ?_⟩
  rw [hsum.2]
  calc (∑ i ∈ s, ∫ ω, c i * f i ω ∂P)
      = ∑ i ∈ s, c i * hval := by
        refine Finset.sum_congr rfl (fun i hi ↦ ?_)
        rw [integral_const_mul, (hf i hi).2]
    _ = hval * ∑ i ∈ s, c i := by
        rw [← Finset.sum_mul, mul_comm]

private lemma integrable_and_integral_erase₂
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    (c : Fin N → Fin N → ℝ) (f : Fin N → Fin N → Ω → ℝ) (hval : ℝ)
    (hf : ∀ n1 n2, n1 ≠ n2 → Integrable (f n1 n2) P ∧ ∫ ω, f n1 n2 ω ∂P = hval) :
    Integrable (fun ω ↦ ∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1, c n1 n2 * f n1 n2 ω) P ∧
      ∫ ω, (∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1, c n1 n2 * f n1 n2 ω) ∂P =
        hval * ∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1, c n1 n2 := by
  have hinner : ∀ n1 : Fin N,
      Integrable (fun ω ↦ ∑ n2 ∈ Finset.univ.erase n1, c n1 n2 * f n1 n2 ω) P ∧
        ∫ ω, (∑ n2 ∈ Finset.univ.erase n1, c n1 n2 * f n1 n2 ω) ∂P =
          hval * ∑ n2 ∈ Finset.univ.erase n1, c n1 n2 := by
    intro n1
    exact integrable_and_integral_finset_sum_const_mul
      (Finset.univ.erase n1) (c n1) (f n1) hval
      (fun n2 hn2 ↦ hf n1 n2 (Finset.mem_erase.mp hn2).1.symm)
  have hout := integrable_and_integral_finset_sum Finset.univ
    (fun n1 ω ↦ ∑ n2 ∈ Finset.univ.erase n1, c n1 n2 * f n1 n2 ω)
    (fun n1 _ ↦ (hinner n1).1)
  refine ⟨hout.1, ?_⟩
  rw [hout.2]
  simp_rw [(hinner _).2, ← Finset.mul_sum]

private lemma integrable_and_integral_erase₃
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    (c : Fin N → Fin N → Fin N → ℝ) (f : Fin N → Fin N → Fin N → Ω → ℝ) (hval : ℝ)
    (hf : ∀ n1 n2 n3, n1 ≠ n2 → n1 ≠ n3 → n2 ≠ n3 →
      Integrable (f n1 n2 n3) P ∧ ∫ ω, f n1 n2 n3 ω ∂P = hval) :
    Integrable
      (fun ω ↦ ∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1,
        ∑ n3 ∈ (Finset.univ.erase n1).erase n2, c n1 n2 n3 * f n1 n2 n3 ω) P ∧
      ∫ ω, (∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1,
        ∑ n3 ∈ (Finset.univ.erase n1).erase n2, c n1 n2 n3 * f n1 n2 n3 ω) ∂P =
        hval * ∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1,
          ∑ n3 ∈ (Finset.univ.erase n1).erase n2, c n1 n2 n3 := by
  have h3 : ∀ (n1 n2 : Fin N), n2 ∈ Finset.univ.erase n1 →
      Integrable
        (fun ω ↦ ∑ n3 ∈ (Finset.univ.erase n1).erase n2, c n1 n2 n3 * f n1 n2 n3 ω) P ∧
        ∫ ω, (∑ n3 ∈ (Finset.univ.erase n1).erase n2, c n1 n2 n3 * f n1 n2 n3 ω) ∂P =
          hval * ∑ n3 ∈ (Finset.univ.erase n1).erase n2, c n1 n2 n3 := by
    intro n1 n2 hn2
    have h12 : n1 ≠ n2 := (Finset.mem_erase.mp hn2).1.symm
    exact integrable_and_integral_finset_sum_const_mul
      ((Finset.univ.erase n1).erase n2) (c n1 n2) (f n1 n2) hval
      (fun n3 hn3 ↦ by
        have h23 : n2 ≠ n3 := (Finset.mem_erase.mp hn3).1.symm
        have h13 : n1 ≠ n3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hn3).2).1.symm
        exact hf n1 n2 n3 h12 h13 h23)
  have h2 : ∀ n1 : Fin N,
      Integrable (fun ω ↦ ∑ n2 ∈ Finset.univ.erase n1,
        ∑ n3 ∈ (Finset.univ.erase n1).erase n2, c n1 n2 n3 * f n1 n2 n3 ω) P ∧
        ∫ ω, (∑ n2 ∈ Finset.univ.erase n1,
          ∑ n3 ∈ (Finset.univ.erase n1).erase n2, c n1 n2 n3 * f n1 n2 n3 ω) ∂P =
          hval * ∑ n2 ∈ Finset.univ.erase n1,
            ∑ n3 ∈ (Finset.univ.erase n1).erase n2, c n1 n2 n3 := by
    intro n1
    have hs := integrable_and_integral_finset_sum (Finset.univ.erase n1)
      (fun n2 ω ↦ ∑ n3 ∈ (Finset.univ.erase n1).erase n2, c n1 n2 n3 * f n1 n2 n3 ω)
      (fun n2 hn2 ↦ (h3 n1 n2 hn2).1)
    refine ⟨hs.1, ?_⟩
    rw [hs.2, Finset.sum_congr rfl (fun n2 hn2 ↦ (h3 n1 n2 hn2).2), ← Finset.mul_sum]
  have hout := integrable_and_integral_finset_sum Finset.univ
    (fun n1 ω ↦ ∑ n2 ∈ Finset.univ.erase n1,
      ∑ n3 ∈ (Finset.univ.erase n1).erase n2, c n1 n2 n3 * f n1 n2 n3 ω)
    (fun n1 _ ↦ (h2 n1).1)
  refine ⟨hout.1, ?_⟩
  rw [hout.2]
  simp_rw [(h2 _).2, ← Finset.mul_sum]

private lemma integrable_and_integral_erase₄
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    (c : Fin N → Fin N → Fin N → Fin N → ℝ)
    (f : Fin N → Fin N → Fin N → Fin N → Ω → ℝ) (hval : ℝ)
    (hf : ∀ n1 n2 n3 n4,
      n1 ≠ n2 → n1 ≠ n3 → n1 ≠ n4 → n2 ≠ n3 → n2 ≠ n4 → n3 ≠ n4 →
      Integrable (f n1 n2 n3 n4) P ∧ ∫ ω, f n1 n2 n3 n4 ω ∂P = hval) :
    Integrable
      (fun ω ↦ ∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1,
        ∑ n3 ∈ (Finset.univ.erase n1).erase n2,
          ∑ n4 ∈ ((Finset.univ.erase n1).erase n2).erase n3,
            c n1 n2 n3 n4 * f n1 n2 n3 n4 ω) P ∧
      ∫ ω, (∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1,
        ∑ n3 ∈ (Finset.univ.erase n1).erase n2,
          ∑ n4 ∈ ((Finset.univ.erase n1).erase n2).erase n3,
            c n1 n2 n3 n4 * f n1 n2 n3 n4 ω) ∂P =
        hval * ∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1,
          ∑ n3 ∈ (Finset.univ.erase n1).erase n2,
            ∑ n4 ∈ ((Finset.univ.erase n1).erase n2).erase n3, c n1 n2 n3 n4 := by
  have h4 : ∀ (n1 n2 n3 : Fin N),
      n2 ∈ Finset.univ.erase n1 → n3 ∈ (Finset.univ.erase n1).erase n2 →
      Integrable (fun ω ↦ ∑ n4 ∈ ((Finset.univ.erase n1).erase n2).erase n3,
        c n1 n2 n3 n4 * f n1 n2 n3 n4 ω) P ∧
      ∫ ω, (∑ n4 ∈ ((Finset.univ.erase n1).erase n2).erase n3,
        c n1 n2 n3 n4 * f n1 n2 n3 n4 ω) ∂P =
        hval * ∑ n4 ∈ ((Finset.univ.erase n1).erase n2).erase n3, c n1 n2 n3 n4 := by
    intro n1 n2 n3 hn2 hn3
    have h12 : n1 ≠ n2 := (Finset.mem_erase.mp hn2).1.symm
    have h23 : n2 ≠ n3 := (Finset.mem_erase.mp hn3).1.symm
    have h13 : n1 ≠ n3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hn3).2).1.symm
    exact integrable_and_integral_finset_sum_const_mul
      (((Finset.univ.erase n1).erase n2).erase n3) (c n1 n2 n3) (f n1 n2 n3) hval
      (fun n4 hn4 ↦ by
        have h34 : n3 ≠ n4 := (Finset.mem_erase.mp hn4).1.symm
        have h24 : n2 ≠ n4 := (Finset.mem_erase.mp (Finset.mem_erase.mp hn4).2).1.symm
        have h14 : n1 ≠ n4 :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hn4).2).2).1.symm
        exact hf n1 n2 n3 n4 h12 h13 h14 h23 h24 h34)
  have h3 : ∀ (n1 n2 : Fin N), n2 ∈ Finset.univ.erase n1 →
      Integrable (fun ω ↦ ∑ n3 ∈ (Finset.univ.erase n1).erase n2,
        ∑ n4 ∈ ((Finset.univ.erase n1).erase n2).erase n3,
          c n1 n2 n3 n4 * f n1 n2 n3 n4 ω) P ∧
      ∫ ω, (∑ n3 ∈ (Finset.univ.erase n1).erase n2,
        ∑ n4 ∈ ((Finset.univ.erase n1).erase n2).erase n3,
          c n1 n2 n3 n4 * f n1 n2 n3 n4 ω) ∂P =
        hval * ∑ n3 ∈ (Finset.univ.erase n1).erase n2,
          ∑ n4 ∈ ((Finset.univ.erase n1).erase n2).erase n3, c n1 n2 n3 n4 := by
    intro n1 n2 hn2
    have hs := integrable_and_integral_finset_sum ((Finset.univ.erase n1).erase n2)
      (fun n3 ω ↦ ∑ n4 ∈ ((Finset.univ.erase n1).erase n2).erase n3,
        c n1 n2 n3 n4 * f n1 n2 n3 n4 ω)
      (fun n3 hn3 ↦ (h4 n1 n2 n3 hn2 hn3).1)
    refine ⟨hs.1, ?_⟩
    rw [hs.2, Finset.sum_congr rfl (fun n3 hn3 ↦ (h4 n1 n2 n3 hn2 hn3).2), ← Finset.mul_sum]
  have h2 : ∀ n1 : Fin N,
      Integrable (fun ω ↦ ∑ n2 ∈ Finset.univ.erase n1,
        ∑ n3 ∈ (Finset.univ.erase n1).erase n2,
          ∑ n4 ∈ ((Finset.univ.erase n1).erase n2).erase n3,
            c n1 n2 n3 n4 * f n1 n2 n3 n4 ω) P ∧
      ∫ ω, (∑ n2 ∈ Finset.univ.erase n1,
        ∑ n3 ∈ (Finset.univ.erase n1).erase n2,
          ∑ n4 ∈ ((Finset.univ.erase n1).erase n2).erase n3,
            c n1 n2 n3 n4 * f n1 n2 n3 n4 ω) ∂P =
        hval * ∑ n2 ∈ Finset.univ.erase n1,
          ∑ n3 ∈ (Finset.univ.erase n1).erase n2,
            ∑ n4 ∈ ((Finset.univ.erase n1).erase n2).erase n3, c n1 n2 n3 n4 := by
    intro n1
    have hs := integrable_and_integral_finset_sum (Finset.univ.erase n1)
      (fun n2 ω ↦ ∑ n3 ∈ (Finset.univ.erase n1).erase n2,
        ∑ n4 ∈ ((Finset.univ.erase n1).erase n2).erase n3, c n1 n2 n3 n4 * f n1 n2 n3 n4 ω)
      (fun n2 hn2 ↦ (h3 n1 n2 hn2).1)
    refine ⟨hs.1, ?_⟩
    rw [hs.2, Finset.sum_congr rfl (fun n2 hn2 ↦ (h3 n1 n2 hn2).2), ← Finset.mul_sum]
  have hout := integrable_and_integral_finset_sum Finset.univ
    (fun n1 ω ↦ ∑ n2 ∈ Finset.univ.erase n1,
      ∑ n3 ∈ (Finset.univ.erase n1).erase n2,
        ∑ n4 ∈ ((Finset.univ.erase n1).erase n2).erase n3,
          c n1 n2 n3 n4 * f n1 n2 n3 n4 ω)
    (fun n1 _ ↦ (h2 n1).1)
  refine ⟨hout.1, ?_⟩
  rw [hout.2]
  simp_rw [(h2 _).2, ← Finset.mul_sum]

/-- **Lemma 1 (First Moment of `|h_i|^2`, Distinct-Index Form)**
(Eq. (14), `TAMS.tex:244-248`): for mutually independent unit-spread Nakagami-`m` fading variables
`q_{i,1}, …, q_{i,N}` (`m > 0`, `ϱ_i ≥ 0`, `γ_n ≥ 0`), the expectation of the squared co-phased
equivalent channel `(equivalentChannel ϱi βi γ (fun n ↦ q n ω)) ^ 2` equals
`channelSecondMomentDistinctSum ϱi βi m γ`. -/
theorem integral_equivalentChannel_sq_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {ϱi βi m : ℝ} (hm : 0 < m) (hϱ : 0 ≤ ϱi)
    {γ : Fin N → ℝ} (hγ : ∀ n, 0 ≤ γ n)
    {q : Fin N → Ω → ℝ} (hindep : iIndepFun q P)
    (hq : ∀ n, HasLaw (q n) (nakagamiMeasure m 1) P) :
    ∫ ω, (equivalentChannel ϱi βi γ (fun n ↦ q n ω)) ^ 2 ∂P =
      channelSecondMomentDistinctSum ϱi βi m γ := by
  have hpoint : ∀ ω : Ω,
      (equivalentChannel ϱi βi γ (fun n ↦ q n ω)) ^ 2 =
        ϱi * βi ^ 2 *
          ((∑ n : Fin N, γ n * q n ω ^ 2) +
            ∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1,
              (√(γ n1) * √(γ n2)) * (q n1 ω * q n2 ω)) := by
    intro ω
    rw [equivalentChannel_def]
    calc (√ϱi * βi * ∑ n : Fin N, √(γ n) * q n ω) ^ 2
        = √ϱi ^ 2 * βi ^ 2 * (∑ n : Fin N, √(γ n) * q n ω) ^ 2 := by ring
      _ = ϱi * βi ^ 2 * (∑ n : Fin N, √(γ n) * q n ω) ^ 2 := by rw [Real.sq_sqrt hϱ]
      _ = ϱi * βi ^ 2 *
            ((∑ n : Fin N, γ n * q n ω ^ 2) +
              ∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1,
                (√(γ n1) * √(γ n2)) * (q n1 ω * q n2 ω)) := by
          congr 1
          rw [sum_sq_eq_distinctSum (fun n ↦ √(γ n) * q n ω)]
          congr 1
          · refine Finset.sum_congr rfl (fun n _ ↦ ?_)
            calc (√(γ n) * q n ω) ^ 2 = √(γ n) ^ 2 * q n ω ^ 2 := by ring
              _ = γ n * q n ω ^ 2 := by rw [Real.sq_sqrt (hγ n)]
          · refine Finset.sum_congr rfl (fun n1 _ ↦
              Finset.sum_congr rfl (fun n2 _ ↦ by ring))
  have h1 := integrable_and_integral_finset_sum_const_mul
    (Finset.univ : Finset (Fin N)) γ (fun n ω ↦ q n ω ^ 2) nakagamiRawMoment2
    (fun n _ ↦ ⟨integrable_pow_of_hasLaw_nakagami (hq n) 2, by
      rw [integral_pow_of_hasLaw_nakagami (hq n) 2, integral_sq_nakagamiMeasure_unit hm]⟩)
  have h2 := integrable_and_integral_erase₂
    (fun n1 n2 ↦ √(γ n1) * √(γ n2)) (fun n1 n2 ω ↦ q n1 ω * q n2 ω) (nakagamiRawMoment1 m ^ 2)
    (fun n1 n2 hne ↦ by
      have hp := integrable_and_integral_pair_pow hindep hq hne 1 1
      simp only [pow_one, integral_id_nakagamiMeasure_unit hm] at hp
      exact ⟨hp.1, hp.2.trans (by ring)⟩)
  simp_rw [hpoint]
  rw [integral_const_mul, integral_add h1.1 h2.1, h1.2, h2.2, channelSecondMomentDistinctSum_def]

/-- **Lemma 1 (First Moment of `|h_i|^2`, Polynomial Form)**
(Eq. (14), `TAMS.tex:244-249`): under the hypotheses of `integral_equivalentChannel_sq_eq`,
`𝔼[|h_i|^2]` equals `channelSecondMomentPoly ϱi βi m (gammaPowerSum1 γ) (gammaPowerSum2 γ)`. -/
theorem integral_equivalentChannel_sq_eq_poly
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {ϱi βi m : ℝ} (hm : 0 < m) (hϱ : 0 ≤ ϱi)
    {γ : Fin N → ℝ} (hγ : ∀ n, 0 ≤ γ n)
    {q : Fin N → Ω → ℝ} (hindep : iIndepFun q P)
    (hq : ∀ n, HasLaw (q n) (nakagamiMeasure m 1) P) :
    ∫ ω, (equivalentChannel ϱi βi γ (fun n ↦ q n ω)) ^ 2 ∂P =
      channelSecondMomentPoly ϱi βi m (gammaPowerSum1 γ) (gammaPowerSum2 γ) := by
  rw [integral_equivalentChannel_sq_eq hm hϱ hγ hindep hq,
    channelSecondMomentDistinctSum_eq_poly ϱi βi m hγ]

/-- **Lemma 1 (Second Moment of `|h_i|^2`, Distinct-Index Form)**
(Eq. (15), `TAMS.tex:253-264`): for mutually independent unit-spread Nakagami-`m` fading variables
`q_{i,1}, …, q_{i,N}` (`m > 0`, `ϱ_i ≥ 0`, `γ_n ≥ 0`), the expectation of the fourth power of the
co-phased equivalent channel `(equivalentChannel ϱi βi γ (fun n ↦ q n ω)) ^ 4` equals
`channelFourthMomentDistinctSum ϱi βi m γ`. -/
theorem integral_equivalentChannel_pow_four_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {ϱi βi m : ℝ} (hm : 0 < m) (hϱ : 0 ≤ ϱi)
    {γ : Fin N → ℝ} (hγ : ∀ n, 0 ≤ γ n)
    {q : Fin N → Ω → ℝ} (hindep : iIndepFun q P)
    (hq : ∀ n, HasLaw (q n) (nakagamiMeasure m 1) P) :
    ∫ ω, (equivalentChannel ϱi βi γ (fun n ↦ q n ω)) ^ 4 ∂P =
      channelFourthMomentDistinctSum ϱi βi m γ := by
  have ha2 : ∀ n, √(γ n) ^ 2 = γ n := fun n ↦ Real.sq_sqrt (hγ n)
  have ha4 : ∀ n, √(γ n) ^ 4 = γ n ^ 2 := fun n ↦ by
    calc √(γ n) ^ 4 = (√(γ n) ^ 2) ^ 2 := by ring
      _ = γ n ^ 2 := by rw [ha2 n]
  have hpoint : ∀ ω : Ω,
      (equivalentChannel ϱi βi γ (fun n ↦ q n ω)) ^ 4 =
        ϱi ^ 2 * βi ^ 4 *
          (((∑ n : Fin N, γ n ^ 2 * q n ω ^ 4) +
            4 * (∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1,
              (√(γ n1) ^ 3 * √(γ n2)) * (q n1 ω ^ 3 * q n2 ω)) +
            3 * (∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1,
              (γ n1 * γ n2) * (q n1 ω ^ 2 * q n2 ω ^ 2)) +
            6 * (∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1,
              ∑ n3 ∈ (Finset.univ.erase n1).erase n2,
                (γ n1 * √(γ n2) * √(γ n3)) * (q n1 ω ^ 2 * q n2 ω * q n3 ω))) +
            (∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1,
              ∑ n3 ∈ (Finset.univ.erase n1).erase n2,
                ∑ n4 ∈ ((Finset.univ.erase n1).erase n2).erase n3,
                  (√(γ n1) * √(γ n2) * √(γ n3) * √(γ n4)) *
                    (q n1 ω * q n2 ω * q n3 ω * q n4 ω))) := by
    intro ω
    rw [equivalentChannel_def]
    have hcoeff : (√ϱi * βi) ^ 4 = ϱi ^ 2 * βi ^ 4 := by
      calc (√ϱi * βi) ^ 4 = (√ϱi ^ 2) ^ 2 * βi ^ 4 := by ring
        _ = ϱi ^ 2 * βi ^ 4 := by rw [Real.sq_sqrt hϱ]
    rw [mul_pow, hcoeff]
    congr 1
    rw [sum_pow_four_eq_distinctSum (fun n ↦ √(γ n) * q n ω)]
    congr 1
    · congr 1
      · congr 1
        · congr 1
          · refine Finset.sum_congr rfl (fun n _ ↦ ?_)
            calc (√(γ n) * q n ω) ^ 4 = √(γ n) ^ 4 * q n ω ^ 4 := by ring
              _ = γ n ^ 2 * q n ω ^ 4 := by rw [ha4 n]
          · congr 1
            refine Finset.sum_congr rfl (fun n1 _ ↦
              Finset.sum_congr rfl (fun n2 _ ↦ by ring))
        · congr 1
          refine Finset.sum_congr rfl (fun n1 _ ↦
            Finset.sum_congr rfl (fun n2 _ ↦ ?_))
          calc (√(γ n1) * q n1 ω) ^ 2 * (√(γ n2) * q n2 ω) ^ 2
              = (√(γ n1) ^ 2 * √(γ n2) ^ 2) * (q n1 ω ^ 2 * q n2 ω ^ 2) := by ring
            _ = (γ n1 * γ n2) * (q n1 ω ^ 2 * q n2 ω ^ 2) := by rw [ha2 n1, ha2 n2]
      · congr 1
        refine Finset.sum_congr rfl (fun n1 _ ↦
          Finset.sum_congr rfl (fun n2 _ ↦
            Finset.sum_congr rfl (fun n3 _ ↦ ?_)))
        calc (√(γ n1) * q n1 ω) ^ 2 * (√(γ n2) * q n2 ω) * (√(γ n3) * q n3 ω)
            = (√(γ n1) ^ 2 * √(γ n2) * √(γ n3)) * (q n1 ω ^ 2 * q n2 ω * q n3 ω) := by ring
          _ = (γ n1 * √(γ n2) * √(γ n3)) * (q n1 ω ^ 2 * q n2 ω * q n3 ω) := by rw [ha2 n1]
    · refine Finset.sum_congr rfl (fun n1 _ ↦
        Finset.sum_congr rfl (fun n2 _ ↦
          Finset.sum_congr rfl (fun n3 _ ↦
            Finset.sum_congr rfl (fun n4 _ ↦ by ring))))
  have h_s1 := integrable_and_integral_finset_sum_const_mul
    (Finset.univ : Finset (Fin N)) (fun n ↦ γ n ^ 2) (fun n ω ↦ q n ω ^ 4) (nakagamiRawMoment4 m)
    (fun n _ ↦ ⟨integrable_pow_of_hasLaw_nakagami (hq n) 4, by
      rw [integral_pow_of_hasLaw_nakagami (hq n) 4, integral_quartic_nakagamiMeasure_unit hm]⟩)
  have h_s2 := integrable_and_integral_erase₂
    (fun n1 n2 ↦ √(γ n1) ^ 3 * √(γ n2)) (fun n1 n2 ω ↦ q n1 ω ^ 3 * q n2 ω)
    (nakagamiRawMoment3 m * nakagamiRawMoment1 m)
    (fun n1 n2 hne ↦ by
      have hp := integrable_and_integral_pair_pow hindep hq hne 3 1
      simp only [pow_one, integral_id_nakagamiMeasure_unit hm,
        integral_cube_nakagamiMeasure_unit hm] at hp
      exact hp)
  have h_s3 := integrable_and_integral_erase₂
    (fun n1 n2 ↦ γ n1 * γ n2) (fun n1 n2 ω ↦ q n1 ω ^ 2 * q n2 ω ^ 2)
    (nakagamiRawMoment2 ^ 2)
    (fun n1 n2 hne ↦ by
      have hp := integrable_and_integral_pair_pow hindep hq hne 2 2
      simp only [integral_sq_nakagamiMeasure_unit hm] at hp
      exact ⟨hp.1, hp.2.trans (by ring)⟩)
  have h_s4 := integrable_and_integral_erase₃
    (fun n1 n2 n3 ↦ γ n1 * √(γ n2) * √(γ n3))
    (fun n1 n2 n3 ω ↦ q n1 ω ^ 2 * q n2 ω * q n3 ω)
    (nakagamiRawMoment2 * nakagamiRawMoment1 m ^ 2)
    (fun n1 n2 n3 h12 h13 h23 ↦
      integrable_and_integral_triple_sq_one_one hm hindep hq h12 h13 h23)
  have h_s5 := integrable_and_integral_erase₄
    (fun n1 n2 n3 n4 ↦ √(γ n1) * √(γ n2) * √(γ n3) * √(γ n4))
    (fun n1 n2 n3 n4 ω ↦ q n1 ω * q n2 ω * q n3 ω * q n4 ω)
    (nakagamiRawMoment1 m ^ 4)
    (fun n1 n2 n3 n4 h12 h13 h14 h23 h24 h34 ↦
      integrable_and_integral_quad_one hm hindep hq h12 h13 h14 h23 h24 h34)
  simp_rw [hpoint]
  rw [integral_const_mul]
  have hint12 : Integrable
      (fun ω ↦ (∑ n : Fin N, γ n ^ 2 * q n ω ^ 4) +
        4 * (∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1,
          (√(γ n1) ^ 3 * √(γ n2)) * (q n1 ω ^ 3 * q n2 ω))) P :=
    h_s1.1.add (h_s2.1.const_mul 4)
  have hint123 : Integrable
      (fun ω ↦ (∑ n : Fin N, γ n ^ 2 * q n ω ^ 4) +
        4 * (∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1,
          (√(γ n1) ^ 3 * √(γ n2)) * (q n1 ω ^ 3 * q n2 ω)) +
        3 * (∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1,
          (γ n1 * γ n2) * (q n1 ω ^ 2 * q n2 ω ^ 2))) P :=
    hint12.add (h_s3.1.const_mul 3)
  have hint1234 : Integrable
      (fun ω ↦ (∑ n : Fin N, γ n ^ 2 * q n ω ^ 4) +
        4 * (∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1,
          (√(γ n1) ^ 3 * √(γ n2)) * (q n1 ω ^ 3 * q n2 ω)) +
        3 * (∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1,
          (γ n1 * γ n2) * (q n1 ω ^ 2 * q n2 ω ^ 2)) +
        6 * (∑ n1 : Fin N, ∑ n2 ∈ Finset.univ.erase n1,
          ∑ n3 ∈ (Finset.univ.erase n1).erase n2,
            (γ n1 * √(γ n2) * √(γ n3)) * (q n1 ω ^ 2 * q n2 ω * q n3 ω))) P :=
    hint123.add (h_s4.1.const_mul 6)
  rw [integral_add hint1234 h_s5.1,
    integral_add hint123 (h_s4.1.const_mul 6),
    integral_add hint12 (h_s3.1.const_mul 3),
    integral_add h_s1.1 (h_s2.1.const_mul 4),
    integral_const_mul, integral_const_mul, integral_const_mul,
    h_s1.2, h_s2.2, h_s3.2, h_s4.2, h_s5.2,
    channelFourthMomentDistinctSum_def]
  ring

/-- **Lemma 1 (Second Moment of `|h_i|^2`, Polynomial Form)**
(Eq. (15), `TAMS.tex:253-268`): under the hypotheses of `integral_equivalentChannel_pow_four_eq`,
`𝔼[|h_i|^4]` equals `channelFourthMomentPoly` evaluated at `(gammaPowerSum1 γ, gammaPowerSum2 γ,
gammaPowerSum3 γ, gammaPowerSum4 γ)`. -/
theorem integral_equivalentChannel_pow_four_eq_poly
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {ϱi βi m : ℝ} (hm : 0 < m) (hϱ : 0 ≤ ϱi)
    {γ : Fin N → ℝ} (hγ : ∀ n, 0 ≤ γ n)
    {q : Fin N → Ω → ℝ} (hindep : iIndepFun q P)
    (hq : ∀ n, HasLaw (q n) (nakagamiMeasure m 1) P) :
    ∫ ω, (equivalentChannel ϱi βi γ (fun n ↦ q n ω)) ^ 4 ∂P =
      channelFourthMomentPoly ϱi βi m
        (gammaPowerSum1 γ) (gammaPowerSum2 γ) (gammaPowerSum3 γ) (gammaPowerSum4 γ) := by
  rw [integral_equivalentChannel_pow_four_eq hm hϱ hγ hindep hq,
    channelFourthMomentDistinctSum_eq_poly ϱi βi m hγ]

/-! ### Section III.E: Single-Element Partition Identity and Finite-`N` Errata Counterexample -/

/-- For a single-element array (`N_x = 1, N_y = 1`) centered at `(0, 0)`, the element impinging
energy `impingingEnergy α d0 0 0 δx δy` coincides exactly with the full-aperture integral
`apertureIntegralA2 1 1 δx δy α d0`. -/
theorem impingingEnergy_singleElement_eq_apertureIntegralA2 (α d0 δx δy : ℝ) :
    impingingEnergy α d0 0 0 δx δy = apertureIntegralA2 1 1 δx δy α d0 := by
  rw [impingingEnergy_def, apertureIntegralA2_def, elementRegion_def, apertureRegion_def]
  have hx1 : (0 : ℝ) - δx / 2 = -((1 : ℕ) : ℝ) * δx / 2 := by push_cast; ring
  have hx2 : (0 : ℝ) + δx / 2 = ((1 : ℕ) : ℝ) * δx / 2 := by push_cast; ring
  have hy1 : (0 : ℝ) - δy / 2 = -((1 : ℕ) : ℝ) * δy / 2 := by push_cast; ring
  have hy2 : (0 : ℝ) + δy / 2 = ((1 : ℕ) : ℝ) * δy / 2 := by push_cast; ring
  rw [hx1, hx2, hy1, hy2]

private lemma volume_real_unitBox :
    volume.real (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) = 1 := by
  rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  norm_num

private lemma continuous_feedPowerDensity_two_one :
    Continuous (feedPowerDensity 2 1) := by
  have heq : feedPowerDensity 2 1 =
      fun p : ℝ × ℝ ↦
        (2 + 1 : ℝ) * 1 ^ (2 + 1 : ℝ) / (2 * Real.pi) *
          (1 ^ 2 + p.1 ^ 2 + p.2 ^ 2) ^ (-(2 + 3 : ℝ) / 2) := by
    ext p
    exact feedPowerDensity_def 2 1 p
  rw [heq]
  refine continuous_const.mul ?_
  refine Continuous.rpow_const ?_ (fun p ↦ Or.inl (by positivity))
  exact (continuous_const.add (continuous_fst.pow 2)).add (continuous_snd.pow 2)

/-- **Errata Counterexample for Finite-`N` Discrete-to-Continuous Substitution in Lemma 1**
(`TAMS.tex:247-249, 272-275`): for a finite `N = 1` array (`N_x = 1, N_y = 1`) with `δ_x = 1`,
`δ_y = 1`, `λ = 4`, `α = 2`, `d_0 = 1`, the exact discrete half-power sum
`S₁ = ∑_{n=1}^1 √γ_n = √(impingingEnergy 2 1 0 0 1 1)` strictly differs from the continuous
Riemann-integral approximation `A₁ = apertureIntegralA1 1 1 1 1 4 2 1`. -/
theorem gammaPowerSum1_ne_apertureIntegralA1_singleElement :
    gammaPowerSum1 (fun _ : Fin 1 ↦ impingingEnergy 2 1 0 0 1 1) ≠
      apertureIntegralA1 1 1 1 1 4 2 1 := by
  let D : Set (ℝ × ℝ) := Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)
  have hD_eq : apertureRegion 1 1 1 1 = D := by
    rw [apertureRegion_def]
    dsimp [D]
    norm_num
  let c : ℝ := 3 / (2 * Real.pi)
  have hc_pos : 0 < c := by
    dsimp [c]
    positivity
  have hsqrt_c_pos : 0 < √c := Real.sqrt_pos.mpr hc_pos
  have hD_meas : MeasurableSet D :=
    (measurableSet_Icc : MeasurableSet (Set.Icc (-1 / 2 : ℝ) (1 / 2))).prod measurableSet_Icc
  have hD_compact : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have hD_vol : volume.real D = 1 := volume_real_unitBox
  have hint_f : IntegrableOn (feedPowerDensity 2 1) D volume :=
    continuous_feedPowerDensity_two_one.continuousOn.integrableOn_compact hD_compact
  have hint_f_half : IntegrableOn (fun p ↦ (feedPowerDensity 2 1 p) ^ ((1 : ℝ) / 2)) D volume :=
    ((continuous_feedPowerDensity_two_one.rpow_const
      (fun _ ↦ Or.inr (by norm_num))).continuousOn).integrableOn_compact hD_compact
  have hint_const_c : IntegrableOn (fun _ : ℝ × ℝ ↦ c) D volume :=
    continuousOn_const.integrableOn_compact hD_compact
  have hint_const_low :
      IntegrableOn (fun _ : ℝ × ℝ ↦ (1024 / 3125 : ℝ) * √c) D volume :=
    continuousOn_const.integrableOn_compact hD_compact
  have hf_le_c : ∀ p ∈ D, feedPowerDensity 2 1 p ≤ c := by
    intro p _
    rw [feedPowerDensity_def]
    have h1 : (2 + 1 : ℝ) * 1 ^ (2 + 1 : ℝ) / (2 * Real.pi) = c := by
      dsimp [c]
      norm_num
    rw [h1]
    have hbase : (1 : ℝ) ≤ 1 ^ 2 + p.1 ^ 2 + p.2 ^ 2 := by
      have : 0 ≤ p.1 ^ 2 + p.2 ^ 2 := by positivity
      linarith
    have hrpow : (1 ^ 2 + p.1 ^ 2 + p.2 ^ 2) ^ (-(2 + 3 : ℝ) / 2) ≤ (1 : ℝ) := by
      calc (1 ^ 2 + p.1 ^ 2 + p.2 ^ 2) ^ (-(2 + 3 : ℝ) / 2)
          ≤ (1 : ℝ) ^ (-(2 + 3 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_nonpos zero_lt_one hbase (by norm_num)
        _ = 1 := Real.one_rpow _
    exact mul_le_of_le_one_right hc_pos.le hrpow
  have hf_ge_low : ∀ p ∈ D,
      (1024 / 3125 : ℝ) * √c ≤ (feedPowerDensity 2 1 p) ^ ((1 : ℝ) / 2) := by
    intro p hp
    rcases Set.mem_prod.mp hp with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    have hx_sq : p.1 ^ 2 ≤ 1 / 4 := by nlinarith
    have hy_sq : p.2 ^ 2 ≤ 1 / 4 := by nlinarith
    have hbase_pos : 0 < 1 ^ 2 + p.1 ^ 2 + p.2 ^ 2 := by positivity
    have hbase_le : 1 ^ 2 + p.1 ^ 2 + p.2 ^ 2 ≤ (5 / 4 : ℝ) ^ (4 : ℝ) := by
      have h54 : (5 / 4 : ℝ) ^ (4 : ℝ) = 625 / 256 := by norm_num
      linarith
    have hrpow_ge :
        ((5 / 4 : ℝ) ^ (4 : ℝ)) ^ (-(2 + 3 : ℝ) / 2) ≤
          (1 ^ 2 + p.1 ^ 2 + p.2 ^ 2) ^ (-(2 + 3 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos hbase_pos hbase_le (by norm_num)
    have h54_eval : ((5 / 4 : ℝ) ^ (4 : ℝ)) ^ (-(2 + 3 : ℝ) / 2) = (1024 / 3125 : ℝ) ^ 2 := by
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h54_eval] at hrpow_ge
    have hf_ge : c * (1024 / 3125 : ℝ) ^ 2 ≤ feedPowerDensity 2 1 p := by
      rw [feedPowerDensity_def]
      have h1 : (2 + 1 : ℝ) * 1 ^ (2 + 1 : ℝ) / (2 * Real.pi) = c := by
        dsimp [c]
        norm_num
      rw [h1]
      exact mul_le_mul_of_nonneg_left hrpow_ge hc_pos.le
    have hsqrt_le := Real.sqrt_le_sqrt hf_ge
    rw [Real.sqrt_mul hc_pos.le, Real.sqrt_sq (by norm_num), mul_comm √c] at hsqrt_le
    rwa [← Real.sqrt_eq_rpow]
  have hLHS_le : gammaPowerSum1 (fun _ : Fin 1 ↦ impingingEnergy 2 1 0 0 1 1) ≤ √c := by
    rw [gammaPowerSum1_def, Fin.sum_univ_one,
      impingingEnergy_singleElement_eq_apertureIntegralA2, apertureIntegralA2_def, hD_eq]
    refine Real.sqrt_le_sqrt ?_
    have hmono := setIntegral_mono_on hint_f hint_const_c hD_meas hf_le_c
    simpa [setIntegral_const, hD_vol] using hmono
  have hRHS_ge : (4096 / 3125 : ℝ) * √c ≤ apertureIntegralA1 1 1 1 1 4 2 1 := by
    rw [apertureIntegralA1_def, hD_eq]
    have hscale : ((1 : ℝ) * 1 / 4 ^ 2) ^ (-(1 : ℝ) / 2) = 4 := by
      have h16 : (1 : ℝ) * 1 / 4 ^ 2 = (4 : ℝ) ^ (-2 : ℝ) := by norm_num
      rw [h16, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hscale]
    have hmono := setIntegral_mono_on hint_const_low hint_f_half hD_meas hf_ge_low
    rw [setIntegral_const, hD_vol, one_smul] at hmono
    linarith
  have hstrict : gammaPowerSum1 (fun _ : Fin 1 ↦ impingingEnergy 2 1 0 0 1 1) <
      apertureIntegralA1 1 1 1 1 4 2 1 := by
    linarith
  exact hstrict.ne

/-! ### Section III.F: Gamma / Inverse-Gamma Moment Matching and Cumulant Reduction -/

/-- Shape parameter `ν_i = M₁^2 / (M₂ - M₁^2)` of the Gamma and Inverse-Gamma moment-matching
approximation with first moment `M₁ = 𝔼[|h_i|^2]` and second raw moment `M₂ = 𝔼[|h_i|^4]`
(`TAMS.tex:284-288`). -/
def momentMatchedGammaShape (M1 M2 : ℝ) : ℝ :=
  ProbabilityTheory.gammaMomentMatchShape M1 (M2 - M1 ^ 2)

theorem momentMatchedGammaShape_def (M1 M2 : ℝ) :
    momentMatchedGammaShape M1 M2 =
      ProbabilityTheory.gammaMomentMatchShape M1 (M2 - M1 ^ 2) := by rfl

/-- Scale parameter `ς_i = (M₂ - M₁^2) / M₁` of the Gamma moment-matching approximation with first
moment `M₁ = 𝔼[|h_i|^2]` and second raw moment `M₂ = 𝔼[|h_i|^4]` (`TAMS.tex:285-286`). -/
def momentMatchedGammaScale (M1 M2 : ℝ) : ℝ :=
  ProbabilityTheory.gammaMomentMatchScale M1 (M2 - M1 ^ 2)

theorem momentMatchedGammaScale_def (M1 M2 : ℝ) :
    momentMatchedGammaScale M1 M2 =
      ProbabilityTheory.gammaMomentMatchScale M1 (M2 - M1 ^ 2) := by rfl

/-- Inverse-Gamma scale/rate parameter `ς_i' = 1 / ς_i = M₁ / (M₂ - M₁^2)` of the reciprocal
channel `1 / |h_i|^2` under two-moment Gamma matching (`TAMS.tex:287-289`). -/
def momentMatchedInverseGammaRate (M1 M2 : ℝ) : ℝ :=
  (momentMatchedGammaScale M1 M2)⁻¹

theorem momentMatchedInverseGammaRate_def (M1 M2 : ℝ) :
    momentMatchedInverseGammaRate M1 M2 =
      (momentMatchedGammaScale M1 M2)⁻¹ := by rfl

/-- Explicit ratio form `momentMatchedInverseGammaRate M1 M2 = M1 / (M2 - M1 ^ 2)`. -/
theorem momentMatchedInverseGammaRate_eq (M1 M2 : ℝ) :
    momentMatchedInverseGammaRate M1 M2 = M1 / (M2 - M1 ^ 2) := by
  rw [momentMatchedInverseGammaRate_def, momentMatchedGammaScale_def,
    ProbabilityTheory.gammaMomentMatchScale_def, inv_div]

/-- First equation of Eq. (16) (`\label{NOMA_Design_13}`, `TAMS.tex:290-292`): for `0 < M₁`,
`M₁^2 < M₂`, and `M₂ < 2 M₁^2` (so `ν_i' > 1` and `ς_i' > 0`), the expectation of the
moment-matched Inverse-Gamma distribution `inverseGammaMeasure ν_i' ς_i'` equals
`ς_i' / (ν_i' - 1)`. -/
theorem integral_id_inverseGammaMeasure_momentMatched {M1 M2 : ℝ}
    (hM1 : 0 < M1) (hM12 : M1 ^ 2 < M2) (hM2 : M2 < 2 * M1 ^ 2) :
    ∫ x, x ∂inverseGammaMeasure
        (momentMatchedGammaShape M1 M2) (momentMatchedInverseGammaRate M1 M2) =
      momentMatchedInverseGammaRate M1 M2 / (momentMatchedGammaShape M1 M2 - 1) := by
  have hvar : 0 < M2 - M1 ^ 2 := sub_pos.mpr hM12
  have hr : 0 < momentMatchedInverseGammaRate M1 M2 := by
    rw [momentMatchedInverseGammaRate_def, momentMatchedGammaScale_def]
    exact inv_pos.mpr (ProbabilityTheory.gammaMomentMatchScale_pos hM1 hvar)
  have ha : 1 < momentMatchedGammaShape M1 M2 := by
    rw [momentMatchedGammaShape_def, ProbabilityTheory.gammaMomentMatchShape_def,
      one_lt_div hvar]
    linarith
  exact TauCeti.Probability.integral_id_inverseGammaMeasure hr ha

/-- Second equation of Eq. (16) (`\label{NOMA_Design_13}`, `TAMS.tex:291-294`): for
`M₂ ≠ M₁^2`, the Inverse-Gamma mean ratio `ς_i' / (ν_i' - 1)` simplifies to
`M₁ / (2 M₁^2 - M₂)`. -/
theorem momentMatchedInverseGammaMean_eq (M1 : ℝ) {M2 : ℝ}
    (hvar : M2 - M1 ^ 2 ≠ 0) :
    momentMatchedInverseGammaRate M1 M2 / (momentMatchedGammaShape M1 M2 - 1) =
      M1 / (2 * M1 ^ 2 - M2) := by
  rw [momentMatchedInverseGammaRate_eq, momentMatchedGammaShape_def,
    ProbabilityTheory.gammaMomentMatchShape_def]
  have hsub : M1 ^ 2 / (M2 - M1 ^ 2) - 1 = (2 * M1 ^ 2 - M2) / (M2 - M1 ^ 2) := by
    field_simp [hvar]
    ring
  rw [hsub, div_div_div_cancel_right₀ hvar]

/-- Combined expectation identity of Eq. (16) (`\label{NOMA_Design_13}`, `TAMS.tex:290-294`): for
`0 < M₁`, `M₁^2 < M₂`, and `M₂ < 2 M₁^2`, the mean of the moment-matched Inverse-Gamma distribution
equals `M₁ / (2 M₁^2 - M₂)`. -/
theorem integral_id_inverseGammaMeasure_momentMatched_eq {M1 M2 : ℝ}
    (hM1 : 0 < M1) (hM12 : M1 ^ 2 < M2) (hM2 : M2 < 2 * M1 ^ 2) :
    ∫ x, x ∂inverseGammaMeasure
        (momentMatchedGammaShape M1 M2) (momentMatchedInverseGammaRate M1 M2) =
      M1 / (2 * M1 ^ 2 - M2) := by
  rw [integral_id_inverseGammaMeasure_momentMatched hM1 hM12 hM2,
    momentMatchedInverseGammaMean_eq M1 (sub_pos.mpr hM12).ne']

/-- Cumulant reduction identity (Eqs. (16) and (19), `\label{NOMA_Design_13}` and
`\label{NOMA_Design_15}`, `TAMS.tex:290-315`): for non-zero large-scale fading `ϱ_i ≠ 0` and
amplitude splitting factor `β_i ≠ 0`, substituting the polynomial moment expressions
`M₁ = channelSecondMomentPoly ϱi βi m A1 A2` and
`M₂ = channelFourthMomentPoly ϱi βi m A1 A2 A3 A4` into `M₁ / (2 M₁^2 - M₂)` factors out
`(ϱ_i β_i^2)⁻¹` and reduces the moment ratio to the cumulant noise factor
`etaFactor m A1 A2 A3 A4`. -/
theorem channelMomentRatio_eq_etaFactor {ϱi βi : ℝ} (hϱ : ϱi ≠ 0) (hβ : βi ≠ 0)
    (m A1 A2 A3 A4 : ℝ) :
    channelSecondMomentPoly ϱi βi m A1 A2 /
        (2 * (channelSecondMomentPoly ϱi βi m A1 A2) ^ 2 -
          channelFourthMomentPoly ϱi βi m A1 A2 A3 A4) =
      (ϱi * βi ^ 2)⁻¹ * etaFactor m A1 A2 A3 A4 := by
  let num : ℝ := nakagamiCumulant1 m ^ 2 * A1 ^ 2 + nakagamiCumulant2 m * A2
  let den : ℝ :=
    nakagamiCumulant1 m ^ 4 * A1 ^ 4 -
      2 * nakagamiCumulant2 m * nakagamiCumulant1 m ^ 2 * A2 * A1 ^ 2 -
      nakagamiCumulant2 m ^ 2 * A2 ^ 2 -
      4 * nakagamiCumulant3 m * nakagamiCumulant1 m * A3 * A1 -
      nakagamiCumulant4 m * A4
  have hnum : channelSecondMomentPoly ϱi βi m A1 A2 = (ϱi * βi ^ 2) * num := by
    dsimp [num]
    rw [channelSecondMomentPoly_def, nakagamiCumulant1_def, nakagamiCumulant2_def]
    ring
  have hden :
      2 * (channelSecondMomentPoly ϱi βi m A1 A2) ^ 2 -
          channelFourthMomentPoly ϱi βi m A1 A2 A3 A4 =
        (ϱi * βi ^ 2) * ((ϱi * βi ^ 2) * den) := by
    dsimp [den]
    rw [channelSecondMomentPoly_def, channelFourthMomentPoly_def,
      nakagamiCumulant1_def, nakagamiCumulant2_def,
      nakagamiCumulant3_def, nakagamiCumulant4_def]
    ring
  have hϱβ : ϱi * βi ^ 2 ≠ 0 := mul_ne_zero hϱ (pow_ne_zero 2 hβ)
  rw [hden, hnum, mul_div_mul_left _ _ hϱβ, etaFactor_def]
  change num / ((ϱi * βi ^ 2) * den) = (ϱi * βi ^ 2)⁻¹ * (num / den)
  rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]
  ring

/-- Substitution of the moment-matched reciprocal channel expectation `(ϱ₁ β₁^2)⁻¹ * η₁` into the
Jensen lower bound `ergodicRateLowerBoundUE1` yields the closed-form theoretical ergodic rate lower
bound `rateLowerBoundUE1` (Eq. (17), `TAMS.tex:296-300`). -/
theorem ergodicRateLowerBoundUE1_etaFactor_eq_rateLowerBoundUE1
    {ϱ1 β1 : ℝ} (hϱ1 : ϱ1 ≠ 0) (hβ1 : β1 ≠ 0)
    (ρ κ1 κ2 εu1 εu2 εv σw1Sq m1 A1 A2 A3 A4 : ℝ) :
    ergodicRateLowerBoundUE1 ρ κ1 κ2 εu1 εu2 εv σw1Sq
        ((ϱ1 * β1 ^ 2)⁻¹ * etaFactor m1 A1 A2 A3 A4) =
      rateLowerBoundUE1 ρ ϱ1 β1 κ1 κ2 εu1 εu2 εv (etaFactor m1 A1 A2 A3 A4) σw1Sq := by
  change nomaRateUE1Inv ρ κ1 κ2 εu1 εu2 εv σw1Sq
      ((ϱ1 * β1 ^ 2)⁻¹ * etaFactor m1 A1 A2 A3 A4) =
    rateLowerBoundUE1 ρ ϱ1 β1 κ1 κ2 εu1 εu2 εv (etaFactor m1 A1 A2 A3 A4) σw1Sq
  rw [nomaRateUE1Inv_def, rateLowerBoundUE1_def]
  have hϱβ : ϱ1 * β1 ^ 2 ≠ 0 := mul_ne_zero hϱ1 (pow_ne_zero 2 hβ1)
  congr 1
  congr 1
  have hnum :
      ρ * ϱ1 * β1 ^ 2 * κ1 * εu1 * εv = (ϱ1 * β1 ^ 2) * (ρ * κ1 * εu1 * εv) := by
    ring
  have hden :
      ρ * ϱ1 * β1 ^ 2 * (1 - κ1 * εu1 * εv - κ2 * εu2 * εv) +
          etaFactor m1 A1 A2 A3 A4 * σw1Sq =
        (ϱ1 * β1 ^ 2) *
          (ρ * (1 - κ1 * εu1 * εv - κ2 * εu2 * εv) +
            σw1Sq * ((ϱ1 * β1 ^ 2)⁻¹ * etaFactor m1 A1 A2 A3 A4)) := by
    field_simp [hϱβ]
  rw [hnum, hden, mul_div_mul_left _ _ hϱβ]

/-- Substitution of the moment-matched reciprocal channel expectation `(ϱ₂ β₂^2)⁻¹ * η₂` into the
Jensen lower bound `ergodicRateLowerBoundUE2` yields the closed-form theoretical ergodic rate lower
bound `rateLowerBoundUE2` (Eq. (18), `TAMS.tex:303-307`). -/
theorem ergodicRateLowerBoundUE2_etaFactor_eq_rateLowerBoundUE2
    {ϱ2 β2 : ℝ} (hϱ2 : ϱ2 ≠ 0) (hβ2 : β2 ≠ 0)
    (ρ κ2 εu2 εv σw2Sq m2 A1 A2 A3 A4 : ℝ) :
    ergodicRateLowerBoundUE2 ρ κ2 εu2 εv σw2Sq
        ((ϱ2 * β2 ^ 2)⁻¹ * etaFactor m2 A1 A2 A3 A4) =
      rateLowerBoundUE2 ρ ϱ2 β2 κ2 εu2 εv (etaFactor m2 A1 A2 A3 A4) σw2Sq := by
  change nomaRateUE2Inv ρ κ2 εu2 εv σw2Sq
      ((ϱ2 * β2 ^ 2)⁻¹ * etaFactor m2 A1 A2 A3 A4) =
    rateLowerBoundUE2 ρ ϱ2 β2 κ2 εu2 εv (etaFactor m2 A1 A2 A3 A4) σw2Sq
  rw [nomaRateUE2Inv_def, rateLowerBoundUE2_def]
  have hϱβ : ϱ2 * β2 ^ 2 ≠ 0 := mul_ne_zero hϱ2 (pow_ne_zero 2 hβ2)
  congr 1
  congr 1
  have hnum :
      ρ * ϱ2 * β2 ^ 2 * κ2 * εu2 * εv = (ϱ2 * β2 ^ 2) * (ρ * κ2 * εu2 * εv) := by
    ring
  have hden :
      ρ * ϱ2 * β2 ^ 2 * (1 - κ2 * εu2 * εv) +
          etaFactor m2 A1 A2 A3 A4 * σw2Sq =
        (ϱ2 * β2 ^ 2) *
          (ρ * (1 - κ2 * εu2 * εv) +
            σw2Sq * ((ϱ2 * β2 ^ 2)⁻¹ * etaFactor m2 A1 A2 A3 A4)) := by
    field_simp [hϱβ]
  rw [hnum, hden, mul_div_mul_left _ _ hϱβ]

end Papers.arxiv_2405_01136
