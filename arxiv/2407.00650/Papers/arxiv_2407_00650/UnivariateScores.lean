module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romain Pic, Clément Dombry, Philippe
   Naveau, Maxime Taillardat, "Proper Scoring Rules for Multivariate Probabilistic Forecasts
   based on Aggregation and Transformation", arXiv:2407.00650 (v1),
   https://arxiv.org/abs/2407.00650v1, DOI: https://doi.org/10.5194/ascmo-11-23-2025. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2407_00650.Framework
public import TauCeti.Probability.Quantile
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.Probability.Quantile.Map

/-!
# Univariate Proper Scoring Rules and Expected Score Identities

This module formalizes the classical univariate scoring rules and their expected score
decompositions from Pic, Dombry, Naveau, and Taillardat, *Proper Scoring Rules for Multivariate
Probabilistic Forecasts based on Aggregation and Transformation* (`arXiv:2407.00650v1`), under
standard Lean axioms.

It covers the quantile score (pinball loss), the absolute error scoring rule, the quantile integral
representation and `Papers.arxiv_2407_00650` expected-score / propriety bridges for
`Statistics.crps` (reusing `PaperLib.Statistics.GoodnessOfFit.ContinuousCrps`), the univariate
Dawid-Sebastiani score (DSS) via `ProbabilityTheory.variance id`, and the Christensen-Moroz-Palmer
error-spread score (ESS) via `ProbabilityTheory.variance id` and `ProbabilityTheory.centralMoment`
(orders 3 and 4), together with all closed-form expected score identities from Appendix A.

## Main declarations

* `Papers.arxiv_2407_00650.quantileScore`,
  `Papers.arxiv_2407_00650.expectedScore_quantileScore_split`,
  `Papers.arxiv_2407_00650.expectedScore_quantileScore_sub`,
  `Papers.arxiv_2407_00650.isProperScoringRule_quantileScore`, and
  `Papers.arxiv_2407_00650.not_isStrictlyProperScoringRule_quantileScore`: the quantile score
  $\mathrm{QS}_\alpha(F, y) = (\mathbf{1}_{y \le F^{-1}(\alpha)} - \alpha)(F^{-1}(\alpha) - y)$,
  its expected score decompositions, and its propriety (without strict propriety) on
  $\mathcal{P}_1(\mathbb{R})$.
* `Papers.arxiv_2407_00650.median1D`, `Papers.arxiv_2407_00650.absoluteErrorScore`,
  `Papers.arxiv_2407_00650.absoluteErrorScore_eq_two_mul_quantileScore_half`,
  `Papers.arxiv_2407_00650.expectedScore_absoluteErrorScore_split`, and
  `Papers.arxiv_2407_00650.isProperScoringRule_absoluteErrorScore`: the median
  $\mathrm{med}(F) = F^{-1}(1/2)$, the absolute error scoring rule
  $\mathrm{AE}(F, y) = |\mathrm{med}(F) - y| = 2\,\mathrm{QS}_{1/2}(F, y)$, its expected score
  identities, and its propriety on $\mathcal{P}_1(\mathbb{R})$.
* `Papers.arxiv_2407_00650.crps_eq_expectation_abs_sub`,
  `Papers.arxiv_2407_00650.crps_eq_two_mul_integral_quantileScore`,
  `Papers.arxiv_2407_00650.integrableOn_quantileScore_Ioo`,
  `Papers.arxiv_2407_00650.expectedScore_crps`, and
  `Papers.arxiv_2407_00650.isStrictlyProperScoringRule_crps`: bridges on
  $\mathcal{P}_1(\mathbb{R})$ for `Statistics.crps` (paired with `Statistics.crps_dirac` and
  `Statistics.crps_eq_integral_abs_sub_half_integral_prod`), the quantile integral representation
  $\mathrm{CRPS}(F, y) = 2\int_0^1 \mathrm{QS}_\alpha(F, y)\,\mathrm{d}\alpha$, the expected
  score decomposition, and strict propriety of `Statistics.crps` on $\mathcal{P}_1(\mathbb{R})$.
* `Papers.arxiv_2407_00650.posVarMomentClass2`, `Papers.arxiv_2407_00650.univariateDSS`,
  `Papers.arxiv_2407_00650.expectedScore_univariateDSS`,
  `Papers.arxiv_2407_00650.scoreEntropy_univariateDSS`, and
  `Papers.arxiv_2407_00650.isProperScoringRule_univariateDSS`: the univariate Dawid-Sebastiani
  score $\mathrm{DSS}(F, y) = 2\log\sigma_F + (\mu_F - y)^2 / \sigma_F^2$, its expected score and
  entropy formulas, and its propriety on the positive-variance subclass of
  $\mathcal{P}_2(\mathbb{R})$.
* `Papers.arxiv_2407_00650.skewness1D`, `Papers.arxiv_2407_00650.kurtosis1D`,
  `Papers.arxiv_2407_00650.posVarMomentClass4`, `Papers.arxiv_2407_00650.errorSpreadScore`,
  `Papers.arxiv_2407_00650.expectedScore_errorSpreadScore`,
  `Papers.arxiv_2407_00650.scoreEntropy_errorSpreadScore`, and
  `Papers.arxiv_2407_00650.isProperScoringRule_errorSpreadScore`: standardized skewness and
  kurtosis (via `ProbabilityTheory.centralMoment id 3`/`4` and `ProbabilityTheory.variance id`),
  the error-spread score
  $\mathrm{ESS}(F, y) = (\sigma_F^2 - (\mu_F - y)^2 - (\mu_F - y)\sigma_F\gamma_F)^2$, its
  four-moment expected score decomposition, and its propriety on the positive-variance subclass of
  $\mathcal{P}_4(\mathbb{R})$.

## Source correspondence

* Section 2.2, Eq. (4) (`\label{eq:QS}`, lines 142–146) and Appendix A.2 (lines 786–808):
  `quantileScore`, `quantileScore_nonneg`, `expectedScore_quantileScore_split`,
  `expectedScore_quantileScore_sub`, `expectedScore_quantileScore_sub_of_le`,
  `expectedScore_quantileScore_sub_of_ge`, `isProperScoringRule_quantileScore`,
  `not_isStrictlyProperScoringRule_quantileScore`.
* Section 2.2, Eq. (3) (`\label{eq:AE}`, lines 138–142) and Appendix A.3 (lines 810–824):
  `median1D`, `absoluteErrorScore`, `absoluteErrorScore_eq_two_mul_quantileScore_half`,
  `expectedScore_absoluteErrorScore_split`, `expectedScore_absoluteErrorScore_sub`,
  `isProperScoringRule_absoluteErrorScore`, `not_isStrictlyProperScoringRule_absoluteErrorScore`,
  `exists_expectedScore_absoluteErrorScore_unbound_alpha_counterexample`.
* Section 2.2, Eqs. (6)–(8) (`\label{eq:CRPS}`,
  lines 160–167) and Appendix A.5 (lines 842–861): `Statistics.crps`, `Statistics.crps_dirac`,
  `Statistics.crps_eq_integral_abs_sub_half_integral_prod`, `crps_eq_expectation_abs_sub`,
  `crps_eq_two_mul_integral_quantileScore`, `integrableOn_quantileScore_Ioo`,
  `integrable_brierThresholdScore_volume`, `integrable_crps`,
  `expectedScore_crps_eq_expectation_abs_sub`, `expectedScore_crps`, `scoreEntropy_crps`,
  `scoreDivergence_crps`, `expectedScore_crps_eq_scoreEntropy_add`, `isProperScoringRule_crps`,
  `isStrictlyProperScoringRule_crps`.
* Section 2.2, Eq. (9) (`\label{eq:dss_univariate}`, lines 168–173) and Appendix A.6
  (lines 863–879): `posVarMomentClass2`, `univariateDSS`, `expectedScore_univariateDSS`,
  `scoreEntropy_univariateDSS`, `isProperScoringRule_univariateDSS`,
  `expectedScore_univariateDSS_eq_self_iff`.
* Section 2.2, Eq. (10) (`\label{eq:ESS}`, lines 174–179) and Appendix A.7 (lines 881–890):
  `ProbabilityTheory.centralMoment`, `skewness1D`, `kurtosis1D`, `posVarMomentClass4`,
  `errorSpreadScore`, `expectedScore_errorSpreadScore`, `scoreEntropy_errorSpreadScore`,
  `scoreDivergence_errorSpreadScore`, `isProperScoringRule_errorSpreadScore`.

## Formalization Notes

* Appendix A.3 (lines 821–822) writes $2\alpha\int_{\mathbb{R}} (\mathrm{med}(F) - y)\,
  G(\mathrm{d}y)$ and $(G(\mathrm{med}(F)) - \alpha)$ with an unbound parameter $\alpha$ instead
  of $\alpha = 1/2$. At $\alpha \ne 1/2$, both printed right-hand sides differ from
  $\mathbb{E}_G[\mathrm{AE}(F, Y)]$ (`expectedScore_absoluteErrorScore_split`,
  `expectedScore_absoluteErrorScore_sub`, counterexample
  `exists_expectedScore_absoluteErrorScore_unbound_alpha_counterexample`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal symmDiff

namespace Papers.arxiv_2407_00650

/-!
### Section 2.2 (Eq. (4)) & Appendix A.2: Quantile Score (Pinball Loss)
-/

section QuantileScore

/-- The quantile score (pinball loss) $\mathrm{QS}_\alpha(F, y) = (\mathbf{1}_{y \le F^{-1}(\alpha)}
- \alpha)(F^{-1}(\alpha) - y)$ at probability level `α`, where $F^{-1}(\alpha) =
\mathrm{quantile}(F, \alpha)$ is the generalized inverse cumulative distribution function of `F`. -/
noncomputable def quantileScore (α : ℝ) (F : Measure ℝ) (y : ℝ) : ℝ :=
  ((Set.Iic (F.quantile α)).indicator (fun _ ↦ (1 : ℝ)) y - α) * (F.quantile α - y)

/-- Unfolding lemma for `quantileScore`. -/
theorem quantileScore_def (α : ℝ) (F : Measure ℝ) (y : ℝ) :
    quantileScore α F y =
      ((Set.Iic (F.quantile α)).indicator (fun _ ↦ (1 : ℝ)) y - α) * (F.quantile α - y) := by
  rfl

/-- Pointwise evaluation of `quantileScore`. -/
@[grind =]
theorem quantileScore_apply (α : ℝ) (F : Measure ℝ) (y : ℝ) :
    quantileScore α F y =
      ((Set.Iic (F.quantile α)).indicator (fun _ ↦ (1 : ℝ)) y - α) * (F.quantile α - y) := by
  rfl

/-- When `y ≤ F.quantile α`, the quantile score evaluates to `(1 - α) * (F.quantile α - y)`. -/
theorem quantileScore_of_le {α : ℝ} (F : Measure ℝ) {y : ℝ} (hy : y ≤ F.quantile α) :
    quantileScore α F y = (1 - α) * (F.quantile α - y) := by
  simp [quantileScore, Set.indicator_of_mem (Set.mem_Iic.mpr hy)]

/-- When `F.quantile α < y`, the quantile score evaluates to `α * (y - F.quantile α)`. -/
theorem quantileScore_of_gt {α : ℝ} (F : Measure ℝ) {y : ℝ} (hy : F.quantile α < y) :
    quantileScore α F y = α * (y - F.quantile α) := by
  rw [quantileScore, Set.indicator_of_notMem (Set.notMem_Iic.mpr hy)]; ring

/-- The quantile score vanishes when the observation `y` equals the predicted quantile
`F.quantile α`. -/
theorem quantileScore_self (α : ℝ) (F : Measure ℝ) :
    quantileScore α F (F.quantile α) = 0 := by simp [quantileScore]

/-- For any probability level `α ∈ [0, 1]`, the quantile score `quantileScore α F y` is
nonnegative. -/
theorem quantileScore_nonneg {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (F : Measure ℝ) (y : ℝ) :
    0 ≤ quantileScore α F y := by
  rcases le_or_gt y (F.quantile α) with hy | hy
  · rw [quantileScore_of_le F hy]
    exact mul_nonneg (sub_nonneg.mpr hα.2) (sub_nonneg.mpr hy)
  · rw [quantileScore_of_gt F hy]
    exact mul_nonneg hα.1 (sub_nonneg.mpr hy.le)

/-- Decomposition of `quantileScore α F y` as the indicator of `Set.Iic (F.quantile α)` times
`F.quantile α - y` minus `α * (F.quantile α - y)`. -/
theorem quantileScore_eq_indicator_sub (α : ℝ) (F : Measure ℝ) (y : ℝ) :
    quantileScore α F y =
      (Set.Iic (F.quantile α)).indicator (fun z ↦ F.quantile α - z) y -
        α * (F.quantile α - y) := by
  rcases le_or_gt y (F.quantile α) with hy | hy
  · rw [quantileScore_of_le F hy, Set.indicator_of_mem (Set.mem_Iic.mpr hy)]; ring
  · rw [quantileScore_of_gt F hy, Set.indicator_of_notMem (Set.notMem_Iic.mpr hy)]; ring

/-- The cumulative distribution function of `Measure.dirac c` at `z` is the indicator of
`Set.Iic z` at `c`. -/
private theorem cdf_dirac_eq_indicator (c z : ℝ) :
    cdf (Measure.dirac c) z = (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) c := by
  rw [cdf_eq_real, Measure.real, Measure.dirac_apply' _ measurableSet_Iic]
  by_cases h : c ∈ Set.Iic z <;> simp [h]

/-- The quantile of a Dirac measure `Measure.dirac c` at any interior level `α ∈ (0, 1)` is `c`. -/
theorem quantile_dirac {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (c : ℝ) :
    (Measure.dirac c).quantile α = c := by
  refine le_antisymm (((Measure.dirac c).quantile_le_iff hα.1 hα.2).mpr ?_)
    (le_of_forall_lt fun x hxc ↦ ((Measure.dirac c).lt_quantile_iff hα.1 hα.2).mpr ?_)
  · rw [cdf_dirac_eq_indicator, Set.indicator_of_mem (Set.mem_Iic.mpr le_rfl)]
    exact hα.2.le
  · rw [cdf_dirac_eq_indicator, Set.indicator_of_notMem (Set.notMem_Iic.mpr hxc)]
    exact hα.1

/-- For any forecast `F` and any probability measure `G` with finite first moment,
`quantileScore α F` is `G`-integrable. -/
theorem integrable_quantileScore (α : ℝ) (F : Measure ℝ) {G : Measure ℝ}
    [IsProbabilityMeasure G] (hG : MemLp id 1 G) :
    Integrable (quantileScore α F) G := by
  have hG1 : Integrable (fun y : ℝ ↦ y) G := memLp_one_iff_integrable.mp hG
  have hlin : Integrable (fun y : ℝ ↦ F.quantile α - y) G :=
    (integrable_const (F.quantile α)).sub hG1
  rw [funext (quantileScore_eq_indicator_sub α F)]
  exact (hlin.indicator measurableSet_Iic).sub (hlin.const_mul α)

/-- Expected quantile score split into a truncated integral up to $F^{-1}(\alpha)$ and a full-line
integral:
$\mathbb{E}_G[\mathrm{QS}_\alpha(F, Y)] = \int_{(-\infty, F^{-1}(\alpha)]} (F^{-1}(\alpha) - y)\,
G(\mathrm{d}y) - \alpha \int_{\mathbb{R}} (F^{-1}(\alpha) - y)\,G(\mathrm{d}y)$. -/
theorem expectedScore_quantileScore_split (α : ℝ) (F : Measure ℝ) {G : Measure ℝ}
    [IsProbabilityMeasure G] (hG : MemLp id 1 G) :
    expectedScore (quantileScore α) F G =
      (∫ y in Set.Iic (F.quantile α), (F.quantile α - y) ∂G) -
        α * ∫ y, (F.quantile α - y) ∂G := by
  have hG1 : Integrable (fun y : ℝ ↦ y) G := memLp_one_iff_integrable.mp hG
  have hlin : Integrable (fun y : ℝ ↦ F.quantile α - y) G :=
    (integrable_const (F.quantile α)).sub hG1
  rw [expectedScore_def]
  simp_rw [quantileScore_eq_indicator_sub]
  rw [integral_sub (hlin.indicator measurableSet_Iic) (hlin.const_mul α),
    integral_indicator measurableSet_Iic, integral_const_mul]

/-- General excess expected quantile score identity for any forecast `F` and any probability
measure `G` with finite first moment:
$\mathbb{E}_G[\mathrm{QS}_\alpha(F, Y)] - \mathbb{E}_G[\mathrm{QS}_\alpha(G, Y)] =
(G(F^{-1}(\alpha)) - \alpha)(F^{-1}(\alpha) - G^{-1}(\alpha)) -
(\int_{(-\infty, F^{-1}(\alpha)]} (y - G^{-1}(\alpha))\,G(\mathrm{d}y) -
\int_{(-\infty, G^{-1}(\alpha)]} (y - G^{-1}(\alpha))\,G(\mathrm{d}y))$. -/
theorem expectedScore_quantileScore_sub (α : ℝ) (F : Measure ℝ) {G : Measure ℝ}
    [IsProbabilityMeasure G] (hG : MemLp id 1 G) :
    expectedScore (quantileScore α) F G - expectedScore (quantileScore α) G G =
      (cdf G (F.quantile α) - α) * (F.quantile α - G.quantile α) -
        ((∫ y in Set.Iic (F.quantile α), (y - G.quantile α) ∂G) -
          ∫ y in Set.Iic (G.quantile α), (y - G.quantile α) ∂G) := by
  have hG1 : Integrable (fun y : ℝ ↦ y) G := memLp_one_iff_integrable.mp hG
  have hqG : Integrable (fun y : ℝ ↦ G.quantile α - y) G :=
    (integrable_const (G.quantile α)).sub hG1
  have hdecomp : (fun y : ℝ ↦ F.quantile α - y) =
      fun y : ℝ ↦ (F.quantile α - G.quantile α) + (G.quantile α - y) := by ext y; ring
  have hset : ∫ y in Set.Iic (F.quantile α), (F.quantile α - y) ∂G =
      cdf G (F.quantile α) * (F.quantile α - G.quantile α) +
        ∫ y in Set.Iic (F.quantile α), (G.quantile α - y) ∂G := by
    rw [hdecomp, integral_add (integrableOn_const (by finiteness)) hqG.integrableOn,
      setIntegral_const, smul_eq_mul, ← cdf_eq_real]
  have hfull : ∫ y, (F.quantile α - y) ∂G =
      (F.quantile α - G.quantile α) + ∫ y, (G.quantile α - y) ∂G := by
    rw [hdecomp, integral_add (integrable_const _) hqG, integral_const, probReal_univ, one_smul]
  have hnegF : ∫ y in Set.Iic (F.quantile α), (G.quantile α - y) ∂G =
      - ∫ y in Set.Iic (F.quantile α), (y - G.quantile α) ∂G := by
    rw [← integral_neg]; congr 1 with y; ring
  have hnegG : ∫ y in Set.Iic (G.quantile α), (G.quantile α - y) ∂G =
      - ∫ y in Set.Iic (G.quantile α), (y - G.quantile α) ∂G := by
    rw [← integral_neg]; congr 1 with y; ring
  rw [expectedScore_quantileScore_split α F hG, expectedScore_quantileScore_split α G hG,
    hset, hfull, hnegF, hnegG]
  ring

/-- Excess expected quantile score identity when $G^{-1}(\alpha) \le F^{-1}(\alpha)$:
$\mathbb{E}_G[\mathrm{QS}_\alpha(F, Y)] - \mathbb{E}_G[\mathrm{QS}_\alpha(G, Y)] =
(G(F^{-1}(\alpha)) - \alpha)(F^{-1}(\alpha) - G^{-1}(\alpha)) -
\int_{(G^{-1}(\alpha), F^{-1}(\alpha)]} (y - G^{-1}(\alpha))\,G(\mathrm{d}y)$. -/
theorem expectedScore_quantileScore_sub_of_le (α : ℝ) (F : Measure ℝ) {G : Measure ℝ}
    [IsProbabilityMeasure G] (hG : MemLp id 1 G) (hle : G.quantile α ≤ F.quantile α) :
    expectedScore (quantileScore α) F G - expectedScore (quantileScore α) G G =
      (cdf G (F.quantile α) - α) * (F.quantile α - G.quantile α) -
        ∫ y in Set.Ioc (G.quantile α) (F.quantile α), (y - G.quantile α) ∂G := by
  have hG1 : Integrable (fun y : ℝ ↦ y) G := memLp_one_iff_integrable.mp hG
  have hyqG : Integrable (fun y : ℝ ↦ y - G.quantile α) G :=
    hG1.sub (integrable_const (G.quantile α))
  have hunion : Set.Iic (G.quantile α) ∪ Set.Ioc (G.quantile α) (F.quantile α) =
      Set.Iic (F.quantile α) := Iic_union_Ioc_eq_Iic hle
  have hdisj : Disjoint (Set.Iic (G.quantile α)) (Set.Ioc (G.quantile α) (F.quantile α)) :=
    Iic_disjoint_Ioc le_rfl
  have hsplit : ∫ y in Set.Iic (F.quantile α), (y - G.quantile α) ∂G =
      (∫ y in Set.Iic (G.quantile α), (y - G.quantile α) ∂G) +
        ∫ y in Set.Ioc (G.quantile α) (F.quantile α), (y - G.quantile α) ∂G := by
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioc hyqG.integrableOn hyqG.integrableOn]
  rw [expectedScore_quantileScore_sub α F hG, hsplit, add_sub_cancel_left]

/-- Excess expected quantile score identity when $F^{-1}(\alpha) \le G^{-1}(\alpha)$:
$\mathbb{E}_G[\mathrm{QS}_\alpha(F, Y)] - \mathbb{E}_G[\mathrm{QS}_\alpha(G, Y)] =
(G(F^{-1}(\alpha)) - \alpha)(F^{-1}(\alpha) - G^{-1}(\alpha)) +
\int_{(F^{-1}(\alpha), G^{-1}(\alpha)]} (y - G^{-1}(\alpha))\,G(\mathrm{d}y)$. -/
theorem expectedScore_quantileScore_sub_of_ge (α : ℝ) (F : Measure ℝ) {G : Measure ℝ}
    [IsProbabilityMeasure G] (hG : MemLp id 1 G) (hge : F.quantile α ≤ G.quantile α) :
    expectedScore (quantileScore α) F G - expectedScore (quantileScore α) G G =
      (cdf G (F.quantile α) - α) * (F.quantile α - G.quantile α) +
        ∫ y in Set.Ioc (F.quantile α) (G.quantile α), (y - G.quantile α) ∂G := by
  have hG1 : Integrable (fun y : ℝ ↦ y) G := memLp_one_iff_integrable.mp hG
  have hyqG : Integrable (fun y : ℝ ↦ y - G.quantile α) G :=
    hG1.sub (integrable_const (G.quantile α))
  have hunion : Set.Iic (F.quantile α) ∪ Set.Ioc (F.quantile α) (G.quantile α) =
      Set.Iic (G.quantile α) := Iic_union_Ioc_eq_Iic hge
  have hdisj : Disjoint (Set.Iic (F.quantile α)) (Set.Ioc (F.quantile α) (G.quantile α)) :=
    Iic_disjoint_Ioc le_rfl
  have hsplit : ∫ y in Set.Iic (G.quantile α), (y - G.quantile α) ∂G =
      (∫ y in Set.Iic (F.quantile α), (y - G.quantile α) ∂G) +
        ∫ y in Set.Ioc (F.quantile α) (G.quantile α), (y - G.quantile α) ∂G := by
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioc hyqG.integrableOn hyqG.integrableOn]
  rw [expectedScore_quantileScore_sub α F hG, hsplit]
  ring

/-- Nonnegativity of the excess expected quantile score for any forecast `F`, any probability
measure `G` with finite first moment, and any probability level $\alpha \in (0, 1)$. -/
theorem expectedScore_quantileScore_self_le {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (F : Measure ℝ) {G : Measure ℝ} [IsProbabilityMeasure G] (hG : MemLp id 1 G) :
    expectedScore (quantileScore α) G G ≤ expectedScore (quantileScore α) F G := by
  rw [← sub_nonneg]
  have hG1 : Integrable (fun y : ℝ ↦ y) G := memLp_one_iff_integrable.mp hG
  rcases le_or_gt (G.quantile α) (F.quantile α) with hle | hlt
  · rw [expectedScore_quantileScore_sub_of_le α F hG hle, sub_nonneg]
    have hyqG : IntegrableOn (fun y : ℝ ↦ y - G.quantile α)
        (Set.Ioc (G.quantile α) (F.quantile α)) G :=
      (hG1.sub (integrable_const _)).integrableOn
    have hconst : IntegrableOn (fun _ : ℝ ↦ F.quantile α - G.quantile α)
        (Set.Ioc (G.quantile α) (F.quantile α)) G := integrableOn_const (by finiteness)
    have hint_le : ∫ y in Set.Ioc (G.quantile α) (F.quantile α), (y - G.quantile α) ∂G ≤
        ∫ _ in Set.Ioc (G.quantile α) (F.quantile α), (F.quantile α - G.quantile α) ∂G := by
      refine setIntegral_mono_on hyqG hconst measurableSet_Ioc fun y hy ↦ ?_
      linarith [hy.2]
    rw [setIntegral_const, smul_eq_mul, G.measureReal_Ioc_eq_cdf_sub hle] at hint_le
    have hcdf_ge : α ≤ cdf G (G.quantile α) := G.le_cdf_quantile hα.2
    have hmul : (cdf G (F.quantile α) - cdf G (G.quantile α)) * (F.quantile α - G.quantile α) ≤
        (cdf G (F.quantile α) - α) * (F.quantile α - G.quantile α) :=
      mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hle)
    exact hint_le.trans hmul
  · rw [expectedScore_quantileScore_sub_of_ge α F hG hlt.le]
    have hqGy : Integrable (fun y : ℝ ↦ G.quantile α - y) G := (integrable_const _).sub hG1
    have hneg : ∫ y in Set.Ioc (F.quantile α) (G.quantile α), (y - G.quantile α) ∂G =
        - ∫ y in Set.Ioc (F.quantile α) (G.quantile α), (G.quantile α - y) ∂G := by
      rw [← integral_neg]; congr 1 with y; ring
    have hind_le : ∀ y : ℝ,
        (Set.Ioc (F.quantile α) (G.quantile α)).indicator (fun z ↦ G.quantile α - z) y ≤
          (Set.Ioo (F.quantile α) (G.quantile α)).indicator
            (fun _ ↦ G.quantile α - F.quantile α) y := by
      intro y
      by_cases hy : y ∈ Set.Ioc (F.quantile α) (G.quantile α)
      · rw [Set.indicator_of_mem hy]
        rcases Set.mem_Ioc.mp hy with ⟨hy1, hy2⟩
        rcases hy2.lt_or_eq with hylt | hyeq
        · rw [Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hy1, hylt⟩)]
          linarith
        · rw [hyeq, sub_self, Set.indicator_of_notMem (fun h ↦ (Set.mem_Ioo.mp h).2.ne rfl)]
      · rw [Set.indicator_of_notMem hy,
          Set.indicator_of_notMem (fun h ↦ hy (Set.Ioo_subset_Ioc_self h))]
    have hint_le : ∫ y in Set.Ioc (F.quantile α) (G.quantile α), (G.quantile α - y) ∂G ≤
        G.real (Set.Ioo (F.quantile α) (G.quantile α)) * (G.quantile α - F.quantile α) := by
      rw [← integral_indicator measurableSet_Ioc]
      have hmono := integral_mono (hqGy.indicator measurableSet_Ioc)
        ((integrable_const (G.quantile α - F.quantile α)).indicator measurableSet_Ioo) hind_le
      rwa [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul] at hmono
    have hsdiff : Set.Ioo (F.quantile α) (G.quantile α) =
        Set.Iio (G.quantile α) \ Set.Iic (F.quantile α) := by
      ext y; simp
    have hsub_set : Set.Iic (F.quantile α) ⊆ Set.Iio (G.quantile α) :=
      fun _ hy ↦ lt_of_le_of_lt hy hlt
    have hmeas_Ioo : G.real (Set.Ioo (F.quantile α) (G.quantile α)) =
        G.real (Set.Iio (G.quantile α)) - cdf G (F.quantile α) := by
      rw [hsdiff, measureReal_sdiff hsub_set measurableSet_Iic, cdf_eq_real]
    have hIio_le : G.real (Set.Iio (G.quantile α)) ≤ α := G.measureReal_Iio_quantile_le hα.1
    have hprod_le :
        G.real (Set.Ioo (F.quantile α) (G.quantile α)) * (G.quantile α - F.quantile α) ≤
          (α - cdf G (F.quantile α)) * (G.quantile α - F.quantile α) := by
      rw [hmeas_Ioo]
      exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hlt.le)
    have htot := hint_le.trans hprod_le
    rw [hneg]
    linarith

/-- **Propriety of the Quantile Score**: For any probability level $\alpha \in (0, 1)$, the quantile
score `quantileScore α` is a proper scoring rule relative to $\mathcal{P}_1(\mathbb{R})$. -/
theorem isProperScoringRule_quantileScore {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsProperScoringRule (quantileScore α) (probMomentClass 1 ℝ) := by
  refine ⟨fun F _ G hG ↦ ?_, fun F _ G hG ↦ ?_⟩
  · have : IsProbabilityMeasure G := hG.1
    exact integrable_quantileScore α F hG.2
  · have : IsProbabilityMeasure G := hG.1
    exact expectedScore_quantileScore_self_le hα F hG.2

/-- If two forecasts `F` and `G` share the same `α`-quantile, then their quantile scores coincide
everywhere. -/
theorem quantileScore_eq_of_quantile_eq {α : ℝ} {F G : Measure ℝ}
    (hq : F.quantile α = G.quantile α) : quantileScore α F = quantileScore α G := by
  ext y; simp [quantileScore, hq]

/-- The quantile score `quantileScore α` ($\alpha \in (0, 1)$) is not strictly proper on
$\mathcal{P}_1(\mathbb{R})$, because distinct distributions in $\mathcal{P}_1(\mathbb{R})$ can share
the same $\alpha$-quantile. -/
theorem not_isStrictlyProperScoringRule_quantileScore {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ IsStrictlyProperScoringRule (quantileScore α) (probMomentClass 1 ℝ) := by
  intro hstrict
  let q₀ : ℝ := (gaussianReal 0 1).quantile α
  let F : Measure ℝ := Measure.dirac 0
  let G : Measure ℝ := gaussianReal (-q₀) 1
  have hF : F ∈ probMomentClass 1 ℝ := dirac_mem_probMomentClass_real ENNReal.one_ne_top 0
  have hG : G ∈ probMomentClass 1 ℝ := gaussianReal_mem_probMomentClass ENNReal.one_ne_top (-q₀) 1
  have hG_map : G = (gaussianReal 0 1).map (fun x ↦ x + -q₀) := by
    rw [gaussianReal_map_add_const, zero_add]
  have hqG : G.quantile α = 0 := by
    rw [hG_map, Measure.quantile_map_of_monotone
      (fun _ _ hxy ↦ add_le_add_left hxy _) (continuous_id.add continuous_const) hα.1 hα.2]
    exact add_neg_cancel q₀
  have hqF : F.quantile α = 0 := quantile_dirac hα 0
  have hscore : quantileScore α F = quantileScore α G :=
    quantileScore_eq_of_quantile_eq (hqF.trans hqG.symm)
  have heq : expectedScore (quantileScore α) G G = expectedScore (quantileScore α) F G := by
    rw [expectedScore_def, expectedScore_def, hscore]
  have hFG : F = G := (hstrict.expectedScore_eq_iff hF hG).mp heq
  have hvar := congr_arg (variance id) hFG
  simp [F, G, variance_id_gaussianReal] at hvar

end QuantileScore

/-!
### Section 2.2 (Eq. (3)) & Appendix A.3: Median and Absolute Error Score
-/

section AbsoluteErrorScore

/-- The median $\mathrm{med}(F) = F^{-1}(1/2)$ of a measure `F` on `ℝ`, defined as its quantile at
level $1/2$. -/
noncomputable def median1D (F : Measure ℝ) : ℝ := F.quantile (1 / 2)

/-- Unfolding lemma for `median1D`. -/
theorem median1D_def (F : Measure ℝ) : median1D F = F.quantile (1 / 2) := by rfl

/-- The median of a Dirac measure `Measure.dirac c` is `c`. -/
@[simp, grind =]
theorem median1D_dirac (c : ℝ) : median1D (Measure.dirac c) = c :=
  quantile_dirac ⟨by norm_num, by norm_num⟩ c

/-- The absolute error scoring rule $\mathrm{AE}(F, y) = |\mathrm{med}(F) - y|$. -/
noncomputable def absoluteErrorScore (F : Measure ℝ) (y : ℝ) : ℝ := |median1D F - y|

/-- Unfolding lemma for `absoluteErrorScore`. -/
theorem absoluteErrorScore_def (F : Measure ℝ) (y : ℝ) :
    absoluteErrorScore F y = |median1D F - y| := by rfl

/-- Pointwise evaluation of `absoluteErrorScore`. -/
@[grind =]
theorem absoluteErrorScore_apply (F : Measure ℝ) (y : ℝ) :
    absoluteErrorScore F y = |median1D F - y| := by rfl

/-- The absolute error scoring rule is everywhere nonnegative. -/
theorem absoluteErrorScore_nonneg (F : Measure ℝ) (y : ℝ) : 0 ≤ absoluteErrorScore F y :=
  abs_nonneg _

/-- The absolute error scoring rule equals twice the quantile score at level $1/2$:
$\mathrm{AE}(F, y) = 2\,\mathrm{QS}_{1/2}(F, y)$ for all `F : Measure ℝ` and `y : ℝ`. -/
theorem absoluteErrorScore_eq_two_mul_quantileScore_half (F : Measure ℝ) (y : ℝ) :
    absoluteErrorScore F y = 2 * quantileScore (1 / 2) F y := by
  unfold absoluteErrorScore median1D
  rcases le_or_gt y (F.quantile (1 / 2)) with hy | hy
  · rw [quantileScore_of_le F hy, abs_of_nonneg (sub_nonneg.mpr hy)]; ring
  · rw [quantileScore_of_gt F hy, abs_of_neg (sub_neg.mpr hy)]; ring

/-- For any forecast `F` and any probability measure `G` with finite first moment,
`absoluteErrorScore F` is `G`-integrable. -/
theorem integrable_absoluteErrorScore (F : Measure ℝ) {G : Measure ℝ}
    [IsProbabilityMeasure G] (hG : MemLp id 1 G) :
    Integrable (absoluteErrorScore F) G := by
  rw [funext (absoluteErrorScore_eq_two_mul_quantileScore_half F)]
  exact (integrable_quantileScore (1 / 2) F hG).const_mul 2

/-- The expected absolute error score equals twice the expected quantile score at level $1/2$. -/
theorem expectedScore_absoluteErrorScore_eq_two_mul_quantileScore (F G : Measure ℝ) :
    expectedScore absoluteErrorScore F G = 2 * expectedScore (quantileScore (1 / 2)) F G := by
  rw [expectedScore_def, expectedScore_def]
  simp_rw [absoluteErrorScore_eq_two_mul_quantileScore_half]
  exact integral_const_mul 2 _

/-- Expected absolute error split into a truncated integral up to $\mathrm{med}(F)$ and a full-line
integral:
$\mathbb{E}_G[\mathrm{AE}(F, Y)] = 2\int_{(-\infty, \mathrm{med}(F)]} (\mathrm{med}(F) - y)\,
G(\mathrm{d}y) - \int_{\mathbb{R}} (\mathrm{med}(F) - y)\,G(\mathrm{d}y)$. -/
theorem expectedScore_absoluteErrorScore_split (F : Measure ℝ) {G : Measure ℝ}
    [IsProbabilityMeasure G] (hG : MemLp id 1 G) :
    expectedScore absoluteErrorScore F G =
      2 * (∫ y in Set.Iic (median1D F), (median1D F - y) ∂G) -
        ∫ y, (median1D F - y) ∂G := by
  rw [expectedScore_absoluteErrorScore_eq_two_mul_quantileScore,
    expectedScore_quantileScore_split (1 / 2) F hG, median1D]
  ring

/-- Excess expected absolute error decomposition:
$\mathbb{E}_G[\mathrm{AE}(F, Y)] - \mathbb{E}_G[\mathrm{AE}(G, Y)] =
2\bigl((G(\mathrm{med}(F)) - 1/2)(\mathrm{med}(F) - \mathrm{med}(G)) -
(\int_{(-\infty, \mathrm{med}(F)]} (y - \mathrm{med}(G))\,G(\mathrm{d}y) -
\int_{(-\infty, \mathrm{med}(G)]} (y - \mathrm{med}(G))\,G(\mathrm{d}y))\bigr)$. -/
theorem expectedScore_absoluteErrorScore_sub (F : Measure ℝ) {G : Measure ℝ}
    [IsProbabilityMeasure G] (hG : MemLp id 1 G) :
    expectedScore absoluteErrorScore F G - expectedScore absoluteErrorScore G G =
      2 * ((cdf G (median1D F) - 1 / 2) * (median1D F - median1D G) -
        ((∫ y in Set.Iic (median1D F), (y - median1D G) ∂G) -
          ∫ y in Set.Iic (median1D G), (y - median1D G) ∂G)) := by
  rw [expectedScore_absoluteErrorScore_eq_two_mul_quantileScore F G,
    expectedScore_absoluteErrorScore_eq_two_mul_quantileScore G G, ← mul_sub,
    expectedScore_quantileScore_sub (1 / 2) F hG, median1D, median1D]

/-- **Propriety of the Absolute Error Score**: The absolute error scoring rule `absoluteErrorScore`
is proper relative to $\mathcal{P}_1(\mathbb{R})$. -/
theorem isProperScoringRule_absoluteErrorScore :
    IsProperScoringRule absoluteErrorScore (probMomentClass 1 ℝ) := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hqs := isProperScoringRule_quantileScore hhalf
  refine ⟨fun F hF G hG ↦ (hqs.integrable hF hG).const_mul 2 |>.congr
    (ae_of_all _ fun y ↦ (absoluteErrorScore_eq_two_mul_quantileScore_half F y).symm),
    fun F hF G hG ↦ ?_⟩
  rw [expectedScore_absoluteErrorScore_eq_two_mul_quantileScore,
    expectedScore_absoluteErrorScore_eq_two_mul_quantileScore]
  exact mul_le_mul_of_nonneg_left (hqs.expectedScore_self_le hF hG) zero_le_two

/-- The absolute error scoring rule is not strictly proper on $\mathcal{P}_1(\mathbb{R})$. -/
theorem not_isStrictlyProperScoringRule_absoluteErrorScore :
    ¬ IsStrictlyProperScoringRule absoluteErrorScore (probMomentClass 1 ℝ) := by
  intro hstrict
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  apply not_isStrictlyProperScoringRule_quantileScore hhalf
  refine ⟨isProperScoringRule_quantileScore hhalf, fun F hF G hG ↦ ?_⟩
  rw [← mul_right_inj' (two_ne_zero' ℝ),
    ← expectedScore_absoluteErrorScore_eq_two_mul_quantileScore,
    ← expectedScore_absoluteErrorScore_eq_two_mul_quantileScore]
  exact hstrict.expectedScore_eq_iff hF hG

/-- **Counterexample to the Unbound-$\alpha$ Formulas in Appendix A.3**: for `α = 1/4 ≠ 1/2` (and
in general for any `α ≠ 1/2`), with $F = \delta_1$ and $G = \delta_0$, both literal formulas from
Appendix A.3 (lines 821–822) disagree with $\mathbb{E}_G[\mathrm{AE}(F, Y)] = 1$ and the excess
expected score $\mathbb{E}_G[\mathrm{AE}(F, Y)] - \mathbb{E}_G[\mathrm{AE}(G, Y)] = 1$. -/
theorem exists_expectedScore_absoluteErrorScore_unbound_alpha_counterexample :
    ∃ (α : ℝ) (F G : Measure ℝ), F ∈ probMomentClass 1 ℝ ∧ G ∈ probMomentClass 1 ℝ ∧
      expectedScore absoluteErrorScore F G ≠
        2 * (∫ y in Set.Iic (median1D F), (median1D F - y) ∂G) -
          2 * α * ∫ y, (median1D F - y) ∂G ∧
      expectedScore absoluteErrorScore F G - expectedScore absoluteErrorScore G G ≠
        2 * ((cdf G (median1D F) - α) * (median1D F - median1D G) -
          ∫ y in Set.Ioc (median1D G) (median1D F), (y - median1D G) ∂G) := by
  let F : Measure ℝ := Measure.dirac 1
  let G : Measure ℝ := Measure.dirac 0
  have hF : F ∈ probMomentClass 1 ℝ := dirac_mem_probMomentClass_real ENNReal.one_ne_top 1
  have hG : G ∈ probMomentClass 1 ℝ := dirac_mem_probMomentClass_real ENNReal.one_ne_top 0
  have hmedF : median1D F = 1 := median1D_dirac 1
  have hmedG : median1D G = 0 := median1D_dirac 0
  have hEFG : expectedScore absoluteErrorScore F G = 1 := by
    rw [expectedScore_def, integral_dirac]; simp [absoluteErrorScore_apply, hmedF]
  have hEGG : expectedScore absoluteErrorScore G G = 0 := by
    rw [expectedScore_def, integral_dirac]; simp [absoluteErrorScore_apply, hmedG]
  have hIic : ∫ y in Set.Iic (1 : ℝ), (1 - y) ∂G = 1 := by
    have h0 : (0 : ℝ) ∈ Set.Iic (1 : ℝ) := Set.mem_Iic.mpr (by norm_num)
    rw [← integral_indicator measurableSet_Iic, integral_dirac, Set.indicator_of_mem h0]; norm_num
  have hfull : ∫ y : ℝ, (1 - y) ∂G = 1 := by rw [integral_dirac]; norm_num
  have hcdf : cdf G 1 = 1 := by
    rw [cdf_dirac_eq_indicator, Set.indicator_of_mem (Set.mem_Iic.mpr (by norm_num))]
  have hIoc : ∫ y in Set.Ioc (0 : ℝ) 1, (y - 0) ∂G = 0 := by
    have h0 : (0 : ℝ) ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ lt_irrefl (0 : ℝ) h.1
    rw [← integral_indicator measurableSet_Ioc, integral_dirac, Set.indicator_of_notMem h0]
  refine ⟨1 / 4, F, G, hF, hG, ?_, ?_⟩
  · rw [hEFG, hmedF, hIic, hfull]; norm_num
  · rw [hEFG, hEGG, hmedF, hmedG, hcdf, hIoc]; norm_num

end AbsoluteErrorScore

/-!
### Section 2.2 (Eqs. (6a)–(6c)) & Appendix A.5: Continuous Ranked Probability Score (CRPS)
-/

section ContinuousRankedProbabilityScore

/-- Lower integral identity $\int_{(0, c]} 2\alpha\,\mathrm{d}\alpha = c^2$ for $0 \le c$. -/
private theorem lintegral_two_mul_Ioc {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ α in Set.Ioc (0 : ℝ) c, ENNReal.ofReal (2 * α) = ENNReal.ofReal (c ^ 2) := by
  have hint : IntegrableOn (fun α : ℝ ↦ 2 * α) (Set.Ioc 0 c) volume :=
    Continuous.integrableOn_Ioc (by fun_prop)
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) c)] fun α : ℝ ↦ 2 * α := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
    change 0 ≤ 2 * α; linarith [hα.1]
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← intervalIntegral.integral_of_le hc, intervalIntegral.integral_const_mul, integral_id]
  ring_nf

/-- Lower integral identity $\int_{(c, 1)} 2(1 - \alpha)\,\mathrm{d}\alpha = (1 - c)^2$ for
$c \le 1$. -/
private theorem lintegral_two_mul_one_sub_Ioo {c : ℝ} (hc : c ≤ 1) :
    ∫⁻ α in Set.Ioo c (1 : ℝ), ENNReal.ofReal (2 * (1 - α)) = ENNReal.ofReal ((1 - c) ^ 2) := by
  have hint : IntegrableOn (fun α : ℝ ↦ 2 * (1 - α)) (Set.Ioo c 1) volume :=
    (Continuous.integrableOn_Ioc (by fun_prop)).mono_set Set.Ioo_subset_Ioc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo c (1 : ℝ))] fun α : ℝ ↦ 2 * (1 - α) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα
    change 0 ≤ 2 * (1 - α); linarith [hα.2]
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hc, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x) (1 : ℝ), integral_id]
  ring_nf

/-- **Quantile Integral Representation of CRPS**: For every measure `F : Measure ℝ` and observation
`y : ℝ`,
$\mathrm{CRPS}(F, y) = 2 \int_{(0, 1)} \mathrm{QS}_\alpha(F, y)\,\mathrm{d}\alpha$. -/
theorem crps_eq_two_mul_integral_quantileScore (F : Measure ℝ) (y : ℝ) :
    Statistics.crps F y = 2 * ∫ α in Set.Ioo (0 : ℝ) 1, quantileScore α F y := by
  let U : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have : IsProbabilityMeasure U := ⟨by simp [U]⟩
  let w₁ : ℝ → ℝ≥0∞ := fun α ↦ ENNReal.ofReal (2 * α)
  let w₂ : ℝ → ℝ≥0∞ := fun α ↦ ENNReal.ofReal (2 * (1 - α))
  have hw₁ : Measurable w₁ := by fun_prop
  have hw₂ : Measurable w₂ := by fun_prop
  let m₁ : Measure ℝ := U.withDensity w₁
  let m₂ : Measure ℝ := U.withDensity w₂
  have hlayer₁ := TauCeti.lintegral_ofReal_sub_eq_lintegral_measure m₁
    (F.measurable_quantile.aemeasurable) (aemeasurable_const (b := y))
  have hlayer₂ := TauCeti.lintegral_ofReal_sub_eq_lintegral_measure m₂
    (aemeasurable_const (b := y)) (F.measurable_quantile.aemeasurable)
  have hLHS₁ : (∫⁻ α, ENNReal.ofReal (y - F.quantile α) ∂m₁) =
      ∫⁻ α, w₁ α * ENNReal.ofReal (y - F.quantile α) ∂U :=
    lintegral_withDensity_eq_lintegral_mul U hw₁ (by fun_prop)
  have hLHS₂ : (∫⁻ α, ENNReal.ofReal (F.quantile α - y) ∂m₂) =
      ∫⁻ α, w₂ α * ENNReal.ofReal (F.quantile α - y) ∂U :=
    lintegral_withDensity_eq_lintegral_mul U hw₂ (by fun_prop)
  have hRHS₁ : ∀ z : ℝ, m₁ {α | F.quantile α ≤ z ∧ z < y} =
      (Set.Iio y).indicator (fun t ↦ ENNReal.ofReal (cdf F t ^ 2)) z := by
    intro z
    by_cases hzy : z < y
    · rw [Set.indicator_of_mem hzy]
      have hset : {α | F.quantile α ≤ z ∧ z < y} = {α | F.quantile α ≤ z} := by ext α; simp [hzy]
      have hmeas : MeasurableSet {α | F.quantile α ≤ z} :=
        measurableSet_le F.measurable_quantile measurable_const
      rw [hset, withDensity_apply _ hmeas, Measure.restrict_restrict hmeas]
      have hinter : {α | F.quantile α ≤ z} ∩ Set.Ioo (0 : ℝ) 1 =
          Set.Ioc (0 : ℝ) (cdf F z) \ {(1 : ℝ)} := by
        ext α
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_sdiff, Set.mem_Ioc,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨hq, h0, h1⟩; exact ⟨⟨h0, (F.quantile_le_iff h0 h1).mp hq⟩, h1.ne⟩
        · rintro ⟨⟨h0, hle⟩, h1⟩
          have hlt1 : α < 1 := lt_of_le_of_ne (hle.trans (cdf_le_one F z)) h1
          exact ⟨(F.quantile_le_iff h0 hlt1).mpr hle, h0, hlt1⟩
      have hae : (Set.Ioc (0 : ℝ) (cdf F z) \ {(1 : ℝ)} : Set ℝ) =ᵐ[volume]
          Set.Ioc (0 : ℝ) (cdf F z) :=
        ae_eq_set.mpr ⟨by simp, measure_mono_null (fun x hx ↦ by
          simp only [Set.mem_sdiff, Set.mem_Ioc, not_and, not_not] at hx
          exact hx.2 hx.1) (measure_singleton (1 : ℝ))⟩
      rw [hinter, setLIntegral_congr hae, lintegral_two_mul_Ioc (cdf_nonneg F z)]
    · rw [Set.indicator_of_notMem hzy]
      have hset : {α | F.quantile α ≤ z ∧ z < y} = ∅ := by ext α; simp [hzy]
      rw [hset, measure_empty]
  have hRHS₂ : ∀ z : ℝ, m₂ {α | y ≤ z ∧ z < F.quantile α} =
      (Set.Ici y).indicator (fun t ↦ ENNReal.ofReal ((1 - cdf F t) ^ 2)) z := by
    intro z
    by_cases hyz : y ≤ z
    · rw [Set.indicator_of_mem hyz]
      have hset : {α | y ≤ z ∧ z < F.quantile α} = {α | z < F.quantile α} := by ext α; simp [hyz]
      have hmeas : MeasurableSet {α | z < F.quantile α} :=
        measurableSet_lt measurable_const F.measurable_quantile
      rw [hset, withDensity_apply _ hmeas, Measure.restrict_restrict hmeas]
      have hinter : {α | z < F.quantile α} ∩ Set.Ioo (0 : ℝ) 1 =
          Set.Ioo (cdf F z) (1 : ℝ) := by
        ext α
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo]
        constructor
        · rintro ⟨hq, h0, h1⟩; exact ⟨(F.lt_quantile_iff h0 h1).mp hq, h1⟩
        · rintro ⟨hgt, h1⟩
          have h0 : 0 < α := (cdf_nonneg F z).trans_lt hgt
          exact ⟨(F.lt_quantile_iff h0 h1).mpr hgt, h0, h1⟩
      rw [hinter, lintegral_two_mul_one_sub_Ioo (cdf_le_one F z)]
    · rw [Set.indicator_of_notMem hyz]
      have hset : {α | y ≤ z ∧ z < F.quantile α} = ∅ := by ext α; simp [hyz]
      rw [hset, measure_empty]
  have hsum_LHS : (∫⁻ α, ENNReal.ofReal (2 * quantileScore α F y) ∂U) =
      (∫⁻ α, w₁ α * ENNReal.ofReal (y - F.quantile α) ∂U) +
        ∫⁻ α, w₂ α * ENNReal.ofReal (F.quantile α - y) ∂U := by
    rw [← lintegral_add_left (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun α hα ↦ ?_
    rcases le_or_gt y (F.quantile α) with hy | hy
    · rw [quantileScore_of_le F hy,
        ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hy), mul_zero, zero_add,
        ← ENNReal.ofReal_mul (by linarith [hα.2] : 0 ≤ 2 * (1 - α))]
      congr 1; ring
    · rw [quantileScore_of_gt F hy,
        ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hy.le), mul_zero, add_zero,
        ← ENNReal.ofReal_mul (by linarith [hα.1] : 0 ≤ 2 * α)]
      congr 1; ring
  have hsum_RHS : (∫⁻ z, ENNReal.ofReal (brierThresholdScore z F y)) =
      (∫⁻ z, m₁ {α | F.quantile α ≤ z ∧ z < y}) +
        ∫⁻ z, m₂ {α | y ≤ z ∧ z < F.quantile α} := by
    simp_rw [hRHS₁, hRHS₂]
    have hmeas1 : Measurable fun t : ℝ ↦ ENNReal.ofReal (cdf F t ^ 2) := by
      have : Measurable (cdf F) := (monotone_cdf F).measurable
      fun_prop
    rw [← lintegral_add_left (hmeas1.indicator measurableSet_Iio)]
    refine lintegral_congr fun z ↦ ?_
    rcases lt_or_ge z y with hzy | hyz
    · rw [Set.indicator_of_mem hzy, Set.indicator_of_notMem (not_le.mpr hzy), add_zero,
        brierThresholdScore_of_gt F hzy]
    · rw [Set.indicator_of_notMem (not_lt.mpr hyz), Set.indicator_of_mem hyz, zero_add,
        brierThresholdScore_of_le F hyz]
      congr 1; ring
  have hlintegral_eq : (∫⁻ z, ENNReal.ofReal (brierThresholdScore z F y)) =
      ∫⁻ α, ENNReal.ofReal (2 * quantileScore α F y) ∂U := by
    rw [hsum_RHS, hsum_LHS, ← hLHS₁, ← hLHS₂, hlayer₁, hlayer₂]
  have hmeas_bs : Measurable fun z : ℝ ↦ brierThresholdScore z F y := by
    simp_rw [brierThresholdScore_def]
    have : Measurable (cdf F) := (monotone_cdf F).measurable
    have : Measurable fun z : ℝ ↦ (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) y := by
      have hEq : (fun z : ℝ ↦ (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) y) =
          (Set.Ici y).indicator (fun _ ↦ (1 : ℝ)) := by ext z; by_cases h : y ≤ z <;> simp [h]
      rw [hEq]; exact measurable_const.indicator measurableSet_Ici
    fun_prop
  have hmeas_qs : Measurable fun α : ℝ ↦ 2 * quantileScore α F y := by
    simp_rw [quantileScore_eq_indicator_sub]
    have h1 : Measurable fun α : ℝ ↦
        (Set.Iic (F.quantile α)).indicator (fun z ↦ F.quantile α - z) y := by
      have hEq : (fun α : ℝ ↦
          (Set.Iic (F.quantile α)).indicator (fun z ↦ F.quantile α - z) y) =
          (F.quantile ⁻¹' Set.Ici y).indicator (fun α ↦ F.quantile α - y) := by
        ext α; by_cases h : y ≤ F.quantile α <;> simp [h]
      rw [hEq]
      exact (F.measurable_quantile.sub measurable_const).indicator
        (measurableSet_Ici.preimage F.measurable_quantile)
    fun_prop
  have hnn_qs : 0 ≤ᵐ[U] fun α : ℝ ↦ 2 * quantileScore α F y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα
    exact mul_nonneg zero_le_two (quantileScore_nonneg ⟨hα.1.le, hα.2.le⟩ F y)
  rw [crps_eq_integral_brierThresholdScore, ← integral_const_mul,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z ↦ brierThresholdScore_nonneg z F y)
      hmeas_bs.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hnn_qs hmeas_qs.aestronglyMeasurable, hlintegral_eq]

/-- For $F \in \mathcal{P}_1(\mathbb{R})$ and $y \in \mathbb{R}$, the quantile score
$\alpha \mapsto \mathrm{QS}_\alpha(F, y)$ is integrable on $(0, 1)$. -/
theorem integrableOn_quantileScore_Ioo {F : Measure ℝ} (hF : F ∈ probMomentClass 1 ℝ) (y : ℝ) :
    IntegrableOn (fun α ↦ quantileScore α F y) (Set.Ioo (0 : ℝ) 1) volume := by
  have : IsProbabilityMeasure F := hF.1
  have hq : IntegrableOn F.quantile (Set.Ioo (0 : ℝ) 1) volume :=
    (F.integrableOn_quantile_iff).mpr (memLp_one_iff_integrable.mp hF.2)
  have hsub : IntegrableOn (fun α ↦ F.quantile α - y) (Set.Ioo (0 : ℝ) 1) volume :=
    hq.sub (integrableOn_const (by simp))
  have hmeas : AEStronglyMeasurable (fun α ↦ quantileScore α F y)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    have h1 : Measurable fun α : ℝ ↦
        (Set.Iic (F.quantile α)).indicator (fun z ↦ F.quantile α - z) y := by
      have hEq : (fun α : ℝ ↦
          (Set.Iic (F.quantile α)).indicator (fun z ↦ F.quantile α - z) y) =
          (F.quantile ⁻¹' Set.Ici y).indicator (fun α ↦ F.quantile α - y) := by
        ext α; by_cases h : y ≤ F.quantile α <;> simp [h]
      rw [hEq]
      exact (F.measurable_quantile.sub measurable_const).indicator
        (measurableSet_Ici.preimage F.measurable_quantile)
    have h2 : Measurable fun α : ℝ ↦ quantileScore α F y := by
      simp_rw [quantileScore_eq_indicator_sub]; fun_prop
    exact h2.aestronglyMeasurable
  refine hsub.norm.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα
  rw [Real.norm_of_nonneg (quantileScore_nonneg ⟨hα.1.le, hα.2.le⟩ F y), Real.norm_eq_abs]
  rcases le_or_gt y (F.quantile α) with hy | hy
  · rw [quantileScore_of_le F hy, abs_of_nonneg (sub_nonneg.mpr hy)]
    exact mul_le_of_le_one_left (sub_nonneg.mpr hy) (by linarith [hα.1])
  · rw [quantileScore_of_gt F hy, abs_of_neg (sub_neg.mpr hy), neg_sub]
    exact mul_le_of_le_one_left (sub_nonneg.mpr hy.le) hα.2.le

/-- For any probability measure `F` with finite first moment and any `y : ℝ`,
`z ↦ brierThresholdScore z F y` is Lebesgue integrable on `ℝ`. -/
theorem integrable_brierThresholdScore_volume {F : Measure ℝ} [IsProbabilityMeasure F]
    (hF : MemLp id 1 F) (y : ℝ) :
    Integrable (fun z : ℝ ↦ brierThresholdScore z F y) volume := by
  refine (Statistics.integrable_sq_cdf_sub_indicator
    (memLp_one_iff_integrable.mp hF) y).congr (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [brierThresholdScore_def]
  split_ifs with hy <;> simp [hy]

/-- **Kernel Expectation Representation of CRPS**: For any forecast
$F \in \mathcal{P}_1(\mathbb{R})$ and any observation $y \in \mathbb{R}$,
$\mathrm{CRPS}(F, y) = \int_{\mathbb{R}} |x - y|\,F(\mathrm{d}x) -
\frac{1}{2} \int_{\mathbb{R} \times \mathbb{R}} |x - x'|\,(F \otimes F)(\mathrm{d}x, \mathrm{d}x')$.
-/
theorem crps_eq_expectation_abs_sub {F : Measure ℝ} (hF : F ∈ probMomentClass 1 ℝ) (y : ℝ) :
    Statistics.crps F y =
      (∫ x, |x - y| ∂F) - (1 / 2) * ∫ p, |p.1 - p.2| ∂(F.prod F) :=
  have : IsProbabilityMeasure F := hF.1
  Statistics.crps_eq_integral_abs_sub_half_integral_prod (memLp_one_iff_integrable.mp hF.2) y

/-- For $F, G \in \mathcal{P}_1(\mathbb{R})$, the CRPS function `Statistics.crps F` is
`G`-integrable. -/
theorem integrable_crps {F G : Measure ℝ}
    (hF : F ∈ probMomentClass 1 ℝ) (hG : G ∈ probMomentClass 1 ℝ) :
    Integrable (Statistics.crps F) G := by
  have : IsProbabilityMeasure F := hF.1; have : IsProbabilityMeasure G := hG.1
  have hprod : Integrable (fun p : ℝ × ℝ ↦ |p.1 - p.2|) (F.prod G) :=
    (((memLp_one_iff_integrable.mp hF.2).comp_fst G).sub
      ((memLp_one_iff_integrable.mp hG.2).comp_snd F)).abs
  rw [funext (crps_eq_expectation_abs_sub hF)]
  exact hprod.integral_prod_right.sub (integrable_const _)

/-- First expected CRPS identity (kernel expectation form): for
$F, G \in \mathcal{P}_1(\mathbb{R})$,
$\mathbb{E}_G[\mathrm{CRPS}(F, Y)] = \int_{\mathbb{R} \times \mathbb{R}} |x - y|\,
(F \otimes G)(\mathrm{d}x, \mathrm{d}y) - \frac{1}{2} \int_{\mathbb{R} \times \mathbb{R}} |x - x'|\,
(F \otimes F)(\mathrm{d}x, \mathrm{d}x')$. -/
theorem expectedScore_crps_eq_expectation_abs_sub {F G : Measure ℝ}
    (hF : F ∈ probMomentClass 1 ℝ) (hG : G ∈ probMomentClass 1 ℝ) :
    expectedScore Statistics.crps F G =
      (∫ p : ℝ × ℝ, |p.1 - p.2| ∂(F.prod G)) -
        (1 / 2) * ∫ p : ℝ × ℝ, |p.1 - p.2| ∂(F.prod F) := by
  have : IsProbabilityMeasure F := hF.1; have : IsProbabilityMeasure G := hG.1
  have hprod : Integrable (fun p : ℝ × ℝ ↦ |p.1 - p.2|) (F.prod G) :=
    (((memLp_one_iff_integrable.mp hF.2).comp_fst G).sub
      ((memLp_one_iff_integrable.mp hG.2).comp_snd F)).abs
  rw [expectedScore_def]; simp_rw [crps_eq_expectation_abs_sub hF]
  rw [integral_sub hprod.integral_prod_right (integrable_const _),
    ← integral_prod_symm _ hprod, integral_const, probReal_univ, one_smul]

/-- The entropy of the CRPS for $G \in \mathcal{P}_1(\mathbb{R})$ is
$e_{\mathrm{CRPS}}(G) = \int_{\mathbb{R}} G(z)(1 - G(z))\,\mathrm{d}z$. -/
theorem scoreEntropy_crps {G : Measure ℝ} (hG : G ∈ probMomentClass 1 ℝ) :
    scoreEntropy Statistics.crps G = ∫ z, cdf G z * (1 - cdf G z) := by
  have : IsProbabilityMeasure G := hG.1
  let B : ℝ × ℝ → ℝ := fun p ↦ brierThresholdScore p.1 G p.2
  have hB_meas : Measurable B := by
    have hcdf : Measurable fun p : ℝ × ℝ ↦ cdf G p.1 :=
      (monotone_cdf G).measurable.comp measurable_fst
    have hind : Measurable fun p : ℝ × ℝ ↦
        (Set.Iic p.1).indicator (fun _ ↦ (1 : ℝ)) p.2 := by
      have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
        measurableSet_le measurable_snd measurable_fst
      have hEq : (fun p : ℝ × ℝ ↦ (Set.Iic p.1).indicator (fun _ ↦ (1 : ℝ)) p.2) =
          {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ⟨z, y⟩; by_cases h : y ≤ z <;> simp [h]
      rw [hEq]
      exact measurable_const.indicator hset
    have hsub : Measurable fun p : ℝ × ℝ ↦
        cdf G p.1 - (Set.Iic p.1).indicator (fun _ ↦ (1 : ℝ)) p.2 := hcdf.sub hind
    simpa only [B, brierThresholdScore_def] using hsub.pow_const 2
  have hB_int : Integrable B (volume.prod G) := by
    rw [integrable_prod_iff' hB_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun y ↦ integrable_brierThresholdScore_volume hG.2 y, ?_⟩
    refine (integrable_crps hG hG).congr (ae_of_all _ fun y ↦ ?_)
    rw [crps_eq_integral_brierThresholdScore]
    exact integral_congr_ae (ae_of_all _ fun z ↦
      (Real.norm_of_nonneg (brierThresholdScore_nonneg z G y)).symm)
  calc
    scoreEntropy Statistics.crps G = ∫ y, ∫ z, B (z, y) ∂volume ∂G := by
      rw [scoreEntropy_def, expectedScore_def]
      exact integral_congr_ae (ae_of_all _ fun y ↦ crps_eq_integral_brierThresholdScore G y)
    _ = ∫ z, ∫ y, B (z, y) ∂G ∂volume := (integral_integral_swap hB_int).symm
    _ = ∫ z, cdf G z * (1 - cdf G z) :=
      integral_congr_ae (ae_of_all _ fun z ↦ scoreEntropy_brierThresholdScore z G)

/-- The score divergence of the CRPS for $F, G \in \mathcal{P}_1(\mathbb{R})$ is the integrated
squared CDF distance $d_{\mathrm{CRPS}}(F, G) = \int_{\mathbb{R}} (F(z) - G(z))^2\,\mathrm{d}z$. -/
theorem scoreDivergence_crps {F G : Measure ℝ}
    (hF : F ∈ probMomentClass 1 ℝ) (hG : G ∈ probMomentClass 1 ℝ) :
    scoreDivergence Statistics.crps F G = ∫ z, (cdf F z - cdf G z) ^ 2 := by
  have : IsProbabilityMeasure F := hF.1; have : IsProbabilityMeasure G := hG.1
  rw [scoreDivergence_def, scoreEntropy_def, expectedScore_def, expectedScore_def,
    ← integral_sub (integrable_crps hF hG) (integrable_crps hG hG),
    Statistics.integral_crps_sub_self_eq_integral_sq_cdf_sub
      (memLp_one_iff_integrable.mp hF.2) (memLp_one_iff_integrable.mp hG.2)]

/-- Expected CRPS written as the sum of the CRPS entropy and the integrated squared CDF distance:
$\mathbb{E}_G[\mathrm{CRPS}(F, Y)] = e_{\mathrm{CRPS}}(G) +
\int_{\mathbb{R}} (F(z) - G(z))^2\,\mathrm{d}z$. -/
theorem expectedScore_crps_eq_scoreEntropy_add {F G : Measure ℝ}
    (hF : F ∈ probMomentClass 1 ℝ) (hG : G ∈ probMomentClass 1 ℝ) :
    expectedScore Statistics.crps F G =
      scoreEntropy Statistics.crps G + ∫ z, (cdf F z - cdf G z) ^ 2 := by
  rw [← scoreDivergence_crps hF hG, scoreDivergence_def, add_sub_cancel]

/-- **Expected CRPS Decomposition**: For $F, G \in \mathcal{P}_1(\mathbb{R})$,
$\mathbb{E}_G[\mathrm{CRPS}(F, Y)] = \int_{\mathbb{R}} (F(z) - G(z))^2\,\mathrm{d}z +
\int_{\mathbb{R}} G(z)(1 - G(z))\,\mathrm{d}z$. -/
theorem expectedScore_crps {F G : Measure ℝ}
    (hF : F ∈ probMomentClass 1 ℝ) (hG : G ∈ probMomentClass 1 ℝ) :
    expectedScore Statistics.crps F G =
      (∫ z, (cdf F z - cdf G z) ^ 2) + ∫ z, cdf G z * (1 - cdf G z) := by
  rw [expectedScore_crps_eq_scoreEntropy_add hF hG, scoreEntropy_crps hG, add_comm]

/-- **Propriety of CRPS**: The Continuous Ranked Probability Score `Statistics.crps` is a proper
scoring rule relative to $\mathcal{P}_1(\mathbb{R})$. -/
theorem isProperScoringRule_crps :
    IsProperScoringRule Statistics.crps (probMomentClass 1 ℝ) := by
  refine ⟨fun F hF G hG ↦ integrable_crps hF hG, fun F hF G hG ↦ ?_⟩
  have : IsProbabilityMeasure F := hF.1; have : IsProbabilityMeasure G := hG.1
  exact Statistics.integral_crps_self_le
    (memLp_one_iff_integrable.mp hF.2) (memLp_one_iff_integrable.mp hG.2)

/-- **Strict Propriety of CRPS**: The Continuous Ranked Probability Score `Statistics.crps` is a
strictly proper scoring rule relative to $\mathcal{P}_1(\mathbb{R})$. -/
theorem isStrictlyProperScoringRule_crps :
    IsStrictlyProperScoringRule Statistics.crps (probMomentClass 1 ℝ) := by
  refine ⟨isProperScoringRule_crps, fun F hF G hG ↦ ?_⟩
  have : IsProbabilityMeasure F := hF.1; have : IsProbabilityMeasure G := hG.1
  rw [expectedScore_def, expectedScore_def, eq_comm]
  exact Statistics.integral_crps_strict_proper
    (memLp_one_iff_integrable.mp hF.2) (memLp_one_iff_integrable.mp hG.2)

end ContinuousRankedProbabilityScore

/-!
### Section 2.2 (Eq. (7)) & Appendix A.6: Univariate Dawid-Sebastiani Score (DSS)
-/

section UnivariateDawidSebastianiScore

/-- The subclass of probability measures in $\mathcal{P}_2(\mathbb{R})$ with strictly positive
variance $\sigma_F^2 > 0$. -/
@[expose] def posVarMomentClass2 : Set (Measure ℝ) := {F ∈ probMomentClass 2 ℝ | 0 < variance id F}

/-- Unfolding lemma for `posVarMomentClass2`. -/
theorem posVarMomentClass2_def :
    posVarMomentClass2 = {F ∈ probMomentClass 2 ℝ | 0 < variance id F} := rfl

/-- Membership characterization for `posVarMomentClass2`. -/
@[grind =]
theorem mem_posVarMomentClass2_iff (F : Measure ℝ) :
    F ∈ posVarMomentClass2 ↔ F ∈ probMomentClass 2 ℝ ∧ 0 < variance id F := Iff.rfl

/-- `posVarMomentClass2` is a subset of `probMomentClass 2 ℝ`. -/
theorem posVarMomentClass2_subset_probMomentClass :
    posVarMomentClass2 ⊆ probMomentClass 2 ℝ := fun _ hF ↦ hF.1

/-- Every non-degenerate Gaussian measure `gaussianReal μ v` with `0 < v` belongs to
`posVarMomentClass2`. -/
theorem gaussianReal_mem_posVarMomentClass2 (μ : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    gaussianReal μ v ∈ posVarMomentClass2 := by
  refine ⟨gaussianReal_mem_probMomentClass ENNReal.ofNat_ne_top μ v, ?_⟩
  rw [variance_id_gaussianReal]; exact NNReal.coe_pos.mpr hv

/-- For `F ∈ posVarMomentClass2`, the standard deviation `stdDev1D F` is strictly positive. -/
theorem stdDev1D_pos_of_mem_posVarMomentClass2 {F : Measure ℝ} (hF : F ∈ posVarMomentClass2) :
    0 < stdDev1D F := Real.sqrt_pos.mpr hF.2

/-- The univariate Dawid-Sebastiani score
$\mathrm{DSS}(F, y) = 2\log(\sigma_F) + \frac{(\mu_F - y)^2}{\sigma_F^2}$. -/
noncomputable def univariateDSS (F : Measure ℝ) (y : ℝ) : ℝ :=
  2 * Real.log (stdDev1D F) + (mean1D F - y) ^ 2 / variance id F

/-- Unfolding lemma for `univariateDSS`. -/
theorem univariateDSS_def (F : Measure ℝ) (y : ℝ) :
    univariateDSS F y = 2 * Real.log (stdDev1D F) + (mean1D F - y) ^ 2 / variance id F := by rfl

/-- Pointwise evaluation of `univariateDSS`. -/
@[grind =]
theorem univariateDSS_apply (F : Measure ℝ) (y : ℝ) :
    univariateDSS F y = 2 * Real.log (stdDev1D F) + (mean1D F - y) ^ 2 / variance id F := by rfl

/-- Expression of `univariateDSS` in terms of `univariateSE`. -/
theorem univariateDSS_eq_add_univariateSE_div (F : Measure ℝ) (y : ℝ) :
    univariateDSS F y = 2 * Real.log (stdDev1D F) + univariateSE F y / variance id F := by rfl

/-- For any forecast `F ∈ posVarMomentClass2` and any probability measure `G` with finite second
moment, `univariateDSS F` is `G`-integrable. -/
theorem integrable_univariateDSS {F : Measure ℝ} (_hF : F ∈ posVarMomentClass2) {G : Measure ℝ}
    [IsProbabilityMeasure G] (hG : MemLp id 2 G) :
    Integrable (univariateDSS F) G :=
  (integrable_const _).add ((integrable_univariateSE F hG).div_const _)

/-- Closed-form expected univariate Dawid-Sebastiani score:
$\mathbb{E}_G[\mathrm{DSS}(F, Y)] = \frac{(\mu_F - \mu_G)^2}{\sigma_F^2} +
\frac{\sigma_G^2}{\sigma_F^2} + 2\log\sigma_F$ for any forecast `F ∈ posVarMomentClass2` and any
probability measure `G` with finite second moment. -/
theorem expectedScore_univariateDSS {F : Measure ℝ} (_hF : F ∈ posVarMomentClass2) {G : Measure ℝ}
    [IsProbabilityMeasure G] (hG : MemLp id 2 G) :
    expectedScore univariateDSS F G =
      (mean1D F - mean1D G) ^ 2 / variance id F + variance id G / variance id F +
        2 * Real.log (stdDev1D F) := by
  rw [expectedScore_def]; simp_rw [univariateDSS_eq_add_univariateSE_div]
  rw [integral_add (integrable_const _) ((integrable_univariateSE F hG).div_const _),
    integral_const, probReal_univ, one_smul, integral_div,
    ← expectedScore_def, expectedScore_univariateSE F hG]
  ring

/-- The entropy of the univariate Dawid-Sebastiani score for `G ∈ posVarMomentClass2` is
$e_{\mathrm{DSS}}(G) = 1 + 2\log\sigma_G$. -/
theorem scoreEntropy_univariateDSS {G : Measure ℝ} (hG : G ∈ posVarMomentClass2) :
    scoreEntropy univariateDSS G = 1 + 2 * Real.log (stdDev1D G) := by
  have : IsProbabilityMeasure G := hG.1.1
  rw [scoreEntropy_def, expectedScore_univariateDSS hG hG.1.2, sub_self, zero_pow two_ne_zero,
    zero_div, zero_add, div_self hG.2.ne']

/-- For any measure `F` on `ℝ`, $2\log\sigma_F = \log(\sigma_F^2)$. -/
theorem two_mul_log_stdDev1D (F : Measure ℝ) :
    2 * Real.log (stdDev1D F) = Real.log (variance id F) := by
  rw [← sq_stdDev1D F, Real.log_pow, Nat.cast_ofNat]

/-- Score divergence of `univariateDSS` for `F, G ∈ posVarMomentClass2`:
$d_{\mathrm{DSS}}(F, G) = \frac{(\mu_F - \mu_G)^2}{\sigma_F^2} +
\bigl(\frac{\sigma_G^2}{\sigma_F^2} - 1 - \log\frac{\sigma_G^2}{\sigma_F^2}\bigr)$. -/
theorem scoreDivergence_univariateDSS {F G : Measure ℝ}
    (hF : F ∈ posVarMomentClass2) (hG : G ∈ posVarMomentClass2) :
    scoreDivergence univariateDSS F G =
      (mean1D F - mean1D G) ^ 2 / variance id F +
        (variance id G / variance id F - 1 - Real.log (variance id G / variance id F)) := by
  have : IsProbabilityMeasure G := hG.1.1
  rw [scoreDivergence_def, expectedScore_univariateDSS hF hG.1.2, scoreEntropy_univariateDSS hG,
    two_mul_log_stdDev1D F, two_mul_log_stdDev1D G, Real.log_div hG.2.ne' hF.2.ne']
  ring

/-- **Propriety of the Univariate Dawid-Sebastiani Score**: `univariateDSS` is a proper scoring rule
relative to `posVarMomentClass2`. -/
theorem isProperScoringRule_univariateDSS :
    IsProperScoringRule univariateDSS posVarMomentClass2 := by
  refine ⟨fun F hF G hG ↦ ?_, fun F hF G hG ↦ ?_⟩
  · have : IsProbabilityMeasure G := hG.1.1; exact integrable_univariateDSS hF hG.1.2
  · rw [← sub_nonneg, ← scoreEntropy_def, ← scoreDivergence_def,
      scoreDivergence_univariateDSS hF hG]
    exact add_nonneg (div_nonneg (sq_nonneg _) hF.2.le)
      (by linarith [Real.log_le_sub_one_of_pos (div_pos hG.2 hF.2)])

/-- Under `F, G ∈ posVarMomentClass2`, the expected Dawid-Sebastiani score attains the entropy of
`G` if and only if `F` and `G` have the same mean and the same variance. -/
theorem expectedScore_univariateDSS_eq_self_iff {F G : Measure ℝ}
    (hF : F ∈ posVarMomentClass2) (hG : G ∈ posVarMomentClass2) :
    expectedScore univariateDSS G G = expectedScore univariateDSS F G ↔
      mean1D F = mean1D G ∧ variance id F = variance id G := by
  rw [eq_comm, ← sub_eq_zero, ← scoreEntropy_def, ← scoreDivergence_def,
    scoreDivergence_univariateDSS hF hG]
  have h1 : 0 ≤ (mean1D F - mean1D G) ^ 2 / variance id F := div_nonneg (sq_nonneg _) hF.2.le
  have h2 : 0 ≤ variance id G / variance id F - 1 - Real.log (variance id G / variance id F) := by
    linarith [Real.log_le_sub_one_of_pos (div_pos hG.2 hF.2)]
  constructor
  · intro hsum
    have hmean_zero : (mean1D F - mean1D G) ^ 2 / variance id F = 0 := by linarith
    have hvar_zero :
        variance id G / variance id F - 1 - Real.log (variance id G / variance id F) = 0 := by
      linarith
    have hmean : mean1D F = mean1D G :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hmean_zero).resolve_right hF.2.ne'))
    have hvar : variance id F = variance id G := by
      by_contra hne
      have hratio_ne : variance id G / variance id F ≠ 1 :=
        fun h ↦ hne ((div_eq_one_iff_eq hF.2.ne').mp h).symm
      linarith [Real.log_lt_sub_one_of_pos (div_pos hG.2 hF.2) hratio_ne]
    exact ⟨hmean, hvar⟩
  · rintro ⟨hmean, hvar⟩; simp [hmean, hvar, div_self hG.2.ne']

end UnivariateDawidSebastianiScore

/-!
### Section 2.2 (Eq. (8)) & Appendix A.7: Error-Spread Score (ESS)
-/

section ErrorSpreadScore

/-- The standardized skewness $\gamma_F = \frac{\int (x - \mu_F)^3\,F(\mathrm{d}x)}{\sigma_F^3}$ of
a measure `F` on `ℝ`, using `ProbabilityTheory.centralMoment id 3`. -/
noncomputable def skewness1D (F : Measure ℝ) : ℝ := centralMoment id 3 F / (stdDev1D F) ^ 3

/-- Unfolding lemma for `skewness1D`. -/
theorem skewness1D_def (F : Measure ℝ) :
    skewness1D F = centralMoment id 3 F / (stdDev1D F) ^ 3 := by rfl

/-- The standardized kurtosis $\beta_F = \frac{\int (x - \mu_F)^4\,F(\mathrm{d}x)}{\sigma_F^4}$ of a
measure `F` on `ℝ`, using `ProbabilityTheory.centralMoment id 4`. -/
noncomputable def kurtosis1D (F : Measure ℝ) : ℝ := centralMoment id 4 F / (variance id F) ^ 2

/-- Unfolding lemma for `kurtosis1D`. -/
theorem kurtosis1D_def (F : Measure ℝ) :
    kurtosis1D F = centralMoment id 4 F / (variance id F) ^ 2 := by rfl

/-- The standardized kurtosis `kurtosis1D F` is always nonnegative. -/
theorem kurtosis1D_nonneg (F : Measure ℝ) : 0 ≤ kurtosis1D F := by
  refine div_nonneg (integral_nonneg fun x ↦ ?_) (sq_nonneg _)
  change 0 ≤ (x - ∫ y, y ∂F) ^ 4
  rw [show (x - ∫ y, y ∂F) ^ 4 = ((x - ∫ y, y ∂F) ^ 2) ^ 2 by ring]
  exact sq_nonneg _

/-- The subclass of probability measures in $\mathcal{P}_4(\mathbb{R})$ with strictly positive
variance $\sigma_F^2 > 0$. -/
@[expose] def posVarMomentClass4 : Set (Measure ℝ) := {F ∈ probMomentClass 4 ℝ | 0 < variance id F}

/-- Unfolding lemma for `posVarMomentClass4`. -/
theorem posVarMomentClass4_def :
    posVarMomentClass4 = {F ∈ probMomentClass 4 ℝ | 0 < variance id F} := rfl

/-- Membership characterization for `posVarMomentClass4`. -/
@[grind =]
theorem mem_posVarMomentClass4_iff (F : Measure ℝ) :
    F ∈ posVarMomentClass4 ↔ F ∈ probMomentClass 4 ℝ ∧ 0 < variance id F := Iff.rfl

/-- `posVarMomentClass4` is contained in `posVarMomentClass2`. -/
theorem posVarMomentClass4_subset_posVarMomentClass2 :
    posVarMomentClass4 ⊆ posVarMomentClass2 :=
  fun _ hF ↦ ⟨probMomentClass_anti ℝ (by norm_num : (2 : ℝ≥0∞) ≤ 4) hF.1, hF.2⟩

/-- Every non-degenerate Gaussian measure `gaussianReal μ v` with `0 < v` belongs to
`posVarMomentClass4`. -/
theorem gaussianReal_mem_posVarMomentClass4 (μ : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    gaussianReal μ v ∈ posVarMomentClass4 := by
  refine ⟨gaussianReal_mem_probMomentClass ENNReal.ofNat_ne_top μ v, ?_⟩
  rw [variance_id_gaussianReal]; exact NNReal.coe_pos.mpr hv

/-- The Christensen-Moroz-Palmer error-spread score
$\mathrm{ESS}(F, y) = (\sigma_F^2 - (\mu_F - y)^2 - (\mu_F - y)\sigma_F\gamma_F)^2$. -/
noncomputable def errorSpreadScore (F : Measure ℝ) (y : ℝ) : ℝ :=
  (variance id F - (mean1D F - y) ^ 2 - (mean1D F - y) * stdDev1D F * skewness1D F) ^ 2

/-- Unfolding lemma for `errorSpreadScore`. -/
theorem errorSpreadScore_def (F : Measure ℝ) (y : ℝ) :
    errorSpreadScore F y =
      (variance id F - (mean1D F - y) ^ 2 - (mean1D F - y) * stdDev1D F * skewness1D F) ^ 2 := by
  rfl

/-- Pointwise evaluation of `errorSpreadScore`. -/
@[grind =]
theorem errorSpreadScore_apply (F : Measure ℝ) (y : ℝ) :
    errorSpreadScore F y =
      (variance id F - (mean1D F - y) ^ 2 - (mean1D F - y) * stdDev1D F * skewness1D F) ^ 2 := by
  rfl

/-- The error-spread score is everywhere nonnegative. -/
theorem errorSpreadScore_nonneg (F : Measure ℝ) (y : ℝ) : 0 ≤ errorSpreadScore F y := sq_nonneg _

/-- If `f : ℝ → ℝ` belongs to `L^k(G)` for a nonzero natural number `k`, then `y ↦ f y ^ k` is
`G`-integrable. -/
private theorem integrable_pow_of_memLp {G : Measure ℝ} {f : ℝ → ℝ} {k : ℕ} (hk : k ≠ 0)
    (hf : MemLp f k G) : Integrable (fun y ↦ f y ^ k) G := by
  have hnorm := hf.integrable_norm_rpow (Nat.cast_ne_zero.mpr hk) (ENNReal.natCast_ne_top k)
  refine hnorm.mono' (hf.aestronglyMeasurable.pow k) (ae_of_all _ fun y ↦ ?_)
  rw [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]

/-- Pointwise polynomial expansion of `errorSpreadScore F y` in powers of $y - \mu_G$. -/
private theorem errorSpreadScore_eq_centered_poly (F G : Measure ℝ) (y : ℝ) :
    let d := mean1D G - mean1D F; let sF := stdDev1D F * skewness1D F
    let A := variance id F - d ^ 2 + sF * d; let B := sF - 2 * d
    errorSpreadScore F y =
      A ^ 2 + 2 * A * B * (y - mean1D G) + (B ^ 2 - 2 * A) * (y - mean1D G) ^ 2 -
        2 * B * (y - mean1D G) ^ 3 + (y - mean1D G) ^ 4 := by
  intro d sF A B; unfold errorSpreadScore; dsimp [A, B, sF, d]; ring

/-- For any forecast `F ∈ posVarMomentClass4` and any probability measure `G` with finite fourth
moment, `errorSpreadScore F` is `G`-integrable. -/
theorem integrable_errorSpreadScore {F : Measure ℝ} (_hF : F ∈ posVarMomentClass4) {G : Measure ℝ}
    [IsProbabilityMeasure G] (hG : MemLp id 4 G) :
    Integrable (errorSpreadScore F) G := by
  have hsub4 : MemLp (fun y : ℝ ↦ y - mean1D G) 4 G := hG.sub (memLp_const (mean1D G))
  have h1 : Integrable (fun y : ℝ ↦ y - mean1D G) G :=
    hsub4.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 4)
  have h2 : Integrable (fun y : ℝ ↦ (y - mean1D G) ^ 2) G :=
    integrable_pow_of_memLp two_ne_zero
      (by simpa using hsub4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))
  have h3 : Integrable (fun y : ℝ ↦ (y - mean1D G) ^ 3) G :=
    integrable_pow_of_memLp (by decide : (3 : ℕ) ≠ 0)
      (by simpa using hsub4.mono_exponent (by norm_num : (3 : ℝ≥0∞) ≤ 4))
  have h4 : Integrable (fun y : ℝ ↦ (y - mean1D G) ^ 4) G :=
    integrable_pow_of_memLp (by decide : (4 : ℕ) ≠ 0) (by simpa using hsub4)
  rw [funext (errorSpreadScore_eq_centered_poly F G)]
  exact ((((integrable_const _).add (h1.const_mul _)).add (h2.const_mul _)).sub
    (h3.const_mul _)).add h4

/-- **Expected Error-Spread Score Identity**: For any forecast `F ∈ posVarMomentClass4` and any
true distribution `G ∈ posVarMomentClass4`,
$\mathbb{E}_G[\mathrm{ESS}(F, Y)] =
\bigl((\sigma_G^2 - \sigma_F^2) + (\mu_G - \mu_F)^2 - \sigma_F\gamma_F(\mu_G - \mu_F)\bigr)^2 +
\sigma_G^2\bigl(2(\mu_G - \mu_F) + (\sigma_G\gamma_G - \sigma_F\gamma_F)\bigr)^2 +
\sigma_G^4(\beta_G - \gamma_G^2 - 1)$. -/
theorem expectedScore_errorSpreadScore {F : Measure ℝ} (_hF : F ∈ posVarMomentClass4)
    {G : Measure ℝ} (hG : G ∈ posVarMomentClass4) :
    expectedScore errorSpreadScore F G =
      ((variance id G - variance id F) + (mean1D G - mean1D F) ^ 2 -
        stdDev1D F * skewness1D F * (mean1D G - mean1D F)) ^ 2 +
      variance id G * (2 * (mean1D G - mean1D F) +
        (stdDev1D G * skewness1D G - stdDev1D F * skewness1D F)) ^ 2 +
      (variance id G) ^ 2 * (kurtosis1D G - (skewness1D G) ^ 2 - 1) := by
  have : IsProbabilityMeasure G := hG.1.1
  have hsub4 : MemLp (fun y : ℝ ↦ y - mean1D G) 4 G := hG.1.2.sub (memLp_const (mean1D G))
  have h1 : Integrable (fun y : ℝ ↦ y - mean1D G) G :=
    hsub4.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 4)
  have h2 : Integrable (fun y : ℝ ↦ (y - mean1D G) ^ 2) G :=
    integrable_pow_of_memLp two_ne_zero
      (by simpa using hsub4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))
  have h3 : Integrable (fun y : ℝ ↦ (y - mean1D G) ^ 3) G :=
    integrable_pow_of_memLp (by decide : (3 : ℕ) ≠ 0)
      (by simpa using hsub4.mono_exponent (by norm_num : (3 : ℝ≥0∞) ≤ 4))
  have h4 : Integrable (fun y : ℝ ↦ (y - mean1D G) ^ 4) G :=
    integrable_pow_of_memLp (by decide : (4 : ℕ) ≠ 0) (by simpa using hsub4)
  have hint1 : (∫ y : ℝ, (y - mean1D G) ∂G) = 0 := by
    have hG1 : Integrable (fun y : ℝ ↦ y) G := hG.1.2.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 4)
    rw [integral_sub hG1 (integrable_const _), integral_const, probReal_univ, one_smul]
    exact sub_self (mean1D G)
  have hvar_int : (∫ y : ℝ, (y - mean1D G) ^ 2 ∂G) = variance id G := by
    rw [variance_eq_integral measurable_id.aemeasurable]; rfl
  have hm3_int : (∫ y : ℝ, (y - mean1D G) ^ 3 ∂G) = centralMoment id 3 G := rfl
  have hm4_int : (∫ y : ℝ, (y - mean1D G) ^ 4 ∂G) = centralMoment id 4 G := rfl
  let d := mean1D G - mean1D F; let sF := stdDev1D F * skewness1D F
  let A := variance id F - d ^ 2 + sF * d; let B := sF - 2 * d
  have hpoly : expectedScore errorSpreadScore F G =
      A ^ 2 + (B ^ 2 - 2 * A) * variance id G - 2 * B * centralMoment id 3 G +
        centralMoment id 4 G := by
    have hp0 : Integrable (fun _ : ℝ ↦ A ^ 2) G := integrable_const _
    have hp1 : Integrable (fun y : ℝ ↦ A ^ 2 + 2 * A * B * (y - mean1D G)) G :=
      hp0.add (h1.const_mul _)
    have hp2 : Integrable (fun y : ℝ ↦
        A ^ 2 + 2 * A * B * (y - mean1D G) + (B ^ 2 - 2 * A) * (y - mean1D G) ^ 2) G :=
      hp1.add (h2.const_mul _)
    have hp3 : Integrable (fun y : ℝ ↦
        A ^ 2 + 2 * A * B * (y - mean1D G) + (B ^ 2 - 2 * A) * (y - mean1D G) ^ 2 -
          2 * B * (y - mean1D G) ^ 3) G := hp2.sub (h3.const_mul _)
    have hfun : errorSpreadScore F = fun y : ℝ ↦
        (A ^ 2 + 2 * A * B * (y - mean1D G) + (B ^ 2 - 2 * A) * (y - mean1D G) ^ 2 -
          2 * B * (y - mean1D G) ^ 3) + (y - mean1D G) ^ 4 :=
      funext (errorSpreadScore_eq_centered_poly F G)
    rw [expectedScore_def, hfun, integral_add hp3 h4, integral_sub hp2 (h3.const_mul _),
      integral_add hp1 (h2.const_mul _), integral_add hp0 (h1.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      integral_const_mul, hint1, hvar_int, hm3_int, hm4_int]
    ring
  have hvar_ne : variance id G ≠ 0 := hG.2.ne'
  have hstd_ne : stdDev1D G ≠ 0 := (Real.sqrt_pos.mpr hG.2).ne'
  have hsq_std : stdDev1D G ^ 2 = variance id G := sq_stdDev1D G
  have hm3 : centralMoment id 3 G = variance id G * (stdDev1D G * skewness1D G) := by
    unfold skewness1D
    calc
      centralMoment id 3 G = (stdDev1D G ^ 2 * stdDev1D G) *
          (centralMoment id 3 G / stdDev1D G ^ 3) := by
        have hpow3 : stdDev1D G ^ 2 * stdDev1D G = stdDev1D G ^ 3 := by ring
        rw [hpow3, mul_div_cancel₀ _ (pow_ne_zero 3 hstd_ne)]
      _ = variance id G * (stdDev1D G * (centralMoment id 3 G / stdDev1D G ^ 3)) := by
        rw [hsq_std, mul_assoc]
  have hm4 : centralMoment id 4 G = (variance id G) ^ 2 * kurtosis1D G := by
    unfold kurtosis1D; exact (mul_div_cancel₀ _ (pow_ne_zero 2 hvar_ne)).symm
  rw [hpoly, hm3, hm4, ← hsq_std]; dsimp [A, B, sF, d]; ring

/-- The entropy of the error-spread score for `G ∈ posVarMomentClass4` is
$e_{\mathrm{ESS}}(G) = \sigma_G^4(\beta_G - \gamma_G^2 - 1)$. -/
theorem scoreEntropy_errorSpreadScore {G : Measure ℝ} (hG : G ∈ posVarMomentClass4) :
    scoreEntropy errorSpreadScore G =
      (variance id G) ^ 2 * (kurtosis1D G - (skewness1D G) ^ 2 - 1) := by
  rw [scoreEntropy_def, expectedScore_errorSpreadScore hG hG]; ring

/-- The score divergence of the error-spread score for any forecast `F ∈ posVarMomentClass4` and
any true distribution `G ∈ posVarMomentClass4` is
$d_{\mathrm{ESS}}(F, G) =
\bigl((\sigma_G^2 - \sigma_F^2) + (\mu_G - \mu_F)^2 - \sigma_F\gamma_F(\mu_G - \mu_F)\bigr)^2 +
\sigma_G^2\bigl(2(\mu_G - \mu_F) + (\sigma_G\gamma_G - \sigma_F\gamma_F)\bigr)^2$. -/
theorem scoreDivergence_errorSpreadScore {F : Measure ℝ} (hF : F ∈ posVarMomentClass4)
    {G : Measure ℝ} (hG : G ∈ posVarMomentClass4) :
    scoreDivergence errorSpreadScore F G =
      ((variance id G - variance id F) + (mean1D G - mean1D F) ^ 2 -
        stdDev1D F * skewness1D F * (mean1D G - mean1D F)) ^ 2 +
      variance id G * (2 * (mean1D G - mean1D F) +
        (stdDev1D G * skewness1D G - stdDev1D F * skewness1D F)) ^ 2 := by
  rw [scoreDivergence_def, expectedScore_errorSpreadScore hF hG, scoreEntropy_errorSpreadScore hG,
    add_sub_cancel_right]

/-- **Propriety of the Error-Spread Score**: The error-spread score `errorSpreadScore` is a proper
scoring rule relative to `posVarMomentClass4`. -/
theorem isProperScoringRule_errorSpreadScore :
    IsProperScoringRule errorSpreadScore posVarMomentClass4 := by
  refine ⟨fun F hF G hG ↦ ?_, fun F hF G hG ↦ ?_⟩
  · have : IsProbabilityMeasure G := hG.1.1; exact integrable_errorSpreadScore hF hG.1.2
  · rw [← sub_nonneg, ← scoreEntropy_def, ← scoreDivergence_def,
      scoreDivergence_errorSpreadScore hF hG]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hG.2.le (sq_nonneg _))

end ErrorSpreadScore

end Papers.arxiv_2407_00650
