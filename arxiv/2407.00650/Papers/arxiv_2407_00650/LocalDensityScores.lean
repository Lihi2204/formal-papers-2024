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

public import Papers.arxiv_2407_00650.Framework
public import PaperLib.InformationTheory.Entropy.Euclidean
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Local Density-Based Scoring Rules: Logarithmic and Hyvärinen Scores

This module formalizes the local density-based scoring rules (the logarithmic/ignorance score and
the univariate and multivariate Hyvärinen gradient scores), their expected score decompositions via
Kullback–Leibler and Fisher divergences (bridging `InformationTheory.shannonDiffEntropy`,
`InformationTheory.relDiffEntropy`, and `InformationTheory.klDiv`), their propriety and
scale-invariance properties (including multivariate integration by parts and propriety), and the
counterexamples to the printed Appendix A.8, B.5, and B.6 expectation formulas from Pic, Dombry,
Naveau, and Taillardat, *Proper Scoring Rules for Multivariate Probabilistic Forecasts based on
Aggregation and Transformation* (`arXiv:2407.00650v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_00650.logDensityScore`, `Papers.arxiv_2407_00650.densityExpectedScore`,
  `Papers.arxiv_2407_00650.integral_withDensity_eq_densityExpectedScore`,
  `Papers.arxiv_2407_00650.klDivDensity`, `Papers.arxiv_2407_00650.shannonDiffEntropy`,
  `Papers.arxiv_2407_00650.shannonDiffEntropy_volume_eq`,
  `Papers.arxiv_2407_00650.relDiffEntropy_eq_neg_shannonDiffEntropy_rnDeriv`,
  `Papers.arxiv_2407_00650.klDivDensity_rnDeriv_eq_toReal_klDiv`,
  `Papers.arxiv_2407_00650.literalPaperEntropy`,
  `Papers.arxiv_2407_00650.densityExpectedScore_logDensityScore`,
  `Papers.arxiv_2407_00650.klDivDensity_nonneg`,
  `Papers.arxiv_2407_00650.klDivDensity_eq_zero_iff`,
  `Papers.arxiv_2407_00650.densityExpectedScore_logDensityScore_self_le`,
  `Papers.arxiv_2407_00650.densityExpectedScore_logDensityScore_eq_self_iff`, and
  `Papers.arxiv_2407_00650.exists_logDensityScore_literal_appendix_counterexample`.
* `Papers.arxiv_2407_00650.hyvarinenScore1D`,
  `Papers.arxiv_2407_00650.hyvarinenScore1D_const_mul`,
  `Papers.arxiv_2407_00650.expected_hyvarinenScore1D_eq`,
  `Papers.arxiv_2407_00650.densityExpectedScore_hyvarinenScore1D_self_le`,
  `Papers.arxiv_2407_00650.coordPartialDeriv`, `Papers.arxiv_2407_00650.gradVec`,
  `Papers.arxiv_2407_00650.laplacian`, `Papers.arxiv_2407_00650.hyvarinenScore`,
  `Papers.arxiv_2407_00650.hyvarinenScore_const_mul`,
  `Papers.arxiv_2407_00650.expectedHyvarinenScoreRepaired`,
  `Papers.arxiv_2407_00650.literalAppendixB6HyvarinenRHS`,
  `Papers.arxiv_2407_00650.densityExpectedScore_hyvarinenScore_eq_repaired`,
  `Papers.arxiv_2407_00650.expected_hyvarinenScore_eq`,
  `Papers.arxiv_2407_00650.densityExpectedScore_hyvarinenScore_self_le`,
  `Papers.arxiv_2407_00650.expectedHyvarinenScoreRepaired_eq_sub`, and
  `Papers.arxiv_2407_00650.exists_hyvarinenScore_literal_appendixB6_counterexample`.

## Source correspondence

* Section 2.2, Eq. (11) (`\label{eq:log_score}`, lines 180–188), Section 2.3 (lines 236–240),
  Appendix A.8 (lines 891–901), and Appendix B.5 (lines 1000–1011): `logDensityScore`,
  `densityExpectedScore`, `klDivDensity`, `shannonDiffEntropy`, `shannonDiffEntropy_volume_eq`,
  `relDiffEntropy_eq_neg_shannonDiffEntropy_rnDeriv`, `klDivDensity_rnDeriv_eq_toReal_klDiv`,
  `literalPaperEntropy`, `densityExpectedScore_logDensityScore`,
  `densityExpectedScore_logDensityScore_self`, `klDivDensity_nonneg`,
  `klDivDensity_eq_zero_iff`, `densityExpectedScore_logDensityScore_self_le`,
  `densityExpectedScore_logDensityScore_eq_self_iff`,
  `exists_logDensityScore_literal_appendix_counterexample`.
* Section 2.2 (lines 189–193), Section 2.3 (lines 242–247), Appendix A.9 (lines 903–929), and
  Appendix B.6 (lines 1016–1022): `hyvarinenScore1D`, `hyvarinenScore1D_const_mul`,
  `hasDerivAt_hyvarinenBoundary1D`, `expected_hyvarinenScore1D_eq`,
  `densityExpectedScore_hyvarinenScore1D_self_le`, `coordPartialDeriv`, `gradVec`, `laplacian`,
  `hyvarinenScore`, `hyvarinenScore_const_mul`, `expectedHyvarinenScoreRepaired`,
  `literalAppendixB6HyvarinenRHS`, `densityExpectedScore_hyvarinenScore_eq_repaired`,
  `expected_hyvarinenScore_eq`, `densityExpectedScore_hyvarinenScore_self_le`,
  `expectedHyvarinenScoreRepaired_eq_sub`,
  `exists_hyvarinenScore_literal_appendixB6_counterexample`.

## Formalization Notes

* Appendices A.8 (lines 895–900) and B.5 (lines 1004–1010) write
  $\mathbb{E}_G[\mathrm{LogS}(F, Y)] = D_{\mathrm{KL}}(G \parallel F) + \mathrm{H}(F)$ with
  $\mathrm{H}(F) = \int f(y) \log f(y)\,\mathrm{d}y$. The second term has both the opposite sign
  and the forecast argument $F$ in place of $G$: the exact identity is
  $\mathbb{E}_G[\mathrm{LogS}(F, Y)] = D_{\mathrm{KL}}(G \parallel F) + \mathrm{H}(G)$ with
  $\mathrm{H}(G) = -\int g(y) \log g(y)\,\mathrm{d}y$ (`densityExpectedScore_logDensityScore`,
  counterexample `exists_logDensityScore_literal_appendix_counterexample`).
* Appendix B.6 (line 1020) writes
  $\mathbb{E}[\mathrm{HS}(F, Y)] = \int_{\mathbb{R}^d} g(y) \langle \nabla \log f(y) -
  2 \nabla \log g(y), \nabla \log f(y) \rangle g(y)\,\mathrm{d}y$ with a duplicated factor of
  $g(y)$. The true expectation carries a single factor of $g(y)$
  (`densityExpectedScore_hyvarinenScore_eq_repaired`, counterexample
  `exists_hyvarinenScore_literal_appendixB6_counterexample`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set TauCeti.Probability
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2407_00650

/-! ### Sections 2.2, 2.3 & Appendices A.8–A.11, B.5–B.8: Density-Based Scoring Rules -/

section DensityBasedScoringRules

/-- The logarithmic (or ignorance) density scoring rule $\mathrm{LogS}(f, y) = -\log f(y)$. -/
noncomputable def logDensityScore {E : Type*} (f : E → ℝ) (y : E) : ℝ := -Real.log (f y)

/-- Unfolding lemma for `logDensityScore`. -/
theorem logDensityScore_def {E : Type*} (f : E → ℝ) (y : E) :
    logDensityScore f y = -Real.log (f y) := by rfl

/-- Pointwise evaluation of `logDensityScore`. -/
@[simp, grind =]
theorem logDensityScore_apply {E : Type*} (f : E → ℝ) (y : E) :
    logDensityScore f y = -Real.log (f y) := by rfl

variable {E : Type*} [MeasurableSpace E]

/-- Expected score $\mathbb{E}_G[\mathrm{S}(f, Y)] = \int \mathrm{S}(f, y)
g(y)\,\mu(\mathrm{d}y)$ of a density-based scoring rule `S : (E → ℝ) → E → ℝ`. -/
noncomputable def densityExpectedScore (S : (E → ℝ) → E → ℝ) (f g : E → ℝ)
    (μ : Measure E := by volume_tac) : ℝ :=
  ∫ y, S f y * g y ∂μ

/-- Unfolding lemma for `densityExpectedScore`. -/
theorem densityExpectedScore_def (S : (E → ℝ) → E → ℝ) (f g : E → ℝ) (μ : Measure E) :
    densityExpectedScore S f g μ = ∫ y, S f y * g y ∂μ := by rfl

/-- For a nonnegative measurable density `g`, integrating `S f` against
`μ.withDensity (fun y ↦ ENNReal.ofReal (g y))` equals `densityExpectedScore S f g μ`. -/
theorem integral_withDensity_eq_densityExpectedScore (S : (E → ℝ) → E → ℝ) (f : E → ℝ)
    {g : E → ℝ} (μ : Measure E) (hg_meas : Measurable g) (hg_nonneg : ∀ᵐ y ∂μ, 0 ≤ g y) :
    ∫ y, S f y ∂(μ.withDensity (fun y ↦ ENNReal.ofReal (g y))) =
      densityExpectedScore S f g μ := by
  rw [integral_withDensity_eq_integral_toReal_smul hg_meas.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), densityExpectedScore_def]
  refine integral_congr_ae (hg_nonneg.mono fun y hy ↦ ?_)
  simp [ENNReal.toReal_ofReal hy, mul_comm]

/-! #### Logarithmic Score (Eq. (11), Appendix A.8 & Appendix B.5) -/

/-- The density-based Kullback–Leibler divergence
$D_{\mathrm{KL}}(G \parallel F) = \int g(y) \log(g(y) / f(y))\,\mu(\mathrm{d}y)$. -/
noncomputable def klDivDensity (g f : E → ℝ) (μ : Measure E := by volume_tac) : ℝ :=
  ∫ y, g y * Real.log (g y / f y) ∂μ

/-- Unfolding lemma for `klDivDensity`. -/
theorem klDivDensity_def (g f : E → ℝ) (μ : Measure E) :
    klDivDensity g f μ = ∫ y, g y * Real.log (g y / f y) ∂μ := by rfl

/-- The differential Shannon entropy
$\mathrm{H}(G) = -\int g(y) \log g(y)\,\mu(\mathrm{d}y)$. -/
noncomputable def shannonDiffEntropy (g : E → ℝ) (μ : Measure E := by volume_tac) : ℝ :=
  -∫ y, g y * Real.log (g y) ∂μ

/-- Unfolding lemma for `shannonDiffEntropy`. -/
theorem shannonDiffEntropy_def (g : E → ℝ) (μ : Measure E) :
    shannonDiffEntropy g μ = -∫ y, g y * Real.log (g y) ∂μ := by rfl

/-- On any finite-dimensional real inner product space equipped with Lebesgue measure,
`shannonDiffEntropy g volume` equals `InformationTheory.shannonDiffEntropy g`. -/
theorem shannonDiffEntropy_volume_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] (g : H → ℝ) :
    shannonDiffEntropy g volume = InformationTheory.shannonDiffEntropy g := by
  rw [shannonDiffEntropy_def, InformationTheory.shannonDiffEntropy_def]

/-- For an absolutely continuous measure `G ≪ μ` with integrable `g log g`,
`InformationTheory.relDiffEntropy μ G` equals
`(shannonDiffEntropy (fun x ↦ (G.rnDeriv μ x).toReal) μ : EReal)`. -/
theorem relDiffEntropy_eq_neg_shannonDiffEntropy_rnDeriv {μ G : Measure E} (hG : G ≪ μ)
    (hi : Integrable (fun x ↦ (G.rnDeriv μ x).toReal * Real.log (G.rnDeriv μ x).toReal) μ) :
    InformationTheory.relDiffEntropy μ G =
      ((shannonDiffEntropy (fun x ↦ (G.rnDeriv μ x).toReal) μ : ℝ) : EReal) := by
  rw [shannonDiffEntropy_def, InformationTheory.relDiffEntropy_of_integrable hG hi]

/-- For probability measures `G ≪ μ` and `F ≪ μ` against a `σ`-finite reference measure `μ`
with integrable log-likelihood ratio `llr G F` under `G` (equivalently,
`InformationTheory.klDiv G F ≠ ⊤`), the density KL divergence of `(G.rnDeriv μ ·).toReal`
relative to `(F.rnDeriv μ ·).toReal` coincides with `(InformationTheory.klDiv G F).toReal`. -/
theorem klDivDensity_rnDeriv_eq_toReal_klDiv {μ G F : Measure E} [SigmaFinite μ]
    [IsProbabilityMeasure G] [IsProbabilityMeasure F]
    (hGF : G ≪ F) (hGμ : G ≪ μ) (hFμ : F ≪ μ) (h_int : Integrable (llr G F) G) :
    klDivDensity (fun x ↦ (G.rnDeriv μ x).toReal)
        (fun x ↦ (F.rnDeriv μ x).toReal) μ =
      (InformationTheory.klDiv G F).toReal := by
  rw [InformationTheory.toReal_klDiv hGF h_int, measureReal_def, measureReal_def,
    measure_univ, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
  have hGF_rn : G.rnDeriv F =ᵐ[F] fun x ↦ G.rnDeriv μ x / F.rnDeriv μ x :=
    Measure.rnDeriv_eq_div hGμ hFμ
  have hae_llr : llr G F =ᵐ[G]
      fun x ↦ Real.log ((G.rnDeriv μ x).toReal / (F.rnDeriv μ x).toReal) := by
    filter_upwards [hGF.ae_le hGF_rn] with x hdiv
    rw [llr, hdiv, ENNReal.toReal_div]
  have hG_int : ∫ x, llr G F x ∂G =
      ∫ x, Real.log ((G.rnDeriv μ x).toReal / (F.rnDeriv μ x).toReal) ∂G :=
    integral_congr_ae hae_llr
  have hrhs : ∫ x, Real.log ((G.rnDeriv μ x).toReal / (F.rnDeriv μ x).toReal) ∂G =
      klDivDensity (fun x ↦ (G.rnDeriv μ x).toReal) (fun x ↦ (F.rnDeriv μ x).toReal) μ := by
    nth_rw 1 [← Measure.withDensity_rnDeriv_eq G μ hGμ]
    rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv G μ)
      (Measure.rnDeriv_lt_top G μ), klDivDensity_def]
    simp_rw [smul_eq_mul]
  exact (hG_int.trans hrhs).symm

/-- The literal unnegated functional $\int f(y) \log f(y)\,\mu(\mathrm{d}y)$. -/
noncomputable def literalPaperEntropy (f : E → ℝ) (μ : Measure E := by volume_tac) : ℝ :=
  ∫ y, f y * Real.log (f y) ∂μ

/-- Unfolding lemma for `literalPaperEntropy`. -/
theorem literalPaperEntropy_def (f : E → ℝ) (μ : Measure E) :
    literalPaperEntropy f μ = ∫ y, f y * Real.log (f y) ∂μ := by rfl

/-- **Repaired Expected Logarithmic Score Identity**:
$\mathbb{E}_G[\mathrm{LogS}(F, Y)] = D_{\mathrm{KL}}(G \parallel F) + \mathrm{H}(G)$, where
$\mathrm{H}(G) = -\int g(y) \log g(y)\,\mu(\mathrm{d}y)$ is `shannonDiffEntropy g μ`. -/
theorem densityExpectedScore_logDensityScore {f g : E → ℝ} {μ : Measure E}
    (hf_pos : ∀ᵐ y ∂μ, 0 < f y) (hg_pos : ∀ᵐ y ∂μ, 0 < g y)
    (hg_log_g : Integrable (fun y ↦ g y * Real.log (g y)) μ)
    (hg_log_f : Integrable (fun y ↦ g y * Real.log (f y)) μ) :
    densityExpectedScore logDensityScore f g μ =
      klDivDensity g f μ + shannonDiffEntropy g μ := by
  rw [densityExpectedScore_def, klDivDensity_def, shannonDiffEntropy_def]
  simp_rw [logDensityScore_apply]
  have hkl : (fun y ↦ g y * Real.log (g y / f y)) =ᵐ[μ]
      fun y ↦ g y * Real.log (g y) - g y * Real.log (f y) := by
    filter_upwards [hf_pos, hg_pos] with y hf hg
    rw [Real.log_div hg.ne' hf.ne', mul_sub]
  rw [integral_congr_ae hkl, integral_sub hg_log_g hg_log_f]
  have h1 : (fun y ↦ -Real.log (f y) * g y) = fun y ↦ -(g y * Real.log (f y)) := by ext y; ring
  rw [h1, integral_neg]; ring

/-- The self-expected logarithmic score of `g` equals `shannonDiffEntropy g μ`. -/
theorem densityExpectedScore_logDensityScore_self (g : E → ℝ) (μ : Measure E) :
    densityExpectedScore logDensityScore g g μ = shannonDiffEntropy g μ := by
  rw [densityExpectedScore_def, shannonDiffEntropy_def]
  simp_rw [logDensityScore_apply]
  have h1 : (fun y ↦ -Real.log (g y) * g y) = fun y ↦ -(g y * Real.log (g y)) := by ext y; ring
  rw [h1, integral_neg]

private theorem sub_le_mul_log_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b - a ≤ b * Real.log (b / a) := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos ha hb)
  have hinv : Real.log (b / a) = -Real.log (a / b) := by rw [← Real.log_inv, inv_div]
  have h1 : 1 - a / b ≤ Real.log (b / a) := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hb.le
  have h3 : b * (1 - a / b) = b - a := by rw [mul_sub, mul_one, mul_div_cancel₀ _ hb.ne']
  rwa [h3] at h2

/-- Nonnegativity of the density Kullback–Leibler divergence (Gibbs' inequality). -/
theorem klDivDensity_nonneg {f g : E → ℝ} {μ : Measure E}
    (hf_pos : ∀ᵐ y ∂μ, 0 < f y) (hg_pos : ∀ᵐ y ∂μ, 0 < g y)
    (hf_int : Integrable f μ) (hg_int : Integrable g μ)
    (hkl_int : Integrable (fun y ↦ g y * Real.log (g y / f y)) μ)
    (hmass : ∫ y, f y ∂μ = ∫ y, g y ∂μ) : 0 ≤ klDivDensity g f μ := by
  have hle : (fun y ↦ g y - f y) ≤ᵐ[μ] fun y ↦ g y * Real.log (g y / f y) := by
    filter_upwards [hf_pos, hg_pos] with y hf hg
    exact sub_le_mul_log_div hf hg
  have hint_diff : (∫ y, (g y - f y) ∂μ) = 0 := by
    rw [integral_sub hg_int hf_int, hmass, sub_self]
  rw [klDivDensity_def, ← hint_diff]
  exact integral_mono_ae (hg_int.sub hf_int) hkl_int hle

/-- **Strict Positivity / Equality Characterization of Density KL Divergence**: for almost
everywhere positive integrable densities `f, g` with equal total mass,
`klDivDensity g f μ = 0 ↔ f =ᵐ[μ] g`. -/
theorem klDivDensity_eq_zero_iff {f g : E → ℝ} {μ : Measure E}
    (hf_pos : ∀ᵐ y ∂μ, 0 < f y) (hg_pos : ∀ᵐ y ∂μ, 0 < g y)
    (hf_int : Integrable f μ) (hg_int : Integrable g μ)
    (hkl_int : Integrable (fun y ↦ g y * Real.log (g y / f y)) μ)
    (hmass : ∫ y, f y ∂μ = ∫ y, g y ∂μ) :
    klDivDensity g f μ = 0 ↔ f =ᵐ[μ] g := by
  constructor
  · intro hzero
    let D : E → ℝ := fun y ↦ g y * Real.log (g y / f y) - (g y - f y)
    have hD_int : Integrable D μ := hkl_int.sub (hg_int.sub hf_int)
    have hD_nn : 0 ≤ᵐ[μ] D := by
      filter_upwards [hf_pos, hg_pos] with y hf hg
      dsimp only [D, Pi.zero_apply]
      exact sub_nonneg.mpr (sub_le_mul_log_div hf hg)
    have hD_zero : ∫ y, D y ∂μ = 0 := by
      dsimp only [D]
      rw [integral_sub (f := fun y ↦ g y * Real.log (g y / f y)) (g := fun y ↦ g y - f y)
          hkl_int (hg_int.sub hf_int),
        ← klDivDensity_def, hzero, integral_sub hg_int hf_int, hmass, sub_self, sub_zero]
    have hD_ae : D =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hD_nn hD_int).mp hD_zero
    filter_upwards [hf_pos, hg_pos, hD_ae] with y hf hg hDy
    dsimp only [D, Pi.zero_apply] at hDy
    have hmul_eq : g y * Real.log (g y / f y) = g y * (1 - f y / g y) := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hg.ne']; linarith
    have hlog_eq : Real.log (g y / f y) = 1 - f y / g y := mul_left_cancel₀ hg.ne' hmul_eq
    have hinv : Real.log (g y / f y) = -Real.log (f y / g y) := by
      rw [← Real.log_inv, inv_div]
    have hexp_eq : Real.log (f y / g y) + 1 = Real.exp (Real.log (f y / g y)) := by
      rw [Real.exp_log (div_pos hf hg)]; linarith
    have hlog_zero : Real.log (f y / g y) = 0 := by
      by_contra hne
      linarith [Real.add_one_lt_exp hne]
    have hdiv_one : f y / g y = 1 := by
      rw [← Real.exp_log (div_pos hf hg), hlog_zero, Real.exp_zero]
    exact (div_eq_one_iff_eq hg.ne').mp hdiv_one
  · intro hfg
    rw [klDivDensity_def]
    have hae : (fun y ↦ g y * Real.log (g y / f y)) =ᵐ[μ] fun _ ↦ 0 := by
      filter_upwards [hf_pos, hfg] with y hf hy
      rw [← hy, div_self hf.ne', Real.log_one, mul_zero]
    rw [integral_congr_ae hae, integral_zero]

/-- **Propriety of the Logarithmic Density Score**: under almost everywhere positive densities
with equal total mass and integrable cross-logarithms, `densityExpectedScore logDensityScore` is
minimized at `f = g`. -/
theorem densityExpectedScore_logDensityScore_self_le {f g : E → ℝ} {μ : Measure E}
    (hf_pos : ∀ᵐ y ∂μ, 0 < f y) (hg_pos : ∀ᵐ y ∂μ, 0 < g y)
    (hf_int : Integrable f μ) (hg_int : Integrable g μ)
    (hg_log_g : Integrable (fun y ↦ g y * Real.log (g y)) μ)
    (hg_log_f : Integrable (fun y ↦ g y * Real.log (f y)) μ)
    (hmass : ∫ y, f y ∂μ = ∫ y, g y ∂μ) :
    densityExpectedScore logDensityScore g g μ ≤
      densityExpectedScore logDensityScore f g μ := by
  have hkl_int : Integrable (fun y ↦ g y * Real.log (g y / f y)) μ := by
    have hkl : (fun y ↦ g y * Real.log (g y) - g y * Real.log (f y)) =ᵐ[μ]
        fun y ↦ g y * Real.log (g y / f y) := by
      filter_upwards [hf_pos, hg_pos] with y hf hg
      rw [Real.log_div hg.ne' hf.ne', mul_sub]
    exact (hg_log_g.sub hg_log_f).congr hkl
  rw [densityExpectedScore_logDensityScore_self,
    densityExpectedScore_logDensityScore hf_pos hg_pos hg_log_g hg_log_f]
  linarith [klDivDensity_nonneg hf_pos hg_pos hf_int hg_int hkl_int hmass]

/-- **Strict Propriety of the Logarithmic Density Score**: equality in
`densityExpectedScore_logDensityScore_self_le` holds iff `f =ᵐ[μ] g`. -/
theorem densityExpectedScore_logDensityScore_eq_self_iff {f g : E → ℝ} {μ : Measure E}
    (hf_pos : ∀ᵐ y ∂μ, 0 < f y) (hg_pos : ∀ᵐ y ∂μ, 0 < g y)
    (hf_int : Integrable f μ) (hg_int : Integrable g μ)
    (hg_log_g : Integrable (fun y ↦ g y * Real.log (g y)) μ)
    (hg_log_f : Integrable (fun y ↦ g y * Real.log (f y)) μ)
    (hmass : ∫ y, f y ∂μ = ∫ y, g y ∂μ) :
    densityExpectedScore logDensityScore g g μ =
      densityExpectedScore logDensityScore f g μ ↔ f =ᵐ[μ] g := by
  have hkl_int : Integrable (fun y ↦ g y * Real.log (g y / f y)) μ := by
    have hkl : (fun y ↦ g y * Real.log (g y) - g y * Real.log (f y)) =ᵐ[μ]
        fun y ↦ g y * Real.log (g y / f y) := by
      filter_upwards [hf_pos, hg_pos] with y hf hg
      rw [Real.log_div hg.ne' hf.ne', mul_sub]
    exact (hg_log_g.sub hg_log_f).congr hkl
  rw [densityExpectedScore_logDensityScore_self,
    densityExpectedScore_logDensityScore hf_pos hg_pos hg_log_g hg_log_f,
    ← klDivDensity_eq_zero_iff hf_pos hg_pos hf_int hg_int hkl_int hmass]
  constructor <;> intro h <;> linarith

/-- **Counterexample to the Unnegated Entropy Formula for Expected Logarithmic Score**: on `ℝ`
with the uniform probability density $f = g = \frac{1}{2}\mathbf{1}_{[0, 2]} \in
\mathcal{L}_1(\mathbb{R})$, the literal formula $D_{\mathrm{KL}}(G \parallel F) +
\int f(y) \log f(y)\,\mathrm{d}y$ disagrees with $\mathbb{E}_G[\mathrm{LogS}(F, Y)]$. -/
theorem exists_logDensityScore_literal_appendix_counterexample :
    ∃ f g : ℝ → ℝ, (∀ y, 0 ≤ f y) ∧ (∀ y, 0 ≤ g y) ∧
      Integrable f volume ∧ Integrable g volume ∧
      (∫ y, f y ∂volume = 1) ∧ (∫ y, g y ∂volume = 1) ∧
      densityExpectedScore logDensityScore f g volume ≠
        klDivDensity g f volume + literalPaperEntropy f volume := by
  let f : ℝ → ℝ := (Set.Icc (0 : ℝ) 2).indicator (fun _ ↦ (1 / 2 : ℝ))
  have hf_nonneg : ∀ y, 0 ≤ f y := fun y ↦ Set.indicator_nonneg (fun _ _ ↦ by norm_num) y
  have hf_int : Integrable f volume :=
    (integrableOn_const (hs := by simp [Real.volume_Icc])).integrable_indicator measurableSet_Icc
  have hf_prob : ∫ y, f y ∂volume = 1 := by
    rw [integral_indicator_const _ measurableSet_Icc, Measure.real, Real.volume_Icc]; norm_num
  refine ⟨f, f, hf_nonneg, hf_nonneg, hf_int, hf_int, hf_prob, hf_prob, ?_⟩
  have hvol2 : (ENNReal.ofReal ((2 : ℝ) - 0)).toReal = 2 := by norm_num
  have hlhs : densityExpectedScore logDensityScore f f volume = -Real.log (1 / 2 : ℝ) := by
    rw [densityExpectedScore_def]
    simp_rw [logDensityScore_apply]
    have hfun : (fun y : ℝ ↦ -Real.log (f y) * f y) =
        (Set.Icc (0 : ℝ) 2).indicator (fun _ ↦ -Real.log (1 / 2 : ℝ) * (1 / 2 : ℝ)) := by
      ext y; by_cases hy : y ∈ Set.Icc (0 : ℝ) 2 <;> simp [f, hy]
    rw [hfun, integral_indicator_const _ measurableSet_Icc, Measure.real, Real.volume_Icc, hvol2,
      smul_eq_mul]
    ring
  have hkl : klDivDensity f f volume = 0 := by
    rw [klDivDensity_def]
    have hfun : (fun y : ℝ ↦ f y * Real.log (f y / f y)) = fun _ ↦ 0 := by
      ext y; by_cases hy : y ∈ Set.Icc (0 : ℝ) 2 <;> simp [f, hy]
    rw [hfun, integral_zero]
  have hlit : literalPaperEntropy f volume = Real.log (1 / 2 : ℝ) := by
    rw [literalPaperEntropy_def]
    have hfun : (fun y : ℝ ↦ f y * Real.log (f y)) =
        (Set.Icc (0 : ℝ) 2).indicator (fun _ ↦ (1 / 2 : ℝ) * Real.log (1 / 2 : ℝ)) := by
      ext y; by_cases hy : y ∈ Set.Icc (0 : ℝ) 2 <;> simp [f, hy]
    rw [hfun, integral_indicator_const _ measurableSet_Icc, Measure.real, Real.volume_Icc, hvol2,
      smul_eq_mul]
    ring
  rw [hlhs, hkl, hlit, zero_add]
  have hlog : Real.log (1 / 2 : ℝ) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  intro hEq; exact hlog (by linarith)

/-! #### Hyvärinen Score: Univariate (Section 2.2 line 190 & Appendix A.9) -/

/-- The univariate Hyvärinen (or gradient) density scoring rule:
$\mathrm{HS}(f, y) = 2 \frac{f''(y)}{f(y)} - \frac{f'(y)^2}{f(y)^2}$. -/
noncomputable def hyvarinenScore1D (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  2 * deriv (deriv f) y / f y - (deriv f y) ^ 2 / (f y) ^ 2

/-- Unfolding lemma for `hyvarinenScore1D`. -/
theorem hyvarinenScore1D_def (f : ℝ → ℝ) (y : ℝ) :
    hyvarinenScore1D f y = 2 * deriv (deriv f) y / f y - (deriv f y) ^ 2 / (f y) ^ 2 := by rfl

/-- Pointwise evaluation of `hyvarinenScore1D`. -/
@[simp, grind =]
theorem hyvarinenScore1D_apply (f : ℝ → ℝ) (y : ℝ) :
    hyvarinenScore1D f y = 2 * deriv (deriv f) y / f y - (deriv f y) ^ 2 / (f y) ^ 2 := by rfl

/-- **Scale Invariance of the Univariate Hyvärinen Score**: multiplying `f` by any nonzero
constant `c` leaves `hyvarinenScore1D` unchanged. -/
theorem hyvarinenScore1D_const_mul {c : ℝ} (hc : c ≠ 0) (f : ℝ → ℝ) (y : ℝ) :
    hyvarinenScore1D (fun x ↦ c * f x) y = hyvarinenScore1D f y := by
  have hd1 : deriv (fun x ↦ c * f x) = fun x ↦ c * deriv f x :=
    funext fun _ ↦ deriv_const_mul_field c
  have hd2 : deriv (deriv (fun x ↦ c * f x)) y = c * deriv (deriv f) y := by
    rw [hd1, deriv_const_mul_field]
  rw [hyvarinenScore1D_def, hyvarinenScore1D_def, hd2, hd1]
  dsimp only
  rw [mul_left_comm 2 c, mul_div_mul_left _ _ hc, mul_pow, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- Pointwise derivative of the boundary product $y \mapsto \frac{f'(y)}{f(y)} g(y)$. -/
theorem hasDerivAt_hyvarinenBoundary1D {f g : ℝ → ℝ} {y : ℝ} (hf0 : f y ≠ 0)
    (hf1 : DifferentiableAt ℝ f y) (hf2 : DifferentiableAt ℝ (deriv f) y)
    (hg1 : DifferentiableAt ℝ g y) :
    HasDerivAt (fun x ↦ deriv f x / f x * g x)
      ((deriv (deriv f) y / f y - (deriv f y) ^ 2 / (f y) ^ 2) * g y +
        deriv f y / f y * deriv g y) y := by
  have hquot : HasDerivAt (fun x ↦ deriv f x / f x)
      ((deriv (deriv f) y * f y - deriv f y * deriv f y) / (f y) ^ 2) y :=
    hf2.hasDerivAt.div hf1.hasDerivAt hf0
  refine (hquot.mul hg1.hasDerivAt).congr_deriv ?_
  rw [sub_div, sq (deriv f y), sq (f y), mul_div_mul_right _ _ hf0]

/-- **Expected Univariate Hyvärinen Score Identity**: under vanishing boundary conditions
$\frac{f'(y)}{f(y)} g(y) \to 0$ as $y \to \pm\infty$, integration by parts yields both the
cross-derivative representation and the Fisher-divergence excess decomposition. -/
theorem expected_hyvarinenScore1D_eq {f g : ℝ → ℝ}
    (hf0 : ∀ y, f y ≠ 0) (hg0 : ∀ y, g y ≠ 0)
    (hf1 : Differentiable ℝ f) (hf2 : Differentiable ℝ (deriv f)) (hg1 : Differentiable ℝ g)
    (hbot : Tendsto (fun y ↦ deriv f y / f y * g y) atBot (𝓝 0))
    (htop : Tendsto (fun y ↦ deriv f y / f y * g y) atTop (𝓝 0))
    (hint_hs : Integrable (fun y ↦ hyvarinenScore1D f y * g y) volume)
    (hint_cross : Integrable
      (fun y ↦ ((deriv f y / f y) ^ 2 - 2 * (deriv f y * deriv g y / (f y * g y))) * g y) volume)
    (hint_diff : Integrable (fun y ↦ (deriv f y / f y - deriv g y / g y) ^ 2 * g y) volume)
    (hint_self : Integrable (fun y ↦ (deriv g y / g y) ^ 2 * g y) volume) :
    densityExpectedScore hyvarinenScore1D f g volume =
      (∫ y, ((deriv f y / f y) ^ 2 - 2 * (deriv f y * deriv g y / (f y * g y))) * g y) ∧
    densityExpectedScore hyvarinenScore1D f g volume =
      (∫ y, (deriv f y / f y - deriv g y / g y) ^ 2 * g y) -
        ∫ y, (deriv g y / g y) ^ 2 * g y := by
  let B' : ℝ → ℝ := fun y ↦
    (deriv (deriv f) y / f y - (deriv f y) ^ 2 / (f y) ^ 2) * g y +
      deriv f y / f y * deriv g y
  have hpt : ∀ y : ℝ, 2 * B' y = hyvarinenScore1D f y * g y -
      ((deriv f y / f y) ^ 2 - 2 * (deriv f y * deriv g y / (f y * g y))) * g y := fun y ↦ by
    have hfy := hf0 y
    have hgy := hg0 y
    dsimp only [B']
    rw [hyvarinenScore1D_def]
    field_simp [hfy, hgy]; ring
  have hB'_eq : B' = fun y ↦ (2 : ℝ)⁻¹ * (hyvarinenScore1D f y * g y -
      ((deriv f y / f y) ^ 2 - 2 * (deriv f y * deriv g y / (f y * g y))) * g y) := by
    ext y; linarith [hpt y]
  have hB'_int : Integrable B' volume := by
    rw [hB'_eq]; exact (hint_hs.sub hint_cross).const_mul (2 : ℝ)⁻¹
  have hB'_zero : ∫ y, B' y = 0 := by
    have hftc := integral_of_hasDerivAt_of_tendsto
      (fun y ↦ hasDerivAt_hyvarinenBoundary1D (hf0 y) (hf1 y) (hf2 y) (hg1 y)) hB'_int hbot htop
    linarith
  have hfirst : densityExpectedScore hyvarinenScore1D f g volume =
      ∫ y, ((deriv f y / f y) ^ 2 - 2 * (deriv f y * deriv g y / (f y * g y))) * g y := by
    have hsub0 : ∫ y, (hyvarinenScore1D f y * g y -
        ((deriv f y / f y) ^ 2 - 2 * (deriv f y * deriv g y / (f y * g y))) * g y) = 0 := by
      have h2 := congr_arg (2 * ·) hB'_zero
      rw [← integral_const_mul, mul_zero] at h2
      simpa only [hpt] using h2
    rw [integral_sub hint_hs hint_cross, sub_eq_zero] at hsub0
    rw [densityExpectedScore_def]
    exact hsub0
  refine ⟨hfirst, ?_⟩
  rw [hfirst, ← integral_sub hint_diff hint_self]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [mul_div_mul_comm]; ring

/-- **Propriety of the Univariate Hyvärinen Score**: under smoothness, nonvanishing, and
vanishing boundary conditions, `densityExpectedScore hyvarinenScore1D` is minimized at `f = g`. -/
theorem densityExpectedScore_hyvarinenScore1D_self_le {f g : ℝ → ℝ}
    (hf0 : ∀ y, f y ≠ 0) (hg0 : ∀ y, g y ≠ 0) (hg_nonneg : ∀ y, 0 ≤ g y)
    (hf1 : Differentiable ℝ f) (hf2 : Differentiable ℝ (deriv f))
    (hg1 : Differentiable ℝ g) (hg2 : Differentiable ℝ (deriv g))
    (hbot_f : Tendsto (fun y ↦ deriv f y / f y * g y) atBot (𝓝 0))
    (htop_f : Tendsto (fun y ↦ deriv f y / f y * g y) atTop (𝓝 0))
    (hbot_g : Tendsto (fun y ↦ deriv g y / g y * g y) atBot (𝓝 0))
    (htop_g : Tendsto (fun y ↦ deriv g y / g y * g y) atTop (𝓝 0))
    (hint_hs_f : Integrable (fun y ↦ hyvarinenScore1D f y * g y) volume)
    (hint_hs_g : Integrable (fun y ↦ hyvarinenScore1D g y * g y) volume)
    (hint_cross_f : Integrable
      (fun y ↦ ((deriv f y / f y) ^ 2 - 2 * (deriv f y * deriv g y / (f y * g y))) * g y) volume)
    (hint_diff : Integrable (fun y ↦ (deriv f y / f y - deriv g y / g y) ^ 2 * g y) volume)
    (hint_self : Integrable (fun y ↦ (deriv g y / g y) ^ 2 * g y) volume) :
    densityExpectedScore hyvarinenScore1D g g volume ≤
      densityExpectedScore hyvarinenScore1D f g volume := by
  have hint_cross_g : Integrable
      (fun y ↦ ((deriv g y / g y) ^ 2 - 2 * (deriv g y * deriv g y / (g y * g y))) * g y)
      volume := by
    have heq : (fun y ↦ ((deriv g y / g y) ^ 2 -
          2 * (deriv g y * deriv g y / (g y * g y))) * g y) =
        fun y ↦ -((deriv g y / g y) ^ 2 * g y) := by
      ext y; rw [mul_div_mul_comm]; ring
    rw [heq]; exact hint_self.neg
  have hint_diff_g : Integrable
      (fun y ↦ (deriv g y / g y - deriv g y / g y) ^ 2 * g y) volume := by simp [sub_self]
  have hFG := (expected_hyvarinenScore1D_eq hf0 hg0 hf1 hf2 hg1 hbot_f htop_f
    hint_hs_f hint_cross_f hint_diff hint_self).2
  have hGG := (expected_hyvarinenScore1D_eq hg0 hg0 hg1 hg2 hg1 hbot_g htop_g
    hint_hs_g hint_cross_g hint_diff_g hint_self).2
  simp only [sub_self, zero_pow two_ne_zero, zero_mul, integral_zero, zero_sub] at hGG
  rw [hGG, hFG]
  have hnonneg : 0 ≤ ∫ y, (deriv f y / f y - deriv g y / g y) ^ 2 * g y :=
    integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hg_nonneg y)
  linarith

/-! #### Hyvärinen Score: Multivariate (Section 2.3 line 244 & Appendix B.6) -/

variable {d : ℕ}

/-- The $i$-th partial derivative $\frac{\partial h}{\partial y_i}(\bm{y})$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def coordPartialDeriv (i : Fin d) (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun t : ℝ ↦ h (y + t • EuclideanSpace.single i 1)) 0

/-- Unfolding lemma for `coordPartialDeriv`. -/
theorem coordPartialDeriv_def (i : Fin d) (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    coordPartialDeriv i h y = deriv (fun t : ℝ ↦ h (y + t • EuclideanSpace.single i 1)) 0 := by
  rfl

/-- Adding an additive constant to `h` leaves `coordPartialDeriv i` unchanged. -/
@[simp]
theorem coordPartialDeriv_const_add (i : Fin d) (c : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    coordPartialDeriv i (fun x ↦ c + h x) y = coordPartialDeriv i h y := by
  rw [coordPartialDeriv_def, coordPartialDeriv_def]
  exact deriv_const_add c

/-- The Euclidean gradient vector $\nabla h(\bm{y}) \in \mathbb{R}^d$. -/
noncomputable def gradVec (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ coordPartialDeriv i h y)

/-- Unfolding lemma for `gradVec`. -/
theorem gradVec_def (h : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    gradVec h y = WithLp.toLp 2 (fun i ↦ coordPartialDeriv i h y) := by rfl

/-- Coordinate evaluation of `gradVec`. -/
@[simp, grind =]
theorem gradVec_apply (h : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : gradVec h y i = coordPartialDeriv i h y := by rfl

/-- Adding an additive constant to `h` leaves `gradVec` unchanged. -/
@[simp]
theorem gradVec_const_add (c : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : gradVec (fun x ↦ c + h x) y = gradVec h y := by
  ext i; simp

/-- The Laplacian $\Delta h(\bm{y}) = \sum_{i=1}^d \frac{\partial^2 h}{\partial y_i^2}(\bm{y})$
on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def laplacian (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, coordPartialDeriv i (coordPartialDeriv i h) y

/-- Unfolding lemma for `laplacian`. -/
theorem laplacian_def (h : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    laplacian h y = ∑ i : Fin d, coordPartialDeriv i (coordPartialDeriv i h) y := by rfl

/-- Adding an additive constant to `h` leaves `laplacian` unchanged. -/
@[simp]
theorem laplacian_const_add (c : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : laplacian (fun x ↦ c + h x) y = laplacian h y := by
  rw [laplacian_def, laplacian_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : coordPartialDeriv i (fun x ↦ c + h x) = coordPartialDeriv i h :=
    funext fun x ↦ coordPartialDeriv_const_add i c h x
  rw [h1]

/-- The multivariate Hyvärinen score:
$\mathrm{HS}(f, \bm{y}) = 2 \Delta \log f(\bm{y}) + \|\nabla \log f(\bm{y})\|_2^2$. -/
noncomputable def hyvarinenScore (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * laplacian (fun x ↦ Real.log (f x)) y + ‖gradVec (fun x ↦ Real.log (f x)) y‖ ^ 2

/-- Unfolding lemma for `hyvarinenScore`. -/
theorem hyvarinenScore_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    hyvarinenScore f y =
      2 * laplacian (fun x ↦ Real.log (f x)) y +
        ‖gradVec (fun x ↦ Real.log (f x)) y‖ ^ 2 := by rfl

/-- Pointwise evaluation of `hyvarinenScore`. -/
@[simp, grind =]
theorem hyvarinenScore_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    hyvarinenScore f y =
      2 * laplacian (fun x ↦ Real.log (f x)) y +
        ‖gradVec (fun x ↦ Real.log (f x)) y‖ ^ 2 := by rfl

/-- **Scale Invariance of the Multivariate Hyvärinen Score**: multiplying a nonvanishing density
`f` by any nonzero constant `c` leaves `hyvarinenScore` unchanged. -/
theorem hyvarinenScore_const_mul {c : ℝ} (hc : c ≠ 0) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ x, f x ≠ 0) (y : EuclideanSpace ℝ (Fin d)) :
    hyvarinenScore (fun x ↦ c * f x) y = hyvarinenScore f y := by
  have hlog : (fun x ↦ Real.log (c * f x)) = fun x ↦ Real.log c + Real.log (f x) :=
    funext fun x ↦ Real.log_mul hc (hf x)
  rw [hyvarinenScore_def, hyvarinenScore_def, hlog, laplacian_const_add, gradVec_const_add]

/-- The repaired expected multivariate Hyvärinen score functional (with a single factor of
$g(y)$): $\int_{\mathbb{R}^d} \langle \nabla \log f(y) - 2 \nabla \log g(y), \nabla \log f(y)
\rangle g(y)\,\mu(\mathrm{d}y)$. -/
noncomputable def expectedHyvarinenScoreRepaired (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d)) := by volume_tac) : ℝ :=
  ∫ y, ⟪gradVec (fun x ↦ Real.log (f x)) y - (2 : ℝ) • gradVec (fun x ↦ Real.log (g x)) y,
    gradVec (fun x ↦ Real.log (f x)) y⟫ * g y ∂μ

/-- Unfolding lemma for `expectedHyvarinenScoreRepaired`. -/
theorem expectedHyvarinenScoreRepaired_def (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    expectedHyvarinenScoreRepaired f g μ =
      ∫ y, ⟪gradVec (fun x ↦ Real.log (f x)) y - (2 : ℝ) • gradVec (fun x ↦ Real.log (g x)) y,
        gradVec (fun x ↦ Real.log (f x)) y⟫ * g y ∂μ := by rfl

/-- The literal printed multivariate Hyvärinen expectation functional containing the duplicated
$g(y)$ factor: $\int_{\mathbb{R}^d} g(y) \langle \nabla \log f(y) - 2 \nabla \log g(y),
\nabla \log f(y) \rangle g(y)\,\mu(\mathrm{d}y)$. -/
noncomputable def literalAppendixB6HyvarinenRHS (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d)) := by volume_tac) : ℝ :=
  ∫ y, g y * ⟪gradVec (fun x ↦ Real.log (f x)) y - (2 : ℝ) • gradVec (fun x ↦ Real.log (g x)) y,
    gradVec (fun x ↦ Real.log (f x)) y⟫ * g y ∂μ

/-- Unfolding lemma for `literalAppendixB6HyvarinenRHS`. -/
theorem literalAppendixB6HyvarinenRHS_def (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    literalAppendixB6HyvarinenRHS f g μ =
      ∫ y, g y * ⟪gradVec (fun x ↦ Real.log (f x)) y -
          (2 : ℝ) • gradVec (fun x ↦ Real.log (g x)) y,
        gradVec (fun x ↦ Real.log (f x)) y⟫ * g y ∂μ := by rfl

private lemma withLp_insertNth_eq_add_smul {n : ℕ} (i : Fin (n + 1)) (t : ℝ)
    (v : Fin n → ℝ) :
    WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i t v) =
      WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i (0 : ℝ) v) +
        t • EuclideanSpace.single i 1 := by
  ext j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single]
  rcases eq_or_ne j i with rfl | hji
  · simp [Fin.insertNth_apply_same]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
    simp [Fin.insertNth_apply_succAbove, hji]

private lemma hasDerivAt_coordPartialDeriv_mul {n : ℕ} {f g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (i : Fin (n + 1)) (hf0 : ∀ y, f y ≠ 0) (hg0 : ∀ y, g y ≠ 0)
    (_hf1 : ∀ y t, HasDerivAt (fun s : ℝ ↦ f (y + s • EuclideanSpace.single i 1))
      (coordPartialDeriv i f (y + t • EuclideanSpace.single i 1)) t)
    (hg1 : ∀ y t, HasDerivAt (fun s : ℝ ↦ g (y + s • EuclideanSpace.single i 1))
      (coordPartialDeriv i g (y + t • EuclideanSpace.single i 1)) t)
    (hf2 : ∀ y t, HasDerivAt
      (fun s : ℝ ↦ coordPartialDeriv i (fun x ↦ Real.log (f x))
        (y + s • EuclideanSpace.single i 1))
      (coordPartialDeriv i (coordPartialDeriv i (fun x ↦ Real.log (f x)))
        (y + t • EuclideanSpace.single i 1)) t)
    (y : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        coordPartialDeriv i (fun x ↦ Real.log (f x)) (y + s • EuclideanSpace.single i 1) *
          g (y + s • EuclideanSpace.single i 1))
      ((coordPartialDeriv i (coordPartialDeriv i (fun x ↦ Real.log (f x)))
            (y + t • EuclideanSpace.single i 1) +
          coordPartialDeriv i (fun x ↦ Real.log (g x)) (y + t • EuclideanSpace.single i 1) *
            coordPartialDeriv i (fun x ↦ Real.log (f x)) (y + t • EuclideanSpace.single i 1)) *
        g (y + t • EuclideanSpace.single i 1))
      t := by
  have _ := hf0
  have hlog_g : ∀ z : EuclideanSpace ℝ (Fin (n + 1)),
      coordPartialDeriv i (fun x ↦ Real.log (g x)) z * g z = coordPartialDeriv i g z := by
    intro z
    have h0 : HasDerivAt (fun s : ℝ ↦ g (z + s • EuclideanSpace.single i 1))
        (coordPartialDeriv i g (z + (0 : ℝ) • EuclideanSpace.single i 1)) (0 : ℝ) := hg1 z 0
    have hz : HasDerivAt (fun s : ℝ ↦ Real.log (g (z + s • EuclideanSpace.single i 1)))
        (coordPartialDeriv i g (z + (0 : ℝ) • EuclideanSpace.single i 1) /
          g (z + (0 : ℝ) • EuclideanSpace.single i 1)) (0 : ℝ) :=
      h0.log (by simpa using hg0 z)
    rw [zero_smul, add_zero] at hz
    rw [coordPartialDeriv_def, hz.deriv, div_mul_cancel₀ _ (hg0 z)]
  have hmul := (hf2 y t).mul (hg1 y t)
  refine hmul.congr_deriv ?_
  rw [← hlog_g (y + t • EuclideanSpace.single i 1)]
  ring

private lemma integral_coord_ibp_eq_zero {n : ℕ} {f g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (i : Fin (n + 1)) (hf0 : ∀ y, f y ≠ 0) (hg0 : ∀ y, g y ≠ 0)
    (hf1 : ∀ y t, HasDerivAt (fun s : ℝ ↦ f (y + s • EuclideanSpace.single i 1))
      (coordPartialDeriv i f (y + t • EuclideanSpace.single i 1)) t)
    (hg1 : ∀ y t, HasDerivAt (fun s : ℝ ↦ g (y + s • EuclideanSpace.single i 1))
      (coordPartialDeriv i g (y + t • EuclideanSpace.single i 1)) t)
    (hf2 : ∀ y t, HasDerivAt
      (fun s : ℝ ↦ coordPartialDeriv i (fun x ↦ Real.log (f x))
        (y + s • EuclideanSpace.single i 1))
      (coordPartialDeriv i (coordPartialDeriv i (fun x ↦ Real.log (f x)))
        (y + t • EuclideanSpace.single i 1)) t)
    (hbot : ∀ y : EuclideanSpace ℝ (Fin (n + 1)),
      Tendsto (fun t : ℝ ↦
        coordPartialDeriv i (fun x ↦ Real.log (f x)) (y + t • EuclideanSpace.single i 1) *
          g (y + t • EuclideanSpace.single i 1)) atBot (𝓝 0))
    (htop : ∀ y : EuclideanSpace ℝ (Fin (n + 1)),
      Tendsto (fun t : ℝ ↦
        coordPartialDeriv i (fun x ↦ Real.log (f x)) (y + t • EuclideanSpace.single i 1) *
          g (y + t • EuclideanSpace.single i 1)) atTop (𝓝 0))
    (hint : Integrable (fun y ↦
      (coordPartialDeriv i (coordPartialDeriv i (fun x ↦ Real.log (f x))) y +
        coordPartialDeriv i (fun x ↦ Real.log (g x)) y *
          coordPartialDeriv i (fun x ↦ Real.log (f x)) y) * g y) volume) :
    ∫ y,
      (coordPartialDeriv i (coordPartialDeriv i (fun x ↦ Real.log (f x))) y +
        coordPartialDeriv i (fun x ↦ Real.log (g x)) y *
          coordPartialDeriv i (fun x ↦ Real.log (f x)) y) * g y ∂volume = 0 := by
  let F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y ↦
    (coordPartialDeriv i (coordPartialDeriv i (fun x ↦ Real.log (f x))) y +
      coordPartialDeriv i (fun x ↦ Real.log (g x)) y *
        coordPartialDeriv i (fun x ↦ Real.log (f x)) y) * g y
  let e₂ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
  have hpi₁ : Integrable (fun x : Fin (n + 1) → ℝ ↦ F (WithLp.toLp 2 x)) volume :=
    (PiLp.volume_preserving_toLp (ι := Fin (n + 1))).integrable_comp_of_integrable hint
  have hpi₂ : MeasurePreserving e₂ volume
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
  have hprod_int : Integrable (fun p : ℝ × (Fin n → ℝ) ↦
      F (WithLp.toLp 2 (Fin.insertNth i p.1 p.2)))
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) := by
    have hcomp : (fun p : ℝ × (Fin n → ℝ) ↦ F (WithLp.toLp 2 (Fin.insertNth i p.1 p.2))) =
        fun p ↦ F (WithLp.toLp 2 (e₂.symm p)) := rfl
    rw [hcomp]
    exact hpi₂.symm.integrable_comp_of_integrable hpi₁
  have hae_int : ∀ᵐ v : Fin n → ℝ ∂volume,
      Integrable (fun t : ℝ ↦ F (WithLp.toLp 2 (Fin.insertNth i t v))) volume :=
    (integrable_prod_iff' hprod_int.aestronglyMeasurable).mp hprod_int |>.1
  have hcalc : ∫ y, F y ∂volume =
      ∫ v : Fin n → ℝ, ∫ t : ℝ, F (WithLp.toLp 2 (Fin.insertNth i t v)) ∂volume ∂volume := by
    calc ∫ y, F y ∂volume
        = ∫ x : Fin (n + 1) → ℝ, F (WithLp.toLp 2 x) ∂volume :=
          ((PiLp.volume_preserving_toLp (ι := Fin (n + 1))).integral_comp
            (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).measurableEmbedding F).symm
      _ = ∫ p : ℝ × (Fin n → ℝ), F (WithLp.toLp 2 (Fin.insertNth i p.1 p.2))
            ∂((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
          (hpi₂.symm.integral_comp e₂.symm.measurableEmbedding
            (fun x : Fin (n + 1) → ℝ ↦ F (WithLp.toLp 2 x))).symm
      _ = ∫ v : Fin n → ℝ, ∫ t : ℝ, F (WithLp.toLp 2 (Fin.insertNth i t v)) ∂volume ∂volume :=
          integral_prod_symm _ hprod_int
  rw [hcalc]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hae_int] with v hv
  let y₀ : EuclideanSpace ℝ (Fin (n + 1)) :=
    WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i (0 : ℝ) v)
  have hline : (fun t : ℝ ↦ F (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i t v))) =
      fun t : ℝ ↦ F (y₀ + t • EuclideanSpace.single i 1) := by
    ext t; dsimp only [y₀]; rw [withLp_insertNth_eq_add_smul]
  rw [hline]
  rw [hline] at hv
  have hftc := integral_of_hasDerivAt_of_tendsto
    (fun t ↦ hasDerivAt_coordPartialDeriv_mul i hf0 hg0 hf1 hg1 hf2 y₀ t)
    hv (hbot y₀) (htop y₀)
  simpa using hftc

/-- **Repaired Expected Multivariate Hyvärinen Score Identity** on
`EuclideanSpace ℝ (Fin d)` wrt `volume`: derived from coordinatewise differentiability,
integrability, and boundary vanishing via Fubini slicing and 1D integration by parts. -/
theorem densityExpectedScore_hyvarinenScore_eq_repaired {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf0 : ∀ y, f y ≠ 0) (hg0 : ∀ y, g y ≠ 0)
    (hf1 : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ f (y + s • EuclideanSpace.single i 1))
        (coordPartialDeriv i f (y + t • EuclideanSpace.single i 1)) t)
    (hg1 : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ g (y + s • EuclideanSpace.single i 1))
        (coordPartialDeriv i g (y + t • EuclideanSpace.single i 1)) t)
    (hf2 : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)) (t : ℝ),
      HasDerivAt
        (fun s : ℝ ↦ coordPartialDeriv i (fun x ↦ Real.log (f x))
          (y + s • EuclideanSpace.single i 1))
        (coordPartialDeriv i (coordPartialDeriv i (fun x ↦ Real.log (f x)))
          (y + t • EuclideanSpace.single i 1)) t)
    (hbot : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦
        coordPartialDeriv i (fun x ↦ Real.log (f x)) (y + t • EuclideanSpace.single i 1) *
          g (y + t • EuclideanSpace.single i 1)) atBot (𝓝 0))
    (htop : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦
        coordPartialDeriv i (fun x ↦ Real.log (f x)) (y + t • EuclideanSpace.single i 1) *
          g (y + t • EuclideanSpace.single i 1)) atTop (𝓝 0))
    (hint_hs : Integrable (fun y ↦ hyvarinenScore f y * g y) volume)
    (hint_rep : Integrable (fun y ↦
      ⟪gradVec (fun x ↦ Real.log (f x)) y - (2 : ℝ) • gradVec (fun x ↦ Real.log (g x)) y,
        gradVec (fun x ↦ Real.log (f x)) y⟫ * g y) volume)
    (hint_ibp : ∀ i : Fin d, Integrable (fun y ↦
      (coordPartialDeriv i (coordPartialDeriv i (fun x ↦ Real.log (f x))) y +
        coordPartialDeriv i (fun x ↦ Real.log (g x)) y *
          coordPartialDeriv i (fun x ↦ Real.log (f x)) y) * g y) volume) :
    densityExpectedScore hyvarinenScore f g volume =
      expectedHyvarinenScoreRepaired f g volume := by
  have hibp_sum : ∫ y, (laplacian (fun x ↦ Real.log (f x)) y +
      ⟪gradVec (fun x ↦ Real.log (g x)) y, gradVec (fun x ↦ Real.log (f x)) y⟫) * g y
      ∂volume = 0 := by
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦
        (laplacian (fun x ↦ Real.log (f x)) y +
          ⟪gradVec (fun x ↦ Real.log (g x)) y, gradVec (fun x ↦ Real.log (f x)) y⟫) * g y) =
        fun y ↦ ∑ i : Fin d,
          (coordPartialDeriv i (coordPartialDeriv i (fun x ↦ Real.log (f x))) y +
            coordPartialDeriv i (fun x ↦ Real.log (g x)) y *
              coordPartialDeriv i (fun x ↦ Real.log (f x)) y) * g y := by
      ext y
      rw [laplacian_def, PiLp.inner_apply]
      simp only [gradVec_apply, RCLike.inner_apply, conj_trivial, ← Finset.sum_add_distrib,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hfun, integral_finsetSum _ (fun i _ ↦ hint_ibp i)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    cases d with
    | zero => exact i.elim0
    | succ n =>
      exact integral_coord_ibp_eq_zero i hf0 hg0 (hf1 i) (hg1 i) (hf2 i) (hbot i) (htop i)
        (hint_ibp i)
  have hpt : ∀ y, hyvarinenScore f y * g y -
      ⟪gradVec (fun x ↦ Real.log (f x)) y - (2 : ℝ) • gradVec (fun x ↦ Real.log (g x)) y,
        gradVec (fun x ↦ Real.log (f x)) y⟫ * g y =
      2 * ((laplacian (fun x ↦ Real.log (f x)) y +
        ⟪gradVec (fun x ↦ Real.log (g x)) y, gradVec (fun x ↦ Real.log (f x)) y⟫) * g y) := by
    intro y
    rw [hyvarinenScore_def, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq,
      RCLike.conj_to_real]
    ring
  have hsub : ∫ y, (hyvarinenScore f y * g y -
      ⟪gradVec (fun x ↦ Real.log (f x)) y - (2 : ℝ) • gradVec (fun x ↦ Real.log (g x)) y,
        gradVec (fun x ↦ Real.log (f x)) y⟫ * g y) ∂volume = 0 := by
    simp_rw [hpt]; rw [integral_const_mul, hibp_sum, mul_zero]
  rw [integral_sub hint_hs hint_rep, sub_eq_zero] at hsub
  rw [densityExpectedScore_def, expectedHyvarinenScoreRepaired_def]
  exact hsub

/-- Squared-gradient excess decomposition of `expectedHyvarinenScoreRepaired`. -/
theorem expectedHyvarinenScoreRepaired_eq_sub {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hint_diff : Integrable (fun y ↦
      ‖gradVec (fun x ↦ Real.log (f x)) y - gradVec (fun x ↦ Real.log (g x)) y‖ ^ 2 * g y) μ)
    (hint_self : Integrable (fun y ↦ ‖gradVec (fun x ↦ Real.log (g x)) y‖ ^ 2 * g y) μ) :
    expectedHyvarinenScoreRepaired f g μ =
      (∫ y, ‖gradVec (fun x ↦ Real.log (f x)) y -
          gradVec (fun x ↦ Real.log (g x)) y‖ ^ 2 * g y ∂μ) -
        ∫ y, ‖gradVec (fun x ↦ Real.log (g x)) y‖ ^ 2 * g y ∂μ := by
  rw [expectedHyvarinenScoreRepaired_def, ← integral_sub hint_diff hint_self]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [norm_sub_sq_real, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq,
    RCLike.conj_to_real, real_inner_comm (gradVec (fun x ↦ Real.log (g x)) y)]
  ring

/-- **Expected Multivariate Hyvärinen Score Identity** (both cross-gradient and Fisher-divergence
decompositions) derived on `EuclideanSpace ℝ (Fin d)` wrt `volume`. -/
theorem expected_hyvarinenScore_eq {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf0 : ∀ y, f y ≠ 0) (hg0 : ∀ y, g y ≠ 0)
    (hf1 : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ f (y + s • EuclideanSpace.single i 1))
        (coordPartialDeriv i f (y + t • EuclideanSpace.single i 1)) t)
    (hg1 : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ g (y + s • EuclideanSpace.single i 1))
        (coordPartialDeriv i g (y + t • EuclideanSpace.single i 1)) t)
    (hf2 : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)) (t : ℝ),
      HasDerivAt
        (fun s : ℝ ↦ coordPartialDeriv i (fun x ↦ Real.log (f x))
          (y + s • EuclideanSpace.single i 1))
        (coordPartialDeriv i (coordPartialDeriv i (fun x ↦ Real.log (f x)))
          (y + t • EuclideanSpace.single i 1)) t)
    (hbot : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦
        coordPartialDeriv i (fun x ↦ Real.log (f x)) (y + t • EuclideanSpace.single i 1) *
          g (y + t • EuclideanSpace.single i 1)) atBot (𝓝 0))
    (htop : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦
        coordPartialDeriv i (fun x ↦ Real.log (f x)) (y + t • EuclideanSpace.single i 1) *
          g (y + t • EuclideanSpace.single i 1)) atTop (𝓝 0))
    (hint_hs : Integrable (fun y ↦ hyvarinenScore f y * g y) volume)
    (hint_rep : Integrable (fun y ↦
      ⟪gradVec (fun x ↦ Real.log (f x)) y - (2 : ℝ) • gradVec (fun x ↦ Real.log (g x)) y,
        gradVec (fun x ↦ Real.log (f x)) y⟫ * g y) volume)
    (hint_ibp : ∀ i : Fin d, Integrable (fun y ↦
      (coordPartialDeriv i (coordPartialDeriv i (fun x ↦ Real.log (f x))) y +
        coordPartialDeriv i (fun x ↦ Real.log (g x)) y *
          coordPartialDeriv i (fun x ↦ Real.log (f x)) y) * g y) volume)
    (hint_diff : Integrable (fun y ↦
      ‖gradVec (fun x ↦ Real.log (f x)) y - gradVec (fun x ↦ Real.log (g x)) y‖ ^ 2 * g y)
      volume)
    (hint_self : Integrable (fun y ↦ ‖gradVec (fun x ↦ Real.log (g x)) y‖ ^ 2 * g y) volume) :
    densityExpectedScore hyvarinenScore f g volume =
        expectedHyvarinenScoreRepaired f g volume ∧
      densityExpectedScore hyvarinenScore f g volume =
        (∫ y, ‖gradVec (fun x ↦ Real.log (f x)) y -
            gradVec (fun x ↦ Real.log (g x)) y‖ ^ 2 * g y ∂volume) -
          ∫ y, ‖gradVec (fun x ↦ Real.log (g x)) y‖ ^ 2 * g y ∂volume := by
  have h1 := densityExpectedScore_hyvarinenScore_eq_repaired hf0 hg0 hf1 hg1 hf2 hbot htop
    hint_hs hint_rep hint_ibp
  exact ⟨h1, h1.trans (expectedHyvarinenScoreRepaired_eq_sub hint_diff hint_self)⟩

/-- **Propriety of the Multivariate Hyvärinen Score** (Section 2.3, line 246): under smoothness,
nonvanishing, nonnegativity, integrability, and coordinatewise boundary vanishing conditions,
`densityExpectedScore hyvarinenScore` on `EuclideanSpace ℝ (Fin d)` is minimized at `f = g`. -/
theorem densityExpectedScore_hyvarinenScore_self_le {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf0 : ∀ y, f y ≠ 0) (hg0 : ∀ y, g y ≠ 0) (hg_nonneg : ∀ y, 0 ≤ g y)
    (hf1 : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ f (y + s • EuclideanSpace.single i 1))
        (coordPartialDeriv i f (y + t • EuclideanSpace.single i 1)) t)
    (hg1 : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ g (y + s • EuclideanSpace.single i 1))
        (coordPartialDeriv i g (y + t • EuclideanSpace.single i 1)) t)
    (hf2 : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)) (t : ℝ),
      HasDerivAt
        (fun s : ℝ ↦ coordPartialDeriv i (fun x ↦ Real.log (f x))
          (y + s • EuclideanSpace.single i 1))
        (coordPartialDeriv i (coordPartialDeriv i (fun x ↦ Real.log (f x)))
          (y + t • EuclideanSpace.single i 1)) t)
    (hg2 : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)) (t : ℝ),
      HasDerivAt
        (fun s : ℝ ↦ coordPartialDeriv i (fun x ↦ Real.log (g x))
          (y + s • EuclideanSpace.single i 1))
        (coordPartialDeriv i (coordPartialDeriv i (fun x ↦ Real.log (g x)))
          (y + t • EuclideanSpace.single i 1)) t)
    (hbot_f : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦
        coordPartialDeriv i (fun x ↦ Real.log (f x)) (y + t • EuclideanSpace.single i 1) *
          g (y + t • EuclideanSpace.single i 1)) atBot (𝓝 0))
    (htop_f : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦
        coordPartialDeriv i (fun x ↦ Real.log (f x)) (y + t • EuclideanSpace.single i 1) *
          g (y + t • EuclideanSpace.single i 1)) atTop (𝓝 0))
    (hbot_g : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦
        coordPartialDeriv i (fun x ↦ Real.log (g x)) (y + t • EuclideanSpace.single i 1) *
          g (y + t • EuclideanSpace.single i 1)) atBot (𝓝 0))
    (htop_g : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦
        coordPartialDeriv i (fun x ↦ Real.log (g x)) (y + t • EuclideanSpace.single i 1) *
          g (y + t • EuclideanSpace.single i 1)) atTop (𝓝 0))
    (hint_hs_f : Integrable (fun y ↦ hyvarinenScore f y * g y) volume)
    (hint_hs_g : Integrable (fun y ↦ hyvarinenScore g y * g y) volume)
    (hint_rep_f : Integrable (fun y ↦
      ⟪gradVec (fun x ↦ Real.log (f x)) y - (2 : ℝ) • gradVec (fun x ↦ Real.log (g x)) y,
        gradVec (fun x ↦ Real.log (f x)) y⟫ * g y) volume)
    (hint_ibp_f : ∀ i : Fin d, Integrable (fun y ↦
      (coordPartialDeriv i (coordPartialDeriv i (fun x ↦ Real.log (f x))) y +
        coordPartialDeriv i (fun x ↦ Real.log (g x)) y *
          coordPartialDeriv i (fun x ↦ Real.log (f x)) y) * g y) volume)
    (hint_ibp_g : ∀ i : Fin d, Integrable (fun y ↦
      (coordPartialDeriv i (coordPartialDeriv i (fun x ↦ Real.log (g x))) y +
        coordPartialDeriv i (fun x ↦ Real.log (g x)) y *
          coordPartialDeriv i (fun x ↦ Real.log (g x)) y) * g y) volume)
    (hint_diff : Integrable (fun y ↦
      ‖gradVec (fun x ↦ Real.log (f x)) y - gradVec (fun x ↦ Real.log (g x)) y‖ ^ 2 * g y)
      volume)
    (hint_self : Integrable (fun y ↦ ‖gradVec (fun x ↦ Real.log (g x)) y‖ ^ 2 * g y) volume) :
    densityExpectedScore hyvarinenScore g g volume ≤
      densityExpectedScore hyvarinenScore f g volume := by
  have hint_rep_g : Integrable (fun y ↦
      ⟪gradVec (fun x ↦ Real.log (g x)) y - (2 : ℝ) • gradVec (fun x ↦ Real.log (g x)) y,
        gradVec (fun x ↦ Real.log (g x)) y⟫ * g y) volume := by
    have hpt : (fun y ↦
        ⟪gradVec (fun x ↦ Real.log (g x)) y - (2 : ℝ) • gradVec (fun x ↦ Real.log (g x)) y,
          gradVec (fun x ↦ Real.log (g x)) y⟫ * g y) =
        fun y ↦ -(‖gradVec (fun x ↦ Real.log (g x)) y‖ ^ 2 * g y) := by
      ext y
      rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
      ring
    rw [hpt]; exact hint_self.neg
  have hint_diff_g : Integrable (fun y ↦
      ‖gradVec (fun x ↦ Real.log (g x)) y - gradVec (fun x ↦ Real.log (g x)) y‖ ^ 2 * g y)
      volume := by simp
  have hFG := (expected_hyvarinenScore_eq hf0 hg0 hf1 hg1 hf2 hbot_f htop_f
    hint_hs_f hint_rep_f hint_ibp_f hint_diff hint_self).2
  have hGG := (expected_hyvarinenScore_eq hg0 hg0 hg1 hg1 hg2 hbot_g htop_g
    hint_hs_g hint_rep_g hint_ibp_g hint_diff_g hint_self).2
  simp only [sub_self, norm_zero, zero_pow two_ne_zero, zero_mul, integral_zero,
    zero_sub] at hGG
  rw [hGG, hFG]
  have hnn : 0 ≤ ∫ y,
      ‖gradVec (fun x ↦ Real.log (f x)) y - gradVec (fun x ↦ Real.log (g x)) y‖ ^ 2 * g y
      ∂volume :=
    integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hg_nonneg y)
  linarith

/-- **Counterexample to the Duplicated-$g(y)$ Formula for Multivariate Expected Hyvärinen
Score**: on `EuclideanSpace ℝ (Fin 1)` with the standard Gaussian density
$f(y) = g(y) = (2\pi)^{-1/2}\exp(-\|y\|_2^2 / 2)$, both `densityExpectedScore hyvarinenScore`
and `expectedHyvarinenScoreRepaired` equal $-1$, whereas `literalAppendixB6HyvarinenRHS` is
strictly greater than $-1$. -/
theorem exists_hyvarinenScore_literal_appendixB6_counterexample :
    ∃ f g : EuclideanSpace ℝ (Fin 1) → ℝ,
      (∀ y, 0 < f y) ∧ (∀ y, 0 < g y) ∧
      (∫ y, f y ∂volume = 1) ∧ (∫ y, g y ∂volume = 1) ∧
      densityExpectedScore hyvarinenScore f g volume =
        expectedHyvarinenScoreRepaired f g volume ∧
      densityExpectedScore hyvarinenScore f g volume ≠
        literalAppendixB6HyvarinenRHS f g volume := by
  let C : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin 1) : ℝ) / 2)
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ C * Real.exp (-‖x‖ ^ 2 / 2)
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hC_lt_one : C < 1 := by
    dsimp only [C]; rw [Fintype.card_fin, Nat.cast_one]
    have h2pi : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
    exact Real.rpow_lt_one_of_one_lt_of_neg h2pi (by norm_num)
  have hf_pos : ∀ y, 0 < f y := fun y ↦ mul_pos hC_pos (Real.exp_pos _)
  have hf_le_C : ∀ y, f y ≤ C := fun y ↦ by
    dsimp only [f]
    have hexp : Real.exp (-‖y‖ ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖y‖])
    nlinarith
  have hf_meas : Measurable f := by dsimp only [f]; fun_prop
  have hwith : volume.withDensity (fun y ↦ ENNReal.ofReal (f y)) =
      stdGaussian (EuclideanSpace ℝ (Fin 1)) :=
    TauCeti.Probability.stdGaussian_eq_withDensity.symm
  have hprob : ∫ y, f y ∂volume = 1 := by
    have h1 := integral_withDensity_eq_densityExpectedScore
      (fun _ _ ↦ (1 : ℝ)) f volume hf_meas (Filter.Eventually.of_forall fun y ↦ (hf_pos y).le)
    rw [hwith, integral_const, probReal_univ, one_smul, densityExpectedScore_def] at h1
    simpa using h1.symm
  have hnorm_sq : ∀ x : EuclideanSpace ℝ (Fin 1), ‖x‖ ^ 2 = (x 0) ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
  have hlog : (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.log (f x)) =
      fun x ↦ Real.log C + (-(x 0) ^ 2 / 2) := by
    ext x; dsimp only [f]
    rw [Real.log_mul hC_pos.ne' (Real.exp_pos _).ne', Real.log_exp, hnorm_sq]
  have hshift : ∀ (y : EuclideanSpace ℝ (Fin 1)) (t : ℝ),
      (y + t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = y 0 + t := fun y t ↦ by
    simp [EuclideanSpace.single]
  have hcp1 : coordPartialDeriv 0 (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.log (f x)) =
      fun y ↦ -y 0 := by
    ext y; rw [hlog, coordPartialDeriv_const_add, coordPartialDeriv_def]; simp_rw [hshift]
    have h1 : HasDerivAt (fun t : ℝ ↦ y 0 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (y 0)
    have h2 : HasDerivAt (fun t : ℝ ↦ (y 0 + t) ^ 2) (2 * (y 0 + 0) ^ (2 - 1) * 1) 0 := h1.pow 2
    have h3 : HasDerivAt (fun t : ℝ ↦ -(y 0 + t) ^ 2 / 2)
        (-(2 * (y 0 + 0) ^ (2 - 1) * 1) / 2) 0 := h2.neg.div_const 2
    exact (h3.congr_deriv (by ring)).deriv
  have hcp2 : ∀ y : EuclideanSpace ℝ (Fin 1),
      coordPartialDeriv 0 (coordPartialDeriv 0
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.log (f x))) y = -1 := by
    intro y; rw [hcp1, coordPartialDeriv_def]; simp_rw [hshift]
    have h1 : HasDerivAt (fun t : ℝ ↦ y 0 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (y 0)
    exact h1.neg.deriv
  have hgrad : ∀ y : EuclideanSpace ℝ (Fin 1), gradVec (fun x ↦ Real.log (f x)) y = -y :=
    fun y ↦ by ext i; fin_cases i; simp [gradVec_apply, hcp1]
  have hlap : ∀ y : EuclideanSpace ℝ (Fin 1), laplacian (fun x ↦ Real.log (f x)) y = -1 :=
    fun y ↦ by simp [laplacian_def, hcp2]
  have hhs : ∀ y : EuclideanSpace ℝ (Fin 1), hyvarinenScore f y = ‖y‖ ^ 2 - 2 := fun y ↦ by
    rw [hyvarinenScore_def, hlap, hgrad, norm_neg]; ring
  have hinner : ∀ y : EuclideanSpace ℝ (Fin 1),
      ⟪gradVec (fun x ↦ Real.log (f x)) y - (2 : ℝ) • gradVec (fun x ↦ Real.log (f x)) y,
        gradVec (fun x ↦ Real.log (f x)) y⟫ = -‖y‖ ^ 2 := fun y ↦ by
    rw [hgrad]
    have h1 : -y - (2 : ℝ) • -y = y := by ext i; simp; ring
    rw [h1, inner_neg_right, real_inner_self_eq_norm_sq]
  have hstd_eq : stdGaussian (EuclideanSpace ℝ (Fin 1)) = multivariateGaussian 0 1 :=
    ProbabilityTheory.multivariateGaussian_zero_one.symm
  have hsq_std : ∫ y : EuclideanSpace ℝ (Fin 1), ‖y‖ ^ 2 ∂(stdGaussian _) = 1 := by
    rw [hstd_eq]
    have h := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1) IsGaussian.memLp_two_id 0
    rw [sub_zero, integral_id_multivariateGaussian, norm_zero, sq, zero_mul, zero_add,
      TauCeti.Probability.covMatrix_multivariateGaussian _ Matrix.PosDef.one.posSemidef,
      Matrix.trace_one, Fintype.card_fin, Nat.cast_one] at h
    simpa only [sub_zero] using h
  have hsq_int : Integrable (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2) (stdGaussian _) :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp IsGaussian.memLp_two_id
  have hexp_hs : densityExpectedScore hyvarinenScore f f volume = -1 := by
    rw [← integral_withDensity_eq_densityExpectedScore hyvarinenScore f volume hf_meas
      (Filter.Eventually.of_forall fun y ↦ (hf_pos y).le), hwith]
    simp_rw [hhs]
    rw [integral_sub hsq_int (integrable_const _), hsq_std, integral_const, probReal_univ,
      one_smul]
    ring
  have hexp_rep : expectedHyvarinenScoreRepaired f f volume = -1 := by
    have h1 := integral_withDensity_eq_densityExpectedScore
      (fun h y ↦ ⟪gradVec (fun x ↦ Real.log (h x)) y -
        (2 : ℝ) • gradVec (fun x ↦ Real.log (h x)) y,
        gradVec (fun x ↦ Real.log (h x)) y⟫)
      f volume hf_meas (Filter.Eventually.of_forall fun y ↦ (hf_pos y).le)
    rw [densityExpectedScore_def, hwith] at h1
    rw [expectedHyvarinenScoreRepaired_def, ← h1]
    simp_rw [hinner]; rw [integral_neg, hsq_std]
  have hlit_gt : -1 < literalAppendixB6HyvarinenRHS f f volume := by
    have h1 := integral_withDensity_eq_densityExpectedScore
      (fun h y ↦ h y * ⟪gradVec (fun x ↦ Real.log (h x)) y -
        (2 : ℝ) • gradVec (fun x ↦ Real.log (h x)) y,
        gradVec (fun x ↦ Real.log (h x)) y⟫)
      f volume hf_meas (Filter.Eventually.of_forall fun y ↦ (hf_pos y).le)
    rw [densityExpectedScore_def, hwith] at h1
    rw [literalAppendixB6HyvarinenRHS_def, ← h1]
    have hpt : (fun y : EuclideanSpace ℝ (Fin 1) ↦ f y *
        ⟪gradVec (fun x ↦ Real.log (f x)) y - (2 : ℝ) • gradVec (fun x ↦ Real.log (f x)) y,
          gradVec (fun x ↦ Real.log (f x)) y⟫) = fun y ↦ -(f y * ‖y‖ ^ 2) := by
      ext y; rw [hinner]; ring
    rw [hpt, integral_neg]
    have hprod_int : Integrable
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ f y * ‖y‖ ^ 2) (stdGaussian _) := by
      refine (hsq_int.const_mul C).mono' (by dsimp only [f]; fun_prop)
        (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf_pos y).le (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hf_le_C y) (sq_nonneg _)
    have hle : ∫ y : EuclideanSpace ℝ (Fin 1), f y * ‖y‖ ^ 2 ∂(stdGaussian _) ≤ C := by
      calc ∫ y : EuclideanSpace ℝ (Fin 1), f y * ‖y‖ ^ 2 ∂(stdGaussian _)
          ≤ ∫ y : EuclideanSpace ℝ (Fin 1), C * ‖y‖ ^ 2 ∂(stdGaussian _) :=
            integral_mono hprod_int (hsq_int.const_mul C)
              (fun y ↦ mul_le_mul_of_nonneg_right (hf_le_C y) (sq_nonneg _))
        _ = C * ∫ y : EuclideanSpace ℝ (Fin 1), ‖y‖ ^ 2 ∂(stdGaussian _) :=
            integral_const_mul C _
        _ = C := by rw [hsq_std, mul_one]
    linarith
  refine ⟨f, f, hf_pos, hf_pos, hprob, hprob, hexp_hs.trans hexp_rep.symm, ?_⟩
  rw [hexp_hs]; exact hlit_gt.ne

end DensityBasedScoringRules

end Papers.arxiv_2407_00650
