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

public import PaperLib.InformationTheory.Entropy.Differential
public import Papers.arxiv_2407_00650.LocalDensityScores
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Norm-Based Density Scoring Rules and Measure-Level Strict Propriety on $\mathcal{L}_\alpha$

This module formalizes the quadratic, pseudospherical, and spherical density scoring rules, their
expected score identities, their $L^2$ and Hölder/AM–GM strict propriety theorems, and the
Radon–Nikodym measure-level $\mathcal{L}_\alpha(\mu)$ strict propriety theorems from Pic, Dombry,
Naveau, and Taillardat, *Proper Scoring Rules for Multivariate Probabilistic Forecasts based on
Aggregation and Transformation* (`arXiv:2407.00650v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_00650.quadraticDensityScore`,
  `Papers.arxiv_2407_00650.densityExpectedScore_quadraticDensityScore`,
  `Papers.arxiv_2407_00650.densityExpectedScore_quadraticDensityScore_sub_self`,
  `Papers.arxiv_2407_00650.densityExpectedScore_quadraticDensityScore_self_le`, and
  `Papers.arxiv_2407_00650.densityExpectedScore_quadraticDensityScore_eq_self_iff`.
* `Papers.arxiv_2407_00650.densityLpNorm`,
  `Papers.arxiv_2407_00650.pseudosphericalDensityScore`,
  `Papers.arxiv_2407_00650.sphericalDensityScore`,
  `Papers.arxiv_2407_00650.sphericalDensityScore_eq`,
  `Papers.arxiv_2407_00650.densityExpectedScore_pseudosphericalDensityScore`,
  `Papers.arxiv_2407_00650.densityExpectedScore_pseudosphericalDensityScore_self`,
  `Papers.arxiv_2407_00650.densityExpectedScore_pseudosphericalDensityScore_self_le`, and
  `Papers.arxiv_2407_00650.densityExpectedScore_pseudosphericalDensityScore_eq_self_iff`.
* `Papers.arxiv_2407_00650.acLpProbClass`, `Papers.arxiv_2407_00650.posLogAcProbClass`,
  `Papers.arxiv_2407_00650.logMeasureScore`,
  `Papers.arxiv_2407_00650.quadraticMeasureScore`,
  `Papers.arxiv_2407_00650.pseudosphericalMeasureScore`,
  `Papers.arxiv_2407_00650.isStrictlyProperScoringRule_quadraticMeasureScore`,
  `Papers.arxiv_2407_00650.isStrictlyProperScoringRule_pseudosphericalMeasureScore`,
  `Papers.arxiv_2407_00650.isStrictlyProperScoringRule_logMeasureScore_of_pos_integrable`,
  `Papers.arxiv_2407_00650.relDiffEntropy_eq_of_mem_posLogAcProbClass`,
  `Papers.arxiv_2407_00650.scoreEntropy_logMeasureScore_eq_toReal_relDiffEntropy`, and
  `Papers.arxiv_2407_00650.isStrictlyProperScoringRule_logMeasureScore_of_posLogAcProbClass`.

## Source correspondence

* Section 2.2 (lines 180–183, 194–205), Section 2.3 (lines 236–240, 248–254), Appendix A.10–A.11
  (lines 931–945), and Appendix B.7–B.8 (lines 1024–1038): `quadraticDensityScore`,
  `densityExpectedScore_quadraticDensityScore`,
  `densityExpectedScore_quadraticDensityScore_sub_self`,
  `densityExpectedScore_quadraticDensityScore_self_le`,
  `densityExpectedScore_quadraticDensityScore_eq_self_iff`, `densityLpNorm`,
  `pseudosphericalDensityScore`, `sphericalDensityScore`, `sphericalDensityScore_eq`,
  `densityExpectedScore_pseudosphericalDensityScore`,
  `densityExpectedScore_pseudosphericalDensityScore_self`,
  `densityExpectedScore_pseudosphericalDensityScore_self_le`,
  `densityExpectedScore_pseudosphericalDensityScore_eq_self_iff`, `acLpProbClass`,
  `posLogAcProbClass`, `logMeasureScore`, `quadraticMeasureScore`, `pseudosphericalMeasureScore`,
  `isStrictlyProperScoringRule_quadraticMeasureScore`,
  `isStrictlyProperScoringRule_pseudosphericalMeasureScore`,
  `isStrictlyProperScoringRule_logMeasureScore_of_pos_integrable`,
  `relDiffEntropy_eq_of_mem_posLogAcProbClass`,
  `scoreEntropy_logMeasureScore_eq_toReal_relDiffEntropy`,
  `isStrictlyProperScoringRule_logMeasureScore_of_posLogAcProbClass`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2407_00650

section NormDensityScoringRules

variable {E : Type*} [MeasurableSpace E]

/-! #### Quadratic Score (Sections 2.2 line 196, 2.3 line 250, Appendix A.10 & Appendix B.7) -/

/-- The quadratic density scoring rule:
$\mathrm{QuadS}(f, y) = \|f\|_2^2 - 2 f(y) = \int f(x)^2\,\mu(\mathrm{d}x) - 2 f(y)$. -/
noncomputable def quadraticDensityScore (μ : Measure E) (f : E → ℝ) (y : E) : ℝ :=
  (∫ x, (f x) ^ 2 ∂μ) - 2 * f y

/-- Unfolding lemma for `quadraticDensityScore`. -/
theorem quadraticDensityScore_def (μ : Measure E) (f : E → ℝ) (y : E) :
    quadraticDensityScore μ f y = (∫ x, (f x) ^ 2 ∂μ) - 2 * f y := by rfl

/-- Pointwise evaluation of `quadraticDensityScore`. -/
@[simp, grind =]
theorem quadraticDensityScore_apply (μ : Measure E) (f : E → ℝ) (y : E) :
    quadraticDensityScore μ f y = (∫ x, (f x) ^ 2 ∂μ) - 2 * f y := by rfl

/-- **Expected Quadratic Score Identity**:
$\mathbb{E}_G[\mathrm{QuadS}(F, Y)] = \|f\|_2^2 - 2\langle f, g \rangle$. -/
theorem densityExpectedScore_quadraticDensityScore {μ : Measure E} {f g : E → ℝ}
    (hg_int : Integrable g μ) (hg_prob : ∫ y, g y ∂μ = 1)
    (hfg_int : Integrable (fun y ↦ f y * g y) μ) :
    densityExpectedScore (quadraticDensityScore μ) f g μ =
      (∫ x, (f x) ^ 2 ∂μ) - 2 * ∫ y, f y * g y ∂μ := by
  rw [densityExpectedScore_def]; simp_rw [quadraticDensityScore_apply]
  have hpt : (fun y ↦ ((∫ x, (f x) ^ 2 ∂μ) - 2 * f y) * g y) =
      fun y ↦ (∫ x, (f x) ^ 2 ∂μ) * g y - 2 * (f y * g y) := by ext y; ring
  rw [hpt, integral_sub (hg_int.const_mul _) (hfg_int.const_mul 2), integral_const_mul, hg_prob,
    mul_one, integral_const_mul]

/-- Excess expected quadratic score identity:
$\mathbb{E}_G[\mathrm{QuadS}(F, Y)] - \mathbb{E}_G[\mathrm{QuadS}(G, Y)] = \|f - g\|_2^2$. -/
theorem densityExpectedScore_quadraticDensityScore_sub_self {μ : Measure E} {f g : E → ℝ}
    (hg_int : Integrable g μ) (hg_prob : ∫ y, g y ∂μ = 1)
    (hf2 : Integrable (fun x ↦ (f x) ^ 2) μ) (hg2 : Integrable (fun x ↦ (g x) ^ 2) μ)
    (hfg : Integrable (fun y ↦ f y * g y) μ) :
    densityExpectedScore (quadraticDensityScore μ) f g μ -
      densityExpectedScore (quadraticDensityScore μ) g g μ =
        ∫ x, (f x - g x) ^ 2 ∂μ := by
  have hgg : Integrable (fun y ↦ g y * g y) μ := by simpa only [← sq] using hg2
  rw [densityExpectedScore_quadraticDensityScore hg_int hg_prob hfg,
    densityExpectedScore_quadraticDensityScore hg_int hg_prob hgg]
  have hgg_eq : (∫ y, g y * g y ∂μ) = ∫ x, (g x) ^ 2 ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [sq])
  have h1 : (∫ x, (f x - g x) ^ 2 ∂μ) =
      ((∫ x, (f x) ^ 2 ∂μ) - 2 * ∫ y, f y * g y ∂μ) + ∫ x, (g x) ^ 2 ∂μ := by
    have hpt : (fun x ↦ (f x - g x) ^ 2) =
        fun x ↦ ((f x) ^ 2 - 2 * (f x * g x)) + (g x) ^ 2 := by ext x; ring
    rw [hpt, integral_add (f := fun x ↦ (f x) ^ 2 - 2 * (f x * g x)) (g := fun x ↦ (g x) ^ 2)
      (hf2.sub (hfg.const_mul 2)) hg2,
      integral_sub (f := fun x ↦ (f x) ^ 2) (g := fun x ↦ 2 * (f x * g x)) hf2
        (hfg.const_mul 2), integral_const_mul]
  rw [hgg_eq, h1]; ring

/-- **Propriety of the Quadratic Density Score**: `quadraticDensityScore μ` is minimized in
expectation under `g` when `f = g`. -/
theorem densityExpectedScore_quadraticDensityScore_self_le {μ : Measure E} {f g : E → ℝ}
    (hg_int : Integrable g μ) (hg_prob : ∫ y, g y ∂μ = 1)
    (hf2 : Integrable (fun x ↦ (f x) ^ 2) μ) (hg2 : Integrable (fun x ↦ (g x) ^ 2) μ)
    (hfg : Integrable (fun y ↦ f y * g y) μ) :
    densityExpectedScore (quadraticDensityScore μ) g g μ ≤
      densityExpectedScore (quadraticDensityScore μ) f g μ := by
  rw [← sub_nonneg, densityExpectedScore_quadraticDensityScore_sub_self hg_int hg_prob hf2 hg2
    hfg]
  exact integral_nonneg fun x ↦ sq_nonneg (f x - g x)

/-- **Strict Propriety of the Quadratic Density Score**: equality holds iff `f =ᵐ[μ] g`. -/
theorem densityExpectedScore_quadraticDensityScore_eq_self_iff {μ : Measure E} {f g : E → ℝ}
    (hg_int : Integrable g μ) (hg_prob : ∫ y, g y ∂μ = 1)
    (hf2 : Integrable (fun x ↦ (f x) ^ 2) μ) (hg2 : Integrable (fun x ↦ (g x) ^ 2) μ)
    (hfg : Integrable (fun y ↦ f y * g y) μ) :
    densityExpectedScore (quadraticDensityScore μ) g g μ =
      densityExpectedScore (quadraticDensityScore μ) f g μ ↔ f =ᵐ[μ] g := by
  have hdiff_int : Integrable (fun x ↦ (f x - g x) ^ 2) μ := by
    have hpt : (fun x ↦ (f x - g x) ^ 2) =
        fun x ↦ ((f x) ^ 2 - 2 * (f x * g x)) + (g x) ^ 2 := by ext x; ring
    rw [hpt]; exact (hf2.sub (hfg.const_mul 2)).add hg2
  rw [eq_comm, ← sub_eq_zero,
    densityExpectedScore_quadraticDensityScore_sub_self hg_int hg_prob hf2 hg2 hfg,
    integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (f x - g x)) hdiff_int]
  constructor
  · intro h; filter_upwards [h] with x hx; exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
  · intro h; filter_upwards [h] with x hx; simp [hx]

/-! #### Pseudospherical Score (Sections 2.2 line 202, 2.3 line 251, Appendix A.11 & B.8) -/

/-- The $L_\alpha$ norm functional
$\|f\|_\alpha = (\int f(x)^\alpha\,\mu(\mathrm{d}x))^{1/\alpha}$ of a density `f` with respect to
`μ`. -/
noncomputable def densityLpNorm (α : ℝ) (μ : Measure E) (f : E → ℝ) : ℝ :=
  (∫ x, (f x) ^ α ∂μ) ^ (1 / α)

/-- Unfolding lemma for `densityLpNorm`. -/
theorem densityLpNorm_def (α : ℝ) (μ : Measure E) (f : E → ℝ) :
    densityLpNorm α μ f = (∫ x, (f x) ^ α ∂μ) ^ (1 / α) := by rfl

/-- The pseudospherical density scoring rule of order $\alpha > 1$:
$\mathrm{PseudoS}_\alpha(f, y) = -f(y)^{\alpha - 1} / \|f\|_\alpha^{\alpha - 1}$. -/
noncomputable def pseudosphericalDensityScore (α : ℝ) (μ : Measure E) (f : E → ℝ) (y : E) : ℝ :=
  -(f y) ^ (α - 1) / (densityLpNorm α μ f) ^ (α - 1)

/-- Unfolding lemma for `pseudosphericalDensityScore`. -/
theorem pseudosphericalDensityScore_def (α : ℝ) (μ : Measure E) (f : E → ℝ) (y : E) :
    pseudosphericalDensityScore α μ f y =
      -(f y) ^ (α - 1) / (densityLpNorm α μ f) ^ (α - 1) := by rfl

/-- Pointwise evaluation of `pseudosphericalDensityScore`. -/
@[simp, grind =]
theorem pseudosphericalDensityScore_apply (α : ℝ) (μ : Measure E) (f : E → ℝ) (y : E) :
    pseudosphericalDensityScore α μ f y =
      -(f y) ^ (α - 1) / (densityLpNorm α μ f) ^ (α - 1) := by rfl

/-- The spherical density scoring rule ($\alpha = 2$ specialization). -/
noncomputable def sphericalDensityScore (μ : Measure E) (f : E → ℝ) (y : E) : ℝ :=
  pseudosphericalDensityScore 2 μ f y

/-- Unfolding lemma for `sphericalDensityScore`. -/
theorem sphericalDensityScore_def (μ : Measure E) (f : E → ℝ) (y : E) :
    sphericalDensityScore μ f y = pseudosphericalDensityScore 2 μ f y := by rfl

/-- At $\alpha = 2$, `sphericalDensityScore` reduces to
$-f(y) / \sqrt{\int f(x)^2\,\mu(\mathrm{d}x)}$. -/
theorem sphericalDensityScore_eq (μ : Measure E) (f : E → ℝ) (y : E) :
    sphericalDensityScore μ f y = -f y / Real.sqrt (∫ x, (f x) ^ 2 ∂μ) := by
  rw [sphericalDensityScore_def, pseudosphericalDensityScore_def, densityLpNorm_def]
  have h21 : (2 : ℝ) - 1 = 1 := by norm_num
  rw [h21, Real.rpow_one, Real.rpow_one, Real.sqrt_eq_rpow]; congr 2
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ Real.rpow_two (f x))

/-- **Expected Pseudospherical Score Identity**:
$\mathbb{E}_G[\mathrm{PseudoS}_\alpha(F, Y)] =
-\langle f^{\alpha - 1}, g \rangle / \|f\|_\alpha^{\alpha - 1}$. -/
theorem densityExpectedScore_pseudosphericalDensityScore (α : ℝ) (μ : Measure E) (f g : E → ℝ) :
    densityExpectedScore (pseudosphericalDensityScore α μ) f g μ =
      -(∫ y, (f y) ^ (α - 1) * g y ∂μ) / (densityLpNorm α μ f) ^ (α - 1) := by
  rw [densityExpectedScore_def]; simp_rw [pseudosphericalDensityScore_apply]
  have hpt : (fun y ↦ -(f y) ^ (α - 1) / (densityLpNorm α μ f) ^ (α - 1) * g y) =
      fun y ↦ -((f y) ^ (α - 1) * g y) / (densityLpNorm α μ f) ^ (α - 1) := by ext y; ring
  rw [hpt, integral_div, integral_neg]

/-- Self-expected pseudospherical score (entropy) for $\alpha > 0$:
$\mathbb{E}_G[\mathrm{PseudoS}_\alpha(G, Y)] = -\|g\|_\alpha$. -/
theorem densityExpectedScore_pseudosphericalDensityScore_self {α : ℝ} (hα : 0 < α)
    {μ : Measure E} {g : E → ℝ} (hg_nonneg : ∀ᵐ y ∂μ, 0 ≤ g y)
    (hg_pos : 0 < ∫ y, (g y) ^ α ∂μ) :
    densityExpectedScore (pseudosphericalDensityScore α μ) g g μ = -densityLpNorm α μ g := by
  rw [densityExpectedScore_pseudosphericalDensityScore]
  have hprod : (∫ y, (g y) ^ (α - 1) * g y ∂μ) = ∫ y, (g y) ^ α ∂μ := by
    refine integral_congr_ae (hg_nonneg.mono fun y hy ↦ ?_)
    dsimp only
    rcases hy.eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero, Real.zero_rpow hα.ne']
    · rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
  rw [hprod, densityLpNorm_def, ← Real.rpow_mul hg_pos.le, neg_div]; congr 1
  nth_rw 1 [← Real.rpow_one (∫ y, (g y) ^ α ∂μ)]
  rw [← Real.rpow_sub hg_pos]; congr 1
  field_simp [hα.ne']; ring

private theorem integrable_rpow_of_memLp_nonneg {α : ℝ} (hα0 : 0 < α) {μ : Measure E}
    {h : E → ℝ} (hh_nn : ∀ᵐ y ∂μ, 0 ≤ h y) (hh_mem : MemLp h (ENNReal.ofReal α) μ) :
    Integrable (fun y ↦ (h y) ^ α) μ := by
  have h0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα0).ne'
  have htop : ENNReal.ofReal α ≠ ∞ := ENNReal.ofReal_ne_top
  have hnorm : Integrable (fun y ↦ ‖h y‖ ^ α) μ := by
    simpa [ENNReal.toReal_ofReal hα0.le] using hh_mem.integrable_norm_rpow h0 htop
  refine hnorm.congr (hh_nn.mono fun y hy ↦ ?_)
  dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg hy]

/-- **Propriety of the Pseudospherical Density Score via Hölder's Inequality**: for $\alpha > 1$
and nonnegative densities `f, g ∈ L_α(μ)` with positive $L_\alpha$ integrals,
`densityExpectedScore (pseudosphericalDensityScore α μ)` is minimized at `f = g`. -/
theorem densityExpectedScore_pseudosphericalDensityScore_self_le {α : ℝ} (hα : 1 < α)
    {μ : Measure E} {f g : E → ℝ}
    (hf_nonneg : ∀ᵐ y ∂μ, 0 ≤ f y) (hg_nonneg : ∀ᵐ y ∂μ, 0 ≤ g y)
    (hf_mem : MemLp f (ENNReal.ofReal α) μ) (hg_mem : MemLp g (ENNReal.ofReal α) μ)
    (hf_pos : 0 < ∫ y, (f y) ^ α ∂μ) (hg_pos : 0 < ∫ y, (g y) ^ α ∂μ) :
    densityExpectedScore (pseudosphericalDensityScore α μ) g g μ ≤
      densityExpectedScore (pseudosphericalDensityScore α μ) f g μ := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  let p : ℝ := α / (α - 1)
  have hp1 : 1 < p := by dsimp only [p]; rw [one_lt_div hα1]; linarith
  have hpq : p.HolderConjugate α := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp1, ?_⟩
    dsimp only [p]; field_simp [hα0.ne', hα1.ne']; ring
  have hF_nonneg : 0 ≤ᵐ[μ] fun y ↦ (f y) ^ (α - 1) :=
    hf_nonneg.mono fun y hy ↦ Real.rpow_nonneg hy _
  have hF_rpow : (fun y ↦ ((f y) ^ (α - 1)) ^ p) =ᵐ[μ] fun y ↦ (f y) ^ α := by
    refine hf_nonneg.mono fun y hy ↦ ?_
    dsimp only [p]; rw [← Real.rpow_mul hy, mul_div_cancel₀ _ hα1.ne']
  have hF_mem : MemLp (fun y ↦ (f y) ^ (α - 1)) (ENNReal.ofReal p) μ := by
    have h1 := hf_mem.norm_rpow_div (ENNReal.ofReal (α - 1))
    rw [ENNReal.toReal_ofReal hα1.le, ← ENNReal.ofReal_div_of_pos hα1] at h1
    exact h1.ae_eq (hf_nonneg.mono fun y hy ↦ by
      dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg hy])
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq hF_nonneg hg_nonneg hF_mem hg_mem
  have hLp_F : (∫ y, ((f y) ^ (α - 1)) ^ p ∂μ) ^ (1 / p) =
      (densityLpNorm α μ f) ^ (α - 1) := by
    rw [integral_congr_ae hF_rpow, densityLpNorm_def, ← Real.rpow_mul hf_pos.le]
    congr 1; dsimp only [p]; field_simp [hα0.ne', hα1.ne']
  rw [hLp_F, ← densityLpNorm_def α μ g] at hholder
  have hden_pos : 0 < (densityLpNorm α μ f) ^ (α - 1) :=
    Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hf_pos _) _
  have hdiv := (div_le_iff₀' hden_pos).mpr hholder
  rw [densityExpectedScore_pseudosphericalDensityScore_self hα0 hg_nonneg hg_pos,
    densityExpectedScore_pseudosphericalDensityScore, neg_div]
  linarith

/-- **Strict Propriety of the Pseudospherical Density Score**: for $\alpha > 1$ and nonnegative
integrable densities `f, g ∈ L_α(μ)` with equal positive total mass, equality in
`densityExpectedScore_pseudosphericalDensityScore_self_le` holds iff `f =ᵐ[μ] g`. -/
theorem densityExpectedScore_pseudosphericalDensityScore_eq_self_iff {α : ℝ} (hα : 1 < α)
    {μ : Measure E} {f g : E → ℝ}
    (hf_nonneg : ∀ᵐ y ∂μ, 0 ≤ f y) (hg_nonneg : ∀ᵐ y ∂μ, 0 ≤ g y)
    (hf_mem : MemLp f (ENNReal.ofReal α) μ) (hg_mem : MemLp g (ENNReal.ofReal α) μ)
    (hf_pos : 0 < ∫ y, (f y) ^ α ∂μ) (hg_pos : 0 < ∫ y, (g y) ^ α ∂μ)
    (hmass : ∫ y, f y ∂μ = ∫ y, g y ∂μ) (hg_mass_pos : 0 < ∫ y, g y ∂μ) :
    densityExpectedScore (pseudosphericalDensityScore α μ) g g μ =
      densityExpectedScore (pseudosphericalDensityScore α μ) f g μ ↔ f =ᵐ[μ] g := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  constructor
  · intro hEq
    let Nf : ℝ := densityLpNorm α μ f
    let Ng : ℝ := densityLpNorm α μ g
    have hNf_pos : 0 < Nf := Real.rpow_pos_of_pos hf_pos _
    have hNg_pos : 0 < Ng := Real.rpow_pos_of_pos hg_pos _
    have hNf_pow : Nf ^ α = ∫ x, (f x) ^ α ∂μ := by
      dsimp only [Nf]
      rw [densityLpNorm_def, ← Real.rpow_mul hf_pos.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
    have hNg_pow : Ng ^ α = ∫ x, (g x) ^ α ∂μ := by
      dsimp only [Ng]
      rw [densityLpNorm_def, ← Real.rpow_mul hg_pos.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
    have hNf_α1_pos : 0 < Nf ^ (α - 1) := Real.rpow_pos_of_pos hNf_pos _
    rw [densityExpectedScore_pseudosphericalDensityScore_self hα0 hg_nonneg hg_pos,
      densityExpectedScore_pseudosphericalDensityScore, neg_div] at hEq
    change -Ng = -((∫ y, (f y) ^ (α - 1) * g y ∂μ) / Nf ^ (α - 1)) at hEq
    have hcross_val : ∫ y, (f y) ^ (α - 1) * g y ∂μ = Nf ^ (α - 1) * Ng := by
      have h1 : (∫ y, (f y) ^ (α - 1) * g y ∂μ) / Nf ^ (α - 1) = Ng := by linarith
      rw [(div_eq_iff hNf_α1_pos.ne').mp h1, mul_comm]
    let w₁ : ℝ := (α - 1) / α
    let w₂ : ℝ := 1 / α
    have hw₁ : 0 < w₁ := div_pos hα1 hα0
    have hw₂ : 0 < w₂ := div_pos zero_lt_one hα0
    have hw_sum : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; field_simp [hα0.ne']; ring
    let A : E → ℝ := fun y ↦ (f y) ^ α / Nf ^ α
    let B : E → ℝ := fun y ↦ (g y) ^ α / Ng ^ α
    let P : E → ℝ := fun y ↦ ((f y) ^ (α - 1) * g y) / (Nf ^ (α - 1) * Ng)
    have hA_int : Integrable A μ :=
      (integrable_rpow_of_memLp_nonneg hα0 hf_nonneg hf_mem).div_const (Nf ^ α)
    have hB_int : Integrable B μ :=
      (integrable_rpow_of_memLp_nonneg hα0 hg_nonneg hg_mem).div_const (Ng ^ α)
    have hA_one : ∫ y, A y ∂μ = 1 := by
      dsimp only [A]; rw [integral_div, ← hNf_pow, div_self (Real.rpow_pos_of_pos hNf_pos _).ne']
    have hB_one : ∫ y, B y ∂μ = 1 := by
      dsimp only [B]; rw [integral_div, ← hNg_pow, div_self (Real.rpow_pos_of_pos hNg_pos _).ne']
    have hP_geom : ∀ᵐ y ∂μ,
        0 ≤ A y ∧ 0 ≤ B y ∧ P y = (A y) ^ w₁ * (B y) ^ w₂ ∧
          P y ≤ w₁ * A y + w₂ * B y := by
      filter_upwards [hf_nonneg, hg_nonneg] with y hfy hgy
      have hAy : 0 ≤ A y := div_nonneg (Real.rpow_nonneg hfy _) (Real.rpow_nonneg hNf_pos.le _)
      have hBy : 0 ≤ B y := div_nonneg (Real.rpow_nonneg hgy _) (Real.rpow_nonneg hNg_pos.le _)
      have hAw : (A y) ^ w₁ = (f y) ^ (α - 1) / Nf ^ (α - 1) := by
        dsimp only [A, w₁]
        rw [Real.div_rpow (Real.rpow_nonneg hfy _) (Real.rpow_nonneg hNf_pos.le _),
          ← Real.rpow_mul hfy, ← Real.rpow_mul hNf_pos.le, mul_div_cancel₀ _ hα0.ne']
      have hBw : (B y) ^ w₂ = g y / Ng := by
        dsimp only [B, w₂]
        rw [Real.div_rpow (Real.rpow_nonneg hgy _) (Real.rpow_nonneg hNg_pos.le _),
          ← Real.rpow_mul hgy, ← Real.rpow_mul hNg_pos.le, mul_one_div_cancel hα0.ne',
          Real.rpow_one, Real.rpow_one]
      have hPeq : P y = (A y) ^ w₁ * (B y) ^ w₂ := by
        rw [hAw, hBw]; dsimp only [P]; rw [div_mul_div_comm]
      refine ⟨hAy, hBy, hPeq, ?_⟩
      rw [hPeq]
      exact Real.geom_mean_le_arith_mean2_weighted hw₁.le hw₂.le hAy hBy hw_sum
    have hF_meas : AEStronglyMeasurable (fun y ↦ (f y) ^ (α - 1)) μ := by
      have h1 := (hf_mem.norm_rpow_div (ENNReal.ofReal (α - 1))).aestronglyMeasurable
      rw [ENNReal.toReal_ofReal hα1.le] at h1
      exact h1.congr (hf_nonneg.mono fun y hy ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg hy])
    have hP_meas : AEStronglyMeasurable P μ :=
      ((hF_meas.mul hg_mem.aestronglyMeasurable).mul_const (Nf ^ (α - 1) * Ng)⁻¹).congr
        (Filter.Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
    have hP_int : Integrable P μ := by
      refine ((hA_int.const_mul w₁).add (hB_int.const_mul w₂)).mono' hP_meas ?_
      filter_upwards [hf_nonneg, hg_nonneg, hP_geom] with y hfy hgy hPy
      have hPnn : 0 ≤ P y := div_nonneg
        (mul_nonneg (Real.rpow_nonneg hfy _) hgy)
        (mul_nonneg hNf_α1_pos.le hNg_pos.le)
      rw [Real.norm_eq_abs, abs_of_nonneg hPnn]
      exact hPy.2.2.2
    let Y : E → ℝ := fun y ↦ (w₁ * A y + w₂ * B y) - P y
    have hY_int : Integrable Y μ := ((hA_int.const_mul w₁).add (hB_int.const_mul w₂)).sub hP_int
    have hY_nn : 0 ≤ᵐ[μ] Y := hP_geom.mono fun y hy ↦ sub_nonneg.mpr hy.2.2.2
    have hY_zero : ∫ y, Y y ∂μ = 0 := by
      dsimp only [Y]
      rw [integral_sub (f := fun y ↦ w₁ * A y + w₂ * B y) (g := P)
          ((hA_int.const_mul w₁).add (hB_int.const_mul w₂)) hP_int,
        integral_add (f := fun y ↦ w₁ * A y) (g := fun y ↦ w₂ * B y)
          (hA_int.const_mul w₁) (hB_int.const_mul w₂),
        integral_const_mul, integral_const_mul, hA_one, hB_one]
      dsimp only [P]
      rw [integral_div, hcross_val, div_self (mul_pos hNf_α1_pos hNg_pos).ne']
      linarith [hw_sum]
    have hY_ae : Y =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hY_nn hY_int).mp hY_zero
    have hratio : f =ᵐ[μ] fun y ↦ (Nf / Ng) * g y := by
      filter_upwards [hf_nonneg, hg_nonneg, hP_geom, hY_ae] with y hfy hgy hPy hYy
      dsimp only [Y, Pi.zero_apply] at hYy
      have hAB_eq : A y = B y := by
        have heq_gm : (A y) ^ w₁ * (B y) ^ w₂ = w₁ * A y + w₂ * B y := by
          linarith [hPy.2.2.1]
        exact (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hw₁ hw₂ hPy.1 hPy.2.1 hw_sum).mp
          heq_gm
      have hdiv_α : (f y / Nf) ^ α = (g y / Ng) ^ α := by
        dsimp only [A, B] at hAB_eq
        rwa [Real.div_rpow hfy hNf_pos.le, Real.div_rpow hgy hNg_pos.le]
      have hdiv_eq : f y / Nf = g y / Ng := by
        have h1 := congr_arg (fun t : ℝ ↦ t ^ (1 / α)) hdiv_α
        rwa [← Real.rpow_mul (div_nonneg hfy hNf_pos.le),
          ← Real.rpow_mul (div_nonneg hgy hNg_pos.le),
          mul_one_div_cancel hα0.ne', Real.rpow_one, Real.rpow_one] at h1
      calc f y = Nf * (f y / Nf) := by rw [mul_div_cancel₀ _ hNf_pos.ne']
        _ = Nf * (g y / Ng) := by rw [hdiv_eq]
        _ = (Nf / Ng) * g y := by ring
    have hscale : Nf / Ng = 1 := by
      have hint_eq := integral_congr_ae hratio
      rw [integral_const_mul, hmass] at hint_eq
      exact mul_right_cancel₀ hg_mass_pos.ne' (by linarith)
    filter_upwards [hratio] with y hy
    rw [hy, hscale, one_mul]
  · intro hfg
    have hnorm_eq : densityLpNorm α μ f = densityLpNorm α μ g := by
      rw [densityLpNorm_def, densityLpNorm_def]
      congr 1
      exact integral_congr_ae (hfg.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [densityExpectedScore_pseudosphericalDensityScore,
      densityExpectedScore_pseudosphericalDensityScore, hnorm_eq]
    congr 2
    exact integral_congr_ae (hfg.mono fun y hy ↦ by dsimp only; rw [hy])

/-! #### Measure-Level $\mathcal{L}_\alpha$ Classes and Strict Propriety Bridges -/

/-- The class $\mathcal{L}_\alpha(\mu)$ of probability measures `F` on `E` that are absolutely
continuous with respect to `μ` and whose Radon–Nikodym density `(F.rnDeriv μ ·).toReal` belongs to
$L_\alpha(\mu)$. -/
def acLpProbClass (α : ℝ) (μ : Measure E) : Set (Measure E) :=
  {F : Measure E | IsProbabilityMeasure F ∧ F ≪ μ ∧
    MemLp (fun x ↦ (F.rnDeriv μ x).toReal) (ENNReal.ofReal α) μ}

/-- Unfolding lemma for `acLpProbClass`. -/
theorem acLpProbClass_def (α : ℝ) (μ : Measure E) :
    acLpProbClass α μ = {F : Measure E | IsProbabilityMeasure F ∧ F ≪ μ ∧
      MemLp (fun x ↦ (F.rnDeriv μ x).toReal) (ENNReal.ofReal α) μ} := by rfl

/-- Membership characterization for `acLpProbClass`. -/
@[simp, grind =]
theorem mem_acLpProbClass_iff {α : ℝ} {μ : Measure E} {F : Measure E} :
    F ∈ acLpProbClass α μ ↔ IsProbabilityMeasure F ∧ F ≪ μ ∧
      MemLp (fun x ↦ (F.rnDeriv μ x).toReal) (ENNReal.ofReal α) μ := Iff.rfl

/-- The class of probability measures `F ≪ μ` with `μ`-a.e. strictly positive Radon–Nikodym
density and finite differential entropy integrability. -/
def posLogAcProbClass (μ : Measure E) : Set (Measure E) :=
  {F : Measure E | IsProbabilityMeasure F ∧ F ≪ μ ∧
    (∀ᵐ x ∂μ, 0 < (F.rnDeriv μ x).toReal) ∧
    Integrable (fun x ↦ (F.rnDeriv μ x).toReal * Real.log ((F.rnDeriv μ x).toReal)) μ}

/-- Unfolding lemma for `posLogAcProbClass`. -/
theorem posLogAcProbClass_def (μ : Measure E) :
    posLogAcProbClass μ = {F : Measure E | IsProbabilityMeasure F ∧ F ≪ μ ∧
      (∀ᵐ x ∂μ, 0 < (F.rnDeriv μ x).toReal) ∧
      Integrable (fun x ↦ (F.rnDeriv μ x).toReal * Real.log ((F.rnDeriv μ x).toReal)) μ} := by
  rfl

/-- Membership characterization for `posLogAcProbClass`. -/
@[simp, grind =]
theorem mem_posLogAcProbClass_iff {μ : Measure E} {F : Measure E} :
    F ∈ posLogAcProbClass μ ↔ IsProbabilityMeasure F ∧ F ≪ μ ∧
      (∀ᵐ x ∂μ, 0 < (F.rnDeriv μ x).toReal) ∧
      Integrable (fun x ↦ (F.rnDeriv μ x).toReal * Real.log ((F.rnDeriv μ x).toReal)) μ :=
  Iff.rfl

/-- Measure-level logarithmic scoring rule evaluated on the Radon–Nikodym density
`(F.rnDeriv μ ·).toReal`. -/
noncomputable def logMeasureScore (μ : Measure E) (F : Measure E) (y : E) : ℝ :=
  logDensityScore (fun x ↦ (F.rnDeriv μ x).toReal) y

/-- Unfolding lemma for `logMeasureScore`. -/
theorem logMeasureScore_def (μ : Measure E) (F : Measure E) (y : E) :
    logMeasureScore μ F y = logDensityScore (fun x ↦ (F.rnDeriv μ x).toReal) y := by rfl

/-- Pointwise evaluation of `logMeasureScore`. -/
@[simp, grind =]
theorem logMeasureScore_apply (μ : Measure E) (F : Measure E) (y : E) :
    logMeasureScore μ F y = -Real.log ((F.rnDeriv μ y).toReal) := by
  rw [logMeasureScore_def, logDensityScore_apply]

/-- Measure-level quadratic scoring rule evaluated on the Radon–Nikodym density
`(F.rnDeriv μ ·).toReal`. -/
noncomputable def quadraticMeasureScore (μ : Measure E) (F : Measure E) (y : E) : ℝ :=
  quadraticDensityScore μ (fun x ↦ (F.rnDeriv μ x).toReal) y

/-- Unfolding lemma for `quadraticMeasureScore`. -/
theorem quadraticMeasureScore_def (μ : Measure E) (F : Measure E) (y : E) :
    quadraticMeasureScore μ F y =
      quadraticDensityScore μ (fun x ↦ (F.rnDeriv μ x).toReal) y := by rfl

/-- Pointwise evaluation of `quadraticMeasureScore`. -/
@[simp, grind =]
theorem quadraticMeasureScore_apply (μ : Measure E) (F : Measure E) (y : E) :
    quadraticMeasureScore μ F y =
      quadraticDensityScore μ (fun x ↦ (F.rnDeriv μ x).toReal) y := by rfl

/-- Measure-level pseudospherical scoring rule of order `α` evaluated on the Radon–Nikodym density
`(F.rnDeriv μ ·).toReal`. -/
noncomputable def pseudosphericalMeasureScore (α : ℝ) (μ : Measure E) (F : Measure E)
    (y : E) : ℝ :=
  pseudosphericalDensityScore α μ (fun x ↦ (F.rnDeriv μ x).toReal) y

/-- Unfolding lemma for `pseudosphericalMeasureScore`. -/
theorem pseudosphericalMeasureScore_def (α : ℝ) (μ : Measure E) (F : Measure E) (y : E) :
    pseudosphericalMeasureScore α μ F y =
      pseudosphericalDensityScore α μ (fun x ↦ (F.rnDeriv μ x).toReal) y := by rfl

/-- Pointwise evaluation of `pseudosphericalMeasureScore`. -/
@[simp, grind =]
theorem pseudosphericalMeasureScore_apply (α : ℝ) (μ : Measure E) (F : Measure E) (y : E) :
    pseudosphericalMeasureScore α μ F y =
      pseudosphericalDensityScore α μ (fun x ↦ (F.rnDeriv μ x).toReal) y := by rfl

private theorem withDensity_ofReal_toReal_rnDeriv {μ : Measure E} [SigmaFinite μ]
    {F : Measure E} [IsProbabilityMeasure F] (hF_ac : F ≪ μ) :
    μ.withDensity (fun x ↦ ENNReal.ofReal ((F.rnDeriv μ x).toReal)) = F := by
  have hae : (fun x ↦ ENNReal.ofReal ((F.rnDeriv μ x).toReal)) =ᵐ[μ] F.rnDeriv μ := by
    filter_upwards [Measure.rnDeriv_lt_top F μ] with x hx
    exact ENNReal.ofReal_toReal hx.ne
  exact (withDensity_congr_ae hae).trans (Measure.withDensity_rnDeriv_eq F μ hF_ac)

private theorem integrable_and_integral_toReal_rnDeriv {μ : Measure E} [SigmaFinite μ]
    {F : Measure E} [IsProbabilityMeasure F] (hF_ac : F ≪ μ) :
    Integrable (fun x ↦ (F.rnDeriv μ x).toReal) μ ∧
      ∫ x, (F.rnDeriv μ x).toReal ∂μ = 1 := by
  have hlt : ∫⁻ x, F.rnDeriv μ x ∂μ ≠ ∞ := by
    have huniv : (μ.withDensity (F.rnDeriv μ)) Set.univ = ∫⁻ x, F.rnDeriv μ x ∂μ := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← huniv, Measure.withDensity_rnDeriv_eq F μ hF_ac, measure_univ]
    exact ENNReal.one_ne_top
  have hint : Integrable (fun x ↦ (F.rnDeriv μ x).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv F μ).aemeasurable hlt
  have hmass : ∫ x, (F.rnDeriv μ x).toReal ∂μ = 1 := by
    have h1 := integral_withDensity_eq_densityExpectedScore (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ 0) μ
      (Measure.measurable_rnDeriv F μ).ennreal_toReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    rw [withDensity_ofReal_toReal_rnDeriv hF_ac, integral_const, probReal_univ, one_smul,
      densityExpectedScore_def] at h1
    simpa only [one_mul] using h1.symm
  exact ⟨hint, hmass⟩

private theorem integrable_rnDeriv_measure_iff {μ : Measure E} [SigmaFinite μ]
    {G : Measure E} [IsProbabilityMeasure G] (hG_ac : G ≪ μ) {h : E → ℝ} :
    Integrable h G ↔ Integrable (fun y ↦ h y * (G.rnDeriv μ y).toReal) μ := by
  nth_rw 1 [← Measure.withDensity_rnDeriv_eq G μ hG_ac]
  exact MeasureTheory.integrable_withDensity_iff
    (Measure.measurable_rnDeriv G μ) (Measure.rnDeriv_lt_top G μ)

private theorem expectedScore_rnDeriv_eq_densityExpectedScore {μ : Measure E} [SigmaFinite μ]
    (S : (E → ℝ) → E → ℝ) (F : Measure E) {G : Measure E} [IsProbabilityMeasure G]
    (hG_ac : G ≪ μ) :
    expectedScore (fun H y ↦ S (fun x ↦ (H.rnDeriv μ x).toReal) y) F G =
      densityExpectedScore S (fun x ↦ (F.rnDeriv μ x).toReal)
        (fun x ↦ (G.rnDeriv μ x).toReal) μ := by
  rw [expectedScore_def]
  nth_rw 1 [← withDensity_ofReal_toReal_rnDeriv hG_ac]
  exact integral_withDensity_eq_densityExpectedScore S _ μ
    (Measure.measurable_rnDeriv G μ).ennreal_toReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)

private theorem eq_of_rnDeriv_toReal_ae_eq {μ : Measure E} [SigmaFinite μ]
    {F G : Measure E} [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF_ac : F ≪ μ) (hG_ac : G ≪ μ)
    (hae : (fun x ↦ (F.rnDeriv μ x).toReal) =ᵐ[μ] fun x ↦ (G.rnDeriv μ x).toReal) :
    F = G := by
  rw [← withDensity_ofReal_toReal_rnDeriv hF_ac, ← withDensity_ofReal_toReal_rnDeriv hG_ac]
  exact withDensity_congr_ae (hae.mono fun _ hx ↦ congr_arg ENNReal.ofReal hx)

/-- **Strict Propriety of the Measure-Level Quadratic Score on $\mathcal{L}_2(\mu)$**: for any
$\sigma$-finite reference measure `μ`, `quadraticMeasureScore μ` is strictly proper relative to
`acLpProbClass 2 μ`. -/
theorem isStrictlyProperScoringRule_quadraticMeasureScore (μ : Measure E) [SigmaFinite μ] :
    IsStrictlyProperScoringRule (quadraticMeasureScore μ) (acLpProbClass 2 μ) := by
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hquad_aux : ∀ {F G : Measure E}, F ∈ acLpProbClass 2 μ → G ∈ acLpProbClass 2 μ →
      Integrable (fun x ↦ ((F.rnDeriv μ x).toReal) ^ 2) μ ∧
      Integrable (fun x ↦ ((G.rnDeriv μ x).toReal) ^ 2) μ ∧
      Integrable (fun y ↦ (F.rnDeriv μ y).toReal * (G.rnDeriv μ y).toReal) μ := by
    intro F G hF hG
    have hf_mem : MemLp (fun x ↦ (F.rnDeriv μ x).toReal) 2 μ := h2 ▸ hF.2.2
    have hg_mem : MemLp (fun x ↦ (G.rnDeriv μ x).toReal) 2 μ := h2 ▸ hG.2.2
    have hf2 := hf_mem.integrable_sq
    have hg2 := hg_mem.integrable_sq
    have hfg : Integrable (fun y ↦ (F.rnDeriv μ y).toReal * (G.rnDeriv μ y).toReal) μ := by
      refine ((hf2.add hg2).const_mul (1 / 2 : ℝ)).mono'
        ((Measure.measurable_rnDeriv F μ).ennreal_toReal.mul
          (Measure.measurable_rnDeriv G μ).ennreal_toReal).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg ((F.rnDeriv μ y).toReal - (G.rnDeriv μ y).toReal)]
    exact ⟨hf2, hg2, hfg⟩
  refine ⟨⟨fun F hF G hG ↦ ?_, fun F hF G hG ↦ ?_⟩, fun F hF G hG ↦ ?_⟩
  · have : IsProbabilityMeasure G := hG.1
    obtain ⟨hg_int, _⟩ := integrable_and_integral_toReal_rnDeriv hG.2.1
    obtain ⟨_, _, hfg⟩ := hquad_aux hF hG
    rw [integrable_rnDeriv_measure_iff hG.2.1]
    simp_rw [quadraticMeasureScore_apply, quadraticDensityScore_apply]
    have hpt : (fun y ↦ ((∫ x, ((F.rnDeriv μ x).toReal) ^ 2 ∂μ) -
          2 * (F.rnDeriv μ y).toReal) * (G.rnDeriv μ y).toReal) =
        fun y ↦ (∫ x, ((F.rnDeriv μ x).toReal) ^ 2 ∂μ) * (G.rnDeriv μ y).toReal -
          2 * ((F.rnDeriv μ y).toReal * (G.rnDeriv μ y).toReal) := by ext y; ring
    rw [hpt]
    exact (hg_int.const_mul _).sub (hfg.const_mul 2)
  · have : IsProbabilityMeasure G := hG.1
    obtain ⟨hg_int, hg_prob⟩ := integrable_and_integral_toReal_rnDeriv hG.2.1
    obtain ⟨hf2, hg2, hfg⟩ := hquad_aux hF hG
    change expectedScore (fun H y ↦ quadraticDensityScore μ (fun x ↦ (H.rnDeriv μ x).toReal) y)
        G G ≤
      expectedScore (fun H y ↦ quadraticDensityScore μ (fun x ↦ (H.rnDeriv μ x).toReal) y) F G
    rw [expectedScore_rnDeriv_eq_densityExpectedScore _ G hG.2.1,
      expectedScore_rnDeriv_eq_densityExpectedScore _ F hG.2.1]
    exact densityExpectedScore_quadraticDensityScore_self_le hg_int hg_prob hf2 hg2 hfg
  · refine ⟨fun hEq ↦ ?_, fun hFG ↦ by rw [hFG]⟩
    have : IsProbabilityMeasure F := hF.1
    have : IsProbabilityMeasure G := hG.1
    obtain ⟨hg_int, hg_prob⟩ := integrable_and_integral_toReal_rnDeriv hG.2.1
    obtain ⟨hf2, hg2, hfg⟩ := hquad_aux hF hG
    change expectedScore (fun H y ↦ quadraticDensityScore μ (fun x ↦ (H.rnDeriv μ x).toReal) y)
        G G =
      expectedScore (fun H y ↦ quadraticDensityScore μ (fun x ↦ (H.rnDeriv μ x).toReal) y) F G
      at hEq
    rw [expectedScore_rnDeriv_eq_densityExpectedScore _ G hG.2.1,
      expectedScore_rnDeriv_eq_densityExpectedScore _ F hG.2.1,
      densityExpectedScore_quadraticDensityScore_eq_self_iff hg_int hg_prob hf2 hg2 hfg] at hEq
    exact eq_of_rnDeriv_toReal_ae_eq hF.2.1 hG.2.1 hEq

/-- **Strict Propriety of the Measure-Level Pseudospherical Score on $\mathcal{L}_\alpha(\mu)$**:
for any $\alpha > 1$ and $\sigma$-finite reference measure `μ`,
`pseudosphericalMeasureScore α μ` is strictly proper relative to `acLpProbClass α μ`. -/
theorem isStrictlyProperScoringRule_pseudosphericalMeasureScore {α : ℝ} (hα : 1 < α)
    (μ : Measure E) [SigmaFinite μ] :
    IsStrictlyProperScoringRule (pseudosphericalMeasureScore α μ) (acLpProbClass α μ) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hrpow_pos : ∀ {F : Measure E}, F ∈ acLpProbClass α μ →
      0 < ∫ x, ((F.rnDeriv μ x).toReal) ^ α ∂μ := by
    intro F hF
    have : IsProbabilityMeasure F := hF.1
    obtain ⟨_, hf_prob⟩ := integrable_and_integral_toReal_rnDeriv hF.2.1
    have hf_nn : ∀ x, 0 ≤ (F.rnDeriv μ x).toReal := fun _ ↦ ENNReal.toReal_nonneg
    have hf_rpow_int := integrable_rpow_of_memLp_nonneg hα0
      (Filter.Eventually.of_forall hf_nn) hF.2.2
    have hnn_int : 0 ≤ ∫ x, ((F.rnDeriv μ x).toReal) ^ α ∂μ :=
      integral_nonneg fun x ↦ Real.rpow_nonneg (hf_nn x) _
    rcases hnn_int.eq_or_lt with hzero | hpos
    · exfalso
      have hae0 := (integral_eq_zero_iff_of_nonneg
        (fun x ↦ Real.rpow_nonneg (hf_nn x) _) hf_rpow_int).mp hzero.symm
      have hf_ae0 : (fun x ↦ (F.rnDeriv μ x).toReal) =ᵐ[μ] fun _ ↦ 0 := by
        filter_upwards [hae0] with x hx
        dsimp only [Pi.zero_apply] at hx
        by_contra hne
        exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (hf_nn x) (Ne.symm hne)) α).ne' hx
      have h0 : ∫ x, (F.rnDeriv μ x).toReal ∂μ = 0 := by
        rw [integral_congr_ae hf_ae0, integral_zero]
      linarith
    · exact hpos
  refine ⟨⟨fun F hF G hG ↦ ?_, fun F hF G hG ↦ ?_⟩, fun F hF G hG ↦ ?_⟩
  · have : IsProbabilityMeasure G := hG.1
    rw [integrable_rnDeriv_measure_iff hG.2.1]
    simp_rw [pseudosphericalMeasureScore_apply, pseudosphericalDensityScore_apply]
    let f : E → ℝ := fun x ↦ (F.rnDeriv μ x).toReal
    let g : E → ℝ := fun x ↦ (G.rnDeriv μ x).toReal
    have hf_rpow := integrable_rpow_of_memLp_nonneg hα0
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) hF.2.2
    have hg_rpow := integrable_rpow_of_memLp_nonneg hα0
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) hG.2.2
    let w₁ : ℝ := (α - 1) / α
    let w₂ : ℝ := 1 / α
    have hw₁ : 0 ≤ w₁ := (div_pos hα1 hα0).le
    have hw₂ : 0 ≤ w₂ := (div_pos zero_lt_one hα0).le
    have hw_sum : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; field_simp [hα0.ne']; ring
    have hprod_int : Integrable (fun y ↦ (f y) ^ (α - 1) * g y) μ := by
      refine ((hf_rpow.const_mul w₁).add (hg_rpow.const_mul w₂)).mono'
        (((Measure.measurable_rnDeriv F μ).ennreal_toReal.pow_const (α - 1)).mul
          (Measure.measurable_rnDeriv G μ).ennreal_toReal).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y ↦ ?_)
      have hfy : 0 ≤ f y := ENNReal.toReal_nonneg
      have hgy : 0 ≤ g y := ENNReal.toReal_nonneg
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hfy _) hgy)]
      have hgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂
        (Real.rpow_nonneg hfy α) (Real.rpow_nonneg hgy α) hw_sum
      have h1 : ((f y) ^ α) ^ w₁ = (f y) ^ (α - 1) := by
        dsimp only [w₁]; rw [← Real.rpow_mul hfy, mul_div_cancel₀ _ hα0.ne']
      have h2 : ((g y) ^ α) ^ w₂ = g y := by
        dsimp only [w₂]; rw [← Real.rpow_mul hgy, mul_one_div_cancel hα0.ne', Real.rpow_one]
      rwa [h1, h2] at hgm
    have hpt : (fun y ↦ -(f y) ^ (α - 1) / (densityLpNorm α μ f) ^ (α - 1) * g y) =
        fun y ↦ -((f y) ^ (α - 1) * g y) / (densityLpNorm α μ f) ^ (α - 1) := by ext y; ring
    change Integrable (fun y ↦ -(f y) ^ (α - 1) / (densityLpNorm α μ f) ^ (α - 1) * g y) μ
    rw [hpt]
    exact hprod_int.neg.div_const _
  · have : IsProbabilityMeasure G := hG.1
    change expectedScore
        (fun H y ↦ pseudosphericalDensityScore α μ (fun x ↦ (H.rnDeriv μ x).toReal) y) G G ≤
      expectedScore
        (fun H y ↦ pseudosphericalDensityScore α μ (fun x ↦ (H.rnDeriv μ x).toReal) y) F G
    rw [expectedScore_rnDeriv_eq_densityExpectedScore _ G hG.2.1,
      expectedScore_rnDeriv_eq_densityExpectedScore _ F hG.2.1]
    exact densityExpectedScore_pseudosphericalDensityScore_self_le hα
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      hF.2.2 hG.2.2 (hrpow_pos hF) (hrpow_pos hG)
  · refine ⟨fun hEq ↦ ?_, fun hFG ↦ by rw [hFG]⟩
    have : IsProbabilityMeasure F := hF.1
    have : IsProbabilityMeasure G := hG.1
    obtain ⟨_, hf_prob⟩ := integrable_and_integral_toReal_rnDeriv hF.2.1
    obtain ⟨_, hg_prob⟩ := integrable_and_integral_toReal_rnDeriv hG.2.1
    change expectedScore
        (fun H y ↦ pseudosphericalDensityScore α μ (fun x ↦ (H.rnDeriv μ x).toReal) y) G G =
      expectedScore
        (fun H y ↦ pseudosphericalDensityScore α μ (fun x ↦ (H.rnDeriv μ x).toReal) y) F G
      at hEq
    rw [expectedScore_rnDeriv_eq_densityExpectedScore _ G hG.2.1,
      expectedScore_rnDeriv_eq_densityExpectedScore _ F hG.2.1,
      densityExpectedScore_pseudosphericalDensityScore_eq_self_iff hα
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
        hF.2.2 hG.2.2 (hrpow_pos hF) (hrpow_pos hG)
        (hf_prob.trans hg_prob.symm) (by linarith)] at hEq
    exact eq_of_rnDeriv_toReal_ae_eq hF.2.1 hG.2.1 hEq

/-- **Strict Propriety of the Measure-Level Logarithmic Score**: on any subclass `ℱ` of
`μ`-absolutely continuous probability measures with `μ`-a.e. positive Radon–Nikodym densities and
pairwise integrable cross-logarithms, `logMeasureScore μ` is strictly proper. -/
theorem isStrictlyProperScoringRule_logMeasureScore_of_pos_integrable
    (μ : Measure E) [SigmaFinite μ] {ℱ : Set (Measure E)}
    (hsub : ℱ ⊆ {F : Measure E | IsProbabilityMeasure F ∧ F ≪ μ ∧
      ∀ᵐ x ∂μ, 0 < (F.rnDeriv μ x).toReal})
    (hcross : ∀ F ∈ ℱ, ∀ G ∈ ℱ,
      Integrable (fun y ↦ (G.rnDeriv μ y).toReal * Real.log ((F.rnDeriv μ y).toReal)) μ) :
    IsStrictlyProperScoringRule (logMeasureScore μ) ℱ := by
  refine ⟨⟨fun F hF G hG ↦ ?_, fun F hF G hG ↦ ?_⟩, fun F hF G hG ↦ ?_⟩
  · have : IsProbabilityMeasure G := (hsub hG).1
    rw [integrable_rnDeriv_measure_iff (hsub hG).2.1]
    simp_rw [logMeasureScore_apply]
    have hpt : (fun y ↦ -Real.log ((F.rnDeriv μ y).toReal) * (G.rnDeriv μ y).toReal) =
        fun y ↦ -((G.rnDeriv μ y).toReal * Real.log ((F.rnDeriv μ y).toReal)) := by ext y; ring
    rw [hpt]
    exact (hcross F hF G hG).neg
  · have : IsProbabilityMeasure F := (hsub hF).1
    have : IsProbabilityMeasure G := (hsub hG).1
    obtain ⟨hf_int, hf_prob⟩ := integrable_and_integral_toReal_rnDeriv (hsub hF).2.1
    obtain ⟨hg_int, hg_prob⟩ := integrable_and_integral_toReal_rnDeriv (hsub hG).2.1
    change expectedScore (fun H y ↦ logDensityScore (fun x ↦ (H.rnDeriv μ x).toReal) y) G G ≤
      expectedScore (fun H y ↦ logDensityScore (fun x ↦ (H.rnDeriv μ x).toReal) y) F G
    rw [expectedScore_rnDeriv_eq_densityExpectedScore _ G (hsub hG).2.1,
      expectedScore_rnDeriv_eq_densityExpectedScore _ F (hsub hG).2.1]
    exact densityExpectedScore_logDensityScore_self_le
      (hsub hF).2.2 (hsub hG).2.2 hf_int hg_int
      (hcross G hG G hG) (hcross F hF G hG) (hf_prob.trans hg_prob.symm)
  · refine ⟨fun hEq ↦ ?_, fun hFG ↦ by rw [hFG]⟩
    have : IsProbabilityMeasure F := (hsub hF).1
    have : IsProbabilityMeasure G := (hsub hG).1
    obtain ⟨hf_int, hf_prob⟩ := integrable_and_integral_toReal_rnDeriv (hsub hF).2.1
    obtain ⟨hg_int, hg_prob⟩ := integrable_and_integral_toReal_rnDeriv (hsub hG).2.1
    change expectedScore (fun H y ↦ logDensityScore (fun x ↦ (H.rnDeriv μ x).toReal) y) G G =
      expectedScore (fun H y ↦ logDensityScore (fun x ↦ (H.rnDeriv μ x).toReal) y) F G at hEq
    rw [expectedScore_rnDeriv_eq_densityExpectedScore _ G (hsub hG).2.1,
      expectedScore_rnDeriv_eq_densityExpectedScore _ F (hsub hG).2.1,
      densityExpectedScore_logDensityScore_eq_self_iff
        (hsub hF).2.2 (hsub hG).2.2 hf_int hg_int
        (hcross G hG G hG) (hcross F hF G hG) (hf_prob.trans hg_prob.symm)] at hEq
    exact eq_of_rnDeriv_toReal_ae_eq (hsub hF).2.1 (hsub hG).2.1 hEq

/-- For `F ∈ posLogAcProbClass μ`, `InformationTheory.relDiffEntropy μ F` equals the finite
real differential entropy `-∫ x, (F.rnDeriv μ x).toReal * Real.log ((F.rnDeriv μ x).toReal) ∂μ`
and matches `scoreEntropy (logMeasureScore μ) F`. -/
theorem relDiffEntropy_eq_of_mem_posLogAcProbClass {μ F : Measure E}
    (hF : F ∈ posLogAcProbClass μ) :
    InformationTheory.relDiffEntropy μ F =
      ((-∫ x, (F.rnDeriv μ x).toReal * Real.log ((F.rnDeriv μ x).toReal) ∂μ : ℝ) : EReal) :=
  InformationTheory.relDiffEntropy_of_integrable hF.2.1 hF.2.2.2

/-- For `F ∈ posLogAcProbClass μ` against a `σ`-finite reference measure `μ`, the self-expected
logarithmic score equals `(InformationTheory.relDiffEntropy μ F).toReal`. -/
theorem scoreEntropy_logMeasureScore_eq_toReal_relDiffEntropy {μ F : Measure E} [SigmaFinite μ]
    (hF : F ∈ posLogAcProbClass μ) :
    scoreEntropy (logMeasureScore μ) F = (InformationTheory.relDiffEntropy μ F).toReal := by
  have : IsProbabilityMeasure F := hF.1
  rw [scoreEntropy_def]
  change expectedScore (fun H y ↦ logDensityScore (fun x ↦ (H.rnDeriv μ x).toReal) y) F F = _
  rw [expectedScore_rnDeriv_eq_densityExpectedScore _ F hF.2.1,
    densityExpectedScore_logDensityScore_self, shannonDiffEntropy_def,
    relDiffEntropy_eq_of_mem_posLogAcProbClass hF, EReal.toReal_coe]

/-- **Strict Propriety of the Measure-Level Logarithmic Score on `posLogAcProbClass`**:
on any subclass `ℱ ⊆ posLogAcProbClass μ` closed under pairwise cross-logarithmic integrability,
`logMeasureScore μ` is strictly proper. -/
theorem isStrictlyProperScoringRule_logMeasureScore_of_posLogAcProbClass
    (μ : Measure E) [SigmaFinite μ] {ℱ : Set (Measure E)}
    (hsub : ℱ ⊆ posLogAcProbClass μ)
    (hcross : ∀ F ∈ ℱ, ∀ G ∈ ℱ,
      Integrable (fun y ↦ (G.rnDeriv μ y).toReal * Real.log ((F.rnDeriv μ y).toReal)) μ) :
    IsStrictlyProperScoringRule (logMeasureScore μ) ℱ :=
  isStrictlyProperScoringRule_logMeasureScore_of_pos_integrable μ
    (fun _ hF ↦ ⟨(hsub hF).1, (hsub hF).2.1, (hsub hF).2.2.1⟩) hcross

end NormDensityScoringRules

end Papers.arxiv_2407_00650
