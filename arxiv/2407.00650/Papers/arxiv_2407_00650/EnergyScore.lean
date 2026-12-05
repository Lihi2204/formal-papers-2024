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

public import PaperLib.Statistics.GoodnessOfFit.EnergyScore
public import Papers.arxiv_2407_00650.MultivariateScores
public import TauCeti.Probability.Process.EmpiricalMeasure
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Multivariate Energy Score and Characteristic-Function Strict Propriety

This module formalizes the multivariate energy score $\mathrm{ES}_\alpha$, its boundary and
special-dimension reductions ($\alpha = 2 \to \mathrm{SE}$ via `TauCeti.covMatrix`,
$d = 1, \alpha = 1 \to \mathrm{CRPS}$ via `Statistics.crps`, and ensemble forecast equivalence via
`TauCeti.Probability.empiricalMeasureOfFintype`), and its propriety and strict propriety for all
$\alpha \in (0, 2)$ on $\mathcal{P}_\alpha(\mathbb{R}^d)$ via the radial characteristic-function
integral identity, from Pic, Dombry, Naveau, and Taillardat, *Proper Scoring Rules for
Multivariate Probabilistic Forecasts based on Aggregation and Transformation*
(`arXiv:2407.00650v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_00650.energyScore`, `Papers.arxiv_2407_00650.energyRadialConst`,
  `Papers.arxiv_2407_00650.energyScore_two_eq_multivariateSE`,
  `Papers.arxiv_2407_00650.expectedScore_energyScore`,
  `Papers.arxiv_2407_00650.energyScore_one_dim_one`,
  `Papers.arxiv_2407_00650.energyScore_one_dim_one_eq_crps`,
  `Papers.arxiv_2407_00650.energyScore_one_empiricalMeasureOfFintype`,
  `Papers.arxiv_2407_00650.energyScore_one_empiricalMeasure`,
  `Papers.arxiv_2407_00650.isProperScoringRule_energyScore`, and
  `Papers.arxiv_2407_00650.isStrictlyProperScoringRule_energyScore`.

## Source correspondence

* Section 2.3, Eq. (13) (`\label{eq:ES}`, lines 225–228) and Appendix B.3 (lines 976–981):
  `energyScore`, `energyScore_two_eq_multivariateSE`, `expectedScore_energyScore`,
  `energyScore_one_dim_one`, `energyScore_one_dim_one_eq_crps` (bridging to `Statistics.crps`),
  `energyScore_one_empiricalMeasureOfFintype`, `energyScore_one_empiricalMeasure` (bridging
  `TauCeti.Probability.empiricalMeasureOfFintype` to `Statistics.ensembleEnergyScore`),
  `energyRadialConst`, `isProperScoringRule_energyScore`,
  `isStrictlyProperScoringRule_energyScore`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set TauCeti.Probability
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2407_00650

/-! ### Section 2.3 (Eq. (13)) & Appendix B.3: Energy Score and Strict Propriety -/

section EnergyScoreSection

variable {d : ℕ}

/-- The multivariate energy score of index $\alpha \in \mathbb{R}$:
$\mathrm{ES}_\alpha(F, \bm{y}) = \mathbb{E}_F\|\bm{X} - \bm{y}\|_2^\alpha -
\frac{1}{2}\mathbb{E}_F\|\bm{X} - \bm{X}'\|_2^\alpha$. -/
noncomputable def energyScore (α : ℝ) (F : Measure (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∫ x, ‖x - y‖ ^ α ∂F) - (1 / 2) * ∫ p, ‖p.1 - p.2‖ ^ α ∂(F.prod F)

/-- Unfolding lemma for `energyScore`. -/
theorem energyScore_def (α : ℝ) (F : Measure (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) :
    energyScore α F y =
      (∫ x, ‖x - y‖ ^ α ∂F) - (1 / 2) * ∫ p, ‖p.1 - p.2‖ ^ α ∂(F.prod F) := by rfl

/-- Pointwise evaluation of `energyScore`. -/
@[grind =]
theorem energyScore_apply (α : ℝ) (F : Measure (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) :
    energyScore α F y =
      (∫ x, ‖x - y‖ ^ α ∂F) - (1 / 2) * ∫ p, ‖p.1 - p.2‖ ^ α ∂(F.prod F) := by rfl

private theorem norm_sub_rpow_le {E : Type*} [SeminormedAddCommGroup E] {β : ℝ} (hβ : 0 ≤ β)
    (x y : E) : ‖x - y‖ ^ β ≤ 2 ^ β * (‖x‖ ^ β + ‖y‖ ^ β) := by
  have h1 : ‖x - y‖ ≤ 2 * max ‖x‖ ‖y‖ := by
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ max ‖x‖ ‖y‖ + max ‖x‖ ‖y‖ := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max ‖x‖ ‖y‖ := by ring
  have hmax_nonneg : 0 ≤ max ‖x‖ ‖y‖ := le_trans (norm_nonneg x) (le_max_left _ _)
  calc ‖x - y‖ ^ β ≤ (2 * max ‖x‖ ‖y‖) ^ β := Real.rpow_le_rpow (norm_nonneg _) h1 hβ
    _ = 2 ^ β * (max ‖x‖ ‖y‖) ^ β := Real.mul_rpow zero_le_two hmax_nonneg
    _ ≤ 2 ^ β * (‖x‖ ^ β + ‖y‖ ^ β) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two β)
        rcases le_total ‖x‖ ‖y‖ with hxy | hyx
        · rw [max_eq_right hxy]; linarith [Real.rpow_nonneg (norm_nonneg x) β]
        · rw [max_eq_left hyx]; linarith [Real.rpow_nonneg (norm_nonneg y) β]

private theorem integrable_norm_rpow_of_memLp {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] {β : ℝ} (hβ : 0 < β) {μ : Measure E} {g : E → F}
    (hg : MemLp g (ENNReal.ofReal β) μ) : Integrable (fun x : E ↦ ‖g x‖ ^ β) μ := by
  have h0 : ENNReal.ofReal β ≠ 0 := (ENNReal.ofReal_pos.mpr hβ).ne'
  have htop : ENNReal.ofReal β ≠ ∞ := ENNReal.ofReal_ne_top
  simpa [ENNReal.toReal_ofReal hβ.le] using hg.integrable_norm_rpow h0 htop

/-- For `0 < β` and `F, G ∈ probMomentClass (ENNReal.ofReal β) (EuclideanSpace ℝ (Fin d))`, the
pairwise distance power `fun p ↦ ‖p.1 - p.2‖ ^ β` is integrable on `F.prod G`. -/
theorem integrable_prod_norm_sub_rpow {β : ℝ} (hβ : 0 < β)
    {F G : Measure (EuclideanSpace ℝ (Fin d))}
    (hF : F ∈ probMomentClass (ENNReal.ofReal β) (EuclideanSpace ℝ (Fin d)))
    (hG : G ∈ probMomentClass (ENNReal.ofReal β) (EuclideanSpace ℝ (Fin d))) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ‖p.1 - p.2‖ ^ β)
      (F.prod G) := by
  have : IsProbabilityMeasure F := hF.1
  have : IsProbabilityMeasure G := hG.1
  have hintF : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ β) F :=
    integrable_norm_rpow_of_memLp hβ hF.2
  have hintG : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ β) G :=
    integrable_norm_rpow_of_memLp hβ hG.2
  have hdom : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        2 ^ β * (‖p.1‖ ^ β + ‖p.2‖ ^ β)) (F.prod G) :=
    ((hintF.comp_fst G).add (hintG.comp_snd F)).const_mul (2 ^ β)
  refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) β)]
  exact norm_sub_rpow_le hβ.le p.1 p.2

/-- For `0 < β` and `F, G ∈ probMomentClass (ENNReal.ofReal β)`, `energyScore β F` is
`G`-integrable. -/
theorem integrable_energyScore {β : ℝ} (hβ : 0 < β)
    {F G : Measure (EuclideanSpace ℝ (Fin d))}
    (hF : F ∈ probMomentClass (ENNReal.ofReal β) (EuclideanSpace ℝ (Fin d)))
    (hG : G ∈ probMomentClass (ENNReal.ofReal β) (EuclideanSpace ℝ (Fin d))) :
    Integrable (energyScore β F) G := by
  have : IsProbabilityMeasure F := hF.1
  have : IsProbabilityMeasure G := hG.1
  have hprod := integrable_prod_norm_sub_rpow hβ hF hG
  rw [funext (energyScore_def β F)]
  exact hprod.integral_prod_right.sub (integrable_const _)

/-- **Limiting Case $\alpha = 2$ of the Energy Score**: for any
`F ∈ probMomentClass 2 (EuclideanSpace ℝ (Fin d))` and `y : EuclideanSpace ℝ (Fin d)`,
$\mathrm{ES}_2(F, \bm{y}) = \mathrm{SE}(F, \bm{y})$. -/
theorem energyScore_two_eq_multivariateSE {F : Measure (EuclideanSpace ℝ (Fin d))}
    (hF : F ∈ probMomentClass 2 (EuclideanSpace ℝ (Fin d))) (y : EuclideanSpace ℝ (Fin d)) :
    energyScore 2 F y = multivariateSE F y := by
  have : IsProbabilityMeasure F := hF.1
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hF' : F ∈ probMomentClass (ENNReal.ofReal 2) (EuclideanSpace ℝ (Fin d)) := by rwa [h2]
  have hprod_int := integrable_prod_norm_sub_rpow (by norm_num : (0 : ℝ) < 2) hF' hF'
  have hrpow : ∀ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ (2 : ℝ) = ‖z‖ ^ 2 := fun z ↦
    Real.rpow_two ‖z‖
  have hterm1 : (∫ x, ‖x - y‖ ^ (2 : ℝ) ∂F) =
      ‖meanVec F - y‖ ^ 2 + (TauCeti.covMatrix F).trace := by
    simp_rw [hrpow]
    rw [TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix F hF.2 y,
      ← meanVec_eq_integral_of_memLp_two hF.2]
  have hinner : ∀ x : EuclideanSpace ℝ (Fin d),
      (∫ x', ‖x - x'‖ ^ (2 : ℝ) ∂F) =
        ‖x - meanVec F‖ ^ 2 + (TauCeti.covMatrix F).trace := fun x ↦ by
    simp_rw [hrpow, norm_sub_rev x]
    rw [TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix F hF.2 x,
      ← meanVec_eq_integral_of_memLp_two hF.2, norm_sub_rev (meanVec F) x]
  have hsub_mem : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x - meanVec F) 2 F :=
    hF.2.sub (memLp_const (meanVec F))
  have hsq_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - meanVec F‖ ^ 2) F :=
    (memLp_two_iff_integrable_sq_norm hsub_mem.aestronglyMeasurable).mp hsub_mem
  have hterm2 : (∫ p, ‖p.1 - p.2‖ ^ (2 : ℝ) ∂(F.prod F)) =
      2 * (TauCeti.covMatrix F).trace := by
    rw [integral_prod _ hprod_int]; simp_rw [hinner]
    rw [integral_add hsq_int (integrable_const _),
      TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix F hF.2
        (meanVec F),
      ← meanVec_eq_integral_of_memLp_two hF.2, sub_self, norm_zero, sq, zero_mul, zero_add,
      integral_const, probReal_univ, one_smul, two_mul]
  rw [energyScore_def, multivariateSE_def, hterm1, hterm2]; ring

/-- **Expected Energy Score Identity**: for `0 < β` and
`F, G ∈ probMomentClass (ENNReal.ofReal β) (EuclideanSpace ℝ (Fin d))`,
$\mathbb{E}_G[\mathrm{ES}_\beta(F, \bm{Y})] = \mathbb{E}_{F,G}\|\bm{X} - \bm{Y}\|_2^\beta -
\frac{1}{2}\mathbb{E}_F\|\bm{X} - \bm{X}'\|_2^\beta$. -/
theorem expectedScore_energyScore {β : ℝ} (hβ : 0 < β)
    {F G : Measure (EuclideanSpace ℝ (Fin d))}
    (hF : F ∈ probMomentClass (ENNReal.ofReal β) (EuclideanSpace ℝ (Fin d)))
    (hG : G ∈ probMomentClass (ENNReal.ofReal β) (EuclideanSpace ℝ (Fin d))) :
    expectedScore (energyScore β) F G =
      (∫ p, ‖p.1 - p.2‖ ^ β ∂(F.prod G)) -
        (1 / 2) * ∫ p, ‖p.1 - p.2‖ ^ β ∂(F.prod F) := by
  have : IsProbabilityMeasure F := hF.1
  have : IsProbabilityMeasure G := hG.1
  have hprod := integrable_prod_norm_sub_rpow hβ hF hG
  rw [expectedScore_def]; simp_rw [energyScore_def]
  rw [integral_sub hprod.integral_prod_right (integrable_const _), ← integral_prod_symm _ hprod,
    integral_const, probReal_univ, one_smul]

/-- **1D $\alpha = 1$ Energy Score Reduction to Kernel Expectation**: in dimension $d = 1$ with
$\alpha = 1$, `energyScore 1 F y` equals the 1D pairwise absolute-difference expression for the
marginal `F.map (coordProj 0)`. -/
theorem energyScore_one_dim_one (F : Measure (EuclideanSpace ℝ (Fin 1))) [SigmaFinite F]
    (y : EuclideanSpace ℝ (Fin 1)) :
    energyScore 1 F y =
      (∫ x, |x - y 0| ∂(F.map (coordProj 0))) -
        (1 / 2) * ∫ p, |p.1 - p.2| ∂((F.map (coordProj 0)).prod (F.map (coordProj 0))) := by
  have hnorm : ∀ a b : EuclideanSpace ℝ (Fin 1), ‖a - b‖ = |a 0 - b 0| := fun a b ↦ by
    rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
  have hmeas1 : AEStronglyMeasurable (fun x : ℝ ↦ |x - y 0|) (F.map (coordProj 0)) := by fun_prop
  have hmeas2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ |p.1 - p.2|)
      ((F.prod F).map (Prod.map (coordProj 0) (coordProj 0))) := by fun_prop
  rw [energyScore_def, integral_map (measurable_coordProj 0).aemeasurable hmeas1]; congr 1
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [Real.rpow_one, hnorm, coordProj_apply]
  · congr 1
    rw [Measure.map_prod_map F F (measurable_coordProj 0) (measurable_coordProj 0),
      integral_map ((measurable_coordProj 0).prodMap (measurable_coordProj 0)).aemeasurable
        hmeas2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [Prod.map]; rw [Real.rpow_one, hnorm, coordProj_apply, coordProj_apply]

/-- **1D $\alpha = 1$ Energy Score Equals CRPS**: for any
`F ∈ probMomentClass 1 (EuclideanSpace ℝ (Fin 1))` and `y : EuclideanSpace ℝ (Fin 1)`,
$\mathrm{ES}_1(F, \bm{y}) = \mathrm{CRPS}(T_0(F), y_0)$. -/
theorem energyScore_one_dim_one_eq_crps {F : Measure (EuclideanSpace ℝ (Fin 1))}
    (hF : F ∈ probMomentClass 1 (EuclideanSpace ℝ (Fin 1))) (y : EuclideanSpace ℝ (Fin 1)) :
    energyScore 1 F y = Statistics.crps (F.map (coordProj 0)) (y 0) := by
  have : IsProbabilityMeasure F := hF.1
  have : IsProbabilityMeasure (F.map (coordProj 0)) := map_mem_probClass (coordProj 0) hF.1
  have hint : Integrable id (F.map (coordProj 0)) :=
    (memLp_map_coordProj_of_memLp 0 hF.2).integrable le_rfl
  rw [energyScore_one_dim_one F y,
    Statistics.crps_eq_integral_abs_sub_half_integral_prod hint (y 0)]

/-- **Bridge to `Statistics.ensembleEnergyScore` (Fintype index)**: for any nonempty finite index
type `κ` and ensemble `u : κ → EuclideanSpace ℝ (Fin d)`, `energyScore 1` of the empirical
probability measure `TauCeti.Probability.empiricalMeasureOfFintype u` equals
`Statistics.ensembleEnergyScore Finset.univ u y`. -/
theorem energyScore_one_empiricalMeasureOfFintype {κ : Type*} [Fintype κ] [Nonempty κ]
    (u : κ → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) :
    energyScore 1
        (TauCeti.Probability.empiricalMeasureOfFintype u :
          Measure (EuclideanSpace ℝ (Fin d))) y =
      Statistics.ensembleEnergyScore Finset.univ u y := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) :=
    TauCeti.Probability.empiricalMeasureOfFintype u
  have hterm1 : (∫ x, ‖x - y‖ ^ (1 : ℝ) ∂μ) =
      (∑ i : κ, ‖y - u i‖) / (Fintype.card κ : ℝ) := by
    simp_rw [Real.rpow_one, norm_sub_rev _ y]
    rw [TauCeti.Probability.integral_empiricalMeasureOfFintype (by fun_prop), smul_eq_mul,
      inv_mul_eq_div]
  have hprod_int : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ‖p.1 - p.2‖ ^ (1 : ℝ))
      (μ.prod μ) := by
    simp_rw [Real.rpow_one]
    have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) μ := by
      refine ⟨by fun_prop, ?_⟩
      rw [HasFiniteIntegral,
        TauCeti.Probability.lintegral_empiricalMeasureOfFintype (by fun_prop)]
      exact ENNReal.mul_lt_top (by simp [Fintype.card_pos])
        (ENNReal.sum_lt_top.mpr fun _ _ ↦ eNorm_lt_top)
    refine ((h1.comp_fst _).add (h1.comp_snd _)).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact norm_sub_le p.1 p.2
  have hterm2 : (∫ p, ‖p.1 - p.2‖ ^ (1 : ℝ) ∂(μ.prod μ)) =
      (∑ i : κ, ∑ j : κ, ‖u i - u j‖) / ((Fintype.card κ : ℝ) ^ 2) := by
    rw [integral_prod _ hprod_int]; simp_rw [Real.rpow_one]
    have hinner : ∀ x : EuclideanSpace ℝ (Fin d),
        (∫ x', ‖x - x'‖ ∂μ) = (∑ j : κ, ‖x - u j‖) / (Fintype.card κ : ℝ) := fun x ↦ by
      rw [TauCeti.Probability.integral_empiricalMeasureOfFintype (by fun_prop), smul_eq_mul,
        inv_mul_eq_div]
    simp_rw [hinner]
    rw [TauCeti.Probability.integral_empiricalMeasureOfFintype (by fun_prop), smul_eq_mul,
      inv_mul_eq_div, ← Finset.sum_div, div_div, ← sq]
  rw [energyScore_def, Statistics.ensembleEnergyScore_def, hterm1, hterm2, Finset.card_univ]
  ring

/-- **Bridge to `Statistics.ensembleEnergyScore` (Finset index)**: for any nonempty finite
ensemble `s : Finset ι` of members `u : ι → EuclideanSpace ℝ (Fin d)`, `energyScore 1` of the
empirical probability measure `TauCeti.Probability.empiricalMeasureOfFintype (fun i : s ↦ u i.1)`
equals `Statistics.ensembleEnergyScore s u y`. -/
theorem energyScore_one_empiricalMeasure {ι : Type*} (s : Finset ι) [Nonempty s]
    (u : ι → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) :
    energyScore 1
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i : s ↦ u i.1) :
          Measure (EuclideanSpace ℝ (Fin d))) y =
      Statistics.ensembleEnergyScore s u y := by
  have h1 : (∑ i : s, ‖y - u i.1‖) = ∑ i ∈ s, ‖y - u i‖ := by
    rw [Finset.univ_eq_attach]; exact Finset.sum_attach s (fun i ↦ ‖y - u i‖)
  have h2 : (∑ i : s, ∑ j : s, ‖u i.1 - u j.1‖) = ∑ i ∈ s, ∑ j ∈ s, ‖u i - u j‖ := by
    simp_rw [Finset.univ_eq_attach]
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_attach s (fun j ↦ ‖u i.1 - u j‖)]
    exact Finset.sum_attach s (fun i ↦ ∑ j ∈ s, ‖u i - u j‖)
  rw [energyScore_one_empiricalMeasureOfFintype (fun i : s ↦ u i.1) y,
    Statistics.ensembleEnergyScore_def, Statistics.ensembleEnergyScore_def,
    Finset.card_univ, Fintype.card_coe, h1, h2]

/-- The positive radial constant
$C_\alpha = \int_0^\infty (1 - e^{-r^2 / 2})\,r^{-(\alpha + 1)}\,\mathrm{d}r$ appearing in the
characteristic-function representation of the $\alpha$-energy distance for $\alpha \in (0, 2)$. -/
noncomputable def energyRadialConst (α : ℝ) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ), (1 - Real.exp (-r ^ 2 / 2)) / r ^ (α + 1)

/-- Unfolding lemma for `energyRadialConst`. -/
theorem energyRadialConst_def (α : ℝ) :
    energyRadialConst α =
      ∫ r in Set.Ioi (0 : ℝ), (1 - Real.exp (-r ^ 2 / 2)) / r ^ (α + 1) := by rfl

private theorem one_sub_exp_neg_half_mul_sq_nonneg {c : ℝ} (hc : 0 ≤ c) (r : ℝ) :
    0 ≤ 1 - Real.exp (-r ^ 2 * c / 2) := by
  have hle : -r ^ 2 * c / 2 ≤ 0 := by nlinarith [sq_nonneg r]
  linarith [Real.exp_le_one_iff.mpr hle]

private theorem one_sub_exp_neg_half_mul_sq_le (c r : ℝ) :
    1 - Real.exp (-r ^ 2 * c / 2) ≤ (c / 2) * r ^ 2 := by
  have h := Real.add_one_le_exp (-r ^ 2 * c / 2); linarith

private theorem integrableOn_Ioi_one_sub_exp_div_rpow {c α : ℝ} (hc : 0 ≤ c) (hα0 : 0 < α)
    (hα2 : α < 2) :
    IntegrableOn (fun r : ℝ ↦ (1 - Real.exp (-r ^ 2 * c / 2)) / r ^ (α + 1)) (Set.Ioi 0) := by
  have hcont : ContinuousOn
      (fun r : ℝ ↦ (1 - Real.exp (-r ^ 2 * c / 2)) / r ^ (α + 1)) (Set.Ioi 0) := by
    refine ContinuousOn.div ?_ ?_ (fun r hr ↦ (Real.rpow_pos_of_pos hr _).ne')
    · exact continuousOn_const.sub
        (Real.continuous_exp.comp
          ((((continuous_pow 2).neg).mul continuous_const).div_const 2)).continuousOn
    · exact ContinuousOn.rpow_const continuousOn_id (fun r hr ↦ Or.inl (ne_of_gt hr))
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have hrpow_base : IntegrableOn (fun r : ℝ ↦ r ^ (1 - α)) (Set.Ioc (0 : ℝ) 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 1 - α))
    refine (hrpow_base.const_mul (c / 2)).mono'
      ((hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hrpos : 0 < r := hr.1
    have hden : 0 < r ^ (α + 1) := Real.rpow_pos_of_pos hrpos _
    rw [Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (one_sub_exp_neg_half_mul_sq_nonneg hc r) hden.le)]
    calc (1 - Real.exp (-r ^ 2 * c / 2)) / r ^ (α + 1)
        ≤ ((c / 2) * r ^ 2) / r ^ (α + 1) :=
          div_le_div_of_nonneg_right (one_sub_exp_neg_half_mul_sq_le c r) hden.le
      _ = (c / 2) * (r ^ (2 : ℝ) / r ^ (α + 1)) := by rw [Real.rpow_two, mul_div_assoc]
      _ = (c / 2) * r ^ (1 - α) := by rw [← Real.rpow_sub hrpos]; congr 2; ring
  · have htail_int : IntegrableOn (fun r : ℝ ↦ r ^ (-(α + 1))) (Set.Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith : -(α + 1) < -1) zero_lt_one
    refine htail_int.mono'
      ((hcont.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hrpos : 0 < r := zero_lt_one.trans hr
    have hden : 0 < r ^ (α + 1) := Real.rpow_pos_of_pos hrpos _
    rw [Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (one_sub_exp_neg_half_mul_sq_nonneg hc r) hden.le),
      Real.rpow_neg hrpos.le, ← one_div]
    refine div_le_div_of_nonneg_right ?_ hden.le
    linarith [Real.exp_pos (-r ^ 2 * c / 2)]

/-- For $\alpha \in (0, 2)$, the radial constant `energyRadialConst α` is strictly positive. -/
theorem energyRadialConst_pos {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    0 < energyRadialConst α := by
  have hint : IntegrableOn
      (fun r : ℝ ↦ (1 - Real.exp (-r ^ 2 / 2)) / r ^ (α + 1)) (Set.Ioi 0) := by
    simpa only [mul_one] using integrableOn_Ioi_one_sub_exp_div_rpow zero_le_one hα0 hα2
  have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := fun r hr ↦ lt_of_lt_of_le zero_lt_one hr.1
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun r : ℝ ↦ (1 - Real.exp (-r ^ 2 / 2)) / r ^ (α + 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have h1 := one_sub_exp_neg_half_mul_sq_nonneg zero_le_one r
    rw [mul_one] at h1
    exact div_nonneg h1 (Real.rpow_pos_of_pos hr _).le
  have hmono : ∫ r in Set.Icc (1 : ℝ) 2, (1 - Real.exp (-r ^ 2 / 2)) / r ^ (α + 1) ≤
      energyRadialConst α := by
    rw [energyRadialConst_def]; exact setIntegral_mono_set hint hnn (ae_of_all _ hsub)
  let c₀ : ℝ := (1 - Real.exp (-1 / 2)) / 2 ^ (α + 1)
  have hexp_half : Real.exp (-1 / 2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hc₀_pos : 0 < c₀ :=
    div_pos (by linarith) (Real.rpow_pos_of_pos zero_lt_two _)
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ c₀) (Set.Icc (1 : ℝ) 2) :=
    integrableOn_const (hs := by simp [Real.volume_Icc])
  have hlower : ∫ _ in Set.Icc (1 : ℝ) 2, c₀ ≤
      ∫ r in Set.Icc (1 : ℝ) 2, (1 - Real.exp (-r ^ 2 / 2)) / r ^ (α + 1) := by
    refine setIntegral_mono_on hconst_int (hint.mono_set hsub) measurableSet_Icc fun r hr ↦ ?_
    have hr1 : 1 ≤ r ^ 2 := by nlinarith [hr.1]
    have hexp_le : Real.exp (-r ^ 2 / 2) ≤ Real.exp (-1 / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have hrpow_le : r ^ (α + 1) ≤ 2 ^ (α + 1) :=
      Real.rpow_le_rpow (zero_le_one.trans hr.1) hr.2 (by linarith)
    have hrpow_pos : 0 < r ^ (α + 1) := Real.rpow_pos_of_pos (zero_lt_one.trans_le hr.1) _
    exact div_le_div₀ (by linarith) (by linarith) hrpow_pos hrpow_le
  rw [setIntegral_const, Measure.real, Real.volume_Icc,
    show (ENNReal.ofReal ((2 : ℝ) - 1)).toReal = 1 by norm_num, one_smul] at hlower
  exact hc₀_pos.trans_le (hlower.trans hmono)

private theorem integral_Ioi_one_sub_exp_norm_sq {α : ℝ} (hα0 : 0 < α)
    (z : EuclideanSpace ℝ (Fin d)) :
    ∫ r in Set.Ioi (0 : ℝ), (1 - Real.exp (-r ^ 2 * ‖z‖ ^ 2 / 2)) / r ^ (α + 1) =
      energyRadialConst α * ‖z‖ ^ α := by
  by_cases hz : z = 0
  · subst hz; simp [Real.zero_rpow hα0.ne']
  · have ha : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let g : ℝ → ℝ := fun u ↦ (1 - Real.exp (-u ^ 2 / 2)) / u ^ (α + 1)
    have hcongr : Set.EqOn
        (fun r : ℝ ↦ (1 - Real.exp (-r ^ 2 * ‖z‖ ^ 2 / 2)) / r ^ (α + 1))
        (fun r : ℝ ↦ ‖z‖ ^ (α + 1) * g (‖z‖ * r)) (Set.Ioi 0) := by
      intro r hr
      have hrpos : 0 < r := hr
      have ha_ne : ‖z‖ ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
      dsimp only [g]
      rw [Real.mul_rpow ha.le hrpos.le, mul_pow, mul_comm (‖z‖ ^ 2) (r ^ 2), neg_mul,
        ← mul_div_assoc, mul_div_mul_left _ _ ha_ne]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      MeasureTheory.integral_comp_mul_left_Ioi g 0 ha, mul_zero, smul_eq_mul,
      ← energyRadialConst_def, Real.rpow_add_one ha.ne']
    field_simp [ha.ne']

private theorem re_charFun_mul_conj_eq_integral_cos
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (t : EuclideanSpace ℝ (Fin d)) :
    (charFun μ t * starRingEnd ℂ (charFun ν t)).re =
      ∫ p, Real.cos ⟪p.1 - p.2, t⟫ ∂(μ.prod ν) := by
  let ePos : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ Complex.exp ((⟪x, t⟫ : ℝ) * Complex.I)
  let eNeg : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦ Complex.exp (-(⟪y, t⟫ : ℝ) * Complex.I)
  have hprod_int : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ePos p.1 * eNeg p.2)
      (μ.prod ν) :=
    Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun p ↦ by
      rw [norm_mul]
      have h1 : ‖ePos p.1‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      have h2 : ‖eNeg p.2‖ = 1 := by simpa [eNeg] using Complex.norm_exp_ofReal_mul_I (-⟪p.2, t⟫)
      rw [h1, h2, mul_one])
  have hconj : starRingEnd ℂ (charFun ν t) = ∫ y, eNeg y ∂ν := by
    rw [MeasureTheory.charFun_apply, ← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [eNeg]
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring_nf
  have hmul : charFun μ t * starRingEnd ℂ (charFun ν t) =
      ∫ p, Complex.exp ((⟪p.1 - p.2, t⟫ : ℝ) * Complex.I) ∂(μ.prod ν) := by
    have hpt : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Complex.exp ((⟪p.1 - p.2, t⟫ : ℝ) * Complex.I)) = fun p ↦ ePos p.1 * eNeg p.2 := by
      ext p; dsimp only [ePos, eNeg]
      rw [← Complex.exp_add, inner_sub_left]; push_cast; ring_nf
    rw [hpt, integral_prod _ hprod_int]; simp_rw [integral_const_mul]
    rw [integral_mul_const, ← MeasureTheory.charFun_apply, hconj]
  rw [hmul]
  have hexp_int : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Complex.exp ((⟪p.1 - p.2, t⟫ : ℝ) * Complex.I)) (μ.prod ν) :=
    Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun p ↦
      (Complex.norm_exp_ofReal_mul_I _).le)
  simpa only [Complex.reCLM_apply, Complex.exp_ofReal_mul_I_re] using
    (Complex.reCLM.integral_comp_comm hexp_int).symm

private theorem norm_sq_charFun_sub_eq_cos (F G : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (t : EuclideanSpace ℝ (Fin d)) :
    ‖charFun F t - charFun G t‖ ^ 2 =
      2 * (∫ p, (1 - Real.cos ⟪p.1 - p.2, t⟫) ∂(F.prod G)) -
        (∫ p, (1 - Real.cos ⟪p.1 - p.2, t⟫) ∂(F.prod F)) -
        (∫ p, (1 - Real.cos ⟪p.1 - p.2, t⟫) ∂(G.prod G)) := by
  have hcos_int : ∀ (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Real.cos ⟪p.1 - p.2, t⟫) (μ.prod ν) := fun μ ν _ _ ↦
    Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hone_sub : ∀ (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      (∫ p, (1 - Real.cos ⟪p.1 - p.2, t⟫) ∂(μ.prod ν)) =
        1 - ∫ p, Real.cos ⟪p.1 - p.2, t⟫ ∂(μ.prod ν) := fun μ ν _ _ ↦ by
    rw [integral_sub (integrable_const _) (hcos_int μ ν), integral_const, probReal_univ, one_smul]
  rw [hone_sub F G, hone_sub F F, hone_sub G G,
    ← re_charFun_mul_conj_eq_integral_cos F G t,
    ← re_charFun_mul_conj_eq_integral_cos F F t,
    ← re_charFun_mul_conj_eq_integral_cos G G t,
    ← Complex.normSq_eq_norm_sq]
  set z : ℂ := charFun F t; set w : ℂ := charFun G t
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

private theorem continuous_one_sub_cos_prod (r : ℝ) :
    Continuous (fun q : EuclideanSpace ℝ (Fin d) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      1 - Real.cos ⟪q.2.1 - q.2.2, r • q.1⟫) := by
  have hsmul : Continuous
      (fun q : EuclideanSpace ℝ (Fin d) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ r • q.1) :=
    (continuous_const_smul r).comp continuous_fst
  have hinner : Continuous
      (fun q : EuclideanSpace ℝ (Fin d) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        ⟪q.2.1 - q.2.2, r • q.1⟫) :=
    ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd)).inner hsmul
  exact continuous_const.sub (Real.continuous_cos.comp hinner)

private theorem integral_stdGaussian_one_sub_cos (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (r : ℝ) :
    ∫ ω, (∫ p, (1 - Real.cos ⟪p.1 - p.2, r • ω⟫) ∂(μ.prod ν))
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ∫ p, (1 - Real.exp (-r ^ 2 * ‖p.1 - p.2‖ ^ 2 / 2)) ∂(μ.prod ν) := by
  let γ : Measure (EuclideanSpace ℝ (Fin d)) := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hjoint_int : Integrable
      (fun q : EuclideanSpace ℝ (Fin d) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        1 - Real.cos ⟪q.2.1 - q.2.2, r • q.1⟫) (γ.prod (μ.prod ν)) :=
    Integrable.of_bound (continuous_one_sub_cos_prod r).measurable.aestronglyMeasurable 2
      (Filter.Eventually.of_forall fun q ↦ by
        rw [Real.norm_eq_abs,
          abs_of_nonneg (by linarith [Real.cos_le_one ⟪q.2.1 - q.2.2, r • q.1⟫])]
        linarith [Real.neg_one_le_cos ⟪q.2.1 - q.2.2, r • q.1⟫])
  rw [← integral_prod _ hjoint_int, integral_prod_symm _ hjoint_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only
  have hcos_γ : Integrable
      (fun ω : EuclideanSpace ℝ (Fin d) ↦ Real.cos ⟪p.1 - p.2, r • ω⟫) γ :=
    Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  rw [integral_sub (integrable_const _) hcos_γ, integral_const, probReal_univ, one_smul]
  congr 1
  have hexp_γ : Integrable
      (fun ω : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp ((⟪ω, r • (p.1 - p.2)⟫ : ℝ) * Complex.I)) γ :=
    Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun ω ↦
      (Complex.norm_exp_ofReal_mul_I _).le)
  have hcos_eq : (fun ω : EuclideanSpace ℝ (Fin d) ↦ Real.cos ⟪p.1 - p.2, r • ω⟫) =
      fun ω ↦ (Complex.exp ((⟪ω, r • (p.1 - p.2)⟫ : ℝ) * Complex.I)).re := by
    ext ω; rw [Complex.exp_ofReal_mul_I_re, inner_smul_right, real_inner_comm, inner_smul_right]
  rw [hcos_eq]
  have hre := Complex.reCLM.integral_comp_comm hexp_γ
  change (∫ ω, Complex.reCLM (Complex.exp ((⟪ω, r • (p.1 - p.2)⟫ : ℝ) * Complex.I)) ∂γ) = _
  rw [hre, Complex.reCLM_apply, ← MeasureTheory.charFun_apply,
    ProbabilityTheory.charFun_stdGaussian]
  have hnorm : -‖r • (p.1 - p.2)‖ ^ 2 / 2 = -r ^ 2 * ‖p.1 - p.2‖ ^ 2 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hnormC : -((‖r • (p.1 - p.2)‖ : ℂ) ^ 2) / 2 =
      ((-r ^ 2 * ‖p.1 - p.2‖ ^ 2 / 2 : ℝ) : ℂ) := by exact_mod_cast hnorm
  rw [hnormC, ← Complex.ofReal_exp, Complex.ofReal_re]

private theorem integral_stdGaussian_norm_sq_charFun_sub
    (F G : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (r : ℝ) :
    ∫ ω, ‖charFun F (r • ω) - charFun G (r • ω)‖ ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      2 * (∫ p, (1 - Real.exp (-r ^ 2 * ‖p.1 - p.2‖ ^ 2 / 2)) ∂(F.prod G)) -
        (∫ p, (1 - Real.exp (-r ^ 2 * ‖p.1 - p.2‖ ^ 2 / 2)) ∂(F.prod F)) -
        (∫ p, (1 - Real.exp (-r ^ 2 * ‖p.1 - p.2‖ ^ 2 / 2)) ∂(G.prod G)) := by
  let γ : Measure (EuclideanSpace ℝ (Fin d)) := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hslice_int : ∀ (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      Integrable (fun ω : EuclideanSpace ℝ (Fin d) ↦
        ∫ p, (1 - Real.cos ⟪p.1 - p.2, r • ω⟫) ∂(μ.prod ν)) γ := fun μ ν _ _ ↦ by
    have hjoint : Integrable
        (fun q : EuclideanSpace ℝ (Fin d) ×
            (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          1 - Real.cos ⟪q.2.1 - q.2.2, r • q.1⟫) (γ.prod (μ.prod ν)) :=
      Integrable.of_bound (continuous_one_sub_cos_prod r).measurable.aestronglyMeasurable 2
        (Filter.Eventually.of_forall fun q ↦ by
          rw [Real.norm_eq_abs,
            abs_of_nonneg (by linarith [Real.cos_le_one ⟪q.2.1 - q.2.2, r • q.1⟫])]
          linarith [Real.neg_one_le_cos ⟪q.2.1 - q.2.2, r • q.1⟫])
    exact hjoint.integral_prod_left
  let sFG : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun ω ↦ 2 * ∫ p, (1 - Real.cos ⟪p.1 - p.2, r • ω⟫) ∂(F.prod G)
  let sFF : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun ω ↦ ∫ p, (1 - Real.cos ⟪p.1 - p.2, r • ω⟫) ∂(F.prod F)
  let sGG : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun ω ↦ ∫ p, (1 - Real.cos ⟪p.1 - p.2, r • ω⟫) ∂(G.prod G)
  have hsFG : Integrable sFG γ := (hslice_int F G).const_mul 2
  have hsFF : Integrable sFF γ := hslice_int F F
  have hsGG : Integrable sGG γ := hslice_int G G
  have hpt : (fun ω : EuclideanSpace ℝ (Fin d) ↦ ‖charFun F (r • ω) - charFun G (r • ω)‖ ^ 2) =
      fun ω ↦ (sFG ω - sFF ω) - sGG ω := funext fun ω ↦ norm_sq_charFun_sub_eq_cos F G (r • ω)
  rw [hpt, integral_sub (f := fun ω ↦ sFG ω - sFF ω) (g := sGG) (hsFG.sub hsFF) hsGG,
    integral_sub (f := sFG) (g := sFF) hsFG hsFF]
  dsimp only [sFG, sFF, sGG]
  rw [integral_const_mul, integral_stdGaussian_one_sub_cos F G r,
    integral_stdGaussian_one_sub_cos F F r, integral_stdGaussian_one_sub_cos G G r]

private noncomputable def energyKernelIntegrand (α : ℝ) (r : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 - Real.exp (-r ^ 2 * ‖z‖ ^ 2 / 2)) / r ^ (α + 1)

private theorem measurable_energyKernelIntegrand (α : ℝ) :
    Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      energyKernelIntegrand α q.1 (q.2.1 - q.2.2)) := by
  have h1 : Measurable
      (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ q.1) := measurable_fst
  have h2 : Measurable
      (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ ‖q.2.1 - q.2.2‖) :=
    ((measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd)).norm
  have h3 : Measurable
      (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        -q.1 ^ 2 * ‖q.2.1 - q.2.2‖ ^ 2 / 2) := by
    simp only [sq]
    exact (((h1.mul h1).neg).mul (h2.mul h2)).div_const 2
  exact (measurable_const.sub (Real.measurable_exp.comp h3)).div (h1.pow_const (α + 1))

private theorem integrableOn_and_integral_Ioi_prod_exp {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : μ ∈ probMomentClass (ENNReal.ofReal α) (EuclideanSpace ℝ (Fin d)))
    (hν : ν ∈ probMomentClass (ENNReal.ofReal α) (EuclideanSpace ℝ (Fin d))) :
    IntegrableOn
      (fun r : ℝ ↦
        (∫ p, (1 - Real.exp (-r ^ 2 * ‖p.1 - p.2‖ ^ 2 / 2)) ∂(μ.prod ν)) / r ^ (α + 1))
      (Set.Ioi 0) ∧
    (∫ r in Set.Ioi (0 : ℝ),
      (∫ p, (1 - Real.exp (-r ^ 2 * ‖p.1 - p.2‖ ^ 2 / 2)) ∂(μ.prod ν)) / r ^ (α + 1)) =
        energyRadialConst α * ∫ p, ‖p.1 - p.2‖ ^ α ∂(μ.prod ν) := by
  have : IsProbabilityMeasure μ := hμ.1
  have : IsProbabilityMeasure ν := hν.1
  have hH_meas := measurable_energyKernelIntegrand (d := d) α
  have hH_slice : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      Integrable (fun r : ℝ ↦ energyKernelIntegrand α r (p.1 - p.2))
        (volume.restrict (Set.Ioi (0 : ℝ))) :=
    fun p ↦ integrableOn_Ioi_one_sub_exp_div_rpow (sq_nonneg ‖p.1 - p.2‖) hα0 hα2
  have hH_val : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (∫ r in Set.Ioi (0 : ℝ), energyKernelIntegrand α r (p.1 - p.2)) =
        energyRadialConst α * ‖p.1 - p.2‖ ^ α :=
    fun p ↦ integral_Ioi_one_sub_exp_norm_sq hα0 (p.1 - p.2)
  have hH_norm_int : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (∫ r in Set.Ioi (0 : ℝ), ‖energyKernelIntegrand α r (p.1 - p.2)‖) =
        energyRadialConst α * ‖p.1 - p.2‖ ^ α := fun p ↦ by
    have hnn : (fun r : ℝ ↦ ‖energyKernelIntegrand α r (p.1 - p.2)‖) =ᵐ[
        volume.restrict (Set.Ioi (0 : ℝ))]
        fun r ↦ energyKernelIntegrand α r (p.1 - p.2) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [Real.norm_eq_abs]
      exact abs_of_nonneg
        (div_nonneg (one_sub_exp_neg_half_mul_sq_nonneg (sq_nonneg ‖p.1 - p.2‖) r)
          (Real.rpow_pos_of_pos hr _).le)
    exact (integral_congr_ae hnn).trans (hH_val p)
  have hH_prod_int : Integrable
      (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        energyKernelIntegrand α q.1 (q.2.1 - q.2.2))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (μ.prod ν)) := by
    rw [integrable_prod_iff' hH_meas.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall hH_slice, ?_⟩
    refine ((integrable_prod_norm_sub_rpow hα0 hμ hν).const_mul (energyRadialConst α)).congr ?_
    exact Filter.Eventually.of_forall fun p ↦ (hH_norm_int p).symm
  have hdiv_eq : ∀ r : ℝ,
      (∫ p, energyKernelIntegrand α r (p.1 - p.2) ∂(μ.prod ν)) =
        (∫ p, (1 - Real.exp (-r ^ 2 * ‖p.1 - p.2‖ ^ 2 / 2)) ∂(μ.prod ν)) / r ^ (α + 1) :=
    fun r ↦ integral_div (r ^ (α + 1)) _
  have hint_left : IntegrableOn
      (fun r : ℝ ↦
        (∫ p, (1 - Real.exp (-r ^ 2 * ‖p.1 - p.2‖ ^ 2 / 2)) ∂(μ.prod ν)) / r ^ (α + 1))
      (Set.Ioi 0) :=
    hH_prod_int.integral_prod_left.congr (Filter.Eventually.of_forall hdiv_eq)
  refine ⟨hint_left, ?_⟩
  calc (∫ r in Set.Ioi (0 : ℝ),
        (∫ p, (1 - Real.exp (-r ^ 2 * ‖p.1 - p.2‖ ^ 2 / 2)) ∂(μ.prod ν)) / r ^ (α + 1))
      = ∫ r in Set.Ioi (0 : ℝ), ∫ p, energyKernelIntegrand α r (p.1 - p.2) ∂(μ.prod ν) :=
        integral_congr_ae (Filter.Eventually.of_forall fun r ↦ (hdiv_eq r).symm)
    _ = ∫ p, (∫ r in Set.Ioi (0 : ℝ), energyKernelIntegrand α r (p.1 - p.2)) ∂(μ.prod ν) := by
        rw [← integral_prod _ hH_prod_int, integral_prod_symm _ hH_prod_int]
    _ = ∫ p, energyRadialConst α * ‖p.1 - p.2‖ ^ α ∂(μ.prod ν) :=
        integral_congr_ae (Filter.Eventually.of_forall hH_val)
    _ = energyRadialConst α * ∫ p, ‖p.1 - p.2‖ ^ α ∂(μ.prod ν) :=
        integral_const_mul (energyRadialConst α) _

private theorem energyScore_excess_eq_radial_charFun_integral {α : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) {F G : Measure (EuclideanSpace ℝ (Fin d))}
    (hF : F ∈ probMomentClass (ENNReal.ofReal α) (EuclideanSpace ℝ (Fin d)))
    (hG : G ∈ probMomentClass (ENNReal.ofReal α) (EuclideanSpace ℝ (Fin d))) :
    IntegrableOn
      (fun r : ℝ ↦
        (∫ ω, ‖charFun F (r • ω) - charFun G (r • ω)‖ ^ 2
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) / r ^ (α + 1))
      (Set.Ioi 0) ∧
    2 * energyRadialConst α *
        (expectedScore (energyScore α) F G - expectedScore (energyScore α) G G) =
      ∫ r in Set.Ioi (0 : ℝ),
        (∫ ω, ‖charFun F (r • ω) - charFun G (r • ω)‖ ^ 2
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) / r ^ (α + 1) := by
  obtain ⟨hFG_int, hFG_val⟩ := integrableOn_and_integral_Ioi_prod_exp hα0 hα2 hF hG
  obtain ⟨hFF_int, hFF_val⟩ := integrableOn_and_integral_Ioi_prod_exp hα0 hα2 hF hF
  obtain ⟨hGG_int, hGG_val⟩ := integrableOn_and_integral_Ioi_prod_exp hα0 hα2 hG hG
  have : IsProbabilityMeasure F := hF.1
  have : IsProbabilityMeasure G := hG.1
  let rFG : ℝ → ℝ := fun r ↦
    2 * ((∫ p, (1 - Real.exp (-r ^ 2 * ‖p.1 - p.2‖ ^ 2 / 2)) ∂(F.prod G)) / r ^ (α + 1))
  let rFF : ℝ → ℝ := fun r ↦
    (∫ p, (1 - Real.exp (-r ^ 2 * ‖p.1 - p.2‖ ^ 2 / 2)) ∂(F.prod F)) / r ^ (α + 1)
  let rGG : ℝ → ℝ := fun r ↦
    (∫ p, (1 - Real.exp (-r ^ 2 * ‖p.1 - p.2‖ ^ 2 / 2)) ∂(G.prod G)) / r ^ (α + 1)
  have hrFG : Integrable rFG (volume.restrict (Set.Ioi 0)) := hFG_int.const_mul 2
  have hrFF : Integrable rFF (volume.restrict (Set.Ioi 0)) := hFF_int
  have hrGG : Integrable rGG (volume.restrict (Set.Ioi 0)) := hGG_int
  have hfun : (fun r : ℝ ↦
      (∫ ω, ‖charFun F (r • ω) - charFun G (r • ω)‖ ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) / r ^ (α + 1)) =
      fun r : ℝ ↦ (rFG r - rFF r) - rGG r := by
    ext r; dsimp only [rFG, rFF, rGG]
    rw [integral_stdGaussian_norm_sq_charFun_sub F G r]; ring
  have hint_total : IntegrableOn
      (fun r : ℝ ↦
        (∫ ω, ‖charFun F (r • ω) - charFun G (r • ω)‖ ^ 2
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) / r ^ (α + 1))
      (Set.Ioi 0) := by
    rw [hfun]; exact (hrFG.sub hrFF).sub hrGG
  refine ⟨hint_total, ?_⟩
  rw [hfun, integral_sub (f := fun r ↦ rFG r - rFF r) (g := rGG) (hrFG.sub hrFF) hrGG,
    integral_sub (f := rFG) (g := rFF) hrFG hrFF]
  dsimp only [rFG, rFF, rGG]
  rw [integral_const_mul, hFG_val, hFF_val, hGG_val,
    expectedScore_energyScore hα0 hF hG, expectedScore_energyScore hα0 hG hG]
  ring

private theorem isOpenPosMeasure_stdGaussian (d : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).IsOpenPosMeasure := by
  refine ⟨fun U hU hne ↦ ?_⟩
  rw [TauCeti.Probability.stdGaussian_eq_withDensity]
  intro hzero
  let dens : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) *
      Real.exp (-‖x‖ ^ 2 / 2))
  have hdens_meas : Measurable dens := by fun_prop
  rw [withDensity_apply_eq_zero' hdens_meas.aemeasurable] at hzero
  have hdens_pos : ∀ x : EuclideanSpace ℝ (Fin d), dens x ≠ 0 := fun x ↦
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hinter : {x : EuclideanSpace ℝ (Fin d) | dens x ≠ 0} ∩ U = U :=
    Set.inter_eq_self_of_subset_right fun x _ ↦ hdens_pos x
  rw [hinter] at hzero
  exact hU.measure_ne_zero volume hne hzero

/-- **Propriety of the Multivariate Energy Score**: for every $\alpha \in (0, 2)$,
`energyScore α` is proper relative to $\mathcal{P}_\alpha(\mathbb{R}^d)$. -/
theorem isProperScoringRule_energyScore {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    IsProperScoringRule (energyScore (d := d) α)
      (probMomentClass (ENNReal.ofReal α) (EuclideanSpace ℝ (Fin d))) := by
  refine ⟨fun F hF G hG ↦ integrable_energyScore hα0 hF hG, fun F hF G hG ↦ ?_⟩
  have hrad := (energyScore_excess_eq_radial_charFun_integral hα0 hα2 hF hG).2
  have hpos : 0 < 2 * energyRadialConst α := by linarith [energyRadialConst_pos hα0 hα2]
  have hrhs_nn : 0 ≤ ∫ r in Set.Ioi (0 : ℝ),
      (∫ ω, ‖charFun F (r • ω) - charFun G (r • ω)‖ ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) / r ^ (α + 1) :=
    setIntegral_nonneg measurableSet_Ioi fun r hr ↦
      div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (Real.rpow_pos_of_pos hr _).le
  rw [← hrad] at hrhs_nn
  linarith [nonneg_of_mul_nonneg_right hrhs_nn hpos]

/-- **Strict Propriety of the Multivariate Energy Score**: for every $\alpha \in (0, 2)$,
`energyScore α` is strictly proper relative to $\mathcal{P}_\alpha(\mathbb{R}^d)$. -/
theorem isStrictlyProperScoringRule_energyScore {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    IsStrictlyProperScoringRule (energyScore (d := d) α)
      (probMomentClass (ENNReal.ofReal α) (EuclideanSpace ℝ (Fin d))) := by
  refine ⟨isProperScoringRule_energyScore hα0 hα2, fun F hF G hG ↦ ?_⟩
  refine ⟨fun hEq ↦ ?_, fun hFG ↦ by rw [hFG]⟩
  have : IsProbabilityMeasure F := hF.1
  have : IsProbabilityMeasure G := hG.1
  let γ : Measure (EuclideanSpace ℝ (Fin d)) := stdGaussian (EuclideanSpace ℝ (Fin d))
  let ψ : ℝ → ℝ := fun r ↦
    (∫ ω, ‖charFun F (r • ω) - charFun G (r • ω)‖ ^ 2 ∂γ) / r ^ (α + 1)
  obtain ⟨hψ_int, hψ_val⟩ := energyScore_excess_eq_radial_charFun_integral hα0 hα2 hF hG
  have hψ_zero_int : ∫ r in Set.Ioi (0 : ℝ), ψ r = 0 := by
    change ∫ r in Set.Ioi (0 : ℝ),
      (∫ ω, ‖charFun F (r • ω) - charFun G (r • ω)‖ ^ 2 ∂γ) / r ^ (α + 1) = 0
    rw [← hψ_val, hEq, sub_self, mul_zero]
  have hψ_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] ψ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (Real.rpow_pos_of_pos hr _).le
  have hψ_ae : ψ =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hψ_nn hψ_int).mp hψ_zero_int
  have hex_r : ∃ r₀ : ℝ, 0 < r₀ ∧ ψ r₀ = 0 := by
    by_contra hnone
    push Not at hnone
    have hnull : (volume.restrict (Set.Ioi (0 : ℝ))) {r : ℝ | ψ r ≠ 0} = 0 := ae_iff.mp hψ_ae
    have hsub_ne : Set.Icc (1 : ℝ) 2 ⊆ {r : ℝ | ψ r ≠ 0} :=
      fun r hr ↦ hnone r (lt_of_lt_of_le zero_lt_one hr.1)
    have hsub_Ioi : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) :=
      fun r hr ↦ lt_of_lt_of_le zero_lt_one hr.1
    have hIcc_zero : volume (Set.Icc (1 : ℝ) 2) = 0 := by
      have h1 : (volume.restrict (Set.Ioi (0 : ℝ))) (Set.Icc (1 : ℝ) 2) = 0 :=
        measure_mono_null hsub_ne hnull
      rwa [Measure.restrict_apply measurableSet_Icc,
        Set.inter_eq_self_of_subset_left hsub_Ioi] at h1
    rw [Real.volume_Icc] at hIcc_zero; norm_num at hIcc_zero
  obtain ⟨r₀, hr₀, hψ_r₀⟩ := hex_r
  have hγ_int_zero : ∫ ω, ‖charFun F (r₀ • ω) - charFun G (r₀ • ω)‖ ^ 2 ∂γ = 0 :=
    (div_eq_zero_iff.mp hψ_r₀).resolve_right (Real.rpow_pos_of_pos hr₀ _).ne'
  let Φ : EuclideanSpace ℝ (Fin d) → ℝ := fun ω ↦ ‖charFun F (r₀ • ω) - charFun G (r₀ • ω)‖ ^ 2
  have hΦ_cont : Continuous Φ := by
    have hcF : Continuous (fun ω : EuclideanSpace ℝ (Fin d) ↦ charFun F (r₀ • ω)) :=
      MeasureTheory.continuous_charFun.comp (continuous_const_smul r₀)
    have hcG : Continuous (fun ω : EuclideanSpace ℝ (Fin d) ↦ charFun G (r₀ • ω)) :=
      MeasureTheory.continuous_charFun.comp (continuous_const_smul r₀)
    exact ((hcF.sub hcG).norm).pow 2
  have hΦ_le : ∀ ω : EuclideanSpace ℝ (Fin d), Φ ω ≤ 4 := fun ω ↦ by
    dsimp only [Φ]
    rw [norm_sq_charFun_sub_eq_cos F G (r₀ • ω)]
    have hFG_le : ∫ p, (1 - Real.cos ⟪p.1 - p.2, r₀ • ω⟫) ∂(F.prod G) ≤ 2 := by
      have hint_fg : Integrable
          (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            1 - Real.cos ⟪p.1 - p.2, r₀ • ω⟫) (F.prod G) :=
        Integrable.of_bound (by fun_prop) 2 (Filter.Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs,
            abs_of_nonneg (by linarith [Real.cos_le_one ⟪p.1 - p.2, r₀ • ω⟫])]
          linarith [Real.neg_one_le_cos ⟪p.1 - p.2, r₀ • ω⟫])
      calc ∫ p, (1 - Real.cos ⟪p.1 - p.2, r₀ • ω⟫) ∂(F.prod G)
          ≤ ∫ _ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), (2 : ℝ) ∂(F.prod G) :=
            integral_mono hint_fg (integrable_const 2)
              (fun p ↦ by linarith [Real.neg_one_le_cos ⟪p.1 - p.2, r₀ • ω⟫])
        _ = 2 := by rw [integral_const, probReal_univ, one_smul]
    have hFF_nn : 0 ≤ ∫ p, (1 - Real.cos ⟪p.1 - p.2, r₀ • ω⟫) ∂(F.prod F) :=
      integral_nonneg fun p ↦ by
        rw [Pi.zero_apply]; linarith [Real.cos_le_one ⟪p.1 - p.2, r₀ • ω⟫]
    have hGG_nn : 0 ≤ ∫ p, (1 - Real.cos ⟪p.1 - p.2, r₀ • ω⟫) ∂(G.prod G) :=
      integral_nonneg fun p ↦ by
        rw [Pi.zero_apply]; linarith [Real.cos_le_one ⟪p.1 - p.2, r₀ • ω⟫]
    linarith
  have hΦ_int : Integrable Φ γ :=
    Integrable.of_bound hΦ_cont.aestronglyMeasurable 4 (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hΦ_le ω)
  have hΦ_ae : Φ =ᵐ[γ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hΦ_int).mp hγ_int_zero
  have hΦ_everywhere : ∀ ω : EuclideanSpace ℝ (Fin d), Φ ω = 0 := by
    intro ω₀
    by_contra hne
    have hopen_pos := isOpenPosMeasure_stdGaussian d
    have hopen : IsOpen {ω : EuclideanSpace ℝ (Fin d) | Φ ω ≠ 0} :=
      isOpen_ne_fun hΦ_cont continuous_const
    exact hopen.measure_ne_zero γ ⟨ω₀, hne⟩ (ae_iff.mp hΦ_ae)
  have hchar : charFun F = charFun G := by
    ext t
    have h0 := hΦ_everywhere (r₀⁻¹ • t)
    dsimp only [Φ] at h0
    rw [smul_smul, mul_inv_cancel₀ hr₀.ne', one_smul, sq_eq_zero_iff, norm_eq_zero,
      sub_eq_zero] at h0
    exact h0
  exact Measure.ext_of_charFun hchar

end EnergyScoreSection

end Papers.arxiv_2407_00650
