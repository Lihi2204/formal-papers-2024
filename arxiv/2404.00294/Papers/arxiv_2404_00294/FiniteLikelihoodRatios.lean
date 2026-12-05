module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lasse Leskelä, "Information Divergences and
   Likelihood Ratios of Poisson Processes and Point Patterns", arXiv:2404.00294 (v2),
   https://arxiv.org/abs/2404.00294, DOI: https://doi.org/10.1109/tit.2024.3472448. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00294.CompensatedIntegrals
public import Papers.arxiv_2404_00294.TsallisDivergence

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Laplace

/-!
# Likelihood Ratios of Finite Poisson Point Patterns and Intensity Domination

Zero-density support events, Radon–Nikodym likelihood ratio formulas for finite-intensity Poisson
point pattern distributions, and Hellinger domination bounds for intensity measures from Lasse
Leskelä, *Information divergences and likelihood ratios of Poisson processes and point patterns*
(`MemoWithLeftovers-v2.01-clean.tex`, `arXiv:2404.00294v2`,
Section 4.1, Section 7.3, and Lemma 7.3).

## Main declarations

- **Zero-density support event**: `poissonNoZeroSet`, `poissonNoZeroSet_def`,
  `mem_poissonNoZeroSet_iff`, `measurableSet_poissonNoZeroSet`.
- **Finite-intensity Poisson likelihood ratios**: `poissonFiniteLikelihoodRatio`,
  `poissonFiniteLikelihoodRatio_def`, `measurable_poissonFiniteLikelihoodRatio`,
  `poissonPPLaw_eq_withDensity_of_isFiniteMeasure`,
  `poissonPPLaw_absolutelyContinuous_of_isFiniteMeasure`,
  `rnDeriv_poissonPPLaw_of_isFiniteMeasure`,
  `rnDeriv_poissonPPLaw_of_isFiniteMeasure_rnDeriv`,
  `poissonPPLaw_compl_poissonNoZeroSet_eq_zero_of_ac`,
  `rnDeriv_poissonPPLaw_of_isFiniteMeasure_of_mutuallyAC`.
- **Intensity domination by Hellinger integrals**:
  `measure_le_four_mul_add_three_mul_lintegral_sq_sqrt_sub_one`,
  `measure_le_four_mul_add_three_mul_lintegral_rnDeriv`,
  `measure_univ_le_four_mul_add_six_mul_ehellingerSq`.

## Source correspondence

- `MemoWithLeftovers-v2.01-clean.tex` (`arXiv:2404.00294v2`):
  - `\label{eq:PoissonDensitySetFinite}`, `\label{eq:PoissonDensitySet}` (`lines 790–793`,
    `900–903`): `poissonNoZeroSet`, `measurableSet_poissonNoZeroSet`.
  - `\label{the:PoissonDensityFinite}`, `\label{eq:PoissonDensityFinite}` (`lines 776–794`,
    `2027–2116`): `poissonFiniteLikelihoodRatio`,
    `poissonPPLaw_eq_withDensity_of_isFiniteMeasure`,
    `poissonPPLaw_absolutelyContinuous_of_isFiniteMeasure`,
    `rnDeriv_poissonPPLaw_of_isFiniteMeasure`,
    `rnDeriv_poissonPPLaw_of_isFiniteMeasure_rnDeriv`.
  - `\label{rem:PoissonDensitySetFinite}` (`lines 802–817`, `912–914`):
    `poissonPPLaw_compl_poissonNoZeroSet_eq_zero_of_ac`,
    `rnDeriv_poissonPPLaw_of_isFiniteMeasure_of_mutuallyAC`.
  - `\label{the:LaBound}` (Lemma 7.3, `lines 2126–2156`):
    `measure_le_four_mul_add_three_mul_lintegral_sq_sqrt_sub_one`,
    `measure_le_four_mul_add_three_mul_lintegral_rnDeriv`,
    `measure_univ_le_four_mul_add_six_mul_ehellingerSq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_00294

open Filter Function InformationTheory MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Topology


section RealHelpers

private lemma le_four_add_three_mul_sq_sqrt_sub_one {t : ℝ} (ht : 0 ≤ t) :
    t ≤ 4 + 3 * (Real.sqrt t - 1) ^ 2 := by
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht
  linarith [sq_nonneg (2 * Real.sqrt t - 3), show 4 + 3 * (Real.sqrt t - 1) ^ 2 -
    Real.sqrt t ^ 2 = ((2 * Real.sqrt t - 3) ^ 2 + 5) / 2 by ring]


end RealHelpers

/-! ### 1. Zero-density support event $M_{\lambda,\mu}$ -/

section NoZeroSet

variable {S : Type*} [MeasurableSpace S]

/-- Support event $M_{\lambda,\mu} = \{\eta \in N(S) : \eta\{\varphi = 0\} = 0\}$ consisting of
point patterns assigning zero mass to the vanishing locus of a density `φ : S → ℝ`. -/
def poissonNoZeroSet (φ : S → ℝ) : Set (PointPattern S) := {η | η.1 {x | φ x = 0} = 0}

/-- Defining equation for `poissonNoZeroSet`. -/
theorem poissonNoZeroSet_def (φ : S → ℝ) :
    poissonNoZeroSet φ = {η | η.1 {x | φ x = 0} = 0} := (rfl)

@[simp, grind =]
theorem mem_poissonNoZeroSet_iff {φ : S → ℝ} {η : PointPattern S} :
    η ∈ poissonNoZeroSet φ ↔ η.1 {x | φ x = 0} = 0 := (Iff.rfl)

/-- For any measurable density `φ : S → ℝ`, `poissonNoZeroSet φ` is measurable in
`PointPattern S`. -/
@[measurability]
theorem measurableSet_poissonNoZeroSet {φ : S → ℝ} (hφ : Measurable φ) :
    MeasurableSet (poissonNoZeroSet φ) := by
  rw [poissonNoZeroSet_def]; simp_rw [← PointPattern.eval_def]
  exact measurableSet_eq_fun (measurable_eval (measurableSet_eq_fun hφ measurable_const))
    measurable_const

end NoZeroSet

/-! ### 2. Likelihood ratios of finite-intensity Poisson point patterns -/

section FiniteLikelihoodRatio

variable {S : Type*} [MeasurableSpace S]

/-- Likelihood ratio functional
$1_{M_{\lambda,\mu}}(\eta) \exp(\int_S (1 - \varphi) \, \mathrm{d}\mu +
\int_S \log \varphi \, \mathrm{d}\eta)$ for finite-intensity Poisson point pattern distributions. -/
def poissonFiniteLikelihoodRatio (φ : S → ℝ) (μ : Measure S) (η : PointPattern S) : ℝ≥0∞ :=
  (poissonNoZeroSet φ).indicator
    (fun η ↦ ENNReal.ofReal (Real.exp ((∫ x, (1 - φ x) ∂μ) + ∫ x, Real.log (φ x) ∂η.1))) η

/-- Defining equation for `poissonFiniteLikelihoodRatio`. -/
theorem poissonFiniteLikelihoodRatio_def (φ : S → ℝ) (μ : Measure S) (η : PointPattern S) :
    poissonFiniteLikelihoodRatio φ μ η =
      (poissonNoZeroSet φ).indicator
        (fun η ↦ ENNReal.ofReal (Real.exp ((∫ x, (1 - φ x) ∂μ) + ∫ x, Real.log (φ x) ∂η.1))) η :=
  (rfl)

/-- For any measurable `φ : S → ℝ` and measure `μ : Measure S`,
`poissonFiniteLikelihoodRatio φ μ` is measurable on `PointPattern S`. -/
@[fun_prop]
theorem measurable_poissonFiniteLikelihoodRatio {φ : S → ℝ} (hφ : Measurable φ) (μ : Measure S) :
    Measurable (poissonFiniteLikelihoodRatio φ μ) := by
  rw [funext (poissonFiniteLikelihoodRatio_def φ μ)]
  exact ((Real.continuous_exp.measurable.comp (measurable_const.add
    (PointPattern.measurable_integral (Real.measurable_log.comp hφ)))).ennreal_ofReal).indicator
    (measurableSet_poissonNoZeroSet hφ)

private lemma integrable_dirac_of_measurable {g : S → ℝ} (hg : Measurable g) (a : S) :
    Integrable g (Measure.dirac a) :=
  ⟨hg.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_eNorm, lintegral_dirac' a hg.eNorm]; exact eNorm_lt_top⟩

private lemma integral_dirac_of_measurable {g : S → ℝ} (hg : Measurable g) (a : S) :
    ∫ x, g x ∂Measure.dirac a = g a := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrable_dirac_of_measurable hg a),
    lintegral_dirac' a hg.ennreal_ofReal,
    lintegral_dirac' a (f := fun x ↦ ENNReal.ofReal (-g x)) hg.neg.ennreal_ofReal]
  rcases le_total 0 (g a) with h | h
  · rw [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr h), ENNReal.toReal_zero, sub_zero,
      ENNReal.toReal_ofReal h]
  · rw [ENNReal.ofReal_eq_zero.mpr h, ENNReal.toReal_zero, zero_sub,
      ENNReal.toReal_ofReal (neg_nonneg.mpr h), neg_neg]

private lemma integrable_finsetSum_dirac {ι : Type*} (s : Finset ι) {g : S → ℝ} (hg : Measurable g)
    (xs : ι → S) :
    Integrable g (∑ i ∈ s, Measure.dirac (xs i)) ∧
      ∫ x, g x ∂(∑ i ∈ s, Measure.dirac (xs i)) = ∑ i ∈ s, g (xs i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hdir := integrable_dirac_of_measurable hg (xs i)
    exact ⟨hdir.add_measure ih.1, by
      rw [integral_add_measure hdir ih.1, integral_dirac_of_measurable hg (xs i), ih.2]⟩

private lemma pointPatternEmbed_mem_poissonNoZeroSet_iff {φ : S → ℝ} (hφ : Measurable φ)
    (hφ0 : ∀ x, 0 ≤ φ x) (n : ℕ) (xs : Fin n → S) :
    pointPatternEmbed n xs ∈ poissonNoZeroSet φ ↔ ∀ i : Fin n, 0 < φ (xs i) := by
  have hZ : MeasurableSet {x : S | φ x = 0} := measurableSet_eq_fun hφ measurable_const
  rw [mem_poissonNoZeroSet_iff, coe_pointPatternEmbed, sum_apply]
  simp_rw [Measure.dirac_apply' _ hZ]; rw [Finset.sum_eq_zero_iff]
  refine forall_congr' fun i ↦ ?_
  if h0 : φ (xs i) = 0 then simp [h0] else simp [h0, lt_of_le_of_ne (hφ0 (xs i)) (Ne.symm h0)]

private lemma poissonFiniteLikelihoodRatio_pointPatternEmbed {φ : S → ℝ} (hφ : Measurable φ)
    (hφ0 : ∀ x, 0 ≤ φ x) (μ : Measure S) (n : ℕ) (xs : Fin n → S) :
    poissonFiniteLikelihoodRatio φ μ (pointPatternEmbed n xs) =
      ENNReal.ofReal (Real.exp (∫ x, (1 - φ x) ∂μ)) * ∏ i : Fin n, ENNReal.ofReal (φ (xs i)) := by
  rw [poissonFiniteLikelihoodRatio_def]
  by_cases hmem : pointPatternEmbed n xs ∈ poissonNoZeroSet φ
  · rw [indicator_of_mem hmem]
    have hpos := (pointPatternEmbed_mem_poissonNoZeroSet_iff hφ hφ0 n xs).mp hmem
    rw [coe_pointPatternEmbed, (integrable_finsetSum_dirac Finset.univ
        (g := fun x ↦ Real.log (φ x)) (Real.measurable_log.comp hφ) xs).2,
      Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
    congr 1; exact Finset.prod_congr rfl fun i _ ↦ by rw [Real.exp_log (hpos i)]
  · rw [indicator_of_notMem hmem]
    have hnot := mt (pointPatternEmbed_mem_poissonNoZeroSet_iff hφ hφ0 n xs).mpr hmem
    push Not at hnot; obtain ⟨i, hi⟩ := hnot
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ENNReal.ofReal_eq_zero.mpr hi), mul_zero]

private lemma lintegral_fin_prod {n : ℕ} {μ : Fin n → Measure S} [∀ i, SigmaFinite (μ i)]
    {f : Fin n → S → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ xs : Fin n → S, (∏ i, f i (xs i)) ∂Measure.pi μ = ∏ i, ∫⁻ x, f i x ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∫⁻ xs : Fin (n + 1) → S, (∏ i, f i (xs i)) ∂Measure.pi μ =
        ∫⁻ p : S × (Fin n → S), f 0 p.1 * (∏ i : Fin n, f i.succ (p.2 i))
          ∂((μ 0).prod (Measure.pi fun i ↦ μ i.succ)) := by
      rw [← (measurePreserving_piFinSuccAbove μ 0).symm.lintegral_comp_emb
        (MeasurableEquiv.measurableEmbedding _)]
      exact lintegral_congr fun p ↦ by
        simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.prod_univ_succ]
    have hm_tail : Measurable fun ys : Fin n → S ↦ ∏ i : Fin n, f i.succ (ys i) :=
      Finset.measurable_prod Finset.univ fun i _ ↦ (hf i.succ).comp (measurable_pi_apply i)
    rw [h1, lintegral_prod_mul (f := f 0) (g := fun ys : Fin n → S ↦ ∏ i : Fin n, f i.succ (ys i))
      (hf 0).aemeasurable hm_tail.aemeasurable, ih fun i ↦ hf i.succ]
    exact (Fin.prod_univ_succ fun i ↦ ∫⁻ x, f i x ∂μ i).symm

private lemma pi_smul_const (n : ℕ) {c : ℝ≥0∞} (hc : c ≠ ∞) (μ : Measure S) [IsFiniteMeasure μ] :
    (Measure.pi fun _ : Fin n ↦ c • μ) = (c ^ n) • Measure.pi (fun _ : Fin n ↦ μ) := by
  have _ : IsFiniteMeasure (c • μ) := ⟨ENNReal.mul_lt_top hc.lt_top (measure_lt_top μ _)⟩
  refine Measure.pi_eq fun s _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.pi_pi]; simp_rw [smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]

private lemma pi_withDensity_eq {la μ : Measure S} [IsFiniteMeasure la] [IsFiniteMeasure μ]
    {f : S → ℝ≥0∞} (hf : Measurable f) (hla : la = μ.withDensity f) (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ μ).withDensity (fun xs : Fin n → S ↦ ∏ i, f (xs i)) =
      Measure.pi fun _ : Fin n ↦ la := by
  symm; refine Measure.pi_eq fun s hs ↦ ?_
  have hpi_meas : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hpi_meas, ← lintegral_indicator hpi_meas]
  have hind (xs : Fin n → S) :
      (Set.univ.pi s).indicator (fun ys : Fin n → S ↦ ∏ i, f (ys i)) xs =
        ∏ i : Fin n, (s i).indicator f (xs i) := by
    by_cases hxs : xs ∈ Set.univ.pi s
    · rw [indicator_of_mem hxs]
      exact Finset.prod_congr rfl fun i _ ↦ (indicator_of_mem (hxs i trivial) f).symm
    · rw [indicator_of_notMem hxs]; simp only [mem_univ_pi, not_forall] at hxs
      obtain ⟨i, hi⟩ := hxs
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi f)).symm
  simp_rw [hind]; rw [lintegral_fin_prod fun i ↦ hf.indicator (hs i)]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [lintegral_indicator (hs i), ← withDensity_apply _ (hs i), ← hla]

private lemma lintegral_poissonPPLaw_eq_tsum_pi (Λ : Measure S) [IsFiniteMeasure Λ]
    {g : PointPattern S → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ η, g η ∂poissonPPLaw Λ =
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(Λ Set.univ).toReal) / (n.factorial : ℝ)) *
        ∫⁻ xs : Fin n → S, g (pointPatternEmbed n xs) ∂Measure.pi (fun _ : Fin n ↦ Λ) := by
  by_cases hΛ : Λ = 0
  · subst hΛ; rw [lintegral_poissonPPLaw_zero hg, tsum_eq_single 0]
    · simp [Measure.pi_of_empty (fun _ : Fin 0 ↦ (0 : Measure S))]
    · intro n hn; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      simp [show (Measure.pi fun _ : Fin (k + 1) ↦ (0 : Measure S)) = 0 from
        Measure.pi_eq fun _ _ ↦ by simp]
  · have huniv_ne0 : Λ Set.univ ≠ 0 := by rwa [ne_eq, Measure.measure_univ_eq_zero]
    have huniv_lt : Λ Set.univ < ∞ := measure_lt_top Λ Set.univ
    rw [lintegral_poissonPPLaw_finite Λ hg]; refine tsum_congr fun n ↦ ?_
    rw [pi_smul_const n (ENNReal.inv_ne_top.mpr huniv_ne0) Λ, lintegral_smul_measure,
      smul_eq_mul, ← mul_assoc]; congr 1
    let r : ℝ≥0 := (Λ Set.univ).toNNReal
    have hr_coe : (r : ℝ≥0∞) = Λ Set.univ := ENNReal.coe_toNNReal huniv_lt.ne
    have hr_pos : 0 < (r : ℝ) := ENNReal.toReal_pos huniv_ne0 huniv_lt.ne
    have hinv_pow : ((Λ Set.univ)⁻¹) ^ n = ENNReal.ofReal (((r : ℝ)⁻¹) ^ n) := by
      rw [← hr_coe, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_inv_of_pos hr_pos, ← ENNReal.ofReal_pow (by positivity)]
    rw [poissonMeasure_singleton, hinv_pow, ← ENNReal.ofReal_mul (by positivity)]; congr 1
    rw [inv_pow, div_mul_eq_mul_div, mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hr_pos.ne'), mul_one]
    rfl

private lemma integrable_of_withDensity_isFiniteMeasure {la μ : Measure S}
    [IsFiniteMeasure la] {φ : S → ℝ} (hφ : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hla : la = μ.withDensity (fun x ↦ ENNReal.ofReal (φ x))) :
    Integrable φ μ ∧ ∫ x, φ x ∂μ = (la Set.univ).toReal := by
  have hl : (∫⁻ x, ENNReal.ofReal (φ x) ∂μ) = la Set.univ := by
    rw [hla, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact ⟨⟨hφ.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hφ0), hl]
    exact measure_lt_top la Set.univ⟩, by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hφ0) hφ.aestronglyMeasurable, hl]⟩

/-- For finite intensity measures `la` and `μ` where `la` has nonnegative measurable density `φ`
with respect to `μ`, the Poisson point pattern distribution `poissonPPLaw la` equals
`(poissonPPLaw μ).withDensity (poissonFiniteLikelihoodRatio φ μ)`. -/
theorem poissonPPLaw_eq_withDensity_of_isFiniteMeasure {la μ : Measure S}
    [IsFiniteMeasure la] [IsFiniteMeasure μ] {φ : S → ℝ} (hφ : Measurable φ)
    (hφ0 : ∀ x, 0 ≤ φ x) (hla : la = μ.withDensity (fun x ↦ ENNReal.ofReal (φ x))) :
    poissonPPLaw la = (poissonPPLaw μ).withDensity (poissonFiniteLikelihoodRatio φ μ) := by
  obtain ⟨hφ_int, hφ_val⟩ := integrable_of_withDensity_isFiniteMeasure hφ hφ0 hla
  have hmu_int : ∫ x, (1 - φ x) ∂μ = (μ Set.univ).toReal - (la Set.univ).toReal := by
    rw [integral_sub (integrable_const 1) hφ_int, integral_const, Measure.real_def, smul_eq_mul,
      mul_one, hφ_val]
  ext C hC
  rw [withDensity_apply _ hC, ← lintegral_indicator hC, lintegral_poissonPPLaw_eq_tsum_pi μ
    ((measurable_poissonFiniteLikelihoodRatio hφ μ).indicator hC), ← lintegral_indicator_one hC,
    lintegral_poissonPPLaw_eq_tsum_pi la (measurable_one.indicator hC)]
  refine tsum_congr fun n ↦ ?_
  have hpre : MeasurableSet (pointPatternEmbed n ⁻¹' C) := (measurable_pointPatternEmbed n) hC
  have hpoint (xs : Fin n → S) :
      C.indicator (poissonFiniteLikelihoodRatio φ μ) (pointPatternEmbed n xs) =
        ENNReal.ofReal (Real.exp ((μ Set.univ).toReal - (la Set.univ).toReal)) *
          (pointPatternEmbed n ⁻¹' C).indicator
            (fun ys : Fin n → S ↦ ∏ i, ENNReal.ofReal (φ (ys i))) xs := by
    by_cases hxs : pointPatternEmbed n xs ∈ C
    · have hxs' : xs ∈ pointPatternEmbed n ⁻¹' C := hxs
      rw [indicator_of_mem hxs, indicator_of_mem hxs',
        poissonFiniteLikelihoodRatio_pointPatternEmbed hφ hφ0 μ n xs, hmu_int]
    · have hxs' : xs ∉ pointPatternEmbed n ⁻¹' C := hxs
      rw [indicator_of_notMem hxs, indicator_of_notMem hxs', mul_zero]
  simp_rw [hpoint]
  have hm_prod : Measurable fun ys : Fin n → S ↦ ∏ i, ENNReal.ofReal (φ (ys i)) :=
    Finset.measurable_prod Finset.univ fun i _ ↦ hφ.ennreal_ofReal.comp (measurable_pi_apply i)
  rw [lintegral_const_mul _ (hm_prod.indicator hpre), ← mul_assoc]
  have hcoef : ENNReal.ofReal (Real.exp (-(μ Set.univ).toReal) / (n.factorial : ℝ)) *
      ENNReal.ofReal (Real.exp ((μ Set.univ).toReal - (la Set.univ).toReal)) =
      ENNReal.ofReal (Real.exp (-(la Set.univ).toReal) / (n.factorial : ℝ)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
    rw [div_mul_eq_mul_div, ← Real.exp_add]; ring_nf
  rw [hcoef]; congr 1; rw [lintegral_indicator hpre, ← withDensity_apply _ hpre,
    pi_withDensity_eq hφ.ennreal_ofReal hla n, ← lintegral_indicator_one hpre]
  exact lintegral_congr fun xs ↦ by by_cases h : pointPatternEmbed n xs ∈ C <;> simp [h]

private lemma withDensity_ofReal_toReal_rnDeriv {la μ : Measure S}
    [SigmaFinite la] [SigmaFinite μ] (hla : la ≪ μ) :
    la = μ.withDensity (fun x ↦ ENNReal.ofReal (la.rnDeriv μ x).toReal) := by
  refine (Measure.withDensity_rnDeriv_eq la μ hla).symm.trans (withDensity_congr_ae ?_)
  filter_upwards [Measure.rnDeriv_ne_top la μ] with x hx; exact (ENNReal.ofReal_toReal hx).symm

private lemma rnDeriv_of_eq_withDensity {P Q : Measure (PointPattern S)}
    [SigmaFinite Q] {F : PointPattern S → ℝ≥0∞} (hF : Measurable F) (heq : P = Q.withDensity F) :
    P.rnDeriv Q =ᵐ[Q] F := by
  subst heq; exact Measure.rnDeriv_withDensity Q hF

/-- If `la` and `μ` are finite intensity measures on `S` with `la ≪ μ`, then
`poissonPPLaw la ≪ poissonPPLaw μ`. -/
theorem poissonPPLaw_absolutelyContinuous_of_isFiniteMeasure {la μ : Measure S}
    [IsFiniteMeasure la] [IsFiniteMeasure μ] (hla : la ≪ μ) :
    poissonPPLaw la ≪ poissonPPLaw μ := by
  rw [poissonPPLaw_eq_withDensity_of_isFiniteMeasure
    (Measure.measurable_rnDeriv la μ).ennreal_toReal (fun _ ↦ ENNReal.toReal_nonneg)
    (withDensity_ofReal_toReal_rnDeriv hla)]
  exact withDensity_absolutelyContinuous _ _

/-- Radon–Nikodym likelihood ratio formula for finite-intensity Poisson point pattern
distributions in terms of an explicit nonnegative measurable density `φ` of `la` with respect to
`μ`. -/
theorem rnDeriv_poissonPPLaw_of_isFiniteMeasure {la μ : Measure S}
    [IsFiniteMeasure la] [IsFiniteMeasure μ] {φ : S → ℝ} (hφ : Measurable φ)
    (hφ0 : ∀ x, 0 ≤ φ x) (hla : la = μ.withDensity (fun x ↦ ENNReal.ofReal (φ x))) :
    (poissonPPLaw la).rnDeriv (poissonPPLaw μ) =ᵐ[poissonPPLaw μ]
      poissonFiniteLikelihoodRatio φ μ :=
  rnDeriv_of_eq_withDensity (measurable_poissonFiniteLikelihoodRatio hφ μ)
    (poissonPPLaw_eq_withDensity_of_isFiniteMeasure hφ hφ0 hla)

/-- Canonical Radon–Nikodym likelihood ratio formula for finite-intensity Poisson point pattern
distributions when `la ≪ μ`, expressed directly via `(la.rnDeriv μ x).toReal`. -/
theorem rnDeriv_poissonPPLaw_of_isFiniteMeasure_rnDeriv {la μ : Measure S}
    [IsFiniteMeasure la] [IsFiniteMeasure μ] (hla : la ≪ μ) :
    (poissonPPLaw la).rnDeriv (poissonPPLaw μ) =ᵐ[poissonPPLaw μ]
      poissonFiniteLikelihoodRatio (fun x ↦ (la.rnDeriv μ x).toReal) μ :=
  rnDeriv_poissonPPLaw_of_isFiniteMeasure (Measure.measurable_rnDeriv la μ).ennreal_toReal
    (fun _ ↦ ENNReal.toReal_nonneg) (withDensity_ofReal_toReal_rnDeriv hla)

/-- If `la` has measurable density `φ` with respect to a sigma-finite intensity `μ` and `μ ≪ la`,
then `(poissonNoZeroSet φ)ᶜ` has zero `poissonPPLaw μ`-probability. -/
theorem poissonPPLaw_compl_poissonNoZeroSet_eq_zero_of_ac {la μ : Measure S} [SigmaFinite μ]
    {φ : S → ℝ} (hφ : Measurable φ)
    (hla : la = μ.withDensity (fun x ↦ ENNReal.ofReal (φ x))) (hμ : μ ≪ la) :
    poissonPPLaw μ (poissonNoZeroSet φ)ᶜ = 0 := by
  let Z : Set S := {x | φ x = 0}
  have hZ : MeasurableSet Z := measurableSet_eq_fun hφ measurable_const
  have hlaZ : la Z = 0 := by
    rw [hla]; exact measure_mono_null (fun x (hx : φ x = 0) ↦ by simp [hx])
      (withDensity_apply_eq_zero_set hφ.ennreal_ofReal)
  have hl : ∫⁻ η, PointPattern.eval Z η ∂poissonPPLaw μ = 0 := by
    simp_rw [PointPattern.eval_def]
    rw [← Measure.bind_apply hZ measurable_subtype_coe.aemeasurable,
      (isPoissonRandomMeasure_poissonPPLaw μ).bind_eq]; exact hμ hlaZ
  have hae : ∀ᵐ η ∂poissonPPLaw μ, η ∈ poissonNoZeroSet φ := by
    filter_upwards [(lintegral_eq_zero_iff (measurable_eval hZ)).mp hl] with η hη
    rw [mem_poissonNoZeroSet_iff]; simpa only [PointPattern.eval_def, Pi.zero_apply] using hη
  exact ae_iff.mp hae

/-- Under mutually absolutely continuous finite intensity measures `la` and `μ`, the indicator of
`poissonNoZeroSet` may be omitted from the Radon–Nikodym derivative of `poissonPPLaw la` with
respect to `poissonPPLaw μ`. -/
theorem rnDeriv_poissonPPLaw_of_isFiniteMeasure_of_mutuallyAC {la μ : Measure S}
    [IsFiniteMeasure la] [IsFiniteMeasure μ] (hla : la ≪ μ) (hμ : μ ≪ la) :
    (poissonPPLaw la).rnDeriv (poissonPPLaw μ) =ᵐ[poissonPPLaw μ]
      fun η ↦ ENNReal.ofReal
        (Real.exp ((∫ x, (1 - (la.rnDeriv μ x).toReal) ∂μ) +
          ∫ x, Real.log (la.rnDeriv μ x).toReal ∂η.1)) := by
  have hae_mem : ∀ᵐ η ∂poissonPPLaw μ, η ∈ poissonNoZeroSet (fun x ↦ (la.rnDeriv μ x).toReal) :=
    ae_iff.mpr (poissonPPLaw_compl_poissonNoZeroSet_eq_zero_of_ac
      (Measure.measurable_rnDeriv la μ).ennreal_toReal (withDensity_ofReal_toReal_rnDeriv hla) hμ)
  filter_upwards [rnDeriv_poissonPPLaw_of_isFiniteMeasure_rnDeriv hla, hae_mem] with η hrn hmem
  rw [hrn, poissonFiniteLikelihoodRatio_def, indicator_of_mem hmem]

end FiniteLikelihoodRatio

/-! ### 3. Intensity domination via Hellinger integrals -/

section IntensityBound

variable {S : Type*} [MeasurableSpace S]

/-- For any measure `μ`, nonnegative measurable density `φ : S → ℝ` with
`la = μ.withDensity (fun x ↦ ENNReal.ofReal (φ x))`, and measurable set `B ⊆ S`,
`la B ≤ 4 * μ B + 3 * ∫⁻ x in B, ENNReal.ofReal ((√(φ x) - 1)²) ∂μ`. -/
theorem measure_le_four_mul_add_three_mul_lintegral_sq_sqrt_sub_one {la μ : Measure S}
    {φ : S → ℝ} (hφ : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hla : la = μ.withDensity (fun x ↦ ENNReal.ofReal (φ x))) {B : Set S} (hB : MeasurableSet B) :
    la B ≤ 4 * μ B + 3 * ∫⁻ x in B, ENNReal.ofReal ((Real.sqrt (φ x) - 1) ^ 2) ∂μ := by
  have hsq_meas : Measurable fun x ↦ ENNReal.ofReal ((Real.sqrt (φ x) - 1) ^ 2) :=
    (((Real.continuous_sqrt.measurable.comp hφ).sub measurable_const).pow_const 2).ennreal_ofReal
  have hpt (x : S) : ENNReal.ofReal (φ x) ≤
      4 + 3 * ENNReal.ofReal ((Real.sqrt (φ x) - 1) ^ 2) := by
    refine (ENNReal.ofReal_le_ofReal (le_four_add_three_mul_sq_sqrt_sub_one (hφ0 x))).trans_eq ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity)]
    norm_num
  rw [hla, withDensity_apply _ hB]
  refine (lintegral_mono hpt).trans_eq ?_
  rw [lintegral_add_left measurable_const, setLIntegral_const, lintegral_const_mul _ hsq_meas]

/-- Canonical Radon–Nikodym version of the local intensity upper bound: for sigma-finite measures
`la ≪ μ` and measurable `B ⊆ S`,
`la B ≤ 4 * μ B + 3 * ∫⁻ x in B, ENNReal.ofReal ((√(la.rnDeriv μ x).toReal - 1)²) ∂μ`. -/
theorem measure_le_four_mul_add_three_mul_lintegral_rnDeriv {la μ : Measure S}
    [SigmaFinite la] [SigmaFinite μ] (hla : la ≪ μ) {B : Set S} (hB : MeasurableSet B) :
    la B ≤ 4 * μ B +
      3 * ∫⁻ x in B, ENNReal.ofReal ((Real.sqrt (la.rnDeriv μ x).toReal - 1) ^ 2) ∂μ :=
  measure_le_four_mul_add_three_mul_lintegral_sq_sqrt_sub_one
    (Measure.measurable_rnDeriv la μ).ennreal_toReal (fun _ ↦ ENNReal.toReal_nonneg)
    (withDensity_ofReal_toReal_rnDeriv hla) hB

/-- Total-mass Hellinger bound: for sigma-finite measures `la ≪ μ`,
`la Set.univ ≤ 4 * μ Set.univ + 6 * InformationTheory.ehellingerSq la μ`. -/
theorem measure_univ_le_four_mul_add_six_mul_ehellingerSq {la μ : Measure S}
    [SigmaFinite la] [SigmaFinite μ] (hla : la ≪ μ) :
    la Set.univ ≤ 4 * μ Set.univ + 6 * InformationTheory.ehellingerSq la μ := by
  let φ_nn : S → ℝ≥0 := fun x ↦ (la.rnDeriv μ x).toNNReal
  have hla_wd : la = μ.withDensity (fun x ↦ (φ_nn x : ℝ≥0∞)) := by
    refine (Measure.withDensity_rnDeriv_eq la μ hla).symm.trans (withDensity_congr_ae ?_)
    filter_upwards [Measure.rnDeriv_ne_top la μ] with x hx; exact (ENNReal.coe_toNNReal hx).symm
  have hhell := ehellingerSq_eq_lintegral_of_ac (φ := φ_nn)
    (Measure.measurable_rnDeriv la μ).ennreal_toNNReal hla_wd
  change InformationTheory.ehellingerSq la μ =
    2⁻¹ * ∫⁻ x, ENNReal.ofReal ((Real.sqrt (la.rnDeriv μ x).toReal - 1) ^ 2) ∂μ at hhell
  rw [hhell, ← mul_assoc, show (6 : ℝ≥0∞) = 3 * 2 by norm_num, mul_assoc (3 : ℝ≥0∞) 2 2⁻¹,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one, ← setLIntegral_univ]
  exact measure_le_four_mul_add_three_mul_lintegral_rnDeriv hla MeasurableSet.univ

end IntensityBound

end Papers.arxiv_2404_00294
