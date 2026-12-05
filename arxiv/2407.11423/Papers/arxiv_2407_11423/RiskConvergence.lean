module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Virginia X. He, Matt P. Wand, "The Grouped
   Horseshoe distribution and its statistical properties", arXiv:2407.11423,
   https://arxiv.org/abs/2407.11423. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Papers.arxiv_2407_11423.Density

import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Cesàro-Average Risk Convergence Rates for the Grouped Horseshoe Prior

Formalization of Section 3.3, Result 4, and Section 9 of Virginia X. He and Matt P. Wand,
*The Grouped Horseshoe distribution and its statistical properties* (`arXiv:2407.11423`).

## Main declarations

- `Papers.arxiv_2407_11423.klDiv_isotropicGaussian_eq`: isotropic Gaussian KL divergence.
- `Papers.arxiv_2407_11423.ghsProductSamplingMeasure`,
  `Papers.arxiv_2407_11423.ghsPredictiveMixtureMeasure`, and
  `Papers.arxiv_2407_11423.ghsCesaroRisk`: sampling law, Bayes mixture, and Cesàro risk $R_n$.
- `Papers.arxiv_2407_11423.ghsCesaroRisk_le_klBall_bound`: Eq..
- `Papers.arxiv_2407_11423.integral_closedBall_zero_one_groupedHorseshoePDFReal` and
  `Papers.arxiv_2407_11423.ghsCesaroRisk_zero_one_bound`: Eq. and
  super-efficiency rate for $\boldsymbol{\theta}^0 = \mathbf{0}, d = 1$.
- `Papers.arxiv_2407_11423.integral_closedBall_zero_groupedHorseshoePDFReal` and
  `Papers.arxiv_2407_11423.ghsCesaroRisk_zero_two_le_bound`: Eq.
  and rate for $\boldsymbol{\theta}^0 = \mathbf{0}, d \ge 2$.
- `Papers.arxiv_2407_11423.ghsCesaroRisk_ne_zero_bound` and
  `Papers.arxiv_2407_11423.ghsCesaroRisk_rate_summary`: nonzero case and Result 4.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2407_11423

/-! ### 1. Isotropic Gaussian KL Divergence, Predictive Risk, and Barron's Bound -/
private abbrev isoCov (d : ℕ) (sigma : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (sigma ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)
private abbrev isoPDF (d : ℕ) (sigma : ℝ) (theta x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal theta (isoCov d sigma) x
private lemma inv_smul_one_toEuclideanLin (d : ℕ) {v : ℝ} (hv : v ≠ 0)
    (z : EuclideanSpace ℝ (Fin d)) :
    ((v • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹.toEuclideanLin z) = v⁻¹ • z := by
  rw [show (v • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = v⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) from
    Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hv,
        one_smul])]
  ext i; simp [Matrix.toEuclideanLin]
private lemma norm_sub_le_of_mem_closedBall {E : Type*} [SeminormedAddCommGroup E]
    {x y z : E} {r : ℝ} (hy : y ∈ Metric.closedBall z r) :
    ‖x - y‖ ≤ ‖x - z‖ + r := by
  rw [mem_closedBall, dist_eq_norm] at hy
  exact (show ‖x - y‖ = ‖(x - z) + (z - y)‖ by abel_nf).trans_le
    ((norm_add_le _ _).trans (by rw [norm_sub_rev z y]; gcongr))

/-- Closed-form Kullback–Leibler divergence between two $d$-dimensional isotropic Gaussian laws. -/
theorem klDiv_isotropicGaussian_eq (d : ℕ) {sigma : ℝ} (hsigma : 0 < sigma)
    (theta0 theta : EuclideanSpace ℝ (Fin d)) :
    (InformationTheory.klDiv
        (ProbabilityTheory.multivariateGaussian theta0
          ((sigma ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (ProbabilityTheory.multivariateGaussian theta
          ((sigma ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))).toReal =
      ‖theta - theta0‖ ^ 2 / (2 * sigma ^ 2) := by
  have hv : 0 < sigma ^ 2 := sq_pos_of_pos hsigma
  rw [InformationTheory.toReal_klDiv_multivariateGaussian_same_cov theta0 theta
      (Matrix.PosDef.one.smul hv),
    inv_smul_one_toEuclideanLin d hv.ne', inner_smul_right, real_inner_self_eq_norm_sq]; ring

/-- Joint sampling distribution of $n$ i.i.d. observations from
$N(\boldsymbol{\theta}^0, \sigma^2 \mathbf{I}_d)$. -/
@[expose] def ghsProductSamplingMeasure (d n : ℕ) (sigma : ℝ)
    (theta0 : EuclideanSpace ℝ (Fin d)) : Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun _ : Fin n ↦
    ProbabilityTheory.multivariateGaussian theta0
      ((sigma ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))

/-- Definitional unfolding lemma for `ghsProductSamplingMeasure`. -/
theorem ghsProductSamplingMeasure_def (d n : ℕ) (sigma : ℝ)
    (theta0 : EuclideanSpace ℝ (Fin d)) :
    ghsProductSamplingMeasure d n sigma theta0 =
      Measure.pi fun _ : Fin n ↦
        ProbabilityTheory.multivariateGaussian theta0
          ((sigma ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := rfl

/-- Marginal Bayes mixture distribution $M_n$ on $(\mathbb{R}^d)^n$ under the Grouped Horseshoe
prior $\mathfrak{p}_{\mathrm{HS}, d}$. -/
@[expose] def ghsPredictiveMixtureMeasure (d n : ℕ) (sigma : ℝ) :
    Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun y : Fin n → EuclideanSpace ℝ (Fin d) ↦
    ∫⁻ theta : EuclideanSpace ℝ (Fin d), ENNReal.ofReal
      ((∏ i : Fin n,
        TauCeti.Probability.multivariateGaussianPDFReal theta
          ((sigma ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) (y i)) *
        groupedHorseshoePDFReal d theta)

/-- Definitional unfolding lemma for `ghsPredictiveMixtureMeasure`. -/
theorem ghsPredictiveMixtureMeasure_def (d n : ℕ) (sigma : ℝ) :
    ghsPredictiveMixtureMeasure d n sigma =
      volume.withDensity fun y : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ∫⁻ theta : EuclideanSpace ℝ (Fin d), ENNReal.ofReal
          ((∏ i : Fin n,
            TauCeti.Probability.multivariateGaussianPDFReal theta
              ((sigma ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) (y i)) *
            groupedHorseshoePDFReal d theta) := rfl

/-- Cesàro-average Kullback–Leibler risk
$R_n = \frac{1}{n} \mathrm{KL}(P_{\boldsymbol{\theta}^0}^{(n)} \,\|\, M_n)$
(Section 3.3 and Section 9 of `arXiv:2407.11423`). -/
@[expose] def ghsCesaroRisk (d n : ℕ) (sigma : ℝ)
    (theta0 : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (n : ℝ)) *
    (InformationTheory.klDiv
      (ghsProductSamplingMeasure d n sigma theta0)
      (ghsPredictiveMixtureMeasure d n sigma)).toReal

/-- Definitional unfolding lemma for `ghsCesaroRisk`. -/
theorem ghsCesaroRisk_def (d n : ℕ) (sigma : ℝ)
    (theta0 : EuclideanSpace ℝ (Fin d)) :
    ghsCesaroRisk d n sigma theta0 =
      (1 / (n : ℝ)) *
        (InformationTheory.klDiv
          (ghsProductSamplingMeasure d n sigma theta0)
          (ghsPredictiveMixtureMeasure d n sigma)).toReal := rfl
private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (F : ι → α → ℝ) (hF : ∀ i ∈ s, Integrable (F i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, F i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))
private lemma integral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (F : ι → α → ℝ) (hF : ∀ i ∈ s, Integrable (F i) μ) :
    (∫ a, ∑ i ∈ s, F i a ∂μ) = ∑ i ∈ s, ∫ a, F i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hF i (Finset.mem_insert_self i s))
      (integrable_sum_finset s F fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)]
private lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul_le_mul (hle i (Finset.mem_insert_self i s))
      (ih (fun j hj ↦ h0 j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hle j (Finset.mem_insert_of_mem hj)))
      (Finset.prod_nonneg fun j hj ↦ h0 j (Finset.mem_insert_of_mem hj))
      (le_trans (h0 i (Finset.mem_insert_self i s)) (hle i (Finset.mem_insert_self i s)))
private lemma isotropic_multivariateGaussianPDFReal_eq (d : ℕ) {sigma : ℝ} (hsigma : 0 < sigma)
    (theta x : EuclideanSpace ℝ (Fin d)) :
    isoPDF d sigma theta x =
      (2 * Real.pi * sigma ^ 2) ^ (-(d : ℝ) / 2) *
        Real.exp (-‖x - theta‖ ^ 2 / (2 * sigma ^ 2)) := by
  have hv : 0 < sigma ^ 2 := sq_pos_of_pos hsigma
  dsimp only [isoPDF]
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [isoCov, Fintype.card_fin, Matrix.det_smul, Matrix.det_one, mul_one]
  rw [← rpow_natCast (sigma ^ 2) d, ← rpow_mul hv.le,
    show ((d : ℝ) * (-(1 : ℝ) / 2)) = -(d : ℝ) / 2 by ring,
    inv_smul_one_toEuclideanLin d hv.ne', inner_smul_right, real_inner_self_eq_norm_sq,
    ← mul_rpow (by positivity) hv.le]; congr 2; ring
private lemma isotropic_multivariateGaussianPDFReal_le (d : ℕ) {sigma : ℝ} (hsigma : 0 < sigma)
    (theta x : EuclideanSpace ℝ (Fin d)) :
    isoPDF d sigma theta x ≤ (2 * Real.pi * sigma ^ 2) ^ (-(d : ℝ) / 2) := by
  rw [isotropic_multivariateGaussianPDFReal_eq d hsigma theta x]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
private lemma log_isoPDF_eq (d : ℕ) {sigma : ℝ} (hsigma : 0 < sigma)
    (theta x : EuclideanSpace ℝ (Fin d)) :
    Real.log (isoPDF d sigma theta x) =
      (-(d : ℝ) / 2) * Real.log (2 * Real.pi * sigma ^ 2) -
        ‖x - theta‖ ^ 2 / (2 * sigma ^ 2) := by
  rw [isotropic_multivariateGaussianPDFReal_eq d hsigma theta x,
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_rpow (by positivity), Real.log_exp]; ring
private lemma lintegral_pi_prod_eq_prod_lintegral {E : Type*} [MeasureSpace E]
    [SigmaFinite (volume : Measure E)] :
    ∀ (n : ℕ) (f : Fin n → E → ℝ≥0∞) (_hf : ∀ i, Measurable (f i))
      (s : Fin n → Set E) (_hs : ∀ i, MeasurableSet (s i)),
      ∫⁻ y in Set.univ.pi s, ∏ i : Fin n, f i (y i) = ∏ i : Fin n, ∫⁻ x in s i, f i x
  | 0, _, _, _, _ => by simp [MeasureTheory.volume_pi_pi]
  | n + 1, f, hf, s, hs => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ E) 0
    have hmp : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ E) 0
    have hpre : Set.univ.pi s = e ⁻¹' (s 0 ×ˢ Set.univ.pi fun j : Fin n ↦ s j.succ) := by
      ext y; simp only [Set.mem_pi, Set.mem_univ, forall_true_left, mem_preimage, mem_prod, e,
        MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_zero]
      exact ⟨fun hy ↦ ⟨hy 0, fun j ↦ hy j.succ⟩, fun ⟨h0, htail⟩ i ↦ Fin.cases h0 htail i⟩
    have hfun : ∀ y : Fin (n + 1) → E,
        (Set.univ.pi s).indicator (fun y ↦ ∏ i : Fin (n + 1), f i (y i)) y =
          (s 0).indicator (f 0) (e y).1 *
            (Set.univ.pi fun j : Fin n ↦ s j.succ).indicator
              (fun z ↦ ∏ j : Fin n, f j.succ (z j)) (e y).2 := by
      intro y; by_cases hy : y ∈ Set.univ.pi s
      · have hy' : e y ∈ s 0 ×ˢ Set.univ.pi fun j : Fin n ↦ s j.succ := by
          rw [← mem_preimage, ← hpre]; exact hy
        rw [indicator_of_mem hy, indicator_of_mem hy'.1, indicator_of_mem hy'.2,
          Fin.prod_univ_succ]; rfl
      · have hnot : ¬ ((e y).1 ∈ s 0 ∧ (e y).2 ∈ Set.univ.pi fun j : Fin n ↦ s j.succ) :=
          fun h ↦ hy (hpre ▸ h)
        by_cases hy0 : (e y).1 ∈ s 0
        · rw [indicator_of_notMem hy, indicator_of_notMem (fun h1 ↦ hnot ⟨hy0, h1⟩), mul_zero]
        · rw [indicator_of_notMem hy, indicator_of_notMem hy0, zero_mul]
    have hg0 : Measurable ((s 0).indicator (f 0)) := (hf 0).indicator (hs 0)
    have hg1 : Measurable ((Set.univ.pi fun j : Fin n ↦ s j.succ).indicator
        (fun z : Fin n → E ↦ ∏ j : Fin n, f j.succ (z j))) :=
      (Finset.measurable_prod _ fun j _ ↦ (hf j.succ).comp (measurable_pi_apply j)).indicator
        (.univ_pi fun j ↦ hs j.succ)
    let G : E × (Fin n → E) → ℝ≥0∞ := fun p ↦
      (s 0).indicator (f 0) p.1 *
        (Set.univ.pi fun j : Fin n ↦ s j.succ).indicator
          (fun z ↦ ∏ j : Fin n, f j.succ (z j)) p.2
    rw [← lintegral_indicator (.univ_pi hs), lintegral_congr hfun,
      hmp.lintegral_comp_emb e.measurableEmbedding G,
      Measure.volume_eq_prod,
      MeasureTheory.lintegral_prod G
        ((hg0.comp measurable_fst).mul (hg1.comp measurable_snd)).aemeasurable]
    dsimp only [G]
    simp_rw [lintegral_const_mul _ hg1]
    rw [lintegral_mul_const _ hg0, lintegral_indicator (hs 0),
      lintegral_indicator (s := Set.univ.pi fun j : Fin n ↦ s j.succ)
        (.univ_pi fun j ↦ hs j.succ),
      lintegral_pi_prod_eq_prod_lintegral n _ (fun j ↦ hf j.succ) _ (fun j ↦ hs j.succ),
      Fin.prod_univ_succ]
private lemma ghsProductSamplingMeasure_eq_withDensity (d n : ℕ) {sigma : ℝ} (hsigma : 0 < sigma)
    (theta0 : EuclideanSpace ℝ (Fin d)) :
    ghsProductSamplingMeasure d n sigma theta0 =
      volume.withDensity fun y : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (∏ i : Fin n, isoPDF d sigma theta0 (y i)) := by
  have hS : (isoCov d sigma).PosDef := Matrix.PosDef.one.smul (sq_pos_of_pos hsigma)
  rw [ghsProductSamplingMeasure_def]
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [withDensity_apply _ (.univ_pi hs)]
  simp_rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦
    TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _]
  rw [lintegral_pi_prod_eq_prod_lintegral n (fun _ x ↦ ENNReal.ofReal (isoPDF d sigma theta0 x))
    (fun _ ↦ ENNReal.measurable_ofReal.comp
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal _ _)) s hs]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS theta0,
    withDensity_apply _ (hs i), TauCeti.Probability.multivariateGaussianPDF_def]
private def ghsMixtureDensityReal (d n : ℕ) (sigma : ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ theta : EuclideanSpace ℝ (Fin d),
    (∏ i : Fin n, isoPDF d sigma theta (y i)) * groupedHorseshoePDFReal d theta
private lemma measurable_isotropicGaussianPDFReal_comp {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [OpensMeasurableSpace α] (d : ℕ) {sigma : ℝ} (hsigma : 0 < sigma)
    {f g : α → EuclideanSpace ℝ (Fin d)} (hf : Continuous f) (hg : Continuous g) :
    Measurable fun a : α ↦ isoPDF d sigma (f a) (g a) := by
  rw [show (fun a : α ↦ isoPDF d sigma (f a) (g a)) = fun a ↦
    (2 * Real.pi * sigma ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-‖g a - f a‖ ^ 2 / (2 * sigma ^ 2)) from
    funext fun a ↦ isotropic_multivariateGaussianPDFReal_eq d hsigma (f a) (g a)]
  fun_prop
private lemma measurable_ghsMixtureIntegrand_uncurry (d n : ℕ) {sigma : ℝ} (hsigma : 0 < sigma) :
    Measurable (Function.uncurry fun (y : Fin n → EuclideanSpace ℝ (Fin d))
      (theta : EuclideanSpace ℝ (Fin d)) ↦
      (∏ i : Fin n, isoPDF d sigma theta (y i)) * groupedHorseshoePDFReal d theta) :=
  (Finset.measurable_prod _ fun i _ ↦
    measurable_isotropicGaussianPDFReal_comp d hsigma continuous_snd
      ((continuous_apply i).comp continuous_fst)).mul
    ((measurable_groupedHorseshoePDFReal d).comp measurable_snd)
private lemma integrable_ghsMixtureIntegrand {d : ℕ} (hd : 1 ≤ d) (n : ℕ) {sigma : ℝ}
    (hsigma : 0 < sigma) (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    Integrable (fun theta : EuclideanSpace ℝ (Fin d) ↦
      (∏ i : Fin n, isoPDF d sigma theta (y i)) * groupedHorseshoePDFReal d theta) := by
  let C0 : ℝ := ((2 * Real.pi * sigma ^ 2) ^ (-(d : ℝ) / 2)) ^ n
  refine ((integrable_groupedHorseshoePDFReal hd).const_mul C0).mono'
    ((measurable_ghsMixtureIntegrand_uncurry d n hsigma).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun theta ↦ ?_)
  have hp0 : 0 ≤ ∏ i : Fin n, isoPDF d sigma theta (y i) :=
    Finset.prod_nonneg fun i _ ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _
  have hple : (∏ i : Fin n, isoPDF d sigma theta (y i)) ≤ C0 :=
    (finset_prod_le_prod Finset.univ _ _
      (fun i _ ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)
      (fun i _ ↦ isotropic_multivariateGaussianPDFReal_le d hsigma theta (y i))).trans_eq
      (by simp [C0])
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp0 (groupedHorseshoePDFReal_nonneg d theta))]
  exact mul_le_mul_of_nonneg_right hple (groupedHorseshoePDFReal_nonneg d theta)
private lemma ghsPredictiveMixtureMeasure_eq_withDensity {d : ℕ} (hd : 1 ≤ d) (n : ℕ)
    {sigma : ℝ} (hsigma : 0 < sigma) :
    ghsPredictiveMixtureMeasure d n sigma =
      volume.withDensity fun y : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (ghsMixtureDensityReal d n sigma y) := by
  rw [ghsPredictiveMixtureMeasure_def]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_ghsMixtureIntegrand hd n hsigma y)
    (Filter.Eventually.of_forall fun theta ↦ mul_nonneg
      (Finset.prod_nonneg fun i _ ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)
      (groupedHorseshoePDFReal_nonneg d theta))).symm
private lemma measurable_ghsMixtureDensityReal (d n : ℕ) {sigma : ℝ} (hsigma : 0 < sigma) :
    Measurable (ghsMixtureDensityReal d n sigma) :=
  (measurable_ghsMixtureIntegrand_uncurry d n
    hsigma).stronglyMeasurable.integral_prod_right'.measurable
private lemma ghsPredictiveMixtureMeasure_univ {d : ℕ} (hd : 1 ≤ d) (n : ℕ)
    {sigma : ℝ} (hsigma : 0 < sigma) :
    ghsPredictiveMixtureMeasure d n sigma univ = 1 := by
  rw [ghsPredictiveMixtureMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  let F : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun y theta ↦ ENNReal.ofReal
      ((∏ i : Fin n, isoPDF d sigma theta (y i)) * groupedHorseshoePDFReal d theta)
  have hFmeas : Measurable (Function.uncurry F) :=
    ENNReal.measurable_ofReal.comp (measurable_ghsMixtureIntegrand_uncurry d n hsigma)
  change (∫⁻ y, ∫⁻ theta, F y theta) = 1
  rw [lintegral_lintegral_swap hFmeas.aemeasurable]
  simp_rw [show ∀ theta : EuclideanSpace ℝ (Fin d),
      (∫⁻ y, F y theta) = ENNReal.ofReal (groupedHorseshoePDFReal d theta) from fun theta ↦ by
    have hmeas_y : Measurable fun y : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (∏ i : Fin n, isoPDF d sigma theta (y i)) :=
      ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ ↦
        (TauCeti.Probability.measurable_multivariateGaussianPDFReal theta _).comp
          (measurable_pi_apply i))
    rw [show (fun y : Fin n → EuclideanSpace ℝ (Fin d) ↦ F y theta) = fun y ↦
        ENNReal.ofReal (groupedHorseshoePDFReal d theta) *
          ENNReal.ofReal (∏ i : Fin n, isoPDF d sigma theta (y i)) from funext fun y ↦ by
        dsimp only [F]; rw [mul_comm, ENNReal.ofReal_mul (groupedHorseshoePDFReal_nonneg d theta)],
      lintegral_const_mul _ hmeas_y, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← ghsProductSamplingMeasure_eq_withDensity d n hsigma theta,
      ghsProductSamplingMeasure_def, measure_univ, mul_one]]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_groupedHorseshoePDFReal hd)
    (Filter.Eventually.of_forall fun theta ↦ groupedHorseshoePDFReal_nonneg d theta),
    integral_groupedHorseshoePDFReal_eq_one hd, ENNReal.ofReal_one]
private lemma ghsBallPriorMass_pos {d : ℕ} (hd : 1 ≤ d)
    (theta0 : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    0 < ∫ theta in Metric.closedBall theta0 r, groupedHorseshoePDFReal d theta := by
  have hne : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  refine lt_of_lt_of_le ?_ (setIntegral_mono_set
    (integrable_groupedHorseshoePDFReal hd).integrableOn
    (Filter.Eventually.of_forall fun theta ↦ groupedHorseshoePDFReal_nonneg d theta)
    (Filter.Eventually.of_forall Metric.ball_subset_closedBall))
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun theta ↦ groupedHorseshoePDFReal_nonneg d theta)
    (integrable_groupedHorseshoePDFReal hd).integrableOn]
  have hsub : Metric.ball theta0 r \ {0} ⊆
      Function.support (groupedHorseshoePDFReal d) ∩ Metric.ball theta0 r := by
    rintro theta ⟨hmem, hne0⟩; rw [mem_singleton_iff] at hne0
    exact ⟨(groupedHorseshoePDFReal_pos_of_ne_zero d hne0).ne', hmem⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [measure_sdiff_null (measure_singleton 0)]; exact measure_ball_pos volume theta0 hr

/-- **Barron's Prior-Mass Risk Bound** (Barron 1987 / Bhadra et al. 2017 Proposition 1,
Eq. `\label{eq:CarmenH}` of `arXiv:2407.11423`): for $d \ge 1$, $n \ge 1$, and $\sigma > 0$,
$$R_n \le \frac{1}{n} - \frac{1}{n} \log \left(
\int_{\|\boldsymbol{\theta} - \boldsymbol{\theta}^0\| \le \sigma\sqrt{2/n}}
\mathfrak{p}_{\mathrm{HS}, d}(\boldsymbol{\theta})\,d\boldsymbol{\theta} \right).$$ -/
theorem ghsCesaroRisk_le_klBall_bound {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {sigma : ℝ} (hsigma : 0 < sigma) (theta0 : EuclideanSpace ℝ (Fin d)) :
    ghsCesaroRisk d n sigma theta0 ≤
      (1 : ℝ) / n -
        (1 / (n : ℝ)) *
          Real.log (∫ theta in Metric.closedBall theta0 (sigma * Real.sqrt (2 / (n : ℝ))),
            groupedHorseshoePDFReal d theta) := by
  have hv : 0 < sigma ^ 2 := sq_pos_of_pos hsigma
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS : (isoCov d sigma).PosDef := Matrix.PosDef.one.smul hv
  let r : ℝ := sigma * Real.sqrt (2 / (n : ℝ))
  have hr : 0 < r := by positivity
  let A : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall theta0 r
  let piA : ℝ := ∫ theta in A, groupedHorseshoePDFReal d theta
  have hpiA : 0 < piA := ghsBallPriorMass_pos hd theta0 hr
  let μA : Measure (EuclideanSpace ℝ (Fin d)) :=
    (ENNReal.ofReal piA)⁻¹ • ((groupedHorseshoeMeasure d).restrict A)
  have hμA_univ : μA univ = 1 := by
    dsimp only [μA]
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      groupedHorseshoeMeasure_def, withDensity_apply _ measurableSet_closedBall,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_groupedHorseshoePDFReal hd).integrableOn
        (Filter.Eventually.of_forall fun theta ↦ groupedHorseshoePDFReal_nonneg d theta)]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpiA).ne' ENNReal.ofReal_ne_top
  have : IsProbabilityMeasure μA := ⟨hμA_univ⟩
  let P0 := ghsProductSamplingMeasure d n sigma theta0
  let Mn := ghsPredictiveMixtureMeasure d n sigma
  let p := isoPDF d sigma
  let g : EuclideanSpace ℝ (Fin d) → (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun theta y ↦
    ∏ i : Fin n, p theta (y i)
  have hp_pos : ∀ theta x, 0 < p theta x := fun theta x ↦
    TauCeti.Probability.multivariateGaussianPDFReal_pos hS.det_pos theta x
  have hg_pos : ∀ theta y, 0 < g theta y := fun theta y ↦
    Finset.prod_pos fun i _ ↦ hp_pos theta (y i)
  have hint_μA_eq : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
      ∫ theta, f theta ∂μA = piA⁻¹ * ∫ theta in A, f theta * groupedHorseshoePDFReal d theta := by
    intro f; dsimp only [μA]
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hpiA.le, smul_eq_mul]
    congr 1
    have hwd : (fun x ↦ ENNReal.ofReal (groupedHorseshoePDFReal d x)) =
        fun x ↦ ((groupedHorseshoePDFReal d x).toNNReal : ℝ≥0∞) := by
      ext x; rw [← ENNReal.ofReal_coe_nnreal,
        Real.coe_toNNReal _ (groupedHorseshoePDFReal_nonneg d x)]
    rw [groupedHorseshoeMeasure_def, hwd, restrict_withDensity measurableSet_closedBall,
      integral_withDensity_eq_integral_smul ((measurable_groupedHorseshoePDFReal d).real_toNNReal)]
    refine setIntegral_congr_fun measurableSet_closedBall fun theta _ ↦ ?_
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (groupedHorseshoePDFReal_nonneg d theta),
      mul_comm]
  have hμA_ae_A : ∀ᵐ theta ∂μA, theta ∈ A := by
    rw [ae_iff]; dsimp only [μA, A]
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_closedBall,
      show {a | a ∉ Metric.closedBall theta0 r} ∩ Metric.closedBall theta0 r = ∅ by ext x; simp]
    simp
  have hcy_bound : ∀ y : Fin n → EuclideanSpace ℝ (Fin d),
      ∃ cy : ℝ, 0 < cy ∧ (∀ᵐ theta ∂μA, g theta y ∈ Ici cy) ∧
        cy * piA ≤ ghsMixtureDensityReal d n sigma y := by
    intro y
    let cy : ℝ := ∏ i : Fin n, (p theta0 (y i) *
      Real.exp (-(2 * ‖y i - theta0‖ * r + r ^ 2) / (2 * sigma ^ 2)))
    have hcy : 0 < cy := Finset.prod_pos fun i _ ↦
      mul_pos (hp_pos theta0 (y i)) (Real.exp_pos _)
    have hpt_cy : ∀ theta ∈ A, cy ≤ g theta y := by
      intro theta htheta
      refine finset_prod_le_prod Finset.univ _ _
        (fun i _ ↦ mul_nonneg (hp_pos theta0 (y i)).le (Real.exp_nonneg _)) fun i _ ↦ ?_
      dsimp only [p]
      rw [isotropic_multivariateGaussianPDFReal_eq d hsigma theta (y i),
        isotropic_multivariateGaussianPDFReal_eq d hsigma theta0 (y i), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have htri : ‖y i - theta‖ ≤ ‖y i - theta0‖ + r := norm_sub_le_of_mem_closedBall htheta
      have hsq : ‖y i - theta‖ ^ 2 ≤ ‖y i - theta0‖ ^ 2 + (2 * ‖y i - theta0‖ * r + r ^ 2) := by
        nlinarith [norm_nonneg (y i - theta), norm_nonneg (y i - theta0)]
      rw [show -‖y i - theta0‖ ^ 2 / (2 * sigma ^ 2) +
          -(2 * ‖y i - theta0‖ * r + r ^ 2) / (2 * sigma ^ 2) =
        -(‖y i - theta0‖ ^ 2 + (2 * ‖y i - theta0‖ * r + r ^ 2)) / (2 * sigma ^ 2) by ring]
      gcongr
    refine ⟨cy, hcy, hμA_ae_A.mono fun theta htheta ↦ hpt_cy theta htheta, ?_⟩
    have h1 : cy * piA = ∫ theta in A, cy * groupedHorseshoePDFReal d theta := by
      rw [integral_const_mul, mul_comm]
    rw [h1]
    exact (setIntegral_mono_on ((integrable_groupedHorseshoePDFReal hd).integrableOn.const_mul cy)
      (integrable_ghsMixtureIntegrand hd n hsigma y).integrableOn measurableSet_closedBall
      fun theta htheta ↦ mul_le_mul_of_nonneg_right (hpt_cy theta htheta)
        (groupedHorseshoePDFReal_nonneg d theta)).trans
      (setIntegral_le_integral (integrable_ghsMixtureIntegrand hd n hsigma y)
        (Filter.Eventually.of_forall fun theta ↦
          mul_nonneg (hg_pos theta y).le (groupedHorseshoePDFReal_nonneg d theta)))
  have hm_pos : ∀ y, 0 < ghsMixtureDensityReal d n sigma y := fun y ↦ by
    obtain ⟨cy, hcy, _, hle⟩ := hcy_bound y; exact lt_of_lt_of_le (mul_pos hcy hpiA) hle
  have hP0_eq := ghsProductSamplingMeasure_eq_withDensity d n hsigma theta0
  have hMn_eq := ghsPredictiveMixtureMeasure_eq_withDensity hd n hsigma
  have hP0_univ : P0 univ = 1 := by dsimp only [P0]; rw [ghsProductSamplingMeasure_def]; simp
  have hMn_univ : Mn univ = 1 := ghsPredictiveMixtureMeasure_univ hd n hsigma
  have : IsProbabilityMeasure P0 := ⟨hP0_univ⟩
  have : IsProbabilityMeasure Mn := ⟨hMn_univ⟩
  have hP0_ac_vol : P0 ≪ volume := by
    dsimp only [P0]; rw [hP0_eq]; exact withDensity_absolutelyContinuous _ _
  have hMn_ac_vol : Mn ≪ volume := by
    dsimp only [Mn]; rw [hMn_eq]; exact withDensity_absolutelyContinuous _ _
  have hvol_ac_Mn : (volume : Measure (Fin n → EuclideanSpace ℝ (Fin d))) ≪ Mn := by
    dsimp only [Mn]; rw [hMn_eq]
    exact absolutelyContinuous_withDensity_ofReal
      (measurable_ghsMixtureDensityReal d n hsigma).aemeasurable
      (Filter.Eventually.of_forall hm_pos)
  have hllr_ae : llr P0 Mn =ᵐ[P0]
      fun y ↦ Real.log (g theta0 y / ghsMixtureDensityReal d n sigma y) := by
    refine hP0_ac_vol.ae_le ?_
    have hmeas_g0 : Measurable fun y : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (g theta0 y) :=
      ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ ↦
        (TauCeti.Probability.measurable_multivariateGaussianPDFReal theta0 _).comp
          (measurable_pi_apply i))
    have hmeas_m : Measurable fun y : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (ghsMixtureDensityReal d n sigma y) :=
      ENNReal.measurable_ofReal.comp (measurable_ghsMixtureDensityReal d n hsigma)
    filter_upwards [hvol_ac_Mn.ae_le (Measure.rnDeriv_eq_div hP0_ac_vol hMn_ac_vol),
      hP0_eq ▸ Measure.rnDeriv_withDensity volume hmeas_g0,
      hMn_eq ▸ Measure.rnDeriv_withDensity volume hmeas_m] with y h1 h2 h3
    rw [llr, h1, h2, h3, ENNReal.toReal_div,
      ENNReal.toReal_ofReal (hg_pos theta0 y).le, ENNReal.toReal_ofReal (hm_pos y).le,
      Real.log_div (hg_pos theta0 y).ne' (hm_pos y).ne']
  have hkl_eq : (InformationTheory.klDiv P0 Mn).toReal =
      ∫ y, Real.log (g theta0 y / ghsMixtureDensityReal d n sigma y) ∂P0 := by
    rw [InformationTheory.toReal_klDiv_of_measure_eq (hP0_ac_vol.trans hvol_ac_Mn)
      (hP0_univ.trans hMn_univ.symm), integral_congr_ae hllr_ae]
  have hpointwise : ∀ y : Fin n → EuclideanSpace ℝ (Fin d),
      Real.log (g theta0 y / ghsMixtureDensityReal d n sigma y) ≤
        -Real.log piA + ∫ theta, (Real.log (g theta0 y) - Real.log (g theta y)) ∂μA := by
    intro y
    have hm_ge : piA * ∫ theta, g theta y ∂μA ≤ ghsMixtureDensityReal d n sigma y := by
      rw [hint_μA_eq (fun theta ↦ g theta y), mul_inv_cancel_left₀ hpiA.ne', ghsMixtureDensityReal]
      exact setIntegral_le_integral (integrable_ghsMixtureIntegrand hd n hsigma y)
        (Filter.Eventually.of_forall fun theta ↦
          mul_nonneg (hg_pos theta y).le (groupedHorseshoePDFReal_nonneg d theta))
    obtain ⟨cy, hcy, hmem_Ici, _⟩ := hcy_bound y
    have hint_g : Integrable (fun theta ↦ g theta y) μA := by
      let C0 : ℝ := ((2 * Real.pi * sigma ^ 2) ^ (-(d : ℝ) / 2)) ^ n
      have hmeas : Measurable fun theta ↦ g theta y := Finset.measurable_prod _ fun i _ ↦
        measurable_isotropicGaussianPDFReal_comp d hsigma continuous_id continuous_const
      refine (integrable_const C0).mono' hmeas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun theta ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_pos theta y).le]
      exact (finset_prod_le_prod Finset.univ _ _ (fun i _ ↦ (hp_pos theta (y i)).le)
        (fun i _ ↦ isotropic_multivariateGaussianPDFReal_le d hsigma theta (y i))).trans_eq
        (by simp [C0])
    have hint_logg : Integrable (fun theta ↦ Real.log (g theta y)) μA := by
      have hlog_eq : (fun theta : EuclideanSpace ℝ (Fin d) ↦ Real.log (g theta y)) =
          fun theta ↦ ∑ i : Fin n,
            ((-(d : ℝ) / 2) * Real.log (2 * Real.pi * sigma ^ 2) -
              ‖y i - theta‖ ^ 2 / (2 * sigma ^ 2)) := by
        ext theta; dsimp only [g, p]
        rw [Real.log_prod fun i _ ↦ (hp_pos theta (y i)).ne']
        exact Finset.sum_congr rfl fun i _ ↦ log_isoPDF_eq d hsigma theta (y i)
      rw [hlog_eq]
      refine integrable_sum_finset Finset.univ _ fun i _ ↦ (integrable_const _).sub ?_
      have hmeas_sq : Measurable fun theta : EuclideanSpace ℝ (Fin d) ↦
          ‖y i - theta‖ ^ 2 / (2 * sigma ^ 2) :=
        ((continuous_const.sub continuous_id).norm.pow 2 |>.div_const _).measurable
      refine (integrable_const ((‖y i - theta0‖ + r) ^ 2 / (2 * sigma ^ 2))).mono'
        hmeas_sq.aestronglyMeasurable ?_
      filter_upwards [hμA_ae_A] with theta htheta
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have htri := norm_sub_le_of_mem_closedBall (x := y i) htheta
      gcongr
    have hconc : ConcaveOn ℝ (Ici cy) Real.log :=
      (strictConcaveOn_log_Ioi.concaveOn).subset (Ici_subset_Ioi.mpr hcy) (convex_Ici cy)
    have hjensen : ∫ theta, Real.log (g theta y) ∂μA ≤ Real.log (∫ theta, g theta y ∂μA) :=
      hconc.le_map_integral
        (Real.continuousOn_log.mono fun x hx ↦ (lt_of_lt_of_le hcy hx).ne')
        isClosed_Ici hmem_Ici hint_g hint_logg
    have hint_g_pos : 0 < ∫ theta, g theta y ∂μA :=
      lt_of_lt_of_le hcy ((by simp : cy = ∫ _, cy ∂μA).trans_le
        (integral_mono_ae (integrable_const cy) hint_g hmem_Ici))
    have hlog_m : Real.log (piA * ∫ theta, g theta y ∂μA) ≤
        Real.log (ghsMixtureDensityReal d n sigma y) :=
      Real.log_le_log (mul_pos hpiA hint_g_pos) hm_ge
    rw [Real.log_mul hpiA.ne' hint_g_pos.ne'] at hlog_m
    rw [Real.log_div (hg_pos theta0 y).ne' (hm_pos y).ne',
      integral_sub (integrable_const _) hint_logg, integral_const]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]; linarith
  let Q0 := ProbabilityTheory.multivariateGaussian theta0 (isoCov d sigma)
  have hint_comp_i : ∀ (i : Fin n) {f : EuclideanSpace ℝ (Fin d) → ℝ},
      Integrable f Q0 → Integrable (fun y : Fin n → EuclideanSpace ℝ (Fin d) ↦ f (y i)) P0 :=
    fun i f hf ↦ ((measurePreserving_eval _ i).integrable_comp hf.aestronglyMeasurable).mpr hf
  have hsingle_kl : ∀ (theta : EuclideanSpace ℝ (Fin d)) (i : Fin n),
      Integrable (fun y : Fin n → EuclideanSpace ℝ (Fin d) ↦
        Real.log (p theta0 (y i)) - Real.log (p theta (y i))) P0 ∧
      (∫ y, (Real.log (p theta0 (y i)) - Real.log (p theta (y i))) ∂P0) =
        ‖theta - theta0‖ ^ 2 / (2 * sigma ^ 2) := by
    intro theta i
    let Q1 := ProbabilityTheory.multivariateGaussian theta (isoCov d sigma)
    have hmp_i : MeasurePreserving (fun y : Fin n → EuclideanSpace ℝ (Fin d) ↦ y i) P0 Q0 :=
      measurePreserving_eval _ i
    have hllr1 : llr Q0 Q1 =ᵐ[Q0] fun x ↦ Real.log (p theta0 x) - Real.log (p theta x) := by
      filter_upwards [InformationTheory.llr_multivariateGaussian_ae theta0 theta hS hS] with x hx
      dsimp only [p]
      rw [hx, isotropic_multivariateGaussianPDFReal_eq d hsigma theta0 x,
        isotropic_multivariateGaussianPDFReal_eq d hsigma theta x,
        Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_rpow (by positivity), Real.log_exp, Real.log_exp,
        inv_smul_one_toEuclideanLin d hv.ne', inv_smul_one_toEuclideanLin d hv.ne',
        inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        div_self hS.det_pos.ne', Real.log_one]; ring
    have hint_Q0 : Integrable (fun x ↦ Real.log (p theta0 x) - Real.log (p theta x)) Q0 :=
      (InformationTheory.integrable_llr_multivariateGaussian theta0 theta hS hS).congr hllr1
    refine ⟨hint_comp_i i hint_Q0, ?_⟩
    have hmap_int : (∫ y, (fun x ↦ Real.log (p theta0 x) - Real.log (p theta x)) (y i) ∂P0) =
        ∫ x, (Real.log (p theta0 x) - Real.log (p theta x)) ∂(Measure.map (fun y ↦ y i) P0) :=
      (integral_map (measurable_pi_apply i).aemeasurable
        (by rw [hmp_i.map_eq]; exact hint_Q0.aestronglyMeasurable)).symm
    rw [hmap_int, hmp_i.map_eq, ← integral_congr_ae hllr1,
      ← InformationTheory.toReal_klDiv_of_measure_eq
        (InformationTheory.multivariateGaussian_absolutelyContinuous_multivariateGaussian
          theta0 theta hS hS) (by simp),
      klDiv_isotropicGaussian_eq d hsigma theta0 theta]
  have hprod_kl : ∀ theta : EuclideanSpace ℝ (Fin d),
      Integrable (fun y : Fin n → EuclideanSpace ℝ (Fin d) ↦
        Real.log (g theta0 y) - Real.log (g theta y)) P0 ∧
      (∫ y, (Real.log (g theta0 y) - Real.log (g theta y)) ∂P0) =
        (n : ℝ) * (‖theta - theta0‖ ^ 2 / (2 * sigma ^ 2)) := by
    intro theta
    have heq : (fun y : Fin n → EuclideanSpace ℝ (Fin d) ↦
        Real.log (g theta0 y) - Real.log (g theta y)) =
        fun y ↦ ∑ i : Fin n, (Real.log (p theta0 (y i)) - Real.log (p theta (y i))) := by
      ext y; dsimp only [g]
      rw [Real.log_prod fun i _ ↦ (hp_pos theta0 (y i)).ne',
        Real.log_prod fun i _ ↦ (hp_pos theta (y i)).ne', ← Finset.sum_sub_distrib]
    rw [heq]
    refine ⟨integrable_sum_finset Finset.univ _ fun i _ ↦ (hsingle_kl theta i).1, ?_⟩
    rw [integral_sum_finset Finset.univ _ fun i _ ↦ (hsingle_kl theta i).1]
    simp_rw [(hsingle_kl theta _).2]; simp
  have hint_prod_joint : Integrable
      (Function.uncurry fun (y : Fin n → EuclideanSpace ℝ (Fin d))
        (theta : EuclideanSpace ℝ (Fin d)) ↦
        Real.log (g theta0 y) - Real.log (g theta y)) (P0.prod μA) := by
    have heq : (Function.uncurry fun (y : Fin n → EuclideanSpace ℝ (Fin d))
        (theta : EuclideanSpace ℝ (Fin d)) ↦
        Real.log (g theta0 y) - Real.log (g theta y)) =
        fun q : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
          ∑ i : Fin n, ((‖q.1 i - q.2‖ ^ 2 - ‖q.1 i - theta0‖ ^ 2) / (2 * sigma ^ 2)) := by
      ext ⟨y, theta⟩; dsimp only [Function.uncurry_apply_pair, g, p]
      rw [Real.log_prod fun i _ ↦ (hp_pos theta0 (y i)).ne',
        Real.log_prod fun i _ ↦ (hp_pos theta (y i)).ne', ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [log_isoPDF_eq d hsigma theta0 (y i), log_isoPDF_eq d hsigma theta (y i)]; ring
    rw [heq]
    refine integrable_sum_finset Finset.univ _ fun i _ ↦ ?_
    have hint_dom_P0 : Integrable
        (fun y : Fin n → EuclideanSpace ℝ (Fin d) ↦
          (2 * ‖y i - theta0‖ * r + r ^ 2) / (2 * sigma ^ 2)) P0 := by
      have hmem1 : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - theta0‖) 1 Q0 :=
        ((IsGaussian.memLp_two_id.sub (memLp_const theta0)).norm).mono_exponent (by norm_num)
      have hf0 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
          (2 * ‖x - theta0‖ * r + r ^ 2) / (2 * sigma ^ 2)) Q0 :=
        ((((memLp_one_iff_integrable.mp hmem1).const_mul (2 * r)).add
          (integrable_const (r ^ 2))).div_const (2 * sigma ^ 2)).congr
          (Filter.Eventually.of_forall fun x ↦ by dsimp only [Pi.add_apply]; ring)
      exact hint_comp_i i hf0
    have hae_snd : ∀ᵐ q : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)
        ∂(P0.prod μA), q.2 ∈ A := by
      rw [ae_iff, show {q : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) |
        q.2 ∉ A} = univ ×ˢ {a | a ∉ A} by ext q; simp,
        Measure.prod_prod, ae_iff.mp hμA_ae_A, mul_zero]
    refine (Integrable.comp_fst hint_dom_P0 (ν := μA)).mono'
      (by fun_prop : Continuous _).measurable.aestronglyMeasurable ?_
    filter_upwards [hae_snd] with ⟨y, theta⟩ htheta
    dsimp only [Function.comp_apply]
    have htri := norm_sub_le_of_mem_closedBall (x := y i) htheta
    have htri0 : ‖y i - theta0‖ ≤ ‖y i - theta‖ + r :=
      norm_sub_le_of_mem_closedBall (show theta0 ∈ Metric.closedBall theta r by
        rw [mem_closedBall, dist_comm]; exact htheta)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * sigma ^ 2)]
    refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (by positivity) <;>
      nlinarith [norm_nonneg (y i - theta), norm_nonneg (y i - theta0)]
  have hint_log_ratio : Integrable
      (fun y ↦ Real.log (g theta0 y / ghsMixtureDensityReal d n sigma y)) P0 := by
    have hmeas_lr : Measurable
        (fun y ↦ Real.log (g theta0 y / ghsMixtureDensityReal d n sigma y)) :=
      Real.measurable_log.comp (Measurable.div
        (Finset.measurable_prod _ fun i _ ↦
          (TauCeti.Probability.measurable_multivariateGaussianPDFReal theta0 _).comp
            (measurable_pi_apply i))
        (measurable_ghsMixtureDensityReal d n hsigma))
    let ub : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun y ↦
      |-Real.log piA| + ∫ theta, |Real.log (g theta0 y) - Real.log (g theta y)| ∂μA
    let lb : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun y ↦
      Real.log (g theta0 y) - (n : ℝ) * (-(d : ℝ) / 2) * Real.log (2 * Real.pi * sigma ^ 2)
    have hint_ub : Integrable ub P0 :=
      (integrable_const _).add (hint_prod_joint.norm).integral_prod_left
    have hint_lb : Integrable lb P0 := by
      have heq_lb : lb = fun y ↦ ∑ i : Fin n, (-‖y i - theta0‖ ^ 2 / (2 * sigma ^ 2)) := by
        ext y; dsimp only [lb, g, p]
        rw [Real.log_prod fun i _ ↦ (hp_pos theta0 (y i)).ne',
          Finset.sum_congr rfl fun i _ ↦ log_isoPDF_eq d hsigma theta0 (y i),
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        simp_rw [neg_div]
        rw [Finset.sum_neg_distrib]; ring
      rw [heq_lb]
      refine integrable_sum_finset Finset.univ _ fun i _ ↦ ?_
      have hsq_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - theta0‖ ^ 2) Q0 :=
        ((IsGaussian.memLp_two_id.sub (memLp_const theta0)).integrable_norm_rpow
          two_ne_zero ENNReal.ofNat_ne_top).congr (Filter.Eventually.of_forall fun x ↦ by simp)
      exact hint_comp_i i (hsq_int.neg.div_const (2 * sigma ^ 2))
    refine (hint_ub.add hint_lb.norm).mono' hmeas_lr.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun y ↦ ?_
    have hub_y : Real.log (g theta0 y / ghsMixtureDensityReal d n sigma y) ≤ ub y := by
      have hnorm_le : (∫ theta, (Real.log (g theta0 y) - Real.log (g theta y)) ∂μA) ≤
          ∫ theta, |Real.log (g theta0 y) - Real.log (g theta y)| ∂μA :=
        (Real.le_norm_self _).trans ((norm_integral_le_integral_norm _).trans_eq (by
          simp_rw [Real.norm_eq_abs]))
      exact (hpointwise y).trans (add_le_add (le_abs_self _) hnorm_le)
    have hlb_y : lb y ≤ Real.log (g theta0 y / ghsMixtureDensityReal d n sigma y) := by
      let C0 : ℝ := ((2 * Real.pi * sigma ^ 2) ^ (-(d : ℝ) / 2)) ^ n
      have hm_ub : ghsMixtureDensityReal d n sigma y ≤ C0 :=
        (integral_mono (integrable_ghsMixtureIntegrand hd n hsigma y)
          ((integrable_groupedHorseshoePDFReal hd).const_mul C0) fun theta ↦
            mul_le_mul_of_nonneg_right ((finset_prod_le_prod Finset.univ _ _
              (fun i _ ↦ (hp_pos theta (y i)).le)
              (fun i _ ↦ isotropic_multivariateGaussianPDFReal_le d hsigma theta (y i))).trans_eq
              (by simp [C0])) (groupedHorseshoePDFReal_nonneg d theta)).trans_eq
          (by rw [integral_const_mul, integral_groupedHorseshoePDFReal_eq_one hd, mul_one])
      have hlog_m_ub : Real.log (ghsMixtureDensityReal d n sigma y) ≤
          (n : ℝ) * (-(d : ℝ) / 2) * Real.log (2 * Real.pi * sigma ^ 2) :=
        (Real.log_le_log (hm_pos y) hm_ub).trans_eq (by
          dsimp only [C0]; rw [Real.log_pow, Real.log_rpow (by positivity)]; ring)
      rw [Real.log_div (hg_pos theta0 y).ne' (hm_pos y).ne']; dsimp only [lb]; linarith
    rw [Real.norm_eq_abs, abs_le]; dsimp only [Pi.add_apply]
    have h1 : -‖lb y‖ ≤ lb y := neg_abs_le _
    have h2 : 0 ≤ ub y := add_nonneg (abs_nonneg _) (integral_nonneg fun _ ↦ abs_nonneg _)
    have h3 : 0 ≤ ‖lb y‖ := norm_nonneg _
    exact ⟨by linarith, by linarith⟩
  have hint_rhs : Integrable
      (fun y ↦ -Real.log piA + ∫ theta, (Real.log (g theta0 y) - Real.log (g theta y)) ∂μA) P0 :=
    (integrable_const _).add hint_prod_joint.integral_prod_left
  have hmain_int : (InformationTheory.klDiv P0 Mn).toReal ≤ (1 : ℝ) - Real.log piA := by
    rw [hkl_eq]
    have hbound_ae : ∀ᵐ theta ∂μA, (n : ℝ) * (‖theta - theta0‖ ^ 2 / (2 * sigma ^ 2)) ≤ 1 := by
      filter_upwards [hμA_ae_A] with theta htheta
      rw [mem_closedBall, dist_eq_norm] at htheta
      have hdist_sq : ‖theta - theta0‖ ^ 2 ≤ 2 * sigma ^ 2 / (n : ℝ) :=
        (by nlinarith [norm_nonneg (theta - theta0)] : ‖theta - theta0‖ ^ 2 ≤ r ^ 2).trans_eq
          (by dsimp only [r]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring)
      exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdist_sq (by positivity))
        hn_pos.le).trans_eq (by field_simp [hn_pos.ne', hv.ne'])
    have hint_quad : Integrable
        (fun theta : EuclideanSpace ℝ (Fin d) ↦
          (n : ℝ) * (‖theta - theta0‖ ^ 2 / (2 * sigma ^ 2))) μA :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop : Continuous _).measurable.aestronglyMeasurable
        (hbound_ae.mono fun theta htheta ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact htheta)
    calc
      (∫ y, Real.log (g theta0 y / ghsMixtureDensityReal d n sigma y) ∂P0)
          ≤ ∫ y, (-Real.log piA +
              ∫ theta, (Real.log (g theta0 y) - Real.log (g theta y)) ∂μA) ∂P0 :=
            integral_mono hint_log_ratio hint_rhs hpointwise
      _ = -Real.log piA +
            ∫ y, (∫ theta, (Real.log (g theta0 y) - Real.log (g theta y)) ∂μA) ∂P0 :=
          (integral_add (integrable_const _) hint_prod_joint.integral_prod_left).trans (by simp)
      _ = -Real.log piA +
            ∫ theta, (∫ y, (Real.log (g theta0 y) - Real.log (g theta y)) ∂P0) ∂μA := by
          rw [integral_integral_swap hint_prod_joint]
      _ = -Real.log piA +
            ∫ theta, (n : ℝ) * (‖theta - theta0‖ ^ 2 / (2 * sigma ^ 2)) ∂μA := by
          congr 1
          exact integral_congr_ae (Filter.Eventually.of_forall fun theta ↦ (hprod_kl theta).2)
      _ ≤ 1 - Real.log piA := by
          have := (integral_mono_ae hint_quad (integrable_const 1) hbound_ae).trans_eq
            (by simp : (∫ _, (1 : ℝ) ∂μA) = 1)
          linarith
  rw [ghsCesaroRisk_def]
  exact (mul_le_mul_of_nonneg_left hmain_int (by positivity)).trans_eq (by ring)

/-! ### 2. Case 1: $\boldsymbol{\theta}^0 = \mathbf{0}$ and $d = 1$ (Super-Efficiency) -/
private lemma image_sqrt_two_mul_Ioo {r : ℝ} (hr : 0 < r) :
    (fun u : ℝ ↦ Real.sqrt (2 * u)) '' Ioo (0 : ℝ) (r ^ 2 / 2) = Ioo (0 : ℝ) r := by
  ext t; simp only [mem_image, mem_Ioo]
  refine ⟨?_, fun ⟨ht1, ht2⟩ ↦ ⟨t ^ 2 / 2, ⟨by positivity, ?_⟩, ?_⟩⟩
  · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
    exact ⟨Real.sqrt_pos.mpr (by positivity), (Real.sqrt_lt' hr).mpr (by linarith)⟩
  · have : t ^ 2 < r ^ 2 := by nlinarith
    linarith
  · rw [show 2 * (t ^ 2 / 2) = t ^ 2 by ring, Real.sqrt_sq ht1.le]
private lemma hasDerivAt_sqrt_two_mul {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun v : ℝ ↦ Real.sqrt (2 * v)) ((2 * u) ^ (-(1 : ℝ) / 2)) u := by
  have h1 : HasDerivAt (fun v : ℝ ↦ 2 * v) 2 u :=
    ((hasDerivAt_id u).const_mul (2 : ℝ)).congr_deriv (by ring)
  refine (h1.sqrt (by positivity)).congr_deriv ?_
  have hpos : (2 * u) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
  rw [Real.sqrt_eq_rpow (2 * u),
    show 2 / (2 * (2 * u) ^ (1 / 2 : ℝ)) = ((2 * u) ^ (1 / 2 : ℝ))⁻¹ by field_simp,
    ← rpow_neg (by positivity : (0 : ℝ) ≤ 2 * u)]; congr 1; ring
private lemma injOn_sqrt_two_mul_Ioo (r : ℝ) :
    Set.InjOn (fun u : ℝ ↦ Real.sqrt (2 * u)) (Ioo (0 : ℝ) (r ^ 2 / 2)) := by
  intro u₁ hu₁ u₂ hu₂ heq
  have hu₁0 : 0 < u₁ := hu₁.1; have hu₂0 : 0 < u₂ := hu₂.1
  have hsq := congrArg (fun z : ℝ ↦ z ^ 2) heq
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq; linarith
private lemma integrableOn_sqrt_two_mul_Ioo {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : IntegrableOn f (Ioo 0 r)) :
    IntegrableOn (fun u : ℝ ↦ (2 * u) ^ (-(1 : ℝ) / 2) * f (Real.sqrt (2 * u)))
      (Ioo 0 (r ^ 2 / 2)) := by
  rw [← image_sqrt_two_mul_Ioo hr] at hf
  refine IntegrableOn.congr_fun ((integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioo (fun u hu ↦ (hasDerivAt_sqrt_two_mul hu.1).hasDerivWithinAt)
    (injOn_sqrt_two_mul_Ioo r) f).mp hf) (fun u hu ↦ ?_) measurableSet_Ioo
  have hu0 : 0 < u := hu.1; rw [smul_eq_mul, abs_of_pos (by positivity)]
private lemma integral_Ioo_sqrt_two_mul {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r) :
    (∫ t in Ioo 0 r, f t) =
      ∫ u in Ioo 0 (r ^ 2 / 2), (2 * u) ^ (-(1 : ℝ) / 2) * f (Real.sqrt (2 * u)) := by
  rw [← image_sqrt_two_mul_Ioo hr, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun u hu ↦ (hasDerivAt_sqrt_two_mul hu.1).hasDerivWithinAt) (injOn_sqrt_two_mul_Ioo r)]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hu0 : 0 < u := hu.1; rw [smul_eq_mul, abs_of_pos (by positivity)]
private def groupedHorseshoeOneReal (t : ℝ) : ℝ :=
  1 / Real.sqrt (2 * Real.pi ^ 3) * Real.exp (t ^ 2 / 2) * expIntegralReal 1 (t ^ 2 / 2)
private lemma e1_equiv_props :
    ∃ e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ,
      MeasurePreserving e volume volume ∧
      (∀ theta : EuclideanSpace ℝ (Fin 1), ‖theta‖ = |e theta|) ∧
      groupedHorseshoePDFReal 1 = groupedHorseshoeOneReal ∘ e := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hnorm : ∀ theta : EuclideanSpace ℝ (Fin 1), ‖theta‖ = |e theta| := fun theta ↦ by
    have h1 := congrArg Real.sqrt (show ‖theta‖ ^ 2 = (e theta) ^ 2 by
      rw [EuclideanSpace.norm_sq_eq]; simp [e, Real.norm_eq_abs, sq_abs])
    rwa [Real.sqrt_sq (norm_nonneg theta), Real.sqrt_sq_eq_abs] at h1
  refine ⟨e, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (volume_preserving_funUnique (Fin 1) ℝ), hnorm, ?_⟩
  ext theta; simp only [Function.comp_apply, groupedHorseshoeOneReal,
    groupedHorseshoePDFReal_one, hnorm, sq_abs]
private lemma integrable_groupedHorseshoeOneReal : Integrable groupedHorseshoeOneReal volume := by
  obtain ⟨e, hmp, _, hfun⟩ := e1_equiv_props
  have h0 : Integrable (groupedHorseshoeOneReal ∘ e) volume :=
    hfun ▸ integrable_groupedHorseshoePDFReal (d := 1) le_rfl
  rwa [← e.measurableEmbedding.integrable_map_iff, hmp.map_eq] at h0
private lemma two_mul_two_rpow_neg_half_mul_inv_sqrt_two_pi_cube :
    2 * ((2 : ℝ) ^ (-(1 : ℝ) / 2) * (1 / Real.sqrt (2 * Real.pi ^ 3))) =
      Real.pi ^ (-(3 : ℝ) / 2) := by
  have hsqrt : Real.sqrt (2 * Real.pi ^ 3) = (2 : ℝ) ^ (1 / 2 : ℝ) * Real.pi ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, mul_rpow zero_le_two (pow_nonneg Real.pi_nonneg 3),
      ← rpow_natCast Real.pi 3, ← rpow_mul Real.pi_nonneg]; norm_num
  rw [hsqrt, one_div, mul_inv, ← rpow_neg zero_le_two, ← rpow_neg Real.pi_nonneg,
    show -((3 : ℝ) / 2) = -(3 : ℝ) / 2 by ring,
    show 2 * ((2 : ℝ) ^ (-(1 : ℝ) / 2) * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.pi ^ (-(3 : ℝ) / 2))) =
      ((2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / 2) * (2 : ℝ) ^ (-(1 / 2 : ℝ))) *
        Real.pi ^ (-(3 : ℝ) / 2) by rw [rpow_one]; ring,
    ← rpow_add zero_lt_two, ← rpow_add zero_lt_two]; norm_num

/-- One-dimensional ball integral identity (Eq. `\label{eq:StarOfTheSea}` of `arXiv:2407.11423`):
for $r > 0$,
$\int_{\|\theta\| \le r} \mathfrak{p}_{\mathrm{HS}, 1}(\theta)\,d\theta =
\pi^{-3/2} \int_0^{r^2 / 2} u^{-1/2} \exp(u) E_1(u)\,du$. -/
theorem integral_closedBall_zero_one_groupedHorseshoePDFReal {r : ℝ} (hr : 0 < r) :
    ∫ theta in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r,
        groupedHorseshoePDFReal 1 theta =
      Real.pi ^ (-(3 : ℝ) / 2) *
        ∫ u in Ioo (0 : ℝ) (r ^ 2 / 2), u ^ (-(1 : ℝ) / 2) * Real.exp u * Real.expIntegralE1 u := by
  obtain ⟨e, hmp, hnorm, hfun⟩ := e1_equiv_props
  have hpre : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r = e ⁻¹' Icc (-r) r := by
    ext theta; simp only [mem_closedBall_zero_iff, hnorm, mem_preimage, mem_Icc, abs_le]
  rw [hpre, hfun]; simp only [Function.comp_apply]
  rw [hmp.setIntegral_preimage_emb e.measurableEmbedding groupedHorseshoeOneReal (Icc (-r) r)]
  have hint1 : IntegrableOn groupedHorseshoeOneReal (Icc (-r) r) :=
    integrable_groupedHorseshoeOneReal.integrableOn
  have hneg : ∫ t in Ioo (-r) 0, groupedHorseshoeOneReal t =
      ∫ t in Ioo (0 : ℝ) r, groupedHorseshoeOneReal t := by
    have himg : Neg.neg '' Ioo (0 : ℝ) r = Ioo (-r) 0 := by
      ext t; simp only [mem_image, mem_Ioo]
      exact ⟨by rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩,
        fun ⟨ht1, ht2⟩ ↦ ⟨-t, ⟨by linarith, by linarith⟩, neg_neg t⟩⟩
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (f' := fun _ : ℝ ↦ (-1 : ℝ)) (fun _ _ ↦ (hasDerivAt_neg _).hasDerivWithinAt)
      (fun _ _ _ _ h ↦ neg_inj.mp h)]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_; simp [groupedHorseshoeOneReal]
  have hsymm : ∫ t in Icc (-r) r, groupedHorseshoeOneReal t =
      2 * ∫ t in Ioo (0 : ℝ) r, groupedHorseshoeOneReal t := by
    rw [integral_Icc_eq_integral_Ioc, ← Ioc_union_Ioc_eq_Ioc (neg_nonpos.mpr hr.le) hr.le,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint1.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hr.le)))
        (hint1.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left (neg_nonpos.mpr hr.le)))),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, hneg, two_mul]
  rw [hsymm, integral_Ioo_sqrt_two_mul hr, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hu0 : 0 < u := hu.1; dsimp only [groupedHorseshoeOneReal]
  rw [show (Real.sqrt (2 * u)) ^ 2 / 2 = u by rw [Real.sq_sqrt (by positivity)]; ring,
    expIntegralReal_one_of_pos hu0, mul_rpow zero_le_two hu0.le,
    ← two_mul_two_rpow_neg_half_mul_inv_sqrt_two_pi_cube]; ring
private lemma expIntegralE1_ge_neg_eulerMascheroni_sub_log {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    -Real.eulerMascheroniConstant - Real.log u ≤ Real.expIntegralE1 u := by
  rw [Real.expIntegralE1_eq_tsum hu0]
  let a : ℕ → ℝ := fun k ↦
    (-1 : ℝ) ^ k * u ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ))
  have hsum : Summable a := by
    refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (Real.summable_pow_div_factorial u)).of_norm
    dsimp only [a]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (pow_pos hu0 _), abs_of_pos (by positivity)]
    have hden : (k.factorial : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) := by
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have : ((k.factorial : ℕ) : ℝ) ≤ ((k + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_succ k)
      nlinarith [Nat.factorial_pos k]
    exact div_le_div₀ (by positivity) (pow_le_pow_of_le_one hu0.le hu1 (Nat.le_succ k))
      (by positivity) hden
  have hpair : ∀ m : ℕ, 0 ≤ a (2 * m) + a (2 * m + 1) := fun m ↦ by
    dsimp only [a]
    rw [pow_mul, neg_one_sq, one_pow, one_mul, pow_succ (-1 : ℝ), pow_mul, neg_one_sq, one_pow,
      one_mul, neg_one_mul, neg_div, ← sub_eq_add_neg, sub_nonneg]
    exact div_le_div₀ (by positivity) (pow_le_pow_of_le_one hu0.le hu1 (Nat.le_succ _))
      (by positivity) (mul_le_mul (by exact_mod_cast Nat.le_succ _)
        (by exact_mod_cast Nat.factorial_le (Nat.le_succ _)) (by positivity) (by positivity))
  have heven : ∀ m : ℕ, 0 ≤ ∑ k ∈ Finset.range (2 * m), a k := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, add_assoc]; exact add_nonneg ih (hpair m)
  have htsum : 0 ≤ ∑' k : ℕ, a k :=
    ge_of_tendsto' hsum.hasSum.tendsto_sum_nat fun N ↦ by
      rcases Nat.even_or_odd N with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [show m + m = 2 * m by ring]; exact heven m
      · rw [Finset.sum_range_succ]; refine add_nonneg (heven m) ?_
        dsimp only [a]; rw [pow_mul, neg_one_sq, one_pow, one_mul]; positivity
  linarith
private lemma integrableOn_and_integral_Ioo_rpow_neg_half_mul_neg_log {delta : ℝ}
    (hdelta0 : 0 < delta) (hdelta1 : delta ≤ 1) :
    IntegrableOn (fun u : ℝ ↦ u ^ (-(1 : ℝ) / 2) * (-Real.log u)) (Ioo 0 delta) ∧
      (∫ u in Ioo (0 : ℝ) delta, u ^ (-(1 : ℝ) / 2) * (-Real.log u)) =
        2 * delta ^ (1 / 2 : ℝ) * (-Real.log delta + 2) := by
  let a : ℝ := -Real.log delta
  have ha : 0 ≤ a := neg_nonneg.mpr (Real.log_nonpos hdelta0.le hdelta1)
  have himg : (fun t : ℝ ↦ Real.exp (-t)) '' Ioi a = Ioo (0 : ℝ) delta := by
    ext u; simp only [mem_image, mem_Ioi, mem_Ioo]
    refine ⟨?_, fun ⟨hu1, hu2⟩ ↦ ⟨-Real.log u, ?_, by rw [neg_neg, Real.exp_log hu1]⟩⟩
    · rintro ⟨t, ht, rfl⟩
      have hlt : -t < Real.log delta := by dsimp only [a] at ht; linarith
      exact ⟨Real.exp_pos _, (Real.exp_lt_exp.mpr hlt).trans_eq (Real.exp_log hdelta0)⟩
    · have hlt := Real.log_lt_log hu1 hu2; dsimp only [a]; linarith
  let F : ℝ → ℝ := fun t ↦ -(2 * t + 4) * Real.exp (-t / 2)
  have hderiv : ∀ t ∈ Ici a, HasDerivAt F (t * Real.exp (-t / 2)) t := fun t _ ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ -(2 * s + 4)) (-2) t :=
      (((hasDerivAt_id t).const_mul (2 : ℝ)).add_const (4 : ℝ)).neg.congr_deriv (by ring)
    have hlin : HasDerivAt (fun s : ℝ ↦ -s / 2) (-(1 / 2 : ℝ)) t :=
      ((hasDerivAt_id t).neg.div_const (2 : ℝ)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s / 2))
        (Real.exp (-t / 2) * (-(1 / 2 : ℝ))) t :=
      ((Real.hasDerivAt_exp (-t / 2)).comp t hlin :
        HasDerivAt (Real.exp ∘ fun s : ℝ ↦ -s / 2) _ t)
    refine (hd1.mul hd2).congr_deriv ?_; ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hlim1 : Tendsto (fun s : ℝ ↦ s * Real.exp (-s)) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).congr fun s ↦ by simp
    have hlim2 := hlim1.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    have hlim3 := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.atBot_div_const (by norm_num : (0 : ℝ) < 2))
    have hlim4 : Tendsto (fun t : ℝ ↦ -4 * ((t / 2) * Real.exp (-(t / 2))) -
        4 * Real.exp (-t / 2)) atTop (𝓝 0) := by
      simpa using (hlim2.const_mul (-4 : ℝ)).sub (hlim3.const_mul (4 : ℝ))
    refine hlim4.congr fun t ↦ ?_
    dsimp only [F]; rw [show -(t / 2) = -t / 2 by ring]; ring
  have hint_t : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-t / 2)) (Ioi a) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv
      (fun t ht ↦ by have : 0 < t := lt_of_le_of_lt ha ht; positivity) hlim
  have hcongr_cov : EqOn (fun t : ℝ ↦ |Real.exp (-t) * -1| •
      ((Real.exp (-t)) ^ (-(1 : ℝ) / 2) * (-Real.log (Real.exp (-t)))))
      (fun t : ℝ ↦ t * Real.exp (-t / 2)) (Ioi a) := fun t _ ↦ by
    dsimp only
    rw [mul_neg_one, abs_neg, abs_of_pos (Real.exp_pos _), smul_eq_mul, Real.log_exp, neg_neg,
      ← Real.exp_mul, ← mul_assoc, ← Real.exp_add,
      show -t + -t * (-(1 : ℝ) / 2) = -t / 2 by ring]; ring
  have hmap (t : ℝ) (_ : t ∈ Ioi a) :
      HasDerivWithinAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * -1) (Ioi a) t :=
    (hasDerivAt_neg t).exp.hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi a) :=
    fun _ _ _ _ h ↦ neg_inj.mp (Real.exp_injective h)
  refine ⟨?_, ?_⟩
  · rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hmap hinj]
    exact hint_t.congr_fun hcongr_cov.symm measurableSet_Ioi
  · rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hmap hinj,
      setIntegral_congr_fun measurableSet_Ioi hcongr_cov,
      integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_t hlim]
    dsimp only [F, a]; rw [show -(-Real.log delta) / 2 = Real.log delta * (1 / 2 : ℝ) by ring,
      ← Real.rpow_def_of_pos hdelta0]; ring
private lemma integrableOn_ball_one_rad_integrand {delta : ℝ} (hdelta : 0 < delta) :
    IntegrableOn (fun u : ℝ ↦ u ^ (-(1 : ℝ) / 2) * Real.exp u * Real.expIntegralE1 u)
      (Ioo 0 delta) := by
  let r : ℝ := Real.sqrt (2 * delta)
  have hint2 := integrableOn_sqrt_two_mul_Ioo (Real.sqrt_pos.mpr (by positivity : 0 < 2 * delta))
    integrable_groupedHorseshoeOneReal.integrableOn
  rw [show r ^ 2 / 2 = delta by dsimp only [r]; rw [Real.sq_sqrt (by positivity)]; ring] at hint2
  refine IntegrableOn.congr_fun (hint2.const_mul (2 * Real.pi ^ ((3 : ℝ) / 2)))
    (fun u hu ↦ ?_) measurableSet_Ioo
  have hu0 : 0 < u := hu.1; dsimp only [groupedHorseshoeOneReal]
  rw [show (Real.sqrt (2 * u)) ^ 2 / 2 = u by rw [Real.sq_sqrt (by positivity)]; ring,
    expIntegralReal_one_of_pos hu0, mul_rpow zero_le_two hu0.le]
  calc
    2 * Real.pi ^ ((3 : ℝ) / 2) * ((2 : ℝ) ^ (-(1 : ℝ) / 2) * u ^ (-(1 : ℝ) / 2) *
        (1 / Real.sqrt (2 * Real.pi ^ 3) * Real.exp u * Real.expIntegralE1 u))
        = (2 * ((2 : ℝ) ^ (-(1 : ℝ) / 2) * (1 / Real.sqrt (2 * Real.pi ^ 3)))) *
            Real.pi ^ ((3 : ℝ) / 2) *
            (u ^ (-(1 : ℝ) / 2) * Real.exp u * Real.expIntegralE1 u) := by ring
    _ = u ^ (-(1 : ℝ) / 2) * Real.exp u * Real.expIntegralE1 u := by
        rw [two_mul_two_rpow_neg_half_mul_inv_sqrt_two_pi_cube, ← Real.rpow_add Real.pi_pos]
        norm_num
private lemma exists_nat_tail_const_bound (N0 : ℕ) (hN0 : 1 ≤ N0) (f : ℕ → ℝ) (C0 : ℝ)
    (htail : ∀ n : ℕ, N0 ≤ n → f n ≤ C0) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → f n ≤ C := by
  let S : Finset ℕ := Finset.Ico 1 (N0 + 1)
  refine ⟨max C0 (S.sup' ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩ f), fun n hn ↦ ?_⟩
  by_cases hn_lt : n ≤ N0
  · exact le_trans (Finset.le_sup' f (Finset.mem_Ico.mpr ⟨hn, by omega⟩)) (le_max_right _ _)
  · exact le_trans (htail n (by omega)) (le_max_left _ _)
private lemma tail_risk_rate_of_ball_lower_bound {d N0 : ℕ} (hd : 1 ≤ d) (hN0 : 1 ≤ N0)
    {sigma c0 alpha k : ℝ} (hsigma : 0 < sigma) (hc0 : 0 < c0)
    (theta0 : EuclideanSpace ℝ (Fin d))
    (hlog_pos : ∀ n : ℕ, N0 ≤ n → 0 < Real.log n)
    (hball : ∀ n : ℕ, N0 ≤ n →
      c0 * ((Real.log n) ^ k * (n : ℝ) ^ (-alpha / 2)) ≤
        ∫ theta in Metric.closedBall theta0 (sigma * Real.sqrt (2 / (n : ℝ))),
          groupedHorseshoePDFReal d theta) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ghsCesaroRisk d n sigma theta0 ≤
        alpha * Real.log n / (2 * n) - k * Real.log (Real.log n) / n + C / n := by
  obtain ⟨C, hC⟩ := exists_nat_tail_const_bound N0 hN0
    (fun n : ℕ ↦ (n : ℝ) * (ghsCesaroRisk d n sigma theta0 -
      (alpha * Real.log n / (2 * n) - k * Real.log (Real.log n) / n)))
    (1 - Real.log c0) fun n hn ↦ by
      have hn1 : 1 ≤ n := le_trans hN0 hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlogn := hlog_pos n hn
      have hkl := ghsCesaroRisk_le_klBall_bound hd hn1 hsigma theta0
      have hlog_ball := Real.log_le_log (by positivity) (hball n hn)
      rw [Real.log_mul hc0.ne' (by positivity),
        Real.log_mul (Real.rpow_pos_of_pos hlogn k).ne' (by positivity),
        Real.log_rpow hlogn, Real.log_rpow hn_pos] at hlog_ball
      have hmul := mul_le_mul_of_nonneg_left (show ghsCesaroRisk d n sigma theta0 ≤
        (1 : ℝ) / n - (1 / (n : ℝ)) *
          (Real.log c0 + (k * Real.log (Real.log n) + (-alpha / 2) * Real.log n)) by
        linarith [hkl, mul_le_mul_of_nonneg_left hlog_ball (by positivity : 0 ≤ 1 / (n : ℝ))])
        hn_pos.le
      rw [show (n : ℝ) * ((1 : ℝ) / n - (1 / (n : ℝ)) *
            (Real.log c0 + (k * Real.log (Real.log n) + (-alpha / 2) * Real.log n))) =
          1 - Real.log c0 - k * Real.log (Real.log n) + alpha * Real.log n / 2 by
        field_simp [hn_pos.ne']; ring] at hmul
      rw [show (n : ℝ) * (ghsCesaroRisk d n sigma theta0 -
            (alpha * Real.log n / (2 * n) - k * Real.log (Real.log n) / n)) =
          (n : ℝ) * ghsCesaroRisk d n sigma theta0 - alpha * Real.log n / 2 +
            k * Real.log (Real.log n) by field_simp [hn_pos.ne']; ring]
      linarith
  refine ⟨C, fun n hn1 ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2 := div_le_div_of_nonneg_right (hC n hn1) hn_pos.le
  rw [mul_div_cancel_left₀ _ hn_pos.ne', sub_le_iff_le_add] at h2; linarith
private lemma sigma_sqrt_two_div_props {n : ℕ} (hn : 1 ≤ n) {sigma : ℝ} (hsigma : 0 < sigma) :
    0 < sigma * Real.sqrt (2 / (n : ℝ)) ∧
    0 < sigma ^ 2 / (n : ℝ) ∧
    (sigma * Real.sqrt (2 / (n : ℝ))) ^ 2 / 2 = sigma ^ 2 / (n : ℝ) ∧
    (sigma ^ 2 / (n : ℝ)) ^ (1 / 2 : ℝ) = sigma * (n : ℝ) ^ (-(1 : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  · rw [div_rpow (sq_nonneg _) hn_pos.le, ← rpow_natCast sigma 2, ← rpow_mul hsigma.le,
      show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, rpow_one,
      show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, rpow_neg hn_pos.le, div_eq_mul_inv]

/-- **Case 1** ($\boldsymbol{\theta}^0 = \mathbf{0}$, $d = 1$, Section 9.1.1 of `arXiv:2407.11423`):
the Grouped Horseshoe prior achieves the super-efficient Cesàro-average risk rate
$$R_n \le \frac{\log n}{2n} - \frac{\log \log n}{n} + O\left(\frac{1}{n}\right).$$ -/
theorem ghsCesaroRisk_zero_one_bound {sigma : ℝ} (hsigma : 0 < sigma) :
    ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n →
      ghsCesaroRisk 1 n sigma 0 ≤
        Real.log n / (2 * n) - Real.log (Real.log n) / n + C / n := by
  let delta0 : ℝ := min 1 (Real.exp (-2 * |Real.eulerMascheroniConstant|))
  have hdelta0_pos : 0 < delta0 := lt_min zero_lt_one (Real.exp_pos _)
  let N0 : ℕ := max 3 (max (Nat.ceil (sigma ^ 2 / delta0) + 1) (Nat.ceil (sigma ^ 4) + 1))
  let c0 : ℝ := Real.pi ^ (-(3 : ℝ) / 2) * (sigma / 2)
  have hc0 : 0 < c0 := by positivity
  obtain ⟨C, hC⟩ := tail_risk_rate_of_ball_lower_bound (d := 1) (N0 := N0) le_rfl (by omega)
    (c0 := c0) (alpha := 1) (k := 1) hsigma hc0 (0 : EuclideanSpace ℝ (Fin 1))
    (fun n hn ↦ Real.log_pos (by
      have h1 : 3 ≤ n := le_trans (le_max_left _ _) hn; exact_mod_cast (show 1 < n by omega)))
    (fun n hn ↦ by
      have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
      have hmax2 : max (Nat.ceil (sigma ^ 2 / delta0) + 1) (Nat.ceil (sigma ^ 4) + 1) ≤ n :=
        le_trans (le_max_right _ _) hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      obtain ⟨hr, hdelta_pos, hr2, hdelta_half⟩ :=
        sigma_sqrt_two_div_props (n := n) (by omega) hsigma
      let delta : ℝ := sigma ^ 2 / (n : ℝ)
      have hdelta_le_d0 : delta ≤ delta0 := by
        have hceil : sigma ^ 2 / delta0 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast
          (show Nat.ceil (sigma ^ 2 / delta0) ≤ n by
            have := le_trans (le_max_left _ _) hmax2; omega))
        dsimp only [delta]; rw [div_le_iff₀ hn_pos]; rw [div_le_iff₀ hdelta0_pos] at hceil; linarith
      have hdelta_le1 : delta ≤ 1 := hdelta_le_d0.trans (min_le_left _ _)
      have hsigma4_le : sigma ^ 4 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast
        (show Nat.ceil (sigma ^ 4) ≤ n by have := le_trans (le_max_right _ _) hmax2; omega))
      obtain ⟨hint_log, hval_log⟩ :=
        integrableOn_and_integral_Ioo_rpow_neg_half_mul_neg_log hdelta_pos hdelta_le1
      have hint_mono : (1 / 2 : ℝ) *
          (∫ u in Ioo (0 : ℝ) delta, u ^ (-(1 : ℝ) / 2) * (-Real.log u)) ≤
          ∫ u in Ioo (0 : ℝ) delta, u ^ (-(1 : ℝ) / 2) * Real.exp u * Real.expIntegralE1 u := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on (hint_log.const_mul (1 / 2 : ℝ))
          (integrableOn_ball_one_rad_integrand hdelta_pos) measurableSet_Ioo fun u hu ↦ ?_
        have hu0 : 0 < u := hu.1
        have hu_le_d0 : u ≤ delta0 := hu.2.le.trans hdelta_le_d0
        have hu1 : u ≤ 1 := hu_le_d0.trans (min_le_left _ _)
        have hlog_le : Real.log u ≤ -2 * |Real.eulerMascheroniConstant| :=
          (Real.log_le_log hu0 (hu_le_d0.trans (min_le_right _ _))).trans_eq (Real.log_exp _)
        have hE1 : (1 / 2 : ℝ) * (-Real.log u) ≤ Real.expIntegralE1 u := by
          have := expIntegralE1_ge_neg_eulerMascheroni_sub_log hu0 hu1
          have := neg_le_neg (le_abs_self Real.eulerMascheroniConstant); linarith
        rw [show (1 / 2 : ℝ) * (u ^ (-(1 : ℝ) / 2) * (-Real.log u)) =
          u ^ (-(1 : ℝ) / 2) * 1 * ((1 / 2 : ℝ) * (-Real.log u)) by ring]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.one_le_exp hu0.le) (by positivity)) hE1
          (by have := Real.log_nonpos hu0.le hu1; linarith) (by positivity)
      rw [hval_log] at hint_mono
      have hlog_delta : (1 / 2 : ℝ) * Real.log n ≤ -Real.log delta := by
        dsimp only [delta]; rw [Real.log_div (sq_pos_of_pos hsigma).ne' hn_pos.ne']
        have h1 : Real.log ((sigma ^ 2) ^ 2) ≤ Real.log n :=
          Real.log_le_log (by positivity) (by nlinarith)
        rw [Real.log_pow] at h1; push_cast at h1; linarith
      have hrad_ge : (sigma / 2) * (Real.log n * (n : ℝ) ^ (-(1 : ℝ) / 2)) ≤
          ∫ u in Ioo (0 : ℝ) delta, u ^ (-(1 : ℝ) / 2) * Real.exp u * Real.expIntegralE1 u := by
        have h1 : (sigma * (n : ℝ) ^ (-(1 : ℝ) / 2)) * ((1 / 2 : ℝ) * Real.log n) ≤
            delta ^ (1 / 2 : ℝ) * (-Real.log delta + 2) := by
          rw [hdelta_half]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith [show (sigma / 2) * (Real.log n * (n : ℝ) ^ (-(1 : ℝ) / 2)) =
          (sigma * (n : ℝ) ^ (-(1 : ℝ) / 2)) * ((1 / 2 : ℝ) * Real.log n) by ring,
          show (1 / 2 : ℝ) * (2 * delta ^ (1 / 2 : ℝ) * (-Real.log delta + 2)) =
            delta ^ (1 / 2 : ℝ) * (-Real.log delta + 2) by ring]
      rw [rpow_one, integral_closedBall_zero_one_groupedHorseshoePDFReal hr, hr2]
      dsimp only [c0]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrad_ge (by positivity))
  exact ⟨C, fun n hn3 ↦ by simpa only [Nat.cast_one, one_mul] using hC n (by omega)⟩

/-! ### 3. Case 2: $\boldsymbol{\theta}^0 = \mathbf{0}$ and $d \ge 2$ -/

/-- Radial ball integral identity for $d \ge 2$ (Eq. `\label{eq:SloveniaFrontier}` of
`arXiv:2407.11423`): for $r > 0$,
$$\int_{\|\boldsymbol{\theta}\| \le r} \mathfrak{p}_{\mathrm{HS}, d}(\boldsymbol{\theta})
\,d\boldsymbol{\theta} = \frac{\Gamma((d+1)/2)}{\pi \Gamma(d/2)}
\int_0^{r^2 / 2} u^{-1/2} \exp(u) E_{(d+1)/2}(u)\,du.$$ -/
theorem integral_closedBall_zero_groupedHorseshoePDFReal {d : ℕ} (hd : 2 ≤ d)
    {r : ℝ} (hr : 0 < r) :
    ∫ theta in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r,
        groupedHorseshoePDFReal d theta =
      (Real.Gamma ((d + 1 : ℝ) / 2) / (Real.pi * Real.Gamma ((d : ℝ) / 2))) *
        ∫ u in Ioo (0 : ℝ) (r ^ 2 / 2),
          u ^ (-(1 : ℝ) / 2) * Real.exp u * expIntegralReal ((d + 1 : ℝ) / 2) u := by
  let E := EuclideanSpace ℝ (Fin d)
  have hfinrank : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  have : Nontrivial E := (Module.finrank_pos_iff (R := ℝ)).mp (by rw [hfinrank]; omega)
  rw [setIntegral_congr_set (Measure.addHaar_closedBall_ae_eq_ball volume 0 r),
    TauCeti.setIntegral_ball_zero_eq_integral_Ioo
      (integrable_groupedHorseshoePDFReal (by omega)).integrableOn, hfinrank]
  have hsphere_eval : ∀ s ∈ Ioo (0 : ℝ) r,
      s ^ (d - 1) • (∫ u : sphere (0 : E) 1,
        groupedHorseshoePDFReal d (s • (u : E)) ∂(volume : Measure E).toSphere) =
      (volume : Measure E).toSphere.real univ *
        (groupedHorseshoeConst d * Real.exp (s ^ 2 / 2) *
          expIntegralReal ((d + 1 : ℝ) / 2) (s ^ 2 / 2)) := by
    intro s hs; have hs0 : 0 < s := hs.1
    simp_rw [show ∀ u : sphere (0 : E) 1,
      groupedHorseshoePDFReal d (s • (u : E)) =
        groupedHorseshoeConst d * Real.exp (s ^ 2 / 2) *
          expIntegralReal ((d + 1 : ℝ) / 2) (s ^ 2 / 2) / s ^ (d - 1) from fun u ↦ by
        rw [groupedHorseshoePDFReal_def, norm_smul, norm_eq_of_mem_sphere u, mul_one,
          Real.norm_of_nonneg hs0.le], integral_const, smul_eq_mul]
    field_simp [pow_ne_zero (d - 1) hs0.ne']
  rw [setIntegral_congr_fun measurableSet_Ioo hsphere_eval, integral_const_mul]
  have hsphere_vol : (volume : Measure E).toSphere.real univ =
      2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) := by
    have h1 := TauCeti.integral_Ioo_pow_mul_toSphere_real_univ (μ := (volume : Measure E)) (R := 1)
    rw [hfinrank, TauCeti.volume_real_unitBall, hfinrank] at h1
    have hd1 : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega)
    have hint_pow : (∫ s in Ioo (0 : ℝ) 1, s ^ (d - 1)) = 1 / (d : ℝ) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        integral_pow, one_pow, zero_pow (by omega), sub_zero, hd1]
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hgam0 : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    rw [hint_pow, Real.Gamma_add_one (by positivity)] at h1
    have h2 : (volume : Measure E).toSphere.real univ =
        (d : ℝ) * (Real.pi ^ ((d : ℝ) / 2) / (((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2))) := by
      rw [← h1]; field_simp [hd_pos.ne']
    rw [h2]; field_simp [hd_pos.ne', hgam0]
  have hcov : (∫ s in Ioo (0 : ℝ) r,
      groupedHorseshoeConst d * Real.exp (s ^ 2 / 2) *
        expIntegralReal ((d + 1 : ℝ) / 2) (s ^ 2 / 2)) =
      (2 : ℝ) ^ (-(1 : ℝ) / 2) * groupedHorseshoeConst d *
        ∫ u in Ioo (0 : ℝ) (r ^ 2 / 2),
          u ^ (-(1 : ℝ) / 2) * Real.exp u * expIntegralReal ((d + 1 : ℝ) / 2) u := by
    rw [integral_Ioo_sqrt_two_mul hr, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu0 : 0 < u := hu.1
    rw [show (Real.sqrt (2 * u)) ^ 2 / 2 = u by rw [Real.sq_sqrt (by positivity)]; ring,
      mul_rpow zero_le_two hu0.le]; ring
  rw [hcov, hsphere_vol, groupedHorseshoeConst_def, ← mul_assoc]; congr 1
  rw [show Real.sqrt (2 * Real.pi ^ (d + 2)) =
      (2 : ℝ) ^ (1 / 2 : ℝ) * Real.pi ^ ((d : ℝ) / 2 + 1) by
    rw [Real.sqrt_eq_rpow, mul_rpow zero_le_two (pow_nonneg Real.pi_nonneg _),
      ← rpow_natCast Real.pi (d + 2), ← rpow_mul Real.pi_nonneg]; push_cast; congr 2; ring,
    Real.rpow_add Real.pi_pos, Real.rpow_one]
  have h2pow : (2 : ℝ) * ((2 : ℝ) ^ (-(1 : ℝ) / 2) * ((2 : ℝ) ^ (1 / 2 : ℝ))⁻¹) = 1 := by
    rw [← rpow_neg zero_le_two,
      show (2 : ℝ) * ((2 : ℝ) ^ (-(1 : ℝ) / 2) * (2 : ℝ) ^ (-(1 / 2 : ℝ))) =
        (2 : ℝ) ^ (1 : ℝ) * ((2 : ℝ) ^ (-(1 : ℝ) / 2) * (2 : ℝ) ^ (-(1 / 2 : ℝ))) by
          rw [rpow_one],
      ← rpow_add zero_lt_two, ← rpow_add zero_lt_two]; norm_num
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hgam_ne : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpipow_ne : Real.pi ^ ((d : ℝ) / 2) ≠ 0 := by positivity
  calc
    2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) *
        ((2 : ℝ) ^ (-(1 : ℝ) / 2) * (Real.Gamma ((d + 1 : ℝ) / 2) /
          ((2 : ℝ) ^ (1 / 2 : ℝ) * (Real.pi ^ ((d : ℝ) / 2) * Real.pi))))
        = (2 * ((2 : ℝ) ^ (-(1 : ℝ) / 2) * ((2 : ℝ) ^ (1 / 2 : ℝ))⁻¹)) *
            (Real.pi ^ ((d : ℝ) / 2) / Real.pi ^ ((d : ℝ) / 2)) *
            (Real.Gamma ((d + 1 : ℝ) / 2) / (Real.pi * Real.Gamma ((d : ℝ) / 2))) := by
          field_simp [hpi_ne, hgam_ne, hpipow_ne]
    _ = Real.Gamma ((d + 1 : ℝ) / 2) / (Real.pi * Real.Gamma ((d : ℝ) / 2)) := by
          rw [h2pow, div_self hpipow_ne, one_mul, one_mul]
private lemma expIntegralReal_antitone {nu x y : ℝ} (hx0 : 0 < x) (hxy : x ≤ y) :
    expIntegralReal nu y ≤ expIntegralReal nu x := by
  rw [expIntegralReal_def, expIntegralReal_def]
  refine setIntegral_mono_on (integrableOn_expIntegralReal_Ioi nu (lt_of_lt_of_le hx0 hxy))
    (integrableOn_expIntegralReal_Ioi nu hx0) measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 < t := zero_lt_one.trans ht
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
private lemma integrableOn_ball_ge_two_rad_integrand {d : ℕ} (hd : 2 ≤ d)
    {delta : ℝ} (hdelta : 0 < delta) :
    IntegrableOn (fun u : ℝ ↦
        u ^ (-(1 : ℝ) / 2) * Real.exp u * expIntegralReal ((d + 1 : ℝ) / 2) u)
      (Ioo 0 delta) := by
  have hnu : 1 < (d + 1 : ℝ) / 2 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  let M : ℝ := Real.exp delta * (1 / ((d + 1 : ℝ) / 2 - 1))
  have hint_dom : IntegrableOn (fun u : ℝ ↦ M * u ^ (-(1 : ℝ) / 2)) (Ioo 0 delta) := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le hdelta.le]
    exact (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul M
  have hmeas_u : Measurable fun u : ℝ ↦
      u ^ (-(1 : ℝ) / 2) * Real.exp u * expIntegralReal ((d + 1 : ℝ) / 2) u :=
    ((measurable_id.pow_const _).mul Real.measurable_exp).mul
      (StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right'
        ((Real.measurable_exp.comp (measurable_fst.neg.mul measurable_snd)).div
          (measurable_snd.pow_const _)).stronglyMeasurable))
  have hint_zero : IntegrableOn (fun t : ℝ ↦ Real.exp (-0 * t) / t ^ ((d + 1 : ℝ) / 2))
      (Ioi (1 : ℝ)) := by
    rw [integrableOn_congr_fun (fun t ht ↦ by
        have ht0 : 0 < t := zero_lt_one.trans ht
        rw [neg_zero, zero_mul, Real.exp_zero, one_div, ← rpow_neg ht0.le]) measurableSet_Ioi,
      integrableOn_Ioi_rpow_iff zero_lt_one]; linarith
  refine hint_dom.mono' hmeas_u.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hu0 : 0 < u := hu.1
  have hE_le : expIntegralReal ((d + 1 : ℝ) / 2) u ≤ 1 / ((d + 1 : ℝ) / 2 - 1) := by
    rw [← expIntegralReal_zero_of_one_lt hnu, expIntegralReal_def, expIntegralReal_def]
    refine setIntegral_mono_on (integrableOn_expIntegralReal_Ioi _ hu0) hint_zero
      measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := zero_lt_one.trans ht
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (expIntegralReal_nonneg _ hu0))]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu.2.le) (by positivity))
    hE_le (expIntegralReal_nonneg _ hu0) (by positivity)).trans_eq (by dsimp only [M]; ring)

/-- **Case 2** ($\boldsymbol{\theta}^0 = \mathbf{0}$, $d \ge 2$, Section 9.1.2 of
`arXiv:2407.11423`): for $d \ge 2$, the Cesàro-average risk satisfies
$$R_n \le \frac{\log n}{2n} + O\left(\frac{1}{n}\right).$$ -/
theorem ghsCesaroRisk_zero_two_le_bound {d : ℕ} (hd : 2 ≤ d)
    {sigma : ℝ} (hsigma : 0 < sigma) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ghsCesaroRisk d n sigma 0 ≤ Real.log n / (2 * n) + C / n := by
  let N0 : ℕ := max 1 (Nat.ceil (sigma ^ 2) + 1)
  let c0 : ℝ := (Real.Gamma ((d + 1 : ℝ) / 2) / (Real.pi * Real.Gamma ((d : ℝ) / 2))) *
    (expIntegralReal ((d + 1 : ℝ) / 2) 1 * (2 * sigma))
  have hc0 : 0 < c0 := by
    have := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (d + 1 : ℝ) / 2)
    have := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (d : ℝ) / 2)
    have := expIntegralReal_pos_of_pos ((d + 1 : ℝ) / 2) zero_lt_one; positivity
  obtain ⟨C, hC⟩ := tail_risk_rate_of_ball_lower_bound (N0 := N0) (by omega) (le_max_left _ _)
    (c0 := c0) (alpha := 1) (k := 0) hsigma hc0 (0 : EuclideanSpace ℝ (Fin d))
    (fun n hn ↦ Real.log_pos (by
      have h1 : 0 < Nat.ceil (sigma ^ 2) := Nat.ceil_pos.mpr (sq_pos_of_pos hsigma)
      have h2 : Nat.ceil (sigma ^ 2) + 1 ≤ n := le_trans (le_max_right _ _) hn
      exact_mod_cast (show 1 < n by omega)))
    (fun n hn ↦ by
      have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      obtain ⟨hr, hdelta_pos, hr2, hdelta_half⟩ := sigma_sqrt_two_div_props hn1 hsigma
      let delta : ℝ := sigma ^ 2 / (n : ℝ)
      have hdelta_le1 : delta ≤ 1 := by
        have hceil : sigma ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast
          (show Nat.ceil (sigma ^ 2) ≤ n by have := le_trans (le_max_right _ _) hn; omega))
        dsimp only [delta]; rw [div_le_one hn_pos]; exact hceil
      have hrpow_int : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 : ℝ) / 2)) (Ioo 0 delta) := by
        rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
          ← intervalIntegrable_iff_integrableOn_Ioc_of_le hdelta_pos.le]
        exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have hmono : (∫ u in Ioo (0 : ℝ) delta,
          expIntegralReal ((d + 1 : ℝ) / 2) 1 * u ^ (-(1 : ℝ) / 2)) ≤
          ∫ u in Ioo (0 : ℝ) delta,
            u ^ (-(1 : ℝ) / 2) * Real.exp u * expIntegralReal ((d + 1 : ℝ) / 2) u := by
        refine setIntegral_mono_on (hrpow_int.const_mul _)
          (integrableOn_ball_ge_two_rad_integrand hd hdelta_pos) measurableSet_Ioo fun u hu ↦ ?_
        have hu0 : 0 < u := hu.1
        rw [show expIntegralReal ((d + 1 : ℝ) / 2) 1 * u ^ (-(1 : ℝ) / 2) =
          u ^ (-(1 : ℝ) / 2) * 1 * expIntegralReal ((d + 1 : ℝ) / 2) 1 by ring]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.one_le_exp hu0.le) (by positivity))
          (expIntegralReal_antitone hu0 (hu.2.le.trans hdelta_le1))
          (expIntegralReal_nonneg _ zero_lt_one) (by positivity)
      rw [integral_const_mul,
        show (∫ u in Ioo (0 : ℝ) delta, u ^ (-(1 : ℝ) / 2)) = 2 * delta ^ (1 / 2 : ℝ) by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hdelta_pos.le,
            integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2)),
            Real.zero_rpow (by norm_num)]; norm_num; ring, hdelta_half] at hmono
      rw [rpow_zero, one_mul, integral_closedBall_zero_groupedHorseshoePDFReal hd hr, hr2]
      dsimp only [c0]; rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith [show expIntegralReal ((d + 1 : ℝ) / 2) 1 * (2 * sigma) * (n : ℝ) ^ (-(1 : ℝ) / 2) =
        expIntegralReal ((d + 1 : ℝ) / 2) 1 * (2 * (sigma * (n : ℝ) ^ (-(1 : ℝ) / 2))) by ring])
  exact ⟨C, fun n hn1 ↦ by simpa only [one_mul, zero_mul, zero_div, sub_zero] using hC n hn1⟩

/-! ### 4. Case 3: $\boldsymbol{\theta}^0 \ne \mathbf{0}$ for All $d \ge 1$ -/
private def cubeSet (d : ℕ) (theta0 : EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  { theta | ∀ i : Fin d, |theta i - theta0 i| ≤ h }
private lemma cubeSet_subset_closedBall {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {sigma : ℝ} (hsigma : 0 < sigma) (theta0 : EuclideanSpace ℝ (Fin d)) :
    cubeSet d theta0 ((sigma / Real.sqrt d) * Real.sqrt (2 / (n : ℝ))) ⊆
      Metric.closedBall theta0 (sigma * Real.sqrt (2 / (n : ℝ))) := by
  intro theta htheta; rw [mem_closedBall, dist_eq_norm]
  let r : ℝ := sigma * Real.sqrt (2 / (n : ℝ))
  let h : ℝ := (sigma / Real.sqrt d) * Real.sqrt (2 / (n : ℝ))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh_pos : 0 < h := by positivity
  have hsq : ‖theta - theta0‖ ^ 2 ≤ r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum_le : (∑ i : Fin d, ‖(theta - theta0) i‖ ^ 2) ≤ (d : ℝ) * h ^ 2 := by
      refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      rw [PiLp.sub_apply, Real.norm_eq_abs]
      exact sq_le_sq.mpr (by rw [abs_abs, abs_of_pos hh_pos]; exact htheta i)
    have hdh : (d : ℝ) * h ^ 2 = r ^ 2 := by
      dsimp only [h, r]; rw [mul_pow, div_pow, Real.sq_sqrt hd_pos.le,
        Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hd_pos.ne']
    linarith
  nlinarith [norm_nonneg (theta - theta0), (by positivity : 0 ≤ r)]
private lemma cubeSet_preimage_pi_Icc (d : ℕ) (theta0 : EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    cubeSet d theta0 h =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        (Set.univ.pi fun i : Fin d ↦ Icc (theta0 i - h) (theta0 i + h)) := by
  ext theta; simp only [cubeSet, Set.mem_ofPred_eq, mem_preimage, Set.mem_pi, Set.mem_univ,
    forall_true_left, mem_Icc, abs_le, MeasurableEquiv.coe_toLp_symm]
  exact forall_congr' fun _ ↦
    ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
private lemma measurableSet_cubeSet (d : ℕ) (theta0 : EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    MeasurableSet (cubeSet d theta0 h) :=
  cubeSet_preimage_pi_Icc d theta0 h ▸
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
private lemma volume_cubeSet (d : ℕ) (theta0 : EuclideanSpace ℝ (Fin d)) {h : ℝ} (hh : 0 < h) :
    volume (cubeSet d theta0 h) = ENNReal.ofReal ((2 * h) ^ d) := by
  rw [cubeSet_preimage_pi_Icc,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
    MeasureTheory.volume_pi_pi]
  simp_rw [fun i : Fin d ↦ show volume (Icc (theta0 i - h) (theta0 i + h)) =
    ENNReal.ofReal (2 * h) by rw [Real.volume_Icc]; congr 1; ring]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity)]

/-- **Case 3** ($\boldsymbol{\theta}^0 \ne \mathbf{0}$, $d \ge 1$, Section 9.2 of
`arXiv:2407.11423`): for any nonzero true parameter $\boldsymbol{\theta}^0 \ne \mathbf{0}$,
$$R_n \le \frac{d \log n}{2n} + O\left(\frac{1}{n}\right).$$ -/
theorem ghsCesaroRisk_ne_zero_bound {d : ℕ} (hd : 1 ≤ d)
    {sigma : ℝ} (hsigma : 0 < sigma)
    {theta0 : EuclideanSpace ℝ (Fin d)} (htheta0 : theta0 ≠ 0) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ghsCesaroRisk d n sigma theta0 ≤ (d : ℝ) * Real.log n / (2 * n) + C / n := by
  let r0 : ℝ := ‖theta0‖
  have hr0 : 0 < r0 := norm_pos_iff.mpr htheta0
  let N0 : ℕ := max 2 (Nat.ceil (8 * sigma ^ 2 / r0 ^ 2) + 1)
  let amin : ℝ := (r0 / 2) ^ 2 / 2
  let amax : ℝ := (3 * r0 / 2) ^ 2 / 2
  have hamax : 0 < amax := by positivity
  let m0 : ℝ := groupedHorseshoeConst d * Real.exp amin *
    expIntegralReal ((d + 1 : ℝ) / 2) amax / (3 * r0 / 2) ^ (d - 1)
  have hm0 : 0 < m0 := by
    have := groupedHorseshoeConst_pos d
    have := expIntegralReal_pos_of_pos ((d + 1 : ℝ) / 2) hamax; positivity
  let c0 : ℝ := m0 * (2 * sigma * Real.sqrt (2 / (d : ℝ))) ^ d
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨C, hC⟩ := tail_risk_rate_of_ball_lower_bound (N0 := N0) hd (by omega)
    (c0 := c0) (alpha := (d : ℝ)) (k := 0) hsigma (by positivity : 0 < c0) theta0
    (fun n hn ↦ Real.log_pos (by
      have := le_trans (le_max_left _ _) hn; exact_mod_cast (show 1 < n by omega)))
    (fun n hn ↦ by
      have hn1 : 1 ≤ n := by have := le_trans (le_max_left _ _) hn; omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      let r : ℝ := sigma * Real.sqrt (2 / (n : ℝ))
      let h : ℝ := (sigma / Real.sqrt d) * Real.sqrt (2 / (n : ℝ))
      have hh : 0 < h := by positivity
      have hr_le : r ≤ r0 / 2 := by
        have hceil : 8 * sigma ^ 2 / r0 ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans
          (by exact_mod_cast (show Nat.ceil (8 * sigma ^ 2 / r0 ^ 2) ≤ n by
            have := le_trans (le_max_right _ _) hn; omega))
        rw [div_le_iff₀ (sq_pos_of_pos hr0)] at hceil
        have hsq : r ^ 2 ≤ (r0 / 2) ^ 2 := by
          dsimp only [r]; rw [show (r0 / 2) ^ 2 = r0 ^ 2 / 4 by ring, mul_pow,
            Real.sq_sqrt (by positivity), mul_div_assoc',
            div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 4)]; nlinarith
        nlinarith [show 0 < r by positivity]
      have hcube_int : c0 * (n : ℝ) ^ (-(d : ℝ) / 2) ≤
          ∫ theta in cubeSet d theta0 h, groupedHorseshoePDFReal d theta := by
        have hmono := setIntegral_mono_on (integrableOn_const (C := m0) (by
            rw [volume_cubeSet d theta0 hh]; exact ENNReal.ofReal_ne_top))
          (integrable_groupedHorseshoePDFReal hd).integrableOn
          (measurableSet_cubeSet d theta0 h) fun theta htheta ↦ by
            have hdist : ‖theta - theta0‖ ≤ r := by
              have := cubeSet_subset_closedBall hd hn1 hsigma theta0 htheta
              rwa [mem_closedBall, dist_eq_norm] at this
            have hnorm_lb : r0 / 2 ≤ ‖theta‖ := by
              have : r0 ≤ ‖theta‖ + ‖theta - theta0‖ :=
                (show r0 = ‖theta + (theta0 - theta)‖ by dsimp only [r0]; abel_nf).trans_le
                  (by rw [norm_sub_rev theta theta0]; exact norm_add_le _ _)
              linarith
            have hnorm_ub : ‖theta‖ ≤ 3 * r0 / 2 := by
              have : ‖theta‖ ≤ r0 + ‖theta - theta0‖ :=
                (show ‖theta‖ = ‖theta0 + (theta - theta0)‖ by abel_nf).trans_le (norm_add_le _ _)
              linarith
            have hnorm_pos : 0 < ‖theta‖ := lt_of_lt_of_le (by positivity) hnorm_lb
            rw [groupedHorseshoePDFReal_def]; dsimp only [m0]
            refine div_le_div₀ (by
                have := groupedHorseshoeConst_pos d
                have := expIntegralReal_nonneg ((d + 1 : ℝ) / 2)
                  (by positivity : 0 < ‖theta‖ ^ 2 / 2)
                positivity) ?_ (pow_pos hnorm_pos (d - 1))
              (pow_le_pow_left₀ hnorm_pos.le hnorm_ub _)
            exact mul_le_mul (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by dsimp only [amin]; nlinarith))
              (groupedHorseshoeConst_pos d).le)
              (expIntegralReal_antitone (by positivity) (by dsimp only [amax]; nlinarith))
              (expIntegralReal_nonneg _ hamax)
              (mul_nonneg (groupedHorseshoeConst_pos d).le (Real.exp_nonneg _))
        rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_cubeSet d theta0 hh,
          ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg zero_le_two hh.le) d)] at hmono
        have hvol_eq : (2 * h) ^ d * m0 = c0 * (n : ℝ) ^ (-(d : ℝ) / 2) := by
          have h2h : 2 * h =
              (2 * sigma * Real.sqrt (2 / (d : ℝ))) * (n : ℝ) ^ (-(1 : ℝ) / 2) := by
            dsimp only [h]; rw [sqrt_div zero_le_two, sqrt_div zero_le_two,
              Real.sqrt_eq_rpow (n : ℝ), div_eq_mul_inv,
              show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, rpow_neg hn_pos.le]; ring
          rw [h2h, mul_pow, ← rpow_natCast ((n : ℝ) ^ (-(1 : ℝ) / 2)) d, ← rpow_mul hn_pos.le,
            show -(1 : ℝ) / 2 * (d : ℝ) = -(d : ℝ) / 2 by ring]; dsimp only [c0]; ring
        linarith
      rw [rpow_zero, one_mul]
      exact hcube_int.trans
        (setIntegral_mono_set (integrable_groupedHorseshoePDFReal hd).integrableOn
          (Filter.Eventually.of_forall fun theta ↦ groupedHorseshoePDFReal_nonneg d theta)
          (Filter.Eventually.of_forall (cubeSet_subset_closedBall hd hn1 hsigma theta0))))
  exact ⟨C, fun n hn1 ↦ by simpa only [zero_mul, zero_div, sub_zero] using hC n hn1⟩

/-! ### 5. Unified Risk Convergence Rate Theorem (Result 4) -/

/-- **Result 4** (`\label{res:riskRes}` of `arXiv:2407.11423`): unified Cesàro-average risk
convergence rates for the Bayes predictive density under the $d$-dimensional Grouped Horseshoe prior
across the three regimes $(\boldsymbol{\theta}^0 = \mathbf{0}, d = 1)$,
$(\boldsymbol{\theta}^0 = \mathbf{0}, d \ge 2)$, and $\boldsymbol{\theta}^0 \ne \mathbf{0}$. -/
theorem ghsCesaroRisk_rate_summary {d : ℕ} (hd : 1 ≤ d)
    {sigma : ℝ} (hsigma : 0 < sigma) (theta0 : EuclideanSpace ℝ (Fin d)) :
    (theta0 = 0 ∧ d = 1 →
      ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n →
        ghsCesaroRisk d n sigma theta0 ≤
          Real.log n / (2 * n) - Real.log (Real.log n) / n + C / n) ∧
    (theta0 = 0 ∧ 2 ≤ d →
      ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
        ghsCesaroRisk d n sigma theta0 ≤ Real.log n / (2 * n) + C / n) ∧
    (theta0 ≠ 0 →
      ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
        ghsCesaroRisk d n sigma theta0 ≤ (d : ℝ) * Real.log n / (2 * n) + C / n) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨rfl, rfl⟩; exact ghsCesaroRisk_zero_one_bound hsigma
  · rintro ⟨rfl, hd2⟩; exact ghsCesaroRisk_zero_two_le_bound hd2 hsigma
  · intro hne; exact ghsCesaroRisk_ne_zero_bound hd hsigma hne

end Papers.arxiv_2407_11423
