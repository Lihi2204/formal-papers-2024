module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gastón De Boni Rovella, Meryem Benammar,
   Tarik Benaddi, Hugo Meric, "Scalable Syndrome-based Neural Decoders for Bit-Interleaved Coded
   Modulations", arXiv:2403.02850 (v1), https://arxiv.org/abs/2403.02850. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2403_02850.QAM16Analysis

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# 16-QAM Gray Constellation: 2D Gaussian Factorization and Amplitude-Bit Clipping

This module formalizes Appendix A (lines 382–384: 2D Fubini reduction to
`ProbabilityTheory.gaussianReal`, exact amplitude-bit slab clipping discrepancy, and quantitative
exponential tail bounds via `TauCeti.Probability.hasDerivAt_gaussianPDFReal`) of De Boni Rovella
et al. (`arXiv:2403.02850v1`) strictly inside `namespace Papers.«arxiv-2403.02850»`:

1. **2D Gaussian factorization (`complexGaussianPDF_eq_mul_gaussianPDFReal`,
   `integral_re_mem_complexGaussianPDF`, `integral_im_mem_complexGaussianPDF`)**: reduces
   complex AWGN slab integrals to `ProbabilityTheory.gaussianReal _ (varHalf σSq)`.
2. **Exact amplitude-bit clipping identity & strict inequality (`qam16_amp_clipping_diff_eq`,
   `qam16_amp_clipping_diff_pos`)**: $P^s_{L^b|C}(1|1) - P^s_{L^b|C}(0|0) = \mathbb{P}(Z \ge 3a) +
   \mathbb{P}(Z \ge 5a) > 0$ for $Z \sim \mathcal{N}(0, \sigma^2/2)$ and $s \in \{1, 3\}$.
3. **Mill's-ratio Gaussian tail bound (`gaussianReal_zero_Ici_le_exp`)** and exponential decay
   bounds for general and normalized 16-QAM (`qam16_amp_clipping_diff_le`,
   `qam16Normalized_amp_clipping_diff_le`, `qam16Normalized_bicmHardDecisionPMF_diff_le`).

## Main declarations

- `Papers.«arxiv-2403.02850».varHalf`,
  `Papers.«arxiv-2403.02850».complexGaussianPDF_eq_mul_gaussianPDFReal`
- `Papers.«arxiv-2403.02850».integral_re_mem_complexGaussianPDF`,
  `Papers.«arxiv-2403.02850».integral_im_mem_complexGaussianPDF`
- `Papers.«arxiv-2403.02850».qam16_amp_clipping_diff_eq`,
  `Papers.«arxiv-2403.02850».qam16_amp_clipping_diff_pos`
- `Papers.«arxiv-2403.02850».gaussianReal_zero_Ici_le_exp`,
  `Papers.«arxiv-2403.02850».qam16_amp_clipping_diff_le`,
  `Papers.«arxiv-2403.02850».qam16Normalized_amp_clipping_diff_le`,
  `Papers.«arxiv-2403.02850».qam16Normalized_bicmHardDecisionPMF_diff_le`

## Source correspondence

From `ICMLCN_v2.tex` (`arXiv:2403.02850v1`):
- Appendix A (`\label{app:proof_binary_channel_model}`), lines 382–384 for 16-QAM amplitude bits
  (0-based `Fin 4` indices $s \in \{1, 3\}$ corresponding to paper 1-based $s \in \{2, 4\}$).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Complex Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2403_02850

section QAM16Clipping

/-- Half of the complex noise variance $\sigma^2 / 2$ as the real component `ℝ≥0` variance. -/
noncomputable def varHalf (σSq : ℝ) : ℝ≥0 := Real.toNNReal (σSq / 2)

lemma coe_varHalf {σSq : ℝ} (hσ : 0 < σSq) : ((varHalf σSq : ℝ≥0) : ℝ) = σSq / 2 :=
  Real.coe_toNNReal (σSq / 2) (div_nonneg hσ.le zero_le_two)

lemma varHalf_ne_zero {σSq : ℝ} (hσ : 0 < σSq) : varHalf σSq ≠ 0 := by
  intro h
  have hval : ((varHalf σSq : ℝ≥0) : ℝ) = 0 := congrArg NNReal.toReal h
  rw [coe_varHalf hσ] at hval; linarith

/-- Exact 2D factorization of `complexGaussianPDF` into Mathlib's `gaussianPDFReal`. -/
theorem complexGaussianPDF_eq_mul_gaussianPDFReal {σSq : ℝ} (hσ : 0 < σSq) (x y : ℂ) :
    complexGaussianPDF σSq x y =
      gaussianPDFReal x.re (varHalf σSq) y.re * gaussianPDFReal x.im (varHalf σSq) y.im := by
  rw [complexGaussianPDF_of_pos hσ, gaussianPDFReal_def, gaussianPDFReal_def]
  have hv : 2 * ((varHalf σSq : ℝ≥0) : ℝ) = σSq := by rw [coe_varHalf hσ]; ring
  have hv_pi : 2 * Real.pi * ((varHalf σSq : ℝ≥0) : ℝ) = Real.pi * σSq := by
    rw [coe_varHalf hσ]; ring
  have hpi : √(Real.pi * σSq) * √(Real.pi * σSq) = Real.pi * σSq :=
    Real.mul_self_sqrt (by positivity)
  have hsq : ‖y - x‖ ^ 2 = (y.re - x.re) ^ 2 + (y.im - x.im) ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
  rw [hv, hv_pi, hsq]
  calc
    1 / (Real.pi * σSq) * Real.exp (-((y.re - x.re) ^ 2 + (y.im - x.im) ^ 2) / σSq)
      = (√(Real.pi * σSq))⁻¹ * (√(Real.pi * σSq))⁻¹ *
          (Real.exp (-(y.re - x.re) ^ 2 / σSq) * Real.exp (-(y.im - x.im) ^ 2 / σSq)) := by
        rw [← mul_inv, hpi, one_div, ← Real.exp_add]; congr 2; ring
    _ = (√(Real.pi * σSq))⁻¹ * Real.exp (-(y.re - x.re) ^ 2 / σSq) *
          ((√(Real.pi * σSq))⁻¹ * Real.exp (-(y.im - x.im) ^ 2 / σSq)) := by ring

theorem integral_re_mem_complexGaussianPDF {σSq : ℝ} (hσ : 0 < σSq) (x : ℂ) {A : Set ℝ}
    (hA : MeasurableSet A) :
    (∫ y in {y : ℂ | y.re ∈ A}, complexGaussianPDF σSq x y) =
      (gaussianReal x.re (varHalf σSq) A).toReal := by
  have he : Complex.measurableEquivRealProd.symm ⁻¹' {y : ℂ | y.re ∈ A} = A ×ˢ Set.univ := by
    ext ⟨r, t⟩; simp
  have hf : (fun y : ℂ ↦ complexGaussianPDF σSq x y) =
      fun y ↦ gaussianPDFReal x.re (varHalf σSq) y.re *
        gaussianPDFReal x.im (varHalf σSq) y.im :=
    funext (complexGaussianPDF_eq_mul_gaussianPDFReal hσ x)
  rw [hf, ← Complex.volume_preserving_equiv_real_prod.symm.setIntegral_preimage_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding _ {y : ℂ | y.re ∈ A},
    he, Measure.volume_eq_prod]
  simp only [Complex.measurableEquivRealProd_symm_apply]
  rw [setIntegral_prod_mul, setIntegral_univ,
    integral_gaussianPDFReal_eq_one _ (varHalf_ne_zero hσ), mul_one,
    gaussianReal_apply_eq_integral _ (varHalf_ne_zero hσ) A,
    ENNReal.toReal_ofReal (setIntegral_nonneg hA fun r _ ↦ gaussianPDFReal_nonneg _ _ _)]

theorem integral_im_mem_complexGaussianPDF {σSq : ℝ} (hσ : 0 < σSq) (x : ℂ) {B : Set ℝ}
    (hB : MeasurableSet B) :
    (∫ y in {y : ℂ | y.im ∈ B}, complexGaussianPDF σSq x y) =
      (gaussianReal x.im (varHalf σSq) B).toReal := by
  have he : Complex.measurableEquivRealProd.symm ⁻¹' {y : ℂ | y.im ∈ B} = Set.univ ×ˢ B := by
    ext ⟨r, t⟩; simp
  have hf : (fun y : ℂ ↦ complexGaussianPDF σSq x y) =
      fun y ↦ gaussianPDFReal x.re (varHalf σSq) y.re *
        gaussianPDFReal x.im (varHalf σSq) y.im :=
    funext (complexGaussianPDF_eq_mul_gaussianPDFReal hσ x)
  rw [hf, ← Complex.volume_preserving_equiv_real_prod.symm.setIntegral_preimage_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding _ {y : ℂ | y.im ∈ B},
    he, Measure.volume_eq_prod]
  simp only [Complex.measurableEquivRealProd_symm_apply]
  rw [setIntegral_prod_mul, setIntegral_univ,
    integral_gaussianPDFReal_eq_one _ (varHalf_ne_zero hσ), one_mul,
    gaussianReal_apply_eq_integral _ (varHalf_ne_zero hσ) B,
    ENNReal.toReal_ofReal (setIntegral_nonneg hB fun t _ ↦ gaussianPDFReal_nonneg _ _ _)]

private lemma gaussianReal_symm_Ioo {μ : ℝ} {v : ℝ≥0} {r : ℝ} :
    gaussianReal (-μ) v (Set.Ioo (-r) r) = gaussianReal μ v (Set.Ioo (-r) r) := by
  rw [← neg_neg μ, ← gaussianReal_map_neg, Measure.map_apply measurable_neg measurableSet_Ioo]
  congr 1; ext x; simp only [Set.mem_preimage, Set.mem_Ioo]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma gaussianReal_symm_outer {μ : ℝ} {v : ℝ≥0} {r : ℝ} :
    gaussianReal (-μ) v (Set.Iio (-r) ∪ Set.Ioi r) =
      gaussianReal μ v (Set.Iio (-r) ∪ Set.Ioi r) := by
  rw [← neg_neg μ, ← gaussianReal_map_neg,
    Measure.map_apply measurable_neg (measurableSet_Iio.union measurableSet_Ioi)]
  congr 1; ext x
  simp only [Set.mem_preimage, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr (by linarith)) (fun h2 ↦ Or.inl (by linarith)),
    fun h ↦ h.elim (fun h1 ↦ Or.inr (by linarith)) (fun h2 ↦ Or.inl (by linarith))⟩

private lemma qam16_amp_probs_eq {a : ℝ} (ha : 0 < a) {σSq : ℝ} (hσ : 0 < σSq)
    {s : Fin 4} (hs : s = 1 ∨ s = 3) :
    posHardDecisionProb (qam16Constellation a ha) σSq (qam16DecisionRegion a) s 0 0 =
        (gaussianReal a (varHalf σSq) (Set.Ioo (-2 * a) (2 * a))).toReal ∧
      posHardDecisionProb (qam16Constellation a ha) σSq (qam16DecisionRegion a) s 1 1 =
        (gaussianReal (3 * a) (varHalf σSq) (Set.Iio (-2 * a) ∪ Set.Ioi (2 * a))).toReal := by
  classical
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hcard : ∀ c, ((qam16Constellation a ha).subconstellation s c).card = 8 := fun c ↦ by
    rw [card_subconstellation]; norm_num
  have hreg0 : ∀ r : ℝ, (|r| < 2 * a ↔ r ∈ Set.Ioo (-2 * a) (2 * a)) := fun r ↦ by
    rw [Set.mem_Ioo, abs_lt]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hreg1 : ∀ r : ℝ, (2 * a < |r| ↔ r ∈ Set.Iio (-2 * a) ∪ Set.Ioi (2 * a)) := fun r ↦ by
    rw [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]
    constructor <;> rintro (h | h) <;>
      [exact Or.inr h; exact Or.inl (by linarith); exact Or.inr (by linarith); exact Or.inl h]
  have hsum_eq : ∀ (c b : ZMod 2) (val : ℝ),
      (∀ p ∈ (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦
          qam16Label a (qam16Point a p.1 p.2) s = c),
        ∫ y in qam16DecisionRegion a s b, complexGaussianPDF σSq (qam16Point a p.1 p.2) y = val) →
      posHardDecisionProb (qam16Constellation a ha) σSq (qam16DecisionRegion a) s c b = val := by
    intro c b val hval
    rw [posHardDecisionProb_def, hcard c, qam16_subconstellation_eq_image ha s c,
      Finset.sum_image (fun p _ q _ h ↦ qam16Point_injective ha h)]
    have hcnt : (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦
        qam16Label a (qam16Point a p.1 p.2) s = c).card = 8 := by
      rw [← hcard c, qam16_subconstellation_eq_image ha s c,
        Finset.card_image_of_injective _ (qam16Point_injective ha)]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, hcnt, nsmul_eq_mul]; ring
  rcases hs with rfl | rfl
  · constructor
    · refine hsum_eq 0 0 _ fun ⟨i, j⟩ hp ↦ ?_
      have hs0 : qam16DecisionRegion a 1 0 = {y : ℂ | y.re ∈ Set.Ioo (-2 * a) (2 * a)} := by
        rw [qam16DecisionRegion_one_zero]; ext y; exact hreg0 y.re
      rw [hs0, integral_re_mem_complexGaussianPDF hσ _ measurableSet_Ioo]
      have hl := (Finset.mem_filter.mp hp).2
      rw [(qam16Label_qam16Point ha i j).2.1] at hl
      have hi : pam4Coord a i = -a ∨ pam4Coord a i = a := by
        fin_cases i <;> simp at hl ⊢
      rcases hi with h | h
      · rw [qam16Point_re, h, show (-2 : ℝ) * a = -(2 * a) by ring]
        exact congrArg ENNReal.toReal (gaussianReal_symm_Ioo (μ := a) (r := 2 * a))
      · rw [qam16Point_re, h]
    · refine hsum_eq 1 1 _ fun ⟨i, j⟩ hp ↦ ?_
      have hs1 : qam16DecisionRegion a 1 1 =
          {y : ℂ | y.re ∈ Set.Iio (-2 * a) ∪ Set.Ioi (2 * a)} := by
        rw [qam16DecisionRegion_one_one]; ext y; exact hreg1 y.re
      rw [hs1, integral_re_mem_complexGaussianPDF hσ _ (measurableSet_Iio.union measurableSet_Ioi)]
      have hl := (Finset.mem_filter.mp hp).2
      rw [(qam16Label_qam16Point ha i j).2.1] at hl
      have hi : pam4Coord a i = -3 * a ∨ pam4Coord a i = 3 * a := by
        fin_cases i <;> simp at hl ⊢
      rcases hi with h | h
      · rw [qam16Point_re, h, show (-3 : ℝ) * a = -(3 * a) by ring,
          show (-2 : ℝ) * a = -(2 * a) by ring]
        exact congrArg ENNReal.toReal (gaussianReal_symm_outer (μ := 3 * a) (r := 2 * a))
      · rw [qam16Point_re, h]
  · constructor
    · refine hsum_eq 0 0 _ fun ⟨i, j⟩ hp ↦ ?_
      have hs0 : qam16DecisionRegion a 3 0 = {y : ℂ | y.im ∈ Set.Ioo (-2 * a) (2 * a)} := by
        rw [qam16DecisionRegion_three_zero]; ext y; exact hreg0 y.im
      rw [hs0, integral_im_mem_complexGaussianPDF hσ _ measurableSet_Ioo]
      have hl := (Finset.mem_filter.mp hp).2
      rw [(qam16Label_qam16Point ha i j).2.2.2] at hl
      have hj : pam4Coord a j = -a ∨ pam4Coord a j = a := by
        fin_cases j <;> simp at hl ⊢
      rcases hj with h | h
      · rw [qam16Point_im, h, show (-2 : ℝ) * a = -(2 * a) by ring]
        exact congrArg ENNReal.toReal (gaussianReal_symm_Ioo (μ := a) (r := 2 * a))
      · rw [qam16Point_im, h]
    · refine hsum_eq 1 1 _ fun ⟨i, j⟩ hp ↦ ?_
      have hs1 : qam16DecisionRegion a 3 1 =
          {y : ℂ | y.im ∈ Set.Iio (-2 * a) ∪ Set.Ioi (2 * a)} := by
        rw [qam16DecisionRegion_three_one]; ext y; exact hreg1 y.im
      rw [hs1, integral_im_mem_complexGaussianPDF hσ _ (measurableSet_Iio.union measurableSet_Ioi)]
      have hl := (Finset.mem_filter.mp hp).2
      rw [(qam16Label_qam16Point ha i j).2.2.2] at hl
      have hj : pam4Coord a j = -3 * a ∨ pam4Coord a j = 3 * a := by
        fin_cases j <;> simp at hl ⊢
      rcases hj with h | h
      · rw [qam16Point_im, h, show (-3 : ℝ) * a = -(3 * a) by ring,
          show (-2 : ℝ) * a = -(2 * a) by ring]
        exact congrArg ENNReal.toReal (gaussianReal_symm_outer (μ := 3 * a) (r := 2 * a))
      · rw [qam16Point_im, h]

/-- Exact amplitude-bit clipping discrepancy for 16-QAM ($s \in \{1, 3\}$):
$P^s_{L^b|C}(1|1) - P^s_{L^b|C}(0|0) = \mathbb{P}(Z \ge 3a) + \mathbb{P}(Z \ge 5a)$ for
$Z \sim \mathcal{N}(0, \sigma^2/2)$. -/
theorem qam16_amp_clipping_diff_eq {a : ℝ} (ha : 0 < a) {σSq : ℝ} (hσ : 0 < σSq)
    {s : Fin 4} (hs : s = 1 ∨ s = 3) :
    posHardDecisionProb (qam16Constellation a ha) σSq (qam16DecisionRegion a) s 1 1 -
        posHardDecisionProb (qam16Constellation a ha) σSq (qam16DecisionRegion a) s 0 0 =
      (gaussianReal 0 (varHalf σSq) (Set.Ici (3 * a))).toReal +
        (gaussianReal 0 (varHalf σSq) (Set.Ici (5 * a))).toReal := by
  have hp := qam16_amp_probs_eq ha hσ hs
  rw [hp.1, hp.2]
  let v := varHalf σSq
  have hv : v ≠ 0 := varHalf_ne_zero hσ
  have hsing : gaussianReal 0 v {5 * a} = 0 :=
    (nullSingletonClass_gaussianReal hv).measure_singleton (5 * a)
  have h3_outer : gaussianReal (3 * a) v (Set.Iio (-2 * a) ∪ Set.Ioi (2 * a)) =
      gaussianReal (3 * a) v (Set.Iio (-2 * a)) + gaussianReal (3 * a) v (Set.Ioi (2 * a)) :=
    measure_union (Set.disjoint_left.mpr fun x h1 h2 ↦ by linarith [h1.out, h2.out])
      measurableSet_Ioi
  have h_map1 : gaussianReal (3 * a) v (Set.Ioi (2 * a)) = gaussianReal a v (Set.Iio (2 * a)) := by
    have h : gaussianReal (3 * a) v = (gaussianReal a v).map (4 * a - ·) := by
      rw [gaussianReal_map_const_sub]; congr 1; ring
    rw [h, Measure.map_apply (by fun_prop) measurableSet_Ioi]
    congr 1; ext x; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
    exact ⟨fun hx ↦ by linarith, fun hx ↦ by linarith⟩
  have h_split : gaussianReal a v (Set.Iio (2 * a)) =
      gaussianReal a v (Set.Iic (-2 * a)) + gaussianReal a v (Set.Ioo (-2 * a) (2 * a)) := by
    have hu : Set.Iio (2 * a) = Set.Iic (-2 * a) ∪ Set.Ioo (-2 * a) (2 * a) := by
      ext x; simp only [Set.mem_Iio, Set.mem_union, Set.mem_Iic, Set.mem_Ioo]
      exact ⟨fun hx ↦ (le_or_gt x (-2 * a)).elim Or.inl fun h ↦ Or.inr ⟨h, hx⟩,
        fun h ↦ h.elim (fun h1 ↦ by linarith) (fun h2 ↦ h2.2)⟩
    rw [hu]
    exact measure_union (Set.disjoint_left.mpr fun x h1 h2 ↦ by linarith [h1.out, h2.1])
      measurableSet_Ioo
  have h_t1 : gaussianReal a v (Set.Iic (-2 * a)) = gaussianReal 0 v (Set.Ici (3 * a)) := by
    have h : gaussianReal a v = (gaussianReal 0 v).map (a - ·) := by
      rw [gaussianReal_map_const_sub]; congr 1; ring
    rw [h, Measure.map_apply (by fun_prop) measurableSet_Iic]
    congr 1; ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
    exact ⟨fun hx ↦ by linarith, fun hx ↦ by linarith⟩
  have h_t2 : gaussianReal (3 * a) v (Set.Iio (-2 * a)) = gaussianReal 0 v (Set.Ici (5 * a)) := by
    have h : gaussianReal (3 * a) v = (gaussianReal 0 v).map (3 * a - ·) := by
      rw [gaussianReal_map_const_sub]; congr 1; ring
    rw [h, Measure.map_apply (by fun_prop) measurableSet_Iio]
    have hpre : (fun x : ℝ ↦ 3 * a - x) ⁻¹' Set.Iio (-2 * a) = Set.Ioi (5 * a) := by
      ext x; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi]
      exact ⟨fun hx ↦ by linarith, fun hx ↦ by linarith⟩
    have hci : Set.Ici (5 * a) = {5 * a} ∪ Set.Ioi (5 * a) := by
      ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi]
      exact le_iff_eq_or_lt.trans (or_congr_left eq_comm)
    rw [hpre, hci, measure_union (Set.disjoint_singleton_left.mpr (lt_irrefl _)) measurableSet_Ioi,
      hsing, zero_add]
  rw [h3_outer, h_map1, h_split, h_t1, h_t2,
    ENNReal.toReal_add (measure_ne_top _ _)
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  ring

/-- Strict failure of conditional hard-decision symmetry for 16-QAM amplitude bits
$s \in \{1, 3\}$ at every SNR $\sigma^2 > 0$: $P^s_{L^b|C}(0|0) \le P^s_{L^b|C}(1|1)$ and
$P^s_{L^b|C}(0|0) \ne P^s_{L^b|C}(1|1)$. -/
theorem qam16_amp_clipping_diff_pos {a : ℝ} (ha : 0 < a) {σSq : ℝ} (hσ : 0 < σSq)
    {s : Fin 4} (hs : s = 1 ∨ s = 3) :
    posHardDecisionProb (qam16Constellation a ha) σSq (qam16DecisionRegion a) s 0 0 ≤
        posHardDecisionProb (qam16Constellation a ha) σSq (qam16DecisionRegion a) s 1 1 ∧
      posHardDecisionProb (qam16Constellation a ha) σSq (qam16DecisionRegion a) s 0 0 ≠
        posHardDecisionProb (qam16Constellation a ha) σSq (qam16DecisionRegion a) s 1 1 := by
  have heq := qam16_amp_clipping_diff_eq ha hσ hs
  have hpos : 0 < (gaussianReal 0 (varHalf σSq) (Set.Ici (3 * a))).toReal := by
    rw [gaussianReal_apply_eq_integral _ (varHalf_ne_zero hσ),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ici fun _ _ ↦
        gaussianPDFReal_nonneg _ _ _)]
    have hint : ∫ x in Set.Ici (3 * a), gaussianPDFReal 0 (varHalf σSq) x ≥
        ∫ x in Set.Ioo (3 * a) (4 * a), gaussianPDFReal 0 (varHalf σSq) x :=
      setIntegral_mono_set (integrable_gaussianPDFReal _ _).integrableOn
        (ae_of_all _ fun x ↦ gaussianPDFReal_nonneg _ _ _) (ae_of_all _ fun x hx ↦ hx.1.le)
    have hlow : ∫ x in Set.Ioo (3 * a) (4 * a), gaussianPDFReal 0 (varHalf σSq) x ≥
        a * gaussianPDFReal 0 (varHalf σSq) (4 * a) := by
      have hc : ∫ _ in Set.Ioo (3 * a) (4 * a), gaussianPDFReal 0 (varHalf σSq) (4 * a) =
          a * gaussianPDFReal 0 (varHalf σSq) (4 * a) := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]; ring
      rw [← hc]
      refine setIntegral_mono_on (integrableOn_const (by simp))
        (integrable_gaussianPDFReal _ _).integrableOn measurableSet_Ioo fun x hx ↦ ?_
      exact (TauCeti.Probability.antitoneOn_gaussianPDFReal 0 (varHalf σSq))
        (show (0 : ℝ) ≤ x by linarith [hx.1]) (show (0 : ℝ) ≤ 4 * a by linarith) hx.2.le
    have hpdf_pos : 0 < a * gaussianPDFReal 0 (varHalf σSq) (4 * a) :=
      mul_pos ha (gaussianPDFReal_pos _ _ _ (varHalf_ne_zero hσ))
    linarith
  have hsum : 0 < (gaussianReal 0 (varHalf σSq) (Set.Ici (3 * a))).toReal +
      (gaussianReal 0 (varHalf σSq) (Set.Ici (5 * a))).toReal := by
    linarith [ENNReal.toReal_nonneg (a := gaussianReal 0 (varHalf σSq) (Set.Ici (5 * a)))]
  exact ⟨by linarith, fun h ↦ by linarith⟩

/-- Mill's-ratio Gaussian tail upper bound via FTC-2 (`integral_Ioi_of_hasDerivAt_of_nonneg'`)
and `TauCeti.Probability.hasDerivAt_gaussianPDFReal`. -/
theorem gaussianReal_zero_Ici_le_exp {v : ℝ≥0} (hv : v ≠ 0) {t : ℝ} (ht : 0 < t) :
    (gaussianReal 0 v (Set.Ici t)).toReal ≤ ((v : ℝ) / t) * gaussianPDFReal 0 v t := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsing : gaussianReal 0 v {t} = 0 := (nullSingletonClass_gaussianReal hv).measure_singleton t
  have hci : gaussianReal 0 v (Set.Ici t) = gaussianReal 0 v (Set.Ioi t) := by
    have hs : Set.Ici t = {t} ∪ Set.Ioi t := by
      ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi]
      exact le_iff_eq_or_lt.trans (or_congr_left eq_comm)
    rw [hs, measure_union (Set.disjoint_singleton_left.mpr (lt_irrefl _)) measurableSet_Ioi,
      hsing, zero_add]
  rw [hci, gaussianReal_apply_eq_integral _ hv,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
      gaussianPDFReal_nonneg _ _ _)]
  let g : ℝ → ℝ := fun x ↦ -((v : ℝ) / t) * gaussianPDFReal 0 v x
  let g' : ℝ → ℝ := fun x ↦ (x / t) * gaussianPDFReal 0 v x
  have hderiv : ∀ x ∈ Set.Ici t, HasDerivAt g (g' x) x := fun x _ ↦ by
    have hd := (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 v x).const_mul (-((v : ℝ) / t))
    convert hd using 1; dsimp [g']; field_simp [hv_pos.ne', ht.ne']; ring
  have hg'_nonneg : ∀ x ∈ Set.Ioi t, 0 ≤ g' x := fun x hx ↦
    mul_nonneg (div_nonneg (ht.trans hx).le ht.le) (gaussianPDFReal_nonneg _ _ _)
  have htend : Tendsto g atTop (𝓝 0) := by
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-x ^ 2 / (2 * (v : ℝ)))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      have hmul : Tendsto (fun x : ℝ ↦ (-(2 * (v : ℝ))⁻¹) * x ^ 2) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_neg_iff_pos.mpr (by positivity)) hsq
      convert hmul using 1; ext x; ring
    have hpdf : Tendsto (gaussianPDFReal 0 v) atTop (𝓝 0) := by
      simpa [gaussianPDFReal_def, mul_zero] using hexp.const_mul (Real.sqrt (2 * Real.pi * v))⁻¹
    simpa [g, mul_zero] using hpdf.const_mul (-((v : ℝ) / t))
  have hint_g' := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hg'_nonneg htend
  have hint_pdf : ∫ x in Set.Ioi t, gaussianPDFReal 0 v x ≤ ∫ x in Set.Ioi t, g' x := by
    refine setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn
      (integrableOn_Ioi_deriv_of_nonneg' hderiv hg'_nonneg htend) measurableSet_Ioi fun x hx ↦ ?_
    have h1 : 1 ≤ x / t := (one_le_div ht).mpr hx.out.le
    simpa [g', one_mul] using mul_le_mul_of_nonneg_right h1 (gaussianPDFReal_nonneg 0 v x)
  have hcalc : ∫ x in Set.Ioi t, g' x = ((v : ℝ) / t) * gaussianPDFReal 0 v t := by
    rw [hint_g']; dsimp [g]; ring
  linarith

/-- Quantitative exponential tail bound for the 16-QAM amplitude-bit discrepancy for all $a > 0$
and $\sigma^2 > 0$. -/
theorem qam16_amp_clipping_diff_le {a : ℝ} (ha : 0 < a) {σSq : ℝ} (hσ : 0 < σSq)
    {s : Fin 4} (hs : s = 1 ∨ s = 3) :
    posHardDecisionProb (qam16Constellation a ha) σSq (qam16DecisionRegion a) s 1 1 -
        posHardDecisionProb (qam16Constellation a ha) σSq (qam16DecisionRegion a) s 0 0 ≤
      (σSq / (3 * a)) * (Real.sqrt (Real.pi * σSq))⁻¹ *
        Real.exp (-9 * a ^ 2 / σSq) := by
  rw [qam16_amp_clipping_diff_eq ha hσ hs]
  have hv : varHalf σSq ≠ 0 := varHalf_ne_zero hσ
  have h1 := gaussianReal_zero_Ici_le_exp hv (by linarith : 0 < 3 * a)
  have h2 := gaussianReal_zero_Ici_le_exp hv (by linarith : 0 < 5 * a)
  have hpdf_le : gaussianPDFReal 0 (varHalf σSq) (5 * a) ≤
      gaussianPDFReal 0 (varHalf σSq) (3 * a) :=
    (TauCeti.Probability.antitoneOn_gaussianPDFReal 0 (varHalf σSq))
      (show (0 : ℝ) ≤ 3 * a by linarith) (show (0 : ℝ) ≤ 5 * a by linarith) (by linarith)
  have hv_eq : ((varHalf σSq : ℝ≥0) : ℝ) = σSq / 2 := coe_varHalf hσ
  have hcoef : ((varHalf σSq : ℝ≥0) : ℝ) / (5 * a) ≤ ((varHalf σSq : ℝ≥0) : ℝ) / (3 * a) := by
    gcongr; linarith
  have hsum : ((varHalf σSq : ℝ≥0) : ℝ) / (3 * a) * gaussianPDFReal 0 (varHalf σSq) (3 * a) +
      ((varHalf σSq : ℝ≥0) : ℝ) / (5 * a) * gaussianPDFReal 0 (varHalf σSq) (5 * a) ≤
      2 * (((varHalf σSq : ℝ≥0) : ℝ) / (3 * a) * gaussianPDFReal 0 (varHalf σSq) (3 * a)) := by
    have hnn := gaussianPDFReal_nonneg 0 (varHalf σSq) (5 * a)
    nlinarith [div_nonneg (NNReal.coe_nonneg (varHalf σSq)) (by linarith : 0 ≤ 3 * a)]
  have hform : 2 * (((varHalf σSq : ℝ≥0) : ℝ) / (3 * a) *
      gaussianPDFReal 0 (varHalf σSq) (3 * a)) =
      (σSq / (3 * a)) * (Real.sqrt (Real.pi * σSq))⁻¹ * Real.exp (-9 * a ^ 2 / σSq) := by
    rw [gaussianPDFReal_def, hv_eq]; dsimp only
    have hv2 : 2 * (σSq / 2) = σSq := by ring
    have hv_pi : 2 * Real.pi * (σSq / 2) = Real.pi * σSq := by ring
    have hexp : -(3 * a - 0) ^ 2 / σSq = -9 * a ^ 2 / σSq := by ring
    rw [hv2, hv_pi, hexp]; ring
  linarith

/-- Normalized 16-QAM ($\mathrm{SNR} \ge 0\text{ dB}$, i.e. $\sigma^2 \le 1$, $a = 1/\sqrt{10}$)
tail bound showing exponential suppression in $1/\sigma^2$. -/
theorem qam16Normalized_amp_clipping_diff_le {σSq : ℝ} (hσ : 0 < σSq)
    {s : Fin 4} (hs : s = 1 ∨ s = 3) :
    posHardDecisionProb qam16NormalizedConstellation σSq (qam16DecisionRegion (1 / Real.sqrt 10))
        s 1 1 -
      posHardDecisionProb qam16NormalizedConstellation σSq (qam16DecisionRegion (1 / Real.sqrt 10))
        s 0 0 ≤
      ((σSq * Real.sqrt 10) / 3) * (Real.sqrt (Real.pi * σSq))⁻¹ *
        Real.exp (-9 / (10 * σSq)) := by
  have ha : (0 : ℝ) < 1 / Real.sqrt 10 := by positivity
  have h := qam16_amp_clipping_diff_le ha hσ hs
  have hsq : (1 / Real.sqrt 10) ^ 2 = (1 / 10 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hdiv : σSq / (3 * (1 / Real.sqrt 10)) = (σSq * Real.sqrt 10) / 3 := by
    field_simp
  have hexp : -9 * (1 / Real.sqrt 10) ^ 2 / σSq = -9 / (10 * σSq) := by
    rw [hsq]; ring
  change posHardDecisionProb (qam16Constellation (1 / Real.sqrt 10) ha) σSq
      (qam16DecisionRegion (1 / Real.sqrt 10)) s 1 1 -
    posHardDecisionProb (qam16Constellation (1 / Real.sqrt 10) ha) σSq
      (qam16DecisionRegion (1 / Real.sqrt 10)) s 0 0 ≤ _
  rwa [hdiv, hexp] at h

/-- Aggregate BICM hard-decision asymmetry bound for unit-energy normalized 16-QAM combining
sign-bit symmetry ($s \in \{0, 2\}$) with amplitude-bit clipping ($s \in \{1, 3\}$). -/
theorem qam16Normalized_bicmHardDecisionPMF_diff_le {σSq : ℝ} (hσ : 0 < σSq) :
    0 ≤ bicmHardDecisionPMF qam16NormalizedConstellation σSq
        (qam16DecisionRegion (1 / Real.sqrt 10)) 1 1 -
      bicmHardDecisionPMF qam16NormalizedConstellation σSq
        (qam16DecisionRegion (1 / Real.sqrt 10)) 0 0 ∧
    bicmHardDecisionPMF qam16NormalizedConstellation σSq
        (qam16DecisionRegion (1 / Real.sqrt 10)) 1 1 -
      bicmHardDecisionPMF qam16NormalizedConstellation σSq
        (qam16DecisionRegion (1 / Real.sqrt 10)) 0 0 ≤
      ((σSq * Real.sqrt 10) / 6) * (Real.sqrt (Real.pi * σSq))⁻¹ *
        Real.exp (-9 / (10 * σSq)) := by
  have ha : (0 : ℝ) < 1 / Real.sqrt 10 := by positivity
  let a := (1 : ℝ) / Real.sqrt 10
  have hnorm : qam16NormalizedConstellation = qam16Constellation a ha := rfl
  have hs0 : posHardDecisionProb (qam16Constellation a ha) σSq (qam16DecisionRegion a) 0 0 0 =
      posHardDecisionProb (qam16Constellation a ha) σSq (qam16DecisionRegion a) 0 1 1 :=
    qam16_posHardDecisionProb_symm_sign ha σSq (Or.inl rfl)
  have hs2 : posHardDecisionProb (qam16Constellation a ha) σSq (qam16DecisionRegion a) 2 0 0 =
      posHardDecisionProb (qam16Constellation a ha) σSq (qam16DecisionRegion a) 2 1 1 :=
    qam16_posHardDecisionProb_symm_sign ha σSq (Or.inr rfl)
  have hp1 := qam16_amp_clipping_diff_pos ha hσ (Or.inl rfl)
  have hp3 := qam16_amp_clipping_diff_pos ha hσ (Or.inr rfl)
  have hle1 := qam16_amp_clipping_diff_le ha hσ (Or.inl rfl)
  have hle3 := qam16_amp_clipping_diff_le ha hσ (Or.inr rfl)
  have hsq : a ^ 2 = (1 / 10 : ℝ) := by
    dsimp [a]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hdiv : σSq / (3 * a) = (σSq * Real.sqrt 10) / 3 := by dsimp [a]; field_simp
  have hexp : -9 * a ^ 2 / σSq = -9 / (10 * σSq) := by rw [hsq]; ring
  rw [hdiv, hexp] at hle1 hle3
  have hdiff : bicmHardDecisionPMF qam16NormalizedConstellation σSq (qam16DecisionRegion a) 1 1 -
      bicmHardDecisionPMF qam16NormalizedConstellation σSq (qam16DecisionRegion a) 0 0 =
      (1 / 4 : ℝ) * ((posHardDecisionProb (qam16Constellation a ha) σSq
          (qam16DecisionRegion a) 1 1 1 -
        posHardDecisionProb (qam16Constellation a ha) σSq (qam16DecisionRegion a) 1 0 0) +
        (posHardDecisionProb (qam16Constellation a ha) σSq (qam16DecisionRegion a) 3 1 1 -
        posHardDecisionProb (qam16Constellation a ha) σSq (qam16DecisionRegion a) 3 0 0)) := by
    simp only [bicmHardDecisionPMF_def, Fin.sum_univ_four, hnorm]
    change (1 / (4 : ℝ)) * _ - (1 / (4 : ℝ)) * _ = _
    rw [hs0, hs2]; ring
  rw [hdiff]
  constructor
  · linarith [hp1.1, hp3.1]
  · calc
      (1 / 4 : ℝ) * _ ≤ (1 / 4 : ℝ) *
          ((((σSq * Real.sqrt 10) / 3) * (Real.sqrt (Real.pi * σSq))⁻¹ *
            Real.exp (-9 / (10 * σSq))) +
          (((σSq * Real.sqrt 10) / 3) * (Real.sqrt (Real.pi * σSq))⁻¹ *
            Real.exp (-9 / (10 * σSq)))) := by gcongr
      _ = ((σSq * Real.sqrt 10) / 6) * (Real.sqrt (Real.pi * σSq))⁻¹ *
            Real.exp (-9 / (10 * σSq)) := by ring

end QAM16Clipping

end Papers.arxiv_2403_02850
