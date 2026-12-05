module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Marcel Tanoh Dje, Felix Ofori, and Benoît F. Sehba, "Boundedness of the Bergman projection on
some weighted mixed norm Lebesgue spaces of the upper-half space", arXiv:2401.02507 (v1),
https://arxiv.org/abs/2401.02507v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_02507/README.md. -/

public import Papers.arxiv_2401_02507.BergmanDensity

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.Determinant
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Holomorphicity and Reproducing Property of the Bergman Projection

Formalization of the Bergman reproducing proposition of Section 4.1 (`ll. 543–549`) of
Jean-Marcel Tanoh Dje, Felix Ofori, and Benoît F. Sehba, *Boundedness of the Bergman projection
on some weighted mixed norm Lebesgue spaces of the upper-half space* (`arXiv:2401.02507v1`,
`main.tex`).

## Main declarations

* `bergmanProj_differentiableOn`, `bergmanProj_eq_self_unweighted`, `bergmanProj_eq_self`,
  `bergmanProj_eq_self_all_k`:
  holomorphicity and reproducing property $P_\beta f = f$ on
  $A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.02507v1`):
* Section 4.1 (`ll. 543–549`): `\label{prop:boundednessP1rho}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_02507

noncomputable section

open Complex Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal NNReal

/-! ### Reproducing Property of $P_\beta$ (`prop:boundednessP1rho`) -/

section Reproducing

private lemma omegaWeight_max_zero (k y : ℝ) :
    omegaWeight (fun t : ℝ ↦ max t 0) (false, false) k y = 1 := by
  simp [omegaWeight_apply]

private lemma norm_bergmanKernel_le_of_uhp {β : ℝ} (hβ : -1 < β)
    {z₁ z₂ w : ℂ} (hz₁ : z₁ ∈ UpperHalfPlane.upperHalfPlaneSet)
    (hz₂ : z₂ ∈ UpperHalfPlane.upperHalfPlaneSet)
    (hw : w ∈ UpperHalfPlane.upperHalfPlaneSet) :
    ‖bergmanKernel β z₁ w‖ ≤
      (1 + ‖z₂ - z₁‖ / z₁.im) ^ (2 + β) * ‖bergmanKernel β z₂ w‖ := by
  have hz₁_im : 0 < z₁.im := hz₁
  have hz₂_im : 0 < z₂.im := hz₂
  have hw_im : 0 < w.im := hw
  have h1_im : z₁.im ≤ ‖z₁ - star w‖ := by
    have him : (z₁ - star w).im = z₁.im + w.im := by simp
    have habs := Complex.abs_im_le_norm (z₁ - star w)
    rw [him, abs_of_pos (by linarith)] at habs; linarith
  have h2_im : z₂.im ≤ ‖z₂ - star w‖ := by
    have him : (z₂ - star w).im = z₂.im + w.im := by simp
    have habs := Complex.abs_im_le_norm (z₂ - star w)
    rw [him, abs_of_pos (by linarith)] at habs; linarith
  have h1_ne : z₁ - star w ≠ 0 := fun h ↦ by rw [h, norm_zero] at h1_im; linarith
  have h2_ne : z₂ - star w ≠ 0 := fun h ↦ by rw [h, norm_zero] at h2_im; linarith
  have htri : ‖z₂ - star w‖ ≤ (1 + ‖z₂ - z₁‖ / z₁.im) * ‖z₁ - star w‖ := by
    calc ‖z₂ - star w‖ = ‖(z₂ - z₁) + (z₁ - star w)‖ := by ring_nf
      _ ≤ ‖z₂ - z₁‖ + ‖z₁ - star w‖ := norm_add_le _ _
      _ ≤ (‖z₂ - z₁‖ / z₁.im) * ‖z₁ - star w‖ + ‖z₁ - star w‖ := by
          gcongr; rw [div_mul_eq_mul_div, le_div_iff₀ hz₁_im]
          exact mul_le_mul_of_nonneg_left h1_im (norm_nonneg _)
      _ = (1 + ‖z₂ - z₁‖ / z₁.im) * ‖z₁ - star w‖ := by ring
  have hc_pos : 0 < 1 + ‖z₂ - z₁‖ / z₁.im := by positivity
  have hrpow : ‖z₁ - star w‖ ^ (-(2 + β)) ≤
      (1 + ‖z₂ - z₁‖ / z₁.im) ^ (2 + β) * ‖z₂ - star w‖ ^ (-(2 + β)) := by
    have hle := Real.rpow_le_rpow_of_nonpos (hz₂_im.trans_le h2_im) htri
      (by linarith : -(2 + β) ≤ 0)
    rw [Real.mul_rpow hc_pos.le (hz₁_im.trans_le h1_im).le, Real.rpow_neg hc_pos.le] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hc_pos.le (2 + β))
    rwa [← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hc_pos (2 + β)).ne',
      one_mul] at hmul
  have hker : ∀ {z : ℂ}, z - star w ≠ 0 →
      ‖bergmanKernel β z w‖ = ‖bergmanConst β‖ * ‖z - star w‖ ^ (-(2 + β)) := by
    intro z hz
    rw [bergmanKernel_def, norm_div, norm_cpow_ofReal_of_ne_zero hz,
      Real.rpow_neg (norm_nonneg _), div_eq_mul_inv]
  rw [hker h1_ne, hker h2_ne]
  calc ‖bergmanConst β‖ * ‖z₁ - star w‖ ^ (-(2 + β))
      ≤ ‖bergmanConst β‖ * ((1 + ‖z₂ - z₁‖ / z₁.im) ^ (2 + β) *
          ‖z₂ - star w‖ ^ (-(2 + β))) := mul_le_mul_of_nonneg_left hrpow (norm_nonneg _)
    _ = (1 + ‖z₂ - z₁‖ / z₁.im) ^ (2 + β) *
          (‖bergmanConst β‖ * ‖z₂ - star w‖ ^ (-(2 + β))) := by ring

private lemma integrableOn_bergmanKernel_mul_of_memMixedBergman {Φ : ℝ → ℝ}
    (hΦ : IsAdmissibleGrowth Φ) {α β p q : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (ε : Bool × Bool) (k : ℝ) (hparam : α + 1 < q * (β + 1))
    {f : ℂ → ℂ} (hf : MemMixedBergman (omegaWeight Φ ε k) α p q f)
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    IntegrableOn (fun w : ℂ ↦ ‖bergmanKernel β z w‖ * ‖f w‖ * w.im ^ β)
      UpperHalfPlane.upperHalfPlaneSet := by
  obtain ⟨_, _, hbd⟩ := isBergmanProjPosBounded_of_param_lt hΦ hα hβ hp hq ε k hparam
  obtain ⟨hae, _⟩ := hbd f hf.2
  have hne_zero : (volume.restrict UpperHalfPlane.upperHalfPlaneSet) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]
    exact (UpperHalfPlane.isOpen_upperHalfPlaneSet.measure_pos volume
      ⟨Complex.I, by simp⟩).ne'
  have : NeZero (volume.restrict UpperHalfPlane.upperHalfPlaneSet) := ⟨hne_zero⟩
  obtain ⟨z₀, hint₀, hz₀⟩ :=
    (hae.and (ae_restrict_mem UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet)).exists
  have hz₀_uhp : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet := hz₀
  let C : ℝ := (1 + ‖z₀ - z‖ / z.im) ^ (2 + β)
  have hm_w : AEStronglyMeasurable (fun w : ℂ ↦ ‖bergmanKernel β z w‖ * ‖f w‖ * w.im ^ β)
      (volume.restrict UpperHalfPlane.upperHalfPlaneSet) := by
    have hm_ker : Measurable (fun w : ℂ ↦ ‖bergmanKernel β z w‖ * w.im ^ β) :=
      ((measurable_const.div ((measurable_const.sub Complex.continuous_conj.measurable).pow_const
        _)).norm).mul (Complex.continuous_im.measurable.pow_const β)
    have hf_meas : AEStronglyMeasurable f (volume.restrict UpperHalfPlane.upperHalfPlaneSet) :=
      hf.1.continuousOn.aestronglyMeasurable
        UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet
    exact (hm_ker.aestronglyMeasurable.mul hf_meas.norm).congr
      (Filter.Eventually.of_forall fun w ↦ by simp only [Pi.mul_apply]; ring)
  refine (hint₀.const_mul C).mono' hm_w
    ((ae_restrict_iff' UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet).mpr
      (Filter.Eventually.of_forall fun w hw ↦ ?_))
  have hnn : 0 ≤ ‖bergmanKernel β z w‖ * ‖f w‖ * w.im ^ β :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (Real.rpow_nonneg (show 0 < w.im from hw).le β)
  rw [Real.norm_of_nonneg hnn]
  calc ‖bergmanKernel β z w‖ * ‖f w‖ * w.im ^ β
      ≤ (C * ‖bergmanKernel β z₀ w‖) * ‖f w‖ * w.im ^ β :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (norm_bergmanKernel_le_of_uhp hβ hz hz₀_uhp hw)
            (norm_nonneg _))
          (Real.rpow_nonneg (show 0 < w.im from hw).le β)
    _ = C * (‖bergmanKernel β z₀ w‖ * ‖f w‖ * w.im ^ β) := by ring

private lemma aesm_bergmanKernel_mul_f {β : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet) (z : ℂ) :
    AEStronglyMeasurable (fun w : ℂ ↦ bergmanKernel β z w * f w * ((w.im ^ β : ℝ) : ℂ))
      (volume.restrict UpperHalfPlane.upperHalfPlaneSet) := by
  have hm_ker : Measurable (fun w : ℂ ↦ bergmanKernel β z w * ((w.im ^ β : ℝ) : ℂ)) :=
    (measurable_const.div ((measurable_const.sub Complex.continuous_conj.measurable).pow_const
      _)).mul (Complex.continuous_ofReal.measurable.comp
        (Complex.continuous_im.measurable.pow_const β))
  have hf_meas : AEStronglyMeasurable f (volume.restrict UpperHalfPlane.upperHalfPlaneSet) :=
    hf.continuousOn.aestronglyMeasurable UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet
  exact (hm_ker.aestronglyMeasurable.mul hf_meas).congr
    (Filter.Eventually.of_forall fun w ↦ by simp only [Pi.mul_apply]; ring)

/-- Holomorphicity of $P_\beta f$ on $\mathbb{C}_+$ for
$f \in A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$ when $\alpha + 1 < q(\beta + 1)$. -/
theorem bergmanProj_differentiableOn {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α β p q : ℝ} (hα : -1 < α) (hβ : -1 < β) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (ε : Bool × Bool) (k : ℝ) (hparam : α + 1 < q * (β + 1))
    {f : ℂ → ℂ} (hf : MemMixedBergman (omegaWeight Φ ε k) α p q f) :
    DifferentiableOn ℂ (bergmanProj β f) UpperHalfPlane.upperHalfPlaneSet := by
  intro z₀ hz₀
  have hz₀_im : 0 < z₀.im := hz₀
  let μU : Measure ℂ := volume.restrict UpperHalfPlane.upperHalfPlaneSet
  have hint_dom := integrableOn_bergmanKernel_mul_of_memMixedBergman
    hΦ hα hβ hp hq ε k hparam hf hz₀
  let C_der : ℝ := (2 + β) * (2 : ℝ) ^ (3 + β) / z₀.im
  let bound : ℂ → ℝ := fun w ↦ C_der * (‖bergmanKernel β z₀ w‖ * ‖f w‖ * w.im ^ β)
  let F' : ℂ → ℂ → ℂ := fun z w ↦
    -((2 + β : ℝ) : ℂ) * bergmanConst β / ((z - star w) ^ ((3 + β : ℝ) : ℂ)) *
      f w * ((w.im ^ β : ℝ) : ℂ)
  have hs_nhds : Metric.ball z₀ (z₀.im / 2) ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ (by positivity)
  have hs_sub : Metric.ball z₀ (z₀.im / 2) ⊆ UpperHalfPlane.upperHalfPlaneSet := by
    intro z hz
    have hdist : ‖z - z₀‖ < z₀.im / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have him := (abs_le.mp ((Complex.abs_im_le_norm (z - z₀)).trans hdist.le)).1
    have hzim_eq : (z - z₀).im = z.im - z₀.im := Complex.sub_im z z₀
    change 0 < z.im; linarith
  have hF_meas : ∀ᶠ z in 𝓝 z₀,
      AEStronglyMeasurable (fun w ↦ bergmanKernel β z w * f w * ((w.im ^ β : ℝ) : ℂ)) μU :=
    Filter.eventually_of_mem hs_nhds fun z _ ↦ aesm_bergmanKernel_mul_f hf.1 z
  have hF'_meas : AEStronglyMeasurable (F' z₀) μU := by
    have hm_ker' : Measurable (fun w : ℂ ↦
        -((2 + β : ℝ) : ℂ) * bergmanConst β / ((z₀ - star w) ^ ((3 + β : ℝ) : ℂ)) *
          ((w.im ^ β : ℝ) : ℂ)) :=
      (measurable_const.div ((measurable_const.sub Complex.continuous_conj.measurable).pow_const
        _)).mul (Complex.continuous_ofReal.measurable.comp
          (Complex.continuous_im.measurable.pow_const β))
    exact (hm_ker'.aestronglyMeasurable.mul
      (hf.1.continuousOn.aestronglyMeasurable
        UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet)).congr
      (Filter.Eventually.of_forall fun w ↦ by dsimp [F']; ring)
  have h_bound : ∀ᵐ w ∂μU, ∀ z ∈ Metric.ball z₀ (z₀.im / 2), ‖F' z w‖ ≤ bound w := by
    refine (ae_restrict_iff' UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet).mpr
      (Filter.Eventually.of_forall fun w hw z hz ↦ ?_)
    have hw_im : 0 < w.im := hw
    have hdist : ‖z - z₀‖ < z₀.im / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hzim : z₀.im / 2 < z.im := by
      have him := (abs_lt.mp ((Complex.abs_im_le_norm (z - z₀)).trans_lt hdist)).1
      rw [Complex.sub_im] at him; linarith
    have hz_im_le : z₀.im / 2 ≤ ‖z - star w‖ := by
      have habs := Complex.abs_im_le_norm (z - star w)
      rw [Complex.sub_im, Complex.star_def, Complex.conj_im, sub_neg_eq_add,
        abs_of_pos (by linarith), ← Complex.star_def] at habs; linarith
    have hz0_im_le : z₀.im ≤ ‖z₀ - star w‖ := by
      have habs := Complex.abs_im_le_norm (z₀ - star w)
      rw [Complex.sub_im, Complex.star_def, Complex.conj_im, sub_neg_eq_add,
        abs_of_pos (by linarith), ← Complex.star_def] at habs; linarith
    have hcmp : ‖z₀ - star w‖ ≤ 2 * ‖z - star w‖ := by
      calc ‖z₀ - star w‖ = ‖(z₀ - z) + (z - star w)‖ := by ring_nf
        _ ≤ ‖z₀ - z‖ + ‖z - star w‖ := norm_add_le _ _
        _ ≤ z₀.im / 2 + ‖z - star w‖ := by rw [norm_sub_rev]; linarith
        _ ≤ 2 * ‖z - star w‖ := by linarith
    have hz_ne : z - star w ≠ 0 := fun h ↦ by rw [h, norm_zero] at hz_im_le; linarith
    have hz0_ne : z₀ - star w ≠ 0 := fun h ↦ by rw [h, norm_zero] at hz0_im_le; linarith
    have hr1 : ‖z - star w‖ ^ (-(3 + β)) ≤
        (2 : ℝ) ^ (3 + β) * ‖z₀ - star w‖ ^ (-(3 + β)) := by
      have hle := Real.rpow_le_rpow_of_nonpos (by linarith : 0 < ‖z₀ - star w‖) hcmp
        (by linarith : -(3 + β) ≤ 0)
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 0 ≤ ‖z - star w‖),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at hle
      have hm := mul_le_mul_of_nonneg_left hle
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (3 + β))
      rwa [← mul_assoc,
        mul_inv_cancel₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (3 + β)).ne',
        one_mul] at hm
    have hr2 : ‖z₀ - star w‖ ^ (-(3 + β)) ≤ z₀.im⁻¹ * ‖z₀ - star w‖ ^ (-(2 + β)) := by
      have heq : -(3 + β) = (-1) + -(2 + β) := by ring
      rw [heq, Real.rpow_add (by linarith : 0 < ‖z₀ - star w‖), Real.rpow_neg_one]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hz₀_im (by linarith))
        (Real.rpow_nonneg (by linarith : 0 ≤ ‖z₀ - star w‖) _)
    dsimp only [F', bound, C_der]
    rw [norm_mul, norm_mul, norm_div, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by linarith : 0 ≤ 2 + β), norm_cpow_ofReal_of_ne_zero hz_ne,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hw_im.le β),
      bergmanKernel_def, norm_div, norm_cpow_ofReal_of_ne_zero hz0_ne,
      div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
      ← Real.rpow_neg (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _)]
    calc ((2 + β) * ‖bergmanConst β‖ * ‖z - star w‖ ^ (-(3 + β))) * ‖f w‖ * w.im ^ β
        ≤ ((2 + β) * ‖bergmanConst β‖ * ((2 : ℝ) ^ (3 + β) *
            (z₀.im⁻¹ * ‖z₀ - star w‖ ^ (-(2 + β))))) * ‖f w‖ * w.im ^ β := by
          have h12 := hr1.trans (mul_le_mul_of_nonneg_left hr2
            (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (3 + β)))
          have hc1 : 0 ≤ (2 + β) * ‖bergmanConst β‖ :=
            mul_nonneg (by linarith) (norm_nonneg _)
          have hc2 : 0 ≤ ‖f w‖ * w.im ^ β :=
            mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hw_im.le β)
          calc ((2 + β) * ‖bergmanConst β‖ * ‖z - star w‖ ^ (-(3 + β))) * ‖f w‖ * w.im ^ β
              = ((2 + β) * ‖bergmanConst β‖) * ‖z - star w‖ ^ (-(3 + β)) *
                  (‖f w‖ * w.im ^ β) := by ring
            _ ≤ ((2 + β) * ‖bergmanConst β‖) *
                  ((2 : ℝ) ^ (3 + β) * (z₀.im⁻¹ * ‖z₀ - star w‖ ^ (-(2 + β)))) *
                  (‖f w‖ * w.im ^ β) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12 hc1) hc2
            _ = ((2 + β) * ‖bergmanConst β‖ * ((2 : ℝ) ^ (3 + β) *
                  (z₀.im⁻¹ * ‖z₀ - star w‖ ^ (-(2 + β))))) * ‖f w‖ * w.im ^ β := by ring
      _ = (2 + β) * (2 : ℝ) ^ (3 + β) * z₀.im⁻¹ *
            (‖bergmanConst β‖ * ‖z₀ - star w‖ ^ (-(2 + β)) * ‖f w‖ * w.im ^ β) := by ring
  have h_diff : ∀ᵐ w ∂μU, ∀ z ∈ Metric.ball z₀ (z₀.im / 2),
      HasDerivAt (fun z ↦ bergmanKernel β z w * f w * ((w.im ^ β : ℝ) : ℂ)) (F' z w) z := by
    refine (ae_restrict_iff' UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet).mpr
      (Filter.Eventually.of_forall fun w hw z hz ↦ ?_)
    have hw_im : 0 < w.im := hw
    have hdist : ‖z - z₀‖ < z₀.im / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hzim : z₀.im / 2 < z.im := by
      have him := (abs_lt.mp ((Complex.abs_im_le_norm (z - z₀)).trans_lt hdist)).1
      rw [Complex.sub_im] at him; linarith
    have hslit : z - star w ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; linarith))
    have hd1 : HasDerivAt (fun z ↦ (z - star w) ^ ((2 + β : ℝ) : ℂ))
        (((2 + β : ℝ) : ℂ) * (z - star w) ^ (((2 + β : ℝ) : ℂ) - 1)) z := by
      simpa using ((hasDerivAt_id z).sub_const (star w)).cpow_const hslit
    have hne_base : z - star w ≠ 0 := Complex.slitPlane_ne_zero hslit
    have hne_pow : (z - star w) ^ ((2 + β : ℝ) : ℂ) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl hne_base)
    have hd2 : HasDerivAt (fun z ↦ bergmanKernel β z w)
        (-((2 + β : ℝ) : ℂ) * bergmanConst β / ((z - star w) ^ ((3 + β : ℝ) : ℂ))) z := by
      simp only [bergmanKernel_def]
      refine ((hasDerivAt_const z (bergmanConst β)).div hd1 hne_pow).congr_deriv ?_
      have hexp : ((3 + β : ℝ) : ℂ) = ((2 + β : ℝ) : ℂ) + 1 := by push_cast; ring
      have hexp2 : ((2 + β : ℝ) : ℂ) - 1 + 1 = ((2 + β : ℝ) : ℂ) := by ring
      rw [hexp, Complex.cpow_add _ _ hne_base, Complex.cpow_one]
      have hpow_split : (z - star w) ^ ((2 + β : ℝ) : ℂ) =
          (z - star w) ^ (((2 + β : ℝ) : ℂ) - 1) * (z - star w) := by
        conv_rhs => arg 2; rw [← Complex.cpow_one (z - star w)]
        rw [← Complex.cpow_add _ _ hne_base, hexp2]
      rw [hpow_split]; field_simp [hne_base, hne_pow]; ring
    simpa [F'] using (hd2.mul_const (f w)).mul_const (((w.im ^ β : ℝ) : ℂ))
  have hint0 : Integrable (fun w ↦ bergmanKernel β z₀ w * f w * ((w.im ^ β : ℝ) : ℂ)) μU := by
    refine hint_dom.mono' (aesm_bergmanKernel_mul_f hf.1 z₀)
      ((ae_restrict_iff' UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet).mpr
        (Filter.Eventually.of_forall fun w hw ↦ ?_))
    rw [norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (show 0 < w.im from hw).le β)]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas hint0 hF'_meas
    h_bound (hint_dom.const_mul C_der) h_diff).2.differentiableAt.differentiableWithinAt

private lemma cayley_bergman_integrand_eq {β : ℝ} (h : ℂ → ℂ) {ζ : ℂ}
    (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    |(ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (2 * Complex.I / (1 - ζ) ^ 2)
        |>.restrictScalars ℝ).det| •
        (bergmanKernel β Complex.I (Complex.I * (1 + ζ) / (1 - ζ)) *
          h (Complex.I * (1 + ζ) / (1 - ζ)) *
          (((Complex.I * (1 + ζ) / (1 - ζ)).im ^ β : ℝ) : ℂ)) =
      (((β + 1) / Real.pi * (1 - ‖ζ‖ ^ 2) ^ β : ℝ) : ℂ) *
        (h (Complex.I * (1 + ζ) / (1 - ζ)) / (1 - ζ) ^ ((2 + β : ℝ) : ℂ)) := by
  have hnorm_lt : ‖ζ‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hζ
  have hζ_re : 0 < (1 - ζ).re := by
    have := (abs_lt.mp ((Complex.abs_re_le_norm ζ).trans_lt hnorm_lt)).2; simp; linarith
  have hζs_re : 0 < (1 - star ζ).re := by simpa using hζ_re
  have h1ζ_ne : 1 - ζ ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hζ_re; linarith
  have h1ζs_ne : 1 - star ζ ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hζs_re; linarith
  have hdet : |(ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (2 * Complex.I / (1 - ζ) ^ 2)
      |>.restrictScalars ℝ).det| = 4 / ‖1 - ζ‖ ^ 4 := by
    rw [ContinuousLinearMap.det_restrictScalars_smulRight_one, abs_of_nonneg (sq_nonneg _),
      norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, norm_pow, div_pow]
    ring
  have hsub_star : Complex.I - star (Complex.I * (1 + ζ) / (1 - ζ)) =
      (2 * Complex.I) * (1 - star ζ)⁻¹ := by
    have hs : star (Complex.I * (1 + ζ) / (1 - ζ)) =
        (-Complex.I) * (1 + star ζ) / (1 - star ζ) := by simp
    rw [hs]; field_simp [h1ζs_ne]; ring
  have him_ψ : (Complex.I * (1 + ζ) / (1 - ζ)).im = (1 - ‖ζ‖ ^ 2) / ‖1 - ζ‖ ^ 2 := by
    simp [Complex.div_im, Complex.sq_norm, Complex.normSq_apply]; ring
  have harg_2I : (2 * Complex.I).arg = Real.pi / 2 := by
    have h2 : ((2 : ℝ) : ℂ) * Complex.I = 2 * Complex.I := by norm_num
    rw [← h2, Complex.arg_real_mul Complex.I (by norm_num : (0 : ℝ) < 2), Complex.arg_I]
  have harg_s : |(1 - star ζ).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hζs_re)
  have hpow_den : (Complex.I - star (Complex.I * (1 + ζ) / (1 - ζ))) ^ ((2 + β : ℝ) : ℂ) =
      (2 * Complex.I) ^ ((2 + β : ℝ) : ℂ) * ((1 - star ζ) ^ ((2 + β : ℝ) : ℂ))⁻¹ := by
    rw [hsub_star, TauCeti.mul_cpow_of_arg_add_mem (by
      rw [harg_2I, Complex.arg_inv, ite_eq_right_iff.mpr (by
        intro _; obtain ⟨_, h2⟩ := abs_lt.mp harg_s; linarith [Real.pi_pos])]
      obtain ⟨h1, h2⟩ := abs_lt.mp harg_s
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)]
    congr 1; rw [Complex.inv_cpow_eq_ite, ite_eq_right_iff.mpr (by
      intro _; obtain ⟨_, h2⟩ := abs_lt.mp harg_s; linarith [Real.pi_pos])]
  have hnorm_sq_eq : ((‖1 - ζ‖ ^ 2 : ℝ) : ℂ) = (1 - ζ) * (1 - star ζ) := by
    apply Complex.ext <;> simp [Complex.sq_norm, Complex.normSq_apply]; ring
  have hpow_norm : ((‖1 - ζ‖ ^ (2 * β + 4) : ℝ) : ℂ) =
      (1 - ζ) ^ ((2 + β : ℝ) : ℂ) * (1 - star ζ) ^ ((2 + β : ℝ) : ℂ) := by
    have hreal_p : ‖1 - ζ‖ ^ (2 * β + 4) = (‖1 - ζ‖ ^ 2) ^ (2 + β) := by
      rw [← Real.rpow_natCast ‖1 - ζ‖ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
    rw [hreal_p, Complex.ofReal_cpow (sq_nonneg _), hnorm_sq_eq,
      TauCeti.mul_cpow_of_re_pos hζ_re hζs_re]
  have hreal_fac : ((Complex.I * (1 + ζ) / (1 - ζ)).im ^ β) * (4 / ‖1 - ζ‖ ^ 4) =
      4 * (1 - ‖ζ‖ ^ 2) ^ β / ‖1 - ζ‖ ^ (2 * β + 4) := by
    have h1ζ_nn : 0 ≤ 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
    rw [him_ψ, Real.div_rpow h1ζ_nn (sq_nonneg _),
      ← Real.rpow_natCast ‖1 - ζ‖ 2, ← Real.rpow_mul (norm_nonneg _), div_mul_div_comm]
    have h4 : ‖1 - ζ‖ ^ 4 = ‖1 - ζ‖ ^ (4 : ℝ) := by norm_cast
    rw [h4, ← Real.rpow_add (norm_pos_iff.mpr h1ζ_ne)]; congr 1; ring
  rw [hdet, real_smul, mul_comm ((4 / ‖1 - ζ‖ ^ 4 : ℝ) : ℂ), mul_assoc,
    bergmanKernel_def, bergmanConst_def, hpow_den, ← Complex.ofReal_mul, hreal_fac,
    Complex.ofReal_div (4 * (1 - ‖ζ‖ ^ 2) ^ β) (‖1 - ζ‖ ^ (2 * β + 4)), hpow_norm]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hne1 : (2 * Complex.I) ^ ((2 + β : ℝ) : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero two_ne_zero Complex.I_ne_zero))
  have hne2 : (1 - star ζ) ^ ((2 + β : ℝ) : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl h1ζs_ne)
  have hne3 : (1 - ζ) ^ ((2 + β : ℝ) : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl h1ζ_ne)
  field_simp [hne1, hne2, hne3, Real.pi_ne_zero]
  have hπ : (((β + 1) / (4 * Real.pi) : ℝ) : ℂ) * 4 =
      (((β + 1) / Real.pi : ℝ) : ℂ) := by push_cast; ring
  calc (((β + 1) / (4 * Real.pi) : ℝ) : ℂ) * h (Complex.I * (1 + ζ) / (1 - ζ)) *
        4 * (((1 - ‖ζ‖ ^ 2) ^ β : ℝ) : ℂ)
      = ((((β + 1) / (4 * Real.pi) : ℝ) : ℂ) * 4) *
          (h (Complex.I * (1 + ζ) / (1 - ζ)) * (((1 - ‖ζ‖ ^ 2) ^ β : ℝ) : ℂ)) := by ring
    _ = (((β + 1) / Real.pi : ℝ) : ℂ) *
          (h (Complex.I * (1 + ζ) / (1 - ζ)) * (((1 - ‖ζ‖ ^ 2) ^ β : ℝ) : ℂ)) := by rw [hπ]
    _ = h (Complex.I * (1 + ζ) / (1 - ζ)) * (((1 - ‖ζ‖ ^ 2) ^ β : ℝ) : ℂ) *
          (((β + 1) / Real.pi : ℝ) : ℂ) := by ring

/-- Reproducing formula $P_\beta g = g$ on the unweighted space $A^{p,q}_\alpha(\mathbb{C}_+)$
when $\alpha + 1 < q(\beta + 1)$ (`l. 548`). -/
theorem bergmanProj_eq_self_unweighted {α β p q : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hparam : α + 1 < q * (β + 1))
    {g : ℂ → ℂ} (hg : MemMixedBergman (fun _ ↦ 1) α p q g)
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    bergmanProj β g z = g z := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hI : ∀ {h : ℂ → ℂ}, MemMixedBergman (fun _ ↦ 1) α p q h →
      bergmanProj β h Complex.I = h Complex.I := by
    intro h hh
    let ψ : ℂ → ℂ := fun ζ ↦ Complex.I * (1 + ζ) / (1 - ζ)
    let F : ℂ → ℂ := fun ζ ↦
      (((β + 1) / Real.pi * (1 - ‖ζ‖ ^ 2) ^ β : ℝ) : ℂ) *
        (h (ψ ζ) / (1 - ζ) ^ ((2 + β : ℝ) : ℂ))
    have hbij := TauCeti.bijOn_I_mul_one_add_div_one_sub_ball
    let dψ : ℂ → ℂ →L[ℝ] ℂ := fun ζ ↦
      (ContinuousLinearMap.toSpanSingleton ℂ (2 * Complex.I / (1 - ζ) ^ 2)).restrictScalars ℝ
    have hdψ : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
        HasFDerivWithinAt (fun u ↦ Complex.I * (1 + u) / (1 - u)) (dψ ζ)
          (Metric.ball (0 : ℂ) 1) ζ :=
      fun ζ hζ ↦ ((TauCeti.hasDerivAt_I_mul_one_add_div_one_sub (w := ζ) (by
        rintro rfl; simp at hζ)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    have hdψ_eq : ∀ ζ : ℂ, dψ ζ =
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
          (2 * Complex.I / (1 - ζ) ^ 2)).restrictScalars ℝ :=
      fun ζ ↦ by ext x; simp [dψ]
    have h_img : bergmanProj β h Complex.I = ∫ ζ in Metric.ball (0 : ℂ) 1, F ζ := by
      rw [bergmanProj_def, ← hbij.image_eq,
        MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball
          hdψ hbij.injOn]
      refine setIntegral_congr_fun measurableSet_ball fun ζ hζ ↦ ?_
      rw [hdψ_eq]
      exact cayley_bergman_integrand_eq h hζ
    have hint_F : IntegrableOn F (Metric.ball (0 : ℂ) 1) := by
      have hh' : MemMixedBergman (omegaWeight (fun t ↦ max t 0) (false, false) 0) α p q h := by
        rw [show omegaWeight (fun t ↦ max t 0) (false, false) 0 = fun _ ↦ 1 from
          funext (omegaWeight_max_zero 0)]
        exact hh
      have hint_uhp : IntegrableOn
          (fun w : ℂ ↦ bergmanKernel β Complex.I w * h w * ((w.im ^ β : ℝ) : ℂ))
          UpperHalfPlane.upperHalfPlaneSet := by
        refine (integrableOn_bergmanKernel_mul_of_memMixedBergman isAdmissibleGrowth_max_zero
          hα hβ hp hq (false, false) 0 hparam hh' (z := Complex.I) (by simp)).mono'
          (aesm_bergmanKernel_mul_f hh.1 Complex.I)
          ((ae_restrict_iff' UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet).mpr
            (Filter.Eventually.of_forall fun w hw ↦ by
              rw [norm_mul, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (Real.rpow_nonneg (show 0 < w.im from hw).le β)]))
      rw [← hbij.image_eq,
        MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
          measurableSet_ball hdψ hbij.injOn] at hint_uhp
      refine hint_uhp.congr_fun (fun ζ hζ ↦ ?_) measurableSet_ball
      dsimp only
      rw [hdψ_eq]
      exact cayley_bergman_integrand_eq h hζ
    let H : ℂ → ℂ := fun ζ ↦ h (ψ ζ) / (1 - ζ) ^ ((2 + β : ℝ) : ℂ)
    have hH_holo : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) 1) := by
      refine (hh.1.comp (fun ζ hζ ↦
        (TauCeti.hasDerivAt_I_mul_one_add_div_one_sub (w := ζ) (by
          rintro rfl; simp at hζ)).differentiableAt.differentiableWithinAt)
        (fun ζ hζ ↦ hbij.1 hζ)).div (fun ζ hζ ↦ ?_) (fun ζ hζ ↦ ?_)
      · have hnorm_lt : ‖ζ‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hζ
        have hζ_re : 0 < (1 - ζ).re := by
          have := (abs_lt.mp ((Complex.abs_re_le_norm ζ).trans_lt hnorm_lt)).2; simp; linarith
        exact ((differentiableAt_const 1).sub differentiableAt_id).cpow_const
          (Complex.mem_slitPlane_iff.mpr (Or.inl hζ_re)) |>.differentiableWithinAt
      · have hnorm_lt : ‖ζ‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hζ
        have hζ_re : 0 < (1 - ζ).re := by
          have := (abs_lt.mp ((Complex.abs_re_le_norm ζ).trans_lt hnorm_lt)).2; simp; linarith
        exact Complex.cpow_ne_zero_iff.mpr (Or.inl fun h0 ↦ by
          rw [h0, Complex.zero_re] at hζ_re; linarith)
    have hR_eq : ∀ {R : ℝ}, 0 < R → R < 1 →
        (∫ ζ in Metric.closedBall (0 : ℂ) R, F ζ) =
          (((1 - (1 - R ^ 2) ^ (β + 1) : ℝ) : ℂ)) * h Complex.I := by
      intro R hR0 hR1
      have hF_cont : ContinuousOn F {ζ : ℂ | 0 ≤ ‖ζ - 0‖ ∧ ‖ζ - 0‖ ≤ R} := by
        have hsub_b : {ζ : ℂ | 0 ≤ ‖ζ - 0‖ ∧ ‖ζ - 0‖ ≤ R} ⊆ Metric.ball (0 : ℂ) 1 := by
          intro ζ hζ; change 0 ≤ ‖ζ - 0‖ ∧ ‖ζ - 0‖ ≤ R at hζ
          rw [sub_zero] at hζ
          exact Metric.mem_ball.mpr (by simpa [dist_zero_right] using hζ.2.trans_lt hR1)
        refine (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul
          ((continuousOn_const.fun_sub (continuous_norm.pow 2).continuousOn).rpow_const
            fun ζ hζ ↦ Or.inl (by
              change 0 ≤ ‖ζ - 0‖ ∧ ‖ζ - 0‖ ≤ R at hζ
              rw [sub_zero] at hζ
              dsimp only [Pi.pow_apply]
              have : ‖ζ‖ ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by
                rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hR0.le]; exact hζ.2)
              nlinarith)))).mul (hH_holo.continuousOn.mono hsub_b)
      have hset_eq : Metric.closedBall (0 : ℂ) R = {ζ : ℂ | 0 ≤ ‖ζ - 0‖ ∧ ‖ζ - 0‖ ≤ R} := by
        ext ζ; simp [Metric.mem_closedBall, dist_eq_norm]
      rw [hset_eq, TauCeti.integral_annulus_eq_integral_circleMap le_rfl hR0.le hF_cont]
      have hinner : ∀ r ∈ Set.Ioc (0 : ℝ) R,
          (∫ θ in -Real.pi..Real.pi, F (circleMap 0 r θ)) =
            (((2 * (β + 1) * (1 - r ^ 2) ^ β : ℝ) : ℂ)) * h Complex.I := by
        intro r ⟨hr0, hrR⟩
        have hcirc_norm : ∀ θ : ℝ, ‖circleMap 0 r θ‖ = r := fun θ ↦ by
          simp [circleMap, abs_of_pos hr0]
        have hF_circ : ∀ θ : ℝ, F (circleMap 0 r θ) =
            ((((β + 1) / Real.pi * (1 - r ^ 2) ^ β : ℝ) : ℂ)) * H (circleMap 0 r θ) := by
          intro θ; dsimp [F, H]; rw [hcirc_norm]
        simp_rw [hF_circ, intervalIntegral.integral_const_mul]
        have hper : Function.Periodic (fun θ : ℝ ↦ H (circleMap 0 r θ)) (2 * Real.pi) :=
          fun θ ↦ by simp [circleMap, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I]
        have hper_eq : (∫ θ in -Real.pi..Real.pi, H (circleMap 0 r θ)) =
            ∫ θ in (0 : ℝ)..2 * Real.pi, H (circleMap 0 r θ) := by
          have := hper.intervalIntegral_add_eq (-Real.pi) 0
          convert this using 2 <;> ring
        have havg := (DiffContOnCl.circleAverage (c := (0 : ℂ)) (R := r) (by
          rw [abs_of_pos hr0]
          exact hH_holo.diffContOnCl_ball (Metric.closedBall_subset_ball (hrR.trans_lt hR1))))
        rw [Real.circleAverage_def] at havg
        have hH0 : H 0 = h Complex.I := by simp [H, ψ]
        have hint_2pi : (∫ θ in (0 : ℝ)..2 * Real.pi, H (circleMap 0 r θ)) =
            ((2 * Real.pi : ℝ) : ℂ) * h Complex.I := by
          have hsmul : ((2 * Real.pi : ℝ) : ℂ) *
              ((2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi, H (circleMap 0 r θ)) =
              ∫ θ in (0 : ℝ)..2 * Real.pi, H (circleMap 0 r θ) := by
            rw [real_smul, ← mul_assoc, ← Complex.ofReal_mul,
              mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero),
              Complex.ofReal_one, one_mul]
          rw [← hsmul, havg, hH0]
        rw [hper_eq, hint_2pi, ← mul_assoc, ← Complex.ofReal_mul]
        congr 2; field_simp [Real.pi_ne_zero]
      rw [intervalIntegral.integral_of_le hR0.le,
        setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
          rw [hinner r hr, real_smul, ← mul_assoc, ← Complex.ofReal_mul],
        ← intervalIntegral.integral_of_le hR0.le, intervalIntegral.integral_mul_const]
      have hrad_c : (∫ r in (0 : ℝ)..R,
            ((r * (2 * (β + 1) * (1 - r ^ 2) ^ β) : ℝ) : ℂ)) =
          ((∫ r in (0 : ℝ)..R, r * (2 * (β + 1) * (1 - r ^ 2) ^ β) : ℝ) : ℂ) :=
        intervalIntegral.integral_ofReal
      have hrad_r : (∫ r in (0 : ℝ)..R, r * (2 * (β + 1) * (1 - r ^ 2) ^ β)) =
          1 - (1 - R ^ 2) ^ (β + 1) := by
        have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) R,
            HasDerivAt (fun t : ℝ ↦ -(1 - t ^ 2) ^ (β + 1))
              (r * (2 * (β + 1) * (1 - r ^ 2) ^ β)) r := by
          intro r hr
          rw [Set.uIcc_of_le hR0.le] at hr
          have hpos_r : 0 < 1 - r ^ 2 := by
            have : r ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by
              rw [abs_of_nonneg hr.1, abs_of_nonneg hR0.le]; exact hr.2)
            nlinarith
          have hd_in : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * r) r := by
            simpa using (hasDerivAt_const r (1 : ℝ)).fun_sub (hasDerivAt_pow 2 r)
          refine (hd_in.rpow_const (Or.inl hpos_r.ne')).neg.congr_deriv ?_
          have hexp : β + 1 - 1 = β := by ring
          rw [hexp]; ring
        have hint_c : ContinuousOn (fun r : ℝ ↦ r * (2 * (β + 1) * (1 - r ^ 2) ^ β))
            (Set.uIcc 0 R) := by
          rw [Set.uIcc_of_le hR0.le]
          exact continuous_id.continuousOn.mul (continuousOn_const.mul
            ((continuousOn_const.fun_sub (continuous_pow 2).continuousOn).rpow_const
              fun r hr ↦ Or.inl (by
                have : r ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by
                  rw [abs_of_nonneg hr.1, abs_of_nonneg hR0.le]; exact hr.2)
                nlinarith)))
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_c.intervalIntegrable]
        simp; ring
      rw [hrad_c, hrad_r]
    have hlim_rhs : Tendsto (fun R : ℝ ↦ (((1 - (1 - R ^ 2) ^ (β + 1) : ℝ) : ℂ)) * h Complex.I)
        (𝓝[<] (1 : ℝ)) (𝓝 (h Complex.I)) := by
      have hc1 : ContinuousAt (fun R : ℝ ↦ (1 - (1 - R ^ 2) ^ (β + 1) : ℝ)) 1 :=
        (continuous_const.sub ((continuous_const.sub (continuous_pow 2)).rpow_const
          fun _ ↦ Or.inr (by linarith))).continuousAt
      have ht1 := (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (hc1.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ))))).mul_const
        (h Complex.I)
      simpa [Real.zero_rpow (by linarith : β + 1 ≠ 0)] using ht1
    have hlim_lhs : Tendsto (fun R : ℝ ↦ ∫ ζ in Metric.closedBall (0 : ℂ) R, F ζ)
        (𝓝[<] (1 : ℝ)) (𝓝 (∫ ζ in Metric.ball (0 : ℂ) 1, F ζ)) := by
      simp_rw [← integral_indicator measurableSet_closedBall]
      rw [← integral_indicator measurableSet_ball]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun ζ : ℂ ↦ ‖(Metric.ball (0 : ℂ) 1).indicator F ζ‖)
        (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun R hR ↦
          ((hint_F.mono_set (Metric.closedBall_subset_ball hR.2)).integrable_indicator
            measurableSet_closedBall).1)
        (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun R hR ↦
          Filter.Eventually.of_forall fun ζ ↦ ?_)
        (hint_F.integrable_indicator measurableSet_ball).norm
        (Filter.Eventually.of_forall fun ζ ↦ ?_)
      · by_cases hζR : ζ ∈ Metric.closedBall (0 : ℂ) R
        · rw [Set.indicator_of_mem hζR,
            Set.indicator_of_mem (Metric.closedBall_subset_ball hR.2 hζR)]
        · rw [Set.indicator_of_notMem hζR, norm_zero]; exact norm_nonneg _
      · by_cases hζ1 : ζ ∈ Metric.ball (0 : ℂ) 1
        · have hnorm1 : ‖ζ‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hζ1
          rw [Set.indicator_of_mem hζ1]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsLT hnorm1] with R hR
          rw [Set.indicator_of_mem
            (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hR.1.le))]
        · rw [Set.indicator_of_notMem hζ1]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with R hR
          rw [Set.indicator_of_notMem fun hζR ↦ hζ1 (Metric.closedBall_subset_ball hR.2 hζR)]
    have hlim_eq : Tendsto (fun R : ℝ ↦ ∫ ζ in Metric.closedBall (0 : ℂ) R, F ζ)
        (𝓝[<] (1 : ℝ)) (𝓝 (h Complex.I)) :=
      hlim_rhs.congr'
        (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun R hR ↦ (hR_eq hR.1 hR.2).symm)
    rw [h_img]; exact tendsto_nhds_unique hlim_lhs hlim_eq
  have hy₀ : 0 < z.im := hz
  let x₀ : ℝ := z.re
  let y₀ : ℝ := z.im
  let g1 : ℂ → ℂ := fun w ↦ g ((x₀ : ℂ) + (y₀ : ℂ) * w)
  have hg1_holo : DifferentiableOn ℂ g1 UpperHalfPlane.upperHalfPlaneSet :=
    hg.1.comp (fun w _ ↦ ((differentiableAt_const (x₀ : ℂ)).add
      ((differentiableAt_const (y₀ : ℂ)).mul differentiableAt_id)).differentiableWithinAt)
      fun w hw ↦ by
        change 0 < ((x₀ : ℂ) + (y₀ : ℂ) * w).im
        simp only [Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.ofReal_im,
          zero_mul, add_zero, zero_add]
        exact mul_pos hy₀ (show 0 < w.im from hw)
  have hg1_norm : eMixedUhNorm (fun _ ↦ 1) α p q g1 < ∞ := by
    have ht := eMixedUhNorm_translate_real (fun _ ↦ 1) α p q x₀ g
    have hd := eMixedUhNorm_dilate_pos (fun _ ↦ 1) α hp0 hq0 hy₀ (fun w ↦ g (w + (x₀ : ℂ)))
    have heq : g1 = fun w ↦ g ((y₀ : ℂ) * w + (x₀ : ℂ)) := funext fun w ↦ by dsimp [g1]; ring_nf
    have hcomm : (fun w ↦ g (w + (x₀ : ℂ))) = (fun w ↦ g ((x₀ : ℂ) + w)) :=
      funext fun w ↦ by ring_nf
    rw [heq, hd, hcomm, ht]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (MeasureTheory.memProdLp_iff.mp hg.2).2
  have hg1 : MemMixedBergman (fun _ ↦ 1) α p q g1 :=
    memMixedBergman_of_eMixedUhNorm_lt_top hg1_holo hg1_norm
  let φ : ℂ → ℂ := fun w ↦ (x₀ : ℂ) + (y₀ : ℂ) * w
  have hφ_bij : Set.BijOn φ UpperHalfPlane.upperHalfPlaneSet UpperHalfPlane.upperHalfPlaneSet := by
    refine ⟨fun w hw ↦ ?_,
      fun w₁ _ w₂ _ h ↦ mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hy₀.ne')
        (add_left_cancel h), fun w hw ↦ ?_⟩
    · change 0 < (φ w).im
      dsimp [φ]
      simp only [Complex.ofReal_re, Complex.mul_im, Complex.ofReal_im,
        zero_mul, add_zero, zero_add]
      exact mul_pos hy₀ (show 0 < w.im from hw)
    · refine ⟨(w - (x₀ : ℂ)) / (y₀ : ℂ), ?_, ?_⟩
      · change 0 < ((w - (x₀ : ℂ)) / (y₀ : ℂ)).im
        rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
        exact div_pos (show 0 < w.im from hw) hy₀
      · dsimp [φ]
        rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hy₀.ne'), add_sub_cancel]
  have hproj_eq : bergmanProj β g z = bergmanProj β g1 Complex.I := by
    let dφ : ℂ → ℂ →L[ℝ] ℂ := fun _ ↦
      (ContinuousLinearMap.toSpanSingleton ℂ ((y₀ : ℂ) * 1)).restrictScalars ℝ
    have hdφ : ∀ w ∈ UpperHalfPlane.upperHalfPlaneSet,
        HasFDerivWithinAt φ (dφ w) UpperHalfPlane.upperHalfPlaneSet w := by
      intro w _
      have hd1 : HasDerivAt φ ((y₀ : ℂ) * 1) w := by
        simpa [φ] using (hasDerivAt_const w (x₀ : ℂ)).fun_add
          ((hasDerivAt_const w (y₀ : ℂ)).fun_mul (hasDerivAt_id w))
      exact (hd1.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    have hdφ_eq : ∀ w : ℂ, dφ w =
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) ((y₀ : ℂ) * 1)).restrictScalars ℝ :=
      fun _ ↦ by ext x; simp [dφ]
    conv_lhs =>
      rw [bergmanProj_def, ← hφ_bij.image_eq,
        MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
          UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet hdφ hφ_bij.injOn]
    rw [bergmanProj_def]
    refine setIntegral_congr_fun UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet fun w hw ↦ ?_
    have hw_im : 0 < w.im := hw
    have hdet : |(dφ w).det| = y₀ ^ 2 := by
      rw [hdφ_eq w, ContinuousLinearMap.det_restrictScalars_smulRight_one,
        abs_of_nonneg (sq_nonneg _), mul_one, Complex.norm_real, Real.norm_of_nonneg hy₀.le]
    have hsub_eq : z - star (φ w) = (y₀ : ℂ) * (Complex.I - star w) := by
      apply Complex.ext <;> simp [φ, x₀, y₀]; ring
    have him_eq : (φ w).im = y₀ * w.im := by simp [φ]
    have hpow1 : ((y₀ : ℂ) * (Complex.I - star w)) ^ ((2 + β : ℝ) : ℂ) =
        (((y₀ ^ (2 + β) : ℝ) : ℂ)) * (Complex.I - star w) ^ ((2 + β : ℝ) : ℂ) := by
      rw [TauCeti.ofReal_mul_cpow hy₀.le, Complex.ofReal_cpow hy₀.le]
    have hreal2 : (y₀ * w.im) ^ β * y₀ ^ 2 = y₀ ^ (2 + β) * w.im ^ β := by
      rw [Real.mul_rpow hy₀.le hw_im.le]
      have hy2 : y₀ ^ 2 = y₀ ^ (2 : ℝ) := by norm_cast
      rw [hy2, mul_right_comm, ← Real.rpow_add hy₀]; dsimp [y₀]; congr 2; ring
    have hy_ne : (((y₀ ^ (2 + β) : ℝ) : ℂ)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hy₀ _).ne'
    rw [hdet, real_smul, mul_comm ((y₀ ^ 2 : ℝ) : ℂ), mul_assoc, bergmanKernel_def,
      bergmanKernel_def, hsub_eq, hpow1, him_eq, ← Complex.ofReal_mul, hreal2, Complex.ofReal_mul]
    dsimp [g1, φ]; field_simp [hy_ne]
  have hg1_I : g1 Complex.I = g z := by dsimp [g1]; congr 1; exact Complex.re_add_im z
  rw [hproj_eq, hI hg1, hg1_I]

/-- **Reproducing property of $P_\beta$ on $A^{p,q}_{\omega^{-k},\alpha}(\mathbb{C}_+)$**
(`prop:boundednessP1rho`, `ll. 543–549`):
for $1 \le p, q < \infty$, $\alpha, \beta > -1$ with $\alpha + 1 < q(\beta + 1)$,
$\Phi \in \mathscr{L} \cup \mathscr{U}$, and $k > 0$, $P_\beta f = f$ on $\mathbb{C}_+$ for every
$f \in A^{p,q}_{\omega^{-k},\alpha}(\mathbb{C}_+)$. -/
theorem bergmanProj_eq_self {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α β p q : ℝ} (hα : -1 < α) (hβ : -1 < β) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (ε : Bool × Bool) {k : ℝ} (hk : 0 < k) (hparam : α + 1 < q * (β + 1))
    {f : ℂ → ℂ} (hf : MemMixedBergman (omegaWeight Φ ε (-k)) α p q f)
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    bergmanProj β f z = f z := by
  have hz_im : 0 < z.im := hz
  obtain ⟨C_P, hCP0, hP_bd⟩ := isBergmanProjBounded_of_pos hΦ.isGrowthFunction
    (isBergmanProjPosBounded_of_param_lt hΦ hα hβ hp hq ε (-k) hparam)
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_const_pointwise_bound_mixedBergman hΦ hp hq ε (-k)
  let C_z : ℝ := C₀ * (weightOmega Φ ε z.im ^ (-(-k) / q) * z.im ^ (-(1 + α) / q - 1 / p))
  have hCz0 : 0 ≤ C_z := by dsimp [C_z]; positivity
  have hCz : ∀ {h : ℂ → ℂ}, MemMixedBergman (omegaWeight Φ ε (-k)) α p q h →
      ‖h z‖ ≤ C_z * ENNReal.toReal (eMixedUhNorm (omegaWeight Φ ε (-k)) α p q h) := by
    intro h hh
    have h1 := hC₀ hh z.im z.re hz_im
    have hcoord_z : uhpCoord (z.im, z.re) = z := by simp [uhpCoord_def, Complex.re_add_im]
    rw [hcoord_z] at h1
    calc ‖h z‖
        ≤ C₀ * (eMixedUhNorm (omegaWeight Φ ε (-k)) α p q h).toReal *
            (weightOmega Φ ε z.im ^ (-(-k) / q) * z.im ^ (-(1 + α) / q - 1 / p)) := h1
      _ = C_z * ENNReal.toReal (eMixedUhNorm (omegaWeight Φ ε (-k)) α p q h) := by
          dsimp [C_z]; ring
  refine eq_of_forall_dist_le fun η hη ↦ ?_
  let η' : ℝ := η / (C_z * C_P + C_z + 1)
  have hη'0 : 0 < η' := by positivity
  obtain ⟨g, hg_unw, hg_w, hg_close⟩ :=
    dense_unweighted_mixedBergman hΦ hα hp hq ε hk hf hη'0
  have hdiff : MemMixedBergman (omegaWeight Φ ε (-k)) α p q (g - f) :=
    ⟨hg_w.1.sub hf.1, hg_w.2.sub hf.2⟩
  have hdiff_fin : eMixedUhNorm (omegaWeight Φ ε (-k)) α p q (g - f) < ∞ :=
    (MeasureTheory.memProdLp_iff.mp hdiff.2).2
  have hPdiff_mem : MemMixedBergman (omegaWeight Φ ε (-k)) α p q (bergmanProj β (g - f)) :=
    memMixedBergman_of_eMixedUhNorm_lt_top
      (bergmanProj_differentiableOn hΦ hα hβ hp hq ε (-k) hparam hdiff)
      ((hP_bd (g - f) hdiff.2).2.trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hdiff_fin))
  have hP_lin : bergmanProj β g z - bergmanProj β f z = bergmanProj β (g - f) z := by
    have hint_g := integrableOn_bergmanKernel_mul_of_memMixedBergman
      hΦ hα hβ hp hq ε (-k) hparam hg_w hz
    have hint_f := integrableOn_bergmanKernel_mul_of_memMixedBergman
      hΦ hα hβ hp hq ε (-k) hparam hf hz
    have hint_gc : IntegrableOn (fun w : ℂ ↦ bergmanKernel β z w * g w * ((w.im ^ β : ℝ) : ℂ))
        UpperHalfPlane.upperHalfPlaneSet :=
      hint_g.mono' (aesm_bergmanKernel_mul_f hg_w.1 z)
        ((ae_restrict_iff' UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet).mpr
          (Filter.Eventually.of_forall fun w hw ↦ by
            rw [norm_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (Real.rpow_nonneg (show 0 < w.im from hw).le β)]))
    have hint_fc : IntegrableOn (fun w : ℂ ↦ bergmanKernel β z w * f w * ((w.im ^ β : ℝ) : ℂ))
        UpperHalfPlane.upperHalfPlaneSet :=
      hint_f.mono' (aesm_bergmanKernel_mul_f hf.1 z)
        ((ae_restrict_iff' UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet).mpr
          (Filter.Eventually.of_forall fun w hw ↦ by
            rw [norm_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (Real.rpow_nonneg (show 0 < w.im from hw).le β)]))
    rw [bergmanProj_def, bergmanProj_def, bergmanProj_def, ← integral_sub hint_gc hint_fc]
    refine setIntegral_congr_fun UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet fun w _ ↦ ?_
    simp only [Pi.sub_apply]; ring
  have hPnorm_r :
      ENNReal.toReal (eMixedUhNorm (omegaWeight Φ ε (-k)) α p q (bergmanProj β (g - f))) ≤
      C_P * ENNReal.toReal (eMixedUhNorm (omegaWeight Φ ε (-k)) α p q (g - f)) := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hdiff_fin).ne (hP_bd (g - f) hdiff.2).2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCP0.le] at h1
  have hdiff_r : ENNReal.toReal (eMixedUhNorm (omegaWeight Φ ε (-k)) α p q (g - f)) ≤ η' :=
    hg_close.le
  rw [dist_eq_norm]
  calc ‖bergmanProj β f z - f z‖
      ≤ ‖bergmanProj β f z - bergmanProj β g z‖ + ‖bergmanProj β g z - f z‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖bergmanProj β (g - f) z‖ + ‖(g - f) z‖ := by
        rw [norm_sub_rev (bergmanProj β f z), hP_lin,
          bergmanProj_eq_self_unweighted hα hβ hp hq hparam hg_unw hz, Pi.sub_apply]
    _ ≤ C_z * ENNReal.toReal
          (eMixedUhNorm (omegaWeight Φ ε (-k)) α p q (bergmanProj β (g - f))) +
        C_z * ENNReal.toReal (eMixedUhNorm (omegaWeight Φ ε (-k)) α p q (g - f)) :=
        add_le_add (hCz hPdiff_mem) (hCz hdiff)
    _ ≤ C_z * (C_P * ENNReal.toReal (eMixedUhNorm (omegaWeight Φ ε (-k)) α p q (g - f))) +
        C_z * ENNReal.toReal (eMixedUhNorm (omegaWeight Φ ε (-k)) α p q (g - f)) :=
        add_le_add_left (mul_le_mul_of_nonneg_left hPnorm_r hCz0) _
    _ ≤ C_z * (C_P * η') + C_z * η' :=
        add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff_r hCP0.le) hCz0)
          (mul_le_mul_of_nonneg_left hdiff_r hCz0)
    _ ≤ (C_z * C_P + C_z + 1) * η' := by nlinarith
    _ = η := by dsimp [η']; field_simp [show C_z * C_P + C_z + 1 ≠ 0 by positivity]

/-- Reproducing property of $P_\beta$ on $A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$ for all
exponents $k \in \mathbb{R}$ when $\alpha + 1 < q(\beta + 1)$. -/
theorem bergmanProj_eq_self_all_k {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α β p q : ℝ} (hα : -1 < α) (hβ : -1 < β) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (ε : Bool × Bool) (k : ℝ) (hparam : α + 1 < q * (β + 1))
    {f : ℂ → ℂ} (hf : MemMixedBergman (omegaWeight Φ ε k) α p q f)
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    bergmanProj β f z = f z := by
  let k' : ℝ := |k| + 1
  have hk' : 0 < k' := by positivity
  have hle_wt : ∀ {y : ℝ}, 0 < y →
      ENNReal.ofReal (omegaWeight Φ ε (-k') y * y ^ α) ≤
        ENNReal.ofReal (omegaWeight Φ ε k y * y ^ α) := by
    intro y hy
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hy.le α))
    simp only [omegaWeight_apply]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_weightOmega Φ ε y)
      (by dsimp [k']; linarith [neg_abs_le k])
  have hf_neg : MemMixedBergman (omegaWeight Φ ε (-k')) α p q f := by
    refine memMixedBergman_of_eMixedUhNorm_lt_top hf.1 ?_
    calc eMixedUhNorm (omegaWeight Φ ε (-k')) α p q f
        ≤ eMixedUhNorm (omegaWeight Φ ε k) α p q f := by
          simp only [eMixedUhNorm_def, MeasureTheory.eProdLpNorm_def]
          refine eLpNorm_mono_measure _ (Measure.le_iff.mpr fun s hs ↦ ?_)
          rw [uhpVerticalMeasure_def, uhpVerticalMeasure_def,
            withDensity_apply _ hs, withDensity_apply _ hs]
          exact setLIntegral_mono_ae' hs
            ((ae_restrict_mem measurableSet_Ioi).mono fun _ hy _ ↦ hle_wt hy)
      _ < ∞ := (MeasureTheory.memProdLp_iff.mp hf.2).2
  exact bergmanProj_eq_self hΦ hα hβ hp hq ε hk' hparam hf_neg hz

end Reproducing

end
end Papers.arxiv_2401_02507
