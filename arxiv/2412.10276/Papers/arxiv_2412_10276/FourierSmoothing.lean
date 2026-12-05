module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Friedrich Götze,
   "Quantified Cramér-Wold Continuity Theorem for the Kantorovich Transport Distance",
   arXiv:2412.10276, https://arxiv.org/abs/2412.10276. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10276.BallSmoothing

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Plancherel Smoothing Estimate for Truncated Kantorovich Distance (Section 5)

Formalization of the Fourier-analytic smoothing bound in Section 5 of Bobkov and Götze,
*Quantified Cramér–Wold Continuity Theorem for the Kantorovich Transport Distance*
(`arXiv:2412.10276`):

- **Equation (5.3)** (`abs_integral_sub_ballSmoothedMeasure_le`): for probability measures
  $\mu, \nu$ with finite first moments, $\varepsilon > 0$, $r > 0$, and $u \in U_r$,
  $$\left|\int_{\mathbb{R}^d} u \, d\mu_\varepsilon -
    \int_{\mathbb{R}^d} u \, d\nu_\varepsilon\right|
    \le \frac{2 M}{(2\pi)^d}
    \int_{\mathbb{R}^d} |\widehat{u}(t)| \, \|t\| \, |\widehat{w}(\varepsilon t)| \, dt.$$
- **Truncated Kantorovich bound** (`truncatedWassersteinW1_ballSmoothedMeasure_le`):
  $$W^{(r)}(\mu_\varepsilon, \nu_\varepsilon) \le 2 M \left(\frac{r}{\varepsilon}\right)^{d/2}.$$

## Main declarations

- `Papers.arxiv_2412_10276.abs_integral_sub_ballSmoothedMeasure_le`
- `Papers.arxiv_2412_10276.truncatedWassersteinW1_ballSmoothedMeasure_le`

## Source correspondence

- `Cramer-Wold9-update.tex`:
  - Section 5, Equation (5.3) and the Cauchy–Schwarz / Plancherel estimate on
    $W^{(r)}(\mu_\varepsilon, \nu_\varepsilon)$.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped ENNReal NNReal RealInnerProductSpace FourierTransform Convolution SchwartzMap Topology

namespace Papers.arxiv_2412_10276

section FourierSmoothingBound

private lemma integrable_unitBallDensity_complex (d : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (unitBallDensity d x : ℂ)) volume := by
  refine Integrable.mono'
    (g := (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
      (fun _ ↦ (unitBallVolume d)⁻¹))
    ((integrableOn_const (hs := (measure_closedBall_lt_top (μ := volume)).ne)).integrable_indicator
      measurableSet_closedBall)
    (Complex.continuous_ofReal.measurable.comp (measurable_unitBallDensity d)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (unitBallDensity_nonneg d x)]
  by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 <;>
    simp [unitBallDensity_def, hx]

private lemma memLp_two_unitBallDensity_complex (d : ℕ) :
    MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ (unitBallDensity d x : ℂ)) 2 volume := by
  refine MemLp.mono' (g := fun x : EuclideanSpace ℝ (Fin d) ↦
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
        (fun _ ↦ (unitBallVolume d)⁻¹) x)
    (memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet (unitBallVolume d)⁻¹
      (Or.inr (measure_closedBall_lt_top (μ := volume)).ne))
    (Complex.continuous_ofReal.measurable.comp (measurable_unitBallDensity d)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (unitBallDensity_nonneg d x)]
  by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 <;>
    simp [unitBallDensity_def, hx]

private lemma integral_norm_sq_unnormFourier_unitBallDensity (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∫ t : EuclideanSpace ℝ (Fin d), ‖unnormFourier (unitBallDensity d) (ε • t)‖ ^ 2 =
      (2 * Real.pi) ^ d * (ε ^ d)⁻¹ * (unitBallVolume d)⁻¹ := by
  let wC : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (unitBallDensity d x : ℂ)
  have hwC_int := integrable_unitBallDensity_complex d
  have hwC_mem2 := memLp_two_unitBallDensity_complex d
  have hFw_mem2 := hwC_int.memLp_fourier_two hwC_mem2
  have hFw_planch : ∫ ξ : EuclideanSpace ℝ (Fin d), ‖𝓕 wC ξ‖ ^ 2 =
      ∫ x : EuclideanSpace ℝ (Fin d), ‖wC x‖ ^ 2 := by
    have hlhs := MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) hFw_mem2
    rw [hwC_int.eLpNorm_fourier_two_eq hwC_mem2,
      MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) hwC_mem2] at hlhs
    have hreal := congrArg ENNReal.toReal hlhs
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hreal
    have hpow := congrArg (fun x : ℝ ↦ x ^ (2 : ℝ)) hreal
    rw [← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
      ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
      ENNReal.toReal_ofNat, inv_mul_cancel₀ (by norm_num),
      Real.rpow_one, Real.rpow_one] at hpow
    simpa [wC, Real.rpow_two] using hpow.symm
  have hw_sq : ∫ x : EuclideanSpace ℝ (Fin d), ‖wC x‖ ^ 2 = (unitBallVolume d)⁻¹ := by
    rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖wC x‖ ^ 2) =
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
          (fun _ ↦ ((unitBallVolume d)⁻¹) ^ 2) by
        ext x; by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 <;>
          simp [wC, unitBallDensity_def, hx, Complex.norm_real,
            abs_of_nonneg (unitBallVolume_pos d).le],
      integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
      ← unitBallVolume_def, sq, ← mul_assoc, mul_inv_cancel₀ (unitBallVolume_pos d).ne', one_mul]
  let c : ℝ := -(2 * Real.pi)⁻¹ * ε
  have hc : c ≠ 0 :=
    mul_ne_zero (neg_ne_zero.2 (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))) hε.ne'
  rw [show (fun t : EuclideanSpace ℝ (Fin d) ↦ ‖unnormFourier (unitBallDensity d) (ε • t)‖ ^ 2) =
      fun t ↦ (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖𝓕 wC ξ‖ ^ 2) (c • t) by
      ext t; dsimp only [wC, c]; rw [unnormFourier_eq_fourier, smul_smul],
    Measure.integral_comp_smul volume (fun ξ ↦ ‖𝓕 wC ξ‖ ^ 2) c,
    finrank_euclideanSpace_fin, hFw_planch, hw_sq, smul_eq_mul]
  congr 1; dsimp only [c]
  rw [abs_inv, abs_pow, abs_mul, abs_neg,
    abs_of_pos (inv_pos.2 (mul_pos two_pos Real.pi_pos)), abs_of_pos hε]
  field_simp [hε.ne', Real.pi_ne_zero]; rw [div_pow, div_mul_cancel₀ _ (by positivity)]

private def ballSmoothedDensity {d : ℕ} (ε : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin d), ε⁻¹ ^ d * unitBallDensity d (ε⁻¹ • (x - z)) ∂μ

private lemma ballSmoothedDensity_nonneg {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ballSmoothedDensity ε μ x :=
  integral_nonneg fun z ↦ mul_nonneg (by positivity) (unitBallDensity_nonneg d _)

private lemma measurable_ballSmoothedDensity {d : ℕ} (ε : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    Measurable (ballSmoothedDensity ε μ) := by
  have hsub : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ε⁻¹ • (p.1 - p.2)) := by fun_prop
  exact (measurable_const.mul
    ((measurable_unitBallDensity d).comp hsub)).stronglyMeasurable.integral_prod_right.measurable

private lemma ballSmoothedMeasure_eq_withDensity {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ballSmoothedMeasure ε μ =
      volume.withDensity fun x ↦ ENNReal.ofReal (ballSmoothedDensity ε μ x) := by
  have hunif_map : (uniformBallMeasure d).map (ε • ·) =
      volume.withDensity fun y ↦ ENNReal.ofReal (ε⁻¹ ^ d * unitBallDensity d (ε⁻¹ • y)) := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply (by fun_prop) hs, uniformBallMeasure_def,
      withDensity_apply _ (hs.preimage (by fun_prop)), withDensity_apply _ hs,
      ← lintegral_indicator (hs.preimage (by fun_prop)), ← lintegral_indicator hs]
    change ∫⁻ y, ((ε • ·) ⁻¹' s).indicator (fun y ↦ ENNReal.ofReal (unitBallDensity d y)) y =
      ∫⁻ x, s.indicator (fun x ↦ ENNReal.ofReal (ε⁻¹ ^ d * unitBallDensity d (ε⁻¹ • x))) x
    let f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      fun x ↦ s.indicator (fun x ↦ ENNReal.ofReal (unitBallDensity d (ε⁻¹ • x))) x
    have hf_meas : Measurable f :=
      (((measurable_unitBallDensity d).comp (by fun_prop)).ennreal_ofReal).indicator hs
    have hcomp : (fun y : EuclideanSpace ℝ (Fin d) ↦
        ((ε • ·) ⁻¹' s).indicator (fun y ↦ ENNReal.ofReal (unitBallDensity d y)) y) =
        fun y ↦ f (ε • y) := by
      ext y; by_cases hy : ε • y ∈ s <;> simp [f, hy, inv_smul_smul₀ hε.ne']
    rw [hcomp, ← lintegral_map hf_meas (by fun_prop), Measure.map_addHaar_smul volume hε.ne',
      finrank_euclideanSpace_fin, lintegral_smul_measure, abs_inv, abs_pow, abs_of_pos hε,
      ← inv_pow, smul_eq_mul, ← lintegral_const_mul _ hf_meas]
    congr with x
    by_cases hx : x ∈ s
    · simp only [f, hx, Set.indicator_of_mem]
      exact (ENNReal.ofReal_mul (by positivity)).symm
    · simp [f, hx]
  refine Measure.ext fun s hs ↦ ?_
  rw [ballSmoothedMeasure_eq_map_add_smul, hunif_map, Measure.map_apply (by fun_prop) hs,
    withDensity_apply _ hs, Measure.prod_apply (hs.preimage (by fun_prop))]
  have hsec : ∀ z : EuclideanSpace ℝ (Fin d),
      (volume.withDensity fun y ↦ ENNReal.ofReal (ε⁻¹ ^ d * unitBallDensity d (ε⁻¹ • y)))
        (Prod.mk z ⁻¹' ((fun p ↦ p.1 + p.2) ⁻¹' s)) =
      ∫⁻ x in s, ENNReal.ofReal (ε⁻¹ ^ d * unitBallDensity d (ε⁻¹ • (x - z))) := by
    intro z
    have hpre : Prod.mk z ⁻¹' ((fun p ↦ p.1 + p.2) ⁻¹' s) = (fun x ↦ x - z) '' s := by
      ext y; simp [sub_eq_add_neg, add_comm]
    have hpre_meas : MeasurableSet ((fun x : EuclideanSpace ℝ (Fin d) ↦ x - z) '' s) :=
      hpre ▸ (hs.preimage (by fun_prop)).preimage measurable_prodMk_left
    rw [hpre, withDensity_apply _ hpre_meas, ← lintegral_indicator hpre_meas _,
      ← lintegral_add_right_eq_self _ (-z)]
    have hshift : (fun x : EuclideanSpace ℝ (Fin d) ↦
        ((fun x ↦ x - z) '' s).indicator
          (fun y ↦ ENNReal.ofReal (ε⁻¹ ^ d * unitBallDensity d (ε⁻¹ • y))) (x + -z)) =
        s.indicator (fun x ↦ ENNReal.ofReal (ε⁻¹ ^ d * unitBallDensity d (ε⁻¹ • (x - z)))) := by
      ext x; by_cases hx : x ∈ s
      · simp [hx, sub_eq_add_neg]
      · have hnot : x + -z ∉ (fun x ↦ x - z) '' s := by
          rintro ⟨w, hw, hweq⟩
          exact hx ((by simpa [sub_eq_add_neg] using congrArg (· + z) hweq : w = x) ▸ hw)
        simp [hx, hnot]
    rw [hshift, lintegral_indicator hs]
  simp_rw [hsec, ← lintegral_indicator hs]
  have hsub_prod : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ε⁻¹ • (p.2 - p.1)) := by fun_prop
  have hmeas_prod : AEMeasurable (Function.uncurry
      fun z x : EuclideanSpace ℝ (Fin d) ↦
        s.indicator (fun x ↦
          ENNReal.ofReal (ε⁻¹ ^ d * unitBallDensity d (ε⁻¹ • (x - z)))) x) (μ.prod volume) := by
    rw [show (Function.uncurry fun z x : EuclideanSpace ℝ (Fin d) ↦
        s.indicator (fun x ↦ ENNReal.ofReal (ε⁻¹ ^ d * unitBallDensity d (ε⁻¹ • (x - z)))) x) =
      (Set.univ ×ˢ s).indicator (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (ε⁻¹ ^ d * unitBallDensity d (ε⁻¹ • (p.2 - p.1)))) by
      ext p; by_cases hp : p.2 ∈ s <;> simp [Function.uncurry, hp]]
    exact ((Measurable.ennreal_ofReal
      (measurable_const.mul ((measurable_unitBallDensity d).comp hsub_prod))).indicator
        (MeasurableSet.univ.prod hs)).aemeasurable
  rw [lintegral_lintegral_swap hmeas_prod]
  congr with x
  by_cases hx : x ∈ s
  · simp only [hx, indicator_of_mem]
    have hsub_z : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ ε⁻¹ • (x - z)) := by fun_prop
    have hdom_z : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
        ε⁻¹ ^ d * unitBallDensity d (ε⁻¹ • (x - z))) μ := by
      refine Integrable.of_bound
        ((measurable_const.mul ((measurable_unitBallDensity d).comp hsub_z)).aestronglyMeasurable)
        (ε⁻¹ ^ d * (unitBallVolume d)⁻¹) (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (unitBallDensity_nonneg d _))]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      by_cases hz : ε⁻¹ • (x - z) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 <;>
        simp [unitBallDensity_def, hz, (unitBallVolume_pos d).le]
    rw [ballSmoothedDensity,
      ofReal_integral_eq_lintegral_ofReal hdom_z (ae_of_all _ fun z ↦
        mul_nonneg (by positivity) (unitBallDensity_nonneg d _))]
  · simp [hx]

private lemma integrable_ballSmoothedDensity {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    Integrable (ballSmoothedDensity ε μ) volume := by
  refine (lintegral_ofReal_ne_top_iff_integrable
    (measurable_ballSmoothedDensity ε μ).aestronglyMeasurable
    (ae_of_all _ (ballSmoothedDensity_nonneg hε μ))).1 ?_
  have h1 := congrArg (fun m : Measure (EuclideanSpace ℝ (Fin d)) ↦ m Set.univ)
    (ballSmoothedMeasure_eq_withDensity hε μ)
  rw [measure_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1
  rw [← h1]; exact ENNReal.one_ne_top

private lemma integral_mul_ballSmoothedDensity_eq {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ x, ‖f x‖ ≤ C) :
    ∫ x, f x * (ballSmoothedDensity ε μ x : ℂ) =
      ∫ x, f x ∂(ballSmoothedMeasure ε μ) := by
  obtain ⟨C, hC⟩ := hf_bdd
  have hp_int := integrable_ballSmoothedDensity hε μ
  have hint_f : Integrable f (ballSmoothedMeasure ε μ) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable C (ae_of_all _ hC)
  rw [ballSmoothedMeasure_eq_withDensity hε μ] at hint_f ⊢
  rw [integral_withDensity_eq_integral_toReal_smul
    (Measurable.ennreal_ofReal (measurable_ballSmoothedDensity ε μ))
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  congr with x
  rw [ENNReal.toReal_ofReal (ballSmoothedDensity_nonneg hε μ x), Complex.real_smul, mul_comm]

private lemma fourier_ballSmoothedDensity_neg {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦ (ballSmoothedDensity ε μ x : ℂ)) (-ξ) =
      MeasureTheory.charFun (ballSmoothedMeasure ε μ) ((2 * Real.pi) • ξ) := by
  rw [Real.fourier_eq]
  have hcongr : (fun x : EuclideanSpace ℝ (Fin d) ↦
      𝐞 (-inner ℝ x (-ξ)) • (ballSmoothedDensity ε μ x : ℂ)) =
      fun x ↦ Complex.exp (⟪(2 * Real.pi) • ξ, x⟫ * Complex.I) *
        (ballSmoothedDensity ε μ x : ℂ) := by
    ext x
    rw [Circle.smul_def, Real.fourierChar_apply]
    simp only [inner_neg_right, neg_neg, real_inner_smul_left, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    rw [real_inner_comm]; congr 2
  rw [hcongr, integral_mul_ballSmoothedDensity_eq hε μ (by fun_prop)
    ⟨1, fun x ↦ by
      rw [show (⟪(2 * Real.pi) • ξ, x⟫ : ℂ) * Complex.I = (⟪(2 * Real.pi) • ξ, x⟫ : ℝ) * Complex.I
        by simp, Complex.norm_exp_ofReal_mul_I]⟩, charFun_apply]
  congr with x; rw [real_inner_comm]

private lemma memLp_two_norm_unnormFourier_unitBallDensity (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    MemLp (fun t : EuclideanSpace ℝ (Fin d) ↦
      ‖unnormFourier (unitBallDensity d) (ε • t)‖) 2 volume := by
  let wC : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (unitBallDensity d x : ℂ)
  have hFw_mem2 : MemLp (𝓕 wC) 2 volume :=
    (integrable_unitBallDensity_complex d).memLp_fourier_two (memLp_two_unitBallDensity_complex d)
  let c : ℝ := -(2 * Real.pi)⁻¹ * ε
  have hc : c ≠ 0 :=
    mul_ne_zero (neg_ne_zero.2 (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))) hε.ne'
  rw [show (fun t : EuclideanSpace ℝ (Fin d) ↦
      ‖unnormFourier (unitBallDensity d) (ε • t)‖) = fun t ↦ ‖(𝓕 wC) (c • t)‖ by
      ext t; dsimp only [wC, c]; rw [unnormFourier_eq_fourier, smul_smul]]
  have hmap : MemLp (𝓕 wC) 2 (volume.map (c • ·)) := by
    rw [Measure.map_addHaar_smul volume hc]; exact hFw_mem2.smul_measure ENNReal.ofReal_ne_top
  exact ((memLp_map_measure_iff hmap.aestronglyMeasurable (by fun_prop)).1 hmap).norm

private noncomputable def smoothBumpRadius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private lemma smoothBumpRadius_pos (n : ℕ) : 0 < smoothBumpRadius n := by
  dsimp only [smoothBumpRadius]; positivity

private noncomputable def smoothBumpKernel (d n : ℕ) :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) where
  rIn := smoothBumpRadius n / 2
  rOut := smoothBumpRadius n
  rIn_pos := half_pos (smoothBumpRadius_pos n)
  rIn_lt_rOut := half_lt_self (smoothBumpRadius_pos n)

private noncomputable def smoothCompactLipApprox {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y, u (x - y) * (smoothBumpKernel d n).normed volume y

private lemma hasCompactSupport_of_isCompactLipBall {d : ℕ} {r : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsCompactLipBall r u) :
    HasCompactSupport u := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : _) r) fun x hx ↦ ?_
  rw [Function.mem_support] at hx; rw [mem_closedBall_zero_iff]
  by_contra hnot; exact hx (hu.2.2 x (not_le.1 hnot))

private lemma integrable_smoothCompactLipApprox_kernel {d : ℕ} {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsCompactLipBall r u) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ u (x - y) * (smoothBumpKernel d n).normed volume y) := by
  refine Integrable.mono' ((smoothBumpKernel d n).integrable_normed.const_mul r)
    ((hu.1.continuous.comp (continuous_const.sub continuous_id)).mul
      (smoothBumpKernel d n).continuous_normed).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((smoothBumpKernel d n).nonneg_normed y)]
  exact mul_le_mul_of_nonneg_right (IsCompactLipBall.abs_le_radius hr.le hu (x - y))
    ((smoothBumpKernel d n).nonneg_normed y)

private lemma contDiff_smoothCompactLipApprox {d : ℕ} {r : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsCompactLipBall r u) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothCompactLipApprox u n) := by
  have hu_int : Integrable u :=
    hu.1.continuous.integrable_of_hasCompactSupport (hasCompactSupport_of_isCompactLipBall hu)
  rw [show smoothCompactLipApprox u n =
      ((smoothBumpKernel d n).normed volume ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) by
      ext x; simp [smoothCompactLipApprox, convolution, mul_comm]]
  exact (smoothBumpKernel d n).hasCompactSupport_normed.contDiff_convolution_left
    (ContinuousLinearMap.mul ℝ ℝ) (smoothBumpKernel d n).contDiff_normed hu_int.locallyIntegrable

private lemma smoothCompactLipApprox_supp {d : ℕ} {r : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsCompactLipBall r u) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (hx : r + smoothBumpRadius n < ‖x‖) :
    smoothCompactLipApprox u n x = 0 := by
  refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only [Pi.zero_apply]
  by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (smoothBumpRadius n)
  · rw [mem_ball_zero_iff] at hy
    have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := norm_le_norm_sub_add x y
    rw [hu.2.2 (x - y) (by linarith), zero_mul]
  · have hφ0 : (smoothBumpKernel d n).normed volume y = 0 := by
      by_contra hne
      have hmem : y ∈ Function.support ((smoothBumpKernel d n).normed volume) := hne
      rw [(smoothBumpKernel d n).support_normed_eq] at hmem; exact hy hmem
    rw [hφ0, mul_zero]

private noncomputable def smoothCompactLipSchwartz {d : ℕ} {r : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsCompactLipBall r u) (n : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  HasCompactSupport.toSchwartzMap
    (HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : _) (r + smoothBumpRadius n)) fun x hx ↦ by
        rw [Function.mem_support] at hx; rw [mem_closedBall_zero_iff]
        by_contra hnot; simp [smoothCompactLipApprox_supp hu n x (not_le.1 hnot)] at hx)
    (Complex.ofRealCLM.contDiff.comp (contDiff_smoothCompactLipApprox hu n))

private lemma abs_smoothCompactLipApprox_le {d : ℕ} {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsCompactLipBall r u) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    |smoothCompactLipApprox u n x| ≤ r := by
  refine abs_integral_le_integral_abs.trans ((integral_mono
    (integrable_smoothCompactLipApprox_kernel hr hu n x).abs
    ((smoothBumpKernel d n).integrable_normed.const_mul r) fun y ↦ ?_).trans_eq
    (by rw [integral_const_mul, (smoothBumpKernel d n).integral_normed, mul_one]))
  rw [abs_mul, abs_of_nonneg ((smoothBumpKernel d n).nonneg_normed y)]
  exact mul_le_mul_of_nonneg_right (IsCompactLipBall.abs_le_radius hr.le hu (x - y))
    ((smoothBumpKernel d n).nonneg_normed y)

private lemma lipschitz_smoothCompactLipApprox {d : ℕ} {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsCompactLipBall r u) (n : ℕ) :
    LipschitzWith 1 (smoothCompactLipApprox u n) := by
  refine LipschitzWith.of_dist_le_mul fun x x' ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  have hdiff : smoothCompactLipApprox u n x - smoothCompactLipApprox u n x' =
      ∫ y, (u (x - y) - u (x' - y)) * (smoothBumpKernel d n).normed volume y := by
    dsimp only [smoothCompactLipApprox]
    rw [← integral_sub (integrable_smoothCompactLipApprox_kernel hr hu n x)
      (integrable_smoothCompactLipApprox_kernel hr hu n x')]
    congr with y; ring
  have hdiff_int : Integrable
      (fun y ↦ |(u (x - y) - u (x' - y)) * (smoothBumpKernel d n).normed volume y|) :=
    (((integrable_smoothCompactLipApprox_kernel hr hu n x).sub
      (integrable_smoothCompactLipApprox_kernel hr hu n x')).abs).congr
      (ae_of_all _ fun y ↦ by dsimp only [Pi.sub_apply]; exact congrArg abs (sub_mul _ _ _).symm)
  rw [hdiff]
  refine abs_integral_le_integral_abs.trans ((integral_mono hdiff_int
    ((smoothBumpKernel d n).integrable_normed.const_mul ‖x - x'‖) fun y ↦ ?_).trans_eq
    (by rw [integral_const_mul, (smoothBumpKernel d n).integral_normed, mul_one]))
  rw [abs_mul, abs_of_nonneg ((smoothBumpKernel d n).nonneg_normed y)]
  refine mul_le_mul_of_nonneg_right ?_ ((smoothBumpKernel d n).nonneg_normed y)
  simpa [Real.dist_eq, dist_eq_norm, sub_sub_sub_cancel_right] using
    hu.1.dist_le_mul (x - y) (x' - y)

private lemma abs_smoothCompactLipApprox_sub_le {d : ℕ} {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsCompactLipBall r u) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    |smoothCompactLipApprox u n x - u x| ≤ smoothBumpRadius n := by
  have hdiff : smoothCompactLipApprox u n x - u x =
      ∫ y, (u (x - y) - u x) * (smoothBumpKernel d n).normed volume y := by
    calc smoothCompactLipApprox u n x - u x
        = (∫ y, u (x - y) * (smoothBumpKernel d n).normed volume y) -
            ∫ y, u x * (smoothBumpKernel d n).normed volume y := by
          rw [integral_const_mul, (smoothBumpKernel d n).integral_normed, mul_one]; rfl
      _ = ∫ y, (u (x - y) * (smoothBumpKernel d n).normed volume y -
            u x * (smoothBumpKernel d n).normed volume y) :=
          (integral_sub (integrable_smoothCompactLipApprox_kernel hr hu n x)
            ((smoothBumpKernel d n).integrable_normed.const_mul (u x))).symm
      _ = ∫ y, (u (x - y) - u x) * (smoothBumpKernel d n).normed volume y := by congr with y; ring
  have hdiff_int : Integrable
      (fun y ↦ |(u (x - y) - u x) * (smoothBumpKernel d n).normed volume y|) :=
    (((integrable_smoothCompactLipApprox_kernel hr hu n x).sub
      ((smoothBumpKernel d n).integrable_normed.const_mul (u x))).abs).congr
      (ae_of_all _ fun y ↦ by dsimp only [Pi.sub_apply]; exact congrArg abs (sub_mul _ _ _).symm)
  rw [hdiff]
  refine abs_integral_le_integral_abs.trans ((integral_mono hdiff_int
    ((smoothBumpKernel d n).integrable_normed.const_mul (smoothBumpRadius n)) fun y ↦ ?_).trans_eq
    (by rw [integral_const_mul, (smoothBumpKernel d n).integral_normed, mul_one]))
  rw [abs_mul, abs_of_nonneg ((smoothBumpKernel d n).nonneg_normed y)]
  by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (smoothBumpRadius n)
  · rw [mem_ball_zero_iff] at hy
    have hlip := hu.1.dist_le_mul (x - y) x
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, sub_sub_cancel_left, norm_neg] at hlip
    exact mul_le_mul_of_nonneg_right (hlip.trans hy.le) ((smoothBumpKernel d n).nonneg_normed y)
  · have hφ0 : (smoothBumpKernel d n).normed volume y = 0 := by
      by_contra hne
      have hmem : y ∈ Function.support ((smoothBumpKernel d n).normed volume) := hne
      rw [(smoothBumpKernel d n).support_normed_eq] at hmem; exact hy hmem
    simp [hφ0]

private lemma unnormFourier_smoothCompactLipApprox {d : ℕ} {r : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsCompactLipBall r u) (n : ℕ)
    (t : EuclideanSpace ℝ (Fin d)) :
    unnormFourier (smoothCompactLipApprox u n) t =
      unnormFourier u t * unnormFourier ((smoothBumpKernel d n).normed volume) t :=
  unnormFourier_convol hu.1.continuous (hasCompactSupport_of_isCompactLipBall hu)
    (smoothBumpKernel d n).continuous_normed (smoothBumpKernel d n).hasCompactSupport_normed t

private lemma norm_unnormFourier_smoothCompactLipApprox_le {d : ℕ} {r : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsCompactLipBall r u) (n : ℕ)
    (t : EuclideanSpace ℝ (Fin d)) :
    ‖unnormFourier (smoothCompactLipApprox u n) t‖ ≤ ‖unnormFourier u t‖ := by
  rw [unnormFourier_smoothCompactLipApprox hu n t, norm_mul]
  have hφ_le : ‖unnormFourier ((smoothBumpKernel d n).normed volume) t‖ ≤ 1 := by
    calc ‖unnormFourier ((smoothBumpKernel d n).normed volume) t‖
        ≤ ∫ y, |(smoothBumpKernel d n).normed volume y| := norm_unnormFourier_le_integral_norm _ t
      _ = ∫ y, (smoothBumpKernel d n).normed volume y :=
          integral_congr_ae (ae_of_all _ fun y ↦
            abs_of_nonneg ((smoothBumpKernel d n).nonneg_normed y))
      _ = 1 := (smoothBumpKernel d n).integral_normed
  exact mul_le_of_le_one_right (norm_nonneg _) hφ_le

private lemma norm_exp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
      Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul (θ / 2); rw [mul_div_cancel₀ _ two_ne_zero, Real.cos_sq'] at this
      linarith
    have hsin2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have := Real.sin_two_mul (θ / 2); rwa [mul_div_cancel₀ _ two_ne_zero] at this
    have hpyth := Real.sin_sq_add_cos_sq (θ / 2)
    have htrig : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ =
        (2 * Real.sin (θ / 2)) ^ 2 := by
      rw [hcos, hsin2]; nlinarith [sq_nonneg (Real.sin (θ / 2)), sq_nonneg (Real.cos (θ / 2))]
    rw [htrig]
    have hsin : |Real.sin (θ / 2)| ≤ |θ| / 2 := by
      have h0 : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
      rwa [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h0
    exact sq_le_sq.mpr (by rw [abs_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
  nlinarith [norm_nonneg (Complex.exp ((θ : ℂ) * Complex.I) - 1), abs_nonneg θ]

private lemma tendsto_unnormFourier_smoothBumpKernel (d : ℕ) (t : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n ↦ unnormFourier ((smoothBumpKernel d n).normed volume) t) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hcont_exp : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (⟪t, y⟫ * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul continuous_const)
  have hbound : ∀ n, ‖unnormFourier ((smoothBumpKernel d n).normed volume) t - 1‖ ≤
      ‖t‖ * smoothBumpRadius n := by
    intro n
    have hcont_φ : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
        ((smoothBumpKernel d n).normed volume y : ℂ)) :=
      Complex.continuous_ofReal.comp (smoothBumpKernel d n).continuous_normed
    have h1 : (1 : ℂ) = ∫ y, ((smoothBumpKernel d n).normed volume y : ℂ) := by
      rw [← Complex.ofReal_one, ← (smoothBumpKernel d n).integral_normed (μ := volume)]
      exact (integral_ofReal).symm
    have hdiff : unnormFourier ((smoothBumpKernel d n).normed volume) t - 1 =
        ∫ y, (Complex.exp (⟪t, y⟫ * Complex.I) - 1) *
          ((smoothBumpKernel d n).normed volume y : ℂ) := by
      conv_lhs => rw [unnormFourier_def, h1]
      rw [← integral_sub]
      · congr with y; ring
      · refine Integrable.mono' (smoothBumpKernel d n).integrable_normed
          (hcont_exp.mul hcont_φ).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
        have hexp : ‖Complex.exp (⟪t, y⟫ * Complex.I)‖ = 1 := by
          rw [show (⟪t, y⟫ : ℂ) * Complex.I = (⟪t, y⟫ : ℝ) * Complex.I by simp,
            Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, hexp, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ((smoothBumpKernel d n).nonneg_normed y)]
      · exact Complex.ofRealCLM.integrable_comp (smoothBumpKernel d n).integrable_normed
    rw [hdiff]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono ?_
      ((smoothBumpKernel d n).integrable_normed.const_mul (‖t‖ * smoothBumpRadius n))
      fun y ↦ ?_).trans_eq (by rw [integral_const_mul, (smoothBumpKernel d n).integral_normed,
        mul_one]))
    · refine Integrable.mono' ((smoothBumpKernel d n).integrable_normed.const_mul 2)
        (((hcont_exp.sub continuous_const).mul hcont_φ).norm).aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ((smoothBumpKernel d n).nonneg_normed y)]
      have hexp1 : ‖Complex.exp (⟪t, y⟫ * Complex.I) - 1‖ ≤ 2 := by
        calc ‖Complex.exp (⟪t, y⟫ * Complex.I) - 1‖
            ≤ ‖Complex.exp (⟪t, y⟫ * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by
              rw [show (⟪t, y⟫ : ℂ) * Complex.I = (⟪t, y⟫ : ℝ) * Complex.I by simp,
                Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
      exact mul_le_mul_of_nonneg_right hexp1 ((smoothBumpKernel d n).nonneg_normed y)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ((smoothBumpKernel d n).nonneg_normed y)]
      by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (smoothBumpRadius n)
      · rw [mem_ball_zero_iff] at hy
        exact mul_le_mul_of_nonneg_right ((norm_exp_I_mul_sub_one_le ⟪t, y⟫).trans
          ((abs_real_inner_le_norm t y).trans (mul_le_mul_of_nonneg_left hy.le (norm_nonneg t))))
          ((smoothBumpKernel d n).nonneg_normed y)
      · have hφ0 : (smoothBumpKernel d n).normed volume y = 0 := by
          by_contra hne
          have hmem : y ∈ Function.support ((smoothBumpKernel d n).normed volume) := hne
          rw [(smoothBumpKernel d n).support_normed_eq] at hmem; exact hy hmem
        simp [hφ0]
  exact squeeze_zero (fun n ↦ norm_nonneg _) hbound
    (by simpa [smoothBumpRadius] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ‖t‖)

private lemma memLp_two_norm_unnormFourier_mul_norm {d : ℕ} {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsCompactLipBall r u) :
    MemLp (fun t : EuclideanSpace ℝ (Fin d) ↦ ‖unnormFourier u t‖ * ‖t‖) 2 volume := by
  have hu_int : Integrable u :=
    hu.1.continuous.integrable_of_hasCompactSupport (hasCompactSupport_of_isCompactLipBall hu)
  have hsmul_cont : Continuous (fun t : EuclideanSpace ℝ (Fin d) ↦ (-(2 * Real.pi)⁻¹) • t) :=
    continuous_id.const_smul (-(2 * Real.pi)⁻¹)
  have hcont_u : Continuous (unnormFourier u) := by
    rw [funext (unnormFourier_eq_fourier u)]
    exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (Complex.ofRealCLM.integrable_comp hu_int)).comp hsmul_cont
  have hmeas_u : Measurable (fun t : EuclideanSpace ℝ (Fin d) ↦
      ‖unnormFourier u t‖ ^ 2 * ‖t‖ ^ 2) :=
    ((hcont_u.norm.pow 2).mul (continuous_norm.pow 2)).measurable
  have hmeas_un : ∀ n, Measurable (fun t : EuclideanSpace ℝ (Fin d) ↦
      ‖unnormFourier (smoothCompactLipApprox u n) t‖ ^ 2 * ‖t‖ ^ 2) := by
    intro n
    rw [show (fun t ↦ ‖unnormFourier (smoothCompactLipApprox u n) t‖ ^ 2 * ‖t‖ ^ 2) =
        fun t ↦ (‖unnormFourier u t‖ ^ 2 * ‖t‖ ^ 2) *
          ‖unnormFourier ((smoothBumpKernel d n).normed volume) t‖ ^ 2 by
        ext t; rw [unnormFourier_smoothCompactLipApprox hu n t, norm_mul, mul_pow]; ring]
    have hcont_φ : Continuous (unnormFourier ((smoothBumpKernel d n).normed volume)) := by
      rw [funext (unnormFourier_eq_fourier _)]
      exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂
        (Complex.ofRealCLM.integrable_comp (smoothBumpKernel d n).integrable_normed)).comp
        hsmul_cont
    exact hmeas_u.mul (hcont_φ.norm.pow 2).measurable
  have hstep_n : ∀ n,
      ∫⁻ t, ENNReal.ofReal (‖unnormFourier (smoothCompactLipApprox u n) t‖ ^ 2 * ‖t‖ ^ 2) ≤
        ENNReal.ofReal (unitBallVolume d * (2 * Real.pi * (r + smoothBumpRadius n)) ^ d) := by
    intro n
    have hrn : 0 < r + smoothBumpRadius n := by linarith [smoothBumpRadius_pos n]
    have hbound_n := integral_norm_sq_unnormFourier_mul_norm_sq_le hrn.le
      (lipschitz_smoothCompactLipApprox hr hu n) (smoothCompactLipApprox_supp hu n)
    let Un := smoothCompactLipSchwartz hu n
    have hint_Un : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
        ‖unnormFourier (smoothCompactLipApprox u n) t‖ ^ 2 * ‖t‖ ^ 2) := by
      have hcongr : (fun t : EuclideanSpace ℝ (Fin d) ↦
          ‖unnormFourier (smoothCompactLipApprox u n) t‖ ^ 2 * ‖t‖ ^ 2) =
          fun t ↦ (fun ξ : EuclideanSpace ℝ (Fin d) ↦
            (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ‖(𝓕 Un) ξ‖ ^ 2) (-(2 * Real.pi)⁻¹ • t) := by
        ext t
        rw [unnormFourier_eq_fourier]
        change ‖𝓕 (Un : EuclideanSpace ℝ (Fin d) → ℂ) (-(2 * Real.pi)⁻¹ • t)‖ ^ 2 * ‖t‖ ^ 2 =
          (2 * Real.pi) ^ 2 * ‖-(2 * Real.pi)⁻¹ • t‖ ^ 2 *
            ‖𝓕 (Un : EuclideanSpace ℝ (Fin d) → ℂ) (-(2 * Real.pi)⁻¹ • t)‖ ^ 2
        rw [norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_pos (inv_pos.2 (mul_pos two_pos Real.pi_pos))]
        field_simp [Real.pi_ne_zero]
      rw [hcongr]
      have hc : (-(2 * Real.pi)⁻¹ : ℝ) ≠ 0 :=
        neg_ne_zero.2 (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))
      let e : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
        (Homeomorph.smul (Units.mk0 _ hc)).toMeasurableEquiv
      have hint_ξ : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ‖(𝓕 Un) ξ‖ ^ 2) := by
        obtain ⟨C, hC⟩ := (𝓕 Un).decay' 0 0
        refine Integrable.mono'
          (((𝓕 Un).integrable_pow_mul volume 2).const_mul ((2 * Real.pi) ^ 2 * C))
          (by fun_prop) (ae_of_all _ fun ξ ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hξ := hC ξ; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hξ
        calc (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ‖(𝓕 Un) ξ‖ ^ 2
            = (2 * Real.pi) ^ 2 * ‖(𝓕 Un) ξ‖ * (‖ξ‖ ^ 2 * ‖(𝓕 Un) ξ‖) := by ring
          _ ≤ (2 * Real.pi) ^ 2 * C * (‖ξ‖ ^ 2 * ‖(𝓕 Un) ξ‖) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ (by positivity))
                (by positivity)
      have hint_map : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ‖(𝓕 Un) ξ‖ ^ 2) (volume.map e) := by
        change Integrable _ (volume.map fun x ↦ (-(2 * Real.pi)⁻¹) • x)
        rw [Measure.map_addHaar_smul volume hc]; exact hint_ξ.smul_measure ENNReal.ofReal_ne_top
      exact (MeasureTheory.integrable_map_equiv e _).1 hint_map
    rw [← ofReal_integral_eq_lintegral_ofReal hint_Un (ae_of_all _ fun _ ↦ by positivity)]
    exact ENNReal.ofReal_le_ofReal hbound_n
  have hfatou : ∫⁻ t, ENNReal.ofReal (‖unnormFourier u t‖ ^ 2 * ‖t‖ ^ 2) ≤
      ENNReal.ofReal (unitBallVolume d * (2 * Real.pi * r) ^ d) := by
    have hlim_pt : ∀ t, Tendsto
        (fun n ↦ ENNReal.ofReal (‖unnormFourier (smoothCompactLipApprox u n) t‖ ^ 2 * ‖t‖ ^ 2))
        atTop (𝓝 (ENNReal.ofReal (‖unnormFourier u t‖ ^ 2 * ‖t‖ ^ 2))) := by
      intro t; refine ENNReal.tendsto_ofReal ?_
      rw [show (fun n ↦ ‖unnormFourier (smoothCompactLipApprox u n) t‖ ^ 2 * ‖t‖ ^ 2) =
          fun n ↦ (‖unnormFourier u t‖ ^ 2 * ‖t‖ ^ 2) *
            ‖unnormFourier ((smoothBumpKernel d n).normed volume) t‖ ^ 2 by
          ext n; rw [unnormFourier_smoothCompactLipApprox hu n t, norm_mul, mul_pow]; ring]
      simpa using (((tendsto_unnormFourier_smoothBumpKernel d t).norm).pow 2).const_mul
        (‖unnormFourier u t‖ ^ 2 * ‖t‖ ^ 2)
    simp_rw [fun t ↦ (hlim_pt t).liminf_eq.symm]
    refine (MeasureTheory.lintegral_liminf_le fun n ↦ (hmeas_un n).ennreal_ofReal).trans ?_
    have hrhs_tendsto : Tendsto (fun n ↦
        ENNReal.ofReal (unitBallVolume d * (2 * Real.pi * (r + smoothBumpRadius n)) ^ d))
        atTop (𝓝 (ENNReal.ofReal (unitBallVolume d * (2 * Real.pi * r) ^ d))) := by
      refine ENNReal.tendsto_ofReal ?_
      have h1 : Tendsto (fun n : ℕ ↦ r + smoothBumpRadius n) atTop (𝓝 r) := by
        simpa [smoothBumpRadius, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add r
      exact ((h1.const_mul (2 * Real.pi)).pow d).const_mul (unitBallVolume d)
    exact (liminf_le_liminf (Eventually.of_forall hstep_n) (by isBoundedDefault)
      (by isBoundedDefault)).trans_eq hrhs_tendsto.liminf_eq
  have hint_sq : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
      ‖unnormFourier u t‖ ^ 2 * ‖t‖ ^ 2) :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas_u.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ by positivity)).1
      (lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top).ne
  exact (memLp_two_iff_integrable_sq (hcont_u.norm.mul continuous_norm).aestronglyMeasurable).2
    (hint_sq.congr (ae_of_all _ fun t ↦ by dsimp only [Pi.mul_apply]; ring))

/-- **Equation (5.3)** (Bobkov–Götze, `arXiv:2412.10276`, Section 5):
For probability measures $\mu, \nu$ on $\mathbb{R}^d$ with finite first moments, $\varepsilon > 0$,
$r > 0$, and any $u \in U_r$,
$$\left|\int_{\mathbb{R}^d} u \, d\mu_\varepsilon - \int_{\mathbb{R}^d} u \, d\nu_\varepsilon\right|
  \le \frac{2 M}{(2\pi)^d}
  \int_{\mathbb{R}^d} |\widehat{u}(t)| \, \|t\| \, |h(\varepsilon t)| \, dt,$$
where $M = \sup_{\|\theta\| = 1}
W_1(\langle \cdot, \theta \rangle_\# \mu, \langle \cdot, \theta \rangle_\# \nu)$
and $h$ is the characteristic function of $\mathrm{Unif}(B_1)$. -/
theorem abs_integral_sub_ballSmoothedMeasure_le {d : ℕ} {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsCompactLipBall r u) :
    |∫ x, u x ∂(ballSmoothedMeasure ε μ) - ∫ x, u x ∂(ballSmoothedMeasure ε ν)| ≤
      (2 * unitSphereMaxSlicedW1 μ ν / (2 * Real.pi) ^ d) *
        ∫ t : EuclideanSpace ℝ (Fin d),
          ‖unnormFourier u t‖ * ‖t‖ * ‖unnormFourier (unitBallDensity d) (ε • t)‖ := by
  have hfg_int : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
      ‖unnormFourier u t‖ * ‖t‖ * ‖unnormFourier (unitBallDensity d) (ε • t)‖) :=
    (memLp_two_norm_unnormFourier_mul_norm hr hu).integrable_mul
      (memLp_two_norm_unnormFourier_unitBallDensity d hε)
  let D : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun x ↦ ((ballSmoothedDensity ε μ x - ballSmoothedDensity ε ν x : ℝ) : ℂ)
  have hD_int : Integrable D volume :=
    Complex.ofRealCLM.integrable_comp
      ((integrable_ballSmoothedDensity hε μ).sub (integrable_ballSmoothedDensity hε ν))
  have hFD_neg : ∀ ξ : EuclideanSpace ℝ (Fin d),
      𝓕 D (-ξ) =
        MeasureTheory.charFun (ballSmoothedMeasure ε μ) ((2 * Real.pi) • ξ) -
          MeasureTheory.charFun (ballSmoothedMeasure ε ν) ((2 * Real.pi) • ξ) := by
    intro ξ
    have hterm_int : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ],
        Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
          𝐞 (-inner ℝ x (-ξ)) • (ballSmoothedDensity ε ρ x : ℂ)) volume := fun ρ _ ↦
      (Complex.ofRealCLM.integrable_comp (integrable_ballSmoothedDensity hε ρ)).bdd_mul
        (by fun_prop) (ae_of_all _ fun _ ↦ le_of_eq (Circle.norm_coe _))
    rw [show D = (fun x ↦ (ballSmoothedDensity ε μ x : ℂ)) -
        (fun x ↦ (ballSmoothedDensity ε ν x : ℂ)) from funext fun x ↦ by simp [D],
      Real.fourier_eq, ← fourier_ballSmoothedDensity_neg hε μ ξ,
      ← fourier_ballSmoothedDensity_neg hε ν ξ, Real.fourier_eq, Real.fourier_eq,
      ← integral_sub (hterm_int μ) (hterm_int ν)]
    congr with x; simp [Pi.sub_apply, smul_sub]
  have hstep_n : ∀ n : ℕ,
      |∫ x, smoothCompactLipApprox u n x ∂(ballSmoothedMeasure ε μ) -
        ∫ x, smoothCompactLipApprox u n x ∂(ballSmoothedMeasure ε ν)| ≤
        (2 * unitSphereMaxSlicedW1 μ ν / (2 * Real.pi) ^ d) *
          ∫ t : EuclideanSpace ℝ (Fin d),
            ‖unnormFourier u t‖ * ‖t‖ * ‖unnormFourier (unitBallDensity d) (ε • t)‖ := by
    intro n
    let Un := smoothCompactLipSchwartz hu n
    have hlhs_complex : ((∫ x, smoothCompactLipApprox u n x ∂(ballSmoothedMeasure ε μ) -
        ∫ x, smoothCompactLipApprox u n x ∂(ballSmoothedMeasure ε ν) : ℝ) : ℂ) =
        ∫ x : EuclideanSpace ℝ (Fin d), Un x * D x := by
      have h1 := integral_mul_ballSmoothedDensity_eq hε μ
        (Complex.continuous_ofReal.measurable.comp
          (contDiff_smoothCompactLipApprox hu n).continuous.measurable)
        ⟨r, fun x ↦ by
          dsimp only [Function.comp_apply]; rw [Complex.norm_real, Real.norm_eq_abs]
          exact abs_smoothCompactLipApprox_le hr hu n x⟩
      have h2 := integral_mul_ballSmoothedDensity_eq hε ν
        (Complex.continuous_ofReal.measurable.comp
          (contDiff_smoothCompactLipApprox hu n).continuous.measurable)
        ⟨r, fun x ↦ by
          dsimp only [Function.comp_apply]; rw [Complex.norm_real, Real.norm_eq_abs]
          exact abs_smoothCompactLipApprox_le hr hu n x⟩
      dsimp only [Function.comp_apply] at h1 h2
      have hofR : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ],
          ((∫ x, smoothCompactLipApprox u n x ∂(ballSmoothedMeasure ε ρ) : ℝ) : ℂ) =
          ∫ x, (smoothCompactLipApprox u n x : ℂ) ∂(ballSmoothedMeasure ε ρ) := fun ρ _ ↦
        (Complex.ofRealCLM.integral_comp_comm
          (Integrable.of_bound
            (contDiff_smoothCompactLipApprox hu n).continuous.aestronglyMeasurable
            r (ae_of_all _ (abs_smoothCompactLipApprox_le hr hu n)))).symm
      have hint_prod_dens : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ],
          Integrable (fun x ↦
            (smoothCompactLipApprox u n x : ℂ) * (ballSmoothedDensity ε ρ x : ℂ)) volume :=
        fun ρ _ ↦
          (Complex.ofRealCLM.integrable_comp (integrable_ballSmoothedDensity hε ρ)).bdd_mul
            (Complex.continuous_ofReal.comp
              (contDiff_smoothCompactLipApprox hu n).continuous).aestronglyMeasurable
            (ae_of_all _ fun x ↦ by
              rw [Complex.norm_real, Real.norm_eq_abs]
              exact abs_smoothCompactLipApprox_le hr hu n x)
      rw [Complex.ofReal_sub, hofR μ, hofR ν, ← h1, ← h2,
        ← integral_sub (hint_prod_dens μ) (hint_prod_dens ν)]
      change ∫ x, (smoothCompactLipApprox u n x : ℂ) * (ballSmoothedDensity ε μ x : ℂ) -
        (smoothCompactLipApprox u n x : ℂ) * (ballSmoothedDensity ε ν x : ℂ) =
        ∫ x, (smoothCompactLipApprox u n x : ℂ) * D x
      congr with x; simp [D, mul_sub]
    have hparseval : ∫ x : EuclideanSpace ℝ (Fin d), Un x * D x =
        ((2 * Real.pi) ^ d)⁻¹ *
          ∫ t : EuclideanSpace ℝ (Fin d),
            unnormFourier (smoothCompactLipApprox u n) t *
              ((MeasureTheory.charFun μ (-t) - MeasureTheory.charFun ν (-t)) *
                unnormFourier (unitBallDensity d) (ε • (-t))) := by
      rw [integral_schwartz_mul_fourier Un hD_int]
      have hcov := Measure.integral_comp_smul volume
        (fun ξ : EuclideanSpace ℝ (Fin d) ↦ 𝓕 (Un : EuclideanSpace ℝ (Fin d) → ℂ) ξ * 𝓕 D (-ξ))
        (-(2 * Real.pi)⁻¹)
      rw [finrank_euclideanSpace_fin, abs_inv, abs_pow, abs_neg,
        abs_of_pos (inv_pos.2 (mul_pos two_pos Real.pi_pos)), inv_pow, inv_inv,
        Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat] at hcov
      have hscale : ∫ ξ : EuclideanSpace ℝ (Fin d),
          𝓕 (Un : EuclideanSpace ℝ (Fin d) → ℂ) ξ * 𝓕 D (-ξ) =
          ((2 * Real.pi) ^ d)⁻¹ *
            ∫ t : EuclideanSpace ℝ (Fin d),
              𝓕 (Un : EuclideanSpace ℝ (Fin d) → ℂ) (-(2 * Real.pi)⁻¹ • t) *
                𝓕 D (-(-(2 * Real.pi)⁻¹ • t)) := by
        rw [hcov]
        have hpi_ne : ((2 : ℂ) * (Real.pi : ℂ)) ^ d ≠ 0 :=
          pow_ne_zero d (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
        simp only [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul,
          Complex.ofReal_ofNat]
        rw [inv_mul_cancel_left₀ hpi_ne]
      rw [hscale]; congr 1; congr with t
      have hneg_t : (2 * Real.pi) • (-(2 * Real.pi)⁻¹ • t) = -t := by
        rw [smul_smul, mul_neg, mul_inv_cancel₀ (by positivity), neg_smul, one_smul]
      rw [show 𝓕 (Un : EuclideanSpace ℝ (Fin d) → ℂ) (-(2 * Real.pi)⁻¹ • t) =
            unnormFourier (smoothCompactLipApprox u n) t by
          rw [unnormFourier_eq_fourier]; rfl,
        hFD_neg, hneg_t, charFun_ballSmoothedMeasure ε μ (-t),
        charFun_ballSmoothedMeasure ε ν (-t), ← sub_mul]
    rw [show |∫ x, smoothCompactLipApprox u n x ∂(ballSmoothedMeasure ε μ) -
          ∫ x, smoothCompactLipApprox u n x ∂(ballSmoothedMeasure ε ν)| =
        ‖∫ x : EuclideanSpace ℝ (Fin d), Un x * D x‖ by
      rw [← hlhs_complex, Complex.norm_real, Real.norm_eq_abs],
      hparseval, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < ((2 * Real.pi) ^ d)⁻¹)]
    have hbound_int : ‖∫ t : EuclideanSpace ℝ (Fin d),
        unnormFourier (smoothCompactLipApprox u n) t *
          ((MeasureTheory.charFun μ (-t) - MeasureTheory.charFun ν (-t)) *
            unnormFourier (unitBallDensity d) (ε • (-t)))‖ ≤
        (2 * unitSphereMaxSlicedW1 μ ν) *
          ∫ t : EuclideanSpace ℝ (Fin d),
            ‖unnormFourier u t‖ * ‖t‖ * ‖unnormFourier (unitBallDensity d) (ε • t)‖ := by
      refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
        (ae_of_all _ fun _ ↦ norm_nonneg _) (hfg_int.const_mul _) (ae_of_all _ fun t ↦ ?_)).trans_eq
        (integral_const_mul _ _))
      dsimp only; rw [norm_mul, norm_mul]
      have hun_le := norm_unnormFourier_smoothCompactLipApprox_le hu n t
      have hcf_le : ‖MeasureTheory.charFun μ (-t) - MeasureTheory.charFun ν (-t)‖ ≤
          2 * ‖t‖ * unitSphereMaxSlicedW1 μ ν := by
        simpa [norm_neg] using
          norm_charFun_sub_le_two_mul_norm_mul_unitSphereMaxSlicedW1 hμ hν (-t)
      have hball_symm : ‖unnormFourier (unitBallDensity d) (ε • (-t))‖ =
          ‖unnormFourier (unitBallDensity d) (ε • t)‖ := by
        have hconj : unnormFourier (unitBallDensity d) (ε • (-t)) =
            starRingEnd ℂ (unnormFourier (unitBallDensity d) (ε • t)) := by
          rw [unnormFourier_def, unnormFourier_def, ← integral_conj]
          congr with x
          rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
            Complex.conj_ofReal, smul_neg, inner_neg_left, Complex.ofReal_neg]; ring_nf
        rw [hconj, Complex.norm_conj]
      rw [hball_symm]
      calc ‖unnormFourier (smoothCompactLipApprox u n) t‖ *
            (‖MeasureTheory.charFun μ (-t) - MeasureTheory.charFun ν (-t)‖ *
              ‖unnormFourier (unitBallDensity d) (ε • t)‖)
          ≤ ‖unnormFourier u t‖ *
              ((2 * ‖t‖ * unitSphereMaxSlicedW1 μ ν) *
                ‖unnormFourier (unitBallDensity d) (ε • t)‖) := by gcongr
        _ = (2 * unitSphereMaxSlicedW1 μ ν) *
              (‖unnormFourier u t‖ * ‖t‖ *
                ‖unnormFourier (unitBallDensity d) (ε • t)‖) := by ring
    calc ((2 * Real.pi) ^ d)⁻¹ *
          ‖∫ t, unnormFourier (smoothCompactLipApprox u n) t *
            ((MeasureTheory.charFun μ (-t) - MeasureTheory.charFun ν (-t)) *
              unnormFourier (unitBallDensity d) (ε • (-t)))‖
        ≤ ((2 * Real.pi) ^ d)⁻¹ *
            ((2 * unitSphereMaxSlicedW1 μ ν) *
              ∫ t, ‖unnormFourier u t‖ * ‖t‖ *
                ‖unnormFourier (unitBallDensity d) (ε • t)‖) := by gcongr
      _ = (2 * unitSphereMaxSlicedW1 μ ν / (2 * Real.pi) ^ d) *
            ∫ t, ‖unnormFourier u t‖ * ‖t‖ *
              ‖unnormFourier (unitBallDensity d) (ε • t)‖ := by ring
  have hlim_lhs : Tendsto (fun n : ℕ ↦
      |∫ x, smoothCompactLipApprox u n x ∂(ballSmoothedMeasure ε μ) -
        ∫ x, smoothCompactLipApprox u n x ∂(ballSmoothedMeasure ε ν)|)
      atTop (𝓝 |∫ x, u x ∂(ballSmoothedMeasure ε μ) - ∫ x, u x ∂(ballSmoothedMeasure ε ν)|) := by
    have hdiff_tendsto : Tendsto (fun n : ℕ ↦
        (∫ x, smoothCompactLipApprox u n x ∂(ballSmoothedMeasure ε μ) -
          ∫ x, smoothCompactLipApprox u n x ∂(ballSmoothedMeasure ε ν)) -
          (∫ x, u x ∂(ballSmoothedMeasure ε μ) - ∫ x, u x ∂(ballSmoothedMeasure ε ν)))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound2 : ∀ n : ℕ,
          ‖(∫ x, smoothCompactLipApprox u n x ∂(ballSmoothedMeasure ε μ) -
            ∫ x, smoothCompactLipApprox u n x ∂(ballSmoothedMeasure ε ν)) -
            (∫ x, u x ∂(ballSmoothedMeasure ε μ) - ∫ x, u x ∂(ballSmoothedMeasure ε ν))‖ ≤
            2 * smoothBumpRadius n := by
        intro n
        have h1 : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ],
            |∫ x, smoothCompactLipApprox u n x ∂(ballSmoothedMeasure ε ρ) -
              ∫ x, u x ∂(ballSmoothedMeasure ε ρ)| ≤ smoothBumpRadius n := by
          intro ρ _
          have hint_u := IsCompactLipBall.integrable hr.le hu (ballSmoothedMeasure ε ρ)
          have hint_un : Integrable (smoothCompactLipApprox u n) (ballSmoothedMeasure ε ρ) :=
            Integrable.of_bound
              (contDiff_smoothCompactLipApprox hu n).continuous.aestronglyMeasurable r
              (ae_of_all _ (abs_smoothCompactLipApprox_le hr hu n))
          rw [← integral_sub hint_un hint_u]
          refine abs_integral_le_integral_abs.trans ((integral_mono (hint_un.sub hint_u).abs
            (integrable_const _) (abs_smoothCompactLipApprox_sub_le hr hu n)).trans_eq (by simp))
        rw [Real.norm_eq_abs,
          show (∫ x, smoothCompactLipApprox u n x ∂(ballSmoothedMeasure ε μ) -
              ∫ x, smoothCompactLipApprox u n x ∂(ballSmoothedMeasure ε ν)) -
            (∫ x, u x ∂(ballSmoothedMeasure ε μ) - ∫ x, u x ∂(ballSmoothedMeasure ε ν)) =
            (∫ x, smoothCompactLipApprox u n x ∂(ballSmoothedMeasure ε μ) -
              ∫ x, u x ∂(ballSmoothedMeasure ε μ)) -
            (∫ x, smoothCompactLipApprox u n x ∂(ballSmoothedMeasure ε ν) -
              ∫ x, u x ∂(ballSmoothedMeasure ε ν)) by ring]
        exact (abs_sub _ _).trans (by linarith [h1 μ, h1 ν])
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound2
        (by simpa [smoothBumpRadius] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2)
    rw [tendsto_sub_nhds_zero_iff] at hdiff_tendsto
    exact hdiff_tendsto.abs
  exact le_of_tendsto' hlim_lhs hstep_n

/-- Plancherel upper bound on the truncated Kantorovich distance between ball-smoothed measures
(Section 5): for probability measures $\mu, \nu$ with finite first moments and $\varepsilon > 0,
r > 0$,
$$W^{(r)}(\mu_\varepsilon, \nu_\varepsilon) \le 2 M \left(\frac{r}{\varepsilon}\right)^{d/2}.$$ -/
theorem truncatedWassersteinW1_ballSmoothedMeasure_le {d : ℕ} {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    truncatedWassersteinW1 r (ballSmoothedMeasure ε μ) (ballSmoothedMeasure ε ν) ≤
      2 * unitSphereMaxSlicedW1 μ ν * (r / ε) ^ ((d : ℝ) / 2) := by
  have hM_nn := unitSphereMaxSlicedW1_nonneg μ ν
  have hr_eps_nn : 0 ≤ (r / ε) ^ ((d : ℝ) / 2) := by positivity
  refine truncatedWassersteinW1_le
    (mul_nonneg (mul_nonneg zero_le_two hM_nn) hr_eps_nn) fun u hu ↦ ?_
  have h53 := abs_integral_sub_ballSmoothedMeasure_le hε hr hμ hν hu
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (memLp_two_norm_unnormFourier_mul_norm hr hu)
    (memLp_two_norm_unnormFourier_unitBallDensity d hε)
  have h41 : ∫ t : EuclideanSpace ℝ (Fin d), (‖unnormFourier u t‖ * ‖t‖) ^ 2 ≤
      unitBallVolume d * (2 * Real.pi * r) ^ d := by
    rw [show (fun t : EuclideanSpace ℝ (Fin d) ↦ (‖unnormFourier u t‖ * ‖t‖) ^ 2) =
      fun t ↦ ‖unnormFourier u t‖ ^ 2 * ‖t‖ ^ 2 from funext fun t ↦ by ring]
    exact integral_norm_sq_unnormFourier_mul_norm_sq_le hr.le hu.1 hu.2.2
  have hprod_sq : (∫ t : EuclideanSpace ℝ (Fin d),
      ‖unnormFourier u t‖ * ‖t‖ * ‖unnormFourier (unitBallDensity d) (ε • t)‖) ^ 2 ≤
      ((2 * Real.pi) ^ d * (r / ε) ^ ((d : ℝ) / 2)) ^ 2 := by
    refine hcs.trans ?_
    rw [integral_norm_sq_unnormFourier_unitBallDensity d hε]
    have hfac_nn : 0 ≤ (2 * Real.pi) ^ d * (ε ^ d)⁻¹ * (unitBallVolume d)⁻¹ :=
      mul_nonneg (mul_nonneg (pow_nonneg (by positivity) d) (inv_nonneg.2 (pow_nonneg hε.le d)))
        (inv_nonneg.2 (unitBallVolume_pos d).le)
    refine (mul_le_mul_of_nonneg_right h41 hfac_nn).trans_eq ?_
    have hrpow : ((r / ε) ^ ((d : ℝ) / 2)) ^ 2 = (r / ε) ^ d := by
      rw [← Real.rpow_two, ← Real.rpow_mul (by positivity),
        div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
    rw [mul_pow _ ((r / ε) ^ ((d : ℝ) / 2)) 2, hrpow, mul_pow, div_pow, div_eq_mul_inv]
    field_simp [(unitBallVolume_pos d).ne', hε.ne']
  have hint_nonneg : 0 ≤ ∫ t : EuclideanSpace ℝ (Fin d),
      ‖unnormFourier u t‖ * ‖t‖ * ‖unnormFourier (unitBallDensity d) (ε • t)‖ :=
    integral_nonneg fun _ ↦ by positivity
  have hrhs_nonneg : 0 ≤ (2 * Real.pi) ^ d * (r / ε) ^ ((d : ℝ) / 2) := by positivity
  have hint_le : ∫ t : EuclideanSpace ℝ (Fin d),
      ‖unnormFourier u t‖ * ‖t‖ * ‖unnormFourier (unitBallDensity d) (ε • t)‖ ≤
      (2 * Real.pi) ^ d * (r / ε) ^ ((d : ℝ) / 2) := by nlinarith
  calc |∫ x, u x ∂(ballSmoothedMeasure ε μ) - ∫ x, u x ∂(ballSmoothedMeasure ε ν)|
      ≤ (2 * unitSphereMaxSlicedW1 μ ν / (2 * Real.pi) ^ d) *
          ∫ t, ‖unnormFourier u t‖ * ‖t‖ *
            ‖unnormFourier (unitBallDensity d) (ε • t)‖ := h53
    _ ≤ (2 * unitSphereMaxSlicedW1 μ ν / (2 * Real.pi) ^ d) *
          ((2 * Real.pi) ^ d * (r / ε) ^ ((d : ℝ) / 2)) := by gcongr
    _ = 2 * unitSphereMaxSlicedW1 μ ν * (r / ε) ^ ((d : ℝ) / 2) := by
        field_simp [(by positivity : (2 * Real.pi) ^ d ≠ 0)]

end FourierSmoothingBound

end Papers.arxiv_2412_10276
