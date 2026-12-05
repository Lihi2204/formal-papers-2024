module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergii Favorov, "Application of Meyer's
   theorem on quasicrystals to exponential polynomials and Dirichlet series", arXiv:2411.07190,
   https://arxiv.org/abs/2411.07190, DOI: https://doi.org/10.1007/s00013-025-02140-y. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_07190/README.md.
-/

public import Mathlib.Analysis.Analytic.Order
public import Papers.arxiv_2411_07190.ContourResidue
public import Papers.arxiv_2411_07190.MeyerQuasicrystal
public import Papers.arxiv_2411_07190.ZeroDensity

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Distributional Residue Formula and Linear-Growth Fourier Measure for Zero Multiplicities

This module establishes the distributional contour-residue identity, linear-growth Fourier measure
representation, and finiteness of the multiplicity range for real-rooted Dirichlet series in
S. Yu. Favorov, *Application of Meyer's theorem on quasicrystals to exponential polynomials and
Dirichlet series* (`arXiv:2411.07190`, lines 211–251):

1. **Distributional contour-residue formula**:
   `DirichletSeries.zero_fourier_sum_eq_freq_sum`.
2. **Linear-growth Fourier measure representation**:
   `DirichletSeries.hasFourierMeasureLinearGrowth_zeroMultiplicity`.
3. **Uniform multiplicity bound and finite range**:
   `DirichletSeries.bounded_zeroMultiplicity_of_hasOnlyRealZeros` and
   `DirichletSeries.finite_range_zeroMultiplicity_of_hasOnlyRealZeros`.

## Main declarations

* `Papers.arxiv_2411_07190.DirichletSeries.zero_fourier_sum_eq_freq_sum`
* `Papers.arxiv_2411_07190.DirichletSeries.hasFourierMeasureLinearGrowth_zeroMultiplicity`
* `Papers.arxiv_2411_07190.DirichletSeries.bounded_zeroMultiplicity_of_hasOnlyRealZeros`
* `Papers.arxiv_2411_07190.DirichletSeries.finite_range_zeroMultiplicity_of_hasOnlyRealZeros`

## Source correspondence

From `main.tex` (`arXiv:2411.07190`):
* `\label{in}`, `\label{r}` (lines 211–237): `DirichletSeries.zero_fourier_sum_eq_freq_sum`
* Lines 238–250: `DirichletSeries.hasFourierMeasureLinearGrowth_zeroMultiplicity`
* Line 164 & 250–255: `DirichletSeries.bounded_zeroMultiplicity_of_hasOnlyRealZeros`,
  `DirichletSeries.finite_range_zeroMultiplicity_of_hasOnlyRealZeros`

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff FourierTransform Interval RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2411_07190

/-! ### 1. Distributional Contour-Residue Formula -/

private lemma exists_radius_tsupport_subset_closedBall {φ : ℝ → ℂ}
    (hcs : HasCompactSupport φ) :
    ∃ R : ℝ, 0 < R ∧ tsupport φ ⊆ Metric.closedBall (0 : ℝ) R := by
  obtain ⟨R₀, hR₀⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  exact ⟨max R₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1),
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))⟩

private lemma differentiable_deriv_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (deriv f) := fun z ↦ (hf.analyticAt z).deriv.differentiableAt

private lemma summable_spectral_mul_of_exp_decay {S : Set ℝ} {h : ℝ → ℂ} {φ : ℝ → ℂ}
    (hcs : HasCompactSupport φ) (hsm : ContDiff ℝ ∞ φ) {η : ℝ}
    (hsum_exp : Summable fun γ : S ↦ ‖h γ‖ * Real.exp (-2 * Real.pi * γ.1 * η)) :
    Summable fun γ : S ↦ (Complex.I * h γ / (2 * Real.pi)) * φ γ := by
  obtain ⟨M_φ, _, hM_φ⟩ := hcs.exists_bound_iteratedFDeriv hsm 0
  have hφ_bound : ∀ t : ℝ, ‖φ t‖ ≤ M_φ := fun t ↦ by
    simpa [norm_iteratedFDeriv_zero] using hM_φ 0 le_rfl t
  obtain ⟨R, _, hR⟩ := exists_radius_tsupport_subset_closedBall hcs
  refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun γ ↦ ?_)
    (hsum_exp.mul_left ((M_φ * Real.exp (2 * Real.pi * R * |η|)) / (2 * Real.pi)))).of_norm
  by_cases hγR : γ.1 ∈ Metric.closedBall (0 : ℝ) R
  · have hγR' : |γ.1| ≤ R := by simpa [Real.dist_eq] using hγR
    have hprod : γ.1 * η ≤ R * |η| :=
      (le_abs_self _).trans
        (by rw [abs_mul]; exact mul_le_mul hγR' le_rfl (abs_nonneg _) (by positivity))
    have hnorm_w : ‖(Complex.I * h γ / (2 * Real.pi)) * φ γ‖ ≤
        (‖h γ‖ / (2 * Real.pi)) * M_φ := by
      rw [norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      exact mul_le_mul_of_nonneg_left (hφ_bound γ) (by positivity)
    calc ‖(Complex.I * h γ / (2 * Real.pi)) * φ γ‖
        ≤ (‖h γ‖ / (2 * Real.pi)) * M_φ * Real.exp (2 * Real.pi * (R * |η| - γ.1 * η)) :=
          hnorm_w.trans (le_mul_of_one_le_right (by positivity)
            (Real.one_le_exp (by nlinarith [Real.pi_pos])))
      _ = (M_φ * Real.exp (2 * Real.pi * R * |η|)) / (2 * Real.pi) *
            (‖h γ‖ * Real.exp (-2 * Real.pi * γ.1 * η)) := by
          rw [show 2 * Real.pi * (R * |η| - γ.1 * η) =
              2 * Real.pi * R * |η| + (-2 * Real.pi * γ.1 * η) by ring, Real.exp_add]; ring
  · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hγR (hR hm), mul_zero, norm_zero]
    positivity

private lemma integral_horiz_logDeriv_eq_tsum
    {Q : DirichletSeries} {φ : ℝ → ℂ} (hcs : HasCompactSupport φ) (hsm : ContDiff ℝ ∞ φ)
    {η C_dec : ℝ}
    (hΦ_dec : ∀ x : ℝ,
      ‖fourierLaplaceExt φ ((x : ℂ) + (η : ℂ) * Complex.I)‖ ≤ C_dec * (1 + x ^ 2)⁻¹)
    {S : Set ℝ} {h : ℝ → ℂ} {h₀ : ℂ}
    (hexp_line : ∀ x : ℝ,
      deriv (Q : ℂ → ℂ) ((x : ℂ) + (η : ℂ) * Complex.I) /
        Q ((x : ℂ) + (η : ℂ) * Complex.I) =
      (∑' γ : S, h γ * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) *
        ((x : ℂ) + (η : ℂ) * Complex.I))) + h₀)
    (hsum_exp : Summable fun γ : S ↦ ‖h γ‖ * Real.exp (-2 * Real.pi * γ.1 * η))
    (hint_g : Integrable (fun x : ℝ ↦
      fourierLaplaceExt φ ((x : ℂ) + (η : ℂ) * Complex.I) *
        (deriv (Q : ℂ → ℂ) ((x : ℂ) + (η : ℂ) * Complex.I) /
          Q ((x : ℂ) + (η : ℂ) * Complex.I))) volume) :
    (∫ x : ℝ, fourierLaplaceExt φ ((x : ℂ) + (η : ℂ) * Complex.I) *
      (deriv (Q : ℂ → ℂ) ((x : ℂ) + (η : ℂ) * Complex.I) /
        Q ((x : ℂ) + (η : ℂ) * Complex.I))) =
    (∑' γ : S, h γ * φ γ) + h₀ * φ 0 := by
  let Φ : ℂ → ℂ := fourierLaplaceExt φ
  have hΦ_diff : Differentiable ℂ Φ := differentiable_fourierLaplaceExt hcs hsm.continuous
  have hsum_line : ∀ x : ℝ, Summable fun γ : S ↦
      h γ * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) *
        ((x : ℂ) + (η : ℂ) * Complex.I)) :=
    fun x ↦ (hsum_exp.congr fun γ ↦ by
      have hre : (2 * Real.pi * Complex.I * (γ.1 : ℂ) *
          ((x : ℂ) + (η : ℂ) * Complex.I)).re = -2 * Real.pi * γ.1 * η := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [norm_mul, Complex.norm_exp, hre]).of_norm
  have hsplit : ∀ x : ℝ,
      Φ ((x : ℂ) + (η : ℂ) * Complex.I) *
        (deriv (Q : ℂ → ℂ) ((x : ℂ) + (η : ℂ) * Complex.I) /
          Q ((x : ℂ) + (η : ℂ) * Complex.I)) =
      (∑' γ : S, Φ ((x : ℂ) + (η : ℂ) * Complex.I) *
        (h γ * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) *
          ((x : ℂ) + (η : ℂ) * Complex.I)))) +
      h₀ * Φ ((x : ℂ) + (η : ℂ) * Complex.I) := fun x ↦ by
    rw [hexp_line x, mul_add, ← (hsum_line x).tsum_mul_left]; ring
  change (∫ x : ℝ, Φ ((x : ℂ) + (η : ℂ) * Complex.I) *
      (deriv (Q : ℂ → ℂ) ((x : ℂ) + (η : ℂ) * Complex.I) /
        Q ((x : ℂ) + (η : ℂ) * Complex.I))) = _
  simp_rw [hsplit]
  have hpt_bd : ∀ (γ : S) (x : ℝ),
      ‖Φ ((x : ℂ) + (η : ℂ) * Complex.I) *
        (h γ * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) *
          ((x : ℂ) + (η : ℂ) * Complex.I)))‖ ≤
      C_dec * (‖h γ‖ * Real.exp (-2 * Real.pi * γ.1 * η)) * (1 + x ^ 2)⁻¹ := by
    intro γ x
    have hre : (2 * Real.pi * Complex.I * (γ.1 : ℂ) * ((x : ℂ) + (η : ℂ) * Complex.I)).re =
        -2 * Real.pi * γ.1 * η := by simp [Complex.mul_re, Complex.mul_im]
    rw [norm_mul, norm_mul, Complex.norm_exp, hre]
    exact (mul_le_mul_of_nonneg_right (hΦ_dec x) (by positivity)).trans_eq (by ring)
  have hF_int : ∀ γ : S,
      Integrable (fun x : ℝ ↦ Φ ((x : ℂ) + (η : ℂ) * Complex.I) *
        (h γ * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) *
          ((x : ℂ) + (η : ℂ) * Complex.I)))) volume := fun γ ↦
    (integrable_inv_one_add_sq.const_mul
      (C_dec * (‖h γ‖ * Real.exp (-2 * Real.pi * γ.1 * η)))).mono'
      ((hΦ_diff.continuous.comp (continuous_ofReal.add continuous_const)).mul
        (by fun_prop)).aestronglyMeasurable (ae_of_all _ (hpt_bd γ))
  have hF_sum : Summable fun γ : S ↦
      ∫ x : ℝ, ‖Φ ((x : ℂ) + (η : ℂ) * Complex.I) *
        (h γ * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) *
          ((x : ℂ) + (η : ℂ) * Complex.I)))‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun γ ↦ ?_) (hsum_exp.mul_left (C_dec * ∫ x : ℝ, (1 + x ^ 2)⁻¹))
    have hle := integral_mono (hF_int γ).norm (integrable_inv_one_add_sq.const_mul _) (hpt_bd γ)
    rw [integral_const_mul] at hle; exact hle.trans_eq (by ring)
  have hconst_int : Integrable (fun x : ℝ ↦ h₀ * Φ ((x : ℂ) + (η : ℂ) * Complex.I)) volume := by
    refine (integrable_inv_one_add_sq.const_mul (‖h₀‖ * C_dec)).mono'
      (continuous_const.mul (hΦ_diff.continuous.comp
        (continuous_ofReal.add continuous_const))).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul]; exact (mul_le_mul_of_nonneg_left (hΦ_dec x) (norm_nonneg _)).trans_eq (by ring)
  have htsum_int : Integrable (fun x : ℝ ↦ ∑' γ : S,
      Φ ((x : ℂ) + (η : ℂ) * Complex.I) *
        (h γ * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) *
          ((x : ℂ) + (η : ℂ) * Complex.I)))) volume := by
    rw [show (fun x : ℝ ↦ ∑' γ : S, Φ ((x : ℂ) + (η : ℂ) * Complex.I) *
          (h γ * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) *
            ((x : ℂ) + (η : ℂ) * Complex.I)))) =
        fun x : ℝ ↦ Φ ((x : ℂ) + (η : ℂ) * Complex.I) *
          (deriv (Q : ℂ → ℂ) ((x : ℂ) + (η : ℂ) * Complex.I) /
            Q ((x : ℂ) + (η : ℂ) * Complex.I)) -
          h₀ * Φ ((x : ℂ) + (η : ℂ) * Complex.I) by ext x; rw [hsplit x]; ring]
    exact hint_g.sub hconst_int
  let S₀ : Set S := Function.support fun γ : S ↦ ‖h γ‖ * Real.exp (-2 * Real.pi * γ.1 * η)
  have _ : Countable S₀ := hsum_exp.countable_support.to_subtype
  have hzero_outside : ∀ γ : S, γ ∉ S₀ → h γ = 0 := fun γ hγ ↦ by
    simpa only [S₀, Function.mem_support, ne_eq, not_not, mul_eq_zero,
      (Real.exp_pos _).ne', or_false, norm_eq_zero] using hγ
  have htsum_F_eq : ∀ x : ℝ,
      (∑' γ : S, Φ ((x : ℂ) + (η : ℂ) * Complex.I) *
        (h γ * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) *
          ((x : ℂ) + (η : ℂ) * Complex.I)))) =
      ∑' γ : S₀, Φ ((x : ℂ) + (η : ℂ) * Complex.I) *
        (h γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) *
          ((x : ℂ) + (η : ℂ) * Complex.I))) := fun x ↦
    (tsum_subtype_eq_of_support_subset (f := fun γ : S ↦ Φ ((x : ℂ) + (η : ℂ) * Complex.I) *
        (h γ * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) *
          ((x : ℂ) + (η : ℂ) * Complex.I)))) fun γ hγ ↦ by_contra fun hm ↦ by
      have h0 := hzero_outside γ hm; simp [h0] at hγ).symm
  have htsum_rhs_eq : (∑' γ : S₀, h γ.1 * φ γ.1) = ∑' γ : S, h γ * φ γ :=
    tsum_subtype_eq_of_support_subset (f := fun γ : S ↦ h γ * φ γ) fun γ hγ ↦
      by_contra fun hm ↦ by have h0 := hzero_outside γ hm; simp [h0] at hγ
  have hF_sum₀ : Summable fun γ : S₀ ↦
      ∫ x : ℝ, ‖Φ ((x : ℂ) + (η : ℂ) * Complex.I) *
        (h γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) *
          ((x : ℂ) + (η : ℂ) * Complex.I)))‖ :=
    hF_sum.subtype (· ∈ S₀)
  rw [integral_add htsum_int hconst_int]
  simp_rw [htsum_F_eq]
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm (fun γ : S₀ ↦ hF_int γ.1) hF_sum₀]
  congr 1
  · rw [← htsum_rhs_eq]
    refine tsum_congr fun γ ↦ ?_
    have hfactor : ∀ x : ℝ,
        Φ ((x : ℂ) + (η : ℂ) * Complex.I) *
          (h γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) *
            ((x : ℂ) + (η : ℂ) * Complex.I))) =
        (h γ.1 * Complex.exp (-2 * Real.pi * (γ.1 : ℂ) * (η : ℂ))) *
          (Φ ((x : ℂ) + (η : ℂ) * Complex.I) *
            Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * (x : ℂ))) := fun x ↦ by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (γ.1 : ℂ) * ((x : ℂ) + (η : ℂ) * Complex.I) =
            2 * (Real.pi : ℂ) * (γ.1 : ℂ) * (η : ℂ) * Complex.I ^ 2 +
              2 * (Real.pi : ℂ) * Complex.I * (γ.1 : ℂ) * (x : ℂ) by ring,
          Complex.I_sq,
          show 2 * (Real.pi : ℂ) * (γ.1 : ℂ) * (η : ℂ) * (-1) =
            -2 * (Real.pi : ℂ) * (γ.1 : ℂ) * (η : ℂ) by ring,
          Complex.exp_add]; ring
    simp_rw [hfactor]
    rw [integral_const_mul, fourierLaplaceExt_horiz_inversion hcs hsm η γ.1.1,
      show -2 * (Real.pi : ℂ) * (γ.1 : ℂ) * (η : ℂ) =
        -(2 * (Real.pi : ℂ) * (γ.1 : ℂ) * (η : ℂ)) by ring,
      Complex.exp_neg, mul_mul_mul_comm, inv_mul_cancel₀ (Complex.exp_ne_zero _), mul_one]
  · rw [integral_const_mul]
    have h0 := fourierLaplaceExt_horiz_inversion hcs hsm η 0
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one] at h0
    exact congrArg (h₀ * ·) h0

/-- Contour-residue identity for compactly supported smooth test functions `φ : ℝ → ℂ`
(lines 211–237 of `main.tex`). -/
theorem DirichletSeries.zero_fourier_sum_eq_freq_sum
    {Q : DirichletSeries} (hreal : HasOnlyRealZeros (Q : ℂ → ℂ))
    {h : ℝ → ℂ} {h₀Pos h₀Neg : ℂ}
    (hexp : HasLogDerivHalfPlaneExpansion Q h h₀Pos h₀Neg)
    {φ : ℝ → ℂ} (hcs : HasCompactSupport φ) (hsm : ContDiff ℝ ∞ φ) :
    Summable (fun t : {t : ℝ | Q t = 0} ↦
      (analyticOrderNatAt (Q : ℂ → ℂ) (t.1 : ℂ) : ℂ) * 𝓕 φ t.1) ∧
    Summable (fun γ : Set.Ioi (0 : ℝ) ↦ (Complex.I * h γ / (2 * Real.pi)) * φ γ) ∧
    Summable (fun γ : Set.Iio (0 : ℝ) ↦ (Complex.I * h γ / (2 * Real.pi)) * φ γ) ∧
    (∑' t : {t : ℝ | Q t = 0},
      (analyticOrderNatAt (Q : ℂ → ℂ) (t.1 : ℂ) : ℂ) * 𝓕 φ t.1) =
      (∑' γ : Set.Ioi (0 : ℝ), (Complex.I * h γ / (2 * Real.pi)) * φ γ) -
        (∑' γ : Set.Iio (0 : ℝ), (Complex.I * h γ / (2 * Real.pi)) * φ γ) +
        (Complex.I * (h₀Pos - h₀Neg) / (2 * Real.pi)) * φ 0 := by
  let Φ : ℂ → ℂ := fourierLaplaceExt φ
  have hΦ_diff : Differentiable ℂ Φ := differentiable_fourierLaplaceExt hcs hsm.continuous
  obtain ⟨C_dec, hC_dec0, hΦ_dec⟩ := norm_fourierLaplaceExt_le_inv_one_add_sq hcs hsm 1
  obtain ⟨C₁, _, hΦ_dec1⟩ := norm_fourierLaplaceExt_decay hcs hsm 1 1
  obtain ⟨_, _, hsum_zero_fn⟩ := summable_zero_multiplicity_of_inv_sq_bound hreal
  have hsum_lhs : Summable (fun t : {t : ℝ | Q t = 0} ↦
      (analyticOrderNatAt (Q : ℂ → ℂ) (t.1 : ℂ) : ℂ) * 𝓕 φ t.1) :=
    (hsum_zero_fn hC_dec0 fun t ↦ by
      rw [← fourierLaplaceExt_ofReal]; simpa using hΦ_dec t 0 (by simp)).1
  have hsum_I_norm :
      Summable (fun γ : Set.Ioi (0 : ℝ) ↦ ‖h γ‖ * Real.exp (-2 * Real.pi * γ.1 * 1)) := by
    refine (hexp.1 Complex.I (by simp)).1.norm.congr fun γ ↦ ?_
    have hre : (2 * Real.pi * Complex.I * (γ.1 : ℂ) * Complex.I).re =
        -2 * Real.pi * γ.1 * 1 := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [norm_mul, Complex.norm_exp, hre]
  have hsum_negI_norm :
      Summable (fun γ : Set.Iio (0 : ℝ) ↦ ‖h γ‖ * Real.exp (-2 * Real.pi * γ.1 * (-1))) := by
    refine (hexp.2 (-Complex.I) (by simp)).1.norm.congr fun γ ↦ ?_
    have hre : (2 * Real.pi * Complex.I * (γ.1 : ℂ) * (-Complex.I)).re =
        -2 * Real.pi * γ.1 * (-1) := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [norm_mul, Complex.norm_exp, hre]
  refine ⟨hsum_lhs, summable_spectral_mul_of_exp_decay hcs hsm hsum_I_norm,
    summable_spectral_mul_of_exp_decay hcs hsm hsum_negI_norm, ?_⟩
  obtain ⟨m_v, L, L', hm_v, hL_top, hL'_bot, hvert_bd⟩ :=
    Q.exists_vertical_lines_lower_bound hreal zero_lt_one
  obtain ⟨m_h, hm_h, hhoriz_bd⟩ :=
    Q.exists_strip_lower_bound_of_hasOnlyRealZeros hreal zero_lt_one le_rfl
  obtain ⟨M_d, hM_d0, hderiv_bd⟩ := Q.norm_deriv_le_on_strip 1
  have hf_ne := analyticOrderAt_ne_top_of_ne_zero Q.differentiable hreal.apply_I_ne_zero
  let g_horiz : ℝ → ℝ → ℂ := fun y x ↦
    Φ ((x : ℂ) + (y : ℂ) * Complex.I) *
      (deriv (Q : ℂ → ℂ) ((x : ℂ) + (y : ℂ) * Complex.I) /
        Q ((x : ℂ) + (y : ℂ) * Complex.I))
  have hg_horiz_int : ∀ {y : ℝ}, |y| = 1 → Integrable (g_horiz y) volume := by
    intro y hy
    have hcont : Continuous (g_horiz y) :=
      (hΦ_diff.continuous.comp (continuous_ofReal.add continuous_const)).mul
        (((differentiable_deriv_of_differentiable Q.differentiable).continuous.comp
          (continuous_ofReal.add continuous_const)).div
          (Q.differentiable.continuous.comp (continuous_ofReal.add continuous_const))
          fun x h0 ↦ by
            have him : y = 0 := by simpa using hreal _ h0
            rw [him, abs_zero] at hy; norm_num at hy)
    refine (integrable_inv_one_add_sq.const_mul (C_dec * (M_d / m_h))).mono'
      hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    dsimp only [g_horiz]; rw [norm_mul, norm_div]
    exact (mul_le_mul (hΦ_dec x y (by simp [hy]))
      (div_le_div₀ hM_d0 (hderiv_bd _ (by simp [hy])) hm_h
        (hhoriz_bd _ (by simp [hy]) (by simp [hy])))
      (by positivity) (by positivity)).trans_eq (by ring)
  have hlim_bot := MeasureTheory.intervalIntegral_tendsto_integral
    (hg_horiz_int (y := -1) (by simp)) hL'_bot hL_top
  have hlim_top := MeasureTheory.intervalIntegral_tendsto_integral
    (hg_horiz_int (y := 1) (by simp)) hL'_bot hL_top
  have hlim_vert : ∀ {X : ℕ → ℝ},
      (∀ (k : ℕ) (y : ℝ), |y| ≤ 1 → m_v ≤ ‖Q ((X k : ℂ) + (y : ℂ) * Complex.I)‖) →
      Tendsto (fun k : ℕ ↦ |X k|) atTop atTop →
      Tendsto (fun k : ℕ ↦ Complex.I * ∫ y in (-1 : ℝ)..1,
        Φ ((X k : ℂ) + (y : ℂ) * Complex.I) *
          (deriv (Q : ℂ → ℂ) ((X k : ℂ) + (y : ℂ) * Complex.I) /
            Q ((X k : ℂ) + (y : ℂ) * Complex.I))) atTop (𝓝 0) := by
    intro X hX_bd hX_abs
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ᶠ k : ℕ in atTop,
        ‖Complex.I * ∫ y in (-1 : ℝ)..1,
          Φ ((X k : ℂ) + (y : ℂ) * Complex.I) *
            (deriv (Q : ℂ → ℂ) ((X k : ℂ) + (y : ℂ) * Complex.I) /
              Q ((X k : ℂ) + (y : ℂ) * Complex.I))‖ ≤
          2 * (C₁ * (M_d / m_v)) * |X k|⁻¹ := by
      filter_upwards [hX_abs.eventually (eventually_gt_atTop (0 : ℝ))] with k hk_pos
      rw [norm_mul, Complex.norm_I, one_mul]
      have h1 := intervalIntegral.norm_integral_le_integral_norm (a := (-1 : ℝ)) (b := 1)
        (μ := volume)
        (f := fun y : ℝ ↦ Φ ((X k : ℂ) + (y : ℂ) * Complex.I) *
          (deriv (Q : ℂ → ℂ) ((X k : ℂ) + (y : ℂ) * Complex.I) /
            Q ((X k : ℂ) + (y : ℂ) * Complex.I))) (by norm_num)
      have hcont_y : ContinuousOn (fun y : ℝ ↦ ‖Φ ((X k : ℂ) + (y : ℂ) * Complex.I) *
            (deriv (Q : ℂ → ℂ) ((X k : ℂ) + (y : ℂ) * Complex.I) /
              Q ((X k : ℂ) + (y : ℂ) * Complex.I))‖) (Set.uIcc (-1) 1) :=
        (((hΦ_diff.continuous.comp (continuous_const.add
          (continuous_ofReal.mul continuous_const))).continuousOn.mul
          (((differentiable_deriv_of_differentiable Q.differentiable).continuous.comp
            (continuous_const.add (continuous_ofReal.mul continuous_const))).continuousOn.div
            (Q.differentiable.continuous.comp (continuous_const.add
              (continuous_ofReal.mul continuous_const))).continuousOn fun y hy h0 ↦ by
              rw [uIcc_of_le (by norm_num)] at hy
              have h0' : Q ((X k : ℂ) + (y : ℂ) * Complex.I) = 0 := h0
              have hm := hX_bd k y (abs_le.mpr hy); rw [h0', norm_zero] at hm; linarith)).norm)
      have h2 : (∫ y in (-1 : ℝ)..1, ‖Φ ((X k : ℂ) + (y : ℂ) * Complex.I) *
            (deriv (Q : ℂ → ℂ) ((X k : ℂ) + (y : ℂ) * Complex.I) /
              Q ((X k : ℂ) + (y : ℂ) * Complex.I))‖) ≤
          ∫ _y in (-1 : ℝ)..1, (C₁ * (M_d / m_v)) * |X k|⁻¹ := by
        refine intervalIntegral.integral_mono_on (by norm_num) hcont_y.intervalIntegrable
          intervalIntegrable_const fun y hy ↦ ?_
        have habs_y : |y| ≤ 1 := abs_le.mpr hy
        have hd := hΦ_dec1 (X k) y habs_y; rw [pow_one] at hd
        have hΦ_le : ‖Φ ((X k : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C₁ * |X k|⁻¹ :=
          (le_mul_inv_iff₀ hk_pos).mpr (by linarith)
        rw [norm_mul, norm_div]
        exact (mul_le_mul hΦ_le
          (div_le_div₀ hM_d0 (hderiv_bd _ (by simpa using habs_y)) hm_v (hX_bd k y habs_y))
          (by positivity) (by positivity)).trans_eq (by ring)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h2; linarith
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound ?_
    simpa using (tendsto_inv_atTop_zero.comp hX_abs).const_mul (2 * (C₁ * (M_d / m_v)))
  have hlim_right := hlim_vert (fun k y hy ↦ (hvert_bd k y hy).1)
    (tendsto_atTop_mono (fun k : ℕ ↦ le_abs_self (L k)) hL_top)
  have hlim_left := hlim_vert (fun k y hy ↦ (hvert_bd k y hy).2)
    (tendsto_atTop_mono (fun k : ℕ ↦ neg_le_abs (L' k)) (tendsto_neg_atBot_atTop.comp hL'_bot))
  let Λ := {t : ℝ | Q t = 0}
  have hfin_box : ∀ k : ℕ, ({t : Λ | t.1 ∈ Set.Icc (L' k) (L k)}).Finite := by
    intro k
    have hcov : {t : Λ | t.1 ∈ Set.Icc (L' k) (L k)} ⊆
        ⋃ n ∈ Finset.Icc ⌊L' k⌋ ⌈L k⌉, {t : Λ | t.1 ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1)} := by
      intro t ht
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_Icc, Set.mem_ofPred_eq, Set.mem_Icc]
      exact ⟨⌊t.1⌋, ⟨Int.floor_mono ht.1,
        Int.cast_le (R := ℝ).mp ((Int.floor_le t.1).trans (ht.2.trans (Int.le_ceil _)))⟩,
        Int.floor_le t.1, (Int.lt_floor_add_one t.1).le⟩
    refine (Set.Finite.biUnion (Finset.finite_toSet _) fun n _ ↦ ?_).subset hcov
    exact (((ProbabilityTheory.isLocallyFiniteSet_iff.mp
      (Q.isLocallyFiniteSet_zeroSet hreal) (Metric.isBounded_Icc _ _)).preimage
        Subtype.val_injective.injOn).subset fun t ht ↦ ⟨t.2, ht⟩)
  have hlim_rhs : Tendsto (fun k : ℕ ↦
      2 * Real.pi * Complex.I *
        ∑ t ∈ (hfin_box k).toFinset,
          (analyticOrderNatAt (Q : ℂ → ℂ) (t.1 : ℂ) : ℂ) * 𝓕 φ t.1) atTop
      (𝓝 (2 * Real.pi * Complex.I *
        ∑' t : Λ, (analyticOrderNatAt (Q : ℂ → ℂ) (t.1 : ℂ) : ℂ) * 𝓕 φ t.1)) := by
    refine Tendsto.const_mul _ (hsum_lhs.hasSum.comp (tendsto_atTop_atTop.mpr fun s ↦ ?_))
    have h_ev : ∀ t ∈ s, ∀ᶠ k in atTop, t ∈ (hfin_box k).toFinset := fun t _ ↦ by
      filter_upwards [(hL'_bot.eventually (eventually_le_atBot t.1)).and
        (hL_top.eventually (eventually_ge_atTop t.1))] with k ⟨hk1, hk2⟩
      exact (Finite.mem_toFinset _).mpr ⟨hk1, hk2⟩
    obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp ((Finset.eventually_all s).mpr h_ev)
    exact ⟨k₀, fun k hk t ht ↦ hk₀ k hk t ht⟩
  have hev_contour : ∀ᶠ k : ℕ in atTop,
      (∫ x in (L' k)..(L k), g_horiz (-1) x) - (∫ x in (L' k)..(L k), g_horiz 1 x) +
        Complex.I * (∫ y in (-1 : ℝ)..1,
          Φ ((L k : ℂ) + (y : ℂ) * Complex.I) *
            (deriv (Q : ℂ → ℂ) ((L k : ℂ) + (y : ℂ) * Complex.I) /
              Q ((L k : ℂ) + (y : ℂ) * Complex.I))) -
        Complex.I * (∫ y in (-1 : ℝ)..1,
          Φ ((L' k : ℂ) + (y : ℂ) * Complex.I) *
            (deriv (Q : ℂ → ℂ) ((L' k : ℂ) + (y : ℂ) * Complex.I) /
              Q ((L' k : ℂ) + (y : ℂ) * Complex.I))) =
      2 * Real.pi * Complex.I *
        ∑ t ∈ (hfin_box k).toFinset,
          (analyticOrderNatAt (Q : ℂ → ℂ) (t.1 : ℂ) : ℂ) * 𝓕 φ t.1 := by
    filter_upwards [(hL'_bot.eventually (eventually_lt_atBot (0 : ℝ))).and
      (hL_top.eventually (eventually_gt_atTop (0 : ℝ)))] with k ⟨hk_neg, hk_pos⟩
    let Zk : Finset ℝ := (hfin_box k).toFinset.image Subtype.val
    have hZk_ioo : ∀ t ∈ Zk, t ∈ Set.Ioo (L' k) (L k) := by
      intro t ht; rcases Finset.mem_image.mp ht with ⟨u, hu, rfl⟩
      rw [Finite.mem_toFinset] at hu
      refine ⟨lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_⟩
      · intro h0; have hm := (hvert_bd k 0 (by simp)).2
        simp only [Complex.ofReal_zero, zero_mul, add_zero] at hm
        have hu2 : Q (u.1 : ℂ) = 0 := u.2; rw [h0, hu2, norm_zero] at hm; linarith
      · intro h0; have hm := (hvert_bd k 0 (by simp)).1
        simp only [Complex.ofReal_zero, zero_mul, add_zero] at hm
        have hu2 : Q (u.1 : ℂ) = 0 := u.2; rw [← h0, hu2, norm_zero] at hm; linarith
    have hrect := rect_integral_logDeriv_eq_zero_sum hΦ_diff (by linarith) zero_lt_one
      hZk_ioo (∑ t ∈ Zk, analyticOrderNatAt (Q : ℂ → ℂ) (t : ℂ)) (Q : ℂ → ℂ)
      Q.differentiable hreal hf_ne
      (fun y hy h0 ↦ by have hm := (hvert_bd k y hy).2; rw [h0, norm_zero] at hm; linarith)
      (fun y hy h0 ↦ by have hm := (hvert_bd k y hy).1; rw [h0, norm_zero] at hm; linarith)
      (fun t ht hQt ↦ Finset.mem_image.mpr ⟨⟨t, hQt⟩, (Finite.mem_toFinset _).mpr ht, rfl⟩) rfl
    have hsum_Zk :
        (∑ t ∈ Zk, (analyticOrderNatAt (Q : ℂ → ℂ) (t : ℂ) : ℂ) * Φ (t : ℂ)) =
          ∑ t ∈ (hfin_box k).toFinset,
            (analyticOrderNatAt (Q : ℂ → ℂ) (t.1 : ℂ) : ℂ) * 𝓕 φ t.1 := by
      dsimp only [Zk]; rw [Finset.sum_image (fun a _ b _ h ↦ Subtype.ext h)]
      exact Finset.sum_congr rfl fun t _ ↦ by dsimp only [Φ]; rw [fourierLaplaceExt_ofReal]
    rwa [hsum_Zk] at hrect
  have hcontour_eq :
      (∫ x : ℝ, g_horiz (-1) x) - (∫ x : ℝ, g_horiz 1 x) =
        2 * Real.pi * Complex.I *
          ∑' t : Λ, (analyticOrderNatAt (Q : ℂ → ℂ) (t.1 : ℂ) : ℂ) * 𝓕 φ t.1 := by
    simpa using tendsto_nhds_unique
      ((((hlim_bot.sub hlim_top).add hlim_right).sub hlim_left).congr' hev_contour) hlim_rhs
  have hI_top := integral_horiz_logDeriv_eq_tsum hcs hsm (fun x ↦ hΦ_dec x 1 (by simp))
    (fun x ↦ (hexp.1 _ (by simp)).2) hsum_I_norm (hg_horiz_int (y := 1) (by simp))
  have hI_bot := integral_horiz_logDeriv_eq_tsum hcs hsm (fun x ↦ hΦ_dec x (-1) (by simp))
    (fun x ↦ (hexp.2 _ (by simp)).2) hsum_negI_norm (hg_horiz_int (y := -1) (by simp))
  rw [hI_bot, hI_top] at hcontour_eq
  have hpi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hsum_pos := summable_spectral_mul_of_exp_decay hcs hsm hsum_I_norm
  have hsum_neg := summable_spectral_mul_of_exp_decay hcs hsm hsum_negI_norm
  have hmul_pos :
      (2 * (Real.pi : ℂ) * Complex.I) *
        (∑' γ : Set.Ioi (0 : ℝ), (Complex.I * h γ / (2 * Real.pi)) * φ γ) =
      -(∑' γ : Set.Ioi (0 : ℝ), h γ * φ γ) := by
    rw [← hsum_pos.tsum_mul_left, ← tsum_neg]; refine tsum_congr fun γ ↦ ?_
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]
    rw [Complex.I_sq]; ring
  have hmul_neg :
      (2 * (Real.pi : ℂ) * Complex.I) *
        (∑' γ : Set.Iio (0 : ℝ), (Complex.I * h γ / (2 * Real.pi)) * φ γ) =
      -(∑' γ : Set.Iio (0 : ℝ), h γ * φ γ) := by
    rw [← hsum_neg.tsum_mul_left, ← tsum_neg]; refine tsum_congr fun γ ↦ ?_
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]
    rw [Complex.I_sq]; ring
  have hmul_zero :
      (2 * (Real.pi : ℂ) * Complex.I) *
        ((Complex.I * (h₀Pos - h₀Neg) / (2 * Real.pi)) * φ 0) =
      (h₀Neg - h₀Pos) * φ 0 := by
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]
    rw [Complex.I_sq]; ring
  apply mul_left_cancel₀ hpi_ne
  rw [← hcontour_eq, mul_add, mul_sub, hmul_pos, hmul_neg, hmul_zero]; ring

/-! ### 2. Linear-Growth Fourier Measure Representation -/

private def spectralWeight (h : ℝ → ℂ) (h₀Pos h₀Neg : ℂ) (γ : ℝ) : ℂ :=
  if 0 < γ then Complex.I * h γ / (2 * Real.pi)
  else if γ < 0 then -Complex.I * h γ / (2 * Real.pi)
  else Complex.I * (h₀Pos - h₀Neg) / (2 * Real.pi)

private lemma norm_spectralWeight_of_ne_zero (h : ℝ → ℂ) (h₀Pos h₀Neg : ℂ) {γ : ℝ} (hγ : γ ≠ 0) :
    ‖spectralWeight h h₀Pos h₀Neg γ‖ = ‖h γ‖ / (2 * Real.pi) := by
  dsimp only [spectralWeight]
  split_ifs with hpos hneg
  · simp [Complex.norm_I, Real.norm_of_nonneg Real.pi_pos.le]
  · simp [Complex.norm_I, Real.norm_of_nonneg Real.pi_pos.le]
  · exact (hγ (le_antisymm (not_lt.mp hpos) (not_lt.mp hneg))).elim

private lemma countable_support_of_linearCoeffGrowth
    {h : ℝ → ℂ} (hgrowth : HasLinearCoeffGrowth h) :
    (insert (0 : ℝ) {γ : ℝ | γ ≠ 0 ∧ h γ ≠ 0}).Countable := by
  refine Set.Countable.insert 0 ?_
  have heq : {γ : ℝ | γ ≠ 0 ∧ h γ ≠ 0} =
      ⋃ n : ℕ, Subtype.val ''
        (Function.support fun γ : {γ : ℝ // |γ| < (n : ℝ) + 1 ∧ γ ≠ 0} ↦ ‖h γ‖) := by
    ext γ; simp only [Set.mem_iUnion, Set.mem_image, Function.mem_support, ne_eq,
      norm_eq_zero, Subtype.exists]
    exact ⟨fun ⟨hγ0, hh⟩ ↦ ⟨⌊|γ|⌋₊, γ, ⟨Nat.lt_floor_add_one |γ|, hγ0⟩, hh, rfl⟩,
      fun ⟨_, _, ⟨_, hγ0⟩, hh, rfl⟩ ↦ ⟨hγ0, hh⟩⟩
  rw [heq]; exact Set.countable_iUnion fun n ↦
    (hgrowth.1 ((n : ℝ) + 1) (by positivity)).countable_support.image Subtype.val

private lemma schwartz_norm_le_inv_pow (ψ : 𝓢(ℝ, ℂ)) (k : ℕ) (x : ℝ) :
    ‖ψ x‖ ≤ (SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ k 0 ψ) *
      (1 + |x| ^ k)⁻¹ := by
  have h0 : ‖ψ x‖ ≤ SchwartzMap.seminorm ℂ 0 0 ψ := by
    simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 0 0 ψ x
  have hk : |x| ^ k * ‖ψ x‖ ≤ SchwartzMap.seminorm ℂ k 0 ψ := by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using SchwartzMap.le_seminorm ℂ k 0 ψ x
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; nlinarith

private lemma seminorm_sum_le_two_sup (ψ : 𝓢(ℝ, ℂ)) (k : ℕ) :
    SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ k 0 ψ ≤
      2 * (({(0, 0), (k, 0)} : Finset (ℕ × ℕ)).sup (schwartzSeminormFamily ℂ ℝ ℂ) ψ) := by
  have hle : ∀ p ∈ ({(0, 0), (k, 0)} : Finset (ℕ × ℕ)),
      SchwartzMap.seminorm ℂ p.1 p.2 ψ ≤
        ({(0, 0), (k, 0)} : Finset (ℕ × ℕ)).sup (schwartzSeminormFamily ℂ ℝ ℂ) ψ := fun p hp ↦
    Seminorm.le_def.mp
      (Finset.le_sup (f := fun q : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ q.1 q.2) hp) ψ
  linarith [hle (0, 0) (by simp), hle (k, 0) (by simp)]

private lemma exists_spectral_measure_linear_growth
    {h : ℝ → ℂ} (h₀Pos h₀Neg : ℂ) (hgrowth : HasLinearCoeffGrowth h) :
    ∃ (ρ : MeasureTheory.Measure ℝ) (u : ℝ → ℂ) (A : ℝ),
      MeasureTheory.IsLocallyFiniteMeasure ρ ∧ 0 ≤ A ∧ (∀ ξ : ℝ, ‖u ξ‖ ≤ 1) ∧
      (∀ r : ℝ, 0 < r → ρ.real (Set.Ioo (-r) r) ≤ A * (r + 1)) ∧
      Integrable (fun ξ : ℝ ↦ (1 + |ξ| ^ 3)⁻¹) ρ ∧
      (∀ φ : 𝓢(ℝ, ℂ), Integrable (fun ξ : ℝ ↦ φ ξ * u ξ) ρ ∧
        (∫ ξ : ℝ, φ ξ * u ξ ∂ρ) =
          (∑' γ : Set.Ioi (0 : ℝ), (Complex.I * h γ / (2 * Real.pi)) * φ γ) -
            (∑' γ : Set.Iio (0 : ℝ), (Complex.I * h γ / (2 * Real.pi)) * φ γ) +
            (Complex.I * (h₀Pos - h₀Neg) / (2 * Real.pi)) * φ 0) := by
  let w : ℝ → ℂ := spectralWeight h h₀Pos h₀Neg
  let S_w : Set ℝ := insert (0 : ℝ) {γ : ℝ | γ ≠ 0 ∧ h γ ≠ 0}
  have hS_cnt : S_w.Countable := countable_support_of_linearCoeffGrowth hgrowth
  have _ : Countable S_w := hS_cnt.to_subtype
  let ρ : MeasureTheory.Measure ℝ := MeasureTheory.Measure.sum
    (fun γ : S_w ↦ ENNReal.ofReal ‖w γ.1‖ • MeasureTheory.Measure.dirac γ.1)
  let u : ℝ → ℂ := fun γ ↦ if w γ = 0 then 0 else w γ / (‖w γ‖ : ℂ)
  have hu_bound : ∀ ξ : ℝ, ‖u ξ‖ ≤ 1 := fun ξ ↦ by
    dsimp only [u]; split_ifs with hw0
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hw0)]
  have hu_mul : ∀ ξ : ℝ, u ξ * (‖w ξ‖ : ℂ) = w ξ := fun ξ ↦ by
    dsimp only [u]; split_ifs with hw0
    · simp [hw0]
    · have hn : ((‖w ξ‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw0)
      field_simp [hn]
  obtain ⟨C_g, hC_g0, r₀, hr₀_pos, hgrowth_bd⟩ := hgrowth.2
  let A : ℝ := max (‖w 0‖ + (C_g * r₀) / (2 * Real.pi)) (C_g / (2 * Real.pi))
  have hA0 : 0 ≤ A := le_trans (by positivity) (le_max_left _ _)
  have hρ_sum_bound : ∀ r : ℝ, 0 < r →
      Summable (fun γ : S_w ↦ if γ.1 ∈ Set.Ioo (-r) r then ‖w γ.1‖ else 0) ∧
      (∑' γ : S_w, if γ.1 ∈ Set.Ioo (-r) r then ‖w γ.1‖ else 0) ≤ A * (r + 1) := by
    intro r hr
    let R : ℝ := max r r₀
    have hR_pos : 0 < R := lt_of_lt_of_le hr (le_max_left r r₀)
    have hsum_R : Summable fun γ : {γ : ℝ // |γ| < R ∧ γ ≠ 0} ↦ ‖h γ‖ := hgrowth.1 R hR_pos
    have hfin_bound : ∀ s : Finset S_w,
        (∑ γ ∈ s, if γ.1 ∈ Set.Ioo (-r) r then ‖w γ.1‖ else 0) ≤ A * (r + 1) := by
      intro s
      have hsplit := Finset.sum_filter_add_sum_filter_not s (fun γ : S_w ↦ γ.1 = 0)
        (fun γ : S_w ↦ if γ.1 ∈ Set.Ioo (-r) r then ‖w γ.1‖ else 0)
      have h0_le :
          (∑ γ ∈ s.filter (fun γ : S_w ↦ γ.1 = 0),
            if γ.1 ∈ Set.Ioo (-r) r then ‖w γ.1‖ else 0) ≤ ‖w 0‖ := by
        have hcard : (s.filter (fun γ : S_w ↦ γ.1 = 0)).card ≤ 1 :=
          Finset.card_le_one.mpr fun a ha b hb ↦
            Subtype.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
        calc (∑ γ ∈ s.filter (fun γ : S_w ↦ γ.1 = 0),
              if γ.1 ∈ Set.Ioo (-r) r then ‖w γ.1‖ else 0)
            ≤ ∑ _γ ∈ s.filter (fun γ : S_w ↦ γ.1 = 0), ‖w 0‖ :=
              Finset.sum_le_sum fun γ hγ ↦ by
                rw [(Finset.mem_filter.mp hγ).2]; split_ifs <;> simp [norm_nonneg]
          _ = (s.filter (fun γ : S_w ↦ γ.1 = 0)).card • ‖w 0‖ := Finset.sum_const _
          _ ≤ 1 • ‖w 0‖ := nsmul_le_nsmul_left (norm_nonneg _) hcard
          _ = ‖w 0‖ := one_nsmul _
      let s_nz := (s.filter (fun γ : S_w ↦ ¬γ.1 = 0)).filter (fun γ : S_w ↦ γ.1 ∈ Set.Ioo (-r) r)
      let emb : s_nz ↪ {γ : ℝ // |γ| < R ∧ γ ≠ 0} :=
        ⟨fun γ ↦ ⟨γ.1.1,
          ⟨(abs_lt.mpr ((Finset.mem_filter.mp γ.2).2)).trans_le (le_max_left r r₀),
           (Finset.mem_filter.mp (Finset.mem_filter.mp γ.2).1).2⟩⟩,
         fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))⟩
      have hnz_le : (∑ γ ∈ s_nz, ‖w γ.1‖) ≤ (C_g * R) / (2 * Real.pi) := by
        have hsum_cast : (∑ γ ∈ s_nz, ‖w γ.1‖) =
            (∑ u ∈ Finset.univ.map emb, ‖h u.1‖) / (2 * Real.pi) := by
          rw [Finset.sum_map, Finset.sum_div, ← Finset.sum_coe_sort s_nz]
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          have hγ_ne : γ.1.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp γ.2).1).2
          exact norm_spectralWeight_of_ne_zero h h₀Pos h₀Neg hγ_ne
        rw [hsum_cast]
        exact div_le_div_of_nonneg_right
          ((Summable.sum_le_tsum _ (fun _ _ ↦ norm_nonneg _) hsum_R).trans
            (hgrowth_bd R (le_max_right r r₀))) (by positivity)
      have hR_le : C_g * R ≤ C_g * r₀ + C_g * r := by
        dsimp only [R]; rcases le_total r r₀ with hle | hle
        · rw [max_eq_right hle]; nlinarith [mul_nonneg hC_g0.le hr.le]
        · rw [max_eq_left hle]; nlinarith [mul_nonneg hC_g0.le hr₀_pos.le]
      have htot : ‖w 0‖ + (C_g * R) / (2 * Real.pi) ≤ A * (r + 1) := by
        have h1 : ‖w 0‖ + (C_g * r₀) / (2 * Real.pi) ≤ A := le_max_left _ _
        have h2 : C_g / (2 * Real.pi) ≤ A := le_max_right _ _
        calc ‖w 0‖ + (C_g * R) / (2 * Real.pi)
            ≤ (‖w 0‖ + (C_g * r₀) / (2 * Real.pi)) + (C_g / (2 * Real.pi)) * r := by
              have : (C_g * R) / (2 * Real.pi) ≤ (C_g * r₀ + C_g * r) / (2 * Real.pi) := by
                gcongr
              linarith [show (C_g * r₀ + C_g * r) / (2 * Real.pi) =
                (C_g * r₀) / (2 * Real.pi) + (C_g / (2 * Real.pi)) * r by ring]
          _ ≤ A * (r + 1) := by nlinarith
      have hnz_eq :
          (∑ γ ∈ s.filter (fun γ : S_w ↦ ¬γ.1 = 0),
            if γ.1 ∈ Set.Ioo (-r) r then ‖w γ.1‖ else 0) =
          ∑ γ ∈ s_nz, ‖w γ.1‖ := by simp only [s_nz, Finset.sum_filter]
      linarith
    have hnonneg : ∀ γ : S_w, 0 ≤ if γ.1 ∈ Set.Ioo (-r) r then ‖w γ.1‖ else 0 :=
      fun _ ↦ by split_ifs <;> positivity
    exact ⟨summable_of_sum_le hnonneg hfin_bound, Real.tsum_le_of_sum_le hnonneg hfin_bound⟩
  have hρ_ioo_eq : ∀ r : ℝ, 0 < r →
      ρ (Set.Ioo (-r) r) =
        ENNReal.ofReal (∑' γ : S_w, if γ.1 ∈ Set.Ioo (-r) r then ‖w γ.1‖ else 0) := by
    intro r hr; obtain ⟨hsum_f, _⟩ := hρ_sum_bound r hr
    rw [Measure.sum_apply _ measurableSet_Ioo,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by split_ifs <;> positivity) hsum_f]
    refine tsum_congr fun γ ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ioo]
    by_cases hmem : γ.1 ∈ Set.Ioo (-r) r <;> simp [hmem]
  have hρ_linear : ∀ r : ℝ, 0 < r → ρ.real (Set.Ioo (-r) r) ≤ A * (r + 1) := by
    intro r hr; obtain ⟨_, htsum_le⟩ := hρ_sum_bound r hr
    rw [Measure.real, hρ_ioo_eq r hr, ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ by
      split_ifs <;> positivity)]
    exact htsum_le
  have hρ_locfin : MeasureTheory.IsLocallyFiniteMeasure ρ := by
    refine ⟨fun x ↦ ⟨Set.Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩⟩
    let r : ℝ := |x| + 2
    have hsub : Set.Ioo (x - 1) (x + 1) ⊆ Set.Ioo (-r) r := by
      intro y hy; have hx_le := abs_le.mp (le_rfl : |x| ≤ |x|)
      exact ⟨by dsimp only [r]; linarith [hy.1, hx_le.1],
        by dsimp only [r]; linarith [hy.2, hx_le.2]⟩
    exact (measure_mono hsub).trans_lt
      (by rw [hρ_ioo_eq r (by positivity)]; exact ENNReal.ofReal_lt_top)
  have hρ_inv_cube_int : Integrable (fun ξ : ℝ ↦ (1 + |ξ| ^ 3)⁻¹) ρ := by
    let B : ℕ → Set ℝ := fun k ↦ if k = 0 then Set.Ioo (-1) 1
      else Set.Ioo (-((k : ℝ) + 1)) ((k : ℝ) + 1) \ Set.Ioo (-(k : ℝ)) (k : ℝ)
    have hB_meas : ∀ k : ℕ, MeasurableSet (B k) := fun k ↦ by
      dsimp only [B]; split_ifs
      · exact measurableSet_Ioo
      · exact measurableSet_Ioo.diff measurableSet_Ioo
    have hB_union : (⋃ k : ℕ, B k) = Set.univ := by
      refine Set.eq_univ_of_forall fun ξ ↦ Set.mem_iUnion.mpr ⟨⌊|ξ|⌋₊, ?_⟩
      dsimp only [B]; split_ifs with hk0
      · exact abs_lt.mp (by simpa [hk0] using Nat.lt_floor_add_one |ξ|)
      · exact ⟨abs_lt.mp (Nat.lt_floor_add_one |ξ|), fun hmem ↦ by
          have := abs_lt.mpr hmem; have := Nat.floor_le (abs_nonneg ξ); linarith⟩
    have hB_sub : ∀ k : ℕ, B k ⊆ Set.Ioo (-((k : ℝ) + 1)) ((k : ℝ) + 1) := fun k ↦ by
      dsimp only [B]; split_ifs with hk0 <;> [simp [hk0]; exact Set.sdiff_subset]
    have hB_fin : ∀ k : ℕ, ρ (B k) < ⊤ := fun k ↦ (measure_mono (hB_sub k)).trans_lt
      (by rw [hρ_ioo_eq ((k : ℝ) + 1) (by positivity)]; exact ENNReal.ofReal_lt_top)
    have hcont_inv : Continuous fun ξ : ℝ ↦ (1 + |ξ| ^ 3)⁻¹ :=
      (continuous_const.add (continuous_abs.pow 3)).inv₀ fun ξ ↦
        (add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg (abs_nonneg ξ) 3)).ne'
    have hpt : ∀ (k : ℕ) (ξ : ℝ), ξ ∈ B k → ‖(1 + |ξ| ^ 3)⁻¹‖ ≤ (1 + (k : ℝ) ^ 3)⁻¹ := by
      intro k ξ hξ; rw [Real.norm_of_nonneg (by positivity)]; refine inv_anti₀ (by positivity) ?_
      change ξ ∈ (if k = 0 then Set.Ioo (-1) 1
        else Set.Ioo (-((k : ℝ) + 1)) ((k : ℝ) + 1) \ Set.Ioo (-(k : ℝ)) (k : ℝ)) at hξ
      split_ifs at hξ with hk0
      · simp [hk0, pow_nonneg (abs_nonneg ξ) 3]
      · have habs : (k : ℝ) ≤ |ξ| := by
          by_contra hlt; push Not at hlt; exact hξ.2 (abs_lt.mp hlt)
        linarith [pow_le_pow_left₀ (Nat.cast_nonneg k) habs 3]
    have hint_Bk : ∀ k : ℕ, IntegrableOn (fun ξ : ℝ ↦ (1 + |ξ| ^ 3)⁻¹) (B k) ρ := fun k ↦
      (integrableOn_const (hs := (hB_fin k).ne)).mono' hcont_inv.aestronglyMeasurable.restrict
        (ae_restrict_of_forall_mem (hB_meas k) (hpt k))
    have hB_step : ∀ k : ℕ,
        (∫ ξ in B k, ‖(1 + |ξ| ^ 3)⁻¹‖ ∂ρ) ≤ (6 * A) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
      intro k
      have hlt_top : ρ (Set.Ioo (-((k : ℝ) + 1)) ((k : ℝ) + 1)) < ⊤ := by
        rw [hρ_ioo_eq ((k : ℝ) + 1) (by positivity)]; exact ENNReal.ofReal_lt_top
      have hρB : ρ.real (B k) ≤ A * ((k : ℝ) + 2) :=
        (ENNReal.toReal_mono hlt_top.ne (measure_mono (hB_sub k))).trans
          ((hρ_linear ((k : ℝ) + 1) (by positivity)).trans_eq (by ring))
      have hrat : ((k : ℝ) + 2) * (1 + (k : ℝ) ^ 3)⁻¹ ≤ 6 * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), Nat.cast_add_one k]
        have hpoly : ((k : ℝ) + 2) * ((k : ℝ) + 1) ^ 2 ≤ 6 * (1 + (k : ℝ) ^ 3) := by
          rcases k with _ | k
          · norm_num
          · have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by norm_cast; omega
            have hfac : 0 ≤ (((k + 1 : ℕ) : ℝ) - 1) *
                (5 * ((k + 1 : ℕ) : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ) - 4) :=
              mul_nonneg (by linarith) (by nlinarith)
            linarith [show 6 * (1 + ((k + 1 : ℕ) : ℝ) ^ 3) -
                (((k + 1 : ℕ) : ℝ) + 2) * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 =
              (((k + 1 : ℕ) : ℝ) - 1) *
                (5 * ((k + 1 : ℕ) : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ) - 4) by ring]
        have hmul :
            (((k : ℝ) + 2) * ((k : ℝ) + 1) ^ 2) * (((k : ℝ) + 1) ^ 2)⁻¹ = (k : ℝ) + 2 := by
          field_simp
        nlinarith [inv_nonneg.mpr (sq_nonneg ((k : ℝ) + 1))]
      calc ∫ ξ in B k, ‖(1 + |ξ| ^ 3)⁻¹‖ ∂ρ
          ≤ ρ.real (B k) * (1 + (k : ℝ) ^ 3)⁻¹ :=
            (setIntegral_mono_on (hint_Bk k).norm (integrableOn_const (hs := (hB_fin k).ne))
              (hB_meas k) (hpt k)).trans_eq (by rw [setIntegral_const, smul_eq_mul])
        _ ≤ (6 * A) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
            nlinarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 1 + (k : ℝ) ^ 3)]
    have hsum_maj : Summable fun k : ℕ ↦ (6 * A) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
      ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)).mul_left (6 * A)
    refine ⟨hcont_inv.aestronglyMeasurable, ?_⟩
    have h_enorm : ∀ k : ℕ,
        (∫⁻ ξ in B k, ‖(1 + |ξ| ^ 3)⁻¹‖ₑ ∂ρ) ≤
          ENNReal.ofReal ((6 * A) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) := fun k ↦ by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hint_Bk k)]
      exact ENNReal.ofReal_le_ofReal (hB_step k)
    calc (∫⁻ ξ : ℝ, ‖(1 + |ξ| ^ 3)⁻¹‖ₑ ∂ρ)
        = ∫⁻ ξ in ⋃ k : ℕ, B k, ‖(1 + |ξ| ^ 3)⁻¹‖ₑ ∂ρ := by rw [hB_union, Measure.restrict_univ]
      _ ≤ ∑' k : ℕ, ∫⁻ ξ in B k, ‖(1 + |ξ| ^ 3)⁻¹‖ₑ ∂ρ := lintegral_iUnion_le B _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((6 * A) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
          tsum_le_tsum h_enorm
      _ = ENNReal.ofReal (∑' k : ℕ, (6 * A) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_maj).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hρ_compl : ρ (S_wᶜ) = 0 := by
    rw [Measure.sum_apply _ hS_cnt.measurableSet.compl, tsum_eq_zero_iff]
    intro γ
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS_cnt.measurableSet.compl]
    simp [γ.2]
  let truncSw : (ℝ → ℂ) → (ℝ → ℂ) := fun f ξ ↦ if ξ ∈ S_w then f ξ else 0
  have htrunc_meas : ∀ f : ℝ → ℂ, StronglyMeasurable (truncSw f) := fun f ↦ by
    classical
    refine Measurable.stronglyMeasurable fun B hB ↦ ?_
    have heq : truncSw f ⁻¹' B = (if (0 : ℂ) ∈ B then S_wᶜ else ∅) ∪ (S_w ∩ f ⁻¹' B) := by
      ext ξ; dsimp only [truncSw]; by_cases hξ : ξ ∈ S_w <;> split_ifs with h0 <;> simp [hξ, h0]
    rw [heq]; refine MeasurableSet.union ?_ (hS_cnt.mono Set.inter_subset_left).measurableSet
    split_ifs <;> [exact hS_cnt.measurableSet.compl; exact MeasurableSet.empty]
  have hρ_aestronglyMeasurable : ∀ f : ℝ → ℂ, AEStronglyMeasurable f ρ := fun f ↦
    (htrunc_meas f).aestronglyMeasurable.congr (by
      rw [Filter.EventuallyEq, ae_iff]
      exact measure_mono_null
        (fun ξ hξ ↦ by dsimp only [truncSw] at hξ; intro hm; simp [hm] at hξ) hρ_compl)
  have hρ_phi_int : ∀ φ : 𝓢(ℝ, ℂ), Integrable (fun ξ : ℝ ↦ φ ξ * u ξ) ρ := fun φ ↦ by
    let C_φ : ℝ := SchwartzMap.seminorm ℂ 0 0 φ + SchwartzMap.seminorm ℂ 3 0 φ
    refine (hρ_inv_cube_int.const_mul C_φ).mono' (hρ_aestronglyMeasurable _)
      (ae_of_all _ fun ξ ↦ ?_)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hu_bound ξ) (norm_nonneg _)).trans
      ((mul_one _).trans_le (schwartz_norm_le_inv_pow φ 3 ξ))
  refine ⟨ρ, u, A, hρ_locfin, hA0, hu_bound, hρ_linear, hρ_inv_cube_int,
    fun φ ↦ ⟨hρ_phi_int φ, ?_⟩⟩
  have hterm_eq : ∀ γ : S_w,
      (∫ x : ℝ, φ x * u x ∂(ENNReal.ofReal ‖w γ.1‖ • MeasureTheory.Measure.dirac γ.1)) =
        φ γ.1 * w γ.1 := fun γ ↦ by
    rw [integral_smul_measure, ENNReal.toReal_ofReal (norm_nonneg _),
      MeasureTheory.integral_dirac (fun x ↦ φ x * u x) γ.1, Complex.real_smul]
    calc (‖w γ.1‖ : ℂ) * (φ γ.1 * u γ.1)
        = φ γ.1 * (u γ.1 * (‖w γ.1‖ : ℂ)) := by ring
      _ = φ γ.1 * w γ.1 := by rw [hu_mul γ.1]
  rw [MeasureTheory.integral_sum_measure (hρ_phi_int φ), tsum_congr hterm_eq]
  let S_pos : Set S_w := {γ : S_w | 0 < γ.1}
  let S_neg : Set S_w := {γ : S_w | γ.1 < 0}
  let S_zero : Set S_w := {γ : S_w | γ.1 = 0}
  have hsum_Sw : Summable fun γ : S_w ↦ φ γ.1 * w γ.1 := by
    have h1 := (hρ_phi_int φ).norm
    rw [MeasureTheory.integrable_sum_measure_iff] at h1
    refine (h1.2.congr fun γ ↦ ?_).of_norm
    rw [integral_smul_measure, ENNReal.toReal_ofReal (norm_nonneg _),
      MeasureTheory.integral_dirac (fun x ↦ ‖‖φ x * u x‖‖) γ.1,
      smul_eq_mul, norm_norm, norm_mul, norm_mul]
    calc ‖w γ.1‖ * (‖φ γ.1‖ * ‖u γ.1‖)
        = ‖φ γ.1‖ * (‖u γ.1‖ * ‖(‖w γ.1‖ : ℂ)‖) := by
          rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]; ring
      _ = ‖φ γ.1‖ * ‖u γ.1 * (‖w γ.1‖ : ℂ)‖ := by rw [norm_mul]
      _ = ‖φ γ.1‖ * ‖w γ.1‖ := by rw [hu_mul γ.1]
  have hpos_eq : (∑' γ : S_pos, φ γ.1.1 * w γ.1.1) =
      ∑' γ : Set.Ioi (0 : ℝ), (Complex.I * h γ / (2 * Real.pi)) * φ γ := by
    have hinj : Function.Injective (fun γ : S_pos ↦ (⟨γ.1.1, γ.2⟩ : Set.Ioi (0 : ℝ))) :=
      fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))
    rw [← hinj.tsum_eq (f := fun γ : Set.Ioi (0 : ℝ) ↦
        (Complex.I * h γ / (2 * Real.pi)) * φ γ) fun γ hmem ↦ by
      by_cases hh0 : h γ.1 = 0
      · exact False.elim (hmem (by simp [hh0]))
      · exact ⟨(⟨⟨γ.1, Or.inr ⟨γ.2.ne', hh0⟩⟩, γ.2⟩ : S_pos), rfl⟩]
    refine tsum_congr fun γ ↦ ?_
    have hpos : 0 < γ.1.1 := γ.2
    simp [w, spectralWeight, hpos, mul_comm]
  have hneg_eq : (∑' γ : S_neg, φ γ.1.1 * w γ.1.1) =
      -(∑' γ : Set.Iio (0 : ℝ), (Complex.I * h γ / (2 * Real.pi)) * φ γ) := by
    have hinj : Function.Injective (fun γ : S_neg ↦ (⟨γ.1.1, γ.2⟩ : Set.Iio (0 : ℝ))) :=
      fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))
    rw [← tsum_neg, ← hinj.tsum_eq (f := fun γ : Set.Iio (0 : ℝ) ↦
        -((Complex.I * h γ / (2 * Real.pi)) * φ γ)) fun γ hmem ↦ by
      by_cases hh0 : h γ.1 = 0
      · exact False.elim (hmem (by simp [hh0]))
      · exact ⟨(⟨⟨γ.1, Or.inr ⟨γ.2.ne, hh0⟩⟩, γ.2⟩ : S_neg), rfl⟩]
    refine tsum_congr fun γ ↦ ?_
    have hneg : γ.1.1 < 0 := γ.2
    dsimp only [w, spectralWeight]
    rw [ite_eq_right (not_lt.mpr hneg.le), ite_eq_left hneg]; ring
  have hzero_eq : (∑' γ : S_zero, φ γ.1.1 * w γ.1.1) =
      (Complex.I * (h₀Pos - h₀Neg) / (2 * Real.pi)) * φ 0 := by
    have : Unique S_zero := ⟨⟨⟨0, Or.inl rfl⟩, rfl⟩, fun γ ↦ Subtype.ext (Subtype.ext γ.2)⟩
    have hzero : (default : S_zero).1.1 = 0 := (default : S_zero).2
    rw [tsum_fintype, Finset.univ_unique]; simp [w, spectralWeight, hzero, mul_comm]
  let S_neg' : Set (S_posᶜ : Set S_w) := {γ : (S_posᶜ : Set S_w) | γ.1.1 < 0}
  have hsplit1 := hsum_Sw.tsum_subtype_add_tsum_subtype_compl S_pos
  have hsplit2 := (hsum_Sw.subtype (· ∈ S_posᶜ)).tsum_subtype_add_tsum_subtype_compl S_neg'
  dsimp only [Function.comp_def] at hsplit1 hsplit2
  have hneg'_eq :
      (∑' x : S_neg', φ x.1.1.1 * w x.1.1.1) = ∑' γ : S_neg, φ γ.1.1 * w γ.1.1 :=
    Equiv.tsum_eq ⟨fun γ : S_neg' ↦ (⟨γ.1.1, γ.2⟩ : S_neg),
      fun γ ↦ ⟨⟨γ.1, (not_lt.mpr γ.2.le : ¬ 0 < γ.1.1)⟩, γ.2⟩,
      fun _ ↦ Subtype.ext (Subtype.ext rfl), fun _ ↦ Subtype.ext rfl⟩
      (fun γ ↦ φ γ.1.1 * w γ.1.1)
  have hzero'_eq :
      (∑' x : (S_neg'ᶜ : Set (S_posᶜ : Set S_w)), φ x.1.1.1 * w x.1.1.1) =
        ∑' γ : S_zero, φ γ.1.1 * w γ.1.1 :=
    Equiv.tsum_eq ⟨fun γ : (S_neg'ᶜ : Set (S_posᶜ : Set S_w)) ↦
        (⟨γ.1.1, le_antisymm (not_lt.mp γ.1.2) (not_lt.mp γ.2)⟩ : S_zero),
      fun γ ↦ ⟨⟨γ.1, by change ¬ 0 < γ.1.1; have hz : γ.1.1 = 0 := γ.2; linarith⟩,
        by change ¬ γ.1.1 < 0; have hz : γ.1.1 = 0 := γ.2; linarith⟩,
      fun _ ↦ Subtype.ext (Subtype.ext rfl), fun _ ↦ Subtype.ext rfl⟩
      (fun γ ↦ φ γ.1.1 * w γ.1.1)
  rw [← hsplit1, ← hsplit2, hneg'_eq, hzero'_eq, hpos_eq, hneg_eq, hzero_eq]; ring

/-- The zero-multiplicity counting measure of a real-rooted Dirichlet series `Q` has a tempered
Fourier transform represented by a locally finite measure of linear growth (lines 238–250 of
`main.tex`). -/
theorem DirichletSeries.hasFourierMeasureLinearGrowth_zeroMultiplicity
    {Q : DirichletSeries} (hreal : HasOnlyRealZeros (Q : ℂ → ℂ))
    {h : ℝ → ℂ} {h₀Pos h₀Neg : ℂ}
    (hexp : HasLogDerivHalfPlaneExpansion Q h h₀Pos h₀Neg)
    (hgrowth : HasLinearCoeffGrowth h) :
    HasFourierMeasureLinearGrowth {t : ℝ | Q t = 0}
      (fun t : ℝ ↦ (analyticOrderNatAt (Q : ℂ → ℂ) (t : ℂ) : ℂ)) := by
  obtain ⟨ρ, u, A, hρ_locfin, hA0, hu_bound, hρ_linear, hρ_inv_cube_int, hρ_spec⟩ :=
    exists_spectral_measure_linear_growth h₀Pos h₀Neg hgrowth
  let I_cube : ℝ := ∫ ξ : ℝ, (1 + |ξ| ^ 3)⁻¹ ∂ρ
  have hI_cube_nonneg : 0 ≤ I_cube := integral_nonneg fun _ ↦ by positivity
  let T_R : 𝓢(ℝ, ℂ) →L[ℂ] ℂ :=
    SchwartzMap.mkCLMtoNormedSpace (fun φ : 𝓢(ℝ, ℂ) ↦ ∫ ξ : ℝ, φ ξ * u ξ ∂ρ)
      (fun φ ψ ↦ by
        simp only [add_apply, add_mul]; exact integral_add (hρ_spec φ).1 (hρ_spec ψ).1)
      (fun c φ ↦ by simp only [smul_apply, smul_eq_mul, mul_assoc]; exact integral_const_mul c _)
      ⟨{(0, 0), (3, 0)}, 2 * I_cube, by positivity, fun φ ↦ by
        let C_φ : ℝ := SchwartzMap.seminorm ℂ 0 0 φ + SchwartzMap.seminorm ℂ 3 0 φ
        calc ‖∫ ξ : ℝ, φ ξ * u ξ ∂ρ‖
            ≤ ∫ ξ : ℝ, C_φ * (1 + |ξ| ^ 3)⁻¹ ∂ρ :=
              (norm_integral_le_integral_norm _).trans
                (integral_mono (hρ_spec φ).1.norm (hρ_inv_cube_int.const_mul C_φ) fun ξ ↦ by
                  rw [norm_mul]
                  exact (mul_le_mul_of_nonneg_left (hu_bound ξ) (norm_nonneg _)).trans
                    ((mul_one _).trans_le (schwartz_norm_le_inv_pow φ 3 ξ)))
          _ ≤ (2 * I_cube) * (({(0, 0), (3, 0)} : Finset (ℕ × ℕ)).sup
                (schwartzSeminormFamily ℂ ℝ ℂ) φ) := by
              rw [integral_const_mul]; nlinarith [seminorm_sum_le_two_sup φ 3]⟩
  let Λ := {t : ℝ | Q t = 0}
  obtain ⟨B_z, hB_z0, hsum_zero_fn⟩ := summable_zero_multiplicity_of_inv_sq_bound hreal
  have hS_L_sum : ∀ ψ : 𝓢(ℝ, ℂ),
      Summable (fun t : Λ ↦ (analyticOrderNatAt (Q : ℂ → ℂ) (t.1 : ℂ) : ℂ) * ψ t.1) := fun ψ ↦
    (hsum_zero_fn (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
      (fun t ↦ by simpa [sq_abs] using schwartz_norm_le_inv_pow ψ 2 t)).1
  let S_L : 𝓢(ℝ, ℂ) →L[ℂ] ℂ :=
    SchwartzMap.mkCLMtoNormedSpace
      (fun ψ : 𝓢(ℝ, ℂ) ↦ ∑' t : Λ, (analyticOrderNatAt (Q : ℂ → ℂ) (t.1 : ℂ) : ℂ) * ψ t.1)
      (fun ψ₁ ψ₂ ↦ by
        simp only [add_apply, mul_add]; exact (hS_L_sum ψ₁).tsum_add (hS_L_sum ψ₂))
      (fun c ψ ↦ by
        simp only [smul_apply, RingHom.id_apply, smul_eq_mul]; rw [← (hS_L_sum ψ).tsum_mul_left]
        exact tsum_congr fun t ↦ by ring)
      ⟨{(0, 0), (2, 0)}, 2 * B_z, by positivity, fun ψ ↦ by
        let C_ψ : ℝ := SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ 2 0 ψ
        calc ‖∑' t : Λ, (analyticOrderNatAt (Q : ℂ → ℂ) (t.1 : ℂ) : ℂ) * ψ t.1‖
            ≤ B_z * C_ψ := (norm_tsum_le_tsum_norm (hS_L_sum ψ).norm).trans
              (hsum_zero_fn (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
                (fun t ↦ by simpa [sq_abs] using schwartz_norm_le_inv_pow ψ 2 t)).2
          _ ≤ (2 * B_z) * (({(0, 0), (2, 0)} : Finset (ℕ × ℕ)).sup
                (schwartzSeminormFamily ℂ ℝ ℂ) ψ) := by
              nlinarith [seminorm_sum_le_two_sup ψ 2]⟩
  let T_L : 𝓢(ℝ, ℂ) →L[ℂ] ℂ := S_L.comp (SchwartzMap.fourierTransformCLM ℂ)
  have h_all : T_L = T_R := DFunLike.ext' (Continuous.ext_on SchwartzMap.dense_hasCompactSupport
    T_L.continuous T_R.continuous fun φ hcs ↦ by
      have hres := Q.zero_fourier_sum_eq_freq_sum hreal hexp hcs (φ.smooth ⊤)
      change S_L (SchwartzMap.fourierTransformCLM ℂ φ) = ∫ ξ : ℝ, φ ξ * u ξ ∂ρ
      rw [SchwartzMap.fourierTransformCLM_apply]
      change (∑' t : Λ, (analyticOrderNatAt (Q : ℂ → ℂ) (t.1 : ℂ) : ℂ) * (𝓕 φ) t.1) =
        ∫ ξ : ℝ, φ ξ * u ξ ∂ρ
      simp_rw [SchwartzMap.fourier_coe]
      exact (hρ_spec φ).2 ▸ hres.2.2.2)
  refine ⟨ρ, hρ_locfin, u, A, hA0, hu_bound, hρ_linear, fun φ ↦ ⟨?_, ?_⟩⟩
  · simpa [SchwartzMap.fourier_coe] using hS_L_sum (𝓕 φ)
  · have h2 := DFunLike.congr_fun h_all φ
    change S_L (SchwartzMap.fourierTransformCLM ℂ φ) = ∫ ξ : ℝ, φ ξ * u ξ ∂ρ at h2
    rw [SchwartzMap.fourierTransformCLM_apply] at h2
    change (∑' t : Λ, (analyticOrderNatAt (Q : ℂ → ℂ) (t.1 : ℂ) : ℂ) * (𝓕 φ) t.1) =
      ∫ ξ : ℝ, φ ξ * u ξ ∂ρ at h2
    simpa [SchwartzMap.fourier_coe] using h2

/-! ### 3. Boundedness and Finite Range of Zero Multiplicities -/

/-- Every real-rooted Dirichlet series `Q` has uniformly bounded zero multiplicities along
`ℝ`. -/
theorem DirichletSeries.bounded_zeroMultiplicity_of_hasOnlyRealZeros
    {Q : DirichletSeries} (hreal : HasOnlyRealZeros (Q : ℂ → ℂ)) :
    ∃ K : ℕ, ∀ t : ℝ, analyticOrderNatAt (Q : ℂ → ℂ) (t : ℂ) ≤ K := by
  obtain ⟨K, _, hK⟩ := Q.exists_uniform_zero_count_bound hreal
  refine ⟨K, fun t ↦ ?_⟩
  have hfin_nz : ({u : Set.Icc t (t + 1) |
      analyticOrderNatAt (Q : ℂ → ℂ) (u.1 : ℂ) ≠ 0}).Finite :=
    ((ProbabilityTheory.isLocallyFiniteSet_iff.mp
      (Q.isLocallyFiniteSet_zeroSet hreal) (Metric.isBounded_Icc _ _)).preimage
        (Subtype.val_injective (p := fun y : ℝ ↦ y ∈ Set.Icc t (t + 1))).injOn).subset
      fun u hu ↦ ⟨apply_eq_zero_of_analyticOrderNatAt_ne_zero hu, u.2⟩
  have hsum : Summable fun u : Set.Icc t (t + 1) ↦
      analyticOrderNatAt (Q : ℂ → ℂ) (u.1 : ℂ) :=
    summable_of_ne_finset_zero (s := hfin_nz.toFinset) fun u hu ↦ by
      simp only [Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hu; exact hu
  exact (hsum.le_tsum ⟨t, Set.left_mem_Icc.mpr (by linarith)⟩
    fun _ _ ↦ Nat.zero_le _).trans (hK t)

/-- The zero-multiplicity function `t ↦ (analyticOrderNatAt Q t : ℂ)` of a real-rooted Dirichlet
series `Q` takes only finitely many values on `ℝ`. -/
theorem DirichletSeries.finite_range_zeroMultiplicity_of_hasOnlyRealZeros
    {Q : DirichletSeries} (hreal : HasOnlyRealZeros (Q : ℂ → ℂ)) :
    (Set.range fun t : ℝ ↦ (analyticOrderNatAt (Q : ℂ → ℂ) (t : ℂ) : ℂ)).Finite := by
  obtain ⟨K, hK⟩ := Q.bounded_zeroMultiplicity_of_hasOnlyRealZeros hreal
  refine ((Set.finite_Iic K).image (Nat.cast : ℕ → ℂ)).subset ?_
  rintro _ ⟨t, rfl⟩
  exact ⟨analyticOrderNatAt (Q : ℂ → ℂ) (t : ℂ), hK t, rfl⟩

end Papers.arxiv_2411_07190
