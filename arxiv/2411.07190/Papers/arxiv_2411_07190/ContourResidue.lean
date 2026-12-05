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
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Papers.arxiv_2411_07190.MeyerQuasicrystal
public import Papers.arxiv_2411_07190.ZeroDensity

import PaperLib.Analysis.Complex.HardySpace.HalfPlane
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Fourier–Laplace Extension, Rectangular Contour Residue, and Zero-Set Local Finiteness

This module formalizes the entire Fourier–Laplace extension, horizontal Fourier inversion,
rectangular logarithmic-derivative residue formula, and local finiteness of real zero sets from
S. Yu. Favorov, *Application of Meyer's theorem on quasicrystals to exponential polynomials and
Dirichlet series* (`arXiv:2411.07190`, lines 179–245):

1. **Entire Fourier–Laplace extension and rapid horizontal decay**:
   `fourierLaplaceExt`, `differentiable_fourierLaplaceExt`, `fourierLaplaceExt_ofReal`,
   `norm_fourierLaplaceExt_decay`, `norm_fourierLaplaceExt_le_inv_one_add_sq`, and
   `fourierLaplaceExt_horiz_inversion`.
2. **Rectangular contour integral and residue evaluation**:
   `analyticOrderAt_ne_top_of_ne_zero` and `rect_integral_logDeriv_eq_zero_sum`.
3. **Local finiteness and multiplicity summability**:
   `DirichletSeries.isLocallyFiniteSet_zeroSet` and `summable_zero_multiplicity_of_inv_sq_bound`.

## Main declarations

* `Papers.arxiv_2411_07190.fourierLaplaceExt`,
  `Papers.arxiv_2411_07190.fourierLaplaceExt_def`,
  `Papers.arxiv_2411_07190.fourierLaplaceExt_apply`
* `Papers.arxiv_2411_07190.fourierLaplaceExt_ofReal`
* `Papers.arxiv_2411_07190.differentiable_fourierLaplaceExt`
* `Papers.arxiv_2411_07190.norm_fourierLaplaceExt_decay`
* `Papers.arxiv_2411_07190.norm_fourierLaplaceExt_le_inv_one_add_sq`
* `Papers.arxiv_2411_07190.fourierLaplaceExt_horiz_inversion`
* `Papers.arxiv_2411_07190.analyticOrderAt_ne_top_of_ne_zero`
* `Papers.arxiv_2411_07190.rect_integral_logDeriv_eq_zero_sum`
* `Papers.arxiv_2411_07190.DirichletSeries.isLocallyFiniteSet_zeroSet`
* `Papers.arxiv_2411_07190.summable_zero_multiplicity_of_inv_sq_bound`

## Source correspondence

From `main.tex` (`arXiv:2411.07190`):
* `\label{ext}` (lines 185–187): `fourierLaplaceExt`, `differentiable_fourierLaplaceExt`,
  `fourierLaplaceExt_ofReal`
* `\label{gro}` (lines 189–191): `norm_fourierLaplaceExt_decay`,
  `norm_fourierLaplaceExt_le_inv_one_add_sq`
* Line 232: `fourierLaplaceExt_horiz_inversion`
* Contour residue evaluation (lines 211–227): `rect_integral_logDeriv_eq_zero_sum`
* Lines 238–245: `DirichletSeries.isLocallyFiniteSet_zeroSet`,
  `summable_zero_multiplicity_of_inv_sq_bound`

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff FourierTransform Interval RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2411_07190

/-! ### 1. Entire Fourier–Laplace Extension and Rapid Horizontal Decay -/

/-- Entire Fourier–Laplace extension `\Phi(z) = \int_{\mathbb{R}} \varphi(t) e^{-2\pi i z
t}\,dt`. -/
@[expose] def fourierLaplaceExt (φ : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, φ t * Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * z)

/-- Unapplied definitional unfolding for `fourierLaplaceExt`. -/
theorem fourierLaplaceExt_def (φ : ℝ → ℂ) :
    fourierLaplaceExt φ = fun z : ℂ ↦
      ∫ t : ℝ, φ t * Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * z) :=
  rfl

/-- Pointwise evaluation formula for `fourierLaplaceExt`. -/
@[simp] theorem fourierLaplaceExt_apply (φ : ℝ → ℂ) (z : ℂ) :
    fourierLaplaceExt φ z =
      ∫ t : ℝ, φ t * Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * z) :=
  rfl

/-- Along the real axis, `fourierLaplaceExt φ (x : ℂ)` agrees with the Fourier transform
`𝓕 φ x`. -/
theorem fourierLaplaceExt_ofReal (φ : ℝ → ℂ) (x : ℝ) :
    fourierLaplaceExt φ (x : ℂ) = 𝓕 φ x := by
  rw [fourierLaplaceExt_apply, Real.fourier_eq']
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm]
  congr 1; congr 1; push_cast; ring

private lemma exists_radius_tsupport_subset_closedBall {φ : ℝ → ℂ}
    (hcs : HasCompactSupport φ) :
    ∃ R : ℝ, 0 < R ∧ tsupport φ ⊆ Metric.closedBall (0 : ℝ) R := by
  obtain ⟨R₀, hR₀⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  exact ⟨max R₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1),
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))⟩

private lemma exists_radius_tsupport_subset_Ioo {φ : ℝ → ℂ} (hcs : HasCompactSupport φ) :
    ∃ R : ℝ, 0 < R ∧ tsupport φ ⊆ Set.Ioo (-R) R := by
  obtain ⟨R₀, _, hR₀⟩ := exists_radius_tsupport_subset_closedBall hcs
  refine ⟨R₀ + 1, by linarith, fun t ht ↦ ?_⟩
  have hmem := hR₀ ht; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hmem
  exact ⟨by linarith, by linarith⟩

/-- For any compactly supported continuous `φ : ℝ → ℂ`, `fourierLaplaceExt φ` is entire on `ℂ`. -/
theorem differentiable_fourierLaplaceExt {φ : ℝ → ℂ}
    (hcs : HasCompactSupport φ) (hcont : Continuous φ) :
    Differentiable ℂ (fourierLaplaceExt φ) := by
  intro z₀
  obtain ⟨R, hR_pos, hR⟩ := exists_radius_tsupport_subset_closedBall hcs
  let F : ℂ → ℝ → ℂ := fun z t ↦ φ t * Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * z)
  let F' : ℂ → ℝ → ℂ := fun z t ↦
    φ t * (-2 * Real.pi * Complex.I * (t : ℂ)) *
      Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * z)
  let C₀ : ℝ := (2 * Real.pi * R) * Real.exp (2 * Real.pi * R * (‖z₀‖ + 1))
  let bound : ℝ → ℝ := Set.indicator (Metric.closedBall (0 : ℝ) R) (fun t ↦ ‖φ t‖ * C₀)
  have hbound_int : Integrable bound volume := by
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact (hcont.norm.mul continuous_const).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ℝ) R)
  have h_bound : ∀ᵐ t ∂volume, ∀ z ∈ Metric.ball z₀ 1, ‖F' z t‖ ≤ bound t := by
    refine ae_of_all _ fun t z hz ↦ ?_
    by_cases ht : t ∈ Metric.closedBall (0 : ℝ) R
    · dsimp only [bound]; rw [Set.indicator_of_mem ht]
      have htR : |t| ≤ R := by simpa [Real.dist_eq] using ht
      have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
        have hdist : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using hz
        calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
          _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
          _ ≤ ‖z₀‖ + 1 := by linarith
      have him : |z.im| ≤ ‖z₀‖ + 1 := (Complex.abs_im_le_norm z).trans hz_norm
      have hexp_re : (-2 * Real.pi * Complex.I * (t : ℂ) * z).re = 2 * Real.pi * t * z.im := by
        simp [Complex.mul_re, Complex.mul_im]
      have hfactor : ‖-2 * Real.pi * Complex.I * (t : ℂ)‖ ≤ 2 * Real.pi * R := by
        have hnorm : ‖-2 * Real.pi * Complex.I * (t : ℂ)‖ = 2 * Real.pi * |t| := by
          simp [Real.norm_of_nonneg Real.pi_pos.le]
        rw [hnorm]
        exact mul_le_mul_of_nonneg_left htR (by positivity)
      have hexp_le :
          ‖Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * z)‖ ≤
            Real.exp (2 * Real.pi * R * (‖z₀‖ + 1)) := by
        rw [Complex.norm_exp, hexp_re]
        refine Real.exp_le_exp.mpr ?_
        have hprod : t * z.im ≤ R * (‖z₀‖ + 1) := (le_abs_self _).trans
          (by rw [abs_mul]; exact mul_le_mul htR him (abs_nonneg _) hR_pos.le)
        nlinarith [Real.pi_pos]
      dsimp only [F', C₀]; rw [norm_mul, norm_mul, ← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hfactor (norm_nonneg _)) hexp_le
        (norm_nonneg _) (by positivity)
    · dsimp only [bound, F']
      simp [ht, image_eq_zero_of_notMem_tsupport fun hmem ↦ ht (hR hmem)]
  have h_diff : ∀ᵐ t ∂volume, ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (F · t) (F' z t) z := by
    refine ae_of_all _ fun t z _ ↦ ?_
    have hlin : HasDerivAt (fun w : ℂ ↦ -2 * Real.pi * Complex.I * (t : ℂ) * w)
        (-2 * Real.pi * Complex.I * (t : ℂ)) z := by
      simpa using (hasDerivAt_id z).const_mul (-2 * Real.pi * Complex.I * (t : ℂ))
    convert ((Complex.hasDerivAt_exp _).comp z hlin).const_mul (φ t) using 1
    · dsimp only [F]; rfl
    · dsimp only [F']; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Eventually.of_forall fun z ↦ (hcont.mul (by fun_prop)).aestronglyMeasurable)
    ((hcont.mul (by fun_prop)).integrable_of_hasCompactSupport hcs.mul_right)
    (((hcont.mul (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable)
    h_bound hbound_int h_diff).2.differentiableAt

private lemma fourierLaplaceExt_eq_intervalIntegral {φ : ℝ → ℂ} {R : ℝ}
    (hR_pos : 0 < R) (hR : tsupport φ ⊆ Set.Ioo (-R) R) (z : ℂ) :
    fourierLaplaceExt φ z =
      ∫ t in (-R)..R, φ t * Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * z) := by
  rw [fourierLaplaceExt_apply, intervalIntegral.integral_of_le (by linarith)]
  exact (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
    simp [image_eq_zero_of_notMem_tsupport fun hmem ↦
      ht ⟨(hR hmem).1, (hR hmem).2.le⟩]).symm

private lemma contDiff_infty_deriv {φ : ℝ → ℂ} (hsm : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (deriv φ) :=
  (contDiff_infty_iff_deriv.mp hsm).2

private lemma contDiff_infty_iteratedDeriv {φ : ℝ → ℂ} (hsm : ContDiff ℝ ∞ φ) :
    ∀ k : ℕ, ContDiff ℝ ∞ (iteratedDeriv k φ) := by
  intro k; induction k generalizing φ with
  | zero => simpa using hsm
  | succ k ih => rw [iteratedDeriv_succ']; exact ih (contDiff_infty_deriv hsm)

private lemma intervalIntegral_ibp_iteratedDeriv
    {R : ℝ} {c : ℂ} (hc : c ≠ 0) :
    ∀ (k : ℕ) {φ : ℝ → ℂ}, ContDiff ℝ ∞ φ → tsupport φ ⊆ Set.Ioo (-R) R →
      (∫ t in (-R)..R, φ t * Complex.exp (c * (t : ℂ))) =
        (-c⁻¹) ^ k * ∫ t in (-R)..R, iteratedDeriv k φ t * Complex.exp (c * (t : ℂ)) := by
  intro k; induction k with
  | zero => intro φ _ _; simp
  | succ k ih =>
    intro φ hsm hR
    have hvan_neg : φ (-R) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ by linarith [(hR hm).1]
    have hvan_pos : φ R = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ by linarith [(hR hm).2]
    have hu : ∀ t ∈ Set.uIcc (-R) R, HasDerivAt φ (deriv φ t) t := fun t _ ↦
      (hsm.differentiable (by decide)).differentiableAt.hasDerivAt
    have hv : ∀ t ∈ Set.uIcc (-R) R,
        HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ)) / c)
          (Complex.exp (c * (t : ℂ))) t := by
      intro t _; have hlin : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      exact (((Complex.hasDerivAt_exp _).comp t hlin).div_const c).congr_deriv
        (by field_simp [hc])
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      ((contDiff_infty_deriv hsm).continuous.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (c * (t : ℂ))).intervalIntegrable _ _)
    rw [hibp, hvan_pos, hvan_neg]; simp only [zero_mul, sub_self, zero_sub]
    have hpull : (∫ t in (-R)..R, deriv φ t * (Complex.exp (c * (t : ℂ)) / c)) =
        c⁻¹ * ∫ t in (-R)..R, deriv φ t * Complex.exp (c * (t : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hpull, ih (contDiff_infty_deriv hsm) (tsupport_deriv_subset.trans hR)]
    simp_rw [iteratedDeriv_succ']; rw [pow_succ']; ring

/-- Rapid horizontal decay `Φ(x + iy) = O(|x|^{-k})` uniformly for `|y| ≤ η`. -/
theorem norm_fourierLaplaceExt_decay {φ : ℝ → ℂ}
    (hcs : HasCompactSupport φ) (hsm : ContDiff ℝ ∞ φ) (k : ℕ) (η : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x y : ℝ), |y| ≤ η →
      |x| ^ k * ‖fourierLaplaceExt φ ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C := by
  obtain ⟨R, hR_pos, hR⟩ := exists_radius_tsupport_subset_Ioo hcs
  have hsm_k : ContDiff ℝ ∞ (iteratedDeriv k φ) := contDiff_infty_iteratedDeriv hsm k
  let M : ℝ := ∫ t in (-R)..R, ‖iteratedDeriv k φ t‖
  have hM_nonneg : 0 ≤ M :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _
  let C : ℝ := (2 * Real.pi)⁻¹ ^ k * (M * Real.exp (2 * Real.pi * R * η))
  refine ⟨C, by positivity, fun x y hy ↦ ?_⟩
  let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hexp_bound : ∀ t ∈ Set.Icc (-R) R,
      ‖Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * z)‖ ≤
        Real.exp (2 * Real.pi * R * η) := by
    intro t ht
    have htR : |t| ≤ R := abs_le.mpr ⟨ht.1, ht.2⟩
    have hre : (-2 * Real.pi * Complex.I * (t : ℂ) * z).re = 2 * Real.pi * t * y := by
      simp [z, Complex.mul_re, Complex.mul_im]
    rw [Complex.norm_exp, hre]
    refine Real.exp_le_exp.mpr ?_
    have hprod : t * y ≤ R * η := (le_abs_self _).trans
      (by rw [abs_mul]; exact mul_le_mul htR hy (abs_nonneg _) hR_pos.le)
    nlinarith [Real.pi_pos]
  have hint_norm :
      ‖∫ t in (-R)..R, iteratedDeriv k φ t *
          Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * z)‖ ≤
        M * Real.exp (2 * Real.pi * R * η) := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (a := -R) (b := R) (μ := volume)
      (f := fun t : ℝ ↦ iteratedDeriv k φ t *
        Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * z)) (by linarith)
    have h2 : (∫ t in (-R)..R, ‖iteratedDeriv k φ t *
          Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * z)‖) ≤
        ∫ t in (-R)..R, ‖iteratedDeriv k φ t‖ * Real.exp (2 * Real.pi * R * η) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        ((hsm_k.continuous.mul (by fun_prop)).norm.intervalIntegrable _ _)
        ((hsm_k.continuous.norm.mul continuous_const).intervalIntegrable _ _) fun t ht ↦ ?_
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hexp_bound t ht) (norm_nonneg _)
    exact h1.trans (h2.trans_eq (intervalIntegral.integral_mul_const _ _))
  by_cases hx : x = 0
  · subst hx; cases k with
    | zero =>
      dsimp only [z] at hint_norm
      simp only [abs_zero, pow_zero, one_mul, C]
      rw [fourierLaplaceExt_eq_intervalIntegral hR_pos hR]
      simpa [iteratedDeriv_zero] using hint_norm
    | succ k => simp only [abs_zero, zero_pow (Nat.succ_ne_zero k), zero_mul]; positivity
  · let c : ℂ := -2 * Real.pi * Complex.I * z
    have hz_ne : z ≠ 0 := fun h0 ↦ hx (by simpa [z] using congrArg Complex.re h0)
    have hc_ne : c ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) hz_ne
    have hibp := intervalIntegral_ibp_iteratedDeriv hc_ne k hsm hR
    have heq_c : ∀ t : ℝ,
        -2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) =
          c * (t : ℂ) := fun t ↦ by dsimp only [c, z]; ring
    have hint_norm_c :
        ‖∫ t in (-R)..R, iteratedDeriv k φ t * Complex.exp (c * (t : ℂ))‖ ≤
          M * Real.exp (2 * Real.pi * R * η) := by
      simpa only [← heq_c] using hint_norm
    rw [fourierLaplaceExt_eq_intervalIntegral hR_pos hR]; simp_rw [heq_c]
    rw [hibp, norm_mul, norm_pow, norm_neg, norm_inv]
    have hc_norm : 2 * Real.pi * |x| ≤ ‖c‖ := by
      have hz_re : |x| ≤ ‖z‖ := by simpa [z] using Complex.abs_re_le_norm z
      have hc_eq : ‖c‖ = 2 * Real.pi * ‖z‖ := by
        simp [c, Real.norm_of_nonneg Real.pi_pos.le]
      rw [hc_eq]
      exact mul_le_mul_of_nonneg_left hz_re (by positivity)
    have hpow_le : (‖c‖⁻¹) ^ k ≤ (2 * Real.pi)⁻¹ ^ k * (|x| ^ k)⁻¹ := by
      calc (‖c‖⁻¹) ^ k ≤ ((2 * Real.pi * |x|)⁻¹) ^ k :=
            pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _))
              (inv_anti₀ (by positivity) hc_norm) k
        _ = (2 * Real.pi)⁻¹ ^ k * (|x| ^ k)⁻¹ := by rw [mul_inv, mul_pow, inv_pow, inv_pow]
    have hx_pos : 0 < |x| ^ k := pow_pos (abs_pos.mpr hx) k
    calc |x| ^ k *
            ((‖c‖⁻¹) ^ k * ‖∫ t in (-R)..R, iteratedDeriv k φ t * Complex.exp (c * ↑t)‖)
        ≤ |x| ^ k * (((2 * Real.pi)⁻¹ ^ k * (|x| ^ k)⁻¹) *
            (M * Real.exp (2 * Real.pi * R * η))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hpow_le hint_norm_c (norm_nonneg _) (by positivity)) hx_pos.le
      _ = C := by
          dsimp only [C]; rw [← mul_assoc]; congr 1; field_simp [hx_pos.ne']

/-- Uniform inverse-quadratic horizontal decay `‖Φ(x + iy)‖ ≤ C * (1 + x^2)⁻¹` for `|y| ≤ η`. -/
theorem norm_fourierLaplaceExt_le_inv_one_add_sq {φ : ℝ → ℂ}
    (hcs : HasCompactSupport φ) (hsm : ContDiff ℝ ∞ φ) (η : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x y : ℝ), |y| ≤ η →
      ‖fourierLaplaceExt φ ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * (1 + x ^ 2)⁻¹ := by
  obtain ⟨C₀, hC₀, h0⟩ := norm_fourierLaplaceExt_decay hcs hsm 0 η
  obtain ⟨C₂, hC₂, h2⟩ := norm_fourierLaplaceExt_decay hcs hsm 2 η
  refine ⟨C₀ + C₂, by positivity, fun x y hy ↦ ?_⟩
  have hb0 := h0 x y hy; simp only [pow_zero, one_mul] at hb0
  have hb2 := h2 x y hy; simp only [sq_abs] at hb2
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; nlinarith

/-- Horizontal Fourier inversion formula (line 232 of `main.tex`). -/
theorem fourierLaplaceExt_horiz_inversion {φ : ℝ → ℂ}
    (hcs : HasCompactSupport φ) (hsm : ContDiff ℝ ∞ φ) (η γ : ℝ) :
    ∫ x : ℝ, fourierLaplaceExt φ ((x : ℂ) + (η : ℂ) * Complex.I) *
        Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * (x : ℂ)) =
      φ γ * Complex.exp (2 * Real.pi * (γ : ℂ) * (η : ℂ)) := by
  let ψ : ℝ → ℂ := fun t ↦ φ t * Complex.exp (2 * Real.pi * (t : ℂ) * (η : ℂ))
  have hexp_sm :
      ContDiff ℝ ∞ (fun t : ℝ ↦ Complex.exp (2 * (Real.pi : ℂ) * (t : ℂ) * (η : ℂ))) :=
    ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const).cexp
  let Ψ : 𝓢(ℝ, ℂ) := hcs.mul_right.toSchwartzMap (hsm.mul hexp_sm)
  have hfl : ∀ x : ℝ,
      fourierLaplaceExt φ ((x : ℂ) + (η : ℂ) * Complex.I) = 𝓕 (Ψ : ℝ → ℂ) x := fun x ↦ by
    rw [fourierLaplaceExt_apply, Real.fourier_eq']
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
    change φ t *
        Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((x : ℂ) + (η : ℂ) * Complex.I)) =
      Complex.exp (↑(-2 * Real.pi * (x * t)) * Complex.I) * ψ t
    dsimp only [ψ]
    rw [mul_left_comm (Complex.exp _) (φ t), ← Complex.exp_add]
    congr 2
    calc -2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * ((x : ℂ) + (η : ℂ) * Complex.I)
        = -2 * (Real.pi : ℂ) * (x : ℂ) * (t : ℂ) * Complex.I +
            -2 * (Real.pi : ℂ) * (t : ℂ) * (η : ℂ) * (Complex.I * Complex.I) := by ring
      _ = ↑(-2 * Real.pi * (x * t)) * Complex.I +
            2 * (Real.pi : ℂ) * (t : ℂ) * (η : ℂ) := by
          rw [Complex.I_mul_I]; push_cast; ring
  simp_rw [hfl, ← SchwartzMap.fourier_coe]
  have hinv_eq :
      (∫ x : ℝ, ((𝓕 Ψ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x *
          Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * (x : ℂ))) =
        (𝓕⁻ (𝓕 Ψ : 𝓢(ℝ, ℂ))) γ := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm]
    congr 1; congr 1; push_cast; ring
  rw [hinv_eq, FourierTransform.fourierInv_fourier_eq Ψ]; rfl

/-! ### 2. Rectangular Contour Residue Formula -/

private lemma differentiable_deriv_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (deriv f) := fun z ↦ (hf.analyticAt z).deriv.differentiableAt

/-- An entire function `f : ℂ → ℂ` taking at least one nonzero value `f w₀ ≠ 0` has finite
analytic order at every `z₀ : ℂ`. -/
theorem analyticOrderAt_ne_top_of_ne_zero {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {w₀ : ℂ} (hw₀ : f w₀ ≠ 0) (z₀ : ℂ) :
    analyticOrderAt f z₀ ≠ ⊤ := by
  have hf_an : AnalyticOnNhd ℂ f Set.univ := fun z _ ↦ hf.analyticAt z
  intro htop
  rcases hf_an.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with
    h0 | hne
  · exact hw₀ (h0 (Set.mem_univ w₀))
  · have h1 : ∀ᶠ z in 𝓝[≠] z₀, f z ≠ 0 := by
      have hw := mem_codiscreteWithin.mp hne z₀ (Set.mem_univ z₀)
      rw [← Set.compl_eq_univ_sdiff, Filter.disjoint_principal_right, compl_compl] at hw
      exact hw
    have h2 : ∀ᶠ z in 𝓝[≠] z₀, f z = 0 :=
      (analyticOrderAt_eq_top.mp htop).filter_mono nhdsWithin_le_nhds
    obtain ⟨z, hz1, hz2⟩ := (h1.and h2).exists
    exact hz1 hz2

private lemma analyticOrderAt_dslope_ne_top {f : ℂ → ℂ}
    (hf_ne : ∀ w : ℂ, analyticOrderAt f w ≠ ⊤) {s₀ : ℂ} (hf0 : f s₀ = 0) (w : ℂ) :
    analyticOrderAt (dslope f s₀) w ≠ ⊤ := by
  have hf_freq : ∃ᶠ z in 𝓝 w, f z ≠ 0 := by
    simpa [Filter.not_eventually] using mt analyticOrderAt_eq_top.mpr (hf_ne w)
  rw [ne_eq, analyticOrderAt_eq_top]
  intro hloc
  obtain ⟨z, hfz, hd0⟩ := (hf_freq.and_eventually hloc).exists
  have hzs : z ≠ s₀ := fun h ↦ hfz (h ▸ hf0)
  rw [dslope_of_ne _ hzs, slope_def_field, hf0, sub_zero] at hd0
  exact hfz ((div_eq_zero_iff.mp hd0).resolve_right (sub_ne_zero.mpr hzs))

private lemma analyticOrderNatAt_dslope_of_ne {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf_ne : ∀ w : ℂ, analyticOrderAt f w ≠ ⊤) {s₀ : ℂ} (hf0 : f s₀ = 0)
    {w : ℂ} (hw : w ≠ s₀) :
    analyticOrderNatAt (dslope f s₀) w = analyticOrderNatAt f w := by
  obtain ⟨g, hg, hg0, hfg⟩ := ((hf.analyticAt w).analyticOrderNatAt_eq_iff (hf_ne w)).mp rfl
  have hd_an : AnalyticAt ℂ (dslope f s₀) w := (hf.analyticAt w).dslope s₀
  have hd_ne : analyticOrderAt (dslope f s₀) w ≠ ⊤ := analyticOrderAt_dslope_ne_top hf_ne hf0 w
  refine (hd_an.analyticOrderNatAt_eq_iff hd_ne).mpr ⟨fun z ↦ (z - s₀)⁻¹ * g z, ?_, ?_, ?_⟩
  · exact ((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hw)).mul hg
  · exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hw)) hg0
  · filter_upwards [hfg, eventually_ne_nhds hw] with z hfz hzs
    rw [dslope_of_ne _ hzs, slope_def_field, hf0, sub_zero, hfz]
    simp only [smul_eq_mul]; ring

private lemma analyticOrderNatAt_dslope_self {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {s₀ : ℂ} (hf_ne : analyticOrderAt f s₀ ≠ ⊤) (hf0 : f s₀ = 0) :
    analyticOrderNatAt f s₀ = analyticOrderNatAt (dslope f s₀) s₀ + 1 := by
  have hord_ne0 : analyticOrderAt f s₀ ≠ 0 := (hf.analyticAt s₀).analyticOrderAt_ne_zero.mpr hf0
  have hnat_ne0 : analyticOrderNatAt f s₀ ≠ 0 := fun h0 ↦ hord_ne0 (by
    rw [← Nat.cast_analyticOrderNatAt hf_ne, h0, Nat.cast_zero])
  set m : ℕ := analyticOrderNatAt f s₀ - 1
  have hm : analyticOrderNatAt f s₀ = m + 1 :=
    (Nat.sub_add_cancel (Nat.pos_of_ne_zero hnat_ne0)).symm
  obtain ⟨g, hg, hg0, hfg⟩ := ((hf.analyticAt s₀).analyticOrderNatAt_eq_iff hf_ne).mp hm
  have hd_an : AnalyticAt ℂ (dslope f s₀) s₀ := (hf.analyticAt s₀).dslope s₀
  have hne_all : ∃ w₀ : ℂ, f w₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hf_ne (analyticOrderAt_eq_top.mpr (Eventually.of_forall hall))
  obtain ⟨w₀, hw₀⟩ := hne_all
  have hd_ne : analyticOrderAt (dslope f s₀) s₀ ≠ ⊤ :=
    analyticOrderAt_dslope_ne_top (analyticOrderAt_ne_top_of_ne_zero hf hw₀) hf0 s₀
  have hev_nhdsWithin : dslope f s₀ =ᶠ[𝓝[≠] s₀] fun z ↦ (z - s₀) ^ m • g z := by
    filter_upwards [hfg.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hfz hzs
    have hzs' : z ≠ s₀ := hzs
    rw [dslope_of_ne _ hzs', slope_def_field, hf0, sub_zero, hfz]
    simp only [smul_eq_mul, pow_succ']
    field_simp [sub_ne_zero.mpr hzs']
  have hev_nhds : ∀ᶠ z in 𝓝 s₀, dslope f s₀ z = (z - s₀) ^ m • g z := by
    have : (𝓝[≠] s₀).NeBot := inferInstance
    have hval : dslope f s₀ s₀ = (s₀ - s₀) ^ m • g s₀ :=
      tendsto_nhds_unique (hd_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (((((continuous_id.sub continuous_const).pow m).continuousAt.smul
          hg.continuousAt).tendsto.mono_left nhdsWithin_le_nhds).congr' hev_nhdsWithin.symm)
    rw [eventuallyEq_nhdsWithin_iff] at hev_nhdsWithin
    filter_upwards [hev_nhdsWithin] with z hz
    by_cases hzs : z = s₀
    · rw [hzs, hval]
    · simp [hzs, hz]
  have hd_ord : analyticOrderNatAt (dslope f s₀) s₀ = m :=
    (hd_an.analyticOrderNatAt_eq_iff hd_ne).mpr ⟨g, hg, hg0, hev_nhds⟩
  omega

private lemma dslope_ne_zero_and_deriv_div {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {s₀ z : ℂ} (hf0 : f s₀ = 0) (hzs : z ≠ s₀) (hfz : f z ≠ 0) :
    dslope f s₀ z ≠ 0 ∧
      deriv f z / f z = (z - s₀)⁻¹ + deriv (dslope f s₀) z / dslope f s₀ z := by
  have hprod : ∀ w : ℂ, f w = (w - s₀) * dslope f s₀ w := fun w ↦ by
    simpa [smul_eq_mul] using (sub_smul_dslope_of_zero hf0 w).symm
  have hd_ne : dslope f s₀ z ≠ 0 := fun h0 ↦ hfz (by rw [hprod z, h0, mul_zero])
  have hderiv_f : deriv f z = dslope f s₀ z + (z - s₀) * deriv (dslope f s₀) z := by
    have h1 : HasDerivAt (fun w : ℂ ↦ w - s₀) 1 z := (hasDerivAt_id z).sub_const s₀
    have h2 : HasDerivAt (dslope f s₀) (deriv (dslope f s₀) z) z :=
      ((hf.analyticAt z).dslope s₀).differentiableAt.hasDerivAt
    have heq : f = (fun w : ℂ ↦ w - s₀) * dslope f s₀ := funext hprod
    calc deriv f z = deriv ((fun w : ℂ ↦ w - s₀) * dslope f s₀) z :=
          congrArg (fun g ↦ deriv g z) heq
      _ = dslope f s₀ z + (z - s₀) * deriv (dslope f s₀) z := by
          rw [(h1.mul h2).deriv, one_mul]
  refine ⟨hd_ne, ?_⟩
  rw [hderiv_f, hprod z]
  have hsub_ne : z - s₀ ≠ 0 := sub_ne_zero.mpr hzs
  field_simp [hsub_ne, hd_ne]

private lemma intervalIntegral_logDeriv_split {Φ f : ℂ → ℂ} {γ : ℝ → ℂ} {s₀ : ℂ} {u v : ℝ}
    (hΦ : Differentiable ℂ Φ) (hf : Differentiable ℂ f) (hf0 : f s₀ = 0)
    (hγ : Continuous γ) (hne : ∀ t ∈ Set.uIcc u v, γ t ≠ s₀ ∧ f (γ t) ≠ 0) :
    (∫ t in u..v, Φ (γ t) * (deriv f (γ t) / f (γ t))) =
      (∫ t in u..v, (γ t - s₀)⁻¹ • Φ (γ t)) +
        (∫ t in u..v, Φ (γ t) * (deriv (dslope f s₀) (γ t) / dslope f s₀ (γ t))) := by
  let f₁ : ℂ → ℂ := dslope f s₀
  have hf₁_diff : Differentiable ℂ f₁ := fun z ↦ ((hf.analyticAt z).dslope s₀).differentiableAt
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ (γ t - s₀)⁻¹ • Φ (γ t)) volume u v :=
    (((hγ.sub continuous_const).continuousOn.inv₀ fun t ht h0 ↦
      (hne t ht).1 (sub_eq_zero.mp h0)).smul
        (hΦ.continuous.comp hγ).continuousOn).intervalIntegrable
  have hi2 : IntervalIntegrable
      (fun t : ℝ ↦ Φ (γ t) * (deriv f₁ (γ t) / f₁ (γ t))) volume u v :=
    ((hΦ.continuous.comp hγ).continuousOn.mul
      (((differentiable_deriv_of_differentiable hf₁_diff).continuous.comp hγ).continuousOn.div
        (hf₁_diff.continuous.comp hγ).continuousOn fun t ht ↦
          (dslope_ne_zero_and_deriv_div hf hf0 (hne t ht).1 (hne t ht).2).1)).intervalIntegrable
  rw [← intervalIntegral.integral_add hi1 hi2]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [smul_eq_mul, (dslope_ne_zero_and_deriv_div hf hf0 (hne t ht).1 (hne t ht).2).2]; ring

/-- Rectangular boundary contour integral of `Φ(z) * (f'(z) / f(z))` equals `2πi` times the
multiplicity-weighted sum of `Φ(t)` over the zeros `t ∈ Z ⊆ (a, b)` of a real-rooted entire
function `f`. -/
theorem rect_integral_logDeriv_eq_zero_sum
    {Φ : ℂ → ℂ} (hΦ : Differentiable ℂ Φ)
    {a b η : ℝ} (hab : a < b) (hη : 0 < η)
    {Z : Finset ℝ} (hZ : ∀ t ∈ Z, t ∈ Set.Ioo a b) :
    ∀ (N : ℕ) (f : ℂ → ℂ),
      Differentiable ℂ f →
      HasOnlyRealZeros f →
      (∀ w : ℂ, analyticOrderAt f w ≠ ⊤) →
      (∀ y : ℝ, |y| ≤ η → f ((a : ℂ) + (y : ℂ) * Complex.I) ≠ 0) →
      (∀ y : ℝ, |y| ≤ η → f ((b : ℂ) + (y : ℂ) * Complex.I) ≠ 0) →
      (∀ t ∈ Set.Icc a b, f (t : ℂ) = 0 → t ∈ Z) →
      (∑ t ∈ Z, analyticOrderNatAt f (t : ℂ)) = N →
      (∫ x : ℝ in a..b, Φ ((x : ℂ) + ((-η : ℝ) : ℂ) * Complex.I) *
          (deriv f ((x : ℂ) + ((-η : ℝ) : ℂ) * Complex.I) /
            f ((x : ℂ) + ((-η : ℝ) : ℂ) * Complex.I))) -
        (∫ x : ℝ in a..b, Φ ((x : ℂ) + (η : ℂ) * Complex.I) *
          (deriv f ((x : ℂ) + (η : ℂ) * Complex.I) /
            f ((x : ℂ) + (η : ℂ) * Complex.I))) +
        Complex.I * (∫ y : ℝ in (-η)..η, Φ ((b : ℂ) + (y : ℂ) * Complex.I) *
          (deriv f ((b : ℂ) + (y : ℂ) * Complex.I) /
            f ((b : ℂ) + (y : ℂ) * Complex.I))) -
        Complex.I * (∫ y : ℝ in (-η)..η, Φ ((a : ℂ) + (y : ℂ) * Complex.I) *
          (deriv f ((a : ℂ) + (y : ℂ) * Complex.I) /
            f ((a : ℂ) + (y : ℂ) * Complex.I))) =
        2 * Real.pi * Complex.I *
          ∑ t ∈ Z, (analyticOrderNatAt f (t : ℂ) : ℂ) * Φ (t : ℂ) := by
  intro N; induction N with
  | zero =>
    intro f hf hreal hf_ne _ _ hzeros_sub hN0
    have hno_zero : ∀ z ∈ (Set.uIcc a b ×ℂ Set.uIcc (-η) η), f z ≠ 0 := by
      intro z hz hfz
      have hz_eq : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hreal z hfz]
      rw [uIcc_of_le hab.le, uIcc_of_le (by linarith)] at hz
      have hsum0 := Finset.sum_eq_zero_iff.mp hN0 z.re (hzeros_sub z.re hz.1 (hz_eq ▸ hfz))
      exact ((hf.analyticAt _).analyticOrderAt_ne_zero.mpr (hz_eq ▸ hfz))
        (by rw [← Nat.cast_analyticOrderNatAt (hf_ne _), hsum0, Nat.cast_zero])
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (fun z ↦ Φ z * (deriv f z / f z)) ⟨a, -η⟩ ⟨b, η⟩ fun z hz ↦
      ((hΦ z).mul (((differentiable_deriv_of_differentiable hf) z).div
        (hf z) (hno_zero z hz))).differentiableWithinAt
    rw [Finset.sum_eq_zero fun t ht ↦ by simp [Finset.sum_eq_zero_iff.mp hN0 t ht], mul_zero]
    simpa [smul_eq_mul] using hcauchy
  | succ N ih =>
    intro f hf hreal hf_ne hfa hfb hzeros_sub hN
    obtain ⟨t₀, ht₀Z, ht₀_ord⟩ : ∃ t₀ ∈ Z, analyticOrderNatAt f (t₀ : ℂ) ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : ∑ t ∈ Z, analyticOrderNatAt f (t : ℂ) = 0 := Finset.sum_eq_zero hall
      omega
    have hf_t₀ : f (t₀ : ℂ) = 0 := apply_eq_zero_of_analyticOrderNatAt_ne_zero ht₀_ord
    let s₀ : ℂ := (t₀ : ℂ)
    let f₁ : ℂ → ℂ := dslope f s₀
    have hf₁_zero_imp : ∀ w : ℂ, f₁ w = 0 → f w = 0 := fun w h0 ↦ by
      have hp := sub_smul_dslope_of_zero hf_t₀ w
      rw [smul_eq_mul, show dslope f s₀ w = f₁ w from rfl, h0, mul_zero] at hp; exact hp.symm
    have hf₁_diff : Differentiable ℂ f₁ := fun z ↦ ((hf.analyticAt z).dslope s₀).differentiableAt
    have herase_ord : ∀ t ∈ Z.erase t₀,
        analyticOrderNatAt f₁ (t : ℂ) = analyticOrderNatAt f (t : ℂ) :=
      fun t ht ↦ analyticOrderNatAt_dslope_of_ne hf hf_ne hf_t₀
        (Complex.ofReal_injective.ne (Finset.ne_of_mem_erase ht))
    have hself : analyticOrderNatAt f (t₀ : ℂ) = analyticOrderNatAt f₁ (t₀ : ℂ) + 1 :=
      analyticOrderNatAt_dslope_self hf (hf_ne s₀) hf_t₀
    have hN₁ : (∑ t ∈ Z, analyticOrderNatAt f₁ (t : ℂ)) = N := by
      have hsplit_f := (Finset.add_sum_erase Z (fun t ↦ analyticOrderNatAt f (t : ℂ)) ht₀Z).symm
      have hsplit_f₁ :=
        (Finset.add_sum_erase Z (fun t ↦ analyticOrderNatAt f₁ (t : ℂ)) ht₀Z).symm
      have herase_eq : ∑ t ∈ Z.erase t₀, analyticOrderNatAt f₁ (t : ℂ) =
          ∑ t ∈ Z.erase t₀, analyticOrderNatAt f (t : ℂ) := Finset.sum_congr rfl herase_ord
      omega
    have hIH := ih f₁ hf₁_diff (fun z hz ↦ hreal z (hf₁_zero_imp z hz))
      (analyticOrderAt_dslope_ne_top hf_ne hf_t₀)
      (fun y hy h0 ↦ hfa y hy (hf₁_zero_imp _ h0))
      (fun y hy h0 ↦ hfb y hy (hf₁_zero_imp _ h0))
      (fun t ht h0 ↦ hzeros_sub t ht (hf₁_zero_imp _ h0)) hN₁
    have ht₀_ioo := hZ t₀ ht₀Z
    have hcauchy_pole := Complex.integral_boundary_rect_sub_inv_smul (F := Φ)
      (a := a) (b := b) (c := -η) (d := η) (s₀ := s₀)
      (by simpa [s₀] using ht₀_ioo.1) (by simpa [s₀] using ht₀_ioo.2)
      (by simpa [s₀] using neg_lt_zero.mpr hη) (by simpa [s₀] using hη) fun z _ ↦ hΦ z
    simp only [smul_eq_mul] at hcauchy_pole
    dsimp only [s₀] at hcauchy_pole
    have hbot := intervalIntegral_logDeriv_split hΦ hf hf_t₀ (u := a) (v := b)
      (γ := fun x : ℝ ↦ (x : ℂ) + ((-η : ℝ) : ℂ) * Complex.I)
      (continuous_ofReal.add continuous_const) fun x _ ↦
      ⟨fun h0 ↦ hη.ne' (by simpa [s₀] using congrArg Complex.im h0),
       fun h0 ↦ hη.ne' (by simpa using hreal _ h0)⟩
    have htop := intervalIntegral_logDeriv_split hΦ hf hf_t₀ (u := a) (v := b)
      (γ := fun x : ℝ ↦ (x : ℂ) + (η : ℂ) * Complex.I)
      (continuous_ofReal.add continuous_const) fun x _ ↦
      ⟨fun h0 ↦ hη.ne' (by simpa [s₀] using congrArg Complex.im h0),
       fun h0 ↦ hη.ne' (by simpa using hreal _ h0)⟩
    have hright := intervalIntegral_logDeriv_split hΦ hf hf_t₀ (u := -η) (v := η)
      (γ := fun y : ℝ ↦ (b : ℂ) + (y : ℂ) * Complex.I)
      (continuous_const.add (continuous_ofReal.mul continuous_const)) fun y hy ↦ by
        rw [uIcc_of_le (by linarith)] at hy
        exact ⟨fun h0 ↦ ht₀_ioo.2.ne' (by simpa [s₀] using congrArg Complex.re h0),
               hfb y (abs_le.mpr hy)⟩
    have hleft := intervalIntegral_logDeriv_split hΦ hf hf_t₀ (u := -η) (v := η)
      (γ := fun y : ℝ ↦ (a : ℂ) + (y : ℂ) * Complex.I)
      (continuous_const.add (continuous_ofReal.mul continuous_const)) fun y hy ↦ by
        rw [uIcc_of_le (by linarith)] at hy
        exact ⟨fun h0 ↦ ht₀_ioo.1.ne (by simpa [s₀] using congrArg Complex.re h0),
               hfa y (abs_le.mpr hy)⟩
    have hsum_split :
        (∑ t ∈ Z, (analyticOrderNatAt f (t : ℂ) : ℂ) * Φ (t : ℂ)) =
          Φ s₀ + ∑ t ∈ Z, (analyticOrderNatAt f₁ (t : ℂ) : ℂ) * Φ (t : ℂ) := by
      rw [← Finset.add_sum_erase Z
          (fun t ↦ (analyticOrderNatAt f (t : ℂ) : ℂ) * Φ (t : ℂ)) ht₀Z,
        ← Finset.add_sum_erase Z
          (fun t ↦ (analyticOrderNatAt f₁ (t : ℂ) : ℂ) * Φ (t : ℂ)) ht₀Z,
        Finset.sum_congr rfl fun t ht ↦ by rw [← herase_ord t ht], hself]
      push_cast; dsimp only [s₀]; ring
    have hrhs :
        2 * (Real.pi : ℂ) * Complex.I *
            (Φ ↑t₀ + ∑ t ∈ Z, (analyticOrderNatAt f₁ (t : ℂ) : ℂ) * Φ (t : ℂ)) =
          2 * Real.pi * Complex.I * Φ ↑t₀ +
            2 * Real.pi * Complex.I *
              ∑ t ∈ Z, (analyticOrderNatAt f₁ (t : ℂ) : ℂ) * Φ (t : ℂ) := by
      ring
    simp only [smul_eq_mul] at hbot htop hright hleft
    rw [hbot, htop, hright, hleft, hsum_split, hrhs, ← hcauchy_pole, ← hIH]
    ring

/-! ### 3. Local Finiteness of Zeros and Multiplicity Summability -/

/-- The real zero set `{t : ℝ | Q t = 0}` of a real-rooted Dirichlet series `Q`
is locally finite. -/
theorem DirichletSeries.isLocallyFiniteSet_zeroSet
    {Q : DirichletSeries} (hreal : HasOnlyRealZeros (Q : ℂ → ℂ)) :
    ProbabilityTheory.IsLocallyFiniteSet {t : ℝ | Q t = 0} := by
  rw [ProbabilityTheory.isLocallyFiniteSet_iff]
  intro Λ hΛb
  obtain ⟨R, hR⟩ := hΛb.subset_closedBall (0 : ℝ)
  let S : Set ℂ := {z ∈ Metric.closedBall (0 : ℂ) R | (Q : ℂ → ℂ) z = 0}
  have hS_comp : IsCompact S := (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
    (isClosed_closedBall.inter (isClosed_eq Q.differentiable.continuous continuous_const))
    (Set.sep_subset _ _)
  have hf_an : AnalyticOnNhd ℂ (Q : ℂ → ℂ) Set.univ :=
    fun w _ ↦ Q.differentiable.analyticAt w
  have hS_disc : DiscreteTopology S := by
    rw [discreteTopology_iff_isOpen_singleton]; rintro ⟨z, hz⟩
    have hev : ∀ᶠ w in 𝓝[≠] z, (Q : ℂ → ℂ) w ≠ 0 := by
      rcases hf_an.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with
        h0 | hne
      · exact False.elim (hreal.apply_I_ne_zero (h0 (Set.mem_univ Complex.I)))
      · have hw := mem_codiscreteWithin.mp hne z (Set.mem_univ z)
        rw [← Set.compl_eq_univ_sdiff, Filter.disjoint_principal_right, compl_compl] at hw
        exact hw
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε, hball⟩ := hev
    rw [isOpen_induced_iff]; refine ⟨Metric.ball z ε, Metric.isOpen_ball, ?_⟩
    ext ⟨w, hw⟩ : 1
    simp only [Set.mem_preimage, Metric.mem_ball, Set.mem_singleton_iff, Subtype.mk.injEq]
    exact ⟨fun hd ↦ by by_contra hne; exact hball hd hne hw.2, fun h ↦ by simp [h, hε]⟩
  have hS_fin : Finite S :=
    (hS_comp.finite (isDiscrete_iff_discreteTopology.mpr hS_disc)).to_subtype
  let emb : ↥({t : ℝ | Q t = 0} ∩ Λ) → S := fun t ↦
    ⟨(t.1 : ℂ), ⟨by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR t.2.2, t.2.1⟩⟩
  exact @Finite.of_injective _ _ hS_fin emb fun _ _ h ↦
    Subtype.ext (Complex.ofReal_injective (congrArg Subtype.val h))

private lemma finset_sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : (∑ x ∈ t a ∪ s.biUnion t, f x) ≤
        (∑ x ∈ t a, f x) + ∑ x ∈ s.biUnion t, f x := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ ↦ hf x
      linarith
    linarith

private lemma summable_one_div_one_add_int_sq :
    Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2)⁻¹ := by
  have hnat : Summable fun k : ℕ ↦ (1 + (k : ℝ) ^ 2)⁻¹ := by
    have hshift : Summable fun k : ℕ ↦ 2 * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
      ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)).mul_left 2
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hshift
    have hk : (((k + 1 : ℕ) : ℝ) ^ 2) ≤ 2 * (1 + (k : ℝ) ^ 2) := by
      push_cast; nlinarith [sq_nonneg ((k : ℝ) - 1)]
    calc (1 + (k : ℝ) ^ 2)⁻¹
        ≤ ((((k + 1 : ℕ) : ℝ) ^ 2) / 2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
      _ = 2 * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by rw [inv_div, div_eq_mul_inv]
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, by simpa using hnat⟩

/-- Uniform summability and `l¹` bound for zero multiplicities weighted by any function
`g : ℝ → ℂ` satisfying `‖g t‖ ≤ C * (1 + t ^ 2)⁻¹`. -/
theorem summable_zero_multiplicity_of_inv_sq_bound
    {Q : DirichletSeries} (hreal : HasOnlyRealZeros (Q : ℂ → ℂ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {g : ℝ → ℂ} {C : ℝ}, 0 ≤ C →
      (∀ t : ℝ, ‖g t‖ ≤ C * (1 + t ^ 2)⁻¹) →
      Summable (fun t : {t : ℝ | Q t = 0} ↦
        (analyticOrderNatAt (Q : ℂ → ℂ) (t.1 : ℂ) : ℂ) * g t.1) ∧
      (∑' t : {t : ℝ | Q t = 0},
        ‖(analyticOrderNatAt (Q : ℂ → ℂ) (t.1 : ℂ) : ℂ) * g t.1‖) ≤ B * C := by
  obtain ⟨K, _, hK⟩ := Q.exists_uniform_zero_count_bound hreal
  let S_int : ℝ := ∑' n : ℤ, (1 + (n : ℝ) ^ 2)⁻¹
  have hS_nonneg : 0 ≤ S_int := tsum_nonneg fun _ ↦ by positivity
  refine ⟨3 * (K : ℝ) * S_int, by positivity, fun {g C} hC hg ↦ ?_⟩
  let Λ := {t : ℝ | Q t = 0}
  let block : ℤ → Set Λ := fun n ↦ {t : Λ | (n : ℝ) ≤ t.1 ∧ t.1 ≤ (n : ℝ) + 1}
  have hblock_fin : ∀ n : ℤ, (block n).Finite := fun n ↦
    ((ProbabilityTheory.isLocallyFiniteSet_iff.mp
      (Q.isLocallyFiniteSet_zeroSet hreal) (Metric.isBounded_Icc _ _)).preimage
        Subtype.val_injective.injOn).subset fun t ht ↦ ⟨t.2, ht⟩
  have hblock_bound : ∀ n : ℤ,
      (∑ t ∈ (hblock_fin n).toFinset,
        ‖(analyticOrderNatAt (Q : ℂ → ℂ) (t.1 : ℂ) : ℂ) * g t.1‖) ≤
        3 * (K : ℝ) * C * (1 + (n : ℝ) ^ 2)⁻¹ := by
    intro n
    have hpt : ∀ t ∈ (hblock_fin n).toFinset,
        ‖(analyticOrderNatAt (Q : ℂ → ℂ) (t.1 : ℂ) : ℂ) * g t.1‖ ≤
          (analyticOrderNatAt (Q : ℂ → ℂ) (t.1 : ℂ) : ℝ) * (3 * C * (1 + (n : ℝ) ^ 2)⁻¹) := by
      intro t ht; rw [Finite.mem_toFinset] at ht
      have hnt : 1 + (n : ℝ) ^ 2 ≤ 3 * (1 + t.1 ^ 2) := by
        have h1 : (n : ℝ) ≤ t.1 := ht.1; have h2 : t.1 ≤ (n : ℝ) + 1 := ht.2
        nlinarith [sq_nonneg ((n : ℝ) - t.1), sq_nonneg (t.1 + 1)]
      have hinv : (1 + t.1 ^ 2)⁻¹ ≤ 3 * (1 + (n : ℝ) ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
        linarith
      rw [norm_mul, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ((hg t.1).trans ?_) (Nat.cast_nonneg _)
      exact (mul_le_mul_of_nonneg_left hinv hC).trans_eq (by ring)
    let emb : (hblock_fin n).toFinset ↪ Set.Icc (n : ℝ) ((n : ℝ) + 1) :=
      ⟨fun t ↦ ⟨t.1.1, (Finite.mem_toFinset (hblock_fin n)).mp t.2⟩,
       fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))⟩
    have hunit_sum :
        Summable fun u : Set.Icc (n : ℝ) ((n : ℝ) + 1) ↦
          analyticOrderNatAt (Q : ℂ → ℂ) (u.1 : ℂ) := by
      have hfin_nz : ({u : Set.Icc (n : ℝ) ((n : ℝ) + 1) |
          analyticOrderNatAt (Q : ℂ → ℂ) (u.1 : ℂ) ≠ 0}).Finite :=
        ((ProbabilityTheory.isLocallyFiniteSet_iff.mp
          (Q.isLocallyFiniteSet_zeroSet hreal) (Metric.isBounded_Icc _ _)).preimage
            (Subtype.val_injective (p := fun y : ℝ ↦
              y ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1))).injOn).subset
          fun u hu ↦ ⟨apply_eq_zero_of_analyticOrderNatAt_ne_zero hu, u.2⟩
      exact summable_of_ne_finset_zero (s := hfin_nz.toFinset) fun u hu ↦ by
        simp only [Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hu; exact hu
    have hord_sum :
        (∑ t ∈ (hblock_fin n).toFinset, (analyticOrderNatAt (Q : ℂ → ℂ) (t.1 : ℂ) : ℝ)) ≤ K := by
      exact_mod_cast (calc
        (∑ t ∈ (hblock_fin n).toFinset, analyticOrderNatAt (Q : ℂ → ℂ) (t.1 : ℂ))
            = ∑ u ∈ Finset.univ.map emb, analyticOrderNatAt (Q : ℂ → ℂ) (u.1 : ℂ) := by
                rw [Finset.sum_map, ← Finset.sum_coe_sort (hblock_fin n).toFinset]; rfl
        _ ≤ ∑' u : Set.Icc (n : ℝ) ((n : ℝ) + 1), analyticOrderNatAt (Q : ℂ → ℂ) (u.1 : ℂ) :=
                hunit_sum.sum_le_tsum _ fun _ _ ↦ Nat.zero_le _
        _ ≤ K := hK (n : ℝ))
    calc (∑ t ∈ (hblock_fin n).toFinset,
          ‖(analyticOrderNatAt (Q : ℂ → ℂ) (t.1 : ℂ) : ℂ) * g t.1‖)
        ≤ (∑ t ∈ (hblock_fin n).toFinset, (analyticOrderNatAt (Q : ℂ → ℂ) (t.1 : ℂ) : ℝ)) *
            (3 * C * (1 + (n : ℝ) ^ 2)⁻¹) :=
          (Finset.sum_le_sum hpt).trans_eq (Finset.sum_mul _ _ _).symm
      _ ≤ 3 * (K : ℝ) * C * (1 + (n : ℝ) ^ 2)⁻¹ := by
          nlinarith [mul_nonneg hC (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 1 + (n : ℝ) ^ 2))]
  have hfin_le : ∀ s : Finset Λ,
      (∑ t ∈ s, ‖(analyticOrderNatAt (Q : ℂ → ℂ) (t.1 : ℂ) : ℂ) * g t.1‖) ≤
        3 * (K : ℝ) * S_int * C := by
    intro s
    let N₀ : ℕ := s.sup (fun t : Λ ↦ Int.natAbs ⌊t.1⌋ + 2)
    let I_int : Finset ℤ := Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)
    have hs_cov : s ⊆ I_int.biUnion (fun n ↦ (hblock_fin n).toFinset) := by
      intro t ht; rw [Finset.mem_biUnion]
      refine ⟨⌊t.1⌋, ?_, ?_⟩
      · rw [Finset.mem_Icc]
        have habs : |(⌊t.1⌋ : ℝ)| ≤ (N₀ : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs]
          exact_mod_cast (Nat.le_add_right _ 2).trans
            (Finset.le_sup (f := fun u : Λ ↦ Int.natAbs ⌊u.1⌋ + 2) ht)
        exact ⟨by exact_mod_cast (abs_le.mp habs).1, by exact_mod_cast (abs_le.mp habs).2⟩
      · rw [Finite.mem_toFinset]; exact ⟨Int.floor_le t.1, (Int.lt_floor_add_one t.1).le⟩
    calc ∑ t ∈ s, ‖(analyticOrderNatAt (Q : ℂ → ℂ) (t.1 : ℂ) : ℂ) * g t.1‖
        ≤ ∑ n ∈ I_int, ∑ t ∈ (hblock_fin n).toFinset,
            ‖(analyticOrderNatAt (Q : ℂ → ℂ) (t.1 : ℂ) : ℂ) * g t.1‖ :=
          (Finset.sum_le_sum_of_subset_of_nonneg hs_cov fun _ _ _ ↦ norm_nonneg _).trans
            (finset_sum_biUnion_le_of_nonneg I_int _ fun _ ↦ norm_nonneg _)
      _ ≤ ∑' n : ℤ, 3 * (K : ℝ) * C * (1 + (n : ℝ) ^ 2)⁻¹ :=
          (Finset.sum_le_sum fun n _ ↦ hblock_bound n).trans
            (Summable.sum_le_tsum I_int (fun _ _ ↦ by positivity)
              (summable_one_div_one_add_int_sq.mul_left _))
      _ = 3 * (K : ℝ) * S_int * C := by rw [tsum_mul_left]; ring
  have hnorm_sum : Summable fun t : Λ ↦
      ‖(analyticOrderNatAt (Q : ℂ → ℂ) (t.1 : ℂ) : ℂ) * g t.1‖ :=
    summable_of_sum_le (fun _ ↦ norm_nonneg _) hfin_le
  exact ⟨hnorm_sum.of_norm, Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) hfin_le⟩

end Papers.arxiv_2411_07190
