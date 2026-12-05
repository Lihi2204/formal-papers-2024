module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boyong Long, "Some coefficient estimates on
   complex valued kernel $\alpha$-harmonic mappings", arXiv:2401.10434v1,
   https://arxiv.org/abs/2401.10434v1, DOI: https://doi.org/10.1007/s00605-026-02245-8. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10434.Kernel

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Representation Theorem for Complex-Valued Kernel $\alpha$-Harmonic Mappings

This module proves Theorem 1.1 of Olofsson--Wittsten (2013) as formulated in Section 1 of Boyong
Long, *"Some coefficient estimates on complex valued kernel $\alpha$-harmonic mappings"*
(`arXiv:2401.10434`), together with smoothness, coefficient formulas, and uniqueness:

- Smoothness (`ContDiffOn ℝ ⊤`) of the kernel integrand, the kernel terms
  $P_{\alpha,k+1}(\|z\|^2)\bar{z}^{k+1}$, and the Wirtinger PDE identity
  $\partial_{\bar z}(P_{\alpha,k+1}(\|z\|^2)\bar{z}^{k+1}) = (1-\|z\|^2)^\alpha \bar{z}^k$.
- `HasUnitConvergenceRadius.exists_norm_le`, `contDiffOn_of_hasAlphaSeries`, and
  `alphaHarmonic_of_hasAlphaSeries`: regularity (`ContDiffOn ℝ ⊤`) and backward direction of
  Theorem 1.1 for $\alpha > -1$.
- `hasAlphaSeries_of_isAlphaHarmonic` and `isAlphaHarmonic_iff_exists_hasAlphaSeries`: forward
  direction and full equivalence between `IsAlphaHarmonic α u` and `HasAlphaSeries α u c`.
- `HasAlphaSeries.unique_coeffs`, `HasAlphaSeries.coeff_one_eq_wirtinger`,
  `HasAlphaSeries.coeff_neg_one_eq_wirtingerBar`, and `shAlpha_coeff_neg_one_norm_lt_one`.

All declarations are formalized under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped ComplexConjugate Interval

namespace Papers.arxiv_2401_10434

/-! ### Smoothness and Wirtinger Verification for Kernel Terms -/

private lemma one_sub_mul_norm_sq_pos {z : ℂ} (hz : z ∈ Complex.openUnitDisk)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < 1 - t * ‖z‖ ^ 2 := by
  have hz1 : ‖z‖ < 1 := Complex.mem_openUnitDisk_iff.mp hz
  have hzsq : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  have hmul : t * ‖z‖ ^ 2 ≤ 1 * ‖z‖ ^ 2 :=
    mul_le_mul_of_nonneg_right ht.2 (sq_nonneg _)
  linarith

private lemma one_sub_mul_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < 1 - t * x := by
  have htx : t * x < 1 := by
    by_cases hx0 : 0 ≤ x
    · exact (mul_le_of_le_one_left hx0 ht.2).trans_lt hx.2
    · have := mul_nonpos_of_nonneg_of_nonpos ht.1 (le_of_not_ge hx0)
      linarith
  linarith

private lemma norm_sq_mem_Ioo {z : ℂ} (hz : z ∈ Complex.openUnitDisk) :
    ‖z‖ ^ 2 ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hz1 : ‖z‖ < 1 := Complex.mem_openUnitDisk_iff.mp hz
  exact ⟨by nlinarith [sq_nonneg ‖z‖], by nlinarith [norm_nonneg z]⟩

/-- For fixed `t ∈ [0, 1]`, the radial kernel integrand `z ↦ t ^ k * (1 - t * ‖z‖ ^ 2) ^ α` is
real-analytic (`ContDiffOn ℝ ⊤`) on `Complex.openUnitDisk`. -/
theorem contDiffOn_kernelIntegrand (α : ℝ) (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ContDiffOn ℝ ⊤ (fun z : ℂ ↦ t ^ k * (1 - t * ‖z‖ ^ 2) ^ α) Complex.openUnitDisk := by
  have hbase : ContDiff ℝ ⊤ (fun z : ℂ ↦ 1 - t * ‖z‖ ^ 2) :=
    contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ))
  have hrpow : ContDiffOn ℝ ⊤ (fun z : ℂ ↦ (1 - t * ‖z‖ ^ 2) ^ α) Complex.openUnitDisk :=
    hbase.contDiffOn.rpow_const_of_ne fun z hz ↦ (one_sub_mul_norm_sq_pos hz ht).ne'
  exact contDiffOn_const.mul hrpow

/-- Joint real-analyticity of `(z, t) ↦ t ^ k * (1 - t * ‖z‖ ^ 2) ^ α` on
`Complex.openUnitDisk ×ˢ [0, 1]`. -/
theorem contDiffOn_kernelIntegrand_prod (α : ℝ) (k : ℕ) :
    ContDiffOn ℝ ⊤ (fun p : ℂ × ℝ ↦ p.2 ^ k * (1 - p.2 * ‖p.1‖ ^ 2) ^ α)
      (Complex.openUnitDisk ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hp1 : ContDiff ℝ ⊤ (fun p : ℂ × ℝ ↦ p.1) := contDiff_fst
  have hp2 : ContDiff ℝ ⊤ (fun p : ℂ × ℝ ↦ p.2) := contDiff_snd
  have hbase : ContDiff ℝ ⊤ (fun p : ℂ × ℝ ↦ 1 - p.2 * ‖p.1‖ ^ 2) :=
    contDiff_const.sub (hp2.mul ((contDiff_norm_sq ℝ).comp hp1))
  have hrpow : ContDiffOn ℝ ⊤ (fun p : ℂ × ℝ ↦ (1 - p.2 * ‖p.1‖ ^ 2) ^ α)
      (Complex.openUnitDisk ×ˢ Set.Icc (0 : ℝ) 1) :=
    hbase.contDiffOn.rpow_const_of_ne fun p hp ↦ (one_sub_mul_norm_sq_pos hp.1 hp.2).ne'
  exact (hp2.pow k).contDiffOn.mul hrpow

private lemma one_sub_mul_re_pos {w : ℂ} (hw : ‖w‖ < 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < (1 - (t : ℂ) * w).re := by
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have hre : t * w.re ≤ t * ‖w‖ := mul_le_mul_of_nonneg_left (Complex.re_le_norm w) ht.1
  have htw : t * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w)
  linarith

private lemma one_sub_mul_mem_slitPlane {w : ℂ} (hw : ‖w‖ < 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 1 - (t : ℂ) * w ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (one_sub_mul_re_pos hw ht))

private lemma one_sub_mul_norm_bounds {w : ℂ} {r : ℝ} (hw : ‖w‖ ≤ r)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    1 - r ≤ ‖1 - (t : ℂ) * w‖ ∧ ‖1 - (t : ℂ) * w‖ ≤ 1 + r := by
  have htw : ‖(t : ℂ) * w‖ ≤ r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans hw
  have h1 := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * w)
  rw [norm_one] at h1
  exact ⟨by linarith, (norm_sub_le _ _).trans (by rw [norm_one]; linarith)⟩

private lemma norm_one_sub_mul_rpow_le {w : ℂ} {r α t : ℝ} (hw : ‖w‖ ≤ r) (hr : r < 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖1 - (t : ℂ) * w‖ ^ α ≤ max ((1 - r) ^ α) ((1 + r) ^ α) := by
  have hnb := one_sub_mul_norm_bounds hw ht
  rcases le_or_gt 0 α with hα | hα
  · exact (Real.rpow_le_rpow (norm_nonneg _) hnb.2 hα).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hr) hnb.1 hα.le).trans (le_max_left _ _)

private lemma mul_star_eq (w : ℂ) : w * star w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  change w * (starRingEnd ℂ) w = _
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private def kernelPComplex (α : ℝ) (k : ℕ) (w : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (t : ℂ) ^ k * (1 - (t : ℂ) * w) ^ (α : ℂ)

private lemma kernelPComplex_ofReal {α : ℝ} {k : ℕ} {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    kernelPComplex α k (x : ℂ) = (kernelP α (k + 1) x : ℂ) := by
  rw [kernelPComplex, kernelP_apply, Nat.add_sub_cancel, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  have hpos := one_sub_mul_pos_of_mem_Ioo hx ht
  rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_cpow hpos.le α]
  push_cast
  rfl

private lemma norm_kernelPComplex_le {α : ℝ} {k : ℕ} {w : ℂ} {r : ℝ} (hw : ‖w‖ ≤ r) (hr : r < 1) :
    ‖kernelPComplex α k w‖ ≤ max ((1 - r) ^ α) ((1 + r) ^ α) := by
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖(t : ℂ) ^ k * (1 - (t : ℂ) * w) ^ (α : ℂ)‖ ≤ max ((1 - r) ^ α) ((1 + r) ^ α) :=
    fun t ht ↦ by
    rw [Set.uIoc_of_le zero_le_one] at ht
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1.le,
      Complex.norm_cpow_real]
    have hM := norm_one_sub_mul_rpow_le hw hr (α := α) ⟨ht.1.le, ht.2⟩
    exact (mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _)
      (pow_le_one₀ ht.1.le ht.2)).trans hM
  rw [kernelPComplex]
  simpa only [sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const hbound

private lemma norm_kernelPComplexDeriv_le {α : ℝ} {k : ℕ} {w : ℂ} {r : ℝ}
    (hw : ‖w‖ ≤ r) (hr : r < 1) :
    ‖-((α : ℂ)) *
        ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (k + 1) * (1 - (t : ℂ) * w) ^ ((α - 1 : ℝ) : ℂ)‖ ≤
      |α| * max ((1 - r) ^ (α - 1)) ((1 + r) ^ (α - 1)) := by
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖(t : ℂ) ^ (k + 1) * (1 - (t : ℂ) * w) ^ ((α - 1 : ℝ) : ℂ)‖ ≤
        max ((1 - r) ^ (α - 1)) ((1 + r) ^ (α - 1)) := fun t ht ↦ by
    rw [Set.uIoc_of_le zero_le_one] at ht
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1.le,
      Complex.norm_cpow_real]
    have hM := norm_one_sub_mul_rpow_le hw hr (α := α - 1) ⟨ht.1.le, ht.2⟩
    exact (mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _)
      (pow_le_one₀ ht.1.le ht.2)).trans hM
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simp only [sub_zero, abs_one, mul_one] at hint
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hint (abs_nonneg _)

private lemma hasDerivAt_kernelPComplex (α : ℝ) (k : ℕ) {w₀ : ℂ}
    (hw₀ : w₀ ∈ Complex.openUnitDisk) :
    HasDerivAt (kernelPComplex α k)
      (-((α : ℂ)) *
        ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (k + 1) * (1 - (t : ℂ) * w₀) ^ ((α - 1 : ℝ) : ℂ))
      w₀ := by
  have hw₀' : ‖w₀‖ < 1 := Complex.mem_openUnitDisk_iff.mp hw₀
  obtain ⟨r, hr_gt, hr_lt⟩ := exists_between hw₀'
  have hs : Metric.ball (0 : ℂ) r ∈ 𝓝 w₀ :=
    Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hr_gt)
  let F : ℂ → ℝ → ℂ := fun w t ↦ (t : ℂ) ^ k * (1 - (t : ℂ) * w) ^ (α : ℂ)
  let F' : ℂ → ℝ → ℂ :=
    fun w t ↦ -(α : ℂ) * (t : ℂ) ^ (k + 1) * (1 - (t : ℂ) * w) ^ ((α - 1 : ℝ) : ℂ)
  have hcont : ∀ (β : ℝ) (j : ℕ) {w : ℂ}, ‖w‖ < 1 →
      ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ j * (1 - (t : ℂ) * w) ^ (β : ℂ)) (Set.Icc 0 1) :=
    fun β j {w} hw ↦ ContinuousOn.mul (by fun_prop) fun t ht ↦
      (ContinuousAt.cpow
        (continuousAt_const.sub (Complex.continuous_ofReal.continuousAt.mul continuousAt_const))
        continuousAt_const (one_sub_mul_mem_slitPlane hw ht)).continuousWithinAt
  have hF_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (F w) (volume.restrict (Ι 0 1)) := by
    filter_upwards [hs] with w hw
    rw [Set.uIoc_of_le zero_le_one]
    exact ((hcont α k ((mem_ball_zero_iff.mp hw).trans hr_lt)).mono
      Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF_int : IntervalIntegrable (F w₀) volume 0 1 :=
    (hcont α k hw₀').intervalIntegrable_of_Icc zero_le_one
  have hF'_meas : AEStronglyMeasurable (F' w₀) (volume.restrict (Ι 0 1)) := by
    rw [Set.uIoc_of_le zero_le_one]
    have hc' : ContinuousOn (F' w₀) (Set.Icc 0 1) :=
      ContinuousOn.mul (by fun_prop) fun t ht ↦
        (ContinuousAt.cpow
          (continuousAt_const.sub (Complex.continuous_ofReal.continuousAt.mul continuousAt_const))
          continuousAt_const (one_sub_mul_mem_slitPlane hw₀' ht)).continuousWithinAt
    exact (hc'.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hbound : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ∀ w ∈ Metric.ball (0 : ℂ) r,
      ‖F' w t‖ ≤ |α| * max ((1 - r) ^ (α - 1)) ((1 + r) ^ (α - 1)) := by
    filter_upwards with t ht w hw
    rw [Set.uIoc_of_le zero_le_one] at ht
    simp only [F', norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_pow,
      Real.norm_of_nonneg ht.1.le, Complex.norm_cpow_real]
    have hM := norm_one_sub_mul_rpow_le (mem_ball_zero_iff.mp hw).le hr_lt
      (α := α - 1) ⟨ht.1.le, ht.2⟩
    calc |α| * t ^ (k + 1) * ‖1 - (t : ℂ) * w‖ ^ (α - 1)
        ≤ |α| * 1 * max ((1 - r) ^ (α - 1)) ((1 + r) ^ (α - 1)) := by
          gcongr; exact pow_le_one₀ ht.1.le ht.2
      _ = _ := by ring
  have hdiff : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 →
      ∀ w ∈ Metric.ball (0 : ℂ) r, HasDerivAt (fun u ↦ F u t) (F' w t) w := by
    filter_upwards with t ht w hw
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hlin : HasDerivAt (fun u : ℂ ↦ 1 - (t : ℂ) * u) (-(t : ℂ)) w := by
      simpa using ((hasDerivAt_id w).const_mul (t : ℂ)).const_sub 1
    have hmul := (hlin.cpow_const (c := (α : ℂ))
      (one_sub_mul_mem_slitPlane ((mem_ball_zero_iff.mp hw).trans hr_lt)
        ⟨ht.1.le, ht.2⟩)).const_mul ((t : ℂ) ^ k)
    convert hmul using 1
    simp only [F', pow_succ]; push_cast; ring
  have hmain := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas
    hF_int hF'_meas hbound intervalIntegrable_const hdiff).2
  refine hmain.congr_deriv ?_
  dsimp only [F']
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul]

private lemma differentiableOn_kernelPComplex (α : ℝ) (k : ℕ) :
    DifferentiableOn ℂ (kernelPComplex α k) Complex.openUnitDisk := fun _ hw ↦
  (hasDerivAt_kernelPComplex α k hw).differentiableAt.differentiableWithinAt

private lemma contDiffOn_kernelPComplex (α : ℝ) (k : ℕ) :
    ContDiffOn ℂ ⊤ (kernelPComplex α k) Complex.openUnitDisk :=
  (differentiableOn_kernelPComplex α k).contDiffOn_of_finiteDimensional
    Complex.isOpen_openUnitDisk

/-- Smoothness (`ContDiffOn ℝ ⊤`) of each radial-conjugate kernel term
`w ↦ P_{α, k+1}(‖w‖ ^ 2) * (star w) ^ (k + 1)` on `Complex.openUnitDisk`. -/
theorem contDiffOn_kernelP_norm_sq_mul_star_pow (α : ℝ) (k : ℕ) :
    ContDiffOn ℝ ⊤
      (fun w : ℂ ↦ (kernelP α (k + 1) (‖w‖ ^ 2) : ℂ) * (star w) ^ (k + 1))
      Complex.openUnitDisk := by
  have hK : ContDiffOn ℝ ⊤ (kernelPComplex α k) Complex.openUnitDisk :=
    (contDiffOn_kernelPComplex α k).restrict_scalars ℝ
  have hcomp : ContDiffOn ℝ ⊤ (fun w : ℂ ↦ kernelPComplex α k (w * star w))
      Complex.openUnitDisk := by
    refine hK.comp (contDiff_id.mul Complex.conjCLE.contDiff).contDiffOn fun w hw ↦ ?_
    rw [Complex.mem_openUnitDisk_iff] at hw ⊢
    rw [norm_mul, norm_star]
    nlinarith [norm_nonneg w]
  have heq : Set.EqOn (fun w : ℂ ↦ kernelPComplex α k (w * star w))
      (fun w : ℂ ↦ (kernelP α (k + 1) (‖w‖ ^ 2) : ℂ)) Complex.openUnitDisk := fun w hw ↦ by
    dsimp only
    rw [mul_star_eq w, kernelPComplex_ofReal (norm_sq_mem_Ioo hw)]
  exact (hcomp.congr heq.symm).mul (Complex.conjCLE.contDiff.pow (k + 1)).contDiffOn

private lemma hasDerivAt_kernelP (α : ℝ) (k : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (kernelP α (k + 1))
      (-α * ∫ t in (0 : ℝ)..1, t ^ (k + 1) * (1 - t * x) ^ (α - 1)) x := by
  have hxC : (x : ℂ) ∈ Complex.openUnitDisk := by
    rw [Complex.mem_openUnitDisk_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact hx
  have hc := (hasDerivAt_kernelPComplex α k hxC).comp_ofReal
  have hre : HasDerivAt (fun y : ℝ ↦ (kernelPComplex α k (y : ℂ)).re)
      ((-((α : ℂ)) *
        ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (k + 1) * (1 - (t : ℂ) * x) ^ ((α - 1 : ℝ) : ℂ)).re) x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc
  have hev : (fun y : ℝ ↦ (kernelPComplex α k (y : ℂ)).re) =ᶠ[𝓝 x] kernelP α (k + 1) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    rw [kernelPComplex_ofReal hy, Complex.ofReal_re]
  refine (hre.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hint_eq :
      (∫ t in (0 : ℝ)..1, (t : ℂ) ^ (k + 1) * (1 - (t : ℂ) * x) ^ ((α - 1 : ℝ) : ℂ)) =
        ((∫ t in (0 : ℝ)..1, t ^ (k + 1) * (1 - t * x) ^ (α - 1) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_cpow (one_sub_mul_pos_of_mem_Ioo hx ht).le (α - 1)]
    push_cast
    rfl
  rw [hint_eq, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma kernelP_ode_identity (α : ℝ) (k : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (k + 1 : ℝ) * kernelP α (k + 1) x + x * deriv (kernelP α (k + 1)) x = (1 - x) ^ α := by
  rw [(hasDerivAt_kernelP α k hx).deriv]
  let g : ℝ → ℝ := fun t ↦ t ^ (k + 1) * (1 - t * x) ^ α
  let g' : ℝ → ℝ := fun t ↦
    (k + 1 : ℝ) * (t ^ k * (1 - t * x) ^ α) + x * (-α * (t ^ (k + 1) * (1 - t * x) ^ (α - 1)))
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hpos : 0 < 1 - t * x := one_sub_mul_pos_of_mem_Ioo hx ht
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ (k + 1)) ((k + 1 : ℕ) * t ^ k) t :=
      hasDerivAt_pow (k + 1) t
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s * x) (-x) t := by
      simpa using ((hasDerivAt_id t).mul_const x).const_sub 1
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s * x) ^ α) (-x * α * (1 - t * x) ^ (α - 1)) t := by
      convert hlin.rpow_const (Or.inl hpos.ne') using 1
    convert h1.mul h2 using 1
    simp only [g', Nat.cast_add, Nat.cast_one]; ring
  have hcont : ∀ (j : ℕ) (β : ℝ),
      IntervalIntegrable (fun t : ℝ ↦ t ^ j * (1 - t * x) ^ β) volume 0 1 := fun j β ↦
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one <| ContinuousOn.mul (by fun_prop)
      fun t ht ↦ ((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).rpow_const
        (Or.inl (one_sub_mul_pos_of_mem_Ioo hx ht).ne')).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((hcont k α).const_mul _).add (((hcont (k + 1) (α - 1)).const_mul (-α)).const_mul x))
  have hsub : g 1 - g 0 = (1 - x) ^ α := by simp [g, zero_pow (Nat.succ_ne_zero k)]
  rw [hsub] at hftc
  rw [← hftc]
  dsimp only [g']
  rw [intervalIntegral.integral_add ((hcont k α).const_mul _)
    (((hcont (k + 1) (α - 1)).const_mul (-α)).const_mul x),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, kernelP_apply, Nat.add_sub_cancel]

private lemma planarWirtingerDerivBar_comp_norm_sq {f : ℝ → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f (‖z‖ ^ 2)) :
    Complex.planarWirtingerDerivBar (fun w : ℂ ↦ (f (‖w‖ ^ 2) : ℂ)) z =
      ((deriv f (‖z‖ ^ 2) : ℝ) : ℂ) * z := by
  have hcomp : HasFDerivAt (fun w : ℂ ↦ (f (‖w‖ ^ 2) : ℂ))
      (Complex.ofRealCLM.comp (deriv f (‖z‖ ^ 2) • (2 • innerSL ℝ z))) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z
      (hf.hasDerivAt.comp_hasFDerivAt z (hasStrictFDerivAt_norm_sq z).hasFDerivAt)
  have hv (v : ℂ) : fderiv ℝ (fun w : ℂ ↦ (f (‖w‖ ^ 2) : ℂ)) z v =
      ((deriv f (‖z‖ ^ 2) : ℝ) : ℂ) * ((2 * inner ℝ z v : ℝ) : ℂ) := by
    rw [hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
      Complex.ofRealCLM_apply, Complex.ofReal_mul]
    push_cast; ring
  rw [Complex.planarWirtingerDerivBar_eq_fderiv, hv 1, hv Complex.I]
  have hre : inner ℝ z (1 : ℂ) = z.re := by simp [Complex.inner]
  have him : inner ℝ z Complex.I = z.im := by simp [Complex.inner]
  rw [hre, him]
  calc (2 : ℂ)⁻¹ *
        (((deriv f (‖z‖ ^ 2) : ℝ) : ℂ) * ((2 * z.re : ℝ) : ℂ) +
          Complex.I * (((deriv f (‖z‖ ^ 2) : ℝ) : ℂ) * ((2 * z.im : ℝ) : ℂ)))
      = ((deriv f (‖z‖ ^ 2) : ℝ) : ℂ) * (z.re + Complex.I * z.im) := by push_cast; ring
    _ = ((deriv f (‖z‖ ^ 2) : ℝ) : ℂ) * z := by
        congr 1; exact Complex.ext (by simp) (by simp)

private lemma planarWirtingerDerivBar_star_pow (k : ℕ) (z : ℂ) :
    Complex.planarWirtingerDerivBar (fun w : ℂ ↦ (star w) ^ k) z =
      (k : ℂ) * (star z) ^ (k - 1) := by
  have h := Complex.planarWirtingerDerivBar_comp_of_differentiableAt_left
    (g := fun u : ℂ ↦ u ^ k) (F := (star : ℂ → ℂ)) (z := z)
    ((differentiableAt_id (x := star z)).pow k) (Complex.conjCLE.differentiableAt (x := z))
  change Complex.planarWirtingerDerivBar (fun w : ℂ ↦ (star w) ^ k) z = _ at h
  have hc : Complex.planarWirtingerDerivBar (star : ℂ → ℂ) z = 1 := by simp
  rw [h, hc, mul_one]; simp

private lemma planarWirtingerDeriv_star_pow (k : ℕ) (z : ℂ) :
    Complex.planarWirtingerDeriv (fun w : ℂ ↦ (star w) ^ k) z = 0 := by
  have h := Complex.planarWirtingerDeriv_comp_of_differentiableAt_left
    (g := fun u : ℂ ↦ u ^ k) (F := (star : ℂ → ℂ)) (z := z)
    ((differentiableAt_id (x := star z)).pow k) (Complex.conjCLE.differentiableAt (x := z))
  change Complex.planarWirtingerDeriv (fun w : ℂ ↦ (star w) ^ k) z = _ at h
  have hc : Complex.planarWirtingerDeriv (star : ℂ → ℂ) z = 0 := by simp
  rw [h, hc, mul_zero]

private lemma planarWirtingerDerivBar_mul {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z) :
    Complex.planarWirtingerDerivBar (fun w ↦ f₁ w * f₂ w) z =
      f₁ z * Complex.planarWirtingerDerivBar f₂ z +
        f₂ z * Complex.planarWirtingerDerivBar f₁ z := by
  simpa only [Complex.planarWirtingerDerivBar_apply, add_apply, smul_apply, smul_eq_mul] using
    DFunLike.congr_fun (TauCeti.conjWirtingerDeriv_fun_mul h₁ h₂) 1

/-- Fundamental Wirtinger identity for each radial-conjugate kernel term on
`Complex.openUnitDisk`:
$\partial_{\bar z}(P_{\alpha,k+1}(|z|^2)\bar{z}^{k+1}) = (1 - |z|^2)^\alpha \bar{z}^k$. -/
theorem planarWirtingerDerivBar_kernelP_mul_star_pow (α : ℝ) (k : ℕ) {z : ℂ}
    (hz : z ∈ Complex.openUnitDisk) :
    Complex.planarWirtingerDerivBar
        (fun w ↦ (kernelP α (k + 1) (‖w‖ ^ 2) : ℂ) * (star w) ^ (k + 1)) z =
      (((1 - ‖z‖ ^ 2) ^ α : ℝ) : ℂ) * (star z) ^ k := by
  have hP_diff : DifferentiableAt ℝ (kernelP α (k + 1)) (‖z‖ ^ 2) :=
    (hasDerivAt_kernelP α k (norm_sq_mem_Ioo hz)).differentiableAt
  have hf1_diff : DifferentiableAt ℝ (fun w : ℂ ↦ (kernelP α (k + 1) (‖w‖ ^ 2) : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z
      (hP_diff.comp z (hasStrictFDerivAt_norm_sq z).hasFDerivAt.differentiableAt)
  have hf2_diff : DifferentiableAt ℝ (fun w : ℂ ↦ (star w) ^ (k + 1)) z :=
    Complex.conjCLE.differentiableAt.pow (k + 1)
  rw [planarWirtingerDerivBar_mul hf1_diff hf2_diff,
    planarWirtingerDerivBar_star_pow (k + 1) z, Nat.add_sub_cancel,
    planarWirtingerDerivBar_comp_norm_sq hP_diff]
  have hconj : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, mul_star_eq]
  have hode := kernelP_ode_identity α k (norm_sq_mem_Ioo hz)
  calc (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) * (((k + 1 : ℕ) : ℂ) * (star z) ^ k) +
        (star z) ^ (k + 1) * (((deriv (kernelP α (k + 1)) (‖z‖ ^ 2) : ℝ) : ℂ) * z)
      = (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) * (((k + 1 : ℕ) : ℂ) * (star z) ^ k) +
          (star z) ^ k * ((star z * z) * ((deriv (kernelP α (k + 1)) (‖z‖ ^ 2) : ℝ) : ℂ)) := by
            rw [pow_succ]; ring
    _ = (((k + 1 : ℝ) * kernelP α (k + 1) (‖z‖ ^ 2) +
            ‖z‖ ^ 2 * deriv (kernelP α (k + 1)) (‖z‖ ^ 2) : ℝ) : ℂ) * (star z) ^ k := by
            rw [hconj]; push_cast; ring
    _ = (((1 - ‖z‖ ^ 2) ^ α : ℝ) : ℂ) * (star z) ^ k := by rw [hode]

/-- Multiplying by `alphaWeightInv α z` cancels the weight factor:
$\omega_\alpha(z)^{-1}\partial_{\bar z}(P_{\alpha,k+1}(|z|^2)\bar{z}^{k+1}) = \bar{z}^k$. -/
theorem alphaWeightInv_mul_planarWirtingerDerivBar_kernelP_mul_star_pow (α : ℝ) (k : ℕ) {z : ℂ}
    (hz : z ∈ Complex.openUnitDisk) :
    alphaWeightInv α z *
        Complex.planarWirtingerDerivBar
          (fun w ↦ (kernelP α (k + 1) (‖w‖ ^ 2) : ℂ) * (star w) ^ (k + 1)) z =
      (star z) ^ k := by
  rw [planarWirtingerDerivBar_kernelP_mul_star_pow α k hz, alphaWeightInv_apply, ← mul_assoc,
    ← Complex.ofReal_mul]
  have hpos : 0 < 1 - ‖z‖ ^ 2 := by
    simpa only [one_mul] using one_sub_mul_norm_sq_pos hz ⟨zero_le_one, le_rfl⟩
  rw [← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero, Complex.ofReal_one, one_mul]

/-- Each radial-conjugate kernel term solves $\Delta_{\alpha,z} u = 0$ on
`Complex.openUnitDisk`. -/
theorem alphaLaplacian_kernelP_mul_star_pow (α : ℝ) (k : ℕ) {z : ℂ}
    (hz : z ∈ Complex.openUnitDisk) :
    alphaLaplacian α (fun w ↦ (kernelP α (k + 1) (‖w‖ ^ 2) : ℂ) * (star w) ^ (k + 1)) z = 0 := by
  rw [alphaLaplacian_apply]
  have hev : (fun w ↦ alphaWeightInv α w *
      Complex.planarWirtingerDerivBar
        (fun w' ↦ (kernelP α (k + 1) (‖w'‖ ^ 2) : ℂ) * (star w') ^ (k + 1)) w) =ᶠ[𝓝 z]
      fun w ↦ (star w) ^ k := by
    filter_upwards [Complex.isOpen_openUnitDisk.mem_nhds hz] with w hw
    exact alphaWeightInv_mul_planarWirtingerDerivBar_kernelP_mul_star_pow α k hw
  rw [hev.planarWirtingerDeriv, planarWirtingerDeriv_star_pow]

/-- Every radial-conjugate kernel term $w \mapsto P_{\alpha,k+1}(\|w\|^2)\bar{w}^{k+1}$ is
$\alpha$-harmonic on `Complex.openUnitDisk` for $\alpha > -1$. -/
theorem isAlphaHarmonic_kernelP_mul_star_pow {α : ℝ} (hα : -1 < α) (k : ℕ) :
    IsAlphaHarmonic α (fun w ↦ (kernelP α (k + 1) (‖w‖ ^ 2) : ℂ) * (star w) ^ (k + 1)) := by
  refine isAlphaHarmonic_iff.mpr ⟨hα, ?_, fun z hz ↦ alphaLaplacian_kernelP_mul_star_pow α k hz⟩
  exact (contDiffOn_kernelP_norm_sq_mul_star_pow α k).of_le (by simp)

/-- Every holomorphic monomial $w \mapsto w ^ k$ is $\alpha$-harmonic on `Complex.openUnitDisk`
for $\alpha > -1$. -/
theorem isAlphaHarmonic_pow {α : ℝ} (hα : -1 < α) (k : ℕ) :
    IsAlphaHarmonic α (fun w : ℂ ↦ w ^ k) := by
  refine isAlphaHarmonic_iff.mpr
    ⟨hα, ((contDiff_id (𝕜 := ℂ)).pow k).contDiffOn.restrict_scalars ℝ, ?_⟩
  intro z _
  rw [alphaLaplacian_apply]
  have hzero : (fun w : ℂ ↦ alphaWeightInv α w *
      Complex.planarWirtingerDerivBar (fun u : ℂ ↦ u ^ k) w) = fun _ ↦ 0 := by
    ext w
    rw [Complex.planarWirtingerDerivBar_pow, mul_zero]
  rw [hzero, Complex.planarWirtingerDeriv_const]

/-! ### Series Regularity, Termwise Differentiation, and Backward Theorem 1.1 -/

private lemma eventually_norm_le_pow_of_summable {b : ℕ → ℂ}
    (hb : ∀ z ∈ Complex.openUnitDisk, Summable fun k : ℕ ↦ b k * z ^ k)
    {R : ℝ} (hR : 1 < R) : ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ‖b k‖ ≤ R ^ k := by
  have hz : ((R⁻¹ : ℝ) : ℂ) ∈ Complex.openUnitDisk := by
    rw [Complex.mem_openUnitDisk_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ hR
  have hev : ∀ᶠ k : ℕ in atTop, ‖b k * ((R⁻¹ : ℝ) : ℂ) ^ k‖ ≤ 1 := by
    simpa [dist_zero_right] using
      (hb _ hz).tendsto_atTop_zero.eventually (Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N, fun k hk ↦ ?_⟩
  have h1 := hN k hk
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow] at h1
  have hpos : 0 < R ^ k := pow_pos (by linarith) k
  calc ‖b k‖ = ‖b k‖ * (R ^ k)⁻¹ * R ^ k := by field_simp [hpos.ne']
    _ ≤ 1 * R ^ k := mul_le_mul_of_nonneg_right h1 hpos.le
    _ = R ^ k := one_mul _

private lemma summable_succ_mul_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * x ^ k := by
  have hnorm : ‖x‖ < 1 := by rwa [Real.norm_of_nonneg hx0]
  have h1 := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hnorm).add
    (summable_geometric_of_lt_one hx0 hx1)
  exact h1.congr fun k ↦ by push_cast; ring

/-- From the Cauchy--Hadamard condition `HasUnitConvergenceRadius c`, every `R > 1` yields a
constant `C > 0` such that `‖c k‖ ≤ C * R ^ k.natAbs` for all `k : ℤ`. -/
theorem HasUnitConvergenceRadius.exists_norm_le {c : ℤ → ℂ} (hc : HasUnitConvergenceRadius c)
    {R : ℝ} (hR : 1 < R) : ∃ C : ℝ, 0 < C ∧ ∀ k : ℤ, ‖c k‖ ≤ C * R ^ k.natAbs := by
  have hev := (hasUnitConvergenceRadius_iff.mp hc) R hR
  rw [Filter.eventually_cofinite] at hev
  let S : Finset ℤ := insert 0 hev.toFinset
  refine ⟨1 + ∑ j ∈ S, ‖c j‖, by positivity, fun k ↦ ?_⟩
  have hR_pos : 0 < R := by linarith
  by_cases hk : k ∈ S
  · have hsum := Finset.single_le_sum (fun j _ ↦ norm_nonneg (c j)) hk
    have hpow : 1 ≤ R ^ k.natAbs := one_le_pow₀ hR.le
    nlinarith [norm_nonneg (c k)]
  · have hk0 : k ≠ 0 := fun h0 ↦ hk (h0 ▸ Finset.mem_insert_self 0 _)
    have hroot : ‖c k‖ ^ ((k.natAbs : ℝ)⁻¹) ≤ R := by
      by_contra hbad
      exact hk (Finset.mem_insert_of_mem (hev.mem_toFinset.mpr hbad))
    have hnat : (k.natAbs : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hk0)
    have hpow : ‖c k‖ ≤ R ^ k.natAbs := by
      calc ‖c k‖ = (‖c k‖ ^ ((k.natAbs : ℝ)⁻¹)) ^ (k.natAbs : ℝ) := by
            rw [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ hnat, Real.rpow_one]
        _ ≤ R ^ (k.natAbs : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hroot
            (Nat.cast_nonneg _)
        _ = R ^ k.natAbs := Real.rpow_natCast R k.natAbs
    have hC1 : 1 ≤ 1 + ∑ j ∈ S, ‖c j‖ := by
      linarith [Finset.sum_nonneg (s := S) (fun j _ ↦ norm_nonneg (c j))]
    exact hpow.trans (le_mul_of_one_le_left (pow_nonneg hR_pos.le _) hC1)

private lemma norm_le_of_summable_disk {b : ℕ → ℂ}
    (hb : ∀ z ∈ Complex.openUnitDisk, Summable fun k : ℕ ↦ b k * z ^ k)
    {R : ℝ} (hR : 1 < R) : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ‖b k‖ ≤ C * R ^ k := by
  obtain ⟨N, hN⟩ := eventually_norm_le_pow_of_summable hb hR
  let C : ℝ := 1 + ∑ j ∈ Finset.range N, ‖b j‖
  refine ⟨C, by positivity, fun k ↦ ?_⟩
  by_cases hk : k < N
  · have hsum := Finset.single_le_sum (fun j _ ↦ norm_nonneg (b j)) (Finset.mem_range.mpr hk)
    have hpow : 1 ≤ R ^ k := one_le_pow₀ hR.le
    nlinarith [norm_nonneg (b k)]
  · have hC1 : 1 ≤ C := by
      dsimp [C]; linarith [Finset.sum_nonneg (s := Finset.range N) (fun j _ ↦ norm_nonneg (b j))]
    exact (hN k (not_lt.mp hk)).trans (le_mul_of_one_le_left (pow_nonneg (by linarith) _) hC1)

private lemma exists_radius_bound {b : ℕ → ℂ}
    (hb : ∀ R : ℝ, 1 < R → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ‖b k‖ ≤ C * R ^ k)
    {r : ℝ} (hr_pos : 0 < r) (hr_lt : r < 1) :
    ∃ R C : ℝ, 1 < R ∧ 0 < C ∧ R * r < 1 ∧ ∀ k : ℕ, ‖b k‖ ≤ C * R ^ k := by
  let R : ℝ := (1 + r) / (2 * r)
  have hR1 : 1 < R := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨C, hC0, hC⟩ := hb R hR1
  have hRr : R * r < 1 := by
    have : R * r = (1 + r) / 2 := by dsimp [R]; field_simp [hr_pos.ne']
    linarith
  exact ⟨R, C, hR1, hC0, hRr, hC⟩

private lemma summable_of_norm_le_disk {b : ℕ → ℂ}
    (hb : ∀ R : ℝ, 1 < R → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ‖b k‖ ≤ C * R ^ k)
    {z : ℂ} (hz : z ∈ Complex.openUnitDisk) :
    Summable fun k : ℕ ↦ b k * z ^ k := by
  obtain ⟨r, hr_gt, hr_lt⟩ := exists_between (Complex.mem_openUnitDisk_iff.mp hz)
  have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg z) hr_gt
  obtain ⟨R, C, _, _, hRr, hC⟩ := exists_radius_bound hb hr_pos hr_lt
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (by positivity) hRr).mul_left C)
    fun k ↦ ?_
  rw [norm_mul, norm_pow, mul_pow]
  calc ‖b k‖ * ‖z‖ ^ k ≤ (C * R ^ k) * r ^ k :=
        mul_le_mul (hC k) (pow_le_pow_left₀ (norm_nonneg z) hr_gt.le k)
          (pow_nonneg (norm_nonneg _) k) (by positivity)
    _ = C * (R ^ k * r ^ k) := by ring

private lemma hasFDerivAt_holSeries {b : ℕ → ℂ}
    (hb : ∀ R : ℝ, 1 < R → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ‖b k‖ ≤ C * R ^ k)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Complex.openUnitDisk) :
    HasDerivAt (fun z : ℂ ↦ ∑' k : ℕ, b k * z ^ k)
      (∑' k : ℕ, b k * ((k : ℂ) * z₀ ^ (k - 1))) z₀ := by
  obtain ⟨r, hr_gt, hr_lt⟩ := exists_between (Complex.mem_openUnitDisk_iff.mp hz₀)
  have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg z₀) hr_gt
  obtain ⟨R, C, _, _, hRr, hC⟩ := exists_radius_bound hb hr_pos hr_lt
  let u : ℕ → ℝ := fun k ↦ C * R * ((k : ℝ) * (R * r) ^ (k - 1))
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact ((summable_succ_mul_pow (by positivity) hRr).mul_left (C * R)).congr
      fun k ↦ by simp [u]
  have hf : ∀ k : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) r,
      HasFDerivAt (fun x : ℂ ↦ b k * x ^ k)
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (b k * ((k : ℂ) * w ^ (k - 1)))) w :=
    fun k w _ ↦ (by simpa using ((hasDerivAt_pow k w).const_mul (b k)) :
      HasDerivAt (fun x : ℂ ↦ b k * x ^ k) _ w).hasFDerivAt
  have hf' : ∀ k : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) r,
      ‖ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (b k * ((k : ℂ) * w ^ (k - 1)))‖ ≤ u k := by
    intro k w hw
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_one, one_mul, norm_mul, norm_mul,
      Complex.norm_natCast, norm_pow]
    have hw_le : ‖w‖ ≤ r := (mem_ball_zero_iff.mp hw).le
    rcases k with _ | k
    · simp [u]
    · calc ‖b (k + 1)‖ * (((k + 1 : ℕ) : ℝ) * ‖w‖ ^ k)
          ≤ (C * R ^ (k + 1)) * (((k + 1 : ℕ) : ℝ) * r ^ k) := by gcongr; exact hC (k + 1)
        _ = u (k + 1) := by dsimp [u]; rw [pow_succ, mul_pow]; ring
  have hd_ball := hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected hf hf' (mem_ball_zero_iff.mpr hr_gt)
    (summable_of_norm_le_disk hb hz₀) (mem_ball_zero_iff.mpr hr_gt)
  have hsum_L : Summable fun k : ℕ ↦
      ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (b k * ((k : ℂ) * z₀ ^ (k - 1))) :=
    Summable.of_norm_bounded hu (fun k ↦ hf' k z₀ (mem_ball_zero_iff.mpr hr_gt))
  have hd_val := hd_ball.hasDerivAt
  have happ := (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).map_tsum hsum_L
  change (∑' k : ℕ, ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
      (b k * ((k : ℂ) * z₀ ^ (k - 1)))) 1 =
    ∑' k : ℕ, (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
      (b k * ((k : ℂ) * z₀ ^ (k - 1)))) 1 at happ
  simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul] at happ
  rwa [happ] at hd_val

private lemma differentiableOn_holSeries {b : ℕ → ℂ}
    (hb : ∀ R : ℝ, 1 < R → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ‖b k‖ ≤ C * R ^ k) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∑' k : ℕ, b k * z ^ k) Complex.openUnitDisk := fun _ hz₀ ↦
  (hasFDerivAt_holSeries hb hz₀).differentiableAt.differentiableWithinAt

private lemma contDiffOn_holSeries {b : ℕ → ℂ}
    (hb : ∀ R : ℝ, 1 < R → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ‖b k‖ ≤ C * R ^ k) :
    ContDiffOn ℝ ⊤ (fun z : ℂ ↦ ∑' k : ℕ, b k * z ^ k) Complex.openUnitDisk :=
  ((differentiableOn_holSeries hb).contDiffOn_of_finiteDimensional
    Complex.isOpen_openUnitDisk).restrict_scalars ℝ

private lemma deriv_holSeries_zero {b : ℕ → ℂ}
    (hb : ∀ R : ℝ, 1 < R → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ‖b k‖ ≤ C * R ^ k) :
    deriv (fun z : ℂ ↦ ∑' k : ℕ, b k * z ^ k) 0 = b 1 := by
  rw [(hasFDerivAt_holSeries hb (by simp : (0 : ℂ) ∈ Complex.openUnitDisk)).deriv,
    tsum_eq_single 1]
  · simp
  · intro k hk; rcases k with _ | _ | k <;> simp_all

private lemma summable_antiHolKernel {α : ℝ} {b : ℕ → ℂ}
    (hb : ∀ R : ℝ, 1 < R → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ‖b k‖ ≤ C * R ^ k)
    {z : ℂ} (hz : z ∈ Complex.openUnitDisk) :
    Summable fun k : ℕ ↦
      b k * (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1) := by
  obtain ⟨r, hr_gt, hr_lt⟩ := exists_between (Complex.mem_openUnitDisk_iff.mp hz)
  have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg z) hr_gt
  obtain ⟨R, C, _, _, hRr, hC⟩ := exists_radius_bound hb hr_pos hr_lt
  set M₀ : ℝ := max ((1 - r ^ 2) ^ α) ((1 + r ^ 2) ^ α)
  have hM₀_nonneg : 0 ≤ M₀ :=
    le_trans (Real.rpow_nonneg (by nlinarith : 0 ≤ 1 - r ^ 2) α) (le_max_left _ _)
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by positivity) hRr).mul_left (C * M₀ * r)) fun k ↦ ?_
  have hP_bd : ‖(kernelP α (k + 1) (‖z‖ ^ 2) : ℂ)‖ ≤ M₀ := by
    rw [← kernelPComplex_ofReal (norm_sq_mem_Ioo hz)]
    refine norm_kernelPComplex_le ?_ (by nlinarith)
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg z) hr_gt.le 2
  rw [norm_mul, norm_mul, norm_pow, norm_star]
  have hz_pow : ‖z‖ ^ (k + 1) ≤ r ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg z) hr_gt.le (k + 1)
  calc ‖b k‖ * ‖(kernelP α (k + 1) (‖z‖ ^ 2) : ℂ)‖ * ‖z‖ ^ (k + 1)
      ≤ (C * R ^ k) * M₀ * r ^ (k + 1) := by gcongr; exact hC k
    _ = C * M₀ * r * (R * r) ^ k := by rw [pow_succ, mul_pow]; ring

private def antiHolLiftTerm (α : ℝ) (b : ℕ → ℂ) (k : ℕ) (p : ℂ × ℂ) : ℂ :=
  b k * kernelPComplex α k (p.1 * p.2) * p.2 ^ (k + 1)

private lemma antiHolKernel_eq_lift {α : ℝ} (b : ℕ → ℂ) {w : ℂ} (hw : w ∈ Complex.openUnitDisk) :
    (∑' k : ℕ, b k * (kernelP α (k + 1) (‖w‖ ^ 2) : ℂ) * (star w) ^ (k + 1)) =
      ∑' k : ℕ, antiHolLiftTerm α b k (w, star w) := by
  congr 1; ext k
  simp only [antiHolLiftTerm, mul_star_eq w, kernelPComplex_ofReal (norm_sq_mem_Ioo hw)]

private lemma hasFDerivAt_antiHolLift (α : ℝ) {b : ℕ → ℂ}
    (hb : ∀ R : ℝ, 1 < R → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ‖b k‖ ≤ C * R ^ k)
    {r : ℝ} (hr_pos : 0 < r) (hr_lt : r < 1) :
    ∃ L : ℕ → (ℂ × ℂ) → (ℂ × ℂ) →L[ℂ] ℂ,
      (∀ k p, p ∈ Metric.ball (0 : ℂ × ℂ) r → HasFDerivAt (antiHolLiftTerm α b k) (L k p) p) ∧
      (∀ p ∈ Metric.ball (0 : ℂ × ℂ) r,
        HasFDerivAt (fun q : ℂ × ℂ ↦ ∑' k : ℕ, antiHolLiftTerm α b k q) (∑' k : ℕ, L k p) p) ∧
      (∀ p ∈ Metric.ball (0 : ℂ × ℂ) r, Summable fun k : ℕ ↦ L k p) := by
  obtain ⟨R, C, _, _, hRr, hC⟩ := exists_radius_bound hb hr_pos hr_lt
  let fstC : (ℂ × ℂ) →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ ℂ
  let sndC : (ℂ × ℂ) →L[ℂ] ℂ := ContinuousLinearMap.snd ℂ ℂ ℂ
  let K' : ℕ → ℂ → ℂ := fun k w ↦
    -((α : ℂ)) * ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (k + 1) * (1 - (t : ℂ) * w) ^ ((α - 1 : ℝ) : ℂ)
  let L : ℕ → (ℂ × ℂ) → (ℂ × ℂ) →L[ℂ] ℂ := fun k p ↦
    b k • (kernelPComplex α k (p.1 * p.2) • ((((k + 1 : ℕ) : ℂ) * p.2 ^ k) • sndC) +
      p.2 ^ (k + 1) • (K' k (p.1 * p.2) • (p.1 • sndC + p.2 • fstC)))
  set M₀ : ℝ := max ((1 - r ^ 2) ^ α) ((1 + r ^ 2) ^ α)
  set M₁ : ℝ := |α| * max ((1 - r ^ 2) ^ (α - 1)) ((1 + r ^ 2) ^ (α - 1))
  have hr2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hM₀_nn : 0 ≤ M₀ := le_trans (Real.rpow_nonneg hr2_pos.le _) (le_max_left _ _)
  have hM₁_nn : 0 ≤ M₁ :=
    mul_nonneg (abs_nonneg _) (le_trans (Real.rpow_nonneg hr2_pos.le _) (le_max_left _ _))
  let u : ℕ → ℝ := fun k ↦
    C * M₀ * ((k + 1 : ℕ) : ℝ) * (R * r) ^ k + C * M₁ * (2 * r ^ 2) * (R * r) ^ k
  have hu : Summable u :=
    (((summable_succ_mul_pow (by positivity) hRr).mul_left (C * M₀)).add
      ((summable_geometric_of_lt_one (by positivity) hRr).mul_left
        (C * M₁ * (2 * r ^ 2)))).congr fun k ↦ by dsimp [u]; ring
  have hfst : ‖fstC‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simpa [fstC] using norm_fst_le v
  have hsnd : ‖sndC‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simpa [sndC] using norm_snd_le v
  have hL_norm : ∀ k : ℕ, ∀ p ∈ Metric.ball (0 : ℂ × ℂ) r, ‖L k p‖ ≤ u k := fun k p hp ↦ by
    have hp_lt : ‖p‖ < r := mem_ball_zero_iff.mp hp
    have hp1 : ‖p.1‖ ≤ r := (norm_fst_le p).trans hp_lt.le
    have hp2 : ‖p.2‖ ≤ r := (norm_snd_le p).trans hp_lt.le
    have hprod_le : ‖p.1 * p.2‖ ≤ r ^ 2 := by
      rw [norm_mul, sq]; exact mul_le_mul hp1 hp2 (norm_nonneg _) hr_pos.le
    have hK_bd : ‖kernelPComplex α k (p.1 * p.2)‖ ≤ M₀ :=
      norm_kernelPComplex_le hprod_le (by nlinarith)
    have hK'_bd : ‖K' k (p.1 * p.2)‖ ≤ M₁ := norm_kernelPComplexDeriv_le hprod_le (by nlinarith)
    have ht1 : ‖kernelPComplex α k (p.1 * p.2) •
        ((((k + 1 : ℕ) : ℂ) * p.2 ^ k) • sndC)‖ ≤ M₀ * ((k + 1 : ℕ) : ℝ) * r ^ k := by
      rw [norm_smul, norm_smul, norm_mul, Complex.norm_natCast, norm_pow]
      calc ‖kernelPComplex α k (p.1 * p.2)‖ * (((k + 1 : ℕ) : ℝ) * ‖p.2‖ ^ k * ‖sndC‖)
          ≤ M₀ * (((k + 1 : ℕ) : ℝ) * r ^ k * 1) := by gcongr
        _ = M₀ * ((k + 1 : ℕ) : ℝ) * r ^ k := by ring
    have hlin_bd : ‖p.1 • sndC + p.2 • fstC‖ ≤ 2 * r := by
      calc ‖p.1 • sndC + p.2 • fstC‖ ≤ ‖p.1 • sndC‖ + ‖p.2 • fstC‖ := norm_add_le _ _
        _ = ‖p.1‖ * ‖sndC‖ + ‖p.2‖ * ‖fstC‖ := by simp [norm_smul]
        _ ≤ r * 1 + r * 1 := by gcongr
        _ = 2 * r := by ring
    have ht2 : ‖p.2 ^ (k + 1) • (K' k (p.1 * p.2) • (p.1 • sndC + p.2 • fstC))‖ ≤
        M₁ * (2 * r ^ 2) * r ^ k := by
      rw [norm_smul, norm_smul, norm_pow]
      calc ‖p.2‖ ^ (k + 1) * (‖K' k (p.1 * p.2)‖ * ‖p.1 • sndC + p.2 • fstC‖)
          ≤ r ^ (k + 1) * (M₁ * (2 * r)) := by gcongr
        _ = M₁ * (2 * r ^ 2) * r ^ k := by rw [pow_succ]; ring
    dsimp only [L]; rw [norm_smul]
    calc ‖b k‖ * ‖kernelPComplex α k (p.1 * p.2) • ((((k + 1 : ℕ) : ℂ) * p.2 ^ k) • sndC) +
          p.2 ^ (k + 1) • (K' k (p.1 * p.2) • (p.1 • sndC + p.2 • fstC))‖
        ≤ (C * R ^ k) * (M₀ * ((k + 1 : ℕ) : ℝ) * r ^ k + M₁ * (2 * r ^ 2) * r ^ k) := by
          gcongr; exacts [hC k, (norm_add_le _ _).trans (add_le_add ht1 ht2)]
      _ = u k := by dsimp [u]; rw [mul_pow]; ring
  have hdiff : ∀ k : ℕ, ∀ p ∈ Metric.ball (0 : ℂ × ℂ) r,
      HasFDerivAt (antiHolLiftTerm α b k) (L k p) p := fun k p hp ↦ by
    have hp_lt : ‖p‖ < r := mem_ball_zero_iff.mp hp
    have hprod_disk : p.1 * p.2 ∈ Complex.openUnitDisk := by
      have hp1 : ‖p.1‖ < r := (norm_fst_le p).trans_lt hp_lt
      have hp2 : ‖p.2‖ < r := (norm_snd_le p).trans_lt hp_lt
      rw [Complex.mem_openUnitDisk_iff, norm_mul]; nlinarith [norm_nonneg p.1, norm_nonneg p.2]
    have hK_d := (hasDerivAt_kernelPComplex α k hprod_disk).comp_hasFDerivAt p
      (hasFDerivAt_fst.mul (hasFDerivAt_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := p)))
    have hpow_d := (hasDerivAt_pow (k + 1) p.2).comp_hasFDerivAt p
      (hasFDerivAt_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := p))
    have hfun : antiHolLiftTerm α b k =
        b k • (kernelPComplex α k ∘ (Prod.fst * Prod.snd) *
          (fun x : ℂ ↦ x ^ (k + 1)) ∘ Prod.snd) := by
      ext q; simp [antiHolLiftTerm, mul_assoc]
    have hderiv_eq :
        (b k • ((kernelPComplex α k ∘ (Prod.fst * Prod.snd)) p •
            ((((k + 1 : ℕ) : ℂ) * p.2 ^ (k + 1 - 1)) • sndC) +
          ((fun x : ℂ ↦ x ^ (k + 1)) ∘ Prod.snd) p •
            (-((α : ℂ)) * ∫ t in (0 : ℝ)..1,
                (t : ℂ) ^ (k + 1) * (1 - (t : ℂ) * (p.1 * p.2)) ^ ((α - 1 : ℝ) : ℂ)) •
              (p.1 • sndC + p.2 • fstC))) = L k p :=
      ContinuousLinearMap.ext fun v ↦ by
        simp only [L, K', fstC, sndC, Function.comp_apply, Pi.mul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Nat.add_sub_cancel,
          smul_apply, add_apply, smul_eq_mul]
    rw [hfun, ← hderiv_eq]
    exact (hK_d.mul hpow_d).const_smul (b k)
  have hf0 : Summable fun k : ℕ ↦ antiHolLiftTerm α b k 0 := by simp [antiHolLiftTerm]
  have h0_mem : (0 : ℂ × ℂ) ∈ Metric.ball (0 : ℂ × ℂ) r := by simpa using hr_pos
  exact ⟨L, hdiff, fun p hp ↦ hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ × ℂ) r).isPreconnected hdiff hL_norm h0_mem hf0 hp,
    fun p hp ↦ Summable.of_norm_bounded hu (fun k ↦ hL_norm k p hp)⟩

private lemma conj_lift_wirtingerBar (M : (ℂ × ℂ) →L[ℂ] ℂ) {f : ℂ → ℂ} {z : ℂ}
    (hf : HasFDerivAt f (M.restrictScalars ℝ ∘L
      ((1 : ℂ →L[ℝ] ℂ).prod Complex.conjCLE.toContinuousLinearMap)) z) :
    Complex.planarWirtingerDerivBar f z = M (0, 1) := by
  have hc1 : ((1 : ℂ →L[ℝ] ℂ).prod Complex.conjCLE.toContinuousLinearMap) (1 : ℂ) = (1, 1) := by
    ext <;> simp
  have hcI : ((1 : ℂ →L[ℝ] ℂ).prod Complex.conjCLE.toContinuousLinearMap) Complex.I =
      (Complex.I, -Complex.I) := by
    ext <;> simp
  rw [Complex.planarWirtingerDerivBar_eq_fderiv, hf.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', hc1, hcI]
  change (2 : ℂ)⁻¹ * (M (1, 1) + Complex.I • M (Complex.I, -Complex.I)) = M (0, 1)
  rw [← ContinuousLinearMap.map_smul, ← ContinuousLinearMap.map_add,
    show ((1 : ℂ), (1 : ℂ)) + Complex.I • (Complex.I, -Complex.I) = (2 : ℂ) • (0, 1) by
      ext <;> simp; norm_num,
    ContinuousLinearMap.map_smul, smul_eq_mul]
  ring

private lemma conj_lift_wirtinger (M : (ℂ × ℂ) →L[ℂ] ℂ) {f : ℂ → ℂ} {z : ℂ}
    (hf : HasFDerivAt f (M.restrictScalars ℝ ∘L
      ((1 : ℂ →L[ℝ] ℂ).prod Complex.conjCLE.toContinuousLinearMap)) z) :
    Complex.planarWirtingerDeriv f z = M (1, 0) := by
  have hc1 : ((1 : ℂ →L[ℝ] ℂ).prod Complex.conjCLE.toContinuousLinearMap) (1 : ℂ) = (1, 1) := by
    ext <;> simp
  have hcI : ((1 : ℂ →L[ℝ] ℂ).prod Complex.conjCLE.toContinuousLinearMap) Complex.I =
      (Complex.I, -Complex.I) := by
    ext <;> simp
  rw [Complex.planarWirtingerDeriv_eq_fderiv, hf.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', hc1, hcI]
  change (2 : ℂ)⁻¹ * (M (1, 1) - Complex.I • M (Complex.I, -Complex.I)) = M (1, 0)
  rw [← ContinuousLinearMap.map_smul, ← ContinuousLinearMap.map_sub,
    show ((1 : ℂ), (1 : ℂ)) - Complex.I • (Complex.I, -Complex.I) = (2 : ℂ) • (1, 0) by
      ext <;> simp; norm_num,
    ContinuousLinearMap.map_smul, smul_eq_mul]
  ring

private lemma contDiffOn_antiHolKernel {α : ℝ} {b : ℕ → ℂ}
    (hb : ∀ R : ℝ, 1 < R → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ‖b k‖ ≤ C * R ^ k) :
    ContDiffOn ℝ ⊤
      (fun z : ℂ ↦ ∑' k : ℕ, b k * (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1))
      Complex.openUnitDisk := by
  rw [Complex.isOpen_openUnitDisk.contDiffOn_iff]
  intro z₀ hz₀
  obtain ⟨r, hr_gt, hr_lt⟩ := exists_between (Complex.mem_openUnitDisk_iff.mp hz₀)
  obtain ⟨_, _, hderiv, _⟩ :=
    hasFDerivAt_antiHolLift α hb (lt_of_le_of_lt (norm_nonneg z₀) hr_gt) hr_lt
  let G : ℂ × ℂ → ℂ := fun q ↦ ∑' k : ℕ, antiHolLiftTerm α b k q
  have hG_diff : DifferentiableOn ℂ G (Metric.ball (0 : ℂ × ℂ) r) := fun p hp ↦
    (hderiv p hp).differentiableAt.differentiableWithinAt
  have hG_cd : ContDiffOn ℝ ⊤ G (Metric.ball (0 : ℂ × ℂ) r) :=
    (hG_diff.contDiffOn_of_finiteDimensional Metric.isOpen_ball).restrict_scalars ℝ
  have hcomp : ContDiffOn ℝ ⊤ (fun w : ℂ ↦ G (w, star w)) (Metric.ball (0 : ℂ) r) := by
    refine hG_cd.comp (contDiff_id.prodMk Complex.conjCLE.contDiff).contDiffOn fun w hw ↦ ?_
    rw [mem_ball_zero_iff] at hw ⊢; rwa [Prod.norm_def, norm_star, max_self]
  have heq : Set.EqOn (fun w : ℂ ↦ G (w, star w))
      (fun z : ℂ ↦ ∑' k : ℕ, b k * (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1))
      (Metric.ball (0 : ℂ) r) := fun w hw ↦
    (antiHolKernel_eq_lift b
      (Complex.mem_openUnitDisk_iff.mpr ((mem_ball_zero_iff.mp hw).trans hr_lt))).symm
  exact (hcomp.congr heq.symm).contDiffAt
    (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hr_gt))

private lemma wirtingerBar_antiHolKernel {α : ℝ} {b : ℕ → ℂ}
    (hb : ∀ R : ℝ, 1 < R → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ‖b k‖ ≤ C * R ^ k)
    {z : ℂ} (hz : z ∈ Complex.openUnitDisk) :
    Complex.planarWirtingerDerivBar
        (fun w : ℂ ↦ ∑' k : ℕ, b k * (kernelP α (k + 1) (‖w‖ ^ 2) : ℂ) * (star w) ^ (k + 1)) z =
      (((1 - ‖z‖ ^ 2) ^ α : ℝ) : ℂ) * ∑' k : ℕ, b k * (star z) ^ k := by
  obtain ⟨r, hr_gt, hr_lt⟩ := exists_between (Complex.mem_openUnitDisk_iff.mp hz)
  obtain ⟨L, hL_term, hderiv, hL_sum⟩ :=
    hasFDerivAt_antiHolLift α hb (lt_of_le_of_lt (norm_nonneg z) hr_gt) hr_lt
  let G : ℂ × ℂ → ℂ := fun q ↦ ∑' k : ℕ, antiHolLiftTerm α b k q
  let φ : ℂ → ℂ × ℂ := fun w ↦ (w, star w)
  have hφ_fd : ∀ v : ℂ,
      HasFDerivAt φ ((1 : ℂ →L[ℝ] ℂ).prod Complex.conjCLE.toContinuousLinearMap) v :=
    fun v ↦ (hasFDerivAt_id v).prodMk Complex.conjCLE.hasFDerivAt
  have hp_mem : φ z ∈ Metric.ball (0 : ℂ × ℂ) r := by
    rw [mem_ball_zero_iff, Prod.norm_def, norm_star, max_self]; exact hr_gt
  have hev : (fun w : ℂ ↦ ∑' k : ℕ, b k * (kernelP α (k + 1) (‖w‖ ^ 2) : ℂ) * (star w) ^ (k + 1))
      =ᶠ[𝓝 z] G ∘ φ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hr_gt)] with w hw
    exact antiHolKernel_eq_lift b
      (Complex.mem_openUnitDisk_iff.mpr ((mem_ball_zero_iff.mp hw).trans hr_lt))
  rw [hev.planarWirtingerDerivBar,
    conj_lift_wirtingerBar _ (((hderiv (φ z) hp_mem).restrictScalars ℝ).comp z (hφ_fd z))]
  have htsum := (ContinuousLinearMap.apply ℂ ℂ ((0, 1) : ℂ × ℂ)).map_tsum (hL_sum (φ z) hp_mem)
  change (∑' k : ℕ, L k (φ z)) (0, 1) = ∑' k : ℕ, L k (φ z) (0, 1) at htsum
  rw [htsum]
  have hterm (k : ℕ) :
      L k (φ z) (0, 1) = b k * ((((1 - ‖z‖ ^ 2) ^ α : ℝ) : ℂ) * (star z) ^ k) := by
    have hL_f := ((hL_term k (φ z) hp_mem).restrictScalars ℝ).comp z (hφ_fd z)
    have hev_k : (fun w : ℂ ↦ b k * (kernelP α (k + 1) (‖w‖ ^ 2) : ℂ) * (star w) ^ (k + 1))
        =ᶠ[𝓝 z] antiHolLiftTerm α b k ∘ φ := by
      filter_upwards [Complex.isOpen_openUnitDisk.mem_nhds hz] with w hw
      simp only [Function.comp_apply, φ, antiHolLiftTerm, mul_star_eq w,
        kernelPComplex_ofReal (norm_sq_mem_Ioo hw), mul_assoc]
    rw [← conj_lift_wirtingerBar _ hL_f, ← hev_k.planarWirtingerDerivBar]
    have hdiff_k : DifferentiableAt ℝ
        (fun w : ℂ ↦ (kernelP α (k + 1) (‖w‖ ^ 2) : ℂ) * (star w) ^ (k + 1)) z :=
      ((contDiffOn_kernelP_norm_sq_mul_star_pow α k).contDiffAt
        (Complex.isOpen_openUnitDisk.mem_nhds hz)).differentiableAt (by decide)
    have hpull : (fun w : ℂ ↦ b k * (kernelP α (k + 1) (‖w‖ ^ 2) : ℂ) * (star w) ^ (k + 1)) =
        fun w ↦ b k * ((kernelP α (k + 1) (‖w‖ ^ 2) : ℂ) * (star w) ^ (k + 1)) := by
      ext w; ring
    rw [hpull, planarWirtingerDerivBar_mul (differentiableAt_const (b k)) hdiff_k,
      Complex.planarWirtingerDerivBar_const, mul_zero, add_zero,
      planarWirtingerDerivBar_kernelP_mul_star_pow α k hz]
  simp_rw [hterm, ← mul_assoc, mul_comm (b _) (((1 - ‖z‖ ^ 2) ^ α : ℝ) : ℂ), mul_assoc]
  have hstar_disk : star z ∈ Complex.openUnitDisk := by
    simpa [Complex.mem_openUnitDisk_iff, norm_star] using hz
  exact (summable_of_norm_le_disk hb hstar_disk).tsum_mul_left (((1 - ‖z‖ ^ 2) ^ α : ℝ) : ℂ)

private lemma wirtinger_antiHolKernel_zero {α : ℝ} {b : ℕ → ℂ}
    (hb : ∀ R : ℝ, 1 < R → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ‖b k‖ ≤ C * R ^ k) :
    Complex.planarWirtingerDeriv
        (fun w : ℂ ↦ ∑' k : ℕ, b k * (kernelP α (k + 1) (‖w‖ ^ 2) : ℂ) * (star w) ^ (k + 1))
        0 = 0 := by
  obtain ⟨L, hL_term, hderiv, hL_sum⟩ :=
    hasFDerivAt_antiHolLift α hb (r := 1 / 2) (by norm_num) (by norm_num)
  let G : ℂ × ℂ → ℂ := fun q ↦ ∑' k : ℕ, antiHolLiftTerm α b k q
  let φ : ℂ → ℂ × ℂ := fun w ↦ (w, star w)
  have hφ_fd : HasFDerivAt φ ((1 : ℂ →L[ℝ] ℂ).prod Complex.conjCLE.toContinuousLinearMap) 0 :=
    (hasFDerivAt_id (0 : ℂ)).prodMk Complex.conjCLE.hasFDerivAt
  have hp_mem : (0 : ℂ × ℂ) ∈ Metric.ball (0 : ℂ × ℂ) (1 / 2) := by simp
  have hG0 : HasFDerivAt G (∑' k : ℕ, L k (0, 0)) (φ 0) := by
    simpa [φ] using hderiv (0, 0) hp_mem
  have hev : (fun w : ℂ ↦ ∑' k : ℕ, b k * (kernelP α (k + 1) (‖w‖ ^ 2) : ℂ) * (star w) ^ (k + 1))
      =ᶠ[𝓝 0] G ∘ φ := by
    have hball : Metric.ball (0 : ℂ) (1 / 2) ∈ 𝓝 (0 : ℂ) :=
      Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by norm_num : ‖(0 : ℂ)‖ < 1 / 2))
    filter_upwards [hball] with w hw
    exact antiHolKernel_eq_lift b
      (Complex.mem_openUnitDisk_iff.mpr ((mem_ball_zero_iff.mp hw).trans (by norm_num)))
  rw [hev.planarWirtingerDeriv,
    conj_lift_wirtinger _ ((hG0.restrictScalars ℝ).comp 0 hφ_fd)]
  have htsum := (ContinuousLinearMap.apply ℂ ℂ ((1, 0) : ℂ × ℂ)).map_tsum (hL_sum (0, 0) hp_mem)
  change (∑' k : ℕ, L k (0, 0)) (1, 0) = ∑' k : ℕ, L k (0, 0) (1, 0) at htsum
  rw [htsum]
  have h0 (k : ℕ) : L k (0, 0) (1, 0) = 0 := by
    have hline : HasDerivAt (fun t : ℂ ↦ antiHolLiftTerm α b k (t, 0)) (L k (0, 0) (1, 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := antiHolLiftTerm α b k) (f := fun t : ℂ ↦ (t, (0 : ℂ)))
        0 (hL_term k (0, 0) hp_mem) ((hasDerivAt_id (0 : ℂ)).prodMk (hasDerivAt_const _ _))
    have hzero_fn : (fun t : ℂ ↦ antiHolLiftTerm α b k (t, 0)) = fun _ ↦ 0 := by
      ext t; simp [antiHolLiftTerm]
    rw [hzero_fn] at hline
    exact (hasDerivAt_const (0 : ℂ) (0 : ℂ)).unique hline |>.symm
  simp [h0]

private lemma hasAlphaSeries_split_bounds {c : ℤ → ℂ} (hc : HasUnitConvergenceRadius c) :
    (∀ R : ℝ, 1 < R → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ‖c (k : ℤ)‖ ≤ C * R ^ k) ∧
      (∀ R : ℝ, 1 < R → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ‖c (-(k + 1 : ℤ))‖ ≤ C * R ^ k) := by
  refine ⟨fun R hR ↦ ?_, fun R hR ↦ ?_⟩
  · obtain ⟨C, hC0, hC⟩ := hc.exists_norm_le hR
    exact ⟨C, hC0, fun k ↦ by simpa using hC (k : ℤ)⟩
  · obtain ⟨C, hC0, hC⟩ := hc.exists_norm_le hR
    refine ⟨C * R, by positivity, fun k ↦ ?_⟩
    have hk := hC (-(k + 1 : ℤ))
    have hnat : (-(k + 1 : ℤ)).natAbs = k + 1 := by omega
    rw [hnat, pow_succ'] at hk
    linarith

private lemma wirtingerBar_of_hasAlphaSeries {α : ℝ} {u : ℂ → ℂ} {c : ℤ → ℂ}
    (hu : HasAlphaSeries α u c) {z : ℂ} (hz : z ∈ Complex.openUnitDisk) :
    Complex.planarWirtingerDerivBar u z =
      (((1 - ‖z‖ ^ 2) ^ α : ℝ) : ℂ) * ∑' k : ℕ, c (-(k + 1 : ℤ)) * (star z) ^ k := by
  obtain ⟨hc, hser⟩ := hasAlphaSeries_iff.mp hu
  obtain ⟨ha, hb⟩ := hasAlphaSeries_split_bounds hc
  let u₁ : ℂ → ℂ := fun w ↦ ∑' k : ℕ, c (k : ℤ) * w ^ k
  let u₂ : ℂ → ℂ := fun w ↦
    ∑' k : ℕ, c (-(k + 1 : ℤ)) * (kernelP α (k + 1) (‖w‖ ^ 2) : ℂ) * (star w) ^ (k + 1)
  have hz_nhds : Complex.openUnitDisk ∈ 𝓝 z := Complex.isOpen_openUnitDisk.mem_nhds hz
  have hev : u =ᶠ[𝓝 z] fun w ↦ u₁ w + u₂ w :=
    Filter.eventuallyEq_of_mem hz_nhds fun w hw ↦ (hser w hw).2.2
  have hu₁_d : DifferentiableAt ℂ u₁ z :=
    (differentiableOn_holSeries ha z hz).differentiableAt hz_nhds
  have hu₂_d : DifferentiableAt ℝ u₂ z :=
    ((contDiffOn_antiHolKernel hb).contDiffAt hz_nhds).differentiableAt (by decide)
  rw [hev.planarWirtingerDerivBar,
    Complex.planarWirtingerDerivBar_add (DifferentiableAt.restrictScalars ℝ hu₁_d) hu₂_d,
    Complex.planarWirtingerDerivBar_of_differentiableAt hu₁_d, zero_add,
    wirtingerBar_antiHolKernel hb hz]

/-- Every mapping $u$ represented by an $\alpha$-harmonic series `HasAlphaSeries α u c` is
real-analytic (`ContDiffOn ℝ ⊤`) on `Complex.openUnitDisk`. -/
theorem contDiffOn_of_hasAlphaSeries {α : ℝ} {u : ℂ → ℂ} {c : ℤ → ℂ}
    (hu : HasAlphaSeries α u c) : ContDiffOn ℝ ⊤ u Complex.openUnitDisk := by
  obtain ⟨hc, hser⟩ := hasAlphaSeries_iff.mp hu
  obtain ⟨ha, hb⟩ := hasAlphaSeries_split_bounds hc
  have hsum_cd : ContDiffOn ℝ ⊤
      (fun z : ℂ ↦ (∑' k : ℕ, c (k : ℤ) * z ^ k) +
        ∑' k : ℕ, c (-(k + 1 : ℤ)) * (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1))
      Complex.openUnitDisk :=
    (contDiffOn_holSeries ha).add (contDiffOn_antiHolKernel hb)
  exact hsum_cd.congr fun z hz ↦ (hser z hz).2.2

/-- Backward direction of Theorem 1.1 (\cite{Olofsson2013}, \eqref{1.5}): if $\alpha > -1$ and $u$
has an $\alpha$-harmonic power series expansion `HasAlphaSeries α u c`, then $u$ is
$\alpha$-harmonic (`IsAlphaHarmonic α u`). -/
theorem alphaHarmonic_of_hasAlphaSeries {α : ℝ} (hα : -1 < α) {u : ℂ → ℂ} {c : ℤ → ℂ}
    (hu : HasAlphaSeries α u c) : IsAlphaHarmonic α u := by
  obtain ⟨hc, _⟩ := hasAlphaSeries_iff.mp hu
  obtain ⟨_, hb⟩ := hasAlphaSeries_split_bounds hc
  refine isAlphaHarmonic_iff.mpr
    ⟨hα, (contDiffOn_of_hasAlphaSeries hu).of_le (by simp), fun z hz ↦ ?_⟩
  rw [alphaLaplacian_apply]
  let H : ℂ → ℂ := fun w ↦ ∑' k : ℕ, c (-(k + 1 : ℤ)) * w ^ k
  have hev_bar : (fun w ↦ alphaWeightInv α w * Complex.planarWirtingerDerivBar u w) =ᶠ[𝓝 z]
      fun w ↦ H (star w) := by
    filter_upwards [Complex.isOpen_openUnitDisk.mem_nhds hz] with w hw
    rw [wirtingerBar_of_hasAlphaSeries hu hw, alphaWeightInv_apply, ← mul_assoc,
      ← Complex.ofReal_mul]
    have hpos : 0 < 1 - ‖w‖ ^ 2 := by
      simpa only [one_mul] using one_sub_mul_norm_sq_pos hw ⟨zero_le_one, le_rfl⟩
    rw [← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero, Complex.ofReal_one, one_mul]
  rw [hev_bar.planarWirtingerDeriv]
  have hstar_disk : star z ∈ Complex.openUnitDisk := by
    simpa [Complex.mem_openUnitDisk_iff, norm_star] using hz
  have hH_at : DifferentiableAt ℂ H (star z) :=
    (differentiableOn_holSeries hb (star z) hstar_disk).differentiableAt
      (Complex.isOpen_openUnitDisk.mem_nhds hstar_disk)
  have hcomp := Complex.planarWirtingerDeriv_comp_of_differentiableAt_left
    (g := H) (F := (star : ℂ → ℂ)) (z := z) hH_at Complex.conjCLE.differentiableAt
  change Complex.planarWirtingerDeriv (fun w ↦ H (star w)) z = _ at hcomp
  have hc0 : Complex.planarWirtingerDeriv (star : ℂ → ℂ) z = 0 := by simp
  rw [hcomp, hc0, mul_zero]

/-! ### Forward Theorem 1.1, Uniqueness, Coefficient Formulas, and $S_{H_\alpha}$ Corollary -/

private lemma hasUnitRadius_int_of_nat {a b : ℕ → ℂ}
    (ha : ∀ z ∈ Complex.openUnitDisk, Summable fun k : ℕ ↦ a k * z ^ k)
    (hb : ∀ z ∈ Complex.openUnitDisk, Summable fun k : ℕ ↦ b k * z ^ k) :
    HasUnitConvergenceRadius (fun k : ℤ ↦ if 0 ≤ k then a k.toNat else b (k.natAbs - 1)) := by
  rw [hasUnitConvergenceRadius_iff]
  intro R hR
  obtain ⟨N₁, hN₁⟩ := eventually_norm_le_pow_of_summable ha hR
  obtain ⟨N₂, hN₂⟩ := eventually_norm_le_pow_of_summable hb hR
  let M : ℕ := max (max N₁ (N₂ + 1)) 1
  have hfin : {k : ℤ | k.natAbs ≤ M}.Finite :=
    (Set.finite_Icc (-(M : ℤ)) (M : ℤ)).subset fun k hk ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hk ⊢; omega
  rw [Filter.eventually_cofinite]
  refine hfin.subset fun k hk ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le] at hk ⊢
  by_contra hM
  rw [not_le] at hM
  have hle : ‖if 0 ≤ k then a k.toNat else b (k.natAbs - 1)‖ ≤ R ^ k.natAbs := by
    by_cases hk0 : 0 ≤ k
    · simp only [hk0, ↓reduceIte]
      have hto : k.toNat = k.natAbs := by omega
      rw [hto]; exact hN₁ k.natAbs (by omega)
    · simp only [hk0, ↓reduceIte]
      exact (hN₂ (k.natAbs - 1) (by omega)).trans (pow_le_pow_right₀ hR.le (Nat.sub_le _ _))
  have hk_pos : (0 : ℝ) < k.natAbs := Nat.cast_pos.mpr (by omega)
  have hroot : ‖if 0 ≤ k then a k.toNat else b (k.natAbs - 1)‖ ^ ((k.natAbs : ℝ)⁻¹) ≤ R := by
    calc ‖if 0 ≤ k then a k.toNat else b (k.natAbs - 1)‖ ^ ((k.natAbs : ℝ)⁻¹)
        ≤ (R ^ k.natAbs) ^ ((k.natAbs : ℝ)⁻¹) :=
          Real.rpow_le_rpow (norm_nonneg _) hle (by positivity)
      _ = R := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), mul_inv_cancel₀ hk_pos.ne',
            Real.rpow_one]
  exact not_le_of_gt hk hroot

private lemma taylor_hasSum_disk {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g Complex.openUnitDisk)
    {z : ℂ} (hz : z ∈ Complex.openUnitDisk) :
    HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ * iteratedDeriv k g 0) * z ^ k) (g z) := by
  rw [Complex.openUnitDisk_def] at hz hg
  exact (Complex.hasSum_taylorSeries_on_ball hg hz).congr_fun fun k ↦ by
    simp [smul_eq_mul, mul_comm, mul_left_comm]

/-- Forward direction of Theorem 1.1 (\cite{Olofsson2013}, \eqref{1.5}): every $\alpha$-harmonic
mapping $u$ on `Complex.openUnitDisk` ($\alpha > -1$) admits an $\alpha$-harmonic power series
expansion `HasAlphaSeries α u c`. -/
theorem hasAlphaSeries_of_isAlphaHarmonic {α : ℝ} {u : ℂ → ℂ} (hu : IsAlphaHarmonic α u) :
    ∃ c : ℤ → ℂ, HasAlphaSeries α u c := by
  obtain ⟨_, hcd, hlap⟩ := isAlphaHarmonic_iff.mp hu
  let F : ℂ → ℂ := fun w ↦ alphaWeightInv α w * Complex.planarWirtingerDerivBar u w
  let H : ℂ → ℂ := fun z ↦ F (star z)
  have hbar_cd : ContDiffOn ℝ 1 (Complex.planarWirtingerDerivBar u) Complex.openUnitDisk := by
    simpa [Complex.planarWirtingerDerivBar_def] using
      ContDiffOn.conjWirtingerDeriv_apply_of_isOpen hcd Complex.isOpen_openUnitDisk (m := 1)
        (by decide) 1
  have hwt_cd : ContDiffOn ℝ ⊤ (alphaWeightInv α) Complex.openUnitDisk := by
    have hrpow : ContDiffOn ℝ ⊤ (fun w : ℂ ↦ (1 - ‖w‖ ^ 2) ^ (-α)) Complex.openUnitDisk :=
      (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn.rpow_const_of_ne fun w hw ↦
        (by simpa only [one_mul] using one_sub_mul_norm_sq_pos hw ⟨zero_le_one, le_rfl⟩ :
          0 < 1 - ‖w‖ ^ 2).ne'
    simpa only [alphaWeightInv_def, Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.contDiff.comp_contDiffOn hrpow
  have hF_diff : DifferentiableOn ℝ F Complex.openUnitDisk :=
    (hwt_cd.differentiableOn (by decide)).mul (hbar_cd.differentiableOn (by decide))
  have hH_diff : DifferentiableOn ℂ H Complex.openUnitDisk := fun z hz ↦ by
    have hstar_disk : star z ∈ Complex.openUnitDisk := by
      simpa [Complex.mem_openUnitDisk_iff, norm_star] using hz
    have hF_at : DifferentiableAt ℝ F (star z) :=
      (hF_diff (star z) hstar_disk).differentiableAt
        (Complex.isOpen_openUnitDisk.mem_nhds hstar_disk)
    have hbar0 : Complex.planarWirtingerDerivBar H z = 0 := by
      have hc := Complex.planarWirtingerDerivBar_comp hF_at Complex.conjCLE.differentiableAt
      change Complex.planarWirtingerDerivBar (fun w ↦ F (star w)) z = _ at hc
      have hconj_bar : Complex.planarWirtingerDerivBar (star : ℂ → ℂ) z = 1 := by simp
      have hconj_z : Complex.planarWirtingerDeriv (star : ℂ → ℂ) z = 0 := by simp
      have hF_z : Complex.planarWirtingerDeriv F (star z) = 0 := by
        simpa [F, alphaLaplacian_apply] using hlap (star z) hstar_disk
      rw [hc, hF_z, hconj_bar, hconj_z]; simp
    exact ((Complex.differentiableAt_iff_planarWirtingerDerivBar_eq_zero
      (hF_at.comp z Complex.conjCLE.differentiableAt)).mpr hbar0).differentiableWithinAt
  let b : ℕ → ℂ := fun m ↦ (m.factorial : ℂ)⁻¹ * iteratedDeriv m H 0
  have hb_sum : ∀ z ∈ Complex.openUnitDisk, Summable fun m : ℕ ↦ b m * z ^ m :=
    fun z hz ↦ (taylor_hasSum_disk hH_diff hz).summable
  have hb_bd : ∀ R : ℝ, 1 < R → ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ‖b m‖ ≤ C * R ^ m :=
    fun R hR ↦ norm_le_of_summable_disk hb_sum hR
  let v : ℂ → ℂ := fun z ↦
    ∑' m : ℕ, b m * (kernelP α (m + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (m + 1)
  let h : ℂ → ℂ := fun z ↦ u z - v z
  have hv_cd : ContDiffOn ℝ ⊤ v Complex.openUnitDisk := contDiffOn_antiHolKernel hb_bd
  have hh_diff : DifferentiableOn ℂ h Complex.openUnitDisk := fun z hz ↦ by
    have hz_nhds : Complex.openUnitDisk ∈ 𝓝 z := Complex.isOpen_openUnitDisk.mem_nhds hz
    have hu_at : DifferentiableAt ℝ u z := (hcd.contDiffAt hz_nhds).differentiableAt (by decide)
    have hv_at : DifferentiableAt ℝ v z := (hv_cd.contDiffAt hz_nhds).differentiableAt (by decide)
    have hbar_sub : Complex.planarWirtingerDerivBar (u - v) z =
        Complex.planarWirtingerDerivBar u z - Complex.planarWirtingerDerivBar v z := by
      change TauCeti.conjWirtingerDeriv (u - v) z 1 = _
      rw [TauCeti.conjWirtingerDeriv_sub hu_at hv_at, sub_apply]; rfl
    have hstar_disk : star z ∈ Complex.openUnitDisk := by
      simpa [Complex.mem_openUnitDisk_iff, norm_star] using hz
    have hv_bar : Complex.planarWirtingerDerivBar v z = Complex.planarWirtingerDerivBar u z := by
      rw [wirtingerBar_antiHolKernel hb_bd hz, (taylor_hasSum_disk hH_diff hstar_disk).tsum_eq]
      dsimp only [H, F]
      rw [star_star, ← mul_assoc, alphaWeightInv_apply, ← Complex.ofReal_mul]
      have hpos : 0 < 1 - ‖z‖ ^ 2 := by
        simpa only [one_mul] using one_sub_mul_norm_sq_pos hz ⟨zero_le_one, le_rfl⟩
      rw [← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, Complex.ofReal_one, one_mul]
    exact ((Complex.differentiableAt_iff_planarWirtingerDerivBar_eq_zero (hu_at.sub hv_at)).mpr
      (by rw [hbar_sub, hv_bar, sub_self])).differentiableWithinAt
  let a : ℕ → ℂ := fun k ↦ (k.factorial : ℂ)⁻¹ * iteratedDeriv k h 0
  have ha_sum : ∀ z ∈ Complex.openUnitDisk, Summable fun k : ℕ ↦ a k * z ^ k :=
    fun z hz ↦ (taylor_hasSum_disk hh_diff hz).summable
  let c : ℤ → ℂ := fun k ↦ if 0 ≤ k then a k.toNat else b (k.natAbs - 1)
  refine ⟨c, hasAlphaSeries_iff.mpr ⟨hasUnitRadius_int_of_nat ha_sum hb_sum, fun z hz ↦ ?_⟩⟩
  have hc_pos (k : ℕ) : c (k : ℤ) = a k := by simp [c]
  have hc_neg (k : ℕ) : c (-(k + 1 : ℤ)) = b k := by
    have hnot : ¬ (0 : ℤ) ≤ -(k + 1 : ℤ) := by omega
    have hnat : (-(k + 1 : ℤ)).natAbs - 1 = k := by omega
    simp only [c, hnot, ↓reduceIte, hnat]
  simp_rw [hc_pos, hc_neg]
  refine ⟨ha_sum z hz, summable_antiHolKernel hb_bd hz, ?_⟩
  rw [(taylor_hasSum_disk hh_diff hz).tsum_eq]; simp [h, v]

/-- Theorem 1.1 (\cite{Olofsson2013}, \eqref{1.5}): for $\alpha > -1$, a mapping $u$ is
$\alpha$-harmonic on `Complex.openUnitDisk` if and only if it admits an $\alpha$-harmonic power
series expansion `HasAlphaSeries α u c`. -/
theorem isAlphaHarmonic_iff_exists_hasAlphaSeries {α : ℝ} (hα : -1 < α) {u : ℂ → ℂ} :
    IsAlphaHarmonic α u ↔ ∃ c : ℤ → ℂ, HasAlphaSeries α u c :=
  ⟨hasAlphaSeries_of_isAlphaHarmonic, fun ⟨_, hc⟩ ↦ alphaHarmonic_of_hasAlphaSeries hα hc⟩

/-- Coefficient formula $c_1 = \partial_z u(0)$ for an $\alpha$-harmonic series. -/
theorem HasAlphaSeries.coeff_one_eq_wirtinger {α : ℝ} {u : ℂ → ℂ} {c : ℤ → ℂ}
    (hu : HasAlphaSeries α u c) : c 1 = Complex.planarWirtingerDeriv u 0 := by
  obtain ⟨hc, hser⟩ := hasAlphaSeries_iff.mp hu
  obtain ⟨ha, hb⟩ := hasAlphaSeries_split_bounds hc
  let u₁ : ℂ → ℂ := fun w ↦ ∑' k : ℕ, c (k : ℤ) * w ^ k
  let u₂ : ℂ → ℂ := fun w ↦
    ∑' k : ℕ, c (-(k + 1 : ℤ)) * (kernelP α (k + 1) (‖w‖ ^ 2) : ℂ) * (star w) ^ (k + 1)
  have hz0 : (0 : ℂ) ∈ Complex.openUnitDisk := by simp
  have hnhds : Complex.openUnitDisk ∈ 𝓝 (0 : ℂ) := Complex.isOpen_openUnitDisk.mem_nhds hz0
  have hev : u =ᶠ[𝓝 (0 : ℂ)] fun w ↦ u₁ w + u₂ w :=
    Filter.eventuallyEq_of_mem hnhds fun w hw ↦ (hser w hw).2.2
  have hu₁_c : DifferentiableAt ℂ u₁ 0 :=
    (differentiableOn_holSeries ha 0 hz0).differentiableAt hnhds
  have hu₂_r : DifferentiableAt ℝ u₂ 0 :=
    ((contDiffOn_antiHolKernel hb).contDiffAt hnhds).differentiableAt (by decide)
  rw [hev.planarWirtingerDeriv,
    Complex.planarWirtingerDeriv_add (DifferentiableAt.restrictScalars ℝ hu₁_c) hu₂_r,
    Complex.planarWirtingerDeriv_of_differentiableAt hu₁_c,
    deriv_holSeries_zero ha, wirtinger_antiHolKernel_zero hb, add_zero]
  rfl

/-- Coefficient formula $c_{-1} = \partial_{\bar z} u(0)$ for an $\alpha$-harmonic series. -/
theorem HasAlphaSeries.coeff_neg_one_eq_wirtingerBar {α : ℝ} {u : ℂ → ℂ} {c : ℤ → ℂ}
    (hu : HasAlphaSeries α u c) : c (-1) = Complex.planarWirtingerDerivBar u 0 := by
  have hz0 : (0 : ℂ) ∈ Complex.openUnitDisk := by simp
  rw [wirtingerBar_of_hasAlphaSeries hu hz0]
  have hsum : (∑' k : ℕ, c (-(k + 1 : ℤ)) * (star (0 : ℂ)) ^ k) = c (-1) := by
    rw [tsum_eq_single 0]
    · simp
    · intro k hk
      simp [hk]
  rw [hsum]
  simp

private lemma eq_of_holSeries_eq {a₁ a₂ : ℕ → ℂ}
    (ha₁ : ∀ R : ℝ, 1 < R → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ‖a₁ k‖ ≤ C * R ^ k)
    (ha₂ : ∀ R : ℝ, 1 < R → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ‖a₂ k‖ ≤ C * R ^ k)
    (heq : ∀ z ∈ Complex.openUnitDisk,
      (∑' k : ℕ, a₁ k * z ^ k) = ∑' k : ℕ, a₂ k * z ^ k) :
    ∀ k : ℕ, a₁ k = a₂ k := by
  have hfp (a : ℕ → ℂ) (ha : ∀ R : ℝ, 1 < R → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ‖a k‖ ≤ C * R ^ k) :
      HasFPowerSeriesAt (fun z : ℂ ↦ ∑' k : ℕ, a k * z ^ k)
        (FormalMultilinearSeries.ofScalars ℂ a) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Complex.isOpen_openUnitDisk.mem_nhds (by simp : (0 : ℂ) ∈ _)] with z hz
    rw [zero_add]
    refine (summable_of_norm_le_disk ha hz).hasSum.congr_fun fun k ↦ ?_
    rw [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm]
  have hev : (fun z : ℂ ↦ ∑' k : ℕ, a₁ k * z ^ k) =ᶠ[𝓝 0]
      fun z : ℂ ↦ ∑' k : ℕ, a₂ k * z ^ k :=
    Filter.eventuallyEq_of_mem (Complex.isOpen_openUnitDisk.mem_nhds (by simp)) heq
  have hser := (hfp a₁ ha₁).eq_formalMultilinearSeries_of_eventually (hfp a₂ ha₂) hev
  intro k
  have hcoeff := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff k) hser
  simpa [FormalMultilinearSeries.coeff_ofScalars] using hcoeff

/-- Uniqueness of the $\alpha$-harmonic series coefficients (Theorem 1.1): if $u$ has two
representations `HasAlphaSeries α u c₁` and `HasAlphaSeries α u c₂`, then `c₁ = c₂`. -/
theorem HasAlphaSeries.unique_coeffs {α : ℝ} {u : ℂ → ℂ} {c₁ c₂ : ℤ → ℂ}
    (h₁ : HasAlphaSeries α u c₁) (h₂ : HasAlphaSeries α u c₂) : c₁ = c₂ := by
  obtain ⟨hc₁, hs₁⟩ := hasAlphaSeries_iff.mp h₁
  obtain ⟨hc₂, hs₂⟩ := hasAlphaSeries_iff.mp h₂
  obtain ⟨ha₁, hb₁⟩ := hasAlphaSeries_split_bounds hc₁
  obtain ⟨ha₂, hb₂⟩ := hasAlphaSeries_split_bounds hc₂
  have hneg : ∀ k : ℕ, c₁ (-(k + 1 : ℤ)) = c₂ (-(k + 1 : ℤ)) :=
    eq_of_holSeries_eq hb₁ hb₂ fun w hw ↦ by
      have hw_star : star w ∈ Complex.openUnitDisk := by
        simpa [Complex.mem_openUnitDisk_iff, norm_star] using hw
      have hb1 := wirtingerBar_of_hasAlphaSeries h₁ hw_star
      have hb2 := wirtingerBar_of_hasAlphaSeries h₂ hw_star
      rw [star_star] at hb1 hb2
      have hpos : 0 < 1 - ‖star w‖ ^ 2 := by
        simpa only [one_mul] using one_sub_mul_norm_sq_pos hw_star ⟨zero_le_one, le_rfl⟩
      have hwt_ne : (((1 - ‖star w‖ ^ 2) ^ α : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.rpow_pos_of_pos hpos α).ne'
      exact mul_left_cancel₀ hwt_ne (hb1.symm.trans hb2)
  have hpos : ∀ k : ℕ, c₁ (k : ℤ) = c₂ (k : ℤ) :=
    eq_of_holSeries_eq ha₁ ha₂ fun z hz ↦ by
      have hu1 := (hs₁ z hz).2.2
      have hu2 := (hs₂ z hz).2.2
      simp_rw [hneg] at hu1
      exact add_right_cancel (hu1.symm.trans hu2)
  ext k
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact hpos n
  · rcases n with _ | m
    · simpa using hpos 0
    · exact hneg m

/-- Corollary for $S_{H_\alpha}$ (Section 1, p. 4): if $u \in S_{H_\alpha}$ has series
representation `HasAlphaSeries α u c`, then $|c_{-1}| < 1$. -/
theorem shAlpha_coeff_neg_one_norm_lt_one {α : ℝ} {u : ℂ → ℂ} {c : ℤ → ℂ}
    (hu : u ∈ SHAlpha α) (hc : HasAlphaSeries α u c) : ‖c (-1)‖ < 1 := by
  rw [hc.coeff_neg_one_eq_wirtingerBar]
  exact norm_planarWirtingerDerivBar_zero_lt_one_of_mem_SHAlpha hu

end Papers.arxiv_2401_10434
