module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Voutilainen, "One-to-one
   correspondences between discrete multivariate stationary, self-similar and stationary
   increment fields", arXiv:2401.09909 (v1), https://arxiv.org/abs/2401.09909v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2401_09909.Increments

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Multivariate Fractional Brownian Sheets, Stationary Increments, and Self-Similarity

This module formalizes the two-sided fractional Brownian covariance kernel on $\mathbb{R}$, the
$N$-parameter fractional Brownian sheet covariance kernel on $\mathbb{R}^N$, scalar and
multivariate independent fractional Brownian sheets, discrete linear mixing $G_t = A B_t$ with
stationary increments and non-degenerate unit-cube increments, exponential-clock
$\Theta$-self-similarity of $B_{e^t}$ and $Y_{e^t} = A B_{e^t}$ under matrix commutation, and a
non-diagonal commuting positive-definite matrix tuple witness in $(S_+^2)^2_c$, proved in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2401_09909.twoSidedFbmCov`,
  `Papers.arxiv_2401_09909.isCovarianceKernel_twoSidedFbmCov`:
  two-sided fractional Brownian covariance kernel on $\mathbb{R}$ and its positive
  semidefiniteness for $0 < H \le 1$.
* `Papers.arxiv_2401_09909.fbsCov`, `Papers.arxiv_2401_09909.isCovarianceKernel_fbsCov`:
  $N$-parameter fractional Brownian sheet covariance kernel on $\mathbb{R}^N$ and Schur-product
  positive semidefiniteness for $0 < H_j \le 1$.
* `Papers.arxiv_2401_09909.IsFractionalBrownianSheet`,
  `Papers.arxiv_2401_09909.exists_isFractionalBrownianSheet`,
  `Papers.arxiv_2401_09909.IsFractionalBrownianSheet.eval_ae_eq_zero_of_coord_zero`,
  `Papers.arxiv_2401_09909.IsFractionalBrownianSheet.isContMultiSelfSimilar`,
  `Papers.arxiv_2401_09909.IsFractionalBrownianSheet.hasStationaryIncrements_discrete`,
  `Papers.arxiv_2401_09909.IsFractionalBrownianSheet.variance_unitCubeIncrement_one`:
  scalar fractional Brownian sheets, canonical Kolmogorov realization, coordinate-hyperplane
  vanishing, multi-self-similarity, discrete stationary increments, and unit-cube variance.
* `Papers.arxiv_2401_09909.IsMultivariateFractionalBrownianSheet`,
  `Papers.arxiv_2401_09909.exists_isMultivariateFractionalBrownianSheet`,
  `Papers.arxiv_2401_09909.discreteMixedSheet`, `Papers.arxiv_2401_09909.hurstDiagTuple`:
  multivariate independent fractional Brownian sheets, discrete linear mixing $G_t = A B_t$ with
  stationary increments, and exponential-clock $\Theta$-self-similarity of $B_{e^t}$ and
  $A B_{e^t}$.
* `Papers.arxiv_2401_09909.nonDiagCommPosDefTuple`,
  `Papers.arxiv_2401_09909.isCommPosDefTuple_nonDiagCommPosDefTuple`,
  `Papers.arxiv_2401_09909.not_isDiag_nonDiagCommPosDefTuple_zero`:
  non-diagonal commuting positive-definite witness in $(S_+^2)^2_c$.

## Source correspondence

* Subsection 2.2 (`\label{sec:results}`, lines 171–178): `twoSidedFbmCov`, `fbsCov`,
  `IsFractionalBrownianSheet`, `IsFractionalBrownianSheet.eval_ae_eq_zero_of_coord_zero`,
  `IsFractionalBrownianSheet.isContMultiSelfSimilar`, `hurstDiagTuple`,
  `IsMultivariateFractionalBrownianSheet`, and
  `IsMultivariateFractionalBrownianSheet.isContMultiSelfSimilar`.
* Subsection 2.4 (`\label{sec:ou}`, lines 463–476): `discreteMixedSheet`,
  `unitCubeIncrement_discreteMixedSheet`,
  `IsMultivariateFractionalBrownianSheet.hasStationaryIncrements_discreteMixedSheet`,
  `IsMultivariateFractionalBrownianSheet.isThetaSelfSimilar_expClockField`,
  `IsMultivariateFractionalBrownianSheet.isThetaSelfSimilar_toEuclideanLin_expClockField`,
  `commute_exp_intTupleMatrixOp_hurstDiagTuple_of_isDiag`,
  `exp_intTupleMatrixOp_hurstDiagTuple_const`, and
  `commute_exp_intTupleMatrixOp_hurstDiagTuple_of_eq_const`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped NNReal Real InnerProductSpace Topology

namespace Papers.arxiv_2401_09909

/-! ### Two-sided fractional Brownian and $N$-parameter sheet covariance kernels -/

/-- Two-sided fractional Brownian covariance kernel on $\mathbb{R}$ with Hurst exponent $H$:
$\frac{1}{2}(|s|^{2H} + |t|^{2H} - |t - s|^{2H})$. -/
noncomputable def twoSidedFbmCov (H : ℝ) (s t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (|s| ^ (2 * H) + |t| ^ (2 * H) - |t - s| ^ (2 * H))

theorem twoSidedFbmCov_def (H : ℝ) :
    twoSidedFbmCov H = fun s t : ℝ ↦
      (1 / 2 : ℝ) * (|s| ^ (2 * H) + |t| ^ (2 * H) - |t - s| ^ (2 * H)) := by rfl

@[simp, grind =]
theorem twoSidedFbmCov_apply (H : ℝ) (s t : ℝ) :
    twoSidedFbmCov H s t =
      (1 / 2 : ℝ) * (|s| ^ (2 * H) + |t| ^ (2 * H) - |t - s| ^ (2 * H)) := by rfl

theorem twoSidedFbmCov_symm (H : ℝ) (s t : ℝ) :
    twoSidedFbmCov H s t = twoSidedFbmCov H t s := by
  simp only [twoSidedFbmCov_apply, abs_sub_comm]
  ring

theorem twoSidedFbmCov_self {H : ℝ} (hH : H ≠ 0) (t : ℝ) :
    twoSidedFbmCov H t t = |t| ^ (2 * H) := by
  rw [twoSidedFbmCov_apply, sub_self, abs_zero, Real.zero_rpow (mul_ne_zero two_ne_zero hH)]
  ring

theorem twoSidedFbmCov_zero_left {H : ℝ} (hH : H ≠ 0) (t : ℝ) :
    twoSidedFbmCov H 0 t = 0 := by
  rw [twoSidedFbmCov_apply, sub_zero, abs_zero, Real.zero_rpow (mul_ne_zero two_ne_zero hH)]
  ring

theorem twoSidedFbmCov_zero_right {H : ℝ} (hH : H ≠ 0) (s : ℝ) :
    twoSidedFbmCov H s 0 = 0 := by
  rw [twoSidedFbmCov_symm, twoSidedFbmCov_zero_left hH]

theorem twoSidedFbmCov_one (s t : ℝ) : twoSidedFbmCov 1 s t = s * t := by
  rw [twoSidedFbmCov_apply, mul_one, Real.rpow_two, Real.rpow_two, Real.rpow_two, sq_abs, sq_abs,
    sq_abs]
  ring

theorem twoSidedFbmCov_scale (H a s t : ℝ) :
    twoSidedFbmCov H (a * s) (a * t) = |a| ^ (2 * H) * twoSidedFbmCov H s t := by
  have hsub : a * t - a * s = a * (t - s) := by ring
  rw [twoSidedFbmCov_apply, twoSidedFbmCov_apply, hsub, abs_mul, abs_mul, abs_mul,
    Real.mul_rpow (abs_nonneg a) (abs_nonneg s),
    Real.mul_rpow (abs_nonneg a) (abs_nonneg t),
    Real.mul_rpow (abs_nonneg a) (abs_nonneg (t - s))]
  ring

private theorem integrableOn_one_sub_cos_mul_rpow {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (a : ℝ) :
    IntegrableOn (fun y : ℝ ↦ (1 - Real.cos (a * y)) * y ^ (-(1 + 2 * H))) (Ioi (0 : ℝ)) := by
  have hmeas : Measurable fun y : ℝ ↦ (1 - Real.cos (a * y)) * y ^ (-(1 + 2 * H)) := by fun_prop
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine IntegrableOn.congr_set_ae ?_ Ioo_ae_eq_Ioc.symm
    have hdom : IntegrableOn (fun y : ℝ ↦ (a ^ 2 / 2) * y ^ (1 - 2 * H)) (Ioo (0 : ℝ) 1) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := 1 - 2 * H) (t := 1) zero_lt_one).mpr
        (by linarith)).const_mul (a ^ 2 / 2)
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hy0 : 0 < y := hy.1
    have hcos : 0 ≤ 1 - Real.cos (a * y) := sub_nonneg.mpr (Real.cos_le_one _)
    have hcos_le : 1 - Real.cos (a * y) ≤ (a * y) ^ 2 / 2 := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := a * y)]
    rw [Real.norm_of_nonneg (mul_nonneg hcos (Real.rpow_nonneg hy0.le _))]
    calc (1 - Real.cos (a * y)) * y ^ (-(1 + 2 * H))
        ≤ ((a * y) ^ 2 / 2) * y ^ (-(1 + 2 * H)) :=
          mul_le_mul_of_nonneg_right hcos_le (Real.rpow_nonneg hy0.le _)
      _ = (a ^ 2 / 2) * (y ^ (2 : ℝ) * y ^ (-(1 + 2 * H))) := by rw [Real.rpow_two]; ring
      _ = (a ^ 2 / 2) * y ^ (1 - 2 * H) := by
          rw [← Real.rpow_add hy0]; congr 2; ring
  · have hdom : IntegrableOn (fun y : ℝ ↦ 2 * y ^ (-(1 + 2 * H))) (Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul 2
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := zero_lt_one.trans hy
    have hcos : 0 ≤ 1 - Real.cos (a * y) := sub_nonneg.mpr (Real.cos_le_one _)
    have hcos_le : 1 - Real.cos (a * y) ≤ 2 := by linarith [Real.neg_one_le_cos (a * y)]
    rw [Real.norm_of_nonneg (mul_nonneg hcos (Real.rpow_nonneg hy0.le _))]
    exact mul_le_mul_of_nonneg_right hcos_le (Real.rpow_nonneg hy0.le _)

private theorem harmonic_weight_pos {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    0 < ∫ y in Ioi (0 : ℝ), (1 - Real.cos y) * y ^ (-(1 + 2 * H)) := by
  have hint :
      IntegrableOn (fun y : ℝ ↦ (1 - Real.cos y) * y ^ (-(1 + 2 * H))) (Ioi (0 : ℝ)) := by
    simpa [one_mul] using integrableOn_one_sub_cos_mul_rpow hH0 hH1 1
  have hsub : Icc (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun _ hy ↦ zero_lt_one.trans_le hy.1
  have hlow : ∀ y ∈ Icc (1 : ℝ) 2,
      (1 - Real.cos 1) * (2 : ℝ) ^ (-(1 + 2 * H)) ≤ (1 - Real.cos y) * y ^ (-(1 + 2 * H)) := by
    intro y hy
    have hcos_le : Real.cos y ≤ Real.cos 1 := by
      have h2pi : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      exact Real.strictAntiOn_cos.antitoneOn ⟨zero_le_one, by linarith⟩
        ⟨by linarith [hy.1], hy.2.trans h2pi⟩ hy.1
    have hpow_le : (2 : ℝ) ^ (-(1 + 2 * H)) ≤ y ^ (-(1 + 2 * H)) := by
      have hy_pos : 0 < y := zero_lt_one.trans_le hy.1
      rw [Real.rpow_neg zero_le_two, Real.rpow_neg hy_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hy_pos _)
        (Real.rpow_le_rpow hy_pos.le hy.2 (by linarith))
    exact mul_le_mul (by linarith) hpow_le (Real.rpow_nonneg zero_le_two _)
      (sub_nonneg.mpr (Real.cos_le_one y))
  have hconst_pos : 0 < (1 - Real.cos 1) * (2 : ℝ) ^ (-(1 + 2 * H)) := by
    have hcos1_lt : Real.cos 1 < 1 := by
      have h1pi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      have hlt :=
        Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨zero_le_one, h1pi⟩ zero_lt_one
      simpa [Real.cos_zero] using hlt
    exact mul_pos (sub_pos.mpr hcos1_lt) (Real.rpow_pos_of_pos two_pos _)
  have hIcc : (1 - Real.cos 1) * (2 : ℝ) ^ (-(1 + 2 * H)) ≤
      ∫ y in Icc (1 : ℝ) 2, (1 - Real.cos y) * y ^ (-(1 + 2 * H)) := by
    calc (1 - Real.cos 1) * (2 : ℝ) ^ (-(1 + 2 * H))
        = ∫ _ in Icc (1 : ℝ) 2, (1 - Real.cos 1) * (2 : ℝ) ^ (-(1 + 2 * H)) := by
            simp; ring
      _ ≤ ∫ y in Icc (1 : ℝ) 2, (1 - Real.cos y) * y ^ (-(1 + 2 * H)) :=
          setIntegral_mono_on (integrableOn_const (by simp))
            (hint.mono_set hsub) measurableSet_Icc hlow
  have hmono : (∫ y in Icc (1 : ℝ) 2, (1 - Real.cos y) * y ^ (-(1 + 2 * H))) ≤
      ∫ y in Ioi (0 : ℝ), (1 - Real.cos y) * y ^ (-(1 + 2 * H)) :=
    setIntegral_mono_set hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦
        mul_nonneg (sub_nonneg.mpr (Real.cos_le_one y)) (Real.rpow_nonneg (le_of_lt hy) _))
      (.of_forall hsub)
  exact hconst_pos.trans_le (hIcc.trans hmono)

private theorem harmonic_integral_scaling_abs {H : ℝ} (hH0 : 0 < H) (a : ℝ) :
    (∫ y in Ioi (0 : ℝ), (1 - Real.cos (a * y)) * y ^ (-(1 + 2 * H))) =
      (∫ y in Ioi (0 : ℝ), (1 - Real.cos y) * y ^ (-(1 + 2 * H))) * |a| ^ (2 * H) := by
  have hcos_abs (y : ℝ) : Real.cos (a * y) = Real.cos (|a| * y) := by
    rcases le_or_gt 0 a with ha | ha
    · rw [abs_of_nonneg ha]
    · rw [abs_of_neg ha, neg_mul, Real.cos_neg]
  simp_rw [hcos_abs]
  rcases (abs_nonneg a).eq_or_lt with ha0 | ha_pos
  · rw [← ha0]
    simp [Real.zero_rpow (mul_ne_zero two_ne_zero hH0.ne')]
  · have hscale : EqOn (fun y : ℝ ↦ (1 - Real.cos (|a| * y)) * y ^ (-(1 + 2 * H)))
        (fun y : ℝ ↦ |a| ^ (1 + 2 * H) *
          ((1 - Real.cos (|a| * y)) * (|a| * y) ^ (-(1 + 2 * H))))
        (Ioi (0 : ℝ)) := fun y hy ↦ by
      dsimp only
      rw [Real.mul_rpow ha_pos.le (le_of_lt hy), Real.rpow_neg ha_pos.le]
      have ha_pow : |a| ^ (1 + 2 * H) ≠ 0 := (Real.rpow_pos_of_pos ha_pos _).ne'
      field_simp [ha_pow]
    rw [setIntegral_congr_fun measurableSet_Ioi hscale, integral_const_mul]
    have hchg := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ (1 - Real.cos u) * u ^ (-(1 + 2 * H))) 0 ha_pos
    rw [mul_zero, smul_eq_mul] at hchg
    rw [hchg, ← mul_assoc, mul_comm (|a| ^ (1 + 2 * H)) |a|⁻¹,
      ← Real.rpow_neg_one |a|, ← Real.rpow_add ha_pos,
      show (-1 : ℝ) + (1 + 2 * H) = 2 * H by ring, mul_comm]

private theorem harmonic_trig_ident_real (H s t y : ℝ) :
    ((1 - Real.cos (s * y)) * (1 - Real.cos (t * y)) +
        Real.sin (s * y) * Real.sin (t * y)) * y ^ (-(1 + 2 * H)) =
      (1 - Real.cos (s * y)) * y ^ (-(1 + 2 * H)) +
        (1 - Real.cos (t * y)) * y ^ (-(1 + 2 * H)) -
        (1 - Real.cos ((t - s) * y)) * y ^ (-(1 + 2 * H)) := by
  have hsub : Real.cos ((t - s) * y) =
      Real.cos (t * y) * Real.cos (s * y) + Real.sin (t * y) * Real.sin (s * y) := by
    rw [sub_mul, Real.cos_sub]
  rw [hsub]
  ring

private theorem harmonic_twoSidedFbmCov_eq {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (s t : ℝ) :
    2 * (∫ y in Ioi (0 : ℝ), (1 - Real.cos y) * y ^ (-(1 + 2 * H))) * twoSidedFbmCov H s t =
      ∫ y in Ioi (0 : ℝ),
        ((1 - Real.cos (s * y)) * (1 - Real.cos (t * y)) +
          Real.sin (s * y) * Real.sin (t * y)) * y ^ (-(1 + 2 * H)) := by
  have hs := integrableOn_one_sub_cos_mul_rpow hH0 hH1 s
  have ht := integrableOn_one_sub_cos_mul_rpow hH0 hH1 t
  have hst := integrableOn_one_sub_cos_mul_rpow hH0 hH1 (t - s)
  have hsplit :
      (∫ y in Ioi (0 : ℝ),
        ((1 - Real.cos (s * y)) * (1 - Real.cos (t * y)) +
          Real.sin (s * y) * Real.sin (t * y)) * y ^ (-(1 + 2 * H))) =
      (∫ y in Ioi (0 : ℝ), (1 - Real.cos (s * y)) * y ^ (-(1 + 2 * H))) +
        (∫ y in Ioi (0 : ℝ), (1 - Real.cos (t * y)) * y ^ (-(1 + 2 * H))) -
        (∫ y in Ioi (0 : ℝ), (1 - Real.cos ((t - s) * y)) * y ^ (-(1 + 2 * H))) := by
    rw [funext (harmonic_trig_ident_real H s t)]
    exact (integral_sub (hs.add ht) hst).trans (by
      dsimp only [Pi.add_apply]; rw [integral_add hs ht])
  rw [hsplit, harmonic_integral_scaling_abs hH0 s, harmonic_integral_scaling_abs hH0 t,
    harmonic_integral_scaling_abs hH0 (t - s), twoSidedFbmCov_apply]
  ring

/-- For $0 < H \le 1$, the two-sided fractional Brownian covariance kernel on $\mathbb{R}$ is
positive semidefinite. -/
theorem isCovarianceKernel_twoSidedFbmCov {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) :
    ProbabilityTheory.IsCovarianceKernel (twoSidedFbmCov H) := by
  rcases hH1.eq_or_lt with rfl | hH_lt
  · have heq : twoSidedFbmCov 1 = fun s t : ℝ ↦ ⟪s, t⟫_ℝ := by
      ext s t
      rw [twoSidedFbmCov_one, RCLike.inner_apply (𝕜 := ℝ), conj_trivial, mul_comm]
    exact heq ▸ ProbabilityTheory.isCovarianceKernel_inner (id : ℝ → ℝ)
  · set w : ℝ := ∫ y in Ioi (0 : ℝ), (1 - Real.cos y) * y ^ (-(1 + 2 * H))
    have hw_pos : 0 < w := harmonic_weight_pos hH0 hH_lt
    intro I
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.IsHermitian.ext fun i j ↦ by
        simpa only [Matrix.of_apply, star_trivial] using twoSidedFbmCov_symm H j.1 i.1)
      fun c ↦ ?_
    suffices h2w :
        0 ≤ (2 * w) * (star c ⬝ᵥ ((Matrix.of fun i j : I ↦ twoSidedFbmCov H i j) *ᵥ c)) from
      nonneg_of_mul_nonneg_right h2w (by positivity)
    let f (i j : I) (y : ℝ) : ℝ :=
      c i * c j *
        (((1 - Real.cos (i.1 * y)) * (1 - Real.cos (j.1 * y)) +
          Real.sin (i.1 * y) * Real.sin (j.1 * y)) * y ^ (-(1 + 2 * H)))
    have hf_int (i j : I) : IntegrableOn (f i j) (Ioi (0 : ℝ)) := by
      have hterm : IntegrableOn
          (fun y : ℝ ↦ ((1 - Real.cos (i.1 * y)) * (1 - Real.cos (j.1 * y)) +
            Real.sin (i.1 * y) * Real.sin (j.1 * y)) * y ^ (-(1 + 2 * H)))
          (Ioi (0 : ℝ)) := by
        rw [funext (harmonic_trig_ident_real H i.1 j.1)]
        exact ((integrableOn_one_sub_cos_mul_rpow hH0 hH_lt i.1).add
          (integrableOn_one_sub_cos_mul_rpow hH0 hH_lt j.1)).sub
          (integrableOn_one_sub_cos_mul_rpow hH0 hH_lt (j.1 - i.1))
      exact hterm.const_mul (c i * c j)
    have hsum_eq :
        (2 * w) * (star c ⬝ᵥ ((Matrix.of fun i j : I ↦ twoSidedFbmCov H i j) *ᵥ c)) =
          ∫ y in Ioi (0 : ℝ), ∑ i : I, ∑ j : I, f i j y := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
        Finset.mul_sum]
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hf_int i j]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ hf_int i j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hterm : ∫ y in Ioi (0 : ℝ), f i j y =
          c i * c j * (2 * w * twoSidedFbmCov H i.1 j.1) := by
        simp only [f, integral_const_mul, ← harmonic_twoSidedFbmCov_eq hH0 hH_lt i.1 j.1]
        rfl
      rw [hterm]
      ring
    rw [hsum_eq]
    refine setIntegral_nonneg measurableSet_Ioi fun y hy ↦ ?_
    have hsq : ∑ i : I, ∑ j : I, f i j y =
        ((∑ i : I, c i * (1 - Real.cos (i.1 * y))) ^ 2 +
          (∑ i : I, c i * Real.sin (i.1 * y)) ^ 2) * y ^ (-(1 + 2 * H)) := by
      simp only [f, sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsq]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (le_of_lt hy) _)

/-- The $N$-parameter fractional Brownian sheet covariance kernel on $\mathbb{R}^N$ with Hurst
multi-index $H = (H_1, \dots, H_N)$:
$\frac{1}{2^N} \prod_{j=1}^N (|t_j|^{2 H_j} + |s_j|^{2 H_j} - |t_j - s_j|^{2 H_j})$. -/
noncomputable def fbsCov {N : ℕ} (H : Fin N → ℝ) (t s : Fin N → ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ N) *
    ∏ j : Fin N, (|t j| ^ (2 * H j) + |s j| ^ (2 * H j) - |t j - s j| ^ (2 * H j))

theorem fbsCov_def {N : ℕ} (H : Fin N → ℝ) :
    fbsCov H = fun t s : Fin N → ℝ ↦
      (1 / (2 : ℝ) ^ N) *
        ∏ j : Fin N, (|t j| ^ (2 * H j) + |s j| ^ (2 * H j) - |t j - s j| ^ (2 * H j)) := by rfl

@[grind =]
theorem fbsCov_apply {N : ℕ} (H : Fin N → ℝ) (t s : Fin N → ℝ) :
    fbsCov H t s =
      (1 / (2 : ℝ) ^ N) *
        ∏ j : Fin N, (|t j| ^ (2 * H j) + |s j| ^ (2 * H j) - |t j - s j| ^ (2 * H j)) := by rfl

theorem fbsCov_eq_prod_twoSidedFbmCov {N : ℕ} (H : Fin N → ℝ) (t s : Fin N → ℝ) :
    fbsCov H t s = ∏ j : Fin N, twoSidedFbmCov (H j) (t j) (s j) := by
  simp only [fbsCov_apply, twoSidedFbmCov_apply]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← _root_.one_div_pow]
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦ by rw [abs_sub_comm (t j) (s j)]

theorem fbsCov_symm {N : ℕ} (H : Fin N → ℝ) (t s : Fin N → ℝ) :
    fbsCov H t s = fbsCov H s t := by
  rw [fbsCov_eq_prod_twoSidedFbmCov, fbsCov_eq_prod_twoSidedFbmCov]
  exact Finset.prod_congr rfl fun j _ ↦ twoSidedFbmCov_symm (H j) (t j) (s j)

theorem fbsCov_self {N : ℕ} {H : Fin N → ℝ} (hH : ∀ j, H j ≠ 0) (t : Fin N → ℝ) :
    fbsCov H t t = ∏ j : Fin N, |t j| ^ (2 * H j) := by
  rw [fbsCov_eq_prod_twoSidedFbmCov]
  exact Finset.prod_congr rfl fun j _ ↦ twoSidedFbmCov_self (hH j) (t j)

theorem fbsCov_eq_zero_of_coord_zero {N : ℕ} {H : Fin N → ℝ} (hH : ∀ j, H j ≠ 0)
    {t : Fin N → ℝ} (ht : ∃ l : Fin N, t l = 0) (s : Fin N → ℝ) :
    fbsCov H t s = 0 := by
  obtain ⟨l, hl⟩ := ht
  rw [fbsCov_eq_prod_twoSidedFbmCov]
  exact Finset.prod_eq_zero (Finset.mem_univ l) (by rw [hl, twoSidedFbmCov_zero_left (hH l)])

theorem fbsCov_scale {N : ℕ} (H a t s : Fin N → ℝ) :
    fbsCov H (fun j ↦ a j * t j) (fun j ↦ a j * s j) =
      (∏ j : Fin N, |a j| ^ (2 * H j)) * fbsCov H t s := by
  rw [fbsCov_eq_prod_twoSidedFbmCov, fbsCov_eq_prod_twoSidedFbmCov, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ twoSidedFbmCov_scale (H j) (a j) (t j) (s j)

/-- For $0 < H_j \le 1$ across all $j \in \{1, \dots, N\}$, the fractional Brownian sheet
covariance kernel `fbsCov H` is positive semidefinite. -/
theorem isCovarianceKernel_fbsCov {N : ℕ} {H : Fin N → ℝ} (hH : ∀ j, 0 < H j ∧ H j ≤ 1) :
    ProbabilityTheory.IsCovarianceKernel (fbsCov H) := fun I ↦ by
  have heq : (Matrix.of fun x y : I ↦ fbsCov H x.1 y.1) =
      fun x y : I ↦ ∏ j ∈ (Finset.univ : Finset (Fin N)),
        twoSidedFbmCov (H j) (x.1 j) (y.1 j) := by
    ext x y; exact fbsCov_eq_prod_twoSidedFbmCov H x.1 y.1
  rw [heq]
  exact TauCeti.posSemidef_schur_finset_prod fun j _ ↦
    ((isCovarianceKernel_twoSidedFbmCov (hH j).1 (hH j).2).comp (fun r : Fin N → ℝ ↦ r j)) I

/-! ### Gaussian process finite-dimensional distribution helpers -/

private theorem covariance_congr_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ Y₁ Y₂ : Ω → ℝ}
    (hX₁ : MemLp X₁ 2 P) (hY₁ : MemLp Y₁ 2 P) (hX : X₁ =ᵐ[P] X₂) (hY : Y₁ =ᵐ[P] Y₂) :
    cov[X₁, Y₁; P] = cov[X₂, Y₂; P] := by
  rw [covariance_eq_sub hX₁ hY₁, covariance_eq_sub (hX₁.ae_eq hX) (hY₁.ae_eq hY),
    integral_congr_ae hX, integral_congr_ae hY]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hX, hY] with ω hω₁ hω₂ using by simp [hω₁, hω₂]

/-- Two real-valued Gaussian processes with equal means and equal covariances have equal
finite-dimensional distributions (without requiring strict pointwise measurability). -/
private theorem eqFiniteDimDist_of_isGaussianProcess {T Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {X : T → Ω → ℝ} {Y : T → Ω' → ℝ}
    (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y Q)
    (hmean : ∀ t, ∫ ω, X t ω ∂P = ∫ ω', Y t ω' ∂Q)
    (hcov : ∀ s t, cov[X s, X t; P] = cov[Y s, Y t; Q]) :
    EqFiniteDimDist X Y P Q := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have : IsProbabilityMeasure Q := hY.isProbabilityMeasure
  intro k t
  let X₀ : Fin k → Ω → ℝ := fun i ω ↦ X (t i) ω
  let Y₀ : Fin k → Ω' → ℝ := fun i ω' ↦ Y (t i) ω'
  have hX₀_aem (i : Fin k) : AEMeasurable (X₀ i) P := hX.aemeasurable (t i)
  have hY₀_aem (i : Fin k) : AEMeasurable (Y₀ i) Q := hY.aemeasurable (t i)
  let X' : Fin k → Ω → ℝ := fun i ↦ (hX₀_aem i).mk (X₀ i)
  let Y' : Fin k → Ω' → ℝ := fun i ↦ (hY₀_aem i).mk (Y₀ i)
  have hX_ae (i : Fin k) : X₀ i =ᵐ[P] X' i := (hX₀_aem i).ae_eq_mk
  have hY_ae (i : Fin k) : Y₀ i =ᵐ[Q] Y' i := (hY₀_aem i).ae_eq_mk
  have hX'_gp : IsGaussianProcess X' P := (hX.comp_right t).congr hX_ae
  have hY'_gp : IsGaussianProcess Y' Q := (hY.comp_right t).congr hY_ae
  let m : Fin k → ℝ := fun i ↦ ∫ ω, X₀ i ω ∂P
  let K : Fin k → Fin k → ℝ := fun i j ↦ cov[X₀ i, X₀ j; P]
  obtain ⟨_, hmap₁⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess
    (fun i ↦ (hX₀_aem i).measurable_mk) hX'_gp (m := m) (K := K)
    (fun i ↦ (integral_congr_ae (hX_ae i)).symm)
    (fun i j ↦ (covariance_congr_ae (hX.hasGaussianLaw_eval (t i)).memLp_two
      (hX.hasGaussianLaw_eval (t j)).memLp_two (hX_ae i) (hX_ae j)).symm)
  obtain ⟨_, hmap₂⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess
    (fun i ↦ (hY₀_aem i).measurable_mk) hY'_gp (m := m) (K := K)
    (fun i ↦ (integral_congr_ae (hY_ae i)).symm.trans (hmean (t i)).symm)
    (fun i j ↦ (covariance_congr_ae (hY.hasGaussianLaw_eval (t i)).memLp_two
      (hY.hasGaussianLaw_eval (t j)).memLp_two (hY_ae i) (hY_ae j)).symm.trans
      (hcov (t i) (t j)).symm)
  have hid' : IdentDistrib (fun ω (i : Fin k) ↦ X' i ω) (fun ω' (i : Fin k) ↦ Y' i ω') P Q :=
    ⟨.of_eval fun i ↦ (hX₀_aem i).measurable_mk.aemeasurable,
     .of_eval fun i ↦ (hY₀_aem i).measurable_mk.aemeasurable, hmap₁.trans hmap₂.symm⟩
  have hX_pi : (fun ω (i : Fin k) ↦ X₀ i ω) =ᵐ[P] (fun ω (i : Fin k) ↦ X' i ω) := by
    filter_upwards [ae_all_iff.mpr hX_ae] with ω hω using funext hω
  have hY_pi : (fun ω' (i : Fin k) ↦ Y₀ i ω') =ᵐ[Q] (fun ω' (i : Fin k) ↦ Y' i ω') := by
    filter_upwards [ae_all_iff.mpr hY_ae] with ω' hω' using funext hω'
  exact (IdentDistrib.of_ae_eq (.of_eval hX₀_aem) hX_pi).trans
    (hid'.trans (IdentDistrib.of_ae_eq (.of_eval hY₀_aem) hY_pi).symm)

/-! ### Scalar fractional Brownian sheets -/

/-- A real-valued random field $B = (B_t)_{t \in \mathbb{R}^N}$ on $(\Omega, P)$ is a scalar
fractional Brownian sheet with Hurst multi-index $H = (H_1, \dots, H_N)$ if $0 < H_j \le 1$ for
every $j$ and $B$ is a centered Gaussian process with covariance `fbsCov H`. -/
structure IsFractionalBrownianSheet {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (H : Fin N → ℝ) (B : (Fin N → ℝ) → Ω → ℝ)
    (P : Measure Ω := by volume_tac) : Prop where
  /-- Strictly positive Hurst parameters $0 < H_j$. -/
  hH_pos : ∀ j, 0 < H j
  /-- Hurst parameter upper bounds $H_j \le 1$. -/
  hH_le_one : ∀ j, H j ≤ 1
  /-- $B$ is a real-valued Gaussian stochastic process under $P$. -/
  isGaussianProcess : ProbabilityTheory.IsGaussianProcess B P
  /-- Zero expectation $\mathbb{E}[B_t] = 0$ at every $t \in \mathbb{R}^N$. -/
  integral_eval : ∀ t : Fin N → ℝ, ∫ ω, B t ω ∂P = 0
  /-- Covariance formula $\mathrm{Cov}(B_t, B_s) = \mathrm{fbsCov}(H, t, s)$. -/
  covariance_eval : ∀ t s : Fin N → ℝ, cov[B t, B s; P] = fbsCov H t s

/-- Coordinate evaluation on `(Fin N → ℝ) → ℝ` under `gaussianProcessLaw 0 (fbsCov H)` is a scalar
fractional Brownian sheet. -/
theorem isFractionalBrownianSheet_eval_gaussianProcessLaw {N : ℕ} {H : Fin N → ℝ}
    (hH : ∀ j, 0 < H j ∧ H j ≤ 1) :
    IsFractionalBrownianSheet H (fun t (ω : (Fin N → ℝ) → ℝ) ↦ ω t)
      (gaussianProcessLaw 0 (fbsCov H) (isCovarianceKernel_fbsCov hH)) where
  hH_pos j := (hH j).1
  hH_le_one j := (hH j).2
  isGaussianProcess :=
    isGaussianProcess_eval_gaussianProcessLaw 0 (fbsCov H) (isCovarianceKernel_fbsCov hH)
  integral_eval := integral_eval_gaussianProcessLaw 0 (fbsCov H) (isCovarianceKernel_fbsCov hH)
  covariance_eval := covariance_eval_gaussianProcessLaw 0 (fbsCov H) (isCovarianceKernel_fbsCov hH)

/-- Canonical realization of a scalar fractional Brownian sheet for any Hurst multi-index
$H \in (0, 1]^N$. -/
theorem exists_isFractionalBrownianSheet {N : ℕ} {H : Fin N → ℝ}
    (hH : ∀ j, 0 < H j ∧ H j ≤ 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (B : (Fin N → ℝ) → Ω → ℝ),
      (∀ t, Measurable (B t)) ∧ IsFractionalBrownianSheet H B P :=
  ⟨(Fin N → ℝ) → ℝ, inferInstance,
    gaussianProcessLaw 0 (fbsCov H) (isCovarianceKernel_fbsCov hH), inferInstance,
    fun t ω ↦ ω t, fun t ↦ measurable_pi_apply t,
    isFractionalBrownianSheet_eval_gaussianProcessLaw hH⟩

namespace IsFractionalBrownianSheet

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {H : Fin N → ℝ} {B : (Fin N → ℝ) → Ω → ℝ} {P : Measure Ω}

theorem hH_ne_zero (hB : IsFractionalBrownianSheet H B P) (j : Fin N) : H j ≠ 0 :=
  (hB.hH_pos j).ne'

theorem hH_bounds (hB : IsFractionalBrownianSheet H B P) (j : Fin N) : 0 < H j ∧ H j ≤ 1 :=
  ⟨hB.hH_pos j, hB.hH_le_one j⟩

theorem isProbabilityMeasure (hB : IsFractionalBrownianSheet H B P) : IsProbabilityMeasure P :=
  hB.isGaussianProcess.isProbabilityMeasure

theorem aemeasurable (hB : IsFractionalBrownianSheet H B P) (t : Fin N → ℝ) :
    AEMeasurable (B t) P := hB.isGaussianProcess.aemeasurable t

theorem integrable_eval (hB : IsFractionalBrownianSheet H B P) (t : Fin N → ℝ) :
    Integrable (B t) P := (hB.isGaussianProcess.hasGaussianLaw_eval t).integrable

theorem memLp_two_eval (hB : IsFractionalBrownianSheet H B P) (t : Fin N → ℝ) :
    MemLp (B t) 2 P := (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two

theorem variance_eval (hB : IsFractionalBrownianSheet H B P) (t : Fin N → ℝ) :
    Var[B t; P] = ∏ j : Fin N, |t j| ^ (2 * H j) := by
  rw [← covariance_self (hB.aemeasurable t), hB.covariance_eval t t, fbsCov_self hB.hH_ne_zero]

theorem hasLaw_eval (hB : IsFractionalBrownianSheet H B P) (t : Fin N → ℝ) :
    HasLaw (B t) (gaussianReal 0 ((∏ j : Fin N, |t j| ^ (2 * H j)).toNNReal)) P where
  aemeasurable := hB.aemeasurable t
  map_eq := by
    rw [(hB.isGaussianProcess.hasGaussianLaw_eval t).map_eq_gaussianReal, hB.integral_eval t,
      hB.variance_eval t]

/-- A scalar fractional Brownian sheet vanishes $P$-almost surely on every coordinate hyperplane
$\{t \in \mathbb{R}^N : t_l = 0\}$. -/
theorem eval_ae_eq_zero_of_coord_zero (hB : IsFractionalBrownianSheet H B P)
    {t : Fin N → ℝ} (ht : ∃ l : Fin N, t l = 0) : B t =ᵐ[P] 0 := by
  have hlaw := hB.hasLaw_eval t
  have hprod : (∏ j : Fin N, |t j| ^ (2 * H j)) = 0 := by
    rw [← fbsCov_self hB.hH_ne_zero, fbsCov_eq_zero_of_coord_zero hB.hH_ne_zero ht]
  rw [hprod, Real.toNNReal_zero, gaussianReal_zero_var] at hlaw
  exact hlaw.ae_eq_of_dirac

/-- Scalar multi-self-similarity of a fractional Brownian sheet with $\Theta_j = (H_j)$ on
$(0, \infty)^N$. -/
theorem isContMultiSelfSimilar (hB : IsFractionalBrownianSheet H B P) :
    IsContMultiSelfSimilar (fun j ↦ Matrix.diagonal (fun _ : Fin 1 ↦ H j))
      (fun r ω ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ B r ω) P := by
  intro a
  let c : ℝ := ∏ j : Fin N, (a.1 j) ^ (H j)
  let U : {x : Fin N → ℝ // ∀ j, 0 < x j} → Ω → ℝ := fun r ω ↦ B (fun j ↦ a.1 j * r.1 j) ω
  let V : {x : Fin N → ℝ // ∀ j, 0 < x j} → Ω → ℝ := fun r ω ↦ c * B r.1 ω
  have hU_gp : IsGaussianProcess U P :=
    hB.isGaussianProcess.comp_right
      (fun r : {x : Fin N → ℝ // ∀ j, 0 < x j} ↦ fun j ↦ a.1 j * r.1 j)
  have hV_gp : IsGaussianProcess V P :=
    (hB.isGaussianProcess.comp_right Subtype.val).smul (fun _ ↦ c)
  have hc_sq : c ^ 2 = ∏ j : Fin N, |a.1 j| ^ (2 * H j) := by
    rw [sq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [abs_of_nonneg (a.2 j).le, ← Real.rpow_add (a.2 j)]
    congr 1; ring
  have hUV : EqFiniteDimDist U V P P := by
    refine eqFiniteDimDist_of_isGaussianProcess hU_gp hV_gp (fun r ↦ ?_) (fun r s ↦ ?_)
    · simp only [U, V, integral_const_mul, hB.integral_eval, mul_zero]
    · change cov[B (fun j ↦ a.1 j * r.1 j), B (fun j ↦ a.1 j * s.1 j); P] =
        cov[c • B r.1, c • B s.1; P]
      rw [hB.covariance_eval, fbsCov_scale, covariance_smul_left, covariance_smul_right,
        hB.covariance_eval, ← mul_assoc, ← sq, hc_sq]
  let e1 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm
  have hcomp := hUV.comp_pointwise (fun _ (x : ℝ) ↦ e1 (fun _ ↦ x))
    (fun _ ↦ e1.continuous.measurable.comp (measurable_pi_iff.mpr fun _ ↦ measurable_id))
  have hlhs : (fun (r : {x : Fin N → ℝ // ∀ j, 0 < x j}) ω ↦ e1 (fun _ ↦ U r ω)) =
      fun r ω ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ B (fun j ↦ a.1 j * r.1 j) ω := rfl
  have hrhs : (fun (r : {x : Fin N → ℝ // ∀ j, 0 < x j}) ω ↦ e1 (fun _ ↦ V r ω)) =
      fun r ω ↦ (((List.finRange N).map fun j ↦
        matrixPosPow (a.1 j) (Matrix.diagonal (fun _ : Fin 1 ↦ H j))).prod).toEuclideanLin
          ((WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ B r.1 ω) := by
    funext r ω
    rw [list_prod_matrixPosPow_diagonal a.2 (fun j (_ : Fin 1) ↦ H j)]
    ext i; fin_cases i; simp [e1, V, c, toEuclideanLin]
  rwa [hlhs, hrhs] at hcomp

/-- One-dimensional second-difference identity for `twoSidedFbmCov`: the unit-interval increment
covariance depends exclusively on the difference $x - y$. -/
private theorem sum_fin_two_twoSidedFbmCov (h x y : ℝ) :
    (∑ a : Fin 2, ∑ b : Fin 2,
        (-1 : ℝ) ^ (a : ℕ) * (-1 : ℝ) ^ (b : ℕ) *
          twoSidedFbmCov h (x - (a : ℝ)) (y - (b : ℝ))) =
      (1 / 2 : ℝ) *
        (|(x - y) + 1| ^ (2 * h) + |(x - y) - 1| ^ (2 * h) - 2 * |x - y| ^ (2 * h)) := by
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
    pow_zero, pow_one, sub_zero, twoSidedFbmCov_apply]
  have h1 : |y - x| = |x - y| := abs_sub_comm y x
  have h2 : |(y - 1) - x| = |(x - y) + 1| := by rw [← abs_neg]; congr 1; ring
  have h3 : |y - (x - 1)| = |(x - y) - 1| := by rw [← abs_neg]; congr 1; ring
  have h4 : |(y - 1) - (x - 1)| = |x - y| := by rw [← abs_neg]; congr 1; ring
  rw [h1, h2, h3, h4]; ring

/-- The unit-cube increment process of a discretely sampled scalar fractional Brownian sheet is a
Gaussian process. -/
theorem isGaussianProcess_unitCubeIncrement_discrete (hB : IsFractionalBrownianSheet H B P) :
    IsGaussianProcess (unitCubeIncrement fun t : Fin N → ℤ ↦ B (fun j ↦ (t j : ℝ))) P := by
  classical
  refine hB.isGaussianProcess.of_isGaussianProcess fun t ↦ ?_
  let pt (i : Fin N → Fin 2) : Fin N → ℝ := fun l ↦ ((t l - (i l : ℤ) : ℤ) : ℝ)
  let J : Finset (Fin N → ℝ) := Finset.univ.image pt
  let L : (J → ℝ) →L[ℝ] ℝ :=
    ∑ i : Fin N → Fin 2, ((-1 : ℝ) ^ (∑ l : Fin N, (i l : ℕ))) •
      ContinuousLinearMap.proj (R := ℝ) ⟨pt i, Finset.mem_image_of_mem pt (Finset.mem_univ i)⟩
  refine ⟨J, L, fun ω ↦ ?_⟩
  rw [unitCubeIncrement_def]
  simp only [L, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, Finset.restrict_def, pt,
    zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, smul_eq_mul]

/-- Zero mean of the discrete unit-cube increment of a scalar fractional Brownian sheet. -/
theorem integral_unitCubeIncrement_discrete (hB : IsFractionalBrownianSheet H B P)
    (t : Fin N → ℤ) :
    ∫ ω, unitCubeIncrement (fun s : Fin N → ℤ ↦ B (fun j ↦ (s j : ℝ))) t ω ∂P = 0 := by
  have hterm (i : Fin N → Fin 2) :
      Integrable (fun ω ↦ ((-1 : ℤ) ^ (∑ l : Fin N, (i l : ℕ))) •
        B (fun l ↦ ((t l - (i l : ℤ) : ℤ) : ℝ)) ω) P := by
    simpa [zsmul_eq_mul] using
      (hB.integrable_eval (fun l ↦ ((t l - (i l : ℤ) : ℤ) : ℝ))).const_mul _
  simp_rw [unitCubeIncrement_def]
  rw [integral_finsetSum _ fun i _ ↦ hterm i]
  exact Finset.sum_eq_zero fun i _ ↦ by simp [zsmul_eq_mul, integral_const_mul, hB.integral_eval]

/-- Exact shift-invariant covariance formula for the discrete unit-cube increments of a scalar
fractional Brownian sheet. -/
theorem covariance_unitCubeIncrement_discrete (hB : IsFractionalBrownianSheet H B P)
    (t s : Fin N → ℤ) :
    cov[unitCubeIncrement (fun u : Fin N → ℤ ↦ B (fun j ↦ (u j : ℝ))) t,
        unitCubeIncrement (fun u : Fin N → ℤ ↦ B (fun j ↦ (u j : ℝ))) s; P] =
      ∏ j : Fin N, (1 / 2 : ℝ) *
        (|((t j : ℝ) - (s j : ℝ)) + 1| ^ (2 * H j) +
          |((t j : ℝ) - (s j : ℝ)) - 1| ^ (2 * H j) -
          2 * |(t j : ℝ) - (s j : ℝ)| ^ (2 * H j)) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let ΔB := unitCubeIncrement (fun u : Fin N → ℤ ↦ B (fun j ↦ (u j : ℝ)))
  have hgp := hB.isGaussianProcess_unitCubeIncrement_discrete
  rw [covariance_eq_sub (hgp.hasGaussianLaw_eval t).memLp_two
    (hgp.hasGaussianLaw_eval s).memLp_two,
    hB.integral_unitCubeIncrement_discrete t, hB.integral_unitCubeIncrement_discrete s,
    mul_zero, sub_zero]
  let pt (x : Fin N → ℤ) (u : Fin N → Fin 2) : Fin N → ℝ := fun j ↦ (x j : ℝ) - ((u j : ℕ) : ℝ)
  have hpt_eq (x : Fin N → ℤ) (u : Fin N → Fin 2) :
      (fun j ↦ ((x j - (u j : ℤ) : ℤ) : ℝ)) = pt x u := by funext j; simp [pt]
  let term (u w : Fin N → Fin 2) (ω : Ω) : ℝ :=
    ((-1 : ℝ) ^ (∑ l : Fin N, (u l : ℕ)) * (-1 : ℝ) ^ (∑ l : Fin N, (w l : ℕ))) *
      (B (pt t u) ω * B (pt s w) ω)
  have hmul_eq : ΔB t * ΔB s = fun ω ↦ ∑ u : Fin N → Fin 2, ∑ w : Fin N → Fin 2, term u w ω := by
    funext ω
    change ΔB t ω * ΔB s ω = _
    simp only [ΔB, unitCubeIncrement_def, hpt_eq, zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, term]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ ↦ by ring
  have hint_uw (u w : Fin N → Fin 2) : Integrable (term u w) P :=
    ((hB.memLp_two_eval (pt t u)).integrable_mul (hB.memLp_two_eval (pt s w))).const_mul _
  change ∫ ω, (ΔB t * ΔB s) ω ∂P = _
  rw [hmul_eq, integral_finsetSum _ fun u _ ↦ integrable_finsetSum _ fun w _ ↦ hint_uw u w]
  have hsum_cov :
      (∑ u : Fin N → Fin 2, ∫ ω, ∑ w : Fin N → Fin 2, term u w ω ∂P) =
        ∑ u : Fin N → Fin 2, ∑ w : Fin N → Fin 2,
          ((-1 : ℝ) ^ (∑ l : Fin N, (u l : ℕ)) * (-1 : ℝ) ^ (∑ l : Fin N, (w l : ℕ))) *
            fbsCov H (pt t u) (pt s w) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [integral_finsetSum _ fun w _ ↦ hint_uw u w]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hcov_uw : ∫ ω, B (pt t u) ω * B (pt s w) ω ∂P = fbsCov H (pt t u) (pt s w) := by
      have hc := covariance_eq_sub (hB.memLp_two_eval (pt t u)) (hB.memLp_two_eval (pt s w))
      rw [hB.covariance_eval, hB.integral_eval, hB.integral_eval, mul_zero, sub_zero] at hc
      exact hc.symm
    change ∫ ω, ((-1 : ℝ) ^ (∑ l, (u l : ℕ)) * (-1 : ℝ) ^ (∑ l, (w l : ℕ))) *
      (B (pt t u) ω * B (pt s w) ω) ∂P = _
    rw [integral_const_mul, hcov_uw]
  rw [hsum_cov]
  let g (j : Fin N) (a b : Fin 2) : ℝ :=
    (-1 : ℝ) ^ (a : ℕ) * (-1 : ℝ) ^ (b : ℕ) *
      twoSidedFbmCov (H j) ((t j : ℝ) - (a : ℝ)) ((s j : ℝ) - (b : ℝ))
  have hfactor :
      (∑ u : Fin N → Fin 2, ∑ w : Fin N → Fin 2,
          ((-1 : ℝ) ^ (∑ l : Fin N, (u l : ℕ)) * (-1 : ℝ) ^ (∑ l : Fin N, (w l : ℕ))) *
            fbsCov H (pt t u) (pt s w)) =
        ∏ j : Fin N, ∑ a : Fin 2, ∑ b : Fin 2, g j a b := by
    calc _ = ∑ u : Fin N → Fin 2, ∑ w : Fin N → Fin 2, ∏ j : Fin N, g j (u j) (w j) := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
          rw [fbsCov_eq_prod_twoSidedFbmCov, ← Finset.prod_pow_eq_pow_sum,
            ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      _ = ∑ u : Fin N → Fin 2, ∏ j : Fin N, ∑ b : Fin 2, g j (u j) b := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          exact (Fintype.prod_sum fun j b ↦ g j (u j) b).symm
      _ = ∏ j : Fin N, ∑ a : Fin 2, ∑ b : Fin 2, g j a b :=
          (Fintype.prod_sum fun j a ↦ ∑ b : Fin 2, g j a b).symm
  rw [hfactor]
  exact Finset.prod_congr rfl fun j _ ↦ sum_fin_two_twoSidedFbmCov (H j) (t j) (s j)

/-- Exact shift-invariance of the unit-cube increment covariance on $\mathbb{Z}^N$. -/
theorem covariance_unitCubeIncrement_discrete_shift (hB : IsFractionalBrownianSheet H B P)
    (t s d : Fin N → ℤ) :
    cov[unitCubeIncrement (fun u : Fin N → ℤ ↦ B (fun j ↦ (u j : ℝ))) (t + d),
        unitCubeIncrement (fun u : Fin N → ℤ ↦ B (fun j ↦ (u j : ℝ))) (s + d); P] =
      cov[unitCubeIncrement (fun u : Fin N → ℤ ↦ B (fun j ↦ (u j : ℝ))) t,
          unitCubeIncrement (fun u : Fin N → ℤ ↦ B (fun j ↦ (u j : ℝ))) s; P] := by
  rw [hB.covariance_unitCubeIncrement_discrete, hB.covariance_unitCubeIncrement_discrete]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hsub : (((t + d) j : ℤ) : ℝ) - (((s + d) j : ℤ) : ℝ) = (t j : ℝ) - (s j : ℝ) := by
    simp [Pi.add_apply]
  rw [hsub]

/-- Every discrete unit-cube increment of a scalar fractional Brownian sheet has variance $1$. -/
theorem variance_unitCubeIncrement_discrete (hB : IsFractionalBrownianSheet H B P)
    (t : Fin N → ℤ) :
    Var[unitCubeIncrement (fun u : Fin N → ℤ ↦ B (fun j ↦ (u j : ℝ))) t; P] = 1 := by
  have hgp := hB.isGaussianProcess_unitCubeIncrement_discrete
  rw [← covariance_self (hgp.aemeasurable t), hB.covariance_unitCubeIncrement_discrete t t]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  rw [sub_self, zero_add, zero_sub, abs_one, abs_neg, abs_one, abs_zero,
    Real.one_rpow, Real.zero_rpow (mul_ne_zero two_ne_zero (hB.hH_ne_zero j))]
  ring

/-- The discrete unit-cube increment at $\mathbf{1} \in \mathbb{Z}^N$ of a scalar fractional
Brownian sheet has variance $1$. -/
theorem variance_unitCubeIncrement_one (hB : IsFractionalBrownianSheet H B P) :
    Var[unitCubeIncrement (fun t : Fin N → ℤ ↦ B (fun j ↦ (t j : ℝ))) 1; P] = 1 :=
  hB.variance_unitCubeIncrement_discrete 1

/-- Discrete stationary increments of a scalar fractional Brownian sheet sampled on
$\mathbb{Z}^N$. -/
theorem hasStationaryIncrements_discrete (hB : IsFractionalBrownianSheet H B P) :
    HasStationaryIncrements
      (fun (t : Fin N → ℤ) ω ↦
        (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ B (fun j ↦ (t j : ℝ)) ω) P := by
  rw [hasStationaryIncrements_iff]
  intro d
  let ΔB := unitCubeIncrement (fun u : Fin N → ℤ ↦ B (fun j ↦ (u j : ℝ)))
  have hgp := hB.isGaussianProcess_unitCubeIncrement_discrete
  have hshift_gp : IsGaussianProcess (fun t ω ↦ ΔB (t + d) ω) P := hgp.comp_right (· + d)
  have hscalar : EqFiniteDimDist (fun t ω ↦ ΔB (t + d) ω) ΔB P P :=
    eqFiniteDimDist_of_isGaussianProcess hshift_gp hgp
      (fun t ↦ by
        rw [hB.integral_unitCubeIncrement_discrete (t + d),
          hB.integral_unitCubeIncrement_discrete t])
      (fun t s ↦ hB.covariance_unitCubeIncrement_discrete_shift t s d)
  let e1 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm
  have hcomp := hscalar.comp_pointwise (fun _ (x : ℝ) ↦ e1 (fun _ ↦ x))
    (fun _ ↦ e1.continuous.measurable.comp (measurable_pi_iff.mpr fun _ ↦ measurable_id))
  have heq_inc (u : Fin N → ℤ) (ω : Ω) :
      e1 (fun _ ↦ ΔB u ω) =
        unitCubeIncrement
          (fun (t : Fin N → ℤ) ω' ↦
            (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ B (fun j ↦ (t j : ℝ)) ω') u ω := by
    let φ : ℝ →+ EuclideanSpace ℝ (Fin 1) :=
      (e1.toLinearMap.comp (LinearMap.pi fun _ : Fin 1 ↦ LinearMap.id)).toAddMonoidHom
    exact map_unitCubeIncrement φ (fun u' ω' ↦ B (fun j ↦ (u' j : ℝ)) ω') u ω
  simpa [heq_inc] using hcomp

end IsFractionalBrownianSheet

/-! ### Multivariate independent fractional Brownian sheets and discrete linear mixing -/

/-- A multivariate random field $B = (B^{(1)}, \dots, B^{(n)})$ indexed by $\mathbb{R}^N$ with
values in `EuclideanSpace ℝ (Fin n)` is a multivariate independent fractional Brownian sheet with
Hurst matrix $H = (H^{(k)}_j)$ if each coordinate $B^{(k)}$ is a scalar fractional Brownian sheet
with Hurst multi-index $H^{(k)}$ and the $n$ coordinate sheets are mutually independent. -/
structure IsMultivariateFractionalBrownianSheet {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (H : Fin n → Fin N → ℝ) (B : (Fin N → ℝ) → Ω → EuclideanSpace ℝ (Fin n))
    (P : Measure Ω := by volume_tac) : Prop where
  /-- Each coordinate process $B^{(k)}$ is a scalar fractional Brownian sheet with Hurst
  multi-index $H^{(k)}$. -/
  sheet_coord : ∀ k : Fin n, IsFractionalBrownianSheet (H k) (fun r ω ↦ (B r ω).ofLp k) P
  /-- Mutual independence of the $n$ coordinate sample-path processes. -/
  indep_coords :
    ProbabilityTheory.iIndepFun (m := fun _ ↦ MeasurableSpace.pi)
      (fun (k : Fin n) ω (r : Fin N → ℝ) ↦ (B r ω).ofLp k) P

/-- Canonical product realization of a multivariate independent fractional Brownian sheet on
`∀ k : Fin n, (Fin N → ℝ) → ℝ` equipped with the product of coordinate `gaussianProcessLaw`s. -/
theorem isMultivariateFractionalBrownianSheet_canonical {N n : ℕ}
    {H : Fin n → Fin N → ℝ} (hH : ∀ k j, 0 < H k j ∧ H k j ≤ 1) :
    IsMultivariateFractionalBrownianSheet H
      (fun r (ω : Fin n → (Fin N → ℝ) → ℝ) ↦
        (WithLp.equiv 2 (Fin n → ℝ)).symm fun k ↦ ω k r)
      (Measure.pi fun k ↦
        gaussianProcessLaw 0 (fbsCov (H k)) (isCovarianceKernel_fbsCov (hH k))) := by
  let μ := fun k : Fin n ↦ gaussianProcessLaw 0 (fbsCov (H k)) (isCovarianceKernel_fbsCov (hH k))
  refine ⟨fun k ↦ ?_, ?_⟩
  · have hmp : MeasurePreserving (Function.eval k) (Measure.pi μ) (μ k) :=
      measurePreserving_eval μ k
    have hsheet := isFractionalBrownianSheet_eval_gaussianProcessLaw (hH k)
    refine
      { hH_pos := hsheet.hH_pos
        hH_le_one := hsheet.hH_le_one
        isGaussianProcess := ⟨fun I ↦ ?_⟩
        integral_eval := fun t ↦ ?_
        covariance_eval := fun t s ↦ ?_ }
    · change HasGaussianLaw
        (@Finset.restrict (Fin N → ℝ) (fun _ ↦ ℝ) I ∘ Function.eval k) (Measure.pi μ)
      refine ⟨(Finset.measurable_restrict I).comp hmp.measurable |>.aemeasurable, ?_⟩
      rw [← Measure.map_map (Finset.measurable_restrict I) hmp.measurable, hmp.map_eq,
        map_restrict_gaussianProcessLaw]
      infer_instance
    · change ∫ ω, (fun path : (Fin N → ℝ) → ℝ ↦ path t) (Function.eval k ω) ∂Measure.pi μ = 0
      rw [← integral_map hmp.measurable.aemeasurable
        (measurable_pi_apply t).aestronglyMeasurable, hmp.map_eq]
      exact hsheet.integral_eval t
    · change cov[(fun path : (Fin N → ℝ) → ℝ ↦ path t) ∘ Function.eval k,
          (fun path : (Fin N → ℝ) → ℝ ↦ path s) ∘ Function.eval k; Measure.pi μ] =
        fbsCov (H k) t s
      rw [← covariance_map (measurable_pi_apply t).aestronglyMeasurable
        (measurable_pi_apply s).aestronglyMeasurable hmp.measurable.aemeasurable, hmp.map_eq]
      exact hsheet.covariance_eval t s
  · simpa using iIndepFun_pi (μ := μ) (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)

/-- Unconditional existence of a multivariate independent fractional Brownian sheet for any Hurst
parameters $0 < H^{(k)}_j \le 1$. -/
theorem exists_isMultivariateFractionalBrownianSheet {N n : ℕ}
    {H : Fin n → Fin N → ℝ} (hH : ∀ k j, 0 < H k j ∧ H k j ≤ 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (B : (Fin N → ℝ) → Ω → EuclideanSpace ℝ (Fin n)),
      (∀ r, Measurable (B r)) ∧ IsMultivariateFractionalBrownianSheet H B P := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
  refine ⟨Fin n → (Fin N → ℝ) → ℝ, inferInstance,
    Measure.pi fun k ↦ gaussianProcessLaw 0 (fbsCov (H k)) (isCovarianceKernel_fbsCov (hH k)),
    inferInstance, fun r ω ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm fun k ↦ ω k r,
    fun r ↦ e.continuous.measurable.comp
      (measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply r).comp (measurable_pi_apply k)),
    isMultivariateFractionalBrownianSheet_canonical hH⟩

/-- Joint finite-dimensional distribution identity from mutually independent coordinate paths. -/
private theorem identDistrib_pack_of_iIndepFun {T Ω : Type*} [MeasurableSpace Ω]
    {n m : ℕ} {P : Measure Ω} {f : Fin n → Ω → (T → ℝ)}
    (hindep : iIndepFun (m := fun _ ↦ MeasurableSpace.pi) f P)
    {g₁ g₂ : Fin n → (T → ℝ) → (Fin m → ℝ)}
    (hg₁ : ∀ k, Measurable (g₁ k)) (hg₂ : ∀ k, Measurable (g₂ k))
    (hid : ∀ k, IdentDistrib (g₁ k ∘ f k) (g₂ k ∘ f k) P P) :
    IdentDistrib
      (fun ω (i : Fin m) ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm fun k ↦ g₁ k (f k ω) i)
      (fun ω (i : Fin m) ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm fun k ↦ g₂ k (f k ω) i) P P := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hind₁ : iIndepFun (fun k ↦ g₁ k ∘ f k) P := hindep.comp g₁ hg₁
  have hind₂ : iIndepFun (fun k ↦ g₂ k ∘ f k) P := hindep.comp g₂ hg₂
  have hae₁ : ∀ k, AEMeasurable (g₁ k ∘ f k) P := fun k ↦ (hid k).aemeasurable_fst
  have hae₂ : ∀ k, AEMeasurable (g₂ k ∘ f k) P := fun k ↦ (hid k).aemeasurable_snd
  have hmap : P.map (fun ω (k : Fin n) ↦ g₁ k (f k ω)) =
      P.map (fun ω (k : Fin n) ↦ g₂ k (f k ω)) := by
    change P.map (fun ω (k : Fin n) ↦ (g₁ k ∘ f k) ω) =
      P.map (fun ω (k : Fin n) ↦ (g₂ k ∘ f k) ω)
    rw [hind₁.map_fun_eq_pi_map hae₁, hind₂.map_fun_eq_pi_map hae₂]
    congr 1; funext k; exact (hid k).map_eq
  have hid_pi : IdentDistrib (fun ω (k : Fin n) ↦ g₁ k (f k ω))
      (fun ω (k : Fin n) ↦ g₂ k (f k ω)) P P := ⟨.of_eval hae₁, .of_eval hae₂, hmap⟩
  let en := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
  let pack : (Fin n → Fin m → ℝ) → (Fin m → EuclideanSpace ℝ (Fin n)) :=
    fun z i ↦ en (fun k ↦ z k i)
  have hpack : Measurable pack :=
    .of_eval fun i ↦ en.continuous.measurable.comp
      (.of_eval fun k ↦ (measurable_pi_apply i).comp (measurable_pi_apply k))
  exact hid_pi.comp hpack

/-- Discrete linear mixing $G_t = A B_t$ of a continuous-parameter $n$-variate field $B$ sampled
on $\mathbb{Z}^N$. -/
noncomputable def discreteMixedSheet {N n : ℕ} {Ω : Type*}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : (Fin N → ℝ) → Ω → EuclideanSpace ℝ (Fin n))
    (t : Fin N → ℤ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  A.toEuclideanLin (B (fun j ↦ (t j : ℝ)) ω)

theorem discreteMixedSheet_def {N n : ℕ} {Ω : Type*}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : (Fin N → ℝ) → Ω → EuclideanSpace ℝ (Fin n))
    (t : Fin N → ℤ) (ω : Ω) :
    discreteMixedSheet A B t ω = A.toEuclideanLin (B (fun j ↦ (t j : ℝ)) ω) := by rfl

@[simp, grind =]
theorem discreteMixedSheet_apply {N n : ℕ} {Ω : Type*}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : (Fin N → ℝ) → Ω → EuclideanSpace ℝ (Fin n))
    (t : Fin N → ℤ) (ω : Ω) :
    discreteMixedSheet A B t ω = A.toEuclideanLin (B (fun j ↦ (t j : ℝ)) ω) := by rfl

/-- Linearity of unit-cube increments under matrix mixing: $\Delta_t G = A \Delta_t B$. -/
theorem unitCubeIncrement_discreteMixedSheet {N n : ℕ} {Ω : Type*}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : (Fin N → ℝ) → Ω → EuclideanSpace ℝ (Fin n))
    (t : Fin N → ℤ) (ω : Ω) :
    unitCubeIncrement (discreteMixedSheet A B) t ω =
      A.toEuclideanLin (unitCubeIncrement (fun s ω' ↦ B (fun j ↦ (s j : ℝ)) ω') t ω) :=
  (toEuclideanLin_unitCubeIncrement A (fun s ω' ↦ B (fun j ↦ (s j : ℝ)) ω') t ω).symm

/-- Diagonal Hurst matrix tuple $\Theta_j = \mathrm{diag}(H^{(1)}_j, \dots, H^{(n)}_j)$. -/
def hurstDiagTuple {N n : ℕ} (H : Fin n → Fin N → ℝ) (j : Fin N) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun k ↦ H k j)

theorem hurstDiagTuple_def {N n : ℕ} (H : Fin n → Fin N → ℝ) (j : Fin N) :
    hurstDiagTuple H j = Matrix.diagonal (fun k ↦ H k j) := by rfl

@[simp, grind =]
theorem hurstDiagTuple_apply {N n : ℕ} (H : Fin n → Fin N → ℝ) (j : Fin N) :
    hurstDiagTuple H j = Matrix.diagonal (fun k ↦ H k j) := by rfl

theorem isCommPosDefTuple_hurstDiagTuple {N n : ℕ} {H : Fin n → Fin N → ℝ}
    (hH : ∀ k j, 0 < H k j) : IsCommPosDefTuple (hurstDiagTuple H) :=
  isCommPosDefTuple_diagonal fun j k ↦ hH k j

/-- A diagonal matrix $A$ commutes with $\exp(s \ast \Theta)$ whenever $\Theta$ is a diagonal Hurst
tuple. -/
theorem commute_exp_intTupleMatrixOp_hurstDiagTuple_of_isDiag {N n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsDiag) (H : Fin n → Fin N → ℝ) (s : Fin N → ℤ) :
    Commute A (NormedSpace.exp (intTupleMatrixOp s (hurstDiagTuple H))) := by
  change Commute A (NormedSpace.exp (intTupleMatrixOp s fun j ↦ Matrix.diagonal (fun k ↦ H k j)))
  rw [exp_intTupleMatrixOp_diagonal, ← hA.diagonal_diag, commute_iff_eq,
    diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1; ext k; exact mul_comm _ _

/-- When all $n$ coordinates share a common Hurst multi-index $H_0$, the matrix exponential
$\exp(s \ast \Theta)$ reduces to the scalar multiple $(\prod_j e^{s_j H_{0,j}}) I_n$. -/
theorem exp_intTupleMatrixOp_hurstDiagTuple_const {N n : ℕ}
    (H₀ : Fin N → ℝ) (s : Fin N → ℤ) :
    NormedSpace.exp (intTupleMatrixOp s (hurstDiagTuple fun _ : Fin n ↦ H₀)) =
      (∏ j : Fin N, Real.exp ((s j : ℝ) * H₀ j)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  change NormedSpace.exp (intTupleMatrixOp s fun j ↦ Matrix.diagonal (fun _ : Fin n ↦ H₀ j)) = _
  rw [exp_intTupleMatrixOp_diagonal]
  ext i k
  by_cases hik : i = k
  · subst hik; simp [Real.exp_sum]
  · simp [diagonal_apply_ne _ hik, Matrix.one_apply_ne hik]

/-- If all $n$ coordinates share a common Hurst multi-index $H_0$, then every $n \times n$ matrix
$A$ commutes with $\exp(s \ast \Theta)$. -/
theorem commute_exp_intTupleMatrixOp_hurstDiagTuple_of_eq_const {N n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {H : Fin n → Fin N → ℝ}
    (hH : ∃ H₀ : Fin N → ℝ, ∀ k, H k = H₀) (s : Fin N → ℤ) :
    Commute A (NormedSpace.exp (intTupleMatrixOp s (hurstDiagTuple H))) := by
  obtain ⟨H₀, hH₀⟩ := hH
  rw [show H = fun _ : Fin n ↦ H₀ from funext hH₀, exp_intTupleMatrixOp_hurstDiagTuple_const]
  exact (Commute.one_right A).smul_right _

/-- Linear mixing by $A$ preserves $\Theta$-self-similarity whenever $A$ commutes with
$\exp(s \ast \Theta)$ for every $s \in \mathbb{Z}^N$. -/
theorem IsThetaSelfSimilar.comp_toEuclideanLin {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hY : IsThetaSelfSimilar Θ Y P) (A : Matrix (Fin n) (Fin n) ℝ)
    (hcomm : ∀ s : Fin N → ℤ, Commute A (NormedSpace.exp (intTupleMatrixOp s Θ))) :
    IsThetaSelfSimilar Θ (fun t ω ↦ A.toEuclideanLin (Y t ω)) P := by
  intro s
  have hcomp := (hY s).comp_pointwise
    (fun _ ↦ ⇑(toEuclideanCLM (𝕜 := ℝ) A))
    (fun _ ↦ (toEuclideanCLM (𝕜 := ℝ) A).continuous.measurable)
  have hlhs : (fun (t : Fin N → ℤ) ω ↦ (toEuclideanCLM (𝕜 := ℝ) A) (Y (t + s) ω)) =
      fun t ω ↦ A.toEuclideanLin (Y (t + s) ω) := by funext t ω; rfl
  have hrhs : (fun (t : Fin N → ℤ) ω ↦
      (toEuclideanCLM (𝕜 := ℝ) A)
        ((NormedSpace.exp (intTupleMatrixOp s Θ)).toEuclideanLin (Y t ω))) =
      fun t ω ↦ (NormedSpace.exp (intTupleMatrixOp s Θ)).toEuclideanLin
        (A.toEuclideanLin (Y t ω)) := by
    funext t ω
    rw [toEuclideanCLM_apply, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      (hcomm s).eq, toLpLin_mul_same, LinearMap.comp_apply]
  rwa [hlhs, hrhs] at hcomp

namespace IsMultivariateFractionalBrownianSheet

variable {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {H : Fin n → Fin N → ℝ} {B : (Fin N → ℝ) → Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω}

theorem isProbabilityMeasure (hB : IsMultivariateFractionalBrownianSheet H B P) :
    IsProbabilityMeasure P := hB.indep_coords.isProbabilityMeasure

theorem hH_pos (hB : IsMultivariateFractionalBrownianSheet H B P) (k : Fin n) (j : Fin N) :
    0 < H k j := (hB.sheet_coord k).hH_pos j

theorem hH_le_one (hB : IsMultivariateFractionalBrownianSheet H B P) (k : Fin n) (j : Fin N) :
    H k j ≤ 1 := (hB.sheet_coord k).hH_le_one j

theorem isCommPosDefTuple_hurstDiagTuple (hB : IsMultivariateFractionalBrownianSheet H B P) :
    IsCommPosDefTuple (hurstDiagTuple H) :=
  Papers.arxiv_2401_09909.isCommPosDefTuple_hurstDiagTuple hB.hH_pos

/-- Every multivariate independent fractional Brownian sheet is a jointly Gaussian process in
`EuclideanSpace ℝ (Fin n)`. -/
theorem isGaussianProcess (hB : IsMultivariateFractionalBrownianSheet H B P) :
    IsGaussianProcess B P where
  hasGaussianLaw I := by
    have hind : iIndepFun (fun (k : Fin n) ω ↦ I.restrict (fun r ↦ (B r ω).ofLp k)) P :=
      hB.indep_coords.comp (fun _ ↦ I.restrict) (fun _ ↦ Finset.measurable_restrict I)
    have hgauss : HasGaussianLaw
        (fun ω (k : Fin n) ↦ I.restrict (fun r ↦ (B r ω).ofLp k)) P :=
      hind.hasGaussianLaw fun k ↦ (hB.sheet_coord k).isGaussianProcess.hasGaussianLaw I
    let en := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
    let L : (Fin n → I → ℝ) →L[ℝ] (I → EuclideanSpace ℝ (Fin n)) :=
      ContinuousLinearMap.pi fun r : I ↦
        en.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun k : Fin n ↦
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) r).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ I → ℝ) k))
    have heq : (fun ω ↦ I.restrict (B · ω)) =
        L ∘ (fun ω (k : Fin n) ↦ I.restrict (fun r ↦ (B r ω).ofLp k)) := by
      ext ω r k; simp [L, en, Finset.restrict_def]
    rw [heq]
    exact hgauss.map L

/-- The discrete linearly mixed field $G_t = A B_t$ is a Gaussian process in
`EuclideanSpace ℝ (Fin n)`. -/
theorem isGaussianProcess_discreteMixedSheet (hB : IsMultivariateFractionalBrownianSheet H B P)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    IsGaussianProcess (discreteMixedSheet A B) P :=
  (hB.isGaussianProcess.comp_right (fun (t : Fin N → ℤ) j ↦ (t j : ℝ))).comp_left
    (fun _ ↦ toEuclideanCLM (𝕜 := ℝ) A)

/-- Each unit-cube increment $\Delta_t (A B)$ has a Gaussian law in `EuclideanSpace ℝ (Fin n)`. -/
theorem hasGaussianLaw_unitCubeIncrement_discreteMixedSheet
    (hB : IsMultivariateFractionalBrownianSheet H B P)
    (A : Matrix (Fin n) (Fin n) ℝ) (t : Fin N → ℤ) :
    HasGaussianLaw (unitCubeIncrement (discreteMixedSheet A B) t) P := by
  classical
  have hgp : IsGaussianProcess (unitCubeIncrement (discreteMixedSheet A B)) P := by
    refine (hB.isGaussianProcess_discreteMixedSheet A).of_isGaussianProcess fun u ↦ ?_
    let pt (i : Fin N → Fin 2) : Fin N → ℤ := fun l ↦ u l - (i l : ℤ)
    let J : Finset (Fin N → ℤ) := Finset.univ.image pt
    let L : (J → EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      ∑ i : Fin N → Fin 2, ((-1 : ℝ) ^ (∑ l : Fin N, (i l : ℕ))) •
        ContinuousLinearMap.proj (R := ℝ) ⟨pt i, Finset.mem_image_of_mem pt (Finset.mem_univ i)⟩
    refine ⟨J, L, fun ω ↦ ?_⟩
    rw [unitCubeIncrement_def]; ext k; simp [L, Finset.restrict_def, pt, zsmul_eq_mul]
  exact hgp.hasGaussianLaw_eval t

private theorem measurable_stencil_sum {N : ℕ} (c : (Fin N → Fin 2) → ℝ)
    (pt : (Fin N → Fin 2) → (Fin N → ℝ)) :
    Measurable fun path : (Fin N → ℝ) → ℝ ↦ ∑ v : Fin N → Fin 2, c v * path (pt v) := by
  have h := (Finset.univ : Finset (Fin N → Fin 2)).measurable_sum fun v _ ↦
    ((measurable_pi_apply (pt v) : Measurable fun path : (Fin N → ℝ) → ℝ ↦ path (pt v))).const_mul
      (c v)
  simpa only [Finset.sum_apply] using h

/-- Discrete sampling of a multivariate independent fractional Brownian sheet on $\mathbb{Z}^N$ has
strictly stationary increments. -/
theorem hasStationaryIncrements_discrete (hB : IsMultivariateFractionalBrownianSheet H B P) :
    HasStationaryIncrements (fun (t : Fin N → ℤ) ω ↦ B (fun j ↦ (t j : ℝ)) ω) P := by
  rw [hasStationaryIncrements_iff]
  intro s m t
  let f (k : Fin n) (ω : Ω) (r : Fin N → ℝ) : ℝ := (B r ω).ofLp k
  let g₁ (_ : Fin n) (path : (Fin N → ℝ) → ℝ) (i : Fin m) : ℝ :=
    ∑ v : Fin N → Fin 2, ((-1 : ℝ) ^ (∑ l : Fin N, (v l : ℕ))) *
      path (fun j ↦ (((t i + s) j - (v j : ℤ) : ℤ) : ℝ))
  let g₂ (_ : Fin n) (path : (Fin N → ℝ) → ℝ) (i : Fin m) : ℝ :=
    ∑ v : Fin N → Fin 2, ((-1 : ℝ) ^ (∑ l : Fin N, (v l : ℕ))) *
      path (fun j ↦ ((t i j - (v j : ℤ) : ℤ) : ℝ))
  have hg₁ (k : Fin n) : Measurable (g₁ k) := .of_eval fun i ↦ measurable_stencil_sum _ _
  have hg₂ (k : Fin n) : Measurable (g₂ k) := .of_eval fun i ↦ measurable_stencil_sum _ _
  have hid (k : Fin n) : IdentDistrib (g₁ k ∘ f k) (g₂ k ∘ f k) P P := by
    have hstat := (hasStationaryIncrements_iff.mp
      (hB.sheet_coord k).hasStationaryIncrements_discrete) s m t
    have hproj : Measurable fun z : Fin m → EuclideanSpace ℝ (Fin 1) ↦
        fun i : Fin m ↦ (z i).ofLp 0 :=
      .of_eval fun i ↦ ((measurable_pi_apply 0).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable).comp (measurable_pi_apply i)
    have hc := hstat.comp hproj
    have heq₁ : ((fun z (i : Fin m) ↦ (z i).ofLp 0) ∘
        fun ω i ↦ unitCubeIncrement
          (fun (u : Fin N → ℤ) ω' ↦
            (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ (B (fun j ↦ (u j : ℝ)) ω').ofLp k)
          (t i + s) ω) = g₁ k ∘ f k := by
      funext ω i; simp [g₁, f, unitCubeIncrement_def, zsmul_eq_mul]
    have heq₂ : ((fun z (i : Fin m) ↦ (z i).ofLp 0) ∘
        fun ω i ↦ unitCubeIncrement
          (fun (u : Fin N → ℤ) ω' ↦
            (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ (B (fun j ↦ (u j : ℝ)) ω').ofLp k)
          (t i) ω) = g₂ k ∘ f k := by
      funext ω i; simp [g₂, f, unitCubeIncrement_def, zsmul_eq_mul]
    rwa [heq₁, heq₂] at hc
  have hpack := identDistrib_pack_of_iIndepFun hB.indep_coords hg₁ hg₂ hid
  have hlhs : (fun ω (i : Fin m) ↦
      (WithLp.equiv 2 (Fin n → ℝ)).symm fun k ↦ g₁ k (f k ω) i) =
      fun ω i ↦ unitCubeIncrement (fun (u : Fin N → ℤ) ω' ↦ B (fun j ↦ (u j : ℝ)) ω')
        (t i + s) ω := by
    funext ω i; ext k; simp [g₁, f, unitCubeIncrement_def, zsmul_eq_mul]
  have hrhs : (fun ω (i : Fin m) ↦
      (WithLp.equiv 2 (Fin n → ℝ)).symm fun k ↦ g₂ k (f k ω) i) =
      fun ω i ↦ unitCubeIncrement (fun (u : Fin N → ℤ) ω' ↦ B (fun j ↦ (u j : ℝ)) ω')
        (t i) ω := by
    funext ω i; ext k; simp [g₂, f, unitCubeIncrement_def, zsmul_eq_mul]
  rwa [hlhs, hrhs] at hpack

/-- For any $n \times n$ matrix $A$, the discrete linearly mixed field $G_t = A B_t$ has strictly
stationary increments. -/
theorem hasStationaryIncrements_discreteMixedSheet
    (hB : IsMultivariateFractionalBrownianSheet H B P) (A : Matrix (Fin n) (Fin n) ℝ) :
    HasStationaryIncrements (discreteMixedSheet A B) P := by
  rw [hasStationaryIncrements_iff]
  intro s
  have hcomp :=
    (hasStationaryIncrements_iff.mp hB.hasStationaryIncrements_discrete s).comp_pointwise
      (fun _ ↦ ⇑(toEuclideanCLM (𝕜 := ℝ) A))
      (fun _ ↦ (toEuclideanCLM (𝕜 := ℝ) A).continuous.measurable)
  simpa [unitCubeIncrement_discreteMixedSheet] using hcomp

/-- Boundary condition on coordinate hyperplanes: if $t_l = 0$ for some $l$, then
$G_t = A B_t = 0$ $P$-almost surely. -/
theorem ae_eq_zero_discreteMixedSheet_of_coord_zero
    (hB : IsMultivariateFractionalBrownianSheet H B P) (A : Matrix (Fin n) (Fin n) ℝ)
    {t : Fin N → ℤ} (ht : ∃ l : Fin N, t l = 0) :
    discreteMixedSheet A B t =ᵐ[P] 0 := by
  obtain ⟨l, hl⟩ := ht
  have hcoord (k : Fin n) : (fun ω ↦ (B (fun j ↦ (t j : ℝ)) ω).ofLp k) =ᵐ[P] 0 :=
    (hB.sheet_coord k).eval_ae_eq_zero_of_coord_zero ⟨l, by simp [hl]⟩
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω
  have hB0 : B (fun j ↦ (t j : ℝ)) ω = 0 := by ext k; exact hω k
  simp [discreteMixedSheet_apply, hB0]

/-- Every evaluation $G_t = A B_t$ of the discrete linearly mixed sheet is Bochner integrable. -/
theorem integrable_discreteMixedSheet
    (hB : IsMultivariateFractionalBrownianSheet H B P) (A : Matrix (Fin n) (Fin n) ℝ)
    (t : Fin N → ℤ) : Integrable (discreteMixedSheet A B t) P :=
  ((hB.isGaussianProcess_discreteMixedSheet A).hasGaussianLaw_eval t).integrable

/-- Every unit-cube increment $\Delta_t (A B)$ is Bochner integrable. -/
theorem integrable_unitCubeIncrement_discreteMixedSheet
    (hB : IsMultivariateFractionalBrownianSheet H B P) (A : Matrix (Fin n) (Fin n) ℝ)
    (t : Fin N → ℤ) : Integrable (unitCubeIncrement (discreteMixedSheet A B) t) P :=
  (hB.hasGaussianLaw_unitCubeIncrement_discreteMixedSheet A t).integrable

/-- Every Euclidean norm $\|\Delta_t (A B)\|$ of a unit-cube increment is integrable. -/
theorem integrable_norm_unitCubeIncrement_discreteMixedSheet
    (hB : IsMultivariateFractionalBrownianSheet H B P) (A : Matrix (Fin n) (Fin n) ℝ)
    (t : Fin N → ℤ) :
    Integrable (fun ω ↦ ‖unitCubeIncrement (discreteMixedSheet A B) t ω‖) P :=
  (hB.integrable_unitCubeIncrement_discreteMixedSheet A t).norm

/-- Integrability of $\|\Delta_{\mathbf{1}} (A B)\|$ at $t = \mathbf{1}$. -/
theorem integrable_norm_unitCubeIncrement_discreteMixedSheet_one
    (hB : IsMultivariateFractionalBrownianSheet H B P) (A : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (fun ω ↦ ‖unitCubeIncrement (discreteMixedSheet A B) 1 ω‖) P :=
  hB.integrable_norm_unitCubeIncrement_discreteMixedSheet A 1

/-- Exact second Euclidean norm moment of the unit-cube increment $\Delta_t (A B)$:
$\mathbb{E}[\|\Delta_t (A B)\|^2] = \sum_{i,j} A_{ij}^2$ (Frobenius norm squared). -/
theorem integral_norm_sq_unitCubeIncrement_discreteMixedSheet
    (hB : IsMultivariateFractionalBrownianSheet H B P) (A : Matrix (Fin n) (Fin n) ℝ)
    (t : Fin N → ℤ) :
    ∫ ω, ‖unitCubeIncrement (discreteMixedSheet A B) t ω‖ ^ 2 ∂P =
      ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let Z : Fin n → Ω → ℝ := fun j ω ↦
    unitCubeIncrement (fun s : Fin N → ℤ ↦ fun ω' ↦ (B (fun l ↦ (s l : ℝ)) ω').ofLp j) t ω
  have hZ_indep : iIndepFun Z P := by
    let g (_ : Fin n) (path : (Fin N → ℝ) → ℝ) : ℝ :=
      ∑ v : Fin N → Fin 2, ((-1 : ℝ) ^ (∑ l : Fin N, (v l : ℕ))) *
        path (fun l ↦ ((t l - (v l : ℤ) : ℤ) : ℝ))
    have hg (j : Fin n) : Measurable (g j) := measurable_stencil_sum _ _
    have hind := hB.indep_coords.comp g hg
    have heq : (fun j ↦ g j ∘ fun ω (r : Fin N → ℝ) ↦ (B r ω).ofLp j) = Z := by
      funext j ω; simp [g, Z, unitCubeIncrement_def, zsmul_eq_mul]
    rwa [heq] at hind
  have hZ_mem (j : Fin n) : MemLp (Z j) 2 P :=
    ((hB.sheet_coord j).isGaussianProcess_unitCubeIncrement_discrete.hasGaussianLaw_eval
      t).memLp_two
  have hZ_mean (j : Fin n) : ∫ ω, Z j ω ∂P = 0 :=
    (hB.sheet_coord j).integral_unitCubeIncrement_discrete t
  have hZ_prod (j₁ j₂ : Fin n) :
      ∫ ω, Z j₁ ω * Z j₂ ω ∂P = if j₁ = j₂ then 1 else 0 := by
    have hc := covariance_eq_sub (hZ_mem j₁) (hZ_mem j₂)
    rw [hZ_mean j₁, hZ_mean j₂, mul_zero, sub_zero] at hc
    change cov[Z j₁, Z j₂; P] = ∫ ω, Z j₁ ω * Z j₂ ω ∂P at hc
    rw [← hc]
    by_cases hjj : j₁ = j₂
    · subst hjj
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
        covariance_self ((hZ_mem j₁).aestronglyMeasurable.aemeasurable)]
      exact (hB.sheet_coord j₁).variance_unitCubeIncrement_discrete t
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hjj h))]
      exact (hZ_indep.indepFun hjj).covariance_eq_zero (hZ_mem j₁) (hZ_mem j₂)
  have hnorm_sq (ω : Ω) :
      ‖unitCubeIncrement (discreteMixedSheet A B) t ω‖ ^ 2 =
        ∑ i : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
          (A i j₁ * A i j₂) * (Z j₁ ω * Z j₂ ω) := by
    rw [unitCubeIncrement_discreteMixedSheet, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    have hcoord : (A.toEuclideanLin
        (unitCubeIncrement (fun s ω' ↦ B (fun j ↦ (s j : ℝ)) ω') t ω)).ofLp i =
        ∑ j : Fin n, A i j * Z j ω := by
      have hp (j : Fin n) :
          (unitCubeIncrement (fun s ω' ↦ B (fun l ↦ (s l : ℝ)) ω') t ω).ofLp j = Z j ω :=
        map_unitCubeIncrement (EuclideanSpace.proj j)
          (fun s ω' ↦ B (fun l ↦ (s l : ℝ)) ω') t ω
      simp [toEuclideanLin, mulVec, dotProduct, hp]
    rw [hcoord, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j₂ _ ↦ by ring
  simp_rw [hnorm_sq]
  have hint_prod (i j₁ j₂ : Fin n) :
      Integrable (fun ω ↦ (A i j₁ * A i j₂) * (Z j₁ ω * Z j₂ ω)) P :=
    ((hZ_mem j₁).integrable_mul (hZ_mem j₂)).const_mul _
  rw [integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j₁ _ ↦ integrable_finsetSum _ fun j₂ _ ↦ hint_prod i j₁ j₂]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j₁ _ ↦ integrable_finsetSum _ fun j₂ _ ↦ hint_prod i j₁ j₂]
  have hinner (j₁ : Fin n) :
      (∫ ω, ∑ j₂ : Fin n, (A i j₁ * A i j₂) * (Z j₁ ω * Z j₂ ω) ∂P) = (A i j₁) ^ 2 := by
    rw [integral_finsetSum _ fun j₂ _ ↦ hint_prod i j₁ j₂]
    have hterm (j₂ : Fin n) :
        (∫ ω, (A i j₁ * A i j₂) * (Z j₁ ω * Z j₂ ω) ∂P) =
          if j₁ = j₂ then (A i j₁) ^ 2 else 0 := by
      rw [integral_const_mul, hZ_prod j₁ j₂]
      by_cases hjj : j₁ = j₂
      · subst hjj; simp [sq]
      · simp [hjj]
    simp_rw [hterm]; simp
  simp_rw [hinner]

/-- Exact Frobenius-norm formula at $t = \mathbf{1}$:
$\mathbb{E}[\|\Delta_{\mathbf{1}} (A B)\|^2] = \sum_{i,j} A_{ij}^2$. -/
theorem integral_norm_sq_unitCubeIncrement_discreteMixedSheet_one
    (hB : IsMultivariateFractionalBrownianSheet H B P) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∫ ω, ‖unitCubeIncrement (discreteMixedSheet A B) 1 ω‖ ^ 2 ∂P =
      ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 :=
  hB.integral_norm_sq_unitCubeIncrement_discreteMixedSheet A 1

/-- Non-degeneracy: whenever $A \ne 0$, the second moment
$\mathbb{E}[\|\Delta_{\mathbf{1}} (A B)\|^2] = \sum_{i,j} A_{ij}^2$ is strictly positive. -/
theorem integral_norm_sq_unitCubeIncrement_discreteMixedSheet_one_pos
    (hB : IsMultivariateFractionalBrownianSheet H B P)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ≠ 0) :
    0 < ∫ ω, ‖unitCubeIncrement (discreteMixedSheet A B) 1 ω‖ ^ 2 ∂P := by
  rw [hB.integral_norm_sq_unitCubeIncrement_discreteMixedSheet_one A]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hA
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hi₀
  refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (A i j))
    ⟨i₀, Finset.mem_univ i₀, ?_⟩
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg (A i₀ j))
    ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩

/-- Whenever $A \ne 0$, the unit-cube increment $\Delta_{\mathbf{1}} (A B)$ does not vanish
$P$-almost surely. -/
theorem not_ae_eq_zero_unitCubeIncrement_discreteMixedSheet_one
    (hB : IsMultivariateFractionalBrownianSheet H B P)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ≠ 0) :
    ¬ (unitCubeIncrement (discreteMixedSheet A B) 1 =ᵐ[P] 0) := by
  intro hae
  have hzero : ∫ ω, ‖unitCubeIncrement (discreteMixedSheet A B) 1 ω‖ ^ 2 ∂P = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae] with ω hω using by simp [hω]
  exact (hB.integral_norm_sq_unitCubeIncrement_discreteMixedSheet_one_pos hA).ne' hzero

/-- Continuous-parameter multi-operator self-similarity of a multivariate independent fractional
Brownian sheet with $\Theta_j = \mathrm{diag}(H^{(1)}_j, \dots, H^{(n)}_j)$. -/
theorem isContMultiSelfSimilar (hB : IsMultivariateFractionalBrownianSheet H B P) :
    IsContMultiSelfSimilar (hurstDiagTuple H) B P := by
  intro a m r
  let f (k : Fin n) (ω : Ω) (u : Fin N → ℝ) : ℝ := (B u ω).ofLp k
  let g₁ (_ : Fin n) (path : (Fin N → ℝ) → ℝ) (i : Fin m) : ℝ :=
    path (fun j ↦ a.1 j * (r i).1 j)
  let g₂ (k : Fin n) (path : (Fin N → ℝ) → ℝ) (i : Fin m) : ℝ :=
    (∏ j : Fin N, (a.1 j) ^ (H k j)) * path (r i).1
  have hg₁ (k : Fin n) : Measurable (g₁ k) := .of_eval fun _ ↦ measurable_pi_apply _
  have hg₂ (k : Fin n) : Measurable (g₂ k) :=
    .of_eval fun _ ↦ measurable_const.mul (measurable_pi_apply _)
  have hid (k : Fin n) : IdentDistrib (g₁ k ∘ f k) (g₂ k ∘ f k) P P := by
    have hss := (hB.sheet_coord k).isContMultiSelfSimilar a m r
    have hproj : Measurable fun z : Fin m → EuclideanSpace ℝ (Fin 1) ↦
        fun i : Fin m ↦ (z i).ofLp 0 :=
      .of_eval fun i ↦ ((measurable_pi_apply 0).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable).comp (measurable_pi_apply i)
    have hc := hss.comp hproj
    have heq₁ : ((fun z (i : Fin m) ↦ (z i).ofLp 0) ∘
        fun ω i ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦
          (B (fun j ↦ a.1 j * (r i).1 j) ω).ofLp k) = g₁ k ∘ f k := rfl
    have heq₂ : ((fun z (i : Fin m) ↦ (z i).ofLp 0) ∘
        fun ω i ↦ (((List.finRange N).map fun j ↦
          matrixPosPow (a.1 j) (Matrix.diagonal (fun _ : Fin 1 ↦ H k j))).prod).toEuclideanLin
            ((WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ (B (r i).1 ω).ofLp k)) =
        g₂ k ∘ f k := by
      funext ω i
      rw [list_prod_matrixPosPow_diagonal a.2 (fun j (_ : Fin 1) ↦ H k j)]
      simp [g₂, f, toEuclideanLin]
    rwa [heq₁, heq₂] at hc
  have hpack := identDistrib_pack_of_iIndepFun hB.indep_coords hg₁ hg₂ hid
  have hlhs : (fun ω (i : Fin m) ↦
      (WithLp.equiv 2 (Fin n → ℝ)).symm fun k ↦ g₁ k (f k ω) i) =
      fun ω i ↦ B (fun j ↦ a.1 j * (r i).1 j) ω := by funext ω i; ext k; rfl
  have hrhs : (fun ω (i : Fin m) ↦
      (WithLp.equiv 2 (Fin n → ℝ)).symm fun k ↦ g₂ k (f k ω) i) =
      fun ω i ↦ (((List.finRange N).map fun j ↦
        matrixPosPow (a.1 j) (hurstDiagTuple H j)).prod).toEuclideanLin (B (r i).1 ω) := by
    funext ω i
    change _ = (((List.finRange N).map fun j ↦
      matrixPosPow (a.1 j) (Matrix.diagonal (fun k ↦ H k j))).prod).toEuclideanLin (B (r i).1 ω)
    rw [list_prod_matrixPosPow_diagonal a.2 (fun j k ↦ H k j)]
    ext k; simp [g₂, f, toEuclideanLin, mulVec_diagonal]
  rwa [hlhs, hrhs] at hpack

/-- Exponential-clock sampling $(B_{e^t})_{t \in \mathbb{Z}^N}$ of a multivariate independent
fractional Brownian sheet is $\Theta$-self-similar with
$\Theta_j = \mathrm{diag}(H^{(1)}_j, \dots, H^{(n)}_j)$. -/
theorem isThetaSelfSimilar_expClockField (hB : IsMultivariateFractionalBrownianSheet H B P) :
    IsThetaSelfSimilar (hurstDiagTuple H) (expClockField B) P :=
  hB.isContMultiSelfSimilar.isThetaSelfSimilar_expClockField hB.isCommPosDefTuple_hurstDiagTuple

/-- If $A$ commutes with $\exp(s \ast \Theta)$ for every $s \in \mathbb{Z}^N$, then
$Y_{e^t} = A B_{e^t}$ is $\Theta$-self-similar with $\Theta = \mathrm{hurstDiagTuple}(H)$. -/
theorem isThetaSelfSimilar_toEuclideanLin_expClockField
    (hB : IsMultivariateFractionalBrownianSheet H B P) (A : Matrix (Fin n) (Fin n) ℝ)
    (hcomm : ∀ s : Fin N → ℤ,
      Commute A (NormedSpace.exp (intTupleMatrixOp s (hurstDiagTuple H)))) :
    IsThetaSelfSimilar (hurstDiagTuple H) (fun t ω ↦ A.toEuclideanLin (expClockField B t ω)) P :=
  hB.isThetaSelfSimilar_expClockField.comp_toEuclideanLin A hcomm

/-- Sufficient condition (a): when $A$ is diagonal, $Y_{e^t} = A B_{e^t}$ is
$\Theta$-self-similar. -/
theorem isThetaSelfSimilar_of_isDiag
    (hB : IsMultivariateFractionalBrownianSheet H B P)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsDiag) :
    IsThetaSelfSimilar (hurstDiagTuple H) (fun t ω ↦ A.toEuclideanLin (expClockField B t ω)) P :=
  hB.isThetaSelfSimilar_toEuclideanLin_expClockField A
    (commute_exp_intTupleMatrixOp_hurstDiagTuple_of_isDiag hA H)

/-- Sufficient condition (b): when all $n$ sheets share a common Hurst multi-index $H_0$,
$Y_{e^t} = A B_{e^t}$ is $\Theta$-self-similar for every $n \times n$ matrix $A$. -/
theorem isThetaSelfSimilar_of_eq_const
    (hB : IsMultivariateFractionalBrownianSheet H B P)
    (A : Matrix (Fin n) (Fin n) ℝ) (hH : ∃ H₀ : Fin N → ℝ, ∀ k, H k = H₀) :
    IsThetaSelfSimilar (hurstDiagTuple H) (fun t ω ↦ A.toEuclideanLin (expClockField B t ω)) P :=
  hB.isThetaSelfSimilar_toEuclideanLin_expClockField A
    (commute_exp_intTupleMatrixOp_hurstDiagTuple_of_eq_const A hH)

end IsMultivariateFractionalBrownianSheet

/-! ### Non-diagonal commuting positive-definite matrix tuple witness in $(S_+^2)^2_c$ -/

/-- Explicit pair of non-diagonal commuting $2 \times 2$ real symmetric positive-definite
matrices: $\Theta_0 = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ and
$\Theta_1 = \begin{pmatrix} 3 & -1 \\ -1 & 3 \end{pmatrix}$. -/
def nonDiagCommPosDefTuple : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.of ![![2, 1], ![1, 2]]
  | 1 => Matrix.of fun i j : Fin 2 ↦ if i = j then 3 else -1

@[simp]
theorem nonDiagCommPosDefTuple_zero :
    nonDiagCommPosDefTuple 0 = Matrix.of ![![2, 1], ![1, 2]] := by rfl

@[simp]
theorem nonDiagCommPosDefTuple_one :
    nonDiagCommPosDefTuple 1 = Matrix.of (fun i j : Fin 2 ↦ if i = j then 3 else -1) := by rfl

private theorem fin_two_vec_ne_zero {v : Fin 2 → ℝ} (hv : v ≠ 0) : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
  by_contra hnot
  push Not at hnot
  exact hv (funext fun i ↦ by fin_cases i <;> [exact hnot.1; exact hnot.2])

/-- `nonDiagCommPosDefTuple` belongs to $(S_+^2)^2_c$: both matrices are symmetric
positive-definite and commute under matrix multiplication. -/
theorem isCommPosDefTuple_nonDiagCommPosDefTuple :
    IsCommPosDefTuple nonDiagCommPosDefTuple := by
  rw [isCommPosDefTuple_iff, isPosDefTuple_iff]
  refine ⟨fun k ↦ ?_, fun j k _ ↦ ?_⟩
  · fin_cases k <;> dsimp only
    · refine Matrix.posDef_iff_dotProduct_mulVec.mpr
        ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [nonDiagCommPosDefTuple], fun v hv ↦ ?_⟩
      have hquad : star v ⬝ᵥ (nonDiagCommPosDefTuple 0 *ᵥ v) =
          (v 0 + v 1) ^ 2 + (v 0) ^ 2 + (v 1) ^ 2 := by
        simp only [nonDiagCommPosDefTuple_zero, dotProduct, mulVec, Matrix.of_apply,
          Fin.sum_univ_two, Pi.star_apply, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      change 0 < star v ⬝ᵥ (nonDiagCommPosDefTuple 0 *ᵥ v)
      rw [hquad]
      rcases fin_two_vec_ne_zero hv with h0 | h1
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 0 + v 1), sq_nonneg (v 1)]
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0 + v 1), sq_nonneg (v 0)]
    · refine Matrix.posDef_iff_dotProduct_mulVec.mpr
        ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [nonDiagCommPosDefTuple], fun v hv ↦ ?_⟩
      have hquad : star v ⬝ᵥ (nonDiagCommPosDefTuple 1 *ᵥ v) =
          (v 0 - v 1) ^ 2 + 2 * (v 0) ^ 2 + 2 * (v 1) ^ 2 := by
        simp only [nonDiagCommPosDefTuple_one, dotProduct, mulVec, Matrix.of_apply,
          Fin.sum_univ_two, Pi.star_apply, star_trivial]
        norm_num; ring
      change 0 < star v ⬝ᵥ (nonDiagCommPosDefTuple 1 *ᵥ v)
      rw [hquad]
      rcases fin_two_vec_ne_zero hv with h0 | h1
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 0 - v 1), sq_nonneg (v 1)]
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0 - v 1), sq_nonneg (v 0)]
  · change Commute (nonDiagCommPosDefTuple j) (nonDiagCommPosDefTuple k)
    rw [commute_iff_eq]
    ext i l
    fin_cases j <;> fin_cases k <;> fin_cases i <;> fin_cases l <;>
      simp [nonDiagCommPosDefTuple, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Neither entry of `nonDiagCommPosDefTuple` is diagonal; in particular
`¬ (nonDiagCommPosDefTuple 0).IsDiag`. -/
theorem not_isDiag_nonDiagCommPosDefTuple_zero :
    ¬ (nonDiagCommPosDefTuple 0).IsDiag := fun hdiag ↦ by
  have h01 : nonDiagCommPosDefTuple 0 0 1 = 0 := hdiag (by decide)
  simp [nonDiagCommPosDefTuple] at h01

theorem not_isDiag_nonDiagCommPosDefTuple_one :
    ¬ (nonDiagCommPosDefTuple 1).IsDiag := fun hdiag ↦ by
  have h01 : nonDiagCommPosDefTuple 1 0 1 = 0 := hdiag (by decide)
  simp [nonDiagCommPosDefTuple] at h01

end Papers.arxiv_2401_09909
