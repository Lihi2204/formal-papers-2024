module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Ponomarev, "A Method to Extrapolate
   the Data for the Inverse Magnetisation Problem with a Planar Sample", arXiv:2411.09331,
   https://arxiv.org/abs/2411.09331. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09331.PoissonKernel
public import Papers.arxiv_2411_09331.PoissonKernelAnalytic
public import TauCeti.Analysis.Fourier.RieszTransform.Basic

import PaperLib.Analysis.UpperHalfSpaceCarleson.PoissonSemigroup
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.L2Multiplier
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Fourier Representation, Riesz-Transform Reformulation, and Field Uniqueness

This module establishes the two-dimensional Fourier transforms of the Poisson kernel `p_h` and its
first partial derivatives `∂_{x_i} p_h` and `∂_h p_h` for `h > 0`, the Riesz-transform
reformulation `B_3(x, h) = -(1 / 2) (∂_h p_h ⋆ f_M)(x)` with `f_M = R_1 M_1 + R_2 M_2 + M_3`,
the strict positivity on `L²(ℝ²)` of the convolution operator `f ↦ -(1 / 2) (∂_h p_h ⋆ f)`, and
global uniqueness of the vertical magnetic field extrapolant from measurements on any nonempty
open set `Q ⊆ ℝ²`.

## Main declarations

* `Papers.«arxiv-2411.09331».fourier_poissonKernel_plane`:
  the 2D Fourier transform `𝓕 p_h(ξ) = exp(-2π h ‖ξ‖)` for `h > 0`.
* `Papers.«arxiv-2411.09331».fourier_poissonKernelDh`,
  `Papers.«arxiv-2411.09331».fourier_poissonKernelDx`:
  the 2D Fourier transforms `𝓕 (∂_h p_h)(ξ) = -2π ‖ξ‖ exp(-2π h ‖ξ‖)` and
  `𝓕 (∂_{x_i} p_h)(ξ) = 2π i ξ_i exp(-2π h ‖ξ‖)`.
* `Papers.«arxiv-2411.09331».rieszMagnetization`:
  the combined Riesz-transformed magnetization `f_M = R_1 M_1 + R_2 M_2 + M_3 ∈ L²(ℝ²)`.
* `Papers.«arxiv-2411.09331».forwardB3Univ_eq_riesz`:
  the Riesz-transform convolution identity `\label{eq:B3_via_fM}`.
* `Papers.«arxiv-2411.09331».inner_neg_half_poissonKernelDh_conv_nonneg`,
  `Papers.«arxiv-2411.09331».eq_zero_of_neg_half_poissonKernelDh_conv_ae_eq_zero`:
  positivity and injectivity on `L²(ℝ²)` of `f ↦ -(1 / 2) (∂_h p_h ⋆ f)`.
* `Papers.«arxiv-2411.09331».proposition_1_ext_uniq`,
  `Papers.«arxiv-2411.09331».proposition_1_ext_uniq_of_support`:
  uniqueness of `f_M` in `L²(ℝ²)` and global uniqueness of the extrapolated vertical magnetic
  field `B_3(·, h)` on `ℝ²` from data on a nonempty open set `Q ⊆ ℝ²` (`\label{prop:ext_uniq}`).

## Source correspondence

In `ponomarev_paper_preprint.tex` (`arXiv:2411.09331`):
* Equation `\label{eq:B3_via_fM}` (Section 2, lines 98–101): `rieszMagnetization`,
  `forwardB3Univ_eq_riesz`.
* Proposition `\label{prop:ext_uniq}` (Section 2, lines 93–109):
  `inner_neg_half_poissonKernelDh_conv_nonneg`,
  `eq_zero_of_neg_half_poissonKernelDh_conv_ae_eq_zero`,
  `proposition_1_ext_uniq`, `proposition_1_ext_uniq_of_support`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexInnerProductSpace ENNReal FourierTransform RealInnerProductSpace

namespace Papers.arxiv_2411_09331

/-! ### 1. Two-dimensional Fourier transforms of `p_h`, `∂_h p_h`, and `∂_{x_i} p_h` -/

private lemma poissonKernel_eq_measureTheory_poissonKernel {h : ℝ} (hh : 0 < h) (x : Plane) :
    poissonKernel h x = MeasureTheory.poissonKernel h x := by
  have hfin : ((Module.finrank ℝ Plane : ℝ) + 1) / 2 = (3 : ℝ) / 2 := by
    have hfr : Module.finrank ℝ Plane = 2 := by
      change Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2
      simp
    rw [hfr]
    norm_num
  have hgam : Real.Gamma ((3 : ℝ) / 2) = (1 / 2) * Real.sqrt Real.pi := by
    rw [show (3 : ℝ) / 2 = (1 : ℝ) / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hpi : Real.Gamma ((3 : ℝ) / 2) * Real.pi ^ (-(3 : ℝ) / 2) = (2 * Real.pi)⁻¹ := by
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    rw [hgam, Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hpi_pos,
      show (1 : ℝ) / 2 + -(3 : ℝ) / 2 = (-1 : ℝ) by norm_num,
      Real.rpow_neg_one, mul_inv]
    ring
  have hpos : 0 < ‖x‖ ^ 2 + h ^ 2 := by positivity
  rw [poissonKernel_def, MeasureTheory.poissonKernel_def, hfin]
  have hpi' : Real.Gamma ((3 : ℝ) / 2) * Real.pi ^ (-((3 : ℝ) / 2)) = (2 * Real.pi)⁻¹ := by
    convert hpi using 2
    ring_nf
  rw [hpi', Real.rpow_neg hpos.le]
  ring

/-- Two-dimensional Fourier transform `𝓕 p_h(ξ) = exp(-2π h ‖ξ‖)` for `h > 0`. -/
theorem fourier_poissonKernel_plane {h : ℝ} (hh : 0 < h) (ξ : Plane) :
    𝓕 (fun x : Plane ↦ (poissonKernel h x : ℂ)) ξ =
      ((Real.exp (-(2 * Real.pi * h * ‖ξ‖))) : ℂ) := by
  have hfun : (fun x : Plane ↦ (poissonKernel h x : ℂ)) =
      fun x : Plane ↦ (MeasureTheory.poissonKernel h x : ℂ) := by
    ext x
    rw [poissonKernel_eq_measureTheory_poissonKernel hh x]
  rw [hfun, MeasureTheory.fourier_poissonKernel hh ξ]

/-- Two-dimensional Fourier transform `𝓕 (∂_h p_h)(ξ) = -2π ‖ξ‖ exp(-2π h ‖ξ‖)` for `h > 0`. -/
theorem fourier_poissonKernelDh {h : ℝ} (hh : 0 < h) (ξ : Plane) :
    𝓕 (fun x : Plane ↦ (poissonKernelDh h x : ℂ)) ξ =
      (-2 * Real.pi * ‖ξ‖ : ℂ) * ((Real.exp (-(2 * Real.pi * h * ‖ξ‖))) : ℂ) := by
  let F : ℝ → Plane → ℂ := fun s x ↦
    Real.fourierChar (-⟪x, ξ⟫) • (poissonKernel s x : ℂ)
  let F' : ℝ → Plane → ℂ := fun s x ↦
    Real.fourierChar (-⟪x, ξ⟫) • (poissonKernelDh s x : ℂ)
  let bound : Plane → ℝ := fun x ↦ (4 / h) * poissonKernel (h / 2) x
  have hchar_cont : Continuous fun x : Plane ↦ (Real.fourierChar (-⟪x, ξ⟫) : ℂ) :=
    (continuous_subtype_val.comp Real.continuous_fourierChar).comp
      (continuous_id.inner continuous_const).neg
  have hchar_norm (x : Plane) : ‖(Real.fourierChar (-⟪x, ξ⟫) : ℂ)‖ = 1 :=
    Circle.norm_coe _
  have hF_meas : ∀ᶠ s in 𝓝 h, AEStronglyMeasurable (F s) volume :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds h (half_pos hh)) fun s hs ↦ by
      have hs_dist : |s - h| < h / 2 := by
        simpa [Metric.mem_ball, Real.dist_eq] using hs
      have hs_pos : 0 < s := by linarith [(abs_lt.mp hs_dist).1]
      exact (hchar_cont.mul (Complex.continuous_ofReal.comp
        (contDiff_poissonKernel hs_pos).continuous)).aestronglyMeasurable
  have hF_int : Integrable (F h) volume := by
    refine (integrable_poissonKernel hh).mono'
      (hchar_cont.mul (Complex.continuous_ofReal.comp
        (contDiff_poissonKernel hh).continuous)).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    simp only [F, Circle.smul_def, smul_eq_mul, norm_mul, hchar_norm, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    exact (abs_of_pos (poissonKernel_pos hh x)).le
  have hF'_meas : AEStronglyMeasurable (F' h) volume :=
    (hchar_cont.mul (Complex.continuous_ofReal.comp
      (contDiff_poissonKernelDh hh).continuous)).aestronglyMeasurable
  have h_bound : ∀ᵐ x : Plane, ∀ s ∈ Metric.ball h (h / 2), ‖F' s x‖ ≤ bound x := by
    refine .of_forall fun x s hs ↦ ?_
    have hs_dist : |s - h| < h / 2 := by
      simpa [Metric.mem_ball, Real.dist_eq] using hs
    have hs_pos : 0 < s := by linarith [(abs_lt.mp hs_dist).1]
    have hs_ge : h / 2 ≤ s := by linarith [(abs_lt.mp hs_dist).1]
    have hpos_half : 0 < ‖x‖ ^ 2 + (h / 2) ^ 2 := by positivity
    have hle_sq : ‖x‖ ^ 2 + (h / 2) ^ 2 ≤ ‖x‖ ^ 2 + s ^ 2 := by gcongr
    have hrpow_le : (‖x‖ ^ 2 + s ^ 2) ^ (-(3 : ℝ) / 2) ≤
        (‖x‖ ^ 2 + (h / 2) ^ 2) ^ (-(3 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos hpos_half hle_sq (by norm_num)
    have hbound_eq : bound x = (1 / Real.pi) * (‖x‖ ^ 2 + (h / 2) ^ 2) ^ (-(3 : ℝ) / 2) := by
      simp only [bound, poissonKernel_def, neg_div, Real.rpow_neg hpos_half.le]
      field_simp [hh.ne', Real.pi_pos.ne']
      ring
    calc ‖F' s x‖
      _ = |poissonKernelDh s x| := by
          simp [F', Circle.smul_def, hchar_norm, Real.norm_eq_abs]
      _ ≤ (1 / Real.pi) * (‖x‖ ^ 2 + s ^ 2) ^ (-(3 : ℝ) / 2) := abs_poissonKernelDh_le hs_pos x
      _ ≤ (1 / Real.pi) * (‖x‖ ^ 2 + (h / 2) ^ 2) ^ (-(3 : ℝ) / 2) := by gcongr
      _ = bound x := hbound_eq.symm
  have hbound_int : Integrable bound volume :=
    (integrable_poissonKernel (half_pos hh)).const_mul (4 / h)
  have h_diff : ∀ᵐ x : Plane, ∀ s ∈ Metric.ball h (h / 2),
      HasDerivAt (fun u ↦ F u x) (F' s x) s := by
    refine .of_forall fun x s hs ↦ ?_
    have hs_dist : |s - h| < h / 2 := by
      simpa [Metric.mem_ball, Real.dist_eq] using hs
    have hs_pos : 0 < s := by linarith [(abs_lt.mp hs_dist).1]
    have hd1 : HasDerivAt (fun u : ℝ ↦ (poissonKernel u x : ℂ)) (poissonKernelDh s x : ℂ) s :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_poissonKernel_height hs_pos x)
    have hd2 := hd1.const_mul (Real.fourierChar (-⟪x, ξ⟫) : ℂ)
    simpa [F, F', Circle.smul_def, smul_eq_mul] using hd2
  have h_int_deriv : HasDerivAt (fun s : ℝ ↦ ∫ x : Plane, F s x) (∫ x : Plane, F' h x) h :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds h (half_pos hh)) hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  have h_ev : (fun s : ℝ ↦ ∫ x : Plane, F s x) =ᶠ[𝓝 h]
      fun s : ℝ ↦ ((Real.exp (-(2 * Real.pi * s * ‖ξ‖))) : ℂ) := by
    filter_upwards [Ioi_mem_nhds hh] with s hs
    simpa [F, Real.fourier_eq] using fourier_poissonKernel_plane hs ξ
  have h_exp_deriv : HasDerivAt (fun s : ℝ ↦ ((Real.exp (-(2 * Real.pi * s * ‖ξ‖))) : ℂ))
      ((-2 * Real.pi * ‖ξ‖ : ℂ) * ((Real.exp (-(2 * Real.pi * h * ‖ξ‖))) : ℂ)) h := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -(2 * Real.pi * s * ‖ξ‖)) (-(2 * Real.pi * ‖ξ‖)) h := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (2 * Real.pi * ‖ξ‖) * s) (2 * Real.pi * ‖ξ‖) h := by
        simpa using (hasDerivAt_id h).const_mul (2 * Real.pi * ‖ξ‖)
      have hfun : (fun s : ℝ ↦ -(2 * Real.pi * s * ‖ξ‖)) =
          fun s : ℝ ↦ -((2 * Real.pi * ‖ξ‖) * s) := by
        ext s
        ring
      rw [hfun]
      exact h1.neg
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(2 * Real.pi * s * ‖ξ‖)))
        (Real.exp (-(2 * Real.pi * h * ‖ξ‖)) * -(2 * Real.pi * ‖ξ‖)) h :=
      (Real.hasDerivAt_exp _).comp h hlin
    have hcomp := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt h hexp
    have hfun' : (⇑Complex.ofRealCLM ∘ fun s ↦ Real.exp (-(2 * Real.pi * s * ‖ξ‖))) =
        fun s : ℝ ↦ ((Real.exp (-(2 * Real.pi * s * ‖ξ‖))) : ℂ) := by
      ext s
      simp [Complex.ofRealCLM_apply]
    rw [hfun'] at hcomp
    convert hcomp using 1
    simp only [Complex.ofRealCLM_apply]
    push_cast
    ring
  have h_eq := (h_int_deriv.congr_of_eventuallyEq h_ev.symm).unique h_exp_deriv
  simpa [F', Real.fourier_eq] using h_eq

/-- Two-dimensional Fourier transform `𝓕 (∂_{x_i} p_h)(ξ) = 2π i ξ_i exp(-2π h ‖ξ‖)` for `h > 0`. -/
theorem fourier_poissonKernelDx {h : ℝ} (hh : 0 < h) (i : Fin 2) (ξ : Plane) :
    𝓕 (fun x : Plane ↦ (poissonKernelDx h i x : ℂ)) ξ =
      (2 * Real.pi * Complex.I * (ξ i : ℂ)) * ((Real.exp (-(2 * Real.pi * h * ‖ξ‖))) : ℂ) := by
  let f : Plane → ℂ := fun x ↦ (poissonKernel h x : ℂ)
  let L : Plane → Plane →L[ℝ] ℂ := fun x ↦
    Complex.ofRealCLM.comp
      (∑ j : Fin 2, poissonKernelDx h j x • (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) j : Plane →L[ℝ] ℝ))
  have hf_fderiv (x : Plane) : HasFDerivAt f (L x) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (hasFDerivAt_poissonKernel hh x)
  have hf_diff : Differentiable ℝ f := fun x ↦ (hf_fderiv x).differentiableAt
  have hfderiv_eq : fderiv ℝ f = L := funext fun x ↦ (hf_fderiv x).fderiv
  have hf_int : Integrable f volume := (integrable_poissonKernel hh).ofReal
  have hf'_int : Integrable (fderiv ℝ f) volume := by
    rw [hfderiv_eq]
    have hterm (j : Fin 2) : Integrable
        (fun x : Plane ↦ Complex.ofRealCLM.comp
          (poissonKernelDx h j x • (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) j : Plane →L[ℝ] ℝ)))
        volume := by
      let cCLM : Plane →L[ℝ] ℂ :=
        Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) j : Plane →L[ℝ] ℝ)
      have hrew : (fun x : Plane ↦ Complex.ofRealCLM.comp
          (poissonKernelDx h j x • (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) j : Plane →L[ℝ] ℝ))) =
          fun x : Plane ↦ poissonKernelDx h j x • cCLM := by
        ext x v
        simp [cCLM]
      rw [hrew]
      exact (integrable_poissonKernelDx hh j).smul_const cCLM
    have hsum : Integrable
        (fun x : Plane ↦
          Complex.ofRealCLM.comp
            (poissonKernelDx h 0 x • (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 : Plane →L[ℝ] ℝ)) +
          Complex.ofRealCLM.comp
            (poissonKernelDx h 1 x • (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1 : Plane →L[ℝ] ℝ)))
        volume :=
      (hterm 0).add (hterm 1)
    convert hsum using 1
    ext x v
    simp [L, Fin.sum_univ_two]
  let e : Plane := EuclideanSpace.single i (1 : ℝ)
  have he_apply : (fun x : Plane ↦ fderiv ℝ f x e) =
      fun x : Plane ↦ (poissonKernelDx h i x : ℂ) := by
    ext x
    rw [hfderiv_eq]
    simp only [L, e, ContinuousLinearMap.comp_apply, sum_apply,
      FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply, PiLp.single_apply,
      Complex.ofRealCLM_apply, smul_eq_mul]
    fin_cases i <;> simp
  have hinner : ⟪ξ, e⟫ = ξ i := by
    simp [e, PiLp.inner_apply, PiLp.single_apply]
  have hfd := TauCeti.fourier_fderiv_apply hf_int hf_diff hf'_int e ξ
  rw [he_apply, hinner, smul_eq_mul, fourier_poissonKernel_plane hh ξ] at hfd
  exact hfd

/-! ### 2. Riesz-transform reformulation `\label{eq:B3_via_fM}` -/

/-- The combined Riesz-transformed magnetization `f_M = R_1 M_1 + R_2 M_2 + M_3` in `L²(ℝ²)`. -/
@[expose] def rieszMagnetization (M₁ M₂ M₃ : Lp ℂ 2 (volume : Measure Plane)) :
    Lp ℂ 2 (volume : Measure Plane) :=
  TauCeti.rieszTransform ℂ (EuclideanSpace.single 0 1) M₁ +
    TauCeti.rieszTransform ℂ (EuclideanSpace.single 1 1) M₂ + M₃

theorem rieszMagnetization_def (M₁ M₂ M₃ : Lp ℂ 2 (volume : Measure Plane)) :
    rieszMagnetization M₁ M₂ M₃ =
      TauCeti.rieszTransform ℂ (EuclideanSpace.single 0 1) M₁ +
        TauCeti.rieszTransform ℂ (EuclideanSpace.single 1 1) M₂ + M₃ := rfl

private lemma integrable_poissonKernelDx_sub {h : ℝ} (hh : 0 < h) (i : Fin 2) (x : Plane) :
    Integrable (fun t : Plane ↦ poissonKernelDx h i (x - t)) volume :=
  (volume.measurePreserving_sub_left x).integrable_comp_emb
    (MeasurableEquiv.subLeft x).measurableEmbedding |>.mpr (integrable_poissonKernelDx hh i)

private lemma integrable_poissonKernelDh_sub {h : ℝ} (hh : 0 < h) (x : Plane) :
    Integrable (fun t : Plane ↦ poissonKernelDh h (x - t)) volume :=
  (volume.measurePreserving_sub_left x).integrable_comp_emb
    (MeasurableEquiv.subLeft x).measurableEmbedding |>.mpr (integrable_poissonKernelDh hh)

private lemma memLp_poissonKernelDh_sub_complex {h : ℝ} (hh : 0 < h) (x : Plane) :
    MemLp (fun t : Plane ↦ (poissonKernelDh h (x - t) : ℂ)) 2 volume :=
  (memLp_poissonKernelDh_sub hh x).ofReal

private lemma integrable_poissonKernelDh_sub_mul_Lp {h : ℝ} (hh : 0 < h) (x : Plane)
    (g : Lp ℂ 2 (volume : Measure Plane)) :
    Integrable (fun t : Plane ↦ (poissonKernelDh h (x - t) : ℂ) * g t) volume :=
  (memLp_poissonKernelDh_sub_complex hh x).integrable_mul (Lp.memLp g)

private lemma fourier_sub_left_ofReal {r : Plane → ℝ} (x ξ : Plane) :
    𝓕 (fun t : Plane ↦ (r (x - t) : ℂ)) ξ =
      (Real.fourierChar (-⟪x, ξ⟫) : ℂ) * 𝓕 (fun u : Plane ↦ (r u : ℂ)) (-ξ) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  rw [← integral_sub_left_eq_self
    (fun t : Plane ↦ Real.fourierChar (-⟪t, ξ⟫) • (r (x - t) : ℂ)) volume x]
  have hpt : (fun u : Plane ↦ Real.fourierChar (-⟪x - u, ξ⟫) • (r (x - (x - u)) : ℂ)) =
      fun u : Plane ↦
        (Real.fourierChar (-⟪x, ξ⟫) : ℂ) • (Real.fourierChar (-⟪u, -ξ⟫) • (r u : ℂ)) := by
    ext u
    have hsub : x - (x - u) = u := sub_sub_cancel x u
    have harg : -⟪x - u, ξ⟫ = -⟪x, ξ⟫ + -⟪u, -ξ⟫ := by
      rw [inner_sub_left, inner_neg_right]
      ring
    rw [hsub, harg, Real.fourierChar.map_add_eq_mul, mul_smul]
    simp only [Circle.smul_def, smul_eq_mul]
  rw [hpt, integral_smul, smul_eq_mul]

private lemma star_fourier_poissonKernelDh_sub {h : ℝ} (hh : 0 < h) (x ξ : Plane) :
    star (𝓕 (fun t : Plane ↦ (poissonKernelDh h (x - t) : ℂ)) ξ) =
      star (Real.fourierChar (-⟪x, ξ⟫) : ℂ) *
        ((-2 * Real.pi * ‖ξ‖ : ℂ) * ((Real.exp (-(2 * Real.pi * h * ‖ξ‖))) : ℂ)) := by
  rw [fourier_sub_left_ofReal, fourier_poissonKernelDh hh (-ξ), norm_neg, star_mul]
  have hreal : star ((-2 * Real.pi * ‖ξ‖ : ℂ) * ((Real.exp (-(2 * Real.pi * h * ‖ξ‖))) : ℂ)) =
      (-2 * Real.pi * ‖ξ‖ : ℂ) * ((Real.exp (-(2 * Real.pi * h * ‖ξ‖))) : ℂ) := by
    have h1 : ((-2 * Real.pi * ‖ξ‖ : ℂ) * ((Real.exp (-(2 * Real.pi * h * ‖ξ‖))) : ℂ)) =
        (((-2 * Real.pi * ‖ξ‖) * Real.exp (-(2 * Real.pi * h * ‖ξ‖)) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h1, Complex.star_def, Complex.conj_ofReal]
  rw [hreal, mul_comm]

private lemma star_fourier_poissonKernelDx_sub {h : ℝ} (hh : 0 < h) (i : Fin 2) (x ξ : Plane) :
    star (𝓕 (fun t : Plane ↦ (poissonKernelDx h i (x - t) : ℂ)) ξ) =
      star (Real.fourierChar (-⟪x, ξ⟫) : ℂ) *
        ((2 * Real.pi * Complex.I * (ξ i : ℂ)) * ((Real.exp (-(2 * Real.pi * h * ‖ξ‖))) : ℂ)) := by
  rw [fourier_sub_left_ofReal, fourier_poissonKernelDx hh i (-ξ), norm_neg, star_mul]
  have hcmplx :
      star ((2 * Real.pi * Complex.I * ((-ξ) i : ℂ)) *
          ((Real.exp (-(2 * Real.pi * h * ‖ξ‖))) : ℂ)) =
        (2 * Real.pi * Complex.I * (ξ i : ℂ)) * ((Real.exp (-(2 * Real.pi * h * ‖ξ‖))) : ℂ) := by
    simp only [PiLp.neg_apply, Complex.ofReal_neg, star_mul, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I, map_neg, map_ofNat]
    ring
  rw [hcmplx, mul_comm]

private lemma star_fourier_poissonKernelDx_eq_mul_rieszSymbol {h : ℝ} (hh : 0 < h) (i : Fin 2)
    (x ξ : Plane) :
    star (𝓕 (fun t : Plane ↦ (poissonKernelDx h i (x - t) : ℂ)) ξ) =
      star (𝓕 (fun t : Plane ↦ (poissonKernelDh h (x - t) : ℂ)) ξ) *
        TauCeti.rieszSymbol (EuclideanSpace.single i 1) ξ := by
  rw [star_fourier_poissonKernelDx_sub hh i x ξ, star_fourier_poissonKernelDh_sub hh x ξ,
    TauCeti.rieszSymbol_apply]
  have hinner : ⟪ξ, EuclideanSpace.single i (1 : ℝ)⟫ = ξ i := by
    simp [PiLp.inner_apply, PiLp.single_apply]
  rw [hinner]
  rcases eq_or_ne ‖ξ‖ 0 with h0 | hne
  · have hxi0 : ξ i = 0 := by
      have hξ0 : ξ = 0 := norm_eq_zero.mp h0
      simp [hξ0]
    simp [h0, hxi0]
  · have hnorm_ne : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
    push_cast
    field_simp [hnorm_ne]

private lemma integral_ofReal_mul_Lp_eq_fourier {r : Plane → ℝ} (hr₁ : Integrable r volume)
    (hr₂ : MemLp r 2 volume) (g : Lp ℂ 2 (volume : Measure Plane)) :
    ∫ t : Plane, (r t : ℂ) * g t =
      ∫ ξ : Plane, star (𝓕 (fun t : Plane ↦ (r t : ℂ)) ξ) *
        (𝓕 g : Lp ℂ 2 (volume : Measure Plane)) ξ := by
  have hr₂c : MemLp (fun t : Plane ↦ (r t : ℂ)) 2 volume := hr₂.ofReal
  have hinner : inner ℂ (hr₂c.toLp _) g = ∫ t : Plane, (r t : ℂ) * g t := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hr₂c.coeFn_toLp] with t ht
    rw [ht]
    simp [RCLike.inner_apply, mul_comm]
  rw [← hinner, ← MeasureTheory.Lp.inner_fourier_eq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hr₁.ofReal.coeFn_fourier_toLp hr₂c] with ξ hξ
  rw [hξ]
  simp [RCLike.inner_apply, mul_comm]

private lemma integral_poissonKernelDx_mul_eq_riesz {h : ℝ} (hh : 0 < h) (i : Fin 2)
    (x : Plane) {M : Plane → ℝ} (hM : MemLp M 2 volume) :
    ((∫ t : Plane, poissonKernelDx h i (x - t) * M t : ℝ) : ℂ) =
      ∫ t : Plane, (poissonKernelDh h (x - t) : ℂ) *
        (TauCeti.rieszTransform ℂ (EuclideanSpace.single i 1) (hM.ofReal.toLp _)) t := by
  have hMc : MemLp (fun t : Plane ↦ (M t : ℂ)) 2 volume := hM.ofReal
  let u : Lp ℂ 2 (volume : Measure Plane) := hMc.toLp _
  let v : Plane := EuclideanSpace.single i 1
  have hreal : ((∫ t : Plane, poissonKernelDx h i (x - t) * M t : ℝ) : ℂ) =
      ∫ t : Plane, (poissonKernelDx h i (x - t) : ℂ) * u t := by
    have h1 : ((∫ t : Plane, poissonKernelDx h i (x - t) * M t : ℝ) : ℂ) =
        ∫ t : Plane, (poissonKernelDx h i (x - t) : ℂ) * (M t : ℂ) := by
      rw [← Complex.ofRealCLM_apply,
        ← Complex.ofRealCLM.integral_comp_comm (integrable_poissonKernelDx_mul_of_memLp hh i hM x)]
      simp [Complex.ofRealCLM_apply]
    rw [h1]
    refine integral_congr_ae ?_
    filter_upwards [hMc.coeFn_toLp] with t ht
    rw [ht]
  have hriesz :
      ∫ t : Plane, (poissonKernelDh h (x - t) : ℂ) *
        (TauCeti.rieszTransform ℂ (EuclideanSpace.single i 1) (hM.ofReal.toLp _)) t =
      ∫ ξ : Plane, star (𝓕 (fun t : Plane ↦ (poissonKernelDh h (x - t) : ℂ)) ξ) *
        (𝓕 (TauCeti.rieszTransform ℂ v u) : Lp ℂ 2 volume) ξ :=
    integral_ofReal_mul_Lp_eq_fourier (integrable_poissonKernelDh_sub hh x)
      (memLp_poissonKernelDh_sub hh x) (TauCeti.rieszTransform ℂ v u)
  rw [hreal,
    integral_ofReal_mul_Lp_eq_fourier (integrable_poissonKernelDx_sub hh i x)
      (memLp_poissonKernelDx_sub hh i x) u,
    hriesz]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.coeFn_rieszSymbolLp v,
    Lp.coeFn_lpSMul (r := 2) (TauCeti.rieszSymbolLp v) (𝓕 u)] with ξ hsym hsmul
  have hfourier_r : (𝓕 (TauCeti.rieszTransform ℂ v u) : Lp ℂ 2 volume) ξ =
      TauCeti.rieszSymbol v ξ * (𝓕 u : Lp ℂ 2 volume) ξ := by
    rw [TauCeti.fourier_rieszTransform, hsmul, Pi.smul_apply', hsym, smul_eq_mul]
  rw [hfourier_r, star_fourier_poissonKernelDx_eq_mul_rieszSymbol hh i x ξ, mul_assoc]

/-- Riesz-transform convolution identity `\label{eq:B3_via_fM}`: for `h > 0` and
`M₁, M₂, M₃ ∈ L²(ℝ²)`, `B_3(x, h) = -(1 / 2) ∫ ∂_h p_h(x - t) f_M(t) dt` with
`f_M = R_1 M_1 + R_2 M_2 + M_3`. -/
theorem forwardB3Univ_eq_riesz {h : ℝ} (hh : 0 < h) {M₁ M₂ M₃ : Plane → ℝ}
    (hM₁ : MemLp M₁ 2 volume) (hM₂ : MemLp M₂ 2 volume) (hM₃ : MemLp M₃ 2 volume)
    (x : Plane) :
    (forwardB3Univ h M₁ M₂ M₃ x : ℂ) =
      -(1 / 2 : ℂ) * ∫ t : Plane, (poissonKernelDh h (x - t) : ℂ) *
        (rieszMagnetization (hM₁.ofReal.toLp _) (hM₂.ofReal.toLp _) (hM₃.ofReal.toLp _)) t := by
  have hMc₃ : MemLp (fun t : Plane ↦ (M₃ t : ℂ)) 2 volume := hM₃.ofReal
  let u₁ : Lp ℂ 2 (volume : Measure Plane) :=
    (hM₁.ofReal : MemLp (fun t : Plane ↦ (M₁ t : ℂ)) 2 volume).toLp _
  let u₂ : Lp ℂ 2 (volume : Measure Plane) :=
    (hM₂.ofReal : MemLp (fun t : Plane ↦ (M₂ t : ℂ)) 2 volume).toLp _
  let u₃ : Lp ℂ 2 (volume : Measure Plane) := hMc₃.toLp _
  let g₁ := TauCeti.rieszTransform ℂ (EuclideanSpace.single 0 1) u₁
  let g₂ := TauCeti.rieszTransform ℂ (EuclideanSpace.single 1 1) u₂
  have h₃ : ((∫ t : Plane, poissonKernelDh h (x - t) * M₃ t : ℝ) : ℂ) =
      ∫ t : Plane, (poissonKernelDh h (x - t) : ℂ) * u₃ t := by
    have h1 : ((∫ t : Plane, poissonKernelDh h (x - t) * M₃ t : ℝ) : ℂ) =
        ∫ t : Plane, (poissonKernelDh h (x - t) : ℂ) * (M₃ t : ℂ) := by
      rw [← Complex.ofRealCLM_apply,
        ← Complex.ofRealCLM.integral_comp_comm (integrable_poissonKernelDh_mul_of_memLp hh hM₃ x)]
      simp [Complex.ofRealCLM_apply]
    rw [h1]
    refine integral_congr_ae ?_
    filter_upwards [hMc₃.coeFn_toLp] with t ht
    rw [ht]
  have hsum_int :
      (∫ t : Plane, (poissonKernelDh h (x - t) : ℂ) * g₁ t) +
        (∫ t : Plane, (poissonKernelDh h (x - t) : ℂ) * g₂ t) +
        (∫ t : Plane, (poissonKernelDh h (x - t) : ℂ) * u₃ t) =
      ∫ t : Plane, (poissonKernelDh h (x - t) : ℂ) * (g₁ + g₂ + u₃) t := by
    have hint12 : (∫ t : Plane, (poissonKernelDh h (x - t) : ℂ) * g₁ t) +
        (∫ t : Plane, (poissonKernelDh h (x - t) : ℂ) * g₂ t) =
        ∫ t : Plane, (poissonKernelDh h (x - t) : ℂ) * (g₁ + g₂) t := by
      rw [← integral_add (integrable_poissonKernelDh_sub_mul_Lp hh x g₁)
        (integrable_poissonKernelDh_sub_mul_Lp hh x g₂)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add g₁ g₂] with t ht
      rw [ht, Pi.add_apply, mul_add]
    rw [hint12, ← integral_add (integrable_poissonKernelDh_sub_mul_Lp hh x (g₁ + g₂))
      (integrable_poissonKernelDh_sub_mul_Lp hh x u₃)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (g₁ + g₂) u₃] with t ht
    rw [ht, Pi.add_apply, mul_add]
  rw [forwardB3Univ_eq]
  push_cast
  rw [integral_poissonKernelDx_mul_eq_riesz hh 0 x hM₁,
    integral_poissonKernelDx_mul_eq_riesz hh 1 x hM₂, h₃, rieszMagnetization_def]
  calc -(1 / 2 : ℂ) * (∫ t, (poissonKernelDh h (x - t) : ℂ) * g₁ t) -
        (1 / 2 : ℂ) * (∫ t, (poissonKernelDh h (x - t) : ℂ) * g₂ t) -
        (1 / 2 : ℂ) * (∫ t, (poissonKernelDh h (x - t) : ℂ) * u₃ t)
    _ = -(1 / 2 : ℂ) * ((∫ t, (poissonKernelDh h (x - t) : ℂ) * g₁ t) +
          (∫ t, (poissonKernelDh h (x - t) : ℂ) * g₂ t) +
          (∫ t, (poissonKernelDh h (x - t) : ℂ) * u₃ t)) := by ring
    _ = -(1 / 2 : ℂ) * ∫ t, (poissonKernelDh h (x - t) : ℂ) * (g₁ + g₂ + u₃) t := by
          rw [hsum_int]

/-! ### 3. Positivity and injectivity of `f ↦ -(1 / 2) * (∂_h p_h ⋆ f)` on `L²(ℝ²)` -/

private def poissonMultiplierReal (h : ℝ) (ξ : Plane) : ℝ :=
  Real.pi * ‖ξ‖ * Real.exp (-(2 * Real.pi * h * ‖ξ‖))

private lemma poissonMultiplierReal_nonneg (h : ℝ) (ξ : Plane) :
    0 ≤ poissonMultiplierReal h ξ := by
  unfold poissonMultiplierReal
  positivity [Real.pi_pos]

private lemma poissonMultiplierReal_pos (h : ℝ) {ξ : Plane} (hξ : ξ ≠ 0) :
    0 < poissonMultiplierReal h ξ := by
  unfold poissonMultiplierReal
  have hnorm : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  positivity [Real.pi_pos]

private lemma poissonMultiplierReal_le_exp {h : ℝ} (hh : 0 < h) (ξ : Plane) :
    poissonMultiplierReal h ξ ≤ h⁻¹ * Real.exp (-(Real.pi * h * ‖ξ‖)) := by
  set u : ℝ := Real.pi * h * ‖ξ‖
  have hu : 0 ≤ u := by positivity [Real.pi_pos]
  have hlin : u ≤ Real.exp u := le_trans (by linarith) (Real.add_one_le_exp u)
  have hexp_split : Real.exp (-(2 * Real.pi * h * ‖ξ‖)) =
      Real.exp (-u) * Real.exp (-u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hcancel : u * Real.exp (-u) ≤ 1 := by
    rw [Real.exp_neg]
    calc u * (Real.exp u)⁻¹
      _ ≤ Real.exp u * (Real.exp u)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (Real.exp_pos u).ne'
  calc poissonMultiplierReal h ξ
    _ = h⁻¹ * ((u * Real.exp (-u)) * Real.exp (-u)) := by
        unfold poissonMultiplierReal
        rw [hexp_split]
        simp only [u]
        field_simp [hh.ne']
    _ ≤ h⁻¹ * (1 * Real.exp (-u)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcancel (Real.exp_pos _).le)
          (by positivity)
    _ = h⁻¹ * Real.exp (-u) := by ring

private lemma poissonMultiplierReal_le_inv {h : ℝ} (hh : 0 < h) (ξ : Plane) :
    poissonMultiplierReal h ξ ≤ h⁻¹ := by
  have h1 := poissonMultiplierReal_le_exp hh ξ
  have hnonneg : 0 ≤ Real.pi * h * ‖ξ‖ := by positivity [Real.pi_pos]
  have hexp : Real.exp (-(Real.pi * h * ‖ξ‖)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  calc poissonMultiplierReal h ξ
    _ ≤ h⁻¹ * Real.exp (-(Real.pi * h * ‖ξ‖)) := h1
    _ ≤ h⁻¹ * 1 := by gcongr
    _ = h⁻¹ := mul_one _

private lemma memLp_poissonMultiplierComplex {h : ℝ} (hh : 0 < h) :
    MemLp (fun ξ : Plane ↦ (poissonMultiplierReal h ξ : ℂ)) ∞ volume := by
  refine memLp_top_of_bound
    (Complex.continuous_ofReal.comp
      ((continuous_const.mul continuous_norm).mul
        (Real.continuous_exp.comp
          (continuous_const.mul continuous_norm).neg))).aestronglyMeasurable
    h⁻¹ (.of_forall fun ξ ↦ ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (poissonMultiplierReal_nonneg h ξ)]
  exact poissonMultiplierReal_le_inv hh ξ

private def poissonConvOp {h : ℝ} (hh : 0 < h) :
    Lp ℂ 2 (volume : Measure Plane) →L[ℂ] Lp ℂ 2 (volume : Measure Plane) :=
  Lp.fourierMultiplierCLM ℂ ((memLp_poissonMultiplierComplex hh).toLp _)

private lemma poissonConvOp_ae_eq {h : ℝ} (hh : 0 < h) (f : Lp ℂ 2 (volume : Measure Plane)) :
    (poissonConvOp hh f : Plane → ℂ) =ᵐ[volume]
      fun x : Plane ↦ -(1 / 2 : ℂ) * ∫ t : Plane, (poissonKernelDh h (x - t) : ℂ) * f t := by
  let Tf_pt : Plane → ℂ :=
    fun x : Plane ↦ -(1 / 2 : ℂ) * ∫ t : Plane, (poissonKernelDh h (x - t) : ℂ) * f t
  have hpt_formula (x : Plane) :
      Tf_pt x = ∫ ξ : Plane, star (Real.fourierChar (-⟪x, ξ⟫) : ℂ) *
        ((poissonMultiplierReal h ξ : ℂ) * (𝓕 f : Lp ℂ 2 (volume : Measure Plane)) ξ) := by
    simp only [Tf_pt]
    rw [integral_ofReal_mul_Lp_eq_fourier (integrable_poissonKernelDh_sub hh x)
      (memLp_poissonKernelDh_sub hh x) f, ← integral_const_mul]
    congr 1 with ξ
    rw [star_fourier_poissonKernelDh_sub hh x ξ]
    simp only [poissonMultiplierReal]
    push_cast
    ring
  have hmeas_pt : AEStronglyMeasurable Tf_pt volume := by
    have hrew : Tf_pt = fun x : Plane ↦ ∫ ξ : Plane, star (Real.fourierChar (-⟪x, ξ⟫) : ℂ) *
        ((poissonMultiplierReal h ξ : ℂ) * (𝓕 f : Lp ℂ 2 (volume : Measure Plane)) ξ) :=
      funext hpt_formula
    rw [hrew]
    have hcont : Continuous fun p : Plane × Plane ↦ star (Real.fourierChar (-⟪p.1, p.2⟫) : ℂ) :=
      (continuous_star.comp (continuous_subtype_val.comp Real.continuous_fourierChar)).comp
        (continuous_fst.inner continuous_snd).neg
    have hmeas_prod : AEStronglyMeasurable (fun p : Plane × Plane ↦
        star (Real.fourierChar (-⟪p.1, p.2⟫) : ℂ) *
          ((poissonMultiplierReal h p.2 : ℂ) * (𝓕 f : Lp ℂ 2 (volume : Measure Plane)) p.2))
        (volume.prod volume) :=
      hcont.aestronglyMeasurable.mul
        (((memLp_poissonMultiplierComplex hh).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable (𝓕 f))).comp_snd)
    exact hmeas_prod.integral_prod_right'
  have hm_int : Integrable
      (fun ξ : Plane ↦ (poissonMultiplierReal h ξ : ℂ) *
        (𝓕 f : Lp ℂ 2 (volume : Measure Plane)) ξ) volume := by
    have hmem2 : MemLp (fun ξ : Plane ↦ (poissonMultiplierReal h ξ : ℂ)) 2 volume := by
      have hexp2 : MemLp (fun ξ : Plane ↦ Real.exp (-(Real.pi * h * ‖ξ‖))) 2 volume := by
        rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
        have hsq : (fun ξ : Plane ↦ ‖Real.exp (-(Real.pi * h * ‖ξ‖))‖ ^ 2) =
            fun ξ : Plane ↦ Real.exp (-(2 * Real.pi * h * ‖ξ‖)) := by
          ext ξ
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, sq, ← Real.exp_add]
          congr 1
          ring
        rw [hsq]
        exact MeasureTheory.integrable_exp_neg_mul_norm (by positivity [Real.pi_pos])
      refine (hexp2.const_mul h⁻¹).of_le_mul (c := 1)
        ((memLp_poissonMultiplierComplex hh).aestronglyMeasurable) (.of_forall fun ξ ↦ ?_)
      rw [Complex.norm_real, Real.norm_of_nonneg (poissonMultiplierReal_nonneg h ξ), one_mul,
        Real.norm_of_nonneg (by positivity)]
      exact poissonMultiplierReal_le_exp hh ξ
    exact hmem2.integrable_mul (Lp.memLp (𝓕 f))
  refine MeasureTheory.ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (hf_int_finite := fun s _ hstop ↦ ?_)
    (hg_int_finite := fun s hs hstop ↦ ?_)
    (fun s hs hstop ↦ ?_)
  · have hfin : IsFiniteMeasure (volume.restrict s) := ⟨by simp [hstop]⟩
    exact ((Lp.memLp (poissonConvOp hh f)).restrict s).integrable one_le_two
  · have hprod : Integrable (fun p : Plane × Plane ↦
        (s.indicator (fun _ ↦ (1 : ℝ)) p.1) *
          ‖(poissonMultiplierReal h p.2 : ℂ) * (𝓕 f : Lp ℂ 2 volume) p.2‖)
        (volume.prod volume) :=
      ((integrableOn_const (C := (1 : ℝ)) hstop.ne).integrable_indicator hs).mul_prod hm_int.norm
    rw [← integrable_indicator_iff hs]
    refine hprod.integral_prod_left.mono'
      (hmeas_pt.indicator hs) (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ s
    · change ‖s.indicator Tf_pt x‖ ≤ _
      rw [Set.indicator_of_mem hx, hpt_formula x]
      calc ‖∫ ξ, star (Real.fourierChar (-⟪x, ξ⟫) : ℂ) *
            ((poissonMultiplierReal h ξ : ℂ) * (𝓕 f : Lp ℂ 2 volume) ξ)‖
        _ ≤ ∫ ξ, ‖star (Real.fourierChar (-⟪x, ξ⟫) : ℂ) *
              ((poissonMultiplierReal h ξ : ℂ) * (𝓕 f : Lp ℂ 2 volume) ξ)‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ y, s.indicator (fun _ ↦ (1 : ℝ)) x *
              ‖(poissonMultiplierReal h y : ℂ) * (𝓕 f : Lp ℂ 2 volume) y‖ := by
            simp only [Set.indicator_of_mem hx, one_mul]
            congr 1 with ξ
            rw [norm_mul, norm_star, Circle.norm_coe, one_mul]
    · simp [Set.indicator_of_notMem hx]
  · let φ : Plane → ℂ := s.indicator (fun _ ↦ (1 : ℂ))
    have hφ₁ : Integrable φ volume :=
      (integrableOn_const (C := (1 : ℂ)) hstop.ne).integrable_indicator hs
    have hφ₂ : MemLp φ 2 volume :=
      memLp_indicator_const 2 hs.nullMeasurableSet (1 : ℂ) (Or.inr hstop.ne)
    have hleft : ∫ x in s, (poissonConvOp hh f : Plane → ℂ) x =
        inner ℂ (hφ₂.toLp φ) (poissonConvOp hh f) := by
      rw [L2.inner_def, ← integral_indicator hs]
      refine integral_congr_ae ?_
      filter_upwards [hφ₂.coeFn_toLp] with x hx
      rw [hx]
      by_cases hx' : x ∈ s
      · simp [φ, hx', RCLike.inner_apply]
      · simp [φ, hx', RCLike.inner_apply]
    have hright : ∫ x in s, Tf_pt x =
        ∫ ξ : Plane, (poissonMultiplierReal h ξ : ℂ) *
          inner ℂ ((𝓕 (hφ₂.toLp φ) : Lp ℂ 2 volume) ξ) ((𝓕 f : Lp ℂ 2 volume) ξ) := by
      rw [← integral_indicator hs]
      have hrew_x : (∫ x : Plane, s.indicator Tf_pt x) =
          ∫ x : Plane, ∫ ξ : Plane, (star (φ x) * star (Real.fourierChar (-⟪x, ξ⟫) : ℂ)) *
            ((poissonMultiplierReal h ξ : ℂ) * (𝓕 f : Lp ℂ 2 volume) ξ) := by
        congr 1 with x
        by_cases hx : x ∈ s
        · simp only [Set.indicator_of_mem hx, φ, star_one, one_mul, hpt_formula x]
        · simp [Set.indicator_of_notMem hx, φ]
      rw [hrew_x]
      have hprod_c : Integrable (fun p : Plane × Plane ↦
          (star (φ p.1) * star (Real.fourierChar (-⟪p.1, p.2⟫) : ℂ)) *
            ((poissonMultiplierReal h p.2 : ℂ) * (𝓕 f : Lp ℂ 2 volume) p.2))
          (volume.prod volume) := by
        have hcont : Continuous fun p : Plane × Plane ↦ star (Real.fourierChar (-⟪p.1, p.2⟫) : ℂ) :=
          (continuous_star.comp (continuous_subtype_val.comp Real.continuous_fourierChar)).comp
            (continuous_fst.inner continuous_snd).neg
        have hmeas_all : AEStronglyMeasurable (fun p : Plane × Plane ↦
            (star (φ p.1) * star (Real.fourierChar (-⟪p.1, p.2⟫) : ℂ)) *
              ((poissonMultiplierReal h p.2 : ℂ) * (𝓕 f : Lp ℂ 2 volume) p.2))
            (volume.prod volume) :=
          ((hφ₁.aestronglyMeasurable.star.comp_fst).mul hcont.aestronglyMeasurable).mul
            (hm_int.aestronglyMeasurable.comp_snd)
        refine (hφ₁.norm.mul_prod hm_int.norm).mono' hmeas_all (.of_forall fun p ↦ ?_)
        rw [norm_mul, norm_mul, norm_star, norm_star, Circle.norm_coe, mul_one]
      rw [MeasureTheory.integral_integral_swap hprod_c]
      have hinner_ξ : (∫ ξ : Plane, ∫ x : Plane,
          (star (φ x) * star (Real.fourierChar (-⟪x, ξ⟫) : ℂ)) *
            ((poissonMultiplierReal h ξ : ℂ) * (𝓕 f : Lp ℂ 2 volume) ξ)) =
          ∫ ξ : Plane, (poissonMultiplierReal h ξ : ℂ) *
            (star (𝓕 φ ξ) * (𝓕 f : Lp ℂ 2 volume) ξ) := by
        congr 1 with ξ
        have hpull : (∫ x : Plane, (star (φ x) * star (Real.fourierChar (-⟪x, ξ⟫) : ℂ)) *
            ((poissonMultiplierReal h ξ : ℂ) * (𝓕 f : Lp ℂ 2 volume) ξ)) =
            (∫ x : Plane, star (Real.fourierChar (-⟪x, ξ⟫) • φ x)) *
              ((poissonMultiplierReal h ξ : ℂ) * (𝓕 f : Lp ℂ 2 volume) ξ) := by
          rw [← integral_mul_const]
          congr 1 with x
          simp [Circle.smul_def, mul_comm]
        rw [hpull]
        have hconj : (∫ x : Plane, star (Real.fourierChar (-⟪x, ξ⟫) • φ x)) =
            star (𝓕 φ ξ) := by
          simpa [RCLike.star_def, Real.fourier_eq] using
            (integral_conj (f := fun x ↦ Real.fourierChar (-⟪x, ξ⟫) • φ x) (μ := volume))
        rw [hconj]
        ring
      rw [hinner_ξ]
      refine integral_congr_ae ?_
      filter_upwards [hφ₁.coeFn_fourier_toLp hφ₂] with ξ hξ
      rw [hξ, RCLike.inner_apply, RCLike.star_def]
      ring
    rw [hleft, hright, poissonConvOp, Lp.inner_fourierMultiplierCLM_apply]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_poissonMultiplierComplex hh).coeFn_toLp] with ξ hξ
    rw [hξ]

private lemma memLp_poissonMultiplier_mul_fourier {h : ℝ} (hh : 0 < h)
    (f : Lp ℂ 2 (volume : Measure Plane)) :
    MemLp (fun ξ : Plane ↦
      (poissonMultiplierReal h ξ : ℂ) * (𝓕 f : Lp ℂ 2 volume) ξ) 2 volume := by
  refine (Lp.memLp (𝓕 f)).of_le_mul (c := h⁻¹)
    ((memLp_poissonMultiplierComplex hh).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable (𝓕 f)))
    (.of_forall fun ξ ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (poissonMultiplierReal_nonneg h ξ)]
  exact mul_le_mul_of_nonneg_right (poissonMultiplierReal_le_inv hh ξ) (norm_nonneg _)

/-- Inner product identity for `f ↦ -(1 / 2) * (∂_h p_h ⋆ f)` on `L²(ℝ²)`. -/
theorem inner_neg_half_poissonKernelDh_conv_eq {h : ℝ} (hh : 0 < h)
    (f g : Lp ℂ 2 (volume : Measure Plane)) :
    ∫ x : Plane, star (g x) * (-(1 / 2 : ℂ) * ∫ t, (poissonKernelDh h (x - t) : ℂ) * f t) =
      ∫ ξ : Plane, ((Real.pi * ‖ξ‖ * Real.exp (-(2 * Real.pi * h * ‖ξ‖)) : ℝ) : ℂ) *
        inner ℂ ((𝓕 g : Lp ℂ 2 volume) ξ) ((𝓕 f : Lp ℂ 2 volume) ξ) := by
  have h1 : ∫ x : Plane, star (g x) *
      (-(1 / 2 : ℂ) * ∫ t, (poissonKernelDh h (x - t) : ℂ) * f t) =
      inner ℂ g (poissonConvOp hh f) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [poissonConvOp_ae_eq hh f] with x hx
    rw [hx, RCLike.inner_apply, Complex.star_def, mul_comm]
  rw [h1, poissonConvOp, Lp.inner_fourierMultiplierCLM_apply]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_poissonMultiplierComplex hh).coeFn_toLp] with ξ hξ
  rw [hξ, poissonMultiplierReal]

/-- Positivity on `L²(ℝ²)` of the convolution operator `f ↦ -(1 / 2) * (∂_h p_h ⋆ f)`. -/
theorem inner_neg_half_poissonKernelDh_conv_nonneg {h : ℝ} (hh : 0 < h)
    (f : Lp ℂ 2 (volume : Measure Plane)) :
    0 ≤ (∫ x : Plane,
      star (f x) * (-(1 / 2 : ℂ) * ∫ t, (poissonKernelDh h (x - t) : ℂ) * f t)).re := by
  rw [inner_neg_half_poissonKernelDh_conv_eq hh f f]
  have hint : Integrable (fun ξ : Plane ↦
      ((Real.pi * ‖ξ‖ * Real.exp (-(2 * Real.pi * h * ‖ξ‖)) : ℝ) : ℂ) *
        inner ℂ ((𝓕 f : Lp ℂ 2 volume) ξ) ((𝓕 f : Lp ℂ 2 volume) ξ)) volume := by
    have hmul := (Lp.memLp (𝓕 f)).star.integrable_mul (memLp_poissonMultiplier_mul_fourier hh f)
    refine hmul.congr (.of_forall fun ξ ↦ ?_)
    simp only [Pi.mul_apply, Pi.star_apply, RCLike.inner_apply, Complex.star_def,
      poissonMultiplierReal]
    ring
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
  refine integral_nonneg fun ξ ↦ ?_
  simp only [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap]
  norm_cast
  exact mul_nonneg (poissonMultiplierReal_nonneg h ξ) (sq_nonneg _)

/-- Injectivity on `L²(ℝ²)` of `f ↦ -(1 / 2) * (∂_h p_h ⋆ f)` for `h > 0`. -/
theorem eq_zero_of_neg_half_poissonKernelDh_conv_ae_eq_zero {h : ℝ} (hh : 0 < h)
    {f : Lp ℂ 2 (volume : Measure Plane)}
    (hconv : ∀ᵐ x : Plane, -(1 / 2 : ℂ) * ∫ t, (poissonKernelDh h (x - t) : ℂ) * f t = 0) :
    f = 0 := by
  have hop_zero : poissonConvOp hh f = 0 := by
    apply Lp.ext
    filter_upwards [poissonConvOp_ae_eq hh f, hconv,
      Lp.coeFn_zero ℂ 2 (volume : Measure Plane)] with x h1 h2 h3
    rw [h1, h2, h3, Pi.zero_apply]
  have hinner0 : inner ℂ f (poissonConvOp hh f) = 0 := by
    rw [hop_zero, inner_zero_right]
  rw [poissonConvOp, Lp.inner_fourierMultiplierCLM_apply] at hinner0
  have hmem : MemLp (fun ξ : Plane ↦ (poissonMultiplierReal h ξ : ℂ)) ∞ volume :=
    memLp_poissonMultiplierComplex hh
  have hint : Integrable (fun ξ : Plane ↦
      (poissonMultiplierReal h ξ : ℂ) *
        inner ℂ ((𝓕 f : Lp ℂ 2 volume) ξ) ((𝓕 f : Lp ℂ 2 volume) ξ)) volume := by
    have hmul := (Lp.memLp (𝓕 f)).star.integrable_mul (memLp_poissonMultiplier_mul_fourier hh f)
    refine hmul.congr (.of_forall fun ξ ↦ ?_)
    simp only [Pi.mul_apply, Pi.star_apply, RCLike.inner_apply, Complex.star_def]
    ring
  have hint_lp : Integrable (fun ξ : Plane ↦
      (hmem.toLp _ : Lp ℂ ∞ volume) ξ *
        inner ℂ ((𝓕 f : Lp ℂ 2 volume) ξ) ((𝓕 f : Lp ℂ 2 volume) ξ)) volume := by
    refine hint.congr ?_
    filter_upwards [hmem.coeFn_toLp] with ξ hξ
    rw [hξ]
  have hint_re : Integrable (fun ξ : Plane ↦
      poissonMultiplierReal h ξ * ‖(𝓕 f : Lp ℂ 2 volume) ξ‖ ^ 2) volume := by
    have h2 := Complex.reCLM.integrable_comp hint
    refine h2.congr (.of_forall fun ξ ↦ ?_)
    simp only [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap]
    norm_cast
  have hre0 : ∫ ξ : Plane, poissonMultiplierReal h ξ * ‖(𝓕 f : Lp ℂ 2 volume) ξ‖ ^ 2 = 0 := by
    have hrew : (∫ ξ : Plane, poissonMultiplierReal h ξ * ‖(𝓕 f : Lp ℂ 2 volume) ξ‖ ^ 2) =
        (∫ ξ : Plane, (hmem.toLp _ : Lp ℂ ∞ volume) ξ *
          inner ℂ ((𝓕 f : Lp ℂ 2 volume) ξ) ((𝓕 f : Lp ℂ 2 volume) ξ)).re := by
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_lp]
      refine integral_congr_ae ?_
      filter_upwards [hmem.coeFn_toLp] with ξ hξ
      rw [hξ]
      simp only [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap]
      norm_cast
    rw [hrew, hinner0, Complex.zero_re]
  have hae0 : ∀ᵐ ξ : Plane,
      poissonMultiplierReal h ξ * ‖(𝓕 f : Lp ℂ 2 volume) ξ‖ ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (.of_forall fun ξ ↦ mul_nonneg (poissonMultiplierReal_nonneg h ξ) (sq_nonneg _))
      hint_re).mp hre0
  have hne0 : ∀ᵐ ξ : Plane, ξ ≠ 0 := by
    rw [ae_iff]
    simp
  have hfourier0 : 𝓕 f = 0 := by
    apply Lp.ext
    filter_upwards [hae0, hne0, Lp.coeFn_zero ℂ 2 (volume : Measure Plane)] with ξ h1 h2 h3
    rw [h3, Pi.zero_apply]
    rcases mul_eq_zero.mp h1 with hm0 | hn0
    · exact absurd hm0 (poissonMultiplierReal_pos h h2).ne'
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn0)
  rw [← norm_eq_zero, ← MeasureTheory.Lp.norm_fourier_eq f, hfourier0, norm_zero]

/-! ### 4. Proposition 1: uniqueness of `f_M` and global field extrapolation -/

/-- Proposition 1 (`\label{prop:ext_uniq}`): if `M₁, M₂, M₃` and `M₁', M₂', M₃'` lie in `L²(ℝ²)`
and their forward vertical magnetic fields `forwardB3Univ h` agree on a nonempty open set
`Q ⊆ ℝ²`, then their Riesz-transformed magnetizations `f_M` coincide in `L²(ℝ²)` and their
extrapolated fields agree everywhere on `ℝ²`. -/
theorem proposition_1_ext_uniq {h : ℝ} (hh : 0 < h) {Q : Set Plane} (hQ : IsOpen Q)
    (hQne : Q.Nonempty) {M₁ M₂ M₃ M₁' M₂' M₃' : Plane → ℝ}
    (hM₁ : MemLp M₁ 2 volume) (hM₂ : MemLp M₂ 2 volume) (hM₃ : MemLp M₃ 2 volume)
    (hM₁' : MemLp M₁' 2 volume) (hM₂' : MemLp M₂' 2 volume) (hM₃' : MemLp M₃' 2 volume)
    (heq : Set.EqOn (forwardB3Univ h M₁ M₂ M₃) (forwardB3Univ h M₁' M₂' M₃') Q) :
    rieszMagnetization (hM₁'.ofReal.toLp _) (hM₂'.ofReal.toLp _) (hM₃'.ofReal.toLp _) =
        rieszMagnetization (hM₁.ofReal.toLp _) (hM₂.ofReal.toLp _) (hM₃.ofReal.toLp _) ∧
      ∀ x : Plane, forwardB3Univ h M₁' M₂' M₃' x = forwardB3Univ h M₁ M₂ M₃ x := by
  have huniv : ∀ x : Plane, forwardB3Univ h M₁' M₂' M₃' x = forwardB3Univ h M₁ M₂ M₃ x :=
    fun x ↦
      (eqOn_univ_of_forwardB3Univ_eqOn hh hQ hQne hM₁ hM₂ hM₃ hM₁' hM₂' hM₃' heq x).symm
  let fM := rieszMagnetization (hM₁.ofReal.toLp _) (hM₂.ofReal.toLp _) (hM₃.ofReal.toLp _)
  let fM' := rieszMagnetization (hM₁'.ofReal.toLp _) (hM₂'.ofReal.toLp _) (hM₃'.ofReal.toLp _)
  have hconv_zero : ∀ x : Plane,
      -(1 / 2 : ℂ) * ∫ t : Plane, (poissonKernelDh h (x - t) : ℂ) * (fM' - fM) t = 0 := by
    intro x
    have hd1 : (forwardB3Univ h M₁' M₂' M₃' x : ℂ) - (forwardB3Univ h M₁ M₂ M₃ x : ℂ) = 0 := by
      rw [huniv x, sub_self]
    rw [forwardB3Univ_eq_riesz hh hM₁' hM₂' hM₃' x,
      forwardB3Univ_eq_riesz hh hM₁ hM₂ hM₃ x] at hd1
    have hsub : (∫ t : Plane, (poissonKernelDh h (x - t) : ℂ) * fM' t) -
        (∫ t : Plane, (poissonKernelDh h (x - t) : ℂ) * fM t) =
        ∫ t : Plane, (poissonKernelDh h (x - t) : ℂ) * (fM' - fM) t := by
      rw [← integral_sub (integrable_poissonKernelDh_sub_mul_Lp hh x fM')
        (integrable_poissonKernelDh_sub_mul_Lp hh x fM)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub fM' fM] with t ht
      rw [ht, Pi.sub_apply, mul_sub]
    calc -(1 / 2 : ℂ) * ∫ t : Plane, (poissonKernelDh h (x - t) : ℂ) * (fM' - fM) t
      _ = -(1 / 2 : ℂ) * ((∫ t : Plane, (poissonKernelDh h (x - t) : ℂ) * fM' t) -
            (∫ t : Plane, (poissonKernelDh h (x - t) : ℂ) * fM t)) := by rw [hsub]
      _ = (-(1 / 2 : ℂ) * ∫ t : Plane, (poissonKernelDh h (x - t) : ℂ) * fM' t) -
            (-(1 / 2 : ℂ) * ∫ t : Plane, (poissonKernelDh h (x - t) : ℂ) * fM t) := by ring
      _ = 0 := hd1
  have hfdiff : fM' - fM = 0 :=
    eq_zero_of_neg_half_poissonKernelDh_conv_ae_eq_zero hh (.of_forall hconv_zero)
  exact ⟨sub_eq_zero.mp hfdiff, huniv⟩

/-- Corollary of Proposition 1 (`\label{prop:ext_uniq}`) when `M₁, M₂, M₃` and `M₁', M₂', M₃'`
are supported inside the measurement region `Q`: equality of `forwardB3 h Q` on `Q` implies
equality of `f_M` in `L²(ℝ²)` and global equality of `forwardB3 h Q` on `ℝ²`. -/
theorem proposition_1_ext_uniq_of_support {h : ℝ} (hh : 0 < h) {Q : Set Plane} (hQ : IsOpen Q)
    (hQne : Q.Nonempty) {M₁ M₂ M₃ M₁' M₂' M₃' : Plane → ℝ}
    (hM₁ : MemLp M₁ 2 volume) (hM₂ : MemLp M₂ 2 volume) (hM₃ : MemLp M₃ 2 volume)
    (hM₁' : MemLp M₁' 2 volume) (hM₂' : MemLp M₂' 2 volume) (hM₃' : MemLp M₃' 2 volume)
    (hs₁ : Function.support M₁ ⊆ Q) (hs₂ : Function.support M₂ ⊆ Q) (hs₃ : Function.support M₃ ⊆ Q)
    (hs₁' : Function.support M₁' ⊆ Q) (hs₂' : Function.support M₂' ⊆ Q)
    (hs₃' : Function.support M₃' ⊆ Q)
    (heq : Set.EqOn (forwardB3 h Q M₁ M₂ M₃) (forwardB3 h Q M₁' M₂' M₃') Q) :
    rieszMagnetization (hM₁'.ofReal.toLp _) (hM₂'.ofReal.toLp _) (hM₃'.ofReal.toLp _) =
        rieszMagnetization (hM₁.ofReal.toLp _) (hM₂.ofReal.toLp _) (hM₃.ofReal.toLp _) ∧
      ∀ x : Plane, forwardB3 h Q M₁' M₂' M₃' x = forwardB3 h Q M₁ M₂ M₃ x := by
  have heq' : Set.EqOn (forwardB3Univ h M₁ M₂ M₃) (forwardB3Univ h M₁' M₂' M₃') Q := by
    intro x hx
    rw [← forwardB3_eq_forwardB3Univ hs₁ hs₂ hs₃ x,
      ← forwardB3_eq_forwardB3Univ hs₁' hs₂' hs₃' x]
    exact heq hx
  obtain ⟨hf, huniv⟩ := proposition_1_ext_uniq hh hQ hQne hM₁ hM₂ hM₃ hM₁' hM₂' hM₃' heq'
  refine ⟨hf, fun x ↦ ?_⟩
  rw [forwardB3_eq_forwardB3Univ hs₁' hs₂' hs₃' x, forwardB3_eq_forwardB3Univ hs₁ hs₂ hs₃ x]
  exact huniv x

end Papers.arxiv_2411_09331
