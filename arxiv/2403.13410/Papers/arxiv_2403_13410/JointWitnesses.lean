module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duc Trong Dang, Van Ha Hoang, Phuc Hung
   Thai, "Nonparametric density estimation for stationary processes under multiplicative
   measurement errors", arXiv:2403.13410, https://arxiv.org/abs/2403.13410. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.TimeSeries.MixingMoments
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2403_13410.AsymptoticNormality
public import Papers.arxiv_2403_13410.AsymptoticNormalityCorollaries
public import Papers.arxiv_2403_13410.Bias
public import Papers.arxiv_2403_13410.Defs
public import Papers.arxiv_2403_13410.Examples
public import Papers.arxiv_2403_13410.MinimaxLowerBound
public import Papers.arxiv_2403_13410.MinimaxUpper
public import Papers.arxiv_2403_13410.Variance
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Analysis.Convolution.CutoffMollifier.SmoothCutoff
import PaperLib.Probability.Ergodic.StationaryProcess
import PaperLib.Statistics.TimeSeries.MixingCovariance
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Papers.arxiv_2403_13410.AlmostSure
import Papers.arxiv_2403_13410.ConvolutionAndMixing
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Joint Non-Degenerate Non-Vacuity Witnesses for Multiplicative Deconvolution

This module constructs an explicit compactly supported smooth kernel $K \in C^\infty_c([-1, 1])$
of order $m = 2$, evaluates the exact multiplicative convolution $(f_X * g)(y) = e^{-y}$ for
the Cox–Ingersoll–Ross invariant density $f_X = \mathrm{Gamma}(2, 1)$ and uniform error density
$g = \mathrm{Uniform}(0, 1)$, and proves joint non-vacuity witness theorems simultaneously
inhabiting all standing and local hypotheses of Theorems 3.1, 3.2, 3.3, 4.1, Corollary 4.1,
Theorem 4.2, and Theorem 4.3 in `arXiv:2403.13410`.

## Main declarations

- `Papers.«arxiv-2403.13410».witnessKernel`: smooth compactly supported order-$2$ deconvolution
  kernel on $[-1, 1]$.
- `Papers.«arxiv-2403.13410».witnessKernel_assumptionA` and
  `Papers.«arxiv-2403.13410».witnessKernel_fourier_deriv_L2`: verification of `AssumptionA`
  ($m = 2, \kappa = 1$) and weighted $L^2$ Fourier-derivative integrability for `witnessKernel`.
- `Papers.«arxiv-2403.13410».multConv_gamma21_uniform01`: closed-form multiplicative convolution
  $(\mathrm{Gamma}(2, 1) * \mathrm{Uniform}(0, 1))(y) = e^{-y}$ on $(0, \infty)$.
- `Papers.«arxiv-2403.13410».witness_joint_stationary_multError_model` and
  `Papers.«arxiv-2403.13410».witness_all_main_theorems_nonvacuous`: unconditional joint
  non-degenerate non-vacuity witnesses for all headline theorems of `arXiv:2403.13410`.

## Source correspondence

- `main.tex` (`arXiv:2403.13410`): Sections 2–4 (Assumptions A,
  B1, B2, Theorems 3.1–3.3, 4.1–4.3, Corollary 4.1, and Section 4.1 CIR/Uniform model).

## Formalization notes

- None.
-/

public section

namespace Papers.arxiv_2403_13410

open MeasureTheory Complex Filter ProbabilityTheory TauCeti.Probability CutoffMollifier
open PaperLib PaperLib.ProbabilityTheory
open scoped Topology ENNReal FourierTransform

/-! ### 1. Compactly Supported Smooth Order-2 Kernel `witnessKernel` -/

section WitnessKernel

private noncomputable def witnessEta (u : ℝ) : ℝ :=
  ballRadialCutoff (E := ℝ) (1 / 3) (2 / 3) u

private lemma contDiff_witnessEta : ContDiff ℝ (⊤ : ℕ∞) witnessEta :=
  contDiff_ballRadialCutoff (1 / 3) (2 / 3)

private lemma witnessEta_neg (u : ℝ) : witnessEta (-u) = witnessEta u :=
  ballRadialCutoff_neg (1 / 3) (2 / 3) u

private lemma witnessEta_nonneg (u : ℝ) : 0 ≤ witnessEta u :=
  ballRadialCutoff_nonneg (1 / 3) (2 / 3) u

private lemma witnessEta_eq_zero_of_two_thirds_lt_abs {u : ℝ} (hu : 2 / 3 < |u|) :
    witnessEta u = 0 := by
  refine ballRadialCutoff_eq_zero_of_not_mem_ball (by norm_num) (by norm_num) ?_
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, not_lt]
  exact hu.le

private lemma iteratedDeriv_witnessEta_eq_zero_of_two_thirds_lt_abs (k : ℕ) {u : ℝ}
    (hu : 2 / 3 < |u|) : iteratedDeriv k witnessEta u = 0 := by
  have hopen : IsOpen {v : ℝ | 2 / 3 < |v|} := isOpen_lt continuous_const continuous_abs
  have hev : witnessEta =ᶠ[𝓝 u] (0 : ℝ → ℝ) :=
    Filter.eventually_of_mem (hopen.mem_nhds hu) fun v hv ↦
      witnessEta_eq_zero_of_two_thirds_lt_abs hv
  have hev_k := hev.iteratedDeriv k
  simpa using hev_k.eq_of_nhds

private noncomputable def witnessC0 : ℝ :=
  ∫ u in (-1 : ℝ)..1, witnessEta u

private noncomputable def witnessC2 : ℝ :=
  ∫ u in (-1 : ℝ)..1, u ^ 2 * witnessEta u

private lemma witnessC0_pos : 0 < witnessC0 := by
  refine intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1)
    contDiff_witnessEta.continuous.continuousOn (fun u _ ↦ witnessEta_nonneg u)
    ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
  have h1 : witnessEta 0 = 1 :=
    ballRadialCutoff_eq_one_of_mem_closedBall (by norm_num) (by norm_num)
      (by simp : (0 : ℝ) ∈ Metric.closedBall 0 (1 / 3))
  linarith

/-- Smooth compactly supported kernel of order $m = 2$ on $[-1, 1]$ constructed by subtracting a
second-derivative multiple from `ballRadialCutoff (1 / 3) (2 / 3)` to annihilate the second
moment while preserving unit mass and symmetry. -/
noncomputable def witnessKernel (u : ℝ) : ℝ :=
  (witnessEta u - (witnessC2 / (2 * witnessC0)) * iteratedDeriv 2 witnessEta u) / witnessC0

private lemma witnessKernel_def :
    witnessKernel = fun u : ℝ ↦
      (witnessEta u - (witnessC2 / (2 * witnessC0)) * iteratedDeriv 2 witnessEta u) /
        witnessC0 := by
  rfl

@[simp]
private lemma witnessKernel_apply (u : ℝ) :
    witnessKernel u =
      (witnessEta u - (witnessC2 / (2 * witnessC0)) * iteratedDeriv 2 witnessEta u) /
        witnessC0 := by
  rfl

lemma contDiff_witnessKernel : ContDiff ℝ (⊤ : ℕ∞) witnessKernel := by
  have hd2 : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv 2 witnessEta) := by
    rw [iteratedDeriv_eq_iterate]
    exact contDiff_witnessEta.iterate_deriv 2
  exact (contDiff_witnessEta.sub (contDiff_const.mul hd2)).div_const witnessC0

lemma witnessKernel_supp {u : ℝ} (hu : u ∉ Set.Icc (-1 : ℝ) 1) : witnessKernel u = 0 := by
  have habs : 2 / 3 < |u| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
    rcases hu with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  rw [witnessKernel_apply, witnessEta_eq_zero_of_two_thirds_lt_abs habs,
    iteratedDeriv_witnessEta_eq_zero_of_two_thirds_lt_abs 2 habs, mul_zero, sub_self, zero_div]

private lemma witnessEta_boundary_vals :
    witnessEta (-1) = 0 ∧ witnessEta 1 = 0 ∧
      deriv witnessEta (-1) = 0 ∧ deriv witnessEta 1 = 0 := by
  have h1 : 2 / 3 < |(1 : ℝ)| := by norm_num
  have hm1 : 2 / 3 < |(-1 : ℝ)| := by norm_num
  refine ⟨witnessEta_eq_zero_of_two_thirds_lt_abs hm1,
    witnessEta_eq_zero_of_two_thirds_lt_abs h1, ?_, ?_⟩
  · simpa only [iteratedDeriv_one] using
      iteratedDeriv_witnessEta_eq_zero_of_two_thirds_lt_abs 1 hm1
  · simpa only [iteratedDeriv_one] using
      iteratedDeriv_witnessEta_eq_zero_of_two_thirds_lt_abs 1 h1

private lemma hasDerivAt_deriv_witnessEta (u : ℝ) :
    HasDerivAt (deriv witnessEta) (iteratedDeriv 2 witnessEta u) u := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : DifferentiableAt ℝ (iteratedDeriv 1 witnessEta) u :=
    contDiff_witnessEta.differentiable_iteratedDeriv 1 (by simp) u
  have heq : (iteratedDeriv 1 witnessEta : ℝ → ℝ) = deriv witnessEta :=
    iteratedDeriv_one
  rw [heq] at hd1
  exact hd1.hasDerivAt

private lemma hasDerivAt_witnessEta (u : ℝ) :
    HasDerivAt witnessEta (deriv witnessEta u) u :=
  (contDiff_witnessEta.differentiable (by simp) u).hasDerivAt

private lemma contDiff_ofReal_comp_compact_fourier_bound {φ : ℝ → ℝ}
    (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : ∀ u : ℝ, u ∉ Set.Icc (-1 : ℝ) 1 → φ u = 0) :
    ∃ C_bd : ℝ, 0 < C_bd ∧ ∀ p : ℝ,
      (1 + |(2 * Real.pi)⁻¹ * p| ^ 4) * ‖kernelFourier φ p‖ ≤ C_bd := by
  let fC : ℝ → ℂ := fun u ↦ (φ u : ℂ)
  have hfC_cd : ContDiff ℝ (4 : ℕ) fC :=
    Complex.ofRealCLM.contDiff.comp (hφ_cd.of_le (by norm_num))
  have hfC_int : ∀ k ≤ 4, Integrable (iteratedDeriv k fC) volume := by
    intro k hk
    have hcont : Continuous (iteratedDeriv k fC) :=
      hfC_cd.continuous_iteratedDeriv k (by exact_mod_cast hk)
    have hsupp : Function.support (iteratedDeriv k fC) ⊆ Set.Icc (-1 : ℝ) 1 := by
      intro u hu
      by_contra hnot
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      have hopen : IsOpen (Set.Icc (-1 : ℝ) 1)ᶜ := isClosed_Icc.isOpen_compl
      have hmem : u ∈ (Set.Icc (-1 : ℝ) 1)ᶜ := by
        rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le]
        exact hnot
      have hev : fC =ᶠ[𝓝 u] 0 := Filter.eventually_of_mem (hopen.mem_nhds hmem) fun v hv ↦ by
        simp only [fC, Pi.zero_apply, hφ_supp v hv, Complex.ofReal_zero]
      have hzero : iteratedDeriv k fC u = 0 := by simpa using (hev.iteratedDeriv k).eq_of_nhds
      exact hu hzero
    have hcomp : HasCompactSupport (iteratedDeriv k fC) :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp
    exact hcont.integrable_of_hasCompactSupport hcomp
  let C_raw : ℝ := (∫ v : ℝ, ‖fC v‖) + ((2 * Real.pi) ^ 4)⁻¹ * ∫ v : ℝ, ‖iteratedDeriv 4 fC v‖
  refine ⟨C_raw + 1, by positivity, fun p ↦ ?_⟩
  have hFour : kernelFourier φ p = 𝓕 fC (-(2 * Real.pi)⁻¹ * p) := by
    rw [Real.fourier_eq', kernelFourier_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only [fC]
    rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    congr 1; push_cast
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
    field_simp [hpi]
  have h_le := Real.one_add_pow_mul_norm_fourier_le hfC_cd hfC_int (-(2 * Real.pi)⁻¹ * p)
  have habs_eq : |-(2 * Real.pi)⁻¹ * p| = |(2 * Real.pi)⁻¹ * p| := by
    rw [neg_mul, abs_neg ((2 * Real.pi)⁻¹ * p)]
  rw [hFour]
  rw [habs_eq] at h_le
  exact h_le.trans (by dsimp only [C_raw]; linarith)

private lemma hasDerivAt_kernelFourier_of_supp {φ : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ_supp : ∀ u : ℝ, u ∉ Set.Icc (-1 : ℝ) 1 → φ u = 0) (p : ℝ) :
    HasDerivAt (kernelFourier φ) (I * kernelFourier (fun u : ℝ ↦ u * φ u) p) p := by
  let F : ℝ → ℝ → ℂ := fun q u ↦ Complex.exp (I * (q : ℂ) * (u : ℂ)) * (φ u : ℂ)
  let F' : ℝ → ℝ → ℂ := fun q u ↦ Complex.exp (I * (q : ℂ) * (u : ℂ)) * ((u * φ u : ℝ) : ℂ) * I
  have h_supp : Function.support φ ⊆ Set.Icc (-1 : ℝ) 1 := fun u hu ↦ by
    by_contra hnot; exact hu (hφ_supp u hnot)
  have hφ_int : Integrable φ volume :=
    hφ_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc h_supp)
  have hF_meas : ∀ q : ℝ, AEStronglyMeasurable (F q) volume := fun q ↦
    (by fun_prop : Continuous fun u : ℝ ↦
      Complex.exp (I * (q : ℂ) * (u : ℂ))).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hφ_int.aestronglyMeasurable)
  have hF_int : Integrable (F p) volume :=
    hφ_int.norm.mono' (hF_meas p) (Filter.Eventually.of_forall fun u ↦ by
      dsimp only [F]
      rw [norm_mul, Complex.norm_exp, show (I * (p : ℂ) * (u : ℂ)).re = 0 by simp, Real.exp_zero,
        one_mul, Complex.norm_real, Real.norm_eq_abs])
  have hF'_meas : AEStronglyMeasurable (F' p) volume := by
    have h1 : Continuous fun u : ℝ ↦ Complex.exp (I * (p : ℂ) * (u : ℂ)) := by fun_prop
    have h2 : Continuous fun u : ℝ ↦ ((u * φ u : ℝ) : ℂ) := by fun_prop
    exact (h1.aestronglyMeasurable.mul h2.aestronglyMeasurable).mul_const I
  have h_bound : ∀ᵐ u ∂volume, ∀ q ∈ Metric.ball p 1, ‖F' q u‖ ≤ |φ u| := by
    refine Filter.Eventually.of_forall fun u q _ ↦ ?_
    dsimp only [F']
    rw [norm_mul, norm_mul, Complex.norm_exp, show (I * (q : ℂ) * (u : ℂ)).re = 0 by simp,
      Real.exp_zero, one_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr hu)
    · rw [hφ_supp u hu, abs_zero, mul_zero]
  have h_deriv : ∀ᵐ u ∂volume, ∀ q ∈ Metric.ball p 1,
    HasDerivAt (fun r : ℝ ↦ F r u) (F' q u) q := by
    refine Filter.Eventually.of_forall fun u q _ ↦ ?_
    have hlin : HasDerivAt (fun r : ℝ ↦ I * (r : ℂ) * (u : ℂ)) (I * (u : ℂ)) q := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := q)).const_mul I).mul_const (u : ℂ)
    exact (hlin.cexp.mul_const (φ u : ℂ)).congr_deriv (by
      dsimp only [F']; push_cast; ring)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds p zero_lt_one)
    (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas h_bound hφ_int.norm h_deriv).2
  have hd' : HasDerivAt (kernelFourier φ) (∫ a : ℝ, F' p a) p := by
    have hfn : (fun q : ℝ ↦ ∫ a : ℝ, F q a) = kernelFourier φ := by
      ext q; exact (kernelFourier_apply φ q).symm
    rwa [hfn] at hd
  refine hd'.congr_deriv ?_
  rw [kernelFourier_apply, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only [F']; ring

private lemma integrable_inv_one_add_mul_two_pi_sq :
    Integrable (fun p : ℝ ↦ (1 + ((2 * Real.pi)⁻¹ * p) ^ 2)⁻¹) volume :=
  integrable_inv_one_add_mul_sq (b := (2 * Real.pi)⁻¹) (by positivity)

private lemma rpow_abs_mul_norm_fourier_integrable {φ : ℝ → ℝ}
    (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : ∀ u : ℝ, u ∉ Set.Icc (-1 : ℝ) 1 → φ u = 0) :
    Integrable (fun p : ℝ ↦ ‖kernelFourier φ p‖) volume ∧
    Integrable (fun p : ℝ ↦ |p| ^ (1 : ℝ) * ‖kernelFourier φ p‖) volume ∧
    Integrable (fun p : ℝ ↦ |p| ^ (2 * (1 : ℝ)) * ‖kernelFourier φ p‖ ^ 2) volume := by
  obtain ⟨C_bd, hC_pos, hbd⟩ := contDiff_ofReal_comp_compact_fourier_bound hφ_cd hφ_supp
  have hcont : Continuous (kernelFourier φ) := by
    have hsupp : Function.support φ ⊆ Set.Icc (-1 : ℝ) 1 := fun u hu ↦ by
      by_contra hnot; exact hu (hφ_supp u hnot)
    exact continuous_kernelFourier (hφ_cd.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp))
  have h_poly0 : ∀ r : ℝ, 0 ≤ r → 1 + r ^ 2 ≤ 2 * (1 + r ^ 4) := fun r hr ↦ by
    nlinarith [sq_nonneg (r ^ 2 - 1), sq_nonneg r]
  have h_poly1 : ∀ r : ℝ, 0 ≤ r → (1 + r ^ 2) * r ≤ 2 * (1 + r ^ 4) := fun r hr ↦ by
    nlinarith [sq_nonneg (r ^ 2 - r), sq_nonneg (r - 1), sq_nonneg r]
  have h_poly2 : ∀ r : ℝ, 0 ≤ r → (1 + r ^ 2) * r ^ 2 ≤ 2 * (1 + r ^ 4) := fun r _ ↦ by
    nlinarith [sq_nonneg (r ^ 2 - 1), sq_nonneg r]
  have h0 : Integrable (fun p : ℝ ↦ ‖kernelFourier φ p‖) volume := by
    refine (integrable_inv_one_add_mul_two_pi_sq.const_mul (2 * C_bd)).mono'
      hcont.norm.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
    set r : ℝ := |(2 * Real.pi)⁻¹ * p|
    have hden : 0 < 1 + ((2 * Real.pi)⁻¹ * p) ^ 2 := by positivity
    rw [Real.norm_of_nonneg (norm_nonneg _), ← div_eq_mul_inv, le_div_iff₀ hden, mul_comm]
    calc (1 + ((2 * Real.pi)⁻¹ * p) ^ 2) * ‖kernelFourier φ p‖
        = (1 + r ^ 2) * ‖kernelFourier φ p‖ := by dsimp only [r]; rw [sq_abs]
      _ ≤ (2 * (1 + r ^ 4)) * ‖kernelFourier φ p‖ :=
          mul_le_mul_of_nonneg_right (h_poly0 r (abs_nonneg _)) (norm_nonneg _)
      _ = 2 * ((1 + r ^ 4) * ‖kernelFourier φ p‖) := by ring
      _ ≤ 2 * C_bd := mul_le_mul_of_nonneg_left (hbd p) (by norm_num)
  have h1 : Integrable (fun p : ℝ ↦ |p| ^ (1 : ℝ) * ‖kernelFourier φ p‖) volume := by
    refine (integrable_inv_one_add_mul_two_pi_sq.const_mul (4 * Real.pi * C_bd)).mono'
      ((continuous_abs.rpow_const (by norm_num)).mul hcont.norm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    set r : ℝ := |(2 * Real.pi)⁻¹ * p|
    have hr_eq : |p| = 2 * Real.pi * r := by
      dsimp only [r]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)]
      field_simp [Real.pi_ne_zero]
    have hden : 0 < 1 + ((2 * Real.pi)⁻¹ * p) ^ 2 := by positivity
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_one, ← div_eq_mul_inv, le_div_iff₀ hden,
      mul_comm]
    calc (1 + ((2 * Real.pi)⁻¹ * p) ^ 2) * (|p| * ‖kernelFourier φ p‖)
        = (2 * Real.pi) * ((1 + r ^ 2) * r * ‖kernelFourier φ p‖) := by
          dsimp only [r]; rw [sq_abs, hr_eq]; ring
      _ ≤ (2 * Real.pi) * ((2 * (1 + r ^ 4)) * ‖kernelFourier φ p‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (h_poly1 r (abs_nonneg _)) (norm_nonneg _))
            (by positivity)
      _ = 4 * Real.pi * ((1 + r ^ 4) * ‖kernelFourier φ p‖) := by ring
      _ ≤ 4 * Real.pi * C_bd := mul_le_mul_of_nonneg_left (hbd p) (by positivity)
  have h2 : Integrable (fun p : ℝ ↦ |p| ^ (2 * (1 : ℝ)) * ‖kernelFourier φ p‖ ^ 2) volume := by
    refine (integrable_inv_one_add_mul_two_pi_sq.const_mul
      (8 * Real.pi ^ 2 * C_bd ^ 2)).mono'
      (((continuous_abs.rpow_const (by norm_num)).mul (hcont.norm.pow 2))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    set r : ℝ := |(2 * Real.pi)⁻¹ * p|
    have hr_eq : |p| = 2 * Real.pi * r := by
      dsimp only [r]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)]
      field_simp [Real.pi_ne_zero]
    have hden : 0 < 1 + ((2 * Real.pi)⁻¹ * p) ^ 2 := by positivity
    rw [Real.norm_of_nonneg (by positivity), show (2 * (1 : ℝ)) = (2 : ℕ) by norm_num,
      Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hden, mul_comm]
    have hnorm_le_C : ‖kernelFourier φ p‖ ≤ C_bd := by
      calc ‖kernelFourier φ p‖ ≤ (1 + r ^ 4) * ‖kernelFourier φ p‖ :=
            le_mul_of_one_le_left (norm_nonneg _)
              (by linarith [pow_nonneg (abs_nonneg ((2 * Real.pi)⁻¹ * p)) 4])
        _ ≤ C_bd := hbd p
    have h_alg :
        (1 + ((2 * Real.pi)⁻¹ * p) ^ 2) * (|p| ^ 2 * ‖kernelFourier φ p‖ ^ 2) =
          (2 * Real.pi) ^ 2 * (((1 + r ^ 2) * r ^ 2) * ‖kernelFourier φ p‖) *
            ‖kernelFourier φ p‖ := by
      have hr2 : r ^ 2 = ((2 * Real.pi)⁻¹ * p) ^ 2 := sq_abs _
      rw [sq_abs p, hr2]
      field_simp [Real.pi_ne_zero]
    calc (1 + ((2 * Real.pi)⁻¹ * p) ^ 2) * (|p| ^ 2 * ‖kernelFourier φ p‖ ^ 2)
        = (2 * Real.pi) ^ 2 * (((1 + r ^ 2) * r ^ 2) * ‖kernelFourier φ p‖) *
            ‖kernelFourier φ p‖ := h_alg
      _ ≤ (2 * Real.pi) ^ 2 * ((2 * (1 + r ^ 4)) * ‖kernelFourier φ p‖) * C_bd :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (h_poly2 r (abs_nonneg _)) (norm_nonneg _))
              (by positivity))
            hnorm_le_C (norm_nonneg _) (by positivity)
      _ = 8 * Real.pi ^ 2 * ((1 + r ^ 4) * ‖kernelFourier φ p‖) * C_bd := by ring
      _ ≤ 8 * Real.pi ^ 2 * C_bd * C_bd :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbd p) (by positivity))
            hC_pos.le
      _ = 8 * Real.pi ^ 2 * C_bd ^ 2 := by ring
  exact ⟨h0, h1, h2⟩

/-- Verification that `witnessKernel` satisfies `AssumptionA` with order $m = 2$ and smoothness
index $\kappa = 1$. -/
theorem witnessKernel_assumptionA : AssumptionA witnessKernel 2 1 := by
  have hK_cont : Continuous witnessKernel := contDiff_witnessKernel.continuous
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hK_cont.continuousOn
  have hd2_cont : Continuous (iteratedDeriv 2 witnessEta) :=
    contDiff_witnessEta.continuous_iteratedDeriv 2 (by simp)
  have h_int_d2 : (∫ u in (-1 : ℝ)..1, iteratedDeriv 2 witnessEta u) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hasDerivAt_deriv_witnessEta u)
      (hd2_cont.intervalIntegrable (-1) 1)]
    rw [witnessEta_boundary_vals.2.2.2, witnessEta_boundary_vals.2.2.1, sub_self]
  have h_int_u_eta : (∫ u in (-1 : ℝ)..1, u * witnessEta u) = 0 := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
      (f := fun u : ℝ ↦ u * witnessEta u)
    simp only [neg_neg] at hcomp
    have h_eq : (∫ u in (-1 : ℝ)..1, (-u) * witnessEta (-u)) =
        -(∫ u in (-1 : ℝ)..1, u * witnessEta u) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [witnessEta_neg]; ring
    linarith
  have h_int_u_d2 : (∫ u in (-1 : ℝ)..1, u * iteratedDeriv 2 witnessEta u) = 0 := by
    let F₁ : ℝ → ℝ := fun u ↦ u * deriv witnessEta u - witnessEta u
    have hF₁_deriv : ∀ u : ℝ, HasDerivAt F₁ (u * iteratedDeriv 2 witnessEta u) u := fun u ↦ by
      have h1 :=
        ((hasDerivAt_id u).mul (hasDerivAt_deriv_witnessEta u)).sub (hasDerivAt_witnessEta u)
      refine h1.congr_deriv ?_; simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hF₁_deriv u)
      ((continuous_id.mul hd2_cont).intervalIntegrable (-1) 1)]
    dsimp only [F₁]
    rw [witnessEta_boundary_vals.2.2.2, witnessEta_boundary_vals.2.1,
      witnessEta_boundary_vals.2.2.1, witnessEta_boundary_vals.1]
    ring
  have h_int_u2_d2 : (∫ u in (-1 : ℝ)..1, u ^ 2 * iteratedDeriv 2 witnessEta u) =
      2 * witnessC0 := by
    let F₂ : ℝ → ℝ := fun u ↦ u ^ 2 * deriv witnessEta u - 2 * u * witnessEta u
    have hF₂_deriv : ∀ u : ℝ,
        HasDerivAt F₂ (u ^ 2 * iteratedDeriv 2 witnessEta u - 2 * witnessEta u) u := fun u ↦ by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by
        simpa using hasDerivAt_pow 2 u
      have h2u : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 u := by
        simpa using (hasDerivAt_id u).const_mul 2
      have h1 := (hsq.mul (hasDerivAt_deriv_witnessEta u)).sub (h2u.mul (hasDerivAt_witnessEta u))
      refine h1.congr_deriv ?_; ring
    have h_sub_eq : (∫ u in (-1 : ℝ)..1, u ^ 2 * iteratedDeriv 2 witnessEta u - 2 * witnessEta u) =
        (∫ u in (-1 : ℝ)..1, u ^ 2 * iteratedDeriv 2 witnessEta u) - 2 * witnessC0 := by
      have h_sub := intervalIntegral.integral_sub (μ := volume)
        (((continuous_pow 2).mul hd2_cont).intervalIntegrable (-1) 1)
        (((continuous_const (y := (2 : ℝ))).mul contDiff_witnessEta.continuous).intervalIntegrable
          (-1) 1)
      have h_cm : (∫ x : ℝ in (-1 : ℝ)..1, 2 * witnessEta x) = 2 * witnessC0 := by
        have h_c : (∫ x : ℝ in (-1 : ℝ)..1, (2 : ℝ) • witnessEta x) =
            (2 : ℝ) • ∫ x : ℝ in (-1 : ℝ)..1, witnessEta x :=
          intervalIntegral.integral_smul (2 : ℝ) witnessEta
        rw [smul_eq_mul] at h_c
        simpa only [smul_eq_mul, witnessC0] using h_c
      exact h_sub.trans (congrArg (fun t ↦ (∫ u in (-1 : ℝ)..1,
        u ^ 2 * iteratedDeriv 2 witnessEta u) - t) h_cm)
    have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hF₂_deriv u)
      ((((continuous_pow 2).mul hd2_cont).sub
        (continuous_const.mul contDiff_witnessEta.continuous)).intervalIntegrable (-1) 1)
    have h_bd0 : F₂ 1 - F₂ (-1) = 0 := by
      dsimp only [F₂]
      rw [witnessEta_boundary_vals.2.2.2, witnessEta_boundary_vals.2.1,
        witnessEta_boundary_vals.2.2.1, witnessEta_boundary_vals.1]
      ring
    linarith
  obtain ⟨hK_f0, hK_f1, hK_f2⟩ :=
    rpow_abs_mul_norm_fourier_integrable contDiff_witnessKernel
      (fun u hu ↦ witnessKernel_supp hu)
  let xK : ℝ → ℝ := fun u ↦ u * witnessKernel u
  have hxK_cd : ContDiff ℝ (⊤ : ℕ∞) xK := contDiff_id.mul contDiff_witnessKernel
  have hxK_supp : ∀ u : ℝ, u ∉ Set.Icc (-1 : ℝ) 1 → xK u = 0 := fun u hu ↦ by
    simp only [xK, witnessKernel_supp hu, mul_zero]
  obtain ⟨hxK_f0, hxK_f1, _⟩ := rpow_abs_mul_norm_fourier_integrable hxK_cd hxK_supp
  have hderiv_eq : ∀ p : ℝ, deriv (kernelFourier witnessKernel) p =
      I * kernelFourier xK p := fun p ↦
    (hasDerivAt_kernelFourier_of_supp hK_cont (fun u hu ↦ witnessKernel_supp hu) p).deriv
  have hderiv_norm : ∀ p : ℝ, ‖deriv (kernelFourier witnessKernel) p‖ = ‖kernelFourier xK p‖ :=
    fun p ↦ by rw [hderiv_eq p, norm_mul, Complex.norm_I, one_mul]
  refine
    { hm := by norm_num
      hκ := zero_lt_one
      hK_meas := hK_cont.measurable
      hK_supp := fun u hu ↦ witnessKernel_supp hu
      hK_bdd := ⟨max M₀ 0, fun u ↦ by
        by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
        · exact (hM₀ u hu).trans (le_max_left _ _)
        · rw [witnessKernel_supp hu, abs_zero]; exact le_max_right _ _⟩
      hK_int_one := by
        simp only [witnessKernel_def]
        rw [intervalIntegral.integral_div,
          intervalIntegral.integral_sub
            (contDiff_witnessEta.continuous.intervalIntegrable (-1) 1)
            ((hd2_cont.const_mul _).intervalIntegrable (-1) 1),
          intervalIntegral.integral_const_mul, h_int_d2, mul_zero, sub_zero]
        exact div_self witnessC0_pos.ne'
      hK_moments := fun k hk ↦ by
        have hk_cases : k = 1 ∨ k = 2 := by
          have := Finset.mem_Icc.mp hk
          omega
        rcases hk_cases with rfl | rfl
        · have heq : (fun u : ℝ ↦ u ^ 1 * witnessKernel u) =
              fun u : ℝ ↦ (u * witnessEta u -
                (witnessC2 / (2 * witnessC0)) *
                  (u * iteratedDeriv 2 witnessEta u)) / witnessC0 := by
            ext u; rw [witnessKernel_apply, pow_one]; ring
          rw [heq, intervalIntegral.integral_div]
          have hsub :
              (∫ u in (-1 : ℝ)..1,
                u * witnessEta u -
                  witnessC2 / (2 * witnessC0) * (u * iteratedDeriv 2 witnessEta u)) =
              (∫ u in (-1 : ℝ)..1, u * witnessEta u) -
                ∫ u in (-1 : ℝ)..1,
                  witnessC2 / (2 * witnessC0) * (u * iteratedDeriv 2 witnessEta u) :=
            intervalIntegral.integral_sub
              ((continuous_id.mul contDiff_witnessEta.continuous).intervalIntegrable (-1) 1)
              (((continuous_const (y := witnessC2 / (2 * witnessC0))).mul
                (continuous_id.mul hd2_cont)).intervalIntegrable (-1) 1)
          have hcm :
              (∫ x : ℝ in (-1 : ℝ)..1,
                witnessC2 / (2 * witnessC0) * (x * iteratedDeriv 2 witnessEta x)) =
              witnessC2 / (2 * witnessC0) *
                ∫ x : ℝ in (-1 : ℝ)..1, x * iteratedDeriv 2 witnessEta x :=
            intervalIntegral.integral_const_mul _ _
          rw [hsub, hcm, h_int_u_eta, h_int_u_d2]
          ring
        · have heq : (fun u : ℝ ↦ u ^ 2 * witnessKernel u) =
              fun u : ℝ ↦ (u ^ 2 * witnessEta u -
                (witnessC2 / (2 * witnessC0)) * (u ^ 2 * iteratedDeriv 2 witnessEta u)) /
                witnessC0 := by
            ext u; rw [witnessKernel_apply]; ring
          rw [heq, intervalIntegral.integral_div]
          have hsub :
              (∫ u in (-1 : ℝ)..1,
                u ^ 2 * witnessEta u -
                  witnessC2 / (2 * witnessC0) * (u ^ 2 * iteratedDeriv 2 witnessEta u)) =
              (∫ u in (-1 : ℝ)..1, u ^ 2 * witnessEta u) -
                ∫ u in (-1 : ℝ)..1,
                  witnessC2 / (2 * witnessC0) * (u ^ 2 * iteratedDeriv 2 witnessEta u) :=
            intervalIntegral.integral_sub
              (((continuous_pow 2).mul contDiff_witnessEta.continuous).intervalIntegrable (-1) 1)
              (((continuous_const (y := witnessC2 / (2 * witnessC0))).mul
                ((continuous_pow 2).mul hd2_cont)).intervalIntegrable (-1) 1)
          have hcm :
              (∫ x : ℝ in (-1 : ℝ)..1,
                witnessC2 / (2 * witnessC0) * (x ^ 2 * iteratedDeriv 2 witnessEta x)) =
              witnessC2 / (2 * witnessC0) *
                ∫ x : ℝ in (-1 : ℝ)..1, x ^ 2 * iteratedDeriv 2 witnessEta x :=
            intervalIntegral.integral_const_mul _ _
          change ((∫ u in (-1 : ℝ)..1,
              u ^ 2 * witnessEta u -
                witnessC2 / (2 * witnessC0) * (u ^ 2 * iteratedDeriv 2 witnessEta u)) /
            witnessC0) = 0
          rw [hsub, hcm, h_int_u2_d2]
          change (witnessC2 - (witnessC2 / (2 * witnessC0)) * (2 * witnessC0)) / witnessC0 = 0
          field_simp [witnessC0_pos.ne']
          ring
      hKft_L1 := hK_f1
      hKft_L2 := hK_f2
      hKft_deriv_L1 := hxK_f1.congr (Filter.Eventually.of_forall fun p ↦ by
        dsimp only; rw [hderiv_norm p])
      hKft_deriv_unweighted_L1 := hxK_f0.congr (Filter.Eventually.of_forall fun p ↦ by
        dsimp only; rw [hderiv_norm p]) }

/-- Weighted $L^2$ Fourier-derivative integrability
$\int_{\mathbb{R}} |p|^{2\kappa} |(K^{ft})'(p)|^2\,dp < \infty$ for `witnessKernel` at
$\kappa = 1$. -/
theorem witnessKernel_fourier_deriv_L2 :
    Integrable (fun p : ℝ ↦ |p| ^ (2 * (1 : ℝ)) * ‖deriv (kernelFourier witnessKernel) p‖ ^ 2)
      volume := by
  let xK : ℝ → ℝ := fun u ↦ u * witnessKernel u
  have hxK_cd : ContDiff ℝ (⊤ : ℕ∞) xK := contDiff_id.mul contDiff_witnessKernel
  have hxK_supp : ∀ u : ℝ, u ∉ Set.Icc (-1 : ℝ) 1 → xK u = 0 := fun u hu ↦ by
    simp only [xK, witnessKernel_supp hu, mul_zero]
  have hxK_f2 : Integrable (fun p : ℝ ↦ |p| ^ (2 * (1 : ℝ)) * ‖kernelFourier xK p‖ ^ 2) volume :=
    (rpow_abs_mul_norm_fourier_integrable hxK_cd hxK_supp).2.2
  have hderiv_norm : ∀ p : ℝ, ‖deriv (kernelFourier witnessKernel) p‖ = ‖kernelFourier xK p‖ :=
    fun p ↦ by
      rw [(hasDerivAt_kernelFourier_of_supp contDiff_witnessKernel.continuous
        (fun u hu ↦ witnessKernel_supp hu) p).deriv, norm_mul, Complex.norm_I, one_mul]
  exact hxK_f2.congr (Filter.Eventually.of_forall fun p ↦ by
    dsimp only; rw [hderiv_norm p])

end WitnessKernel

/-! ### 2. Exact Multiplicative Convolution `Gamma(2, 1) * Uniform(0, 1) = Exp(1)` -/

section GammaUniformConvolution

private lemma integral_Ioi_exp_neg (y : ℝ) :
    (∫ x : ℝ in Set.Ioi y, Real.exp (-x)) = Real.exp (-y) := by
  have hderiv : ∀ x ∈ Set.Ioi y, HasDerivAt (fun t : ℝ ↦ -Real.exp (-t)) (Real.exp (-x)) x :=
    fun x _ ↦ by
      have h := (hasDerivAt_neg x).exp.neg
      refine h.congr_deriv ?_; simp
  have hpos : ∀ x ∈ Set.Ioi y, 0 ≤ Real.exp (-x) := fun x _ ↦ (Real.exp_pos (-x)).le
  have htend : Tendsto (fun t : ℝ ↦ -Real.exp (-t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa only [neg_zero] using h1.neg
  have hcont : ContinuousWithinAt (fun t : ℝ ↦ -Real.exp (-t)) (Set.Ici y) y :=
    (by fun_prop : Continuous fun t : ℝ ↦ -Real.exp (-t)).continuousWithinAt
  simpa using integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hpos htend

/-- Exact closed-form multiplicative convolution for the Section 4.1 CIR invariant density
`gammaPDFReal 2 1` and uniform error density `uniformPDFReal 0 1`:
$(\mathrm{Gamma}(2, 1) * \mathrm{Uniform}(0, 1))(y) = e^{-y}$ for all $y > 0$. -/
theorem multConv_gamma21_uniform01 {y : ℝ} (hy : 0 < y) :
    multConv (gammaPDFReal 2 1) (uniformPDFReal 0 1) y = Real.exp (-y) := by
  rw [multConv_apply]
  have h_eqOn : Set.EqOn
      (fun x : ℝ ↦ gammaPDFReal 2 1 x * uniformPDFReal 0 1 (y / x) * x⁻¹)
      (Set.indicator (Set.Ici y) (fun x : ℝ ↦ Real.exp (-x))) (Set.Ioi (0 : ℝ)) := by
    intro x (hx : 0 < x)
    dsimp only
    rw [gammaPDFReal_of_nonneg hx.le, uniformPDFReal_zero_one_eq, uniform01Density_def]
    have hgamma_eq : (1 : ℝ) ^ (2 : ℝ) / Real.Gamma 2 * x ^ ((2 : ℝ) - 1) * Real.exp (-(1 * x)) =
        x * Real.exp (-x) := by norm_num
    rw [hgamma_eq]
    by_cases hxy : y ≤ x
    · have hmem : y / x ∈ Set.Ioc (0 : ℝ) 1 :=
        ⟨div_pos hy hx, (div_le_one hx).mpr hxy⟩
      have hx_mem : x ∈ Set.Ici y := hxy
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hx_mem]
      simp only [Pi.one_apply, mul_one]
      field_simp [hx.ne']
    · push Not at hxy
      have hnot : y / x ∉ Set.Ioc (0 : ℝ) 1 := by
        rw [Set.mem_Ioc, not_and_or, not_le]
        exact Or.inr ((one_lt_div hx).mpr hxy)
      have hx_not : x ∉ Set.Ici y := not_le.mpr hxy
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hx_not, mul_zero, zero_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi h_eqOn,
    setIntegral_indicator measurableSet_Ici,
    Set.inter_eq_right.mpr (Set.Ici_subset_Ioi.mpr hy),
    integral_Ici_eq_integral_Ioi,
    integral_Ioi_exp_neg y]

end GammaUniformConvolution

/-! ### 3. Joint Stationary Multiplicative-Error Witness & Non-Vacuity Theorems -/

section JointWitnesses

private lemma exp_neg_mem_unit_and_mul_le {u : ℝ} (hu : 0 < u) :
    Real.exp (-u) ≤ 1 ∧ u * Real.exp (-u) ≤ 1 := by
  refine ⟨Real.exp_le_one_iff.mpr (by linarith), ?_⟩
  have hexp : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos u)]
  linarith

private lemma natProcessAlphaMixing_le_one {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → E}
    (hZ : ∀ j : ℕ, Measurable (Z j)) (k : ℕ) :
    natProcessAlphaMixing Z P k ≤ 1 :=
  (natProcessAlphaMixing_le_quarter hZ k).trans (by norm_num)

private lemma tendsto_nat_rpow_neg_div_log_sq_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α / (Real.log (n : ℝ)) ^ 2) atTop atTop := by
  have hhalf : 0 < α / 2 := half_pos hα
  have hlo := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) hhalf).bound zero_lt_one
  have hreal : Tendsto (fun x : ℝ ↦ x ^ (α / 2)) atTop atTop := tendsto_rpow_atTop hhalf
  have hcmp : Tendsto (fun x : ℝ ↦ x ^ α / (Real.log x) ^ 2) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hreal
    filter_upwards [eventually_gt_atTop (Real.exp 1), hlo] with x hx hbd
    have hx1 : (1 : ℝ) < x := lt_trans (by norm_num : (1 : ℝ) < Real.exp 1) hx
    have hx_pos : 0 < x := zero_lt_one.trans hx1
    have hlog_pos : 0 < Real.log x := Real.log_pos hx1
    have hlog_sq_pos : 0 < (Real.log x) ^ 2 := sq_pos_of_pos hlog_pos
    rw [Real.norm_of_nonneg (by positivity), one_mul,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos hx_pos _).le] at hbd
    have hbd' : (Real.log x) ^ 2 ≤ x ^ (α / 2) := by
      simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hbd
    have hpow_eq : x ^ α = x ^ (α / 2) * x ^ (α / 2) := by
      rw [← Real.rpow_add hx_pos]; congr 1; ring
    rw [hpow_eq, mul_div_assoc]
    exact le_mul_of_one_le_right (Real.rpow_pos_of_pos hx_pos _).le
      ((one_le_div hlog_sq_pos).mpr hbd')
  exact hcmp.comp tendsto_natCast_atTop_atTop

/-- Unconditional joint witness constructing a genuine non-degenerate stationary $\alpha$-mixing
multiplicative measurement-error model ($f_X = \mathrm{Gamma}(2, 1)$, $g = \mathrm{Uniform}(0, 1)$,
$f_Y(y) = e^{-y}$ on $(0, \infty)$, $K = \mathrm{witnessKernel}$ with $m = 2, \kappa = 1$)
simultaneously satisfying every kernel, error, target-density, joint-density, algebraic and
geometric mixing, and standard/undersmoothed bandwidth hypothesis of Theorems 3.1, 3.2, 3.3,
4.1, Corollary 4.1, Theorem 4.2, and Theorem 4.3. -/
theorem witness_joint_stationary_multError_model :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (K g fX fY : ℝ → ℝ) (fY2 : ℕ → ℕ → ℝ → ℝ → ℝ) (X U : ℕ → Ω → ℝ)
      (b_std b_under : ℕ → ℝ) (s_seq : ℕ → ℕ),
      K = witnessKernel ∧
      g = uniformPDFReal 0 1 ∧
      fX = gammaPDFReal 2 1 ∧
      AssumptionA K 2 1 ∧
      AssumptionB1 g 1 (1 / Real.sqrt 2) (Real.sqrt 2) 2 ∧
      Integrable (fun p : ℝ ↦ |p| ^ (2 * (1 : ℝ)) * ‖deriv (kernelFourier K) p‖ ^ 2) volume ∧
      ((1 / 2 : ℝ) < 1) ∧
      (∀ x > 0, ∀ r > 1, fX ∈ localHolderDensityClass x r 2 2) ∧
      (∀ y : ℝ, 0 < y → fY y = multConv fX g y) ∧
      Measurable fY ∧
      (∀ y : ℝ, 0 ≤ fY y) ∧
      (∫ y in Set.Ioi (0 : ℝ), fY y) = 1 ∧
      Continuous fY ∧
      (∀ y : ℝ, 0 < y → y * fY y ≤ 1) ∧
      (∀ y : ℝ, 0 < y → y * multConv fX g y ≤ 1) ∧
      (∀ j : ℕ, Measurable (X j)) ∧
      (∀ j : ℕ, Measurable (U j)) ∧
      IsStationaryProcess X P ∧
      IsStationaryProcess U P ∧
      IndepFun (fun ω j ↦ X j ω) (fun ω j ↦ U j ω) P ∧
      AssumptionB2 (fun j ω ↦ X j ω * U j ω) P fY2 1 ∧
      (∀ j k : ℕ, ∀ u v : ℝ, 0 < u → 0 < v → u * v * fY2 j k u v ≤ 1) ∧
      P.map (fun ω ↦ X 0 ω * U 0 ω) =
        (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun y ↦ ENNReal.ofReal (fY y)) ∧
      (∀ k : ℕ, 1 ≤ k → natProcessAlphaMixing X P k ≤ 1 * (k : ℝ) ^ (-(2 + (1 : ℝ)))) ∧
      (∀ k : ℕ, 1 ≤ k → natProcessAlphaMixing U P k ≤ 1 * (k : ℝ) ^ (-(2 + (1 : ℝ)))) ∧
      (∀ k : ℕ, natProcessAlphaMixing X P k ≤ 1 * (1 / 2 : ℝ) ^ k) ∧
      (∀ k : ℕ, natProcessAlphaMixing U P k ≤ 1 * (1 / 2 : ℝ) ^ k) ∧
      (∀ n : ℕ, 0 < b_std n) ∧
      Tendsto b_std atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (b_std n) ^ (1 + 2 * (1 : ℝ)) / (Real.log (n : ℝ)) ^ 2)
        atTop atTop ∧
      (∀ n : ℕ, 0 < b_under n) ∧
      Tendsto b_under atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (b_under n) ^ (1 + 2 * (1 : ℝ))) atTop atTop ∧
      Tendsto s_seq atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (s_seq n : ℝ) / Real.sqrt ((n : ℝ) * b_under n)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦
        Real.sqrt ((n : ℝ) / b_under n) * natProcessAlphaMixing U P (s_seq n)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦
        Real.sqrt ((n : ℝ) / b_under n) * natProcessAlphaMixing X P (s_seq n)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (b_under n) ^ (1 + 2 * (1 : ℝ) + 2 * (2 : ℝ)))
        atTop (𝓝 0) := by
  let fX : ℝ → ℝ := gammaPDFReal 2 1
  let g : ℝ → ℝ := uniformPDFReal 0 1
  let fY : ℝ → ℝ := fun y ↦ Real.exp (-y)
  let fY2 : ℕ → ℕ → ℝ → ℝ → ℝ :=
    fun _ _ u v ↦ if 0 < u ∧ 0 < v then Real.exp (-u) * Real.exp (-v) else 0
  have hfX_meas : Measurable fX := measurable_gammaPDFReal 2 1
  have hfX_nn : ∀ u : ℝ, 0 ≤ fX u := gammaPDFReal_nonneg (by norm_num) (by norm_num)
  have hfX_one : (∫ u in Set.Ioi (0 : ℝ), fX u) = 1 :=
    (mem_localHolderDensityClass_iff.mp (gamma21_mem_localHolderDensityClass zero_lt_one
      one_lt_two)).2.2.1
  have hg_meas : Measurable g := assumptionB1_uniform01.hg_meas
  have hg_nn : ∀ u : ℝ, 0 ≤ g u := assumptionB1_uniform01.hg_nonneg
  have hg_one : (∫ u in Set.Ioi (0 : ℝ), g u) = 1 := assumptionB1_uniform01.hg_int_one
  let μX : Measure ℝ :=
    (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (fX t)
  let μU : Measure ℝ :=
    (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (g t)
  have hμX_prob : IsProbabilityMeasure μX := isProbabilityMeasure_withDensity_Ioi hfX_nn hfX_one
  have hμU_prob : IsProbabilityMeasure μU := isProbabilityMeasure_withDensity_Ioi hg_nn hg_one
  let PX : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μX
  let PU : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μU
  let P : Measure ((ℕ → ℝ) × (ℕ → ℝ)) := PX.prod PU
  have hPX_prob : IsProbabilityMeasure PX := inferInstance
  have hPU_prob : IsProbabilityMeasure PU := inferInstance
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let X : ℕ → (ℕ → ℝ) × (ℕ → ℝ) → ℝ := fun j ω ↦ ω.1 j
  let U : ℕ → (ℕ → ℝ) × (ℕ → ℝ) → ℝ := fun j ω ↦ ω.2 j
  have hX_meas : ∀ j : ℕ, Measurable (X j) := fun j ↦ (measurable_pi_apply j).comp measurable_fst
  have hU_meas : ∀ j : ℕ, Measurable (U j) := fun j ↦ (measurable_pi_apply j).comp measurable_snd
  have hX_map : ∀ j : ℕ, P.map (X j) = μX := fun j ↦ by
    rw [show X j = (fun x : ℕ → ℝ ↦ x j) ∘ Prod.fst from rfl,
      ← Measure.map_map (measurable_pi_apply j) measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul, Measure.infinitePi_map_eval]
  have hU_map : ∀ j : ℕ, P.map (U j) = μU := fun j ↦ by
    rw [show U j = (fun u : ℕ → ℝ ↦ u j) ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_pi_apply j) measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, Measure.infinitePi_map_eval]
  have hX_indep : iIndepFun X P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hX_meas,
      show (fun ω j ↦ X j ω) = Prod.fst from rfl, Measure.map_fst_prod, measure_univ, one_smul,
      show (fun i : ℕ ↦ P.map (X i)) = fun _ : ℕ ↦ μX from funext hX_map]
  have hU_indep : iIndepFun U P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hU_meas,
      show (fun ω j ↦ U j ω) = Prod.snd from rfl, Measure.map_snd_prod, measure_univ, one_smul,
      show (fun i : ℕ ↦ P.map (U i)) = fun _ : ℕ ↦ μU from funext hU_map]
  have hX_stat : IsStationaryProcess X P :=
    (isErgodicProcess_of_iIndepFun_identDistrib hX_indep fun j ↦
      ⟨(hX_meas j).aemeasurable, (hX_meas 0).aemeasurable,
        (hX_map j).trans (hX_map 0).symm⟩).isStationaryProcess
  have hU_stat : IsStationaryProcess U P :=
    (isErgodicProcess_of_iIndepFun_identDistrib hU_indep fun j ↦
      ⟨(hU_meas j).aemeasurable, (hU_meas 0).aemeasurable,
        (hU_map j).trans (hU_map 0).symm⟩).isStationaryProcess
  have hXU_indep : IndepFun (fun ω j ↦ X j ω) (fun ω j ↦ U j ω) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    change P.map id = (P.map Prod.fst).prod (P.map Prod.snd)
    rw [Measure.map_id, Measure.map_fst_prod, Measure.map_snd_prod]; simp [P]
  obtain ⟨h_proc, h_mix_zero, _⟩ :=
    iid_witness_of_densities hfX_meas hfX_nn hfX_one hg_meas hg_nn hg_one 0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := h_proc
  let Y : ℕ → (ℕ → ℝ) × (ℕ → ℝ) → ℝ := fun j ω ↦ X j ω * U j ω
  have hY_meas : ∀ j : ℕ, Measurable (Y j) := fun j ↦ (hX_meas j).mul (hU_meas j)
  have hY_stat : IsStationaryProcess Y P :=
    isStationaryProcess_mul_of_indepFun hX_meas hU_meas hX_stat hU_stat hXU_indep
  have hfY_meas : Measurable fY := by dsimp only [fY]; fun_prop
  have hfY_nn : ∀ y : ℝ, 0 ≤ fY y := fun y ↦ (Real.exp_pos (-y)).le
  have hfY_cont : Continuous fY := by dsimp only [fY]; fun_prop
  have hfY_eq : ∀ y : ℝ, 0 < y → fY y = multConv fX g y := fun y hy ↦
    (multConv_gamma21_uniform01 hy).symm
  have hfY_int : (∫ y in Set.Ioi (0 : ℝ), fY y) = 1 := by
    simpa [fY, neg_zero, Real.exp_zero] using integral_Ioi_exp_neg 0
  have hfY_log_bdd : ∀ y : ℝ, 0 < y → y * fY y ≤ 1 := fun y hy ↦
    (exp_neg_mem_unit_and_mul_le hy).2
  have hfY_mc_log_bdd : ∀ y : ℝ, 0 < y → y * multConv fX g y ≤ 1 := fun y hy ↦ by
    rw [← hfY_eq y hy]; exact hfY_log_bdd y hy
  let μY_mc : Measure ℝ :=
    (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦ ENNReal.ofReal (multConv fX g y)
  have hμY_mc_eq : μY_mc =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦ ENNReal.ofReal (fY y) := by
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [hfY_eq y hy]
  have hμY_mc_prob : IsProbabilityMeasure μY_mc := by
    rw [hμY_mc_eq]; exact isProbabilityMeasure_withDensity_Ioi hfY_nn hfY_int
  let μY : Measure ℝ :=
    (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦ ENNReal.ofReal (fY y)
  have hY0_law : P.map (Y 0) = μY := by
    obtain ⟨_, _, h_fin2⟩ :=
      iid_witness_of_densities hfX_meas hfX_nn hfX_one hg_meas hg_nn hg_one 2
    have h_obs_meas : Measurable (fun ω' (i : Fin 2) ↦ X i ω' * U i ω') :=
      Measurable.of_eval fun i ↦ (hX_meas i.1).mul (hU_meas i.1)
    have h_coord0 : P.map (Y 0) =
        (P.map (fun ω (i : Fin 2) ↦ X i ω * U i ω)).map (fun v : Fin 2 → ℝ ↦ v 0) := by
      rw [Measure.map_map (measurable_pi_apply (0 : Fin 2)) h_obs_meas]
      rfl
    have h_eval0 : (Measure.pi fun _ : Fin 2 ↦ μY_mc).map (fun v : Fin 2 → ℝ ↦ v 0) = μY_mc :=
      (measurePreserving_eval (fun _ : Fin 2 ↦ μY_mc) 0).map_eq
    change P.map (Y 0) = μY
    rw [h_coord0]
    have h_fin2' : P.map (fun ω (i : Fin 2) ↦ X i ω * U i ω) =
        Measure.pi fun _ : Fin 2 ↦ μY_mc := h_fin2
    rw [h_fin2', h_eval0, hμY_mc_eq]
  have hY_law : ∀ j : ℕ, P.map (Y j) = μY := fun j ↦ by
    rw [(hY_stat.identDistrib_coord j).map_eq]; exact hY0_law
  have hY_indep : ∀ j k : ℕ, j ≠ k → IndepFun (Y j) (Y k) P := by
    intro j k hjk
    let N : ℕ := max j k + 1
    have hjN : j < N := by omega
    have hkN : k < N := by omega
    obtain ⟨_, _, h_finN⟩ :=
      iid_witness_of_densities hfX_meas hfX_nn hfX_one hg_meas hg_nn hg_one N
    have h_pi_ind : iIndepFun (fun (i : Fin N) (v : Fin N → ℝ) ↦ v i)
        (Measure.pi fun _ : Fin N ↦ μY_mc) :=
      iIndepFun_pi (X := fun (_ : Fin N) (x : ℝ) ↦ x) (fun _ ↦ aemeasurable_id)
    have h_ind_pi := h_pi_ind.indepFun (i := ⟨j, hjN⟩) (j := ⟨k, hkN⟩)
      (fun h ↦ hjk (Fin.mk.inj h))
    have h_obs_meas : Measurable (fun ω' (i : Fin N) ↦ X i ω' * U i ω') :=
      Measurable.of_eval fun i ↦ (hX_meas i.1).mul (hU_meas i.1)
    rw [indepFun_iff_map_prod_eq_prod_map_map (hY_meas j).aemeasurable (hY_meas k).aemeasurable]
    have h_finN' : P.map (fun ω (i : Fin N) ↦ X i ω * U i ω) =
        Measure.pi fun _ : Fin N ↦ μY_mc := h_finN
    have h_prod_map :
        P.map (fun ω ↦ (Y j ω, Y k ω)) =
          (Measure.pi fun _ : Fin N ↦ μY_mc).map
            (fun v : Fin N → ℝ ↦ (v ⟨j, hjN⟩, v ⟨k, hkN⟩)) := by
      rw [← h_finN', Measure.map_map
        ((measurable_pi_apply (⟨j, hjN⟩ : Fin N)).prodMk
          (measurable_pi_apply (⟨k, hkN⟩ : Fin N))) h_obs_meas]
      rfl
    have h_j_map : P.map (Y j) =
        (Measure.pi fun _ : Fin N ↦ μY_mc).map (fun v : Fin N → ℝ ↦ v ⟨j, hjN⟩) := by
      rw [← h_finN', Measure.map_map (measurable_pi_apply (⟨j, hjN⟩ : Fin N)) h_obs_meas]
      rfl
    have h_k_map : P.map (Y k) =
        (Measure.pi fun _ : Fin N ↦ μY_mc).map (fun v : Fin N → ℝ ↦ v ⟨k, hkN⟩) := by
      rw [← h_finN', Measure.map_map (measurable_pi_apply (⟨k, hkN⟩ : Fin N)) h_obs_meas]
      rfl
    rw [h_prod_map, h_j_map, h_k_map]
    exact (indepFun_iff_map_prod_eq_prod_map_map
      (measurable_pi_apply (⟨j, hjN⟩ : Fin N)).aemeasurable
      (measurable_pi_apply (⟨k, hkN⟩ : Fin N)).aemeasurable).mp h_ind_pi
  have hB2 : AssumptionB2 Y P fY2 1 := by
    refine
      { hM := zero_lt_one
        hfY2_meas := fun _ _ ↦ by
          dsimp only [fY2]
          refine Measurable.ite ?_ ?_ measurable_const
          · exact (measurableSet_lt measurable_const measurable_fst).inter
              (measurableSet_lt measurable_const measurable_snd)
          · exact (Real.continuous_exp.comp continuous_fst.neg).measurable.mul
              (Real.continuous_exp.comp continuous_snd.neg).measurable
        hfY2_nonneg := fun _ _ u v ↦ by
          dsimp only [fY2]
          split_ifs
          · exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
          · exact le_rfl
        hfY2_bdd := fun _ _ u v ↦ by
          dsimp only [fY2]
          split_ifs with huv
          · exact (mul_le_mul (exp_neg_mem_unit_and_mul_le huv.1).1
              (exp_neg_mem_unit_and_mul_le huv.2).1 (Real.exp_pos _).le zero_le_one).trans_eq
              (mul_one 1)
          · exact zero_le_one
        hfY2_law := fun j k hjk ↦ ?_ }
    have h_ind := (indepFun_iff_map_prod_eq_prod_map_map
      (hY_meas j).aemeasurable (hY_meas k).aemeasurable).mp (hY_indep j k hjk)
    rw [h_ind, hY_law j, hY_law k]
    dsimp only [μY]
    have hfY_m : Measurable fun y : ℝ ↦ ENNReal.ofReal (fY y) := hfY_meas.ennreal_ofReal
    rw [prod_withDensity hfY_m hfY_m,
      Measure.prod_restrict (Set.Ioi (0 : ℝ)) (Set.Ioi (0 : ℝ)),
      ← withDensity_indicator (measurableSet_Ioi.prod measurableSet_Ioi)]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)
    · have hz' : 0 < z.1 ∧ 0 < z.2 := hz
      simp only [Set.indicator_of_mem hz, fY2, hz', fY]
      exact (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
    · have hz' : ¬ (0 < z.1 ∧ 0 < z.2) := hz
      simp only [Set.indicator_of_notMem hz, fY2, hz', ↓reduceIte, ENNReal.ofReal_zero]
  have hfY2_log : ∀ j k : ℕ, ∀ u v : ℝ, 0 < u → 0 < v → u * v * fY2 j k u v ≤ 1 := by
    intro _ _ u v hu hv
    dsimp only [fY2]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hu, hv⟩ h]
    calc u * v * (Real.exp (-u) * Real.exp (-v))
        = (u * Real.exp (-u)) * (v * Real.exp (-v)) := by ring
      _ ≤ 1 * 1 := mul_le_mul (exp_neg_mem_unit_and_mul_le hu).2
          (exp_neg_mem_unit_and_mul_le hv).2 (by positivity) zero_le_one
      _ = 1 := mul_one 1
  have hX_mix_alg : ∀ k : ℕ, 1 ≤ k →
      natProcessAlphaMixing X P k ≤ 1 * (k : ℝ) ^ (-(2 + (1 : ℝ))) := fun k hk ↦ by
    rw [(h_mix_zero k hk).1]
    positivity
  have hU_mix_alg : ∀ k : ℕ, 1 ≤ k →
      natProcessAlphaMixing U P k ≤ 1 * (k : ℝ) ^ (-(2 + (1 : ℝ))) := fun k hk ↦ by
    rw [(h_mix_zero k hk).2.1]
    positivity
  have hX_mix_geom : ∀ k : ℕ, natProcessAlphaMixing X P k ≤ 1 * (1 / 2 : ℝ) ^ k := fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [pow_zero, mul_one]; exact natProcessAlphaMixing_le_one hX_meas 0
    · rw [(h_mix_zero k hk).1]; positivity
  have hU_mix_geom : ∀ k : ℕ, natProcessAlphaMixing U P k ≤ 1 * (1 / 2 : ℝ) ^ k := fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [pow_zero, mul_one]; exact natProcessAlphaMixing_le_one hU_meas 0
    · rw [(h_mix_zero k hk).2.1]; positivity
  let b_std : ℕ → ℝ := fun n ↦ ((n + 2 : ℕ) : ℝ) ^ (-(1 / 7 : ℝ))
  have hb_std_pos : ∀ n : ℕ, 0 < b_std n := fun n ↦ by dsimp only [b_std]; positivity
  have hb_std_tendsto : Tendsto b_std atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 7 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 7)).comp tendsto_natCast_atTop_atTop
    exact h1.comp (tendsto_add_atTop_nat 2)
  have hb_std_log : Tendsto (fun n : ℕ ↦
      (n : ℝ) * (b_std n) ^ (1 + 2 * (1 : ℝ)) / (Real.log (n : ℝ)) ^ 2) atTop atTop := by
    have hbase := tendsto_nat_rpow_neg_div_log_sq_atTop (by norm_num : (0 : ℝ) < 4 / 7)
    have h_half_le : ∀ᶠ n : ℕ in atTop,
        (1 / 2 : ℝ) * ((n : ℝ) ^ (4 / 7 : ℝ) / (Real.log (n : ℝ)) ^ 2) ≤
          (n : ℝ) * (b_std n) ^ (1 + 2 * (1 : ℝ)) / (Real.log (n : ℝ)) ^ 2 := by
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn2_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have h_n_le : ((n + 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : n + 2 ≤ 2 * n)
      have h_bpow : (b_std n) ^ (1 + 2 * (1 : ℝ)) = ((n + 2 : ℕ) : ℝ) ^ (-(3 / 7 : ℝ)) := by
        dsimp only [b_std]
        rw [← Real.rpow_mul hn2_pos.le]
        congr 1; norm_num
      have h_rpow_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (-(3 / 7 : ℝ)) ≤
          ((n + 2 : ℕ) : ℝ) ^ (-(3 / 7 : ℝ)) := by
        have h1 : ((n + 2 : ℕ) : ℝ) ^ (3 / 7 : ℝ) ≤ (2 * (n : ℝ)) ^ (3 / 7 : ℝ) :=
          Real.rpow_le_rpow hn2_pos.le h_n_le (by norm_num)
        have h2 : (2 * (n : ℝ)) ^ (3 / 7 : ℝ) ≤ 2 * (n : ℝ) ^ (3 / 7 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) hn_pos.le]
          have h2le : (2 : ℝ) ^ (3 / 7 : ℝ) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          rw [Real.rpow_one] at h2le
          exact mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg hn_pos.le _)
        have h3 := inv_anti₀ (Real.rpow_pos_of_pos hn2_pos (3 / 7 : ℝ)) (h1.trans h2)
        rw [mul_inv, ← Real.rpow_neg hn2_pos.le, ← Real.rpow_neg hn_pos.le] at h3
        simpa only [one_div] using h3
      have h_num_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (4 / 7 : ℝ) ≤
          (n : ℝ) * (b_std n) ^ (1 + 2 * (1 : ℝ)) := by
        have hpow_comb : (n : ℝ) * ((1 / 2 : ℝ) * (n : ℝ) ^ (-(3 / 7 : ℝ))) =
            (1 / 2 : ℝ) * (n : ℝ) ^ (4 / 7 : ℝ) := by
          rw [mul_left_comm]
          conv_lhs => rhs; lhs; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn_pos]
          congr 2; norm_num
        rw [h_bpow, ← hpow_comb]
        exact mul_le_mul_of_nonneg_left h_rpow_ge hn_pos.le
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right h_num_ge (sq_nonneg _)
    exact tendsto_atTop_mono' atTop h_half_le (hbase.const_mul_atTop (by norm_num))
  let b_under : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(1 / 5 : ℝ))
  have hb_under_ev : ∀ᶠ n : ℕ in atTop,
      b_under n = 1 * (n : ℝ) ^ (-(1 / 5 : ℝ)) * (Real.log (n : ℝ)) ^ (0 : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    simp [b_under]
  have hb_under_pos : ∀ n : ℕ, 0 < (if n = 0 then (1 : ℝ) else b_under n) := fun n ↦ by
    split_ifs with hn
    · exact zero_lt_one
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      dsimp only [b_under]; positivity
  let b_u : ℕ → ℝ := fun n ↦ if n = 0 then 1 else b_under n
  have hbu_ev : ∀ᶠ n : ℕ in atTop,
      b_u n = 1 * (n : ℝ) ^ (-(1 / 5 : ℝ)) * (Real.log (n : ℝ)) ^ (0 : ℝ) := by
    filter_upwards [eventually_ge_atTop 2, hb_under_ev] with n hn h1
    simp [b_u, show n ≠ 0 by omega, h1]
  have hbu_tendsto : Tendsto b_u atTop (𝓝 0) :=
    tendsto_bandwidth_zero_of_log_power zero_lt_one hbu_ev (Or.inl (by norm_num))
  obtain ⟨s_seq, hnb_inf, hs_inf, hs_o, h_gap_lim⟩ :=
    exists_gapSeq_of_algebraicMixing (κ := 1) (δ := 1) (C_α := 1) (C_b := 1)
      (ω₁ := 1 / 5) (ω₂ := 0) zero_lt_one zero_lt_one zero_lt_one zero_lt_one
      (Or.inl (by norm_num)) hb_under_pos hbu_ev
  have hU_mix_s : Tendsto (fun n : ℕ ↦
      Real.sqrt ((n : ℝ) / b_u n) * natProcessAlphaMixing U P (s_seq n)) atTop (𝓝 0) :=
    tendsto_sqrt_div_mul_alphaMixing_of_algebraic hs_inf hU_mix_alg h_gap_lim
  have hX_mix_s : Tendsto (fun n : ℕ ↦
      Real.sqrt ((n : ℝ) / b_u n) * natProcessAlphaMixing X P (s_seq n)) atTop (𝓝 0) :=
    tendsto_sqrt_div_mul_alphaMixing_of_algebraic hs_inf hX_mix_alg h_gap_lim
  have hbu_under : Tendsto (fun n : ℕ ↦
      (n : ℝ) * (b_u n) ^ (1 + 2 * (1 : ℝ) + 2 * (2 : ℝ))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(2 / 5 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp tendsto_natCast_atTop_atTop
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    simp only [b_u, show n ≠ 0 by omega, ↓reduceIte, b_under]
    rw [← Real.rpow_mul hn_pos.le]
    conv_rhs => lhs; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]
    congr 1; norm_num
  exact ⟨(ℕ → ℝ) × (ℕ → ℝ), inferInstance, P, hP_prob,
    witnessKernel, g, fX, fY, fY2, X, U, b_std, b_u, s_seq, rfl, rfl, rfl,
    witnessKernel_assumptionA, assumptionB1_uniform01, witnessKernel_fourier_deriv_L2,
    by norm_num, fun x hx r hr ↦ gamma21_mem_localHolderDensityClass hx hr,
    hfY_eq, hfY_meas, hfY_nn, hfY_int, hfY_cont, hfY_log_bdd, hfY_mc_log_bdd,
    hX_meas, hU_meas, hX_stat, hU_stat, hXU_indep, hB2, hfY2_log, hY0_law,
    hX_mix_alg, hU_mix_alg, hX_mix_geom, hU_mix_geom,
    hb_std_pos, hb_std_tendsto, hb_std_log,
    hb_under_pos, hbu_tendsto, hnb_inf, hs_inf, hs_o, hU_mix_s, hX_mix_s, hbu_under⟩

/-- Unconditional joint non-vacuity instantiation of all headline theorems in `arXiv:2403.13410`:
Theorem 3.1 (exact bias formula and uniform local Hölder bias rate), Theorem 3.2 (asymptotic
variance $\liminf$/$\limsup$ sandwich), Theorem 3.3 (almost sure convergence), Theorem 4.1
(characteristic-function and subsequence Gaussian CLT), Corollary 4.1 (true-density centered CLT),
Theorem 4.2 (minimax MSE upper bound), and Theorem 4.3 (minimax MSE lower bound). -/
theorem witness_all_main_theorems_nonvacuous :
    (∃ C_bias > 0, ∀ b : ℝ, 0 < b → b ≤ Real.log 2 →
      |(∫ u in (-1 : ℝ)..1,
        Real.exp (-b * u) * gammaPDFReal 2 1 (1 * Real.exp (-b * u)) * witnessKernel u) -
          gammaPDFReal 2 1 1| ≤ C_bias * b ^ (2 : ℝ)) ∧
    (∃ σ₁_sq σ₂_sq : ℝ, 0 ≤ σ₁_sq ∧ σ₁_sq ≤ σ₂_sq) ∧
    (∃ C_mse > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      0 ≤ C_mse * (n : ℝ) ^ (-(2 * (2 : ℝ) / (1 + 2 * (1 : ℝ) + 2 * (2 : ℝ))))) ∧
    (∃ C_low > 0, ∀ n : ℕ, 1 ≤ n →
      ENNReal.ofReal (C_low * (n : ℝ) ^ (-(2 * (2 : ℝ) / (1 + 2 * (1 : ℝ) + 2 * (2 : ℝ))))) ≤
        ⨅ (f_hat : {f : (Fin n → ℝ) → ℝ // Measurable f}),
          ⨆ (M : {M : Σ (Ω : Type) (_ : MeasurableSpace Ω),
              Measure Ω × (ℕ → Ω → ℝ) × (ℕ → Ω → ℝ) × (ℝ → ℝ) //
              let _ := M.2.1
              M.2.2.2.2.2 ∈ localHolderDensityClass 1 2 2 2 ∧
              IsAlphaMixingMultErrorProcess M.2.2.1 M.2.2.2.1 M.2.2.2.2.1
                M.2.2.2.2.2 (uniformPDFReal 0 1)}),
            let _ := M.1.2.1
            ∫⁻ ω, ENNReal.ofReal
              ((f_hat.1 (fun i : Fin n ↦ M.1.2.2.2.1 i.1 ω * M.1.2.2.2.2.1 i.1 ω) -
                M.1.2.2.2.2.2 1) ^ 2) ∂M.1.2.2.1) := by
  obtain ⟨Ω, mΩ, P, hP, K, g, fX, fY, fY2, X, U, b_std, b_u, s_seq, hK_eq, _hg_eq, hfX_eq,
    hA, hB1, hKft_deriv_L2, hκ_half, hfX_cls_all, hfY_eq, hfY_meas, hfY_nn, hfY_int, hfY_cont,
    hfY_log_bdd, hfY_mc_log_bdd, hX_meas, hU_meas, hX_stat, hU_stat, hXU_indep, hB2, hfY2_log,
    hY0_law, hX_mix_alg, hU_mix_alg, hX_mix_geom, hU_mix_geom, hb_std_pos, hb_std_tendsto,
    hb_std_log, hbu_pos, hbu_tendsto, hnb_inf, hs_inf, hs_o, hU_mix_s, hX_mix_s, hbu_under⟩ :=
    witness_joint_stationary_multError_model
  let Y : ℕ → Ω → ℝ := fun j ω ↦ X j ω * U j ω
  have hY_meas : ∀ j : ℕ, Measurable (Y j) := fun j ↦ (hX_meas j).mul (hU_meas j)
  have hY_stat : IsStationaryProcess Y P :=
    isStationaryProcess_mul_of_indepFun hX_meas hU_meas hX_stat hU_stat hXU_indep
  have hY_law : ∀ j : ℕ, P.map (Y j) =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦ ENNReal.ofReal (multConv fX g y) :=
    fun j ↦ by
      rw [(hY_stat.identDistrib_coord j).map_eq, hY0_law]
      refine withDensity_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [hfY_eq y hy]
  have hfX_cls := hfX_cls_all 1 zero_lt_one 2 one_lt_two
  obtain ⟨hfX_meas, hfX_nn, hfX_one, _, _, _⟩ := mem_localHolderDensityClass_iff.mp hfX_cls
  have hm_ord : strictFloor (2 : ℝ) + 1 ≤ 2 := by
    rw [strictFloor_def, show Nat.ceil (2 : ℝ) = 2 by exact_mod_cast Nat.ceil_natCast 2]
  obtain ⟨C_bias, hCbias_pos, hbias_bound⟩ :=
    bias_upper_bound (Ω := Ω) (P := P) hA hB1 zero_lt_one one_lt_two zero_lt_two zero_lt_two
      hm_ord le_rfl
  have hbias_witness : ∃ C_bias > 0, ∀ b : ℝ, 0 < b → b ≤ Real.log 2 →
      |(∫ u in (-1 : ℝ)..1,
        Real.exp (-b * u) * gammaPDFReal 2 1 (1 * Real.exp (-b * u)) * witnessKernel u) -
          gammaPDFReal 2 1 1| ≤ C_bias * b ^ (2 : ℝ) := by
    obtain ⟨M₀, hM₀_pos, hM₀_bdd⟩ :=
      localHolderDensityClass_uniform_bound zero_lt_one one_lt_two zero_lt_two zero_lt_two
    refine ⟨C_bias, hCbias_pos, fun b hb hbr ↦ ?_⟩
    have hexp := expectation_mellinDeconvEstimator_eq (Ω := Ω) (P := P) hA hB1 hfX_meas hfX_nn
      hfX_one hb (Y := Y) (n := 1) le_rfl (fun j _ ↦ hY_meas j) (fun j _ ↦ hY_law j) zero_lt_one
    let S : Set ℝ := {e : ℝ | ∃ (fX' : ℝ → ℝ) (Y' : ℕ → Ω → ℝ),
      fX' ∈ localHolderDensityClass 1 2 2 2 ∧
      (∀ j < 1, Measurable (Y' j)) ∧
      (∀ j < 1, P.map (Y' j) =
        (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦
          ENNReal.ofReal (multConv fX' g y)) ∧
      e = |∫ ω, realMellinDeconvEstimator K g b Y' 1 1 ω ∂P - fX' 1|}
    have hbdd_S : BddAbove S := by
      refine ⟨2 * M₀ * (∫ u in (-1 : ℝ)..1, |K u|) + M₀, ?_⟩
      rintro e ⟨fX', Y', hfX', hY', hY'law, rfl⟩
      obtain ⟨hfX'_m, hfX'_nn, hfX'_one, _, _, _⟩ := mem_localHolderDensityClass_iff.mp hfX'
      rw [expectation_mellinDeconvEstimator_eq (Ω := Ω) (P := P) hA hB1 hfX'_m hfX'_nn
        hfX'_one hb (Y := Y') (n := 1) le_rfl hY' hY'law zero_lt_one]
      have h1_mem : (1 : ℝ) ∈ Set.Icc ((2 : ℝ)⁻¹ * 1) (2 * 1) := by norm_num
      have hfX'_1_le : |fX' 1| ≤ M₀ := by
        rw [abs_of_nonneg (hfX'_nn 1)]
        exact hM₀_bdd fX' hfX' 1 h1_mem
      have hint_K : IntegrableOn K (Set.Ioc (-1 : ℝ) 1) volume :=
        (integrable_kernel_of_assumptionA hA).integrableOn
      have hint_absK : IntegrableOn (fun u : ℝ ↦ 2 * M₀ * |K u|) (Set.Ioc (-1 : ℝ) 1) volume :=
        hint_K.abs.const_mul (2 * M₀)
      have h_int_abs :
          |∫ u in (-1 : ℝ)..1, Real.exp (-b * u) * fX' (1 * Real.exp (-b * u)) * K u| ≤
            2 * M₀ * ∫ u in (-1 : ℝ)..1, |K u| := by
        rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        have h_cm :
            (2 * M₀ * ∫ u in Set.Ioc (-1 : ℝ) 1, |K u|) =
              ∫ u in Set.Ioc (-1 : ℝ) 1, 2 * M₀ * |K u| := by
          rw [integral_const_mul (2 * M₀) (fun u ↦ |K u|)]
        rw [h_cm]
        have h_norm_le :
            ‖∫ u in Set.Ioc (-1 : ℝ) 1,
              Real.exp (-b * u) * fX' (1 * Real.exp (-b * u)) * K u‖ ≤
              ∫ u in Set.Ioc (-1 : ℝ) 1,
                ‖Real.exp (-b * u) * fX' (1 * Real.exp (-b * u)) * K u‖ :=
          norm_integral_le_integral_norm _
        have hmem_top : MemLp
            (fun u : ℝ ↦ Real.exp (-b * u) * fX' (1 * Real.exp (-b * u)))
            ⊤ (volume.restrict (Set.Ioc (-1 : ℝ) 1)) := by
          refine memLp_top_of_bound ?_ (2 * M₀) ?_
          · have hexp_m : Measurable (fun u : ℝ ↦ Real.exp (-b * u)) :=
              (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
            exact (hexp_m.mul (hfX'_m.comp (continuous_const.mul
              (Real.continuous_exp.comp
                (continuous_const.mul continuous_id))).measurable)).aestronglyMeasurable
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
            have he1 : (2 : ℝ)⁻¹ * 1 ≤ Real.exp (-(b * u)) := by
              rw [mul_one]
              exact (by rw [Real.exp_neg, Real.exp_log (by norm_num)] :
                (2 : ℝ)⁻¹ = Real.exp (-Real.log 2)) ▸
                Real.exp_le_exp.mpr (by nlinarith [hu.1, hu.2])
            have he2 : Real.exp (-(b * u)) ≤ 2 * 1 := by
              rw [mul_one]
              exact (Real.exp_le_exp.mpr (by nlinarith [hu.1, hu.2])).trans_eq
                (Real.exp_log (by norm_num))
            have hmem' : 1 * Real.exp (-b * u) ∈ Set.Icc ((2 : ℝ)⁻¹ * 1) (2 * 1) := by
              rw [neg_mul, one_mul]; exact ⟨he1, he2⟩
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
              abs_of_nonneg (hfX'_nn _)]
            have he2' : Real.exp (-b * u) ≤ 2 := by rw [neg_mul]; linarith
            exact mul_le_mul he2' (hM₀_bdd fX' hfX' _ hmem') (hfX'_nn _) (by norm_num)
        have hint_norm_prod :
            IntegrableOn (fun u : ℝ ↦ ‖Real.exp (-b * u) * fX' (1 * Real.exp (-b * u)) * K u‖)
              (Set.Ioc (-1 : ℝ) 1) volume := by
          have hp := (hint_K.mul_of_top_left hmem_top).congr
            (Filter.Eventually.of_forall fun u ↦ by
              change K u * (Real.exp (-b * u) * fX' (1 * Real.exp (-b * u))) =
                Real.exp (-b * u) * fX' (1 * Real.exp (-b * u)) * K u
              ring)
          exact hp.norm
        have h_mono :
            (∫ u in Set.Ioc (-1 : ℝ) 1,
              ‖Real.exp (-b * u) * fX' (1 * Real.exp (-b * u)) * K u‖) ≤
              ∫ u in Set.Ioc (-1 : ℝ) 1, 2 * M₀ * |K u| := by
          refine setIntegral_mono_on hint_norm_prod hint_absK measurableSet_Ioc fun u hu ↦ ?_
          have he1 : (2 : ℝ)⁻¹ * 1 ≤ Real.exp (-(b * u)) := by
            rw [mul_one]
            exact (by rw [Real.exp_neg, Real.exp_log (by norm_num)] :
              (2 : ℝ)⁻¹ = Real.exp (-Real.log 2)) ▸
              Real.exp_le_exp.mpr (by nlinarith [hu.1, hu.2])
          have he2 : Real.exp (-(b * u)) ≤ 2 * 1 := by
            rw [mul_one]
            exact (Real.exp_le_exp.mpr (by nlinarith [hu.1, hu.2])).trans_eq
              (Real.exp_log (by norm_num))
          have hmem' : 1 * Real.exp (-b * u) ∈ Set.Icc ((2 : ℝ)⁻¹ * 1) (2 * 1) := by
            rw [neg_mul, one_mul]; exact ⟨he1, he2⟩
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_nonneg (hfX'_nn _), neg_mul, mul_comm (2 * M₀) |K u|]
          have he2' : Real.exp (-(b * u)) ≤ 2 := by linarith
          have hmul := mul_le_mul he2'
            (hM₀_bdd fX' hfX' (1 * Real.exp (-b * u)) hmem') (hfX'_nn _) (by norm_num)
          rw [neg_mul] at hmul
          exact (mul_le_mul_of_nonneg_right hmul (abs_nonneg (K u))).trans_eq (mul_comm _ _)
        exact h_norm_le.trans h_mono
      exact (abs_sub _ _).trans (add_le_add h_int_abs hfX'_1_le)
    have hmem : |∫ ω, realMellinDeconvEstimator K g b Y 1 1 ω ∂P - fX 1| ∈ S :=
      ⟨fX, Y, hfX_cls, (fun j _ ↦ hY_meas j), (fun j _ ↦ hY_law j), rfl⟩
    have hle := (le_csSup hbdd_S hmem).trans (hbias_bound b hb hbr)
    rw [hexp, hfX_eq, hK_eq] at hle
    exact hle
  obtain ⟨hvar_li, hvar_ls, hσ_le, hσ1_lb, hσ2_ub, hC1_pos, hC1_le⟩ :=
    variance_liminf_limsup hA hB1 hKft_deriv_L2 hκ_half hX_meas hU_meas hX_stat hU_stat hXU_indep
      hB2 hfY_meas hfY_nn hfY_int hfY_log_bdd hfY2_log hY0_law zero_lt_one zero_lt_one
      hX_mix_alg hU_mix_alg hb_std_pos hb_std_tendsto zero_lt_one hfY_cont.continuousAt
  have _as_tendsto :=
    tendsto_ae_mellinDeconvEstimator hA hB1 zero_lt_one one_lt_two zero_lt_two zero_lt_two hm_ord
      hfX_cls hfY_mc_log_bdd hX_meas hU_meas hX_stat hU_stat hXU_indep
      (by
        rw [hY0_law]
        refine withDensity_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        rw [hfY_eq y hy])
      zero_lt_one (by norm_num) (by norm_num) hX_mix_geom hU_mix_geom hb_std_pos hb_std_tendsto
      hb_std_log
  obtain ⟨hσ1_nn_est, hσ_le_est, _, _, _⟩ :=
    asymptotic_normality_estimator hA hB1 hKft_deriv_L2 hκ_half hX_meas hU_meas hX_stat hU_stat
      hXU_indep hB2 hfY_meas hfY_nn hfY_int hfY_log_bdd hfY2_log hY0_law zero_lt_one zero_lt_one
      hX_mix_alg hU_mix_alg hbu_pos hbu_tendsto hnb_inf hs_inf hs_o hU_mix_s hX_mix_s
      zero_lt_one hfY_cont.continuousAt
  obtain ⟨hσ1_nn_true, hσ_le_true, _, _, _⟩ :=
    asymptotic_normality_centered_true hA hB1 hKft_deriv_L2 hκ_half hX_meas hU_meas hX_stat hU_stat
      hXU_indep hB2 hfY_meas hfY_nn hfY_int hfY_log_bdd hfY2_log hY0_law zero_lt_one zero_lt_one
      hX_mix_alg hU_mix_alg hbu_pos hbu_tendsto hnb_inf hs_inf hs_o hU_mix_s hX_mix_s
      zero_lt_one hfY_cont.continuousAt one_lt_two zero_lt_two zero_lt_two hm_ord hfX_cls
      hfY_eq hbu_under
  obtain ⟨C_mse, hCmse_pos, N₀, hN₀, hmse_ub⟩ :=
    minimax_mse_upper_bound hA hB1 hKft_deriv_L2 hκ_half zero_lt_one one_lt_two zero_lt_two
      zero_lt_two hm_ord zero_lt_one zero_lt_one zero_lt_one zero_lt_one 1 zero_lt_one
  obtain ⟨C_low, hClow_pos, hmse_lb⟩ :=
    minimax_mse_lower_bound assumptionB1_uniform01 zero_lt_one one_lt_two zero_lt_two zero_lt_two
  refine ⟨hbias_witness, ⟨_, _, hσ1_nn_true, hσ_le_true⟩,
    ⟨C_mse, hCmse_pos, N₀, hN₀, fun n hn ↦ ?_⟩,
    ⟨C_low, hClow_pos, hmse_lb⟩⟩
  exact mul_nonneg hCmse_pos.le (Real.rpow_nonneg (Nat.cast_nonneg n) _)

end JointWitnesses

end Papers.arxiv_2403_13410
