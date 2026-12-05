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

public import Papers.arxiv_2403_13410.BernsteinMixing
public import Papers.arxiv_2403_13410.Bias
public import Papers.arxiv_2403_13410.ConvolutionAndMixing

import PaperLib.Analysis.MellinTransform.Convolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Centered Mellin Summands and Almost Sure Convergence

This module establishes uniform sup-norm and $L^2$ second-moment bounds for the centered Mellin
summands $Z_j(\omega)$ and deduces almost sure consistency of the Mellin deconvolution density
estimator $\widehat{f}_n(x)$ (Theorem 3.3, `\label{th: converge-a.s-estimators}`) from the
geometrically $\alpha$-mixing Bernstein inequality (`bernstein_geom_alpha_mixing_complex`), the
uniform local Hölder bias rate (`bias_upper_bound`), and the Borel–Cantelli lemma.

## Main declarations

- `Papers.«arxiv-2403.13410».centeredSummand`: centered complex summand $Z_j(\omega)$ in the
  stochastic fluctuation decomposition $\widehat{f}_n(x) - \mathbb{E}[\widehat{f}_n(x)] =
  (n b_n^{1+\kappa})^{-1} \sum_{j=0}^{n-1} Z_j$.
- `Papers.«arxiv-2403.13410».norm_centeredSummand_le`: uniform sup-norm bound
  $\|Z_j(\omega)\| \le (\pi c x)^{-1} \int (1 + |u|)^\kappa \|K^{ft}(u)\|\,du$.
- `Papers.«arxiv-2403.13410».expectation_norm_sq_centeredSummand_le`: Plancherel second-moment
  bound $\mathbb{E}\|Z_0\|^2 \le C b$.
- `Papers.«arxiv-2403.13410».localHolderDensityClass_uniform_bound`: uniform pointwise bound
  on $[r^{-1}x, rx]$ for densities in $\mathcal{F}_{x,r}(A, s)$.
- `Papers.«arxiv-2403.13410».tendsto_ae_mellinDeconvEstimator`: almost sure convergence
  $\widehat{f}_n(x) \to f_X(x)$ (Theorem 3.3, `\label{th: converge-a.s-estimators}`).

## Source correspondence

- `main.tex` (`arXiv:2403.13410`): Section 3.3 (Theorem 3.3,
  `\label{th: converge-a.s-estimators}`) and Section 5.2 (`eq:663`–`eq:706`).

## Formalization notes

- In Lemma 2 (`\label{lem2}`) and Theorem 3.3 (`\label{th: converge-a.s-estimators}`), big-block /
  small-block coupling for a geometrically $\alpha$-mixing sequence ($\alpha(k) \le a\rho^k$)
  introduces a logarithmic block-length factor $\log(n + 2)$ in the Bernstein denominator together
  with an algebraic mixing-lag remainder $O((n + 2)^{-3})$; accordingly, Theorem 3.3 assumes
  $n b_n^{1 + 2\kappa} / (\log n)^2 \to \infty$ (rather than $n b_n^{1 + 2\kappa} \to \infty$) to
  ensure Borel–Cantelli summability of the tail probabilities, and requires bounded log-density
  $y f_Y(y) \le M_Y$ on $(0, \infty)$; see `Papers/arxiv-2403.13410/README.md`.
-/

public section

namespace Papers.arxiv_2403_13410

open MeasureTheory Complex Filter ProbabilityTheory
open PaperLib PaperLib.ProbabilityTheory
open scoped Topology ENNReal FourierTransform

section AlmostSureConsistency

/-- Centered complex summand $Z_j(\omega) = \frac{1}{2\pi} \int_{-\infty}^{+\infty}
x^{-1 - ip} \frac{b^{1 + \kappa} K^{ft}(p b)}{g^{mt}(p)}
(Y_j(\omega)^{ip} - \mathbb{E}[Y_j^{ip}])\,dp$
from the proof of Theorem 3.3 (`\label{th: converge-a.s-estimators}`). -/
noncomputable def centeredSummand {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (K g : ℝ → ℝ) (κ b x : ℝ) (Y : ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ p : ℝ, (x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I) *
      ((b : ℂ) ^ ((1 : ℂ) + (κ : ℂ)) * kernelFourier K (p * b) / mellinOne g p) *
      ((Y j ω : ℂ) ^ ((p : ℂ) * I) - ∫ ω', (Y j ω' : ℂ) ^ ((p : ℂ) * I) ∂P)

lemma centeredSummand_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (K g : ℝ → ℝ) (κ b x : ℝ) (Y : ℕ → Ω → ℝ) (j : ℕ) :
    centeredSummand P K g κ b x Y j = fun ω ↦
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ p : ℝ, (x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I) *
          ((b : ℂ) ^ ((1 : ℂ) + (κ : ℂ)) * kernelFourier K (p * b) / mellinOne g p) *
          ((Y j ω : ℂ) ^ ((p : ℂ) * I) - ∫ ω', (Y j ω' : ℂ) ^ ((p : ℂ) * I) ∂P) := by
  rfl

@[simp]
lemma centeredSummand_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (K g : ℝ → ℝ) (κ b x : ℝ) (Y : ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) :
    centeredSummand P K g κ b x Y j ω =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ p : ℝ, (x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I) *
          ((b : ℂ) ^ ((1 : ℂ) + (κ : ℂ)) * kernelFourier K (p * b) / mellinOne g p) *
          ((Y j ω : ℂ) ^ ((p : ℂ) * I) - ∫ ω', (Y j ω' : ℂ) ^ ((p : ℂ) * I) ∂P) := by
  rfl

private lemma norm_kernelFourier_div_mellinOne_le {K g : ℝ → ℝ} {κ c C D b : ℝ}
    (hκ : 0 < κ) (hB1 : AssumptionB1 g κ c C D) (hb0 : 0 < b) (hb1 : b ≤ 1) (p : ℝ) :
    ‖(b : ℂ) ^ (κ : ℂ) * kernelFourier K (p * b) / mellinOne g p‖ ≤
      c⁻¹ * ((1 + |p * b|) ^ κ * ‖kernelFourier K (p * b)‖) := by
  have hc := hB1.hc
  have hb_norm : ‖(b : ℂ) ^ (κ : ℂ)‖ = b ^ κ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hb0]; simp
  have hg_inv : ‖mellinOne g p‖⁻¹ ≤ c⁻¹ * (1 + |p|) ^ κ := by
    calc ‖mellinOne g p‖⁻¹ ≤ (c * (1 + |p|) ^ (-κ))⁻¹ :=
          inv_anti₀ (by positivity) (hB1.hg_lower p)
      _ = c⁻¹ * (1 + |p|) ^ κ := by rw [mul_inv, ← Real.rpow_neg (by positivity), neg_neg]
  have hb_scale : b ^ κ * (1 + |p|) ^ κ ≤ (1 + |p * b|) ^ κ := by
    rw [← Real.mul_rpow hb0.le (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ hκ.le
    calc b * (1 + |p|) = b + |p * b| := by rw [abs_mul, abs_of_pos hb0]; ring
      _ ≤ 1 + |p * b| := by linarith
  rw [norm_div, norm_mul, hb_norm, div_eq_mul_inv]
  calc b ^ κ * ‖kernelFourier K (p * b)‖ * ‖mellinOne g p‖⁻¹
      ≤ b ^ κ * ‖kernelFourier K (p * b)‖ * (c⁻¹ * (1 + |p|) ^ κ) := by gcongr
    _ = c⁻¹ * ((b ^ κ * (1 + |p|) ^ κ) * ‖kernelFourier K (p * b)‖) := by ring
    _ ≤ c⁻¹ * ((1 + |p * b|) ^ κ * ‖kernelFourier K (p * b)‖) := by gcongr

private lemma norm_cpow_mul_I_eq_one {y : ℝ} (hy : 0 < y) (p : ℝ) :
    ‖(y : ℂ) ^ ((p : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]; simp

private lemma norm_integral_cpow_mul_I_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : ∀ ω, 0 < Y ω) (p : ℝ) :
    ‖∫ ω', (Y ω' : ℂ) ^ ((p : ℂ) * I) ∂P‖ ≤ 1 := by
  calc ‖∫ ω', (Y ω' : ℂ) ^ ((p : ℂ) * I) ∂P‖
      ≤ ∫ ω', ‖(Y ω' : ℂ) ^ ((p : ℂ) * I)‖ ∂P := norm_integral_le_integral_norm _
    _ = 1 := by simp [norm_cpow_mul_I_eq_one (hY _) p]

private lemma cpow_one_add_mul_kernelFourier_div_eq {b κ : ℝ} (hb0 : 0 < b) (K g : ℝ → ℝ) (p : ℝ) :
    (b : ℂ) ^ ((1 : ℂ) + (κ : ℂ)) * kernelFourier K (p * b) / mellinOne g p =
      (b : ℂ) * ((b : ℂ) ^ (κ : ℂ) * kernelFourier K (p * b) / mellinOne g p) := by
  rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hb0.ne'), Complex.cpow_one]; ring

private lemma integral_norm_sq_fourier_eq {Φ : ℝ → ℂ} (hΦ_int : Integrable Φ volume)
    (hΦ_sq : Integrable (fun u : ℝ ↦ ‖Φ u‖ ^ 2) volume) :
    (∫ w : ℝ, ‖𝓕 Φ w‖ ^ 2) = ∫ u : ℝ, ‖Φ u‖ ^ 2 := by
  have hΦ_mem : MemLp Φ 2 volume :=
    (memLp_two_iff_integrable_sq_norm hΦ_int.aestronglyMeasurable).mpr hΦ_sq
  have hF_mem : MemLp (𝓕 Φ) 2 volume := hΦ_int.memLp_fourier_two hΦ_mem
  have hF_sq : Integrable (fun w : ℝ ↦ ‖𝓕 Φ w‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hF_mem.aestronglyMeasurable).mp hF_mem
  have hpl := hΦ_int.eLpNorm_fourier_two_eq hΦ_mem
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) (by norm_num)
      hF_mem.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) (by norm_num)
      hΦ_int.aestronglyMeasurable] at hpl
  simp only [ENNReal.toReal_ofNat, one_div] at hpl
  have hpow := congrArg (fun z : ℝ≥0∞ ↦ z ^ (2 : ℝ)) hpl
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num),
    ENNReal.rpow_one, ENNReal.rpow_one] at hpow
  have hconv : ∀ (f : ℝ → ℂ), Integrable (fun x : ℝ ↦ ‖f x‖ ^ 2) volume →
      (∫⁻ x : ℝ, ‖f x‖ₑ ^ (2 : ℝ)) = ENNReal.ofReal (∫ x : ℝ, ‖f x‖ ^ 2) := fun f hf ↦ by
    have h1 := ofReal_integral_norm_eq_lintegral_eNorm hf
    simp_rw [Real.norm_of_nonneg (sq_nonneg _), Real.eNorm_of_nonneg (sq_nonneg _)] at h1
    rw [h1]; refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (f x)) (by norm_num)]; norm_num
  rw [hconv _ hF_sq, hconv _ hΦ_sq] at hpow
  exact (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp hpow

private lemma continuous_fourier_of_integrable {Φ : ℝ → ℂ} (hΦ_int : Integrable Φ volume) :
    Continuous (𝓕 Φ) := by
  rw [show 𝓕 Φ = fun w ↦ ∫ v : ℝ, Complex.exp ((↑(-2 * Real.pi * inner ℝ v w) * I)) • Φ v from
    funext fun w ↦ Real.fourier_eq' Φ w]
  refine continuous_of_dominated (bound := fun v ↦ ‖Φ v‖) (fun w ↦ by fun_prop)
    (fun w ↦ .of_forall fun v ↦ ?_) hΦ_int.norm (.of_forall fun v ↦ by fun_prop)
  rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

private noncomputable def mellinKernelPref (K g : ℝ → ℝ) (κ b x p : ℝ) : ℂ :=
  (x : ℂ) ^ (-(p : ℂ) * I) *
    ((b : ℂ) ^ ((1 : ℂ) + (κ : ℂ)) * kernelFourier K (p * b) / mellinOne g p)

private lemma measurable_mellinKernelPref {K g : ℝ → ℝ} {m : ℕ} {κ c C D b x : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D) (hx : 0 < x) :
    Measurable (mellinKernelPref K g κ b x) := by
  have h1 : Measurable (fun p : ℝ ↦ (x : ℂ) ^ (-(p : ℂ) * I)) := by
    rw [show (fun p : ℝ ↦ (x : ℂ) ^ (-(p : ℂ) * I)) =
        fun p : ℝ ↦ Complex.exp (Complex.log (x : ℂ) * (-(p : ℂ) * I)) from
      funext fun p ↦ Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne') _]
    fun_prop
  exact h1.mul ((measurable_const.mul ((continuous_kernelFourier
    (integrable_kernel_of_assumptionA hA)).measurable.comp
      (measurable_id.mul measurable_const))).div hB1.hg_diff.continuous.measurable)

private lemma norm_mellinKernelPref_le {K g : ℝ → ℝ} {κ c C D b x : ℝ}
    (hκ : 0 < κ) (hB1 : AssumptionB1 g κ c C D) (hb0 : 0 < b) (hb1 : b ≤ 1) (hx : 0 < x)
    (p : ℝ) : ‖mellinKernelPref K g κ b x p‖ ≤
      c⁻¹ * b * ((1 + |p * b|) ^ κ * ‖kernelFourier K (p * b)‖) := by
  dsimp only [mellinKernelPref]
  rw [norm_mul, show ‖(x : ℂ) ^ (-(p : ℂ) * I)‖ = 1 by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp,
    one_mul, cpow_one_add_mul_kernelFourier_div_eq hb0, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hb0.le]
  have hmid := norm_kernelFourier_div_mellinOne_le (K := K) hκ hB1 hb0 hb1 p
  calc b * ‖(b : ℂ) ^ (κ : ℂ) * kernelFourier K (p * b) / mellinOne g p‖
      ≤ b * (c⁻¹ * ((1 + |p * b|) ^ κ * ‖kernelFourier K (p * b)‖)) := by gcongr
    _ = _ := by ring

private lemma integrable_mellinKernel_slice {K g : ℝ → ℝ} {m : ℕ} {κ c C D b x : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D)
    (hb0 : 0 < b) (hb1 : b ≤ 1) (hx : 0 < x)
    {z : ℝ → ℂ} (hz_meas : Measurable z) (hz_bdd : ∀ p : ℝ, ‖z p‖ ≤ 2) :
    Integrable (fun p : ℝ ↦ mellinKernelPref K g κ b x p * z p) volume := by
  have hc := hB1.hc
  have hdom : Integrable (fun p : ℝ ↦
      2 * (c⁻¹ * b * ((1 + |p * b|) ^ κ * ‖kernelFourier K (p * b)‖))) volume :=
    (((integrable_rpow_one_add_mul_norm_kernelFourier hA).comp_mul_right' hb0.ne').const_mul
      (c⁻¹ * b)).const_mul 2
  refine hdom.mono' ((measurable_mellinKernelPref hA hB1 hx).mul hz_meas).aestronglyMeasurable
    (.of_forall fun p ↦ ?_)
  rw [norm_mul]
  calc ‖mellinKernelPref K g κ b x p‖ * ‖z p‖
      ≤ (c⁻¹ * b * ((1 + |p * b|) ^ κ * ‖kernelFourier K (p * b)‖)) * 2 :=
        mul_le_mul (norm_mellinKernelPref_le hA.hκ hB1 hb0 hb1 hx p) (hz_bdd p)
          (norm_nonneg _) (by positivity)
    _ = _ := by ring

private lemma cpow_neg_one_sub_mul_I {x : ℝ} (hx : 0 < x) (p : ℝ) :
    (x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I) = (x : ℂ)⁻¹ * (x : ℂ) ^ (-(p : ℂ) * I) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne'),
    Complex.cpow_neg, Complex.cpow_one, neg_mul]

private lemma integrable_mellinKernel_split_slice {K g : ℝ → ℝ} {m : ℕ} {κ c C D b x : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D)
    (hb0 : 0 < b) (hb1 : b ≤ 1) (hx : 0 < x)
    {z : ℝ → ℂ} (hz_meas : Measurable z) (hz_bdd : ∀ p : ℝ, ‖z p‖ ≤ 2) :
    Integrable (fun p : ℝ ↦ (x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I) *
      ((b : ℂ) ^ ((1 : ℂ) + (κ : ℂ)) * kernelFourier K (p * b) / mellinOne g p) * z p)
      volume := by
  refine ((integrable_mellinKernel_slice hA hB1 hb0 hb1 hx hz_meas hz_bdd).const_mul
    (x : ℂ)⁻¹).congr (.of_forall fun p ↦ ?_)
  dsimp only [mellinKernelPref]; rw [cpow_neg_one_sub_mul_I hx p]; ring

private lemma measurable_cpow_mul_I {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) (hf_pos : ∀ a, 0 < f a) :
    Measurable (fun q : α × ℝ ↦ (f q.1 : ℂ) ^ ((q.2 : ℂ) * I)) := by
  rw [show (fun q : α × ℝ ↦ (f q.1 : ℂ) ^ ((q.2 : ℂ) * I)) =
      fun q : α × ℝ ↦ Complex.exp ((Real.log (f q.1) : ℂ) * ((q.2 : ℂ) * I)) from
    funext fun q ↦ by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (hf_pos q.1).ne'),
        Complex.ofReal_log (hf_pos q.1).le]]
  fun_prop

private lemma integrable_mellinKernel_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K g : ℝ → ℝ} {m : ℕ} {κ c C D b x : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D)
    (hb0 : 0 < b) (hb1 : b ≤ 1) (hx : 0 < x)
    {Y0 : Ω → ℝ} (hY0_meas : Measurable Y0) (hY0_pos : ∀ ω, 0 < Y0 ω) :
    Integrable (fun q : Ω × ℝ ↦
      mellinKernelPref K g κ b x q.2 * (Y0 q.1 : ℂ) ^ ((q.2 : ℂ) * I)) (P.prod volume) := by
  have hc := hB1.hc
  have hF_meas : Measurable (fun q : Ω × ℝ ↦
      mellinKernelPref K g κ b x q.2 * (Y0 q.1 : ℂ) ^ ((q.2 : ℂ) * I)) :=
    ((measurable_mellinKernelPref hA hB1 hx).comp measurable_snd).mul
      (measurable_cpow_mul_I hY0_meas hY0_pos)
  have hF_dom : Integrable (fun p : ℝ ↦
      c⁻¹ * b * ((1 + |p * b|) ^ κ * ‖kernelFourier K (p * b)‖)) volume :=
    ((integrable_rpow_one_add_mul_norm_kernelFourier hA).comp_mul_right' hb0.ne').const_mul
      (c⁻¹ * b)
  have hF_norm : ∀ ω p, ‖mellinKernelPref K g κ b x p * (Y0 ω : ℂ) ^ ((p : ℂ) * I)‖ ≤
      c⁻¹ * b * ((1 + |p * b|) ^ κ * ‖kernelFourier K (p * b)‖) := fun ω p ↦ by
    rw [norm_mul, norm_cpow_mul_I_eq_one (hY0_pos ω) p, mul_one]
    exact norm_mellinKernelPref_le hA.hκ hB1 hb0 hb1 hx p
  rw [integrable_prod_iff hF_meas.aestronglyMeasurable]
  refine ⟨.of_forall fun ω ↦ hF_dom.mono'
      (hF_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (.of_forall (hF_norm ω)),
    (integrable_const (∫ p : ℝ, c⁻¹ * b * ((1 + |p * b|) ^ κ * ‖kernelFourier K (p * b)‖))).mono'
      hF_meas.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)⟩
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hF_dom (.of_forall (hF_norm ω))

/-- Uniform sup-norm bound on the centered summands $Z_j(\omega)$ in Theorem 3.3
(`main.tex` lines 663–669): for $0 < b \le 1$,
$\|Z_j(\omega)\| \le (\pi c x)^{-1} \int_{\mathbb{R}} (1 + |u|)^\kappa \|K^{ft}(u)\|\,du$. -/
theorem norm_centeredSummand_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K g : ℝ → ℝ} {m : ℕ} {κ c C D b x : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D)
    (hb0 : 0 < b) (hb1 : b ≤ 1) (hx : 0 < x)
    {Y : ℕ → Ω → ℝ} (hY_pos : ∀ j ω, 0 < Y j ω) (j : ℕ) (ω : Ω) :
    ‖centeredSummand P K g κ b x Y j ω‖ ≤
      (Real.pi * c * x)⁻¹ * ∫ u : ℝ, (1 + |u|) ^ κ * ‖kernelFourier K u‖ := by
  have hc : 0 < c := hB1.hc
  have hdom_int : Integrable (fun p : ℝ ↦
      2 * (x⁻¹ * (c⁻¹ * b * ((1 + |p * b|) ^ κ * ‖kernelFourier K (p * b)‖)))) volume :=
    ((((integrable_rpow_one_add_mul_norm_kernelFourier hA).comp_mul_right' hb0.ne').const_mul
      (c⁻¹ * b)).const_mul x⁻¹).const_mul 2
  have hpt : ∀ p : ℝ,
      ‖(x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I) *
        ((b : ℂ) ^ ((1 : ℂ) + (κ : ℂ)) * kernelFourier K (p * b) / mellinOne g p) *
        ((Y j ω : ℂ) ^ ((p : ℂ) * I) - ∫ ω', (Y j ω' : ℂ) ^ ((p : ℂ) * I) ∂P)‖ ≤
      2 * (x⁻¹ * (c⁻¹ * b * ((1 + |p * b|) ^ κ * ‖kernelFourier K (p * b)‖))) := fun p ↦ by
    have hx_split : (x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I) *
        ((b : ℂ) ^ ((1 : ℂ) + (κ : ℂ)) * kernelFourier K (p * b) / mellinOne g p) =
        (x : ℂ)⁻¹ * mellinKernelPref K g κ b x p := by
      dsimp only [mellinKernelPref]
      rw [sub_eq_add_neg, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne'),
        Complex.cpow_neg, Complex.cpow_one, neg_mul]; ring
    have hy_diff :
        ‖(Y j ω : ℂ) ^ ((p : ℂ) * I) - ∫ ω', (Y j ω' : ℂ) ^ ((p : ℂ) * I) ∂P‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by
        linarith [norm_cpow_mul_I_eq_one (hY_pos j ω) p,
          norm_integral_cpow_mul_I_le_one (P := P) (hY_pos j) p])
    rw [norm_mul, hx_split, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hx.le]
    calc x⁻¹ * ‖mellinKernelPref K g κ b x p‖ *
          ‖(Y j ω : ℂ) ^ ((p : ℂ) * I) - ∫ ω', (Y j ω' : ℂ) ^ ((p : ℂ) * I) ∂P‖
        ≤ x⁻¹ * (c⁻¹ * b * ((1 + |p * b|) ^ κ * ‖kernelFourier K (p * b)‖)) * 2 := by
          gcongr; exact norm_mellinKernelPref_le hA.hκ hB1 hb0 hb1 hx p
      _ = _ := by ring
  have hint_scale :
      (∫ p : ℝ, (1 + |p * b|) ^ κ * ‖kernelFourier K (p * b)‖) =
      b⁻¹ * ∫ u : ℝ, (1 + |u|) ^ κ * ‖kernelFourier K u‖ := by
    rw [show (∫ p : ℝ, (1 + |p * b|) ^ κ * ‖kernelFourier K (p * b)‖) =
        ∫ p : ℝ, (1 + |b * p|) ^ κ * ‖kernelFourier K (b * p)‖ by congr 1 with p; simp [mul_comm],
      Measure.integral_comp_mul_left (fun u : ℝ ↦ (1 + |u|) ^ κ * ‖kernelFourier K u‖) b,
      abs_inv, abs_of_pos hb0, smul_eq_mul]
  rw [centeredSummand_apply, norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  calc (2 * Real.pi)⁻¹ *
        ‖∫ p : ℝ, (x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I) *
          ((b : ℂ) ^ ((1 : ℂ) + (κ : ℂ)) * kernelFourier K (p * b) / mellinOne g p) *
          ((Y j ω : ℂ) ^ ((p : ℂ) * I) - ∫ ω', (Y j ω' : ℂ) ^ ((p : ℂ) * I) ∂P)‖
      ≤ (2 * Real.pi)⁻¹ *
          ∫ p : ℝ, 2 * (x⁻¹ * (c⁻¹ * b * ((1 + |p * b|) ^ κ * ‖kernelFourier K (p * b)‖))) :=
        mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
          (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hdom_int (.of_forall hpt)))
          (by positivity)
    _ = (Real.pi * c * x)⁻¹ * ∫ u : ℝ, (1 + |u|) ^ κ * ‖kernelFourier K u‖ := by
        rw [integral_const_mul, integral_const_mul, integral_const_mul, hint_scale]
        field_simp [Real.pi_pos.ne', hb0.ne', hc.ne', hx.ne']

/-- Second-moment bound on the centered summands $Z_0(\omega)$ in Theorem 3.3
(`main.tex` lines 676–683) via the Plancherel identity (`TauCeti.Analysis.Fourier.LpSpace`):
when $y f_Y(y) \le M_Y$ on $(0, \infty)$ and $0 < b \le 1$,
$$\mathbb{E}\|Z_0\|^2 \le \left(\frac{M_Y}{2\pi c^2 x^2} \int_{\mathbb{R}} (1 + |u|)^{2\kappa}
\|K^{ft}(u)\|^2\,du\right) b.$$ -/
theorem expectation_norm_sq_centeredSummand_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K g : ℝ → ℝ} {m : ℕ} {κ c C D b x MY : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D)
    (hb0 : 0 < b) (hb1 : b ≤ 1) (hx : 0 < x)
    {Y : ℕ → Ω → ℝ} (hY_meas : ∀ j, Measurable (Y j)) (hY_pos : ∀ j ω, 0 < Y j ω)
    {fY : ℝ → ℝ} (hfY_meas : Measurable fY) (hfY_nonneg : ∀ y : ℝ, 0 ≤ fY y)
    (hfY_log_bdd : ∀ y : ℝ, 0 < y → y * fY y ≤ MY)
    (hY0_law : P.map (Y 0) =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦ ENNReal.ofReal (fY y)) :
    ∫ ω, ‖centeredSummand P K g κ b x Y 0 ω‖ ^ 2 ∂P ≤
      (MY * (2 * Real.pi * c ^ 2 * x ^ 2)⁻¹ *
        ∫ u : ℝ, (1 + |u|) ^ (2 * κ) * ‖kernelFourier K u‖ ^ 2) * b := by
  have hc := hB1.hc; have hκ := hA.hκ
  have hMY_nn : 0 ≤ MY := (mul_nonneg zero_le_one (hfY_nonneg 1)).trans (hfY_log_bdd 1 zero_lt_one)
  have hK_int := integrable_kernel_of_assumptionA hA
  have hL1 := integrable_rpow_one_add_mul_norm_kernelFourier hA
  have hL2 := integrable_rpow_two_mul_norm_sq_kernelFourier hA
  let Φ : ℝ → ℂ := fun u ↦ ((b : ℂ) ^ (κ : ℂ)) * kernelFourier K u / mellinOne g (u / b)
  have hg_ne : ∀ u : ℝ, mellinOne g (u / b) ≠ 0 := fun u ↦
    mellinOne_ne_zero_of_assumptionB1 hB1 (u / b)
  have hΦ_cont : Continuous Φ := ((continuous_const.mul (continuous_kernelFourier hK_int)).div
    (hB1.hg_diff.continuous.comp (continuous_id.div_const b)) hg_ne)
  have hΦ_norm : ∀ u : ℝ, ‖Φ u‖ ≤ c⁻¹ * ((1 + |u|) ^ κ * ‖kernelFourier K u‖) := fun u ↦ by
    have h := norm_kernelFourier_div_mellinOne_le (K := K) hκ hB1 hb0 hb1 (u / b)
    rwa [div_mul_cancel₀ u hb0.ne'] at h
  have hΦ_int : Integrable Φ volume :=
    (hL1.const_mul c⁻¹).mono' hΦ_cont.aestronglyMeasurable (.of_forall hΦ_norm)
  have hΦ_sq_pt : ∀ u : ℝ, ‖Φ u‖ ^ 2 ≤
      c⁻¹ ^ 2 * ((1 + |u|) ^ (2 * κ) * ‖kernelFourier K u‖ ^ 2) := fun u ↦ by
    calc ‖Φ u‖ ^ 2 ≤ (c⁻¹ * ((1 + |u|) ^ κ * ‖kernelFourier K u‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hΦ_norm u) 2
      _ = c⁻¹ ^ 2 * (((1 + |u|) ^ κ) ^ 2 * ‖kernelFourier K u‖ ^ 2) := by ring
      _ = _ := by
          rw [← Real.rpow_natCast ((1 + |u|) ^ κ) 2, ← Real.rpow_mul (by positivity),
            Nat.cast_ofNat, mul_comm κ 2]
  have hΦ_sq_int : Integrable (fun u : ℝ ↦ ‖Φ u‖ ^ 2) volume :=
    (hL2.const_mul (c⁻¹ ^ 2)).mono' (hΦ_cont.norm.pow 2).aestronglyMeasurable (.of_forall fun u ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hΦ_sq_pt u)
  have hFΦ_memLp : MemLp (𝓕 Φ) 2 volume := hΦ_int.memLp_fourier_two
    ((memLp_two_iff_integrable_sq_norm hΦ_cont.aestronglyMeasurable).mpr hΦ_sq_int)
  have hFΦ_sq_int : Integrable (fun w : ℝ ↦ ‖𝓕 Φ w‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hFΦ_memLp.aestronglyMeasurable).mp hFΦ_memLp
  have hFΦ_cont : Continuous (𝓕 Φ) := continuous_fourier_of_integrable hΦ_int
  let shift : ℝ → ℝ := fun y ↦ (Real.log x - Real.log y) / (2 * Real.pi * b)
  let W : Ω → ℂ := fun ω ↦ 𝓕 Φ (shift (Y 0 ω))
  have hW_int_eq : ∀ y : ℝ, 0 < y →
      𝓕 Φ (shift y) = ∫ p : ℝ, mellinKernelPref K g κ b x p * (y : ℂ) ^ ((p : ℂ) * I) :=
    fun y hy ↦ by
      rw [Real.fourier_eq']
      have hcomp0 := Measure.integral_comp_mul_left
        (fun v : ℝ ↦ Complex.exp ((↑(-2 * Real.pi * inner ℝ v (shift y)) * I)) • Φ v) b
      rw [abs_inv, abs_of_pos hb0] at hcomp0
      rw [show (∫ v : ℝ, Complex.exp ((↑(-2 * Real.pi * inner ℝ v (shift y)) * I)) • Φ v) =
          ∫ p : ℝ, b • (Complex.exp ((↑(-2 * Real.pi * inner ℝ (b * p) (shift y)) * I)) •
            Φ (b * p)) by rw [integral_smul, hcomp0, smul_smul, mul_inv_cancel₀ hb0.ne', one_smul]]
      congr 1 with p; dsimp only [Φ, mellinKernelPref]
      rw [RCLike.inner_apply, conj_trivial, smul_eq_mul, Complex.real_smul,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
        ← Complex.ofReal_log hx.le, ← Complex.ofReal_log hy.le]
      have hexp : Complex.exp ((↑(-2 * Real.pi * (shift y * (b * p))) * I)) =
          Complex.exp ((Real.log x : ℂ) * (-(p : ℂ) * I) + (Real.log y : ℂ) * ((p : ℂ) * I)) :=
        by congr 1; dsimp only [shift]; push_cast; field_simp [hb0.ne', Real.pi_pos.ne']; ring
      rw [hexp, Complex.exp_add, mul_div_cancel_left₀ p hb0.ne', mul_comm b p,
        cpow_one_add_mul_kernelFourier_div_eq hb0]; ring
  have hshift_meas : Measurable shift := (measurable_const.sub Real.measurable_log).div_const _
  have hW_meas : Measurable W := hFΦ_cont.measurable.comp (hshift_meas.comp (hY_meas 0))
  have hdom_shift : Integrable (fun u : ℝ ↦ ‖𝓕 Φ (shift (Real.exp u))‖ ^ 2) volume := by
    rw [show (fun u : ℝ ↦ ‖𝓕 Φ (shift (Real.exp u))‖ ^ 2) =
      fun u : ℝ ↦ ‖𝓕 Φ (-(2 * Real.pi * b)⁻¹ * (u - Real.log x))‖ ^ 2 by
        ext u; dsimp only [shift]; rw [Real.log_exp]; ring_nf]
    exact (hFΦ_sq_int.comp_mul_left' (neg_ne_zero.mpr (inv_ne_zero (by positivity)))).comp_sub_right
      (Real.log x)
  have hmeas_g : Measurable (fun y : ℝ ↦ ‖𝓕 Φ (shift y)‖ ^ 2) :=
    (hFΦ_cont.measurable.comp hshift_meas).norm.pow_const 2
  have hfYg_int :
      IntegrableOn (fun y : ℝ ↦ fY y * ‖𝓕 Φ (shift y)‖ ^ 2) (Set.Ioi (0 : ℝ)) volume := by
    have hinv_int :
        IntegrableOn (fun y : ℝ ↦ y⁻¹ * ‖𝓕 Φ (shift y)‖ ^ 2) (Set.Ioi (0 : ℝ)) volume := by
      have h1 := (integrableOn_Ioi_inv_smul_iff_integrable_exp_neg
        (fun y : ℝ ↦ ‖𝓕 Φ (shift y)‖ ^ 2)).mpr hdom_shift.comp_neg
      exact h1.congr_fun (fun y _ ↦ by dsimp only; rw [smul_eq_mul]) measurableSet_Ioi
    refine (hinv_int.const_mul MY).mono' ((hfY_meas.mul hmeas_g).aestronglyMeasurable.restrict) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine .of_forall fun y hy ↦ ?_
    have hy_pos : 0 < y := Set.mem_Ioi.mp hy
    rw [Real.norm_of_nonneg (mul_nonneg (hfY_nonneg y) (sq_nonneg _))]
    have hfY_le : fY y ≤ MY * y⁻¹ :=
      (le_mul_inv_iff₀ hy_pos).mpr (by rw [mul_comm]; exact hfY_log_bdd y hy_pos)
    calc fY y * ‖𝓕 Φ (shift y)‖ ^ 2 ≤ (MY * y⁻¹) * ‖𝓕 Φ (shift y)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hfY_le (sq_nonneg _)
      _ = MY * (y⁻¹ * ‖𝓕 Φ (shift y)‖ ^ 2) := by ring
  have hwd_meas := ENNReal.measurable_ofReal.comp hfY_meas
  have hW_sq_int : Integrable (fun ω ↦ ‖W ω‖ ^ 2) P := by
    have hwd : Integrable (fun y : ℝ ↦ ‖𝓕 Φ (shift y)‖ ^ 2)
        ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦ ENNReal.ofReal (fY y)) := by
      rw [show (fun y ↦ ENNReal.ofReal (fY y)) = ENNReal.ofReal ∘ fY from rfl,
        integrable_withDensity_iff hwd_meas (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      exact hfYg_int.congr (.of_forall fun y ↦ by
        simp [Function.comp_apply, ENNReal.toReal_ofReal (hfY_nonneg y), mul_comm])
    rw [← hY0_law] at hwd
    exact (integrable_map_measure hmeas_g.aestronglyMeasurable (hY_meas 0).aemeasurable).mp hwd
  have hW_sq_bound : ∫ ω, ‖W ω‖ ^ 2 ∂P ≤ MY * (2 * Real.pi * b) * ∫ w : ℝ, ‖𝓕 Φ w‖ ^ 2 := by
    have h1 := integral_map (hY_meas 0).aemeasurable hmeas_g.aestronglyMeasurable (μ := P)
    rw [hY0_law, show (fun y ↦ ENNReal.ofReal (fY y)) = ENNReal.ofReal ∘ fY from rfl,
      integral_withDensity_eq_integral_toReal_smul hwd_meas
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at h1
    simp_rw [Function.comp_apply, ENNReal.toReal_ofReal (hfY_nonneg _), smul_eq_mul] at h1
    have hioi : (∫ y in Set.Ioi (0 : ℝ), fY y * ‖𝓕 Φ (shift y)‖ ^ 2) =
        ∫ y in Set.Ioi (0 : ℝ), y⁻¹ • (y * fY y * ‖𝓕 Φ (shift y)‖ ^ 2) :=
      setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
        rw [smul_eq_mul]; field_simp [(Set.mem_Ioi.mp hy).ne']
    have hexp_eq : (∫ z : ℝ, Real.exp (-z) * fY (Real.exp (-z)) *
        ‖𝓕 Φ (shift (Real.exp (-z)))‖ ^ 2) =
        ∫ u : ℝ, Real.exp u * fY (Real.exp u) * ‖𝓕 Φ (shift (Real.exp u))‖ ^ 2 := by
      rw [← integral_neg_eq_self (fun z : ℝ ↦ Real.exp (-z) * fY (Real.exp (-z)) *
        ‖𝓕 Φ (shift (Real.exp (-z)))‖ ^ 2) volume]
      refine integral_congr_ae (.of_forall fun u ↦ ?_); simp
    have hint_shift : (∫ u : ℝ, ‖𝓕 Φ (shift (Real.exp u))‖ ^ 2) =
        (2 * Real.pi * b) * ∫ w : ℝ, ‖𝓕 Φ w‖ ^ 2 := by
      rw [show (fun u : ℝ ↦ ‖𝓕 Φ (shift (Real.exp u))‖ ^ 2) =
          fun u : ℝ ↦ ‖𝓕 Φ (-(2 * Real.pi * b)⁻¹ * (u - Real.log x))‖ ^ 2 by
            ext u; dsimp only [shift]; rw [Real.log_exp]; ring_nf,
        integral_sub_right_eq_self (fun u : ℝ ↦ ‖𝓕 Φ (-(2 * Real.pi * b)⁻¹ * u)‖ ^ 2)
          (Real.log x),
        Measure.integral_comp_mul_left (fun w : ℝ ↦ ‖𝓕 Φ w‖ ^ 2) (-(2 * Real.pi * b)⁻¹),
        abs_inv, abs_neg, abs_inv, inv_inv, abs_of_pos (by positivity), smul_eq_mul]
    rw [← h1, hioi, integral_Ioi_inv_smul_eq_integral_exp_neg, hexp_eq]
    calc ∫ u : ℝ, Real.exp u * fY (Real.exp u) * ‖𝓕 Φ (shift (Real.exp u))‖ ^ 2
        ≤ ∫ u : ℝ, MY * ‖𝓕 Φ (shift (Real.exp u))‖ ^ 2 :=
          integral_mono_of_nonneg (.of_forall fun u ↦ mul_nonneg (mul_nonneg (Real.exp_pos u).le
            (hfY_nonneg _)) (sq_nonneg _)) (hdom_shift.const_mul MY)
            (.of_forall fun u ↦ mul_le_mul_of_nonneg_right (hfY_log_bdd _ (Real.exp_pos u))
              (sq_nonneg _))
      _ = MY * (2 * Real.pi * b) * ∫ w : ℝ, ‖𝓕 Φ w‖ ^ 2 := by
          rw [integral_const_mul, hint_shift]; ring
  have hW_int : Integrable W P :=
    ((memLp_two_iff_integrable_sq_norm hW_meas.aestronglyMeasurable).mpr hW_sq_int).integrable
      (by norm_num)
  have hW_mean : ∫ ω, W ω ∂P =
      ∫ p : ℝ, mellinKernelPref K g κ b x p * ∫ ω', (Y 0 ω' : ℂ) ^ ((p : ℂ) * I) ∂P := by
    rw [show W = fun ω ↦ ∫ p : ℝ, mellinKernelPref K g κ b x p * (Y 0 ω : ℂ) ^ ((p : ℂ) * I) from
        funext fun ω ↦ hW_int_eq (Y 0 ω) (hY_pos 0 ω),
      integral_integral_swap (integrable_mellinKernel_prod hA hB1 hb0 hb1 hx (hY_meas 0)
        (hY_pos 0))]
    congr 1 with p; exact integral_const_mul _ _
  have hZ0_eq : ∀ ω : Ω, centeredSummand P K g κ b x Y 0 ω =
      ((2 * Real.pi * x : ℝ) : ℂ)⁻¹ * (W ω - ∫ ω', W ω' ∂P) := fun ω ↦ by
    dsimp only [W]; rw [centeredSummand_apply, hW_int_eq (Y 0 ω) (hY_pos 0 ω), hW_mean]
    have h1 := integrable_mellinKernel_slice hA hB1 hb0 hb1 hx
      (z := fun p : ℝ ↦ (Y 0 ω : ℂ) ^ ((p : ℂ) * I))
      ((measurable_cpow_mul_I (measurable_const : Measurable fun _ : Unit ↦ Y 0 ω)
        (fun _ ↦ hY_pos 0 ω)).comp
        ((measurable_const : Measurable fun _ : ℝ ↦ ()).prodMk measurable_id))
      (fun p ↦ (norm_cpow_mul_I_eq_one (hY_pos 0 ω) p).le.trans (by norm_num))
    have h2 := integrable_mellinKernel_slice hA hB1 hb0 hb1 hx
      (z := fun p : ℝ ↦ ∫ ω', (Y 0 ω' : ℂ) ^ ((p : ℂ) * I) ∂P)
      ((measurable_cpow_mul_I (hY_meas 0) (hY_pos 0)).stronglyMeasurable.integral_prod_left'
        (μ := P)).measurable
      (fun p ↦ (norm_integral_cpow_mul_I_le_one (P := P) (hY_pos 0) p).trans (by norm_num))
    rw [← integral_sub h1 h2,
      show ((2 * Real.pi * x : ℝ) : ℂ)⁻¹ = (2 * Real.pi : ℂ)⁻¹ * (x : ℂ)⁻¹ by
        push_cast; rw [mul_inv, mul_comm],
      mul_assoc]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only [mellinKernelPref]; rw [cpow_neg_one_sub_mul_I hx p]; ring
  let μ : ℂ := ∫ ω', W ω' ∂P
  have hvar_W : ∫ ω, ‖W ω - μ‖ ^ 2 ∂P ≤ ∫ ω, ‖W ω‖ ^ 2 ∂P := by
    have hre_int : Integrable (fun ω ↦ 2 * (W ω * starRingEnd ℂ μ).re) P :=
      ((Complex.reCLM.integrable_comp (hW_int.mul_const _)).const_mul 2)
    have hre_comm : (∫ ω, (W ω * starRingEnd ℂ μ).re ∂P) =
        ((∫ ω, W ω ∂P) * starRingEnd ℂ μ).re := by
      have h := Complex.reCLM.integral_comp_comm (hW_int.mul_const (starRingEnd ℂ μ))
      rwa [integral_mul_const] at h
    rw [show (fun ω ↦ ‖W ω - μ‖ ^ 2) = fun ω ↦ ‖W ω‖ ^ 2 - 2 * (W ω * starRingEnd ℂ μ).re +
        ‖μ‖ ^ 2 by ext ω; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
          Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]; simp; ring,
      integral_add (f := fun ω ↦ ‖W ω‖ ^ 2 - 2 * (W ω * starRingEnd ℂ μ).re)
        (g := fun _ ↦ ‖μ‖ ^ 2) (hW_sq_int.sub hre_int) (integrable_const _),
      integral_sub (f := fun ω ↦ ‖W ω‖ ^ 2)
        (g := fun ω ↦ 2 * (W ω * starRingEnd ℂ μ).re) hW_sq_int hre_int,
      integral_const_mul, hre_comm,
      show 2 * (μ * starRingEnd ℂ μ).re = 2 * ‖μ‖ ^ 2 by
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq],
      integral_const, probReal_univ, one_smul]; linarith [sq_nonneg ‖μ‖]
  have hΦ_int_bound : (∫ u : ℝ, ‖Φ u‖ ^ 2) ≤
      c⁻¹ ^ 2 * ∫ u : ℝ, (1 + |u|) ^ (2 * κ) * ‖kernelFourier K u‖ ^ 2 :=
    (integral_mono hΦ_sq_int (hL2.const_mul (c⁻¹ ^ 2)) hΦ_sq_pt).trans (integral_const_mul _ _).le
  rw [show (fun ω ↦ ‖centeredSummand P K g κ b x Y 0 ω‖ ^ 2) =
      fun ω ↦ (2 * Real.pi * x)⁻¹ ^ 2 * ‖W ω - μ‖ ^ 2 by
        ext ω; rw [hZ0_eq ω, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), mul_pow], integral_const_mul]
  calc (2 * Real.pi * x)⁻¹ ^ 2 * ∫ ω, ‖W ω - μ‖ ^ 2 ∂P
      ≤ (2 * Real.pi * x)⁻¹ ^ 2 * ∫ ω, ‖W ω‖ ^ 2 ∂P :=
        mul_le_mul_of_nonneg_left hvar_W (by positivity)
    _ ≤ (2 * Real.pi * x)⁻¹ ^ 2 * (MY * (2 * Real.pi * b) * ∫ w : ℝ, ‖𝓕 Φ w‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hW_sq_bound (by positivity)
    _ = (2 * Real.pi * x)⁻¹ ^ 2 * (MY * (2 * Real.pi * b) * ∫ u : ℝ, ‖Φ u‖ ^ 2) := by
        rw [integral_norm_sq_fourier_eq hΦ_int hΦ_sq_int]
    _ ≤ (2 * Real.pi * x)⁻¹ ^ 2 * (MY * (2 * Real.pi * b) *
          (c⁻¹ ^ 2 * ∫ u : ℝ, (1 + |u|) ^ (2 * κ) * ‖kernelFourier K u‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΦ_int_bound (by positivity))
          (by positivity)
    _ = (MY * (2 * Real.pi * c ^ 2 * x ^ 2)⁻¹ *
          ∫ u : ℝ, (1 + |u|) ^ (2 * κ) * ‖kernelFourier K u‖ ^ 2) * b := by
        field_simp [Real.pi_pos.ne', hc.ne', hx.ne']

private noncomputable def posVal (y : ℝ) : ℝ := if 0 < y then y else 1

private lemma posVal_pos (y : ℝ) : 0 < posVal y := by
  dsimp only [posVal]; split_ifs with hy
  · exact hy
  · exact zero_lt_one

private lemma posVal_of_pos {y : ℝ} (hy : 0 < y) : posVal y = y :=
  ite_eq_left_iff.mpr fun h ↦ absurd hy h

private lemma measurable_posVal : Measurable posVal :=
  measurable_id.ite measurableSet_Ioi measurable_const

private lemma measurable_multConv_of_measurable {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (multConv f g) := by
  rw [multConv_def]
  have hm : Measurable (fun q : ℝ × ℝ ↦ f q.2 * g (q.1 / q.2) * q.2⁻¹) := by
    have h1 : Measurable (fun q : ℝ × ℝ ↦ f q.2) := hf.comp measurable_snd
    have h2 : Measurable (fun q : ℝ × ℝ ↦ g (q.1 / q.2)) :=
      hg.comp (measurable_fst.div measurable_snd)
    have h3 : Measurable (fun q : ℝ × ℝ ↦ q.2⁻¹) := measurable_snd.inv
    exact (h1.mul h2).mul h3
  exact (hm.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Set.Ioi (0 : ℝ)))).measurable

private lemma natProcessAlphaMixing_comp_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : ℕ → Ω → ℝ} {φ : ℝ → ℝ} (hφ : Measurable φ) (k : ℕ) :
    natProcessAlphaMixing (fun j ω ↦ φ (Y j ω)) P k ≤ natProcessAlphaMixing Y P k := by
  let Z : ℕ → Ω → ℝ := fun j ω ↦ φ (Y j ω)
  rw [natProcessAlphaMixing_le_iff]; intro t
  have hpast : natPastSigma Z t ≤ natPastSigma Y t :=
    sSup_le fun _ ⟨s, hst, hm⟩ ↦ hm ▸ @Measurable.comap_le _ _ (natPastSigma Y t) _ (Z s)
      (hφ.comp (measurable_natPastSigma_of_le Y hst))
  have hfut : natFutureSigma Z (t + k) ≤ natFutureSigma Y (t + k) :=
    sSup_le fun _ ⟨s, hts, hm⟩ ↦ hm ▸ @Measurable.comap_le _ _ (natFutureSigma Y (t + k)) _ (Z s)
      (hφ.comp (measurable_natFutureSigma_of_le Y hts))
  exact (alphaMixing_mono hpast hfut).trans (alphaMixing_natPastSigma_natFutureSigma_le Y P t k)

private noncomputable def summandProfile {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (K g : ℝ → ℝ) (κ b x : ℝ) (Y0 : Ω → ℝ) (y : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ p : ℝ, (x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I) *
      ((b : ℂ) ^ ((1 : ℂ) + (κ : ℂ)) * kernelFourier K (p * b) / mellinOne g p) *
      ((posVal y : ℂ) ^ ((p : ℂ) * I) - ∫ ω', (Y0 ω' : ℂ) ^ ((p : ℂ) * I) ∂P)

private lemma measurable_summandProfile {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (K g : ℝ → ℝ) {m : ℕ} {κ c C D : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D) {b x : ℝ} (hx : 0 < x)
    {Y0 : Ω → ℝ} (hY0_meas : Measurable Y0) (hY0_pos : ∀ ω, 0 < Y0 ω) :
    Measurable (summandProfile P K g κ b x Y0) := by
  have hm_pref : Measurable (fun p : ℝ ↦ (x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I) *
      ((b : ℂ) ^ ((1 : ℂ) + (κ : ℂ)) * kernelFourier K (p * b) / mellinOne g p)) := by
    have heq : (fun p : ℝ ↦ (x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I) *
        ((b : ℂ) ^ ((1 : ℂ) + (κ : ℂ)) * kernelFourier K (p * b) / mellinOne g p)) =
        fun p : ℝ ↦ (x : ℂ)⁻¹ * mellinKernelPref K g κ b x p := by
      ext p; rw [cpow_neg_one_sub_mul_I hx p]; dsimp only [mellinKernelPref]; ring
    rw [heq]; exact measurable_const.mul (measurable_mellinKernelPref hA hB1 hx)
  have hm_ey : Measurable (fun p : ℝ ↦ ∫ ω', (Y0 ω' : ℂ) ^ ((p : ℂ) * I) ∂P) :=
    ((measurable_cpow_mul_I hY0_meas hY0_pos).stronglyMeasurable.integral_prod_left'
      (μ := P)).measurable
  have hm_prod : Measurable (fun q : ℝ × ℝ ↦
      ((x : ℂ) ^ (-(1 : ℂ) - (q.2 : ℂ) * I) *
        ((b : ℂ) ^ ((1 : ℂ) + (κ : ℂ)) * kernelFourier K (q.2 * b) / mellinOne g q.2)) *
        ((posVal q.1 : ℂ) ^ ((q.2 : ℂ) * I) - ∫ ω', (Y0 ω' : ℂ) ^ ((q.2 : ℂ) * I) ∂P)) := by
    have h1 : Measurable (fun q : ℝ × ℝ ↦ (posVal q.1 : ℂ) ^ ((q.2 : ℂ) * I)) :=
      measurable_cpow_mul_I measurable_posVal posVal_pos
    have h2 : Measurable (fun q : ℝ × ℝ ↦
        (x : ℂ) ^ (-(1 : ℂ) - (q.2 : ℂ) * I) *
          ((b : ℂ) ^ ((1 : ℂ) + (κ : ℂ)) * kernelFourier K (q.2 * b) / mellinOne g q.2)) :=
      hm_pref.comp measurable_snd
    have h3 : Measurable (fun q : ℝ × ℝ ↦ ∫ ω', (Y0 ω' : ℂ) ^ ((q.2 : ℂ) * I) ∂P) :=
      hm_ey.comp measurable_snd
    exact h2.mul (h1.sub h3)
  exact measurable_const.mul
    (hm_prod.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

private lemma centeredSummand_eq_summandProfile {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (K g : ℝ → ℝ) (κ b x : ℝ) {Y : ℕ → Ω → ℝ}
    (hY_stat : IsStationaryProcess Y P) (hY_pos : ∀ j ω, 0 < Y j ω) (j : ℕ) (ω : Ω) :
    centeredSummand P K g κ b x Y j ω = summandProfile P K g κ b x (Y 0) (Y j ω) := by
  dsimp only [centeredSummand, summandProfile]
  congr 1; refine integral_congr_ae (.of_forall fun p ↦ ?_)
  have hm_eq : (∫ ω', (Y j ω' : ℂ) ^ ((p : ℂ) * I) ∂P) =
      ∫ ω', (Y 0 ω' : ℂ) ^ ((p : ℂ) * I) ∂P := by
    have hfp : Measurable (fun y : ℝ ↦ (posVal y : ℂ) ^ ((p : ℂ) * I)) :=
      (measurable_cpow_mul_I measurable_posVal posVal_pos).comp
        (measurable_id.prodMk measurable_const)
    have h1 : (fun ω' ↦ (Y j ω' : ℂ) ^ ((p : ℂ) * I)) =
        fun ω' ↦ (posVal (Y j ω') : ℂ) ^ ((p : ℂ) * I) := by
      ext ω'; rw [posVal_of_pos (hY_pos j ω')]
    have h0 : (fun ω' ↦ (Y 0 ω' : ℂ) ^ ((p : ℂ) * I)) =
        fun ω' ↦ (posVal (Y 0 ω') : ℂ) ^ ((p : ℂ) * I) := by
      ext ω'; rw [posVal_of_pos (hY_pos 0 ω')]
    rw [h1, h0]
    exact ((hY_stat.identDistrib_coord j).comp hfp).integral_eq
  dsimp only; rw [posVal_of_pos (hY_pos j ω), hm_eq]

private lemma integral_centeredSummand_zero_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K g : ℝ → ℝ} {m : ℕ} {κ c C D b x : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D)
    (hb0 : 0 < b) (hb1 : b ≤ 1) (hx : 0 < x)
    {Y : ℕ → Ω → ℝ} (hY_meas : ∀ j, Measurable (Y j)) (hY_pos : ∀ j ω, 0 < Y j ω) :
    ∫ ω, centeredSummand P K g κ b x Y 0 ω ∂P = 0 := by
  have hprod₁ := integrable_mellinKernel_prod (P := P) hA hB1 hb0 hb1 hx (hY_meas 0) (hY_pos 0)
  have hslice := integrable_mellinKernel_slice hA hB1 hb0 hb1 hx
    (z := fun p : ℝ ↦ ∫ ω', (Y 0 ω' : ℂ) ^ ((p : ℂ) * I) ∂P)
    ((measurable_cpow_mul_I (hY_meas 0) (hY_pos 0)).stronglyMeasurable.integral_prod_left'
      (μ := P)).measurable
    (fun p ↦ (norm_integral_cpow_mul_I_le_one (P := P) (hY_pos 0) p).trans (by norm_num))
  have hprod₂ : Integrable (fun q : Ω × ℝ ↦
      mellinKernelPref K g κ b x q.2 * ∫ ω', (Y 0 ω' : ℂ) ^ ((q.2 : ℂ) * I) ∂P)
      (P.prod volume) :=
    hslice.comp_snd P
  have hsub : Integrable (fun q : Ω × ℝ ↦
      (x : ℂ)⁻¹ * (mellinKernelPref K g κ b x q.2 * (Y 0 q.1 : ℂ) ^ ((q.2 : ℂ) * I) -
        mellinKernelPref K g κ b x q.2 * ∫ ω', (Y 0 ω' : ℂ) ^ ((q.2 : ℂ) * I) ∂P))
      (P.prod volume) :=
    (hprod₁.sub hprod₂).const_mul (x : ℂ)⁻¹
  have heq_cs : ∀ ω : Ω, centeredSummand P K g κ b x Y 0 ω =
      (2 * Real.pi : ℂ)⁻¹ * ∫ p : ℝ, (x : ℂ)⁻¹ *
        (mellinKernelPref K g κ b x p * (Y 0 ω : ℂ) ^ ((p : ℂ) * I) -
          mellinKernelPref K g κ b x p * ∫ ω', (Y 0 ω' : ℂ) ^ ((p : ℂ) * I) ∂P) := fun ω ↦ by
    rw [centeredSummand_apply]
    congr 1; refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only [mellinKernelPref]; rw [cpow_neg_one_sub_mul_I hx p]; ring
  simp_rw [heq_cs]
  rw [integral_const_mul, integral_integral_swap hsub]
  have hinner : ∀ p : ℝ, ∫ ω : Ω, (x : ℂ)⁻¹ *
      (mellinKernelPref K g κ b x p * (Y 0 ω : ℂ) ^ ((p : ℂ) * I) -
        mellinKernelPref K g κ b x p * ∫ ω', (Y 0 ω' : ℂ) ^ ((p : ℂ) * I) ∂P) ∂P = 0 := fun p ↦ by
    have hpow_int : Integrable (fun ω : Ω ↦ (Y 0 ω : ℂ) ^ ((p : ℂ) * I)) P := by
      refine Integrable.of_bound ?_ 1 (.of_forall fun ω ↦
        (norm_cpow_mul_I_eq_one (hY_pos 0 ω) p).le)
      exact ((measurable_cpow_mul_I (hY_meas 0) (hY_pos 0)).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    have hint_eq : (fun ω : Ω ↦ (x : ℂ)⁻¹ *
        (mellinKernelPref K g κ b x p * (Y 0 ω : ℂ) ^ ((p : ℂ) * I) -
          mellinKernelPref K g κ b x p * ∫ ω', (Y 0 ω' : ℂ) ^ ((p : ℂ) * I) ∂P)) =
        fun ω : Ω ↦ ((x : ℂ)⁻¹ * mellinKernelPref K g κ b x p) *
          ((Y 0 ω : ℂ) ^ ((p : ℂ) * I) - ∫ ω', (Y 0 ω' : ℂ) ^ ((p : ℂ) * I) ∂P) := by
      ext ω; ring
    rw [hint_eq, integral_const_mul, integral_sub hpow_int (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_self, mul_zero]
  simp_rw [hinner, integral_zero, mul_zero]

private lemma integrable_finset_sum_helper {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ℕ) (F : ℕ → α → E) (hF : ∀ j ∈ s, Integrable (F j) μ) :
    Integrable (fun a ↦ ∑ j ∈ s, F j a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hF' : ∀ j ∈ s, Integrable (F j) μ := fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
    have heq : (fun x ↦ ∑ j ∈ insert a s, F j x) = fun x ↦ F a x + ∑ j ∈ s, F j x := by
      ext x; rw [Finset.sum_insert ha]
    rw [heq]; exact (hF a (Finset.mem_insert_self a s)).add (ih hF')

private lemma integral_mellinDeconvEstimator_eq_swap {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K g : ℝ → ℝ} {m : ℕ} {κ c C D b x : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D)
    (hb0 : 0 < b) (hb1 : b ≤ 1) (hx : 0 < x)
    {Y : ℕ → Ω → ℝ} (hY_meas : ∀ j, Measurable (Y j)) (hY_pos : ∀ j ω, 0 < Y j ω) (n : ℕ) :
    (∫ ω', mellinDeconvEstimator K g b Y n x ω' ∂P) =
      (2 * Real.pi : ℂ)⁻¹ * ((n : ℂ) * (b : ℂ) ^ ((1 : ℂ) + (κ : ℂ)))⁻¹ *
        ∫ p : ℝ, (x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I) *
          ((b : ℂ) ^ ((1 : ℂ) + (κ : ℂ)) * kernelFourier K (p * b) / mellinOne g p) *
          ∑ j ∈ Finset.range n, ∫ ω', (Y j ω' : ℂ) ^ ((p : ℂ) * I) ∂P := by
  have hbk_ne : (b : ℂ) ^ ((1 : ℂ) + (κ : ℂ)) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hb0.ne')]
    exact Complex.exp_ne_zero _
  have hprod : ∀ j : ℕ, Integrable (fun q : Ω × ℝ ↦
      (x : ℂ)⁻¹ * (mellinKernelPref K g κ b x q.2 * (Y j q.1 : ℂ) ^ ((q.2 : ℂ) * I)))
      (P.prod volume) := fun j ↦
    (integrable_mellinKernel_prod hA hB1 hb0 hb1 hx (hY_meas j) (hY_pos j)).const_mul _
  have hslice_term : ∀ j : ℕ, ∀ ω' : Ω, Integrable (fun p : ℝ ↦
      (x : ℂ)⁻¹ * (mellinKernelPref K g κ b x p * (Y j ω' : ℂ) ^ ((p : ℂ) * I))) volume :=
    fun j ω' ↦
      (integrable_mellinKernel_slice hA hB1 hb0 hb1 hx
        (z := fun p : ℝ ↦ (Y j ω' : ℂ) ^ ((p : ℂ) * I))
        ((measurable_cpow_mul_I (measurable_const : Measurable fun _ : Unit ↦ Y j ω')
          (fun _ ↦ hY_pos j ω')).comp ((measurable_const : Measurable fun _ : ℝ ↦ ()).prodMk
          measurable_id))
        (fun p ↦ (norm_cpow_mul_I_eq_one (hY_pos j ω') p).le.trans (by norm_num))).const_mul _
  have hest_sum : ∀ ω' : Ω, mellinDeconvEstimator K g b Y n x ω' =
      (2 * Real.pi : ℂ)⁻¹ * ((n : ℂ) * (b : ℂ) ^ ((1 : ℂ) + (κ : ℂ)))⁻¹ *
        ∑ j ∈ Finset.range n, ∫ p : ℝ,
          (x : ℂ)⁻¹ * (mellinKernelPref K g κ b x p * (Y j ω' : ℂ) ^ ((p : ℂ) * I)) :=
    fun ω' ↦ by
      rw [mellinDeconvEstimator_def, mul_assoc ((2 * Real.pi : ℂ)⁻¹)]
      refine congrArg (fun z : ℂ ↦ (2 * Real.pi : ℂ)⁻¹ * z) ?_
      rw [← integral_finsetSum _ (fun j _ ↦ hslice_term j ω'), ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      have hbc : ((b : ℂ) ^ ((1 : ℂ) + (κ : ℂ)))⁻¹ *
          ((b : ℂ) ^ ((1 : ℂ) + (κ : ℂ)) * kernelFourier K (p * b) / mellinOne g p) =
          kernelFourier K (p * b) / mellinOne g p := by field_simp [hbk_ne]
      dsimp only
      rw [← Finset.mul_sum, ← Finset.mul_sum, mul_inv]
      dsimp only [mellinKernelPref]
      rw [cpow_neg_one_sub_mul_I hx p]
      calc (x : ℂ)⁻¹ * (x : ℂ) ^ (-(p : ℂ) * I) * (kernelFourier K (p * b) / mellinOne g p) *
              ((n : ℂ)⁻¹ * ∑ j ∈ Finset.range n, (Y j ω' : ℂ) ^ ((p : ℂ) * I))
          = (n : ℂ)⁻¹ * (x : ℂ)⁻¹ * (x : ℂ) ^ (-(p : ℂ) * I) *
              (((b : ℂ) ^ ((1 : ℂ) + (κ : ℂ)))⁻¹ *
                ((b : ℂ) ^ ((1 : ℂ) + (κ : ℂ)) * kernelFourier K (p * b) / mellinOne g p)) *
              ∑ j ∈ Finset.range n, (Y j ω' : ℂ) ^ ((p : ℂ) * I) := by rw [hbc]; ring
        _ = _ := by ring
  have hest_eq : (fun ω' ↦ mellinDeconvEstimator K g b Y n x ω') = fun ω' ↦
      (2 * Real.pi : ℂ)⁻¹ * ((n : ℂ) * (b : ℂ) ^ ((1 : ℂ) + (κ : ℂ)))⁻¹ *
        ∑ j ∈ Finset.range n, ∫ p : ℝ,
          (x : ℂ)⁻¹ * (mellinKernelPref K g κ b x p * (Y j ω' : ℂ) ^ ((p : ℂ) * I)) :=
    funext hest_sum
  have hout_int : ∀ j ∈ Finset.range n, Integrable (fun ω' : Ω ↦ ∫ p : ℝ,
      (x : ℂ)⁻¹ * (mellinKernelPref K g κ b x p * (Y j ω' : ℂ) ^ ((p : ℂ) * I))) P :=
    fun j _ ↦ (hprod j).integral_prod_left
  have hswap : ∀ j : ℕ, (∫ ω', (∫ p : ℝ,
        (x : ℂ)⁻¹ * (mellinKernelPref K g κ b x p * (Y j ω' : ℂ) ^ ((p : ℂ) * I))) ∂P) =
      ∫ p : ℝ, (x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I) *
        ((b : ℂ) ^ ((1 : ℂ) + (κ : ℂ)) * kernelFourier K (p * b) / mellinOne g p) *
        ∫ ω', (Y j ω' : ℂ) ^ ((p : ℂ) * I) ∂P := fun j ↦ by
    rw [integral_integral_swap (hprod j)]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    have hpow_int : Integrable (fun ω' : Ω ↦ (Y j ω' : ℂ) ^ ((p : ℂ) * I)) P := by
      refine Integrable.of_bound ?_ 1 (.of_forall fun ω' ↦
        (norm_cpow_mul_I_eq_one (hY_pos j ω') p).le)
      exact ((measurable_cpow_mul_I (hY_meas j) (hY_pos j)).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    have hmul_eq : (fun ω' : Ω ↦ (x : ℂ)⁻¹ *
          (mellinKernelPref K g κ b x p * (Y j ω' : ℂ) ^ ((p : ℂ) * I))) =
        fun ω' : Ω ↦ ((x : ℂ)⁻¹ * mellinKernelPref K g κ b x p) *
          (Y j ω' : ℂ) ^ ((p : ℂ) * I) := funext fun ω' ↦ by ring
    dsimp only; rw [hmul_eq, integral_const_mul]
    dsimp only [mellinKernelPref]; rw [cpow_neg_one_sub_mul_I hx p]; ring
  have hrhs_int : ∀ j ∈ Finset.range n, Integrable (fun p : ℝ ↦
      (x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I) *
        ((b : ℂ) ^ ((1 : ℂ) + (κ : ℂ)) * kernelFourier K (p * b) / mellinOne g p) *
        ∫ ω', (Y j ω' : ℂ) ^ ((p : ℂ) * I) ∂P) volume := fun j _ ↦
    integrable_mellinKernel_split_slice hA hB1 hb0 hb1 hx
      ((measurable_cpow_mul_I (hY_meas j) (hY_pos j)).stronglyMeasurable.integral_prod_left'
        (μ := P)).measurable
      (fun p ↦ (norm_integral_cpow_mul_I_le_one (P := P) (hY_pos j) p).trans (by norm_num))
  rw [hest_eq, integral_const_mul, integral_finsetSum _ hout_int]
  simp_rw [hswap]
  rw [← integral_finsetSum _ hrhs_int]
  congr 1; refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only; rw [← Finset.mul_sum]

private lemma integrable_mellinKernel_sum_slice {K g : ℝ → ℝ} {m : ℕ} {κ c C D b x : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D)
    (hb0 : 0 < b) (hb1 : b ≤ 1) (hx : 0 < x)
    (n : ℕ) (z : ℕ → ℝ → ℂ) (hz_m : ∀ j, Measurable (z j)) (hz_b : ∀ j p, ‖z j p‖ ≤ 1) :
    Integrable (fun p : ℝ ↦ (x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I) *
      ((b : ℂ) ^ ((1 : ℂ) + (κ : ℂ)) * kernelFourier K (p * b) / mellinOne g p) *
      ∑ j ∈ Finset.range n, z j p) volume := by
  have hterm : ∀ j ∈ Finset.range n, Integrable (fun p : ℝ ↦
      (x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I) *
        ((b : ℂ) ^ ((1 : ℂ) + (κ : ℂ)) * kernelFourier K (p * b) / mellinOne g p) *
        z j p) volume := fun j _ ↦
    integrable_mellinKernel_split_slice hA hB1 hb0 hb1 hx (hz_m j)
      (fun p ↦ (hz_b j p).trans (by norm_num))
  refine (integrable_finset_sum_helper (Finset.range n) _ hterm).congr (.of_forall fun p ↦ ?_)
  dsimp only; rw [← Finset.mul_sum]

private lemma mellinDeconvEstimator_sub_expectation_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K g : ℝ → ℝ} {m : ℕ} {κ c C D b x : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D)
    (hb0 : 0 < b) (hb1 : b ≤ 1) (hx : 0 < x)
    {Y : ℕ → Ω → ℝ} (hY_meas : ∀ j, Measurable (Y j)) (hY_pos : ∀ j ω, 0 < Y j ω)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    mellinDeconvEstimator K g b Y n x ω -
      ∫ ω', mellinDeconvEstimator K g b Y n x ω' ∂P =
      ((n : ℂ) * (b : ℂ) ^ ((1 : ℂ) + (κ : ℂ)))⁻¹ *
        ∑ j ∈ Finset.range n, centeredSummand P K g κ b x Y j ω := by
  have _ := hn
  have hbk_ne : (b : ℂ) ^ ((1 : ℂ) + (κ : ℂ)) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hb0.ne')]
    exact Complex.exp_ne_zero _
  have hest_eq : mellinDeconvEstimator K g b Y n x ω =
      (2 * Real.pi : ℂ)⁻¹ * ((n : ℂ) * (b : ℂ) ^ ((1 : ℂ) + (κ : ℂ)))⁻¹ *
        ∫ p : ℝ, (x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I) *
          ((b : ℂ) ^ ((1 : ℂ) + (κ : ℂ)) * kernelFourier K (p * b) / mellinOne g p) *
          ∑ j ∈ Finset.range n, (Y j ω : ℂ) ^ ((p : ℂ) * I) := by
    rw [mellinDeconvEstimator_def, mul_assoc ((2 * Real.pi : ℂ)⁻¹)]
    refine congrArg (fun z : ℂ ↦ (2 * Real.pi : ℂ)⁻¹ * z) ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    have hbc : ((b : ℂ) ^ ((1 : ℂ) + (κ : ℂ)))⁻¹ *
        ((b : ℂ) ^ ((1 : ℂ) + (κ : ℂ)) * kernelFourier K (p * b) / mellinOne g p) =
        kernelFourier K (p * b) / mellinOne g p := by field_simp [hbk_ne]
    dsimp only; rw [mul_inv]
    calc (x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I) * (kernelFourier K (p * b) / mellinOne g p) *
            ((n : ℂ)⁻¹ * ∑ j ∈ Finset.range n, (Y j ω : ℂ) ^ ((p : ℂ) * I))
        = (n : ℂ)⁻¹ * (x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I) *
            (((b : ℂ) ^ ((1 : ℂ) + (κ : ℂ)))⁻¹ *
              ((b : ℂ) ^ ((1 : ℂ) + (κ : ℂ)) * kernelFourier K (p * b) / mellinOne g p)) *
            ∑ j ∈ Finset.range n, (Y j ω : ℂ) ^ ((p : ℂ) * I) := by rw [hbc]; ring
      _ = _ := by ring
  have hmeas_y : ∀ j : ℕ, Measurable (fun p : ℝ ↦ (Y j ω : ℂ) ^ ((p : ℂ) * I)) := fun j ↦
    (measurable_cpow_mul_I (measurable_const : Measurable fun _ : Unit ↦ Y j ω)
      (fun _ ↦ hY_pos j ω)).comp ((measurable_const : Measurable fun _ : ℝ ↦ ()).prodMk
      measurable_id)
  have hmeas_ey : ∀ j : ℕ, Measurable (fun p : ℝ ↦ ∫ ω', (Y j ω' : ℂ) ^ ((p : ℂ) * I) ∂P) :=
    fun j ↦ ((measurable_cpow_mul_I (hY_meas j) (hY_pos j)).stronglyMeasurable.integral_prod_left'
      (μ := P)).measurable
  have hz1_int := integrable_mellinKernel_sum_slice hA hB1 hb0 hb1 hx n
    (fun j p ↦ (Y j ω : ℂ) ^ ((p : ℂ) * I)) hmeas_y
    (fun j p ↦ (norm_cpow_mul_I_eq_one (hY_pos j ω) p).le)
  have hz2_int := integrable_mellinKernel_sum_slice hA hB1 hb0 hb1 hx n
    (fun j p ↦ ∫ ω', (Y j ω' : ℂ) ^ ((p : ℂ) * I) ∂P) hmeas_ey
    (fun j p ↦ norm_integral_cpow_mul_I_le_one (P := P) (hY_pos j) p)
  have hsum_int : ∀ j ∈ Finset.range n, Integrable (fun p : ℝ ↦
      (x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I) *
        ((b : ℂ) ^ ((1 : ℂ) + (κ : ℂ)) * kernelFourier K (p * b) / mellinOne g p) *
        ((Y j ω : ℂ) ^ ((p : ℂ) * I) - ∫ ω', (Y j ω' : ℂ) ^ ((p : ℂ) * I) ∂P)) volume :=
    fun j _ ↦ integrable_mellinKernel_split_slice hA hB1 hb0 hb1 hx ((hmeas_y j).sub (hmeas_ey j))
      (fun p ↦ (norm_sub_le _ _).trans (by
        linarith [norm_cpow_mul_I_eq_one (hY_pos j ω) p,
          norm_integral_cpow_mul_I_le_one (P := P) (hY_pos j) p]))
  rw [hest_eq, integral_mellinDeconvEstimator_eq_swap hA hB1 hb0 hb1 hx hY_meas hY_pos,
    ← mul_sub, ← integral_sub hz1_int hz2_int]
  have hfun : (fun p : ℝ ↦ (x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I) *
        ((b : ℂ) ^ ((1 : ℂ) + (κ : ℂ)) * kernelFourier K (p * b) / mellinOne g p) *
        ∑ j ∈ Finset.range n, (Y j ω : ℂ) ^ ((p : ℂ) * I) -
      (x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I) *
        ((b : ℂ) ^ ((1 : ℂ) + (κ : ℂ)) * kernelFourier K (p * b) / mellinOne g p) *
        ∑ j ∈ Finset.range n, ∫ ω', (Y j ω' : ℂ) ^ ((p : ℂ) * I) ∂P) =
      fun p : ℝ ↦ ∑ j ∈ Finset.range n, (x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I) *
        ((b : ℂ) ^ ((1 : ℂ) + (κ : ℂ)) * kernelFourier K (p * b) / mellinOne g p) *
        ((Y j ω : ℂ) ^ ((p : ℂ) * I) - ∫ ω', (Y j ω' : ℂ) ^ ((p : ℂ) * I) ∂P) := by
    ext p; rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hfun, integral_finsetSum _ hsum_int]
  simp_rw [centeredSummand_apply, ← Finset.mul_sum]
  rw [← mul_assoc]
  congr 1
  exact mul_comm _ _

private lemma abs_realMellinDeconvEstimator_sub_expectation_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K g : ℝ → ℝ} {m : ℕ} {κ c C D b x : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D)
    (hb0 : 0 < b) (hb1 : b ≤ 1) (hx : 0 < x)
    {Y : ℕ → Ω → ℝ} (hY_meas : ∀ j, Measurable (Y j)) (hY_pos : ∀ j ω, 0 < Y j ω)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    |realMellinDeconvEstimator K g b Y n x ω -
        ∫ ω', realMellinDeconvEstimator K g b Y n x ω' ∂P| =
      (b ^ (1 + κ))⁻¹ *
        ((n : ℝ)⁻¹ * ‖∑ j ∈ Finset.range n, centeredSummand P K g κ b x Y j ω‖) := by
  have hbk_norm : ‖(b : ℂ) ^ ((1 : ℂ) + (κ : ℂ))‖ = b ^ (1 + κ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hb0]; simp
  have hre_coe : ∀ ω' : Ω, (realMellinDeconvEstimator K g b Y n x ω' : ℂ) =
      mellinDeconvEstimator K g b Y n x ω' := fun ω' ↦ by
    rw [realMellinDeconvEstimator_def]
    exact Complex.ext rfl (by simp [im_mellinDeconvEstimator_eq_zero K g b Y n hx
      (fun j _ ↦ hY_pos j ω')])
  have hmean_coe : ((∫ ω', realMellinDeconvEstimator K g b Y n x ω' ∂P : ℝ) : ℂ) =
      ∫ ω', mellinDeconvEstimator K g b Y n x ω' ∂P := by
    have hc : ∫ ω', (realMellinDeconvEstimator K g b Y n x ω' : ℂ) ∂P =
        ((∫ ω', realMellinDeconvEstimator K g b Y n x ω' ∂P : ℝ) : ℂ) := integral_complex_ofReal
    rw [← hc]; congr 1 with ω'; exact hre_coe ω'
  calc |realMellinDeconvEstimator K g b Y n x ω -
          ∫ ω', realMellinDeconvEstimator K g b Y n x ω' ∂P|
      = ‖((realMellinDeconvEstimator K g b Y n x ω -
          ∫ ω', realMellinDeconvEstimator K g b Y n x ω' ∂P : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖mellinDeconvEstimator K g b Y n x ω -
          ∫ ω', mellinDeconvEstimator K g b Y n x ω' ∂P‖ := by
        push_cast; rw [hre_coe ω, hmean_coe]
    _ = ‖((n : ℂ) * (b : ℂ) ^ ((1 : ℂ) + (κ : ℂ)))⁻¹ *
          ∑ j ∈ Finset.range n, centeredSummand P K g κ b x Y j ω‖ := by
        rw [mellinDeconvEstimator_sub_expectation_eq hA hB1 hb0 hb1 hx hY_meas hY_pos hn ω]
    _ = (b ^ (1 + κ))⁻¹ *
          ((n : ℝ)⁻¹ * ‖∑ j ∈ Finset.range n, centeredSummand P K g κ b x Y j ω‖) := by
        rw [norm_mul, norm_inv, norm_mul, Complex.norm_natCast, hbk_norm]; ring

/-- Uniform pointwise upper bound on $[r^{-1}x, rx]$ over all densities
$f_X \in \mathcal{F}_{x,r}(A, s)$. -/
theorem localHolderDensityClass_uniform_bound {x r A s : ℝ}
    (hx : 0 < x) (hr : 1 < r) (hA : 0 < A) (hs : 0 < s) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ fX ∈ localHolderDensityClass x r A s,
      ∀ y ∈ Set.Icc (r⁻¹ * x) (r * x), fX y ≤ M₀ := by
  let L : ℝ := r * x - r⁻¹ * x
  have hr_inv : r⁻¹ < r := (inv_lt_one_of_one_lt₀ hr).trans hr
  have hL_pos : 0 < L := by dsimp only [L]; nlinarith
  let C_osc : ℝ := max (A * L ^ s) (A * L)
  have hCosc_nn : 0 ≤ C_osc := le_max_of_le_right (mul_nonneg hA.le hL_pos.le)
  refine ⟨L⁻¹ + C_osc + 1, by positivity, fun fX hfX y hy ↦ ?_⟩
  obtain ⟨_, hfX_nn, hfX_int, hfX_smooth, hfX_der, hfX_hol⟩ :=
    mem_localHolderDensityClass_iff.mp hfX
  have hfX_intOn := integrableOn_Ioi_of_nonneg_of_integral_one hfX_int
  have hosc : ∀ u v : ℝ, u ∈ Set.Icc (r⁻¹ * x) (r * x) → v ∈ Set.Icc (r⁻¹ * x) (r * x) →
      |fX u - fX v| ≤ C_osc := by
    let l : ℕ := strictFloor s
    have hceil_pos : 1 ≤ Nat.ceil s := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hs).ne'
    have hl_succ : l + 1 = Nat.ceil s := by
      dsimp only [l]; rw [strictFloor_def]; exact Nat.sub_add_cancel hceil_pos
    intro u v hu hv
    rcases Nat.eq_zero_or_pos l with hl0 | hlpos
    · have hl0' : strictFloor s = 0 := hl0
      have hhol' := hfX_hol u hu v hv
      rw [hl0', iteratedDeriv_zero, Nat.cast_zero, sub_zero] at hhol'
      have huv_le : |u - v| ≤ L := abs_le.mpr ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
      exact hhol'.trans ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) huv_le hs.le) hA.le).trans (le_max_left _ _))
    · have hcont : ContinuousOn fX (Set.Icc (r⁻¹ * x) (r * x)) := hfX_smooth.continuousOn
      have hl_ne : strictFloor s ≠ 0 := hlpos.ne'
      have hdiff_open : ∀ z ∈ Set.Ioo (r⁻¹ * x) (r * x), DifferentiableAt ℝ fX z := fun z hz ↦
        ((hfX_smooth.mono Set.Ioo_subset_Icc_self).differentiableOn
          (by exact_mod_cast hl_ne)).differentiableAt (isOpen_Ioo.mem_nhds hz)
      have hderiv_bdd : ∀ z ∈ Set.Ioo (r⁻¹ * x) (r * x), |deriv fX z| ≤ A := fun z hz ↦ by
        rw [← iteratedDeriv_one]
        exact hfX_der 1 (Finset.mem_Icc.mpr ⟨le_rfl, hlpos⟩) z (Set.Ioo_subset_Icc_self hz)
      have hmvt_lt : ∀ a b : ℝ, a ∈ Set.Icc (r⁻¹ * x) (r * x) → b ∈ Set.Icc (r⁻¹ * x) (r * x) →
          a < b → |fX b - fX a| ≤ A * L := by
        intro a b ha hb hab
        obtain ⟨z, hz, hslope⟩ := exists_hasDerivAt_eq_slope fX (deriv fX) hab
          (hcont.mono fun t ht ↦ ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩)
          (fun t ht ↦ (hdiff_open t ⟨lt_of_le_of_lt ha.1 ht.1,
            lt_of_lt_of_le ht.2 hb.2⟩).hasDerivAt)
        have hba : b - a ≤ L := by dsimp only [L]; linarith [ha.1, hb.2]
        have h_eq : fX b - fX a = deriv fX z * (b - a) := by
          field_simp [(sub_pos.mpr hab).ne'] at hslope ⊢; linarith
        rw [h_eq, abs_mul, abs_of_pos (sub_pos.mpr hab)]
        exact (mul_le_mul (hderiv_bdd z ⟨lt_of_le_of_lt ha.1 hz.1, lt_of_lt_of_le hz.2 hb.2⟩)
          hba (sub_pos.mpr hab).le hA.le).trans (le_refl _)
      rcases lt_trichotomy u v with huv | rfl | hvu
      · rw [abs_sub_comm]
        exact (hmvt_lt u v hu hv huv).trans (le_max_right _ _)
      · simpa using hCosc_nn
      · exact (hmvt_lt v u hv hu hvu).trans (le_max_right _ _)
  have hIoc_sub_Icc : Set.Ioc (r⁻¹ * x) (r * x) ⊆ Set.Icc (r⁻¹ * x) (r * x) :=
    Set.Ioc_subset_Icc_self
  have hIoc_sub_Ioi : Set.Ioc (r⁻¹ * x) (r * x) ⊆ Set.Ioi (0 : ℝ) := fun z hz ↦
    lt_trans (mul_pos (inv_pos.mpr (by positivity)) hx) hz.1
  have hfX_int_Ioc : IntegrableOn fX (Set.Ioc (r⁻¹ * x) (r * x)) volume :=
    hfX_intOn.mono_set hIoc_sub_Ioi
  have h_le_int : L * fX y ≤ ∫ z in Set.Ioc (r⁻¹ * x) (r * x), (fX z + C_osc) := by
    have h_const : (∫ _z in Set.Ioc (r⁻¹ * x) (r * x), fX y) = L * fX y := by
      rw [← intervalIntegral.integral_of_le (by linarith : r⁻¹ * x ≤ r * x),
        intervalIntegral.integral_const, smul_eq_mul]
    rw [← h_const]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hfX_int_Ioc.add (integrableOn_const (hs := measure_Ioc_lt_top.ne)))
      measurableSet_Ioc fun z hz ↦ ?_
    have hz_mem := hIoc_sub_Icc hz
    linarith [(abs_le.mp (hosc y z hy hz_mem)).2]
  have h_int_split : (∫ z in Set.Ioc (r⁻¹ * x) (r * x), (fX z + C_osc)) =
      (∫ z in Set.Ioc (r⁻¹ * x) (r * x), fX z) + L * C_osc := by
    rw [integral_add hfX_int_Ioc (integrableOn_const (hs := measure_Ioc_lt_top.ne)),
      setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]
  have h_int_le_one : (∫ z in Set.Ioc (r⁻¹ * x) (r * x), fX z) ≤ 1 := by
    rw [← hfX_int]
    exact setIntegral_mono_set hfX_intOn (ae_of_all _ fun z ↦ hfX_nn z)
      hIoc_sub_Ioi.eventuallySubset
  have h_mul : L * fX y ≤ 1 + L * C_osc := by linarith
  have h_div := mul_le_mul_of_nonneg_left h_mul (inv_nonneg.mpr hL_pos.le)
  have h_eq1 : L⁻¹ * (L * fX y) = fX y := by field_simp [hL_pos.ne']
  have h_eq2 : L⁻¹ * (1 + L * C_osc) = L⁻¹ + C_osc := by field_simp [hL_pos.ne']
  rw [h_eq1, h_eq2] at h_div
  linarith

private lemma log_add_two_le_two_mul_log {n : ℕ} (hn : 2 ≤ n) :
    Real.log ((n : ℝ) + 2) ≤ 2 * Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2_le : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hle : (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by nlinarith
  rw [show 2 * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ 2) by
    rw [Real.log_pow, Nat.cast_ofNat]]
  exact Real.log_le_log (by positivity) hle

/-- **Almost sure consistency of the Mellin deconvolution density estimator**
(Theorem 3.3, `\label{th: converge-a.s-estimators}`):
under `AssumptionA` (`m ≥ ⌊s⌋ + 1`) and `AssumptionB1`, for independent strictly stationary
processes $X, U$ with geometric $\alpha$-mixing decay $\alpha_X(k), \alpha_U(k) \le a\rho^k$
($a > 0, 0 < \rho < 1$), $f_X \in \mathcal{F}_{x,r}(A, s)$, bounded log-density
$y f_Y(y) \le M_Y$ on $(0, \infty)$, and positive bandwidths $(b_n)$ satisfying $b_n \to 0$
and $n b_n^{1 + 2\kappa} / (\log n)^2 \to \infty$, we have $\widehat{f}_n(x) \to f_X(x)$ almost
surely. -/
theorem tendsto_ae_mellinDeconvEstimator {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K g fX : ℝ → ℝ} {m : ℕ} {κ c C D x r A s MY a ρ : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D)
    (hx : 0 < x) (hr : 1 < r) (hA_pos : 0 < A) (hs : 0 < s)
    (hm_ord : strictFloor s + 1 ≤ m)
    (hfX_cls : fX ∈ localHolderDensityClass x r A s)
    (hfY_log_bdd : ∀ y : ℝ, 0 < y → y * multConv fX g y ≤ MY)
    {X U : ℕ → Ω → ℝ}
    (hX_meas : ∀ j : ℕ, Measurable (X j)) (hU_meas : ∀ j : ℕ, Measurable (U j))
    (hX_stat : IsStationaryProcess X P) (hU_stat : IsStationaryProcess U P)
    (hXU_indep : IndepFun (fun ω (j : ℕ) ↦ X j ω) (fun ω (j : ℕ) ↦ U j ω) P)
    (hY0_law : P.map (fun ω ↦ X 0 ω * U 0 ω) =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦
        ENNReal.ofReal (multConv fX g y))
    (ha : 0 < a) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hX_mix : ∀ k : ℕ, natProcessAlphaMixing X P k ≤ a * ρ ^ k)
    (hU_mix : ∀ k : ℕ, natProcessAlphaMixing U P k ≤ a * ρ ^ k)
    {b : ℕ → ℝ} (hb_pos : ∀ n : ℕ, 0 < b n) (hb_tendsto : Tendsto b atTop (𝓝 0))
    (hnb_log : Tendsto (fun n : ℕ ↦
      (n : ℝ) * (b n) ^ (1 + 2 * κ) / (Real.log (n : ℝ)) ^ 2) atTop atTop) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦
        realMellinDeconvEstimator K g (b n) (fun j ω' ↦ X j ω' * U j ω') n x ω)
      atTop (𝓝 (fX x)) := by
  obtain ⟨hfX_meas, hfX_nn, hfX_int, _, _, _⟩ := mem_localHolderDensityClass_iff.mp hfX_cls
  have hfY_meas : Measurable (multConv fX g) :=
    measurable_multConv_of_measurable hfX_meas hB1.hg_meas
  have hfY_nn : ∀ y : ℝ, 0 ≤ multConv fX g y := fun y ↦ by
    rw [multConv_apply]
    exact setIntegral_nonneg measurableSet_Ioi fun u hu ↦
      mul_nonneg (mul_nonneg (hfX_nn u) (hB1.hg_nonneg _)) (inv_nonneg.mpr hu.le)
  let Y : ℕ → Ω → ℝ := fun j ω ↦ X j ω * U j ω
  have hY_meas : ∀ j : ℕ, Measurable (Y j) := fun j ↦ (hX_meas j).mul (hU_meas j)
  have hY_stat : IsStationaryProcess Y P :=
    isStationaryProcess_mul_of_indepFun hX_meas hU_meas hX_stat hU_stat hXU_indep
  have hY_law : ∀ j : ℕ, P.map (Y j) =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦
        ENNReal.ofReal (multConv fX g y) := fun j ↦ by
    rw [(hY_stat.identDistrib_coord j).map_eq]; exact hY0_law
  have hY_pos_ae : ∀ j : ℕ, ∀ᵐ ω ∂P, 0 < Y j ω := by
    intro j
    have h0 : P {ω | Y j ω ≤ 0} = 0 := by
      change P (Y j ⁻¹' Set.Iic 0) = 0
      rw [← Measure.map_apply (hY_meas j) measurableSet_Iic, hY_law j,
        withDensity_apply _ measurableSet_Iic]
      have hres : (volume.restrict (Set.Ioi (0 : ℝ))) (Set.Iic 0) = 0 := by
        rw [Measure.restrict_apply measurableSet_Iic,
          show Set.Iic (0 : ℝ) ∩ Set.Ioi (0 : ℝ) = ∅ by ext y; simp, measure_empty]
      exact setLIntegral_measure_zero _ _ hres
    filter_upwards [compl_mem_ae_iff.mpr h0] with ω hω using not_le.mp hω
  have hY_all_pos : ∀ᵐ ω ∂P, ∀ j : ℕ, 0 < Y j ω := ae_all_iff.mpr hY_pos_ae
  let Ypos : ℕ → Ω → ℝ := fun j ω ↦ posVal (Y j ω)
  have hYpos_meas : ∀ j : ℕ, Measurable (Ypos j) := fun j ↦ measurable_posVal.comp (hY_meas j)
  have hYpos_pos : ∀ j ω, 0 < Ypos j ω := fun j ω ↦ posVal_pos (Y j ω)
  have hYpos_stat : IsStationaryProcess Ypos P := hY_stat.comp_measurable measurable_posVal
  have hYpos_ae : ∀ j : ℕ, Ypos j =ᵐ[P] Y j := fun j ↦
    (hY_pos_ae j).mono fun ω hω ↦ posVal_of_pos hω
  have hYpos_law : ∀ j : ℕ, P.map (Ypos j) =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦
        ENNReal.ofReal (multConv fX g y) := fun j ↦ by
    rw [Measure.map_congr (hYpos_ae j)]; exact hY_law j
  have hYpos_mix : ∀ k : ℕ, natProcessAlphaMixing Ypos P k ≤ (2 * a) * ρ ^ k := fun k ↦ by
    calc natProcessAlphaMixing Ypos P k
        ≤ natProcessAlphaMixing Y P k := natProcessAlphaMixing_comp_le measurable_posVal k
      _ ≤ natProcessAlphaMixing X P k + natProcessAlphaMixing U P k :=
          natProcessAlphaMixing_mul_le hX_meas hU_meas hXU_indep k
      _ ≤ a * ρ ^ k + a * ρ ^ k := add_le_add (hX_mix k) (hU_mix k)
      _ = (2 * a) * ρ ^ k := by ring
  obtain ⟨C_B, c_B, hCB_pos, hcB_pos, hbern⟩ := bernstein_geom_alpha_mixing_complex
    hYpos_stat hYpos_meas (by positivity : 0 < 2 * a) hρ0 hρ1 hYpos_mix
  let D₁ : ℝ := (Real.pi * c * x)⁻¹ * ∫ u : ℝ, (1 + |u|) ^ κ * ‖kernelFourier K u‖
  let B₂ : ℝ := MY * (2 * Real.pi * c ^ 2 * x ^ 2)⁻¹ *
    ∫ u : ℝ, (1 + |u|) ^ (2 * κ) * ‖kernelFourier K u‖ ^ 2
  have hD₁_nn : 0 ≤ D₁ := by
    have := hB1.hc
    exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
  have hMY_nn : 0 ≤ MY := (mul_nonneg zero_le_one (hfY_nn 1)).trans (hfY_log_bdd 1 zero_lt_one)
  have hB₂_nn : 0 ≤ B₂ := by
    have := hB1.hc
    exact mul_nonneg (mul_nonneg hMY_nn (by positivity)) (integral_nonneg fun _ ↦ by positivity)
  obtain ⟨C_bias, hCbias_pos, hbias⟩ := bias_upper_bound (Ω := Ω) (P := P) hA hB1
    hx hr hA_pos hs hm_ord (n := 1) le_rfl
  obtain ⟨M₀, hM₀_pos, hM₀_bdd⟩ := localHolderDensityClass_uniform_bound hx hr hA_pos hs
  obtain ⟨M_K, hMK⟩ := hA.hK_bdd
  have hMK_nn : 0 ≤ M_K := (abs_nonneg _).trans (hMK 0)
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr
  have h_mean_bias : ∀ᶠ n : ℕ in atTop,
      |∫ ω, realMellinDeconvEstimator K g (b n) Ypos n x ω ∂P - fX x| ≤
        C_bias * (b n) ^ s := by
    filter_upwards [eventually_ge_atTop 1, hb_tendsto.eventually (Iic_mem_nhds hlogr_pos)] with
      n hn hbr
    let Yconst : ℕ → Ω → ℝ := fun _ ω ↦ Ypos 0 ω
    have heq_mean : (∫ ω, realMellinDeconvEstimator K g (b n) Ypos n x ω ∂P) =
        ∫ ω, realMellinDeconvEstimator K g (b n) Yconst 1 x ω ∂P := by
      rw [expectation_mellinDeconvEstimator_eq hA hB1 hfX_meas hfX_nn hfX_int (hb_pos n) hn
          (fun j _ ↦ hYpos_meas j) (fun j _ ↦ hYpos_law j) hx,
        expectation_mellinDeconvEstimator_eq hA hB1 hfX_meas hfX_nn hfX_int (hb_pos n) le_rfl
          (fun _ _ ↦ hYpos_meas 0) (fun _ _ ↦ hYpos_law 0) hx]
    have hS_bdd : BddAbove {e : ℝ | ∃ (fX' : ℝ → ℝ) (Y' : ℕ → Ω → ℝ),
        fX' ∈ localHolderDensityClass x r A s ∧
        (∀ j < 1, Measurable (Y' j)) ∧
        (∀ j < 1, P.map (Y' j) =
          (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦
            ENNReal.ofReal (multConv fX' g y)) ∧
        e = |∫ ω, realMellinDeconvEstimator K g (b n) Y' 1 x ω ∂P - fX' x|} := by
      refine ⟨2 * (r * M₀ * M_K) + M₀, ?_⟩
      rintro _ ⟨fX', Y', hfX', hYm', hYl', rfl⟩
      obtain ⟨hfXm', hfXnn', hfXi', _, _, _⟩ := mem_localHolderDensityClass_iff.mp hfX'
      rw [expectation_mellinDeconvEstimator_eq hA hB1 hfXm' hfXnn' hfXi' (hb_pos n) le_rfl
        hYm' hYl' hx]
      have hx_mem : x ∈ Set.Icc (r⁻¹ * x) (r * x) :=
        ⟨(mul_le_of_le_one_left hx.le (inv_le_one_of_one_le₀ hr.le)),
          le_mul_of_one_le_left hx.le hr.le⟩
      have h_int_bdd : |∫ u in (-1 : ℝ)..1,
          Real.exp (-(b n) * u) * fX' (x * Real.exp (-(b n) * u)) * K u| ≤
          2 * (r * M₀ * M_K) := by
        have h_est_le : ∀ u ∈ Set.Icc (-1 : ℝ) 1,
            |Real.exp (-(b n) * u) * fX' (x * Real.exp (-(b n) * u)) * K u| ≤ r * M₀ * M_K := by
          intro u hu
          have hexp_le : Real.exp (-(b n) * u) ≤ r :=
            (Real.exp_le_exp.mpr (by nlinarith [hu.1, hu.2, hb_pos n])).trans_eq
              (Real.exp_log (by positivity))
          have hexp_ge : r⁻¹ ≤ Real.exp (-(b n) * u) :=
            (by rw [Real.exp_neg, Real.exp_log (by positivity)] : r⁻¹ = Real.exp (-Real.log r)) ▸
              Real.exp_le_exp.mpr (by nlinarith [hu.1, hu.2, hb_pos n])
          have hmem : x * Real.exp (-(b n) * u) ∈ Set.Icc (r⁻¹ * x) (r * x) :=
            ⟨by nlinarith, by nlinarith⟩
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_nonneg (hfXnn' _)]
          exact mul_le_mul (mul_le_mul hexp_le (hM₀_bdd fX' hfX' _ hmem) (hfXnn' _)
            (by positivity)) (hMK u) (abs_nonneg _) (by positivity)
        calc |∫ u in (-1 : ℝ)..1, Real.exp (-(b n) * u) * fX' (x * Real.exp (-(b n) * u)) * K u|
            ≤ ∫ u in (-1 : ℝ)..1,
                |Real.exp (-(b n) * u) * fX' (x * Real.exp (-(b n) * u)) * K u| :=
              intervalIntegral.abs_integral_le_integral_abs (by norm_num)
          _ ≤ ∫ _u in (-1 : ℝ)..1, (r * M₀ * M_K) :=
              intervalIntegral.integral_mono_on (by norm_num)
                (by
                  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
                  refine (integrableOn_const (C := r * M₀ * M_K)
                    (hs := measure_Ioc_lt_top.ne)).mono' ?_ ?_
                  · have hf_meas : Measurable (fun u : ℝ ↦
                        |Real.exp (-(b n) * u) * fX' (x * Real.exp (-(b n) * u)) * K u|) :=
                      continuous_abs.measurable.comp
                        (((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
                          (hfXm'.comp (measurable_const.mul (Real.measurable_exp.comp
                            (measurable_const.mul measurable_id))))).mul
                          hA.hK_meas)
                    exact hf_meas.aestronglyMeasurable.restrict
                  · rw [ae_restrict_iff' measurableSet_Ioc]
                    refine .of_forall fun u hu ↦ ?_
                    rw [Real.norm_of_nonneg (abs_nonneg _)]
                    exact h_est_le u (Set.Ioc_subset_Icc_self hu))
                intervalIntegrable_const fun u hu ↦ h_est_le u hu
          _ = 2 * (r * M₀ * M_K) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      exact (abs_sub _ _).trans (add_le_add h_int_bdd
        ((abs_of_nonneg (hfXnn' x)).trans_le (hM₀_bdd fX' hfX' x hx_mem)))
    rw [heq_mean]
    exact (le_csSup hS_bdd ⟨fX, Yconst, hfX_cls, fun _ _ ↦ hYpos_meas 0,
      fun _ _ ↦ hYpos_law 0, rfl⟩).trans (hbias (b n) (hb_pos n) hbr)
  have h_mean_tendsto :
      Tendsto (fun n : ℕ ↦ ∫ ω, realMellinDeconvEstimator K g (b n) Ypos n x ω ∂P)
        atTop (𝓝 (fX x)) := by
    have hpow0 : Tendsto (fun n : ℕ ↦ C_bias * (b n) ^ s) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (b n) ^ s) atTop (𝓝 ((0 : ℝ) ^ s)) :=
        hb_tendsto.rpow_const (Or.inr hs.le)
      rw [Real.zero_rpow hs.ne'] at h1
      simpa using h1.const_mul C_bias
    rw [← sub_zero (fX x)]
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hpow0 (.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [h_mean_bias] with n hn
    simpa [Real.norm_eq_abs] using hn
  have h_ae_fluc : ∀ {ε : ℝ}, 0 < ε →
      ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
        |realMellinDeconvEstimator K g (b n) Ypos n x ω -
          ∫ ω', realMellinDeconvEstimator K g (b n) Ypos n x ω' ∂P| < ε := by
    intro ε hε
    let Kε : ℝ := B₂ + ε * D₁ + 1
    have hKε_pos : 0 < Kε := by positivity
    let Mε : ℝ := 8 * Kε / (c_B * ε ^ 2)
    have h_ev : ∀ᶠ n : ℕ in atTop,
        P.real {ω | ε ≤ |realMellinDeconvEstimator K g (b n) Ypos n x ω -
            ∫ ω', realMellinDeconvEstimator K g (b n) Ypos n x ω' ∂P|} ≤
          (2 * C_B) * (1 / ((n + 2 : ℕ) : ℝ) ^ 2) := by
      filter_upwards [eventually_ge_atTop 3, hb_tendsto.eventually (Iic_mem_nhds zero_lt_one),
        hnb_log.eventually (eventually_ge_atTop Mε)] with n hn3 hb1 hM
      have hn1 : 1 ≤ n := by omega
      have hn2 : 2 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hbn_pos := hb_pos n
      let prof := summandProfile P K g κ (b n) x (Ypos 0)
      let ψ₁ : ℝ → ℝ := fun y ↦ (prof y).re
      let ψ₂ : ℝ → ℝ := fun y ↦ (prof y).im
      have hprof_meas : Measurable prof :=
        measurable_summandProfile P K g hA hB1 hx (hYpos_meas 0) (hYpos_pos 0)
      have hψ₁_meas : Measurable ψ₁ := Complex.continuous_re.measurable.comp hprof_meas
      have hψ₂_meas : Measurable ψ₂ := Complex.continuous_im.measurable.comp hprof_meas
      have hcomp_eq : ∀ j ω, ((ψ₁ (Ypos j ω) : ℂ) + (ψ₂ (Ypos j ω) : ℂ) * I) =
          centeredSummand P K g κ (b n) x Ypos j ω := fun j ω ↦ by
        rw [centeredSummand_eq_summandProfile K g κ (b n) x hYpos_stat hYpos_pos j ω]
        exact Complex.re_add_im (prof (Ypos j ω))
      have hmean : ∫ ω, ((ψ₁ (Ypos 0 ω) : ℂ) + (ψ₂ (Ypos 0 ω) : ℂ) * I) ∂P = 0 := by
        simp_rw [hcomp_eq 0]
        exact integral_centeredSummand_zero_eq_zero hA hB1 hbn_pos hb1 hx hYpos_meas hYpos_pos
      have hbdd : ∀ j ω, ‖(ψ₁ (Ypos j ω) : ℂ) + (ψ₂ (Ypos j ω) : ℂ) * I‖ ≤ D₁ := fun j ω ↦ by
        rw [hcomp_eq j ω]
        exact norm_centeredSummand_le hA hB1 hbn_pos hb1 hx hYpos_pos j ω
      have hvar : ∫ ω, ‖(ψ₁ (Ypos 0 ω) : ℂ) + (ψ₂ (Ypos 0 ω) : ℂ) * I‖ ^ 2 ∂P ≤
          B₂ * b n := by
        simp_rw [hcomp_eq 0]
        exact expectation_norm_sq_centeredSummand_le hA hB1 hbn_pos hb1 hx hYpos_meas hYpos_pos
          hfY_meas hfY_nn hfY_log_bdd (hYpos_law 0)
      let εn : ℝ := ε * (b n) ^ (1 + κ)
      have hεn_pos : 0 < εn := mul_pos hε (Real.rpow_pos_of_pos hbn_pos _)
      have hset_eq : {ω | ε ≤ |realMellinDeconvEstimator K g (b n) Ypos n x ω -
            ∫ ω', realMellinDeconvEstimator K g (b n) Ypos n x ω' ∂P|} =
          {ω | εn ≤ (n : ℝ)⁻¹ * ‖∑ j ∈ Finset.range n,
            ((ψ₁ (Ypos j ω) : ℂ) + (ψ₂ (Ypos j ω) : ℂ) * I)‖} := by
        ext ω; simp only [Set.mem_ofPred_eq, hcomp_eq,
          abs_realMellinDeconvEstimator_sub_expectation_eq hA hB1 hbn_pos hb1 hx
            hYpos_meas hYpos_pos hn1 ω]
        dsimp only [εn]
        have hbk_pos : 0 < (b n) ^ (1 + κ) := Real.rpow_pos_of_pos hbn_pos _
        rw [le_inv_mul_iff₀ hbk_pos, mul_comm ((b n) ^ (1 + κ)) ε]
      by_cases hD0 : D₁ = 0
      · have h_empty : {ω | ε ≤ |realMellinDeconvEstimator K g (b n) Ypos n x ω -
            ∫ ω', realMellinDeconvEstimator K g (b n) Ypos n x ω' ∂P|} = ∅ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
          rw [abs_realMellinDeconvEstimator_sub_expectation_eq hA hB1 hbn_pos hb1 hx
            hYpos_meas hYpos_pos hn1 ω]
          have hnorm_zero : ‖∑ j ∈ Finset.range n, centeredSummand P K g κ (b n) x Ypos j ω‖ =
              0 := by
            refine le_antisymm ?_ (norm_nonneg _)
            calc ‖∑ j ∈ Finset.range n, centeredSummand P K g κ (b n) x Ypos j ω‖
                ≤ ∑ j ∈ Finset.range n, ‖centeredSummand P K g κ (b n) x Ypos j ω‖ :=
                  norm_sum_le _ _
              _ ≤ ∑ _j ∈ Finset.range n, D₁ := Finset.sum_le_sum fun j _ ↦
                  norm_centeredSummand_le hA hB1 hbn_pos hb1 hx hYpos_pos j ω
              _ = 0 := by simp [hD0]
          rw [hnorm_zero, mul_zero, mul_zero]
          exact hε
        rw [h_empty, measureReal_empty]
        positivity
      have hD_pos : 0 < D₁ := lt_of_le_of_ne hD₁_nn (Ne.symm hD0)
      have hbern_n := hbern hψ₁_meas hψ₂_meas hmean hbdd hvar n εn hn1 hεn_pos
      rw [← hset_eq] at hbern_n
      have hlog_n_pos : 0 < Real.log (n : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hlog_np2_pos : 0 < Real.log ((n : ℝ) + 2) :=
        Real.log_pos (by linarith [hn_pos])
      have hlog_sq_le : (Real.log ((n : ℝ) + 2)) ^ 2 ≤ 4 * (Real.log (n : ℝ)) ^ 2 := by
        have h := log_add_two_le_two_mul_log hn2
        calc (Real.log ((n : ℝ) + 2)) ^ 2 ≤ (2 * Real.log (n : ℝ)) ^ 2 :=
              pow_le_pow_left₀ hlog_np2_pos.le h 2
          _ = 4 * (Real.log (n : ℝ)) ^ 2 := by ring
      have hdenom_le : B₂ * b n + εn * D₁ ≤ Kε * b n := by
        have hb1k : (b n) ^ (1 + κ) ≤ b n := by
          calc (b n) ^ (1 + κ) ≤ (b n) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge hbn_pos hb1 (by linarith [hA.hκ])
            _ = b n := Real.rpow_one _
        have h_term : ε * (b n) ^ (1 + κ) * D₁ ≤ ε * b n * D₁ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb1k hε.le) hD₁_nn
        dsimp only [εn, Kε]; linarith [hbn_pos]
      have h_bpow_eq : ((b n) ^ (1 + κ)) ^ 2 = b n * (b n) ^ (1 + 2 * κ) := by
        rw [← Real.rpow_natCast ((b n) ^ (1 + κ)) 2, ← Real.rpow_mul hbn_pos.le, Nat.cast_ofNat,
          show (1 + κ) * 2 = 1 + (1 + 2 * κ) by ring, Real.rpow_add hbn_pos, Real.rpow_one]
      have hdenom_pos : 0 < B₂ * b n + εn * D₁ :=
        add_pos_of_nonneg_of_pos (mul_nonneg hB₂_nn hbn_pos.le) (mul_pos hεn_pos hD_pos)
      have h_num_ge : 2 * Real.log ((n : ℝ) + 2) ≤
          c_B * εn ^ 2 * (n : ℝ) / (Real.log ((n : ℝ) + 2) * (B₂ * b n + εn * D₁)) := by
        have hnb_ge : (Mε / 4) * (Real.log ((n : ℝ) + 2)) ^ 2 ≤
            (n : ℝ) * (b n) ^ (1 + 2 * κ) := by
          have h1 : Mε * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) * (b n) ^ (1 + 2 * κ) :=
            (le_div_iff₀ (sq_pos_of_pos hlog_n_pos)).mp hM
          have h2 : (Mε / 4) * (Real.log ((n : ℝ) + 2)) ^ 2 ≤ Mε * (Real.log (n : ℝ)) ^ 2 := by
            have hMε_nn : 0 ≤ Mε := by dsimp only [Mε]; positivity
            calc (Mε / 4) * (Real.log ((n : ℝ) + 2)) ^ 2
                ≤ (Mε / 4) * (4 * (Real.log (n : ℝ)) ^ 2) :=
                  mul_le_mul_of_nonneg_left hlog_sq_le (by positivity)
              _ = Mε * (Real.log (n : ℝ)) ^ 2 := by ring
          exact h2.trans h1
        have h3 : (Mε / 4) * Real.log ((n : ℝ) + 2) ≤
            (n : ℝ) * (b n) ^ (1 + 2 * κ) / Real.log ((n : ℝ) + 2) := by
          rw [le_div_iff₀ hlog_np2_pos]; convert hnb_ge using 1; ring
        have h4 : 2 * Real.log ((n : ℝ) + 2) =
            (c_B * ε ^ 2 / Kε) * ((Mε / 4) * Real.log ((n : ℝ) + 2)) := by
          dsimp only [Mε]; field_simp [hcB_pos.ne', hε.ne', hKε_pos.ne']; ring
        have h5 : (c_B * ε ^ 2 / Kε) *
              ((n : ℝ) * (b n) ^ (1 + 2 * κ) / Real.log ((n : ℝ) + 2)) =
            c_B * εn ^ 2 * (n : ℝ) / (Real.log ((n : ℝ) + 2) * (Kε * b n)) := by
          dsimp only [εn]; rw [mul_pow, h_bpow_eq]
          field_simp [hlog_np2_pos.ne', hKε_pos.ne', hbn_pos.ne']
        have h6 : c_B * εn ^ 2 * (n : ℝ) / (Real.log ((n : ℝ) + 2) * (Kε * b n)) ≤
            c_B * εn ^ 2 * (n : ℝ) / (Real.log ((n : ℝ) + 2) * (B₂ * b n + εn * D₁)) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hlog_np2_pos hdenom_pos)
            (mul_le_mul_of_nonneg_left hdenom_le hlog_np2_pos.le)
        rw [h4]
        exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (h5 ▸ h6)
      have hexp_le : Real.exp (-c_B * εn ^ 2 * (n : ℝ) /
            (Real.log ((n : ℝ) + 2) * (B₂ * b n + εn * D₁))) ≤
          1 / ((n + 2 : ℕ) : ℝ) ^ 2 := by
        have hle_neg : -c_B * εn ^ 2 * (n : ℝ) /
              (Real.log ((n : ℝ) + 2) * (B₂ * b n + εn * D₁)) ≤
            (-2 : ℝ) * Real.log ((n : ℝ) + 2) := by
          rw [neg_mul, neg_mul, neg_div,
            show (-2 : ℝ) * Real.log ((n : ℝ) + 2) = -(2 * Real.log ((n : ℝ) + 2)) by ring,
            neg_le_neg_iff]
          exact h_num_ge
        calc Real.exp (-c_B * εn ^ 2 * (n : ℝ) /
              (Real.log ((n : ℝ) + 2) * (B₂ * b n + εn * D₁)))
            ≤ Real.exp ((-2 : ℝ) * Real.log ((n : ℝ) + 2)) := Real.exp_le_exp.mpr hle_neg
          _ = ((n : ℝ) + 2) ^ (-2 : ℝ) := by
              rw [Real.rpow_def_of_pos (by positivity), mul_comm]
          _ = 1 / ((n + 2 : ℕ) : ℝ) ^ 2 := by
              push_cast; rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg
                (by positivity), Real.rpow_natCast, one_div]
      have hpow3_le : ((n : ℝ) + 2) ^ (-3 : ℝ) ≤ 1 / ((n + 2 : ℕ) : ℝ) ^ 2 := by
        have hge1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [hn_pos]
        have hnp : ((n : ℝ) + 2) ^ (-3 : ℝ) ≤ ((n : ℝ) + 2) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)
        refine hnp.trans_eq ?_
        push_cast; rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
          Real.rpow_natCast, one_div]
      calc P.real {ω | ε ≤ |realMellinDeconvEstimator K g (b n) Ypos n x ω -
              ∫ ω', realMellinDeconvEstimator K g (b n) Ypos n x ω' ∂P|}
          ≤ C_B * Real.exp (-c_B * εn ^ 2 * (n : ℝ) /
                (Real.log ((n : ℝ) + 2) * (B₂ * b n + εn * D₁))) +
              C_B * ((n : ℝ) + 2) ^ (-3 : ℝ) := hbern_n
        _ ≤ C_B * (1 / ((n + 2 : ℕ) : ℝ) ^ 2) + C_B * (1 / ((n + 2 : ℕ) : ℝ) ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hexp_le hCB_pos.le)
              (mul_le_mul_of_nonneg_left hpow3_le hCB_pos.le)
        _ = (2 * C_B) * (1 / ((n + 2 : ℕ) : ℝ) ^ 2) := by ring
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp h_ev
    let s : ℕ → Set Ω := fun n ↦ {ω | ε ≤ |realMellinDeconvEstimator K g (b n) Ypos n x ω -
      ∫ ω', realMellinDeconvEstimator K g (b n) Ypos n x ω' ∂P|}
    let maj : ℕ → ℝ := fun n ↦ if n < N₀ then 1 else (2 * C_B) * (1 / ((n + 2 : ℕ) : ℝ) ^ 2)
    have hmaj_sum : Summable maj := by
      have hbase : Summable (fun n : ℕ ↦ (2 * C_B) * (1 / ((n + 2 : ℕ) : ℝ) ^ 2)) :=
        ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
          (fun a b hab ↦ by omega)).mul_left (2 * C_B)
      rw [← summable_nat_add_iff N₀] at hbase ⊢
      refine hbase.congr fun n ↦ ?_
      simp [maj, show ¬ n + N₀ < N₀ by omega]
    have hP_le : ∀ n : ℕ, P (s n) ≤ ENNReal.ofReal (maj n) := fun n ↦ by
      by_cases hn : n < N₀
      · simp only [maj, hn, ↓reduceIte, ENNReal.ofReal_one]
        exact prob_le_one
      · push Not at hn
        simp only [maj, show ¬ n < N₀ by omega, ↓reduceIte]
        rw [← ENNReal.ofReal_toReal (measure_ne_top P (s n))]
        exact ENNReal.ofReal_le_ofReal (by simpa only [Measure.real_def] using hN₀ n hn)
    have htsum_ne_top : ∑' n : ℕ, P (s n) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hP_le)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by
        dsimp only [maj]; split_ifs
        · exact zero_le_one
        · exact mul_nonneg (by positivity) (by positivity)) hmaj_sum]
      exact ENNReal.ofReal_ne_top
    filter_upwards [MeasureTheory.ae_eventually_notMem htsum_ne_top] with ω hω
    refine hω.mono fun n hn ↦ ?_
    simpa only [s, Set.mem_ofPred_eq, not_le] using hn
  have h_ae_zero : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ realMellinDeconvEstimator K g (b n) Ypos n x ω -
        ∫ ω', realMellinDeconvEstimator K g (b n) Ypos n x ω' ∂P) atTop (𝓝 0) := by
    have hall : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
        |realMellinDeconvEstimator K g (b n) Ypos n x ω -
          ∫ ω', realMellinDeconvEstimator K g (b n) Ypos n x ω' ∂P| < ((k + 1 : ℕ) : ℝ)⁻¹ :=
      ae_all_iff.mpr fun k ↦ h_ae_fluc (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k)))
    filter_upwards [hall] with ω hω
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hω k)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    exact (hN n hn).trans (by simpa only [one_div, Nat.cast_add, Nat.cast_one] using hk)
  filter_upwards [h_ae_zero, hY_all_pos] with ω hfluc hpos
  have hest_eq : ∀ n : ℕ,
      realMellinDeconvEstimator K g (b n) Y n x ω =
        realMellinDeconvEstimator K g (b n) Ypos n x ω := fun n ↦ by
    simp only [realMellinDeconvEstimator_def, mellinDeconvEstimator_def]
    congr 1; congr 1
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    have hsum : (∑ j ∈ Finset.range n, (Y j ω : ℂ) ^ ((p : ℂ) * I)) =
        ∑ j ∈ Finset.range n, (Ypos j ω : ℂ) ^ ((p : ℂ) * I) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [show Ypos j ω = Y j ω from posVal_of_pos (hpos j)]
    dsimp only; rw [hsum]
  refine Tendsto.congr (fun n ↦ (hest_eq n).symm) ?_
  have hsum : Tendsto (fun n : ℕ ↦
      (realMellinDeconvEstimator K g (b n) Ypos n x ω -
        ∫ ω', realMellinDeconvEstimator K g (b n) Ypos n x ω' ∂P) +
      ∫ ω', realMellinDeconvEstimator K g (b n) Ypos n x ω' ∂P) atTop (𝓝 (0 + fX x)) :=
    hfluc.add h_mean_tendsto
  simpa using hsum

end AlmostSureConsistency

end Papers.arxiv_2403_13410
