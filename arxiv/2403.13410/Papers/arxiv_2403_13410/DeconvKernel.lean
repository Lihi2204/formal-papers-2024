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

public import Papers.arxiv_2403_13410.ConvolutionAndMixing

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Deconvolution Kernel Decay and Norm Bounds

This module establishes the uniform sup-norm, logarithmic tail, continuity, $L^1$, and $L^\nu$
($\nu \ge 1$) bounds together with real-valuedness for the Mellin deconvolution kernel
$W_b(u) = \frac{1}{2\pi} \int_{-\infty}^{+\infty} e^{-ipu} \frac{K^{ft}(p)}{g^{mt}(p/b)}\,dp$
(Section 5.1, `eq:62`, `eq:63`, and `eq:568`–`eq:570`).

## Main declarations

- `Papers.«arxiv-2403.13410».deconvIntegrand`: Fourier integrand $K^{ft}(p) / g^{mt}(p/b)$.
- `Papers.«arxiv-2403.13410».norm_deconvKernel_le`: uniform sup-norm bound
  $\|W_b(u)\| \le C_0 b^{-\kappa}$ (`eq:62`).
- `Papers.«arxiv-2403.13410».abs_log_mul_norm_deconvKernel_le`: logarithmic tail bound
  $|u|\,\|W_b(u)\| \le C_1 b^{-\kappa}$ (`eq:63`).
- `Papers.«arxiv-2403.13410».integral_norm_deconvKernel_le` and
  `Papers.«arxiv-2403.13410».integral_norm_rpow_deconvKernel_le`: uniform $L^1$ and $L^\nu$ bounds
  on $W_b$ (`eq:568`–`eq:570`).
- `Papers.«arxiv-2403.13410».continuous_deconvKernel`,
  `Papers.«arxiv-2403.13410».integrable_norm_deconvKernel`,
  `Papers.«arxiv-2403.13410».integrable_norm_rpow_deconvKernel`, and
  `Papers.«arxiv-2403.13410».im_deconvKernel_eq_zero`: regularity, integrability, and reality of
  $W_b$.

## Source correspondence

- `main.tex` (`arXiv:2403.13410`): Section 5.1 (`eq:62`, `eq:63`,
  and `eq:568`–`eq:570`).

## Formalization notes

- The $L^1$ and $L^\nu$ estimates use the sharpened derivative decay $(1 + |p|)^{-\kappa - 1}$ in
  `AssumptionB1` and derivative integrability in `AssumptionA`, together with $\kappa > 1/2$ and
  $|p|^{2\kappa}\|(K^{ft})'(p)\|^2 \in L^1(\mathbb{R})$ for the $L^2$-Plancherel tail bound; see
  `Papers/arxiv-2403.13410/README.md`.
-/

public section

namespace Papers.arxiv_2403_13410

open MeasureTheory Complex Filter ProbabilityTheory
open scoped Topology FourierTransform

/-! ### 1. Deconvolution Integrand and Pointwise Bounds -/

/-- Fourier integrand $p \mapsto K^{ft}(p) / g^{mt}(p/b)$ of `deconvKernel`. -/
noncomputable def deconvIntegrand (K g : ℝ → ℝ) (b p : ℝ) : ℂ :=
  kernelFourier K p / mellinOne g (p / b)

lemma deconvIntegrand_def (K g : ℝ → ℝ) (b : ℝ) :
    deconvIntegrand K g b = fun p : ℝ ↦ kernelFourier K p / mellinOne g (p / b) := by
  rfl

@[simp]
lemma deconvIntegrand_apply (K g : ℝ → ℝ) (b p : ℝ) :
    deconvIntegrand K g b p = kernelFourier K p / mellinOne g (p / b) := by
  rfl

private noncomputable def deconvIntegrandDeriv (K g : ℝ → ℝ) (b p : ℝ) : ℂ :=
  (deriv (kernelFourier K) p * mellinOne g (p / b) -
    kernelFourier K p * (deriv (mellinOne g) (p / b) * (b : ℂ)⁻¹)) /
    mellinOne g (p / b) ^ 2

private lemma norm_mellinOne_div_inv_le {g : ℝ → ℝ} {κ c C D : ℝ}
    (hB1 : AssumptionB1 g κ c C D) (b p : ℝ) :
    ‖mellinOne g (p / b)‖⁻¹ ≤ c⁻¹ * (1 + |p / b|) ^ κ := by
  have := hB1.hc
  have h1 : c * (1 + |p / b|) ^ (-κ) ≤ ‖mellinOne g (p / b)‖ := hB1.hg_lower (p / b)
  rw [Real.rpow_neg (by positivity), ← one_div] at h1
  rw [inv_le_comm₀ (norm_pos_iff.mpr (mellinOne_ne_zero_of_assumptionB1 hB1 (p / b)))
    (by positivity)]
  calc (c⁻¹ * (1 + |p / b|) ^ κ)⁻¹ = c * ((1 + |p / b|) ^ κ)⁻¹ := by
        rw [mul_inv, inv_inv, mul_comm]
    _ ≤ ‖mellinOne g (p / b)‖ := by simpa [one_div] using h1

lemma norm_deconvIntegrand_le {K g : ℝ → ℝ} {κ c C D : ℝ}
    (hB1 : AssumptionB1 g κ c C D) {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (p : ℝ) :
    ‖deconvIntegrand K g b p‖ ≤ c⁻¹ * b ^ (-κ) * ((1 + |p|) ^ κ * ‖kernelFourier K p‖) := by
  dsimp only [deconvIntegrand]
  rw [norm_div, div_eq_mul_inv]
  have hinv := norm_mellinOne_div_inv_le hB1 b p
  have hpb_eq : 1 + |p / b| = (b + |p|) * b⁻¹ := by
    rw [abs_div, abs_of_pos hb]; field_simp [hb.ne']
  have hpb_rpow : (1 + |p / b|) ^ κ ≤ (1 + |p|) ^ κ * b ^ (-κ) := by
    rw [hpb_eq, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hb.le,
      ← Real.rpow_neg hb.le]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (by linarith) hB1.hκ.le) (by positivity)
  have := hB1.hc
  calc ‖kernelFourier K p‖ * ‖mellinOne g (p / b)‖⁻¹
      ≤ ‖kernelFourier K p‖ * (c⁻¹ * ((1 + |p|) ^ κ * b ^ (-κ))) := by
        gcongr; exact hinv.trans (mul_le_mul_of_nonneg_left hpb_rpow (by positivity))
    _ = c⁻¹ * b ^ (-κ) * ((1 + |p|) ^ κ * ‖kernelFourier K p‖) := by ring

lemma integrable_deconvIntegrand {K g : ℝ → ℝ} {m : ℕ} {κ c C D : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D) {b : ℝ} (hb : 0 < b) :
    Integrable (deconvIntegrand K g b) volume := by
  have hcont : Continuous (deconvIntegrand K g b) :=
    (continuous_kernelFourier (integrable_kernel_of_assumptionA hA)).div
      (hB1.hg_diff.continuous.comp (continuous_id.div_const b))
      (fun p ↦ mellinOne_ne_zero_of_assumptionB1 hB1 (p / b))
  have := hB1.hc
  refine ((integrable_rpow_one_add_mul_norm_kernelFourier hA).const_mul
    (c⁻¹ * (max 1 b⁻¹) ^ κ)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only [deconvIntegrand]
  rw [norm_div, div_eq_mul_inv]
  have hinv := norm_mellinOne_div_inv_le hB1 b p
  have hpb : 1 + |p / b| ≤ max 1 b⁻¹ * (1 + |p|) := by
    rw [abs_div, abs_of_pos hb, div_eq_mul_inv]
    rcases le_or_gt 1 b with h1' | h1'
    · have hp_le : |p| * b⁻¹ ≤ |p| :=
        mul_le_of_le_one_right (abs_nonneg p) ((inv_le_one₀ hb).mpr h1')
      have hmax1 : (1 : ℝ) ≤ max 1 b⁻¹ := le_max_left 1 b⁻¹
      have hp_mul : |p| ≤ max 1 b⁻¹ * |p| := le_mul_of_one_le_left (abs_nonneg p) hmax1
      linarith
    · have : 1 ≤ b⁻¹ := (one_le_inv₀ hb).mpr h1'.le
      have : b⁻¹ ≤ max 1 b⁻¹ := le_max_right _ _
      nlinarith [abs_nonneg p]
  have hpb_rpow : (1 + |p / b|) ^ κ ≤ (max 1 b⁻¹) ^ κ * (1 + |p|) ^ κ := by
    calc (1 + |p / b|) ^ κ ≤ (max 1 b⁻¹ * (1 + |p|)) ^ κ :=
          Real.rpow_le_rpow (by positivity) hpb hB1.hκ.le
      _ = (max 1 b⁻¹) ^ κ * (1 + |p|) ^ κ := Real.mul_rpow (by positivity) (by positivity)
  calc ‖kernelFourier K p‖ * ‖mellinOne g (p / b)‖⁻¹
      ≤ ‖kernelFourier K p‖ * (c⁻¹ * ((max 1 b⁻¹) ^ κ * (1 + |p|) ^ κ)) := by
        gcongr; exact hinv.trans (mul_le_mul_of_nonneg_left hpb_rpow (by positivity))
    _ = c⁻¹ * (max 1 b⁻¹) ^ κ * ((1 + |p|) ^ κ * ‖kernelFourier K p‖) := by ring

lemma memLp_two_and_integral_norm_sq_deconvIntegrand {K g : ℝ → ℝ} {m : ℕ} {κ c C D : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D) {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    MemLp (deconvIntegrand K g b) 2 volume ∧
      ∫ p : ℝ, ‖deconvIntegrand K g b p‖ ^ 2 ≤
        c⁻¹ ^ 2 * (∫ p : ℝ, (1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) * b ^ (-2 * κ) := by
  have hdom_int := (integrable_rpow_two_mul_norm_sq_kernelFourier hA).const_mul
    (c⁻¹ ^ 2 * b ^ (-2 * κ))
  have hpt : ∀ p : ℝ, ‖deconvIntegrand K g b p‖ ^ 2 ≤
      c⁻¹ ^ 2 * b ^ (-2 * κ) * ((1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) := by
    intro p
    calc ‖deconvIntegrand K g b p‖ ^ 2
        ≤ (c⁻¹ * b ^ (-κ) * ((1 + |p|) ^ κ * ‖kernelFourier K p‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_deconvIntegrand_le hB1 hb hb1 p) 2
      _ = c⁻¹ ^ 2 * (b ^ (-κ) * b ^ (-κ)) *
            (((1 + |p|) ^ κ * (1 + |p|) ^ κ) * ‖kernelFourier K p‖ ^ 2) := by
          ring
      _ = c⁻¹ ^ 2 * b ^ (-2 * κ) * ((1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) := by
          rw [← Real.rpow_add hb, ← Real.rpow_add (by positivity)]
          congr 2 <;> congr 1 <;> ring
  have hsq_int : Integrable (fun p : ℝ ↦ ‖deconvIntegrand K g b p‖ ^ 2) volume :=
    hdom_int.mono' ((integrable_deconvIntegrand hA hB1 hb).aestronglyMeasurable.norm.pow 2)
      (Filter.Eventually.of_forall fun p ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt p)
  refine ⟨(memLp_two_iff_integrable_sq_norm
    (integrable_deconvIntegrand hA hB1 hb).aestronglyMeasurable).mpr hsq_int, ?_⟩
  calc ∫ p : ℝ, ‖deconvIntegrand K g b p‖ ^ 2
      ≤ ∫ p : ℝ, c⁻¹ ^ 2 * b ^ (-2 * κ) * ((1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) :=
        integral_mono hsq_int hdom_int hpt
    _ = c⁻¹ ^ 2 * (∫ p : ℝ, (1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) * b ^ (-2 * κ) := by
        rw [integral_const_mul]; ring

/-- Uniform sup-norm bound on the deconvolution kernel (`eq:62`):
$\|W_b(u)\| \le C_0 b^{-\kappa}$ for all $b \in (0, 1]$ and $u \in \mathbb{R}$. -/
theorem norm_deconvKernel_le {K g : ℝ → ℝ} {m : ℕ} {κ c C D : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ u : ℝ,
      ‖deconvKernel K g b u‖ ≤ C₀ * b ^ (-κ) := by
  have := hB1.hc
  let I₀ : ℝ := ∫ p : ℝ, (1 + |p|) ^ κ * ‖kernelFourier K p‖
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun _ ↦ by positivity
  let C₀ : ℝ := (2 * Real.pi * c)⁻¹ * I₀ + 1
  refine ⟨C₀, by positivity, fun b hb hb1 u ↦ ?_⟩
  have hpi_norm : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    norm_cast; exact abs_of_pos (by positivity)
  rw [deconvKernel_def, norm_mul, norm_inv, hpi_norm]
  have h1 : ‖∫ p : ℝ, Complex.exp (-I * (p : ℂ) * (u : ℂ)) * deconvIntegrand K g b p‖ ≤
      ∫ p : ℝ, ‖deconvIntegrand K g b p‖ := by
    refine (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_))
    dsimp only
    rw [norm_mul, Complex.norm_exp, show (-I * (p : ℂ) * (u : ℂ)).re = 0 by simp,
      Real.exp_zero, one_mul]
  have h2 : (∫ p : ℝ, ‖deconvIntegrand K g b p‖) ≤ c⁻¹ * I₀ * b ^ (-κ) := by
    calc (∫ p : ℝ, ‖deconvIntegrand K g b p‖)
        ≤ ∫ p : ℝ, c⁻¹ * b ^ (-κ) * ((1 + |p|) ^ κ * ‖kernelFourier K p‖) :=
          integral_mono (integrable_deconvIntegrand hA hB1 hb).norm
            ((integrable_rpow_one_add_mul_norm_kernelFourier hA).const_mul (c⁻¹ * b ^ (-κ)))
            (norm_deconvIntegrand_le hB1 hb hb1)
      _ = c⁻¹ * I₀ * b ^ (-κ) := by rw [integral_const_mul]; dsimp only [I₀]; ring
  calc (2 * Real.pi)⁻¹ *
        ‖∫ p : ℝ, Complex.exp (-I * (p : ℂ) * (u : ℂ)) * deconvIntegrand K g b p‖
      ≤ (2 * Real.pi)⁻¹ * (c⁻¹ * I₀ * b ^ (-κ)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ = ((2 * Real.pi * c)⁻¹ * I₀) * b ^ (-κ) := by ring
    _ ≤ C₀ * b ^ (-κ) := mul_le_mul_of_nonneg_right (by dsimp only [C₀]; linarith) (by positivity)

/-! ### 2. Differentiability, Integration by Parts, and Logarithmic Tail Bound -/

private lemma differentiable_kernelFourier_of_assumptionA {K : ℝ → ℝ} {m : ℕ} {κ : ℝ}
    (hA : AssumptionA K m κ) : Differentiable ℝ (kernelFourier K) := by
  intro p₀
  have hK_int := Complex.ofRealCLM.integrable_comp (integrable_kernel_of_assumptionA hA)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun p x : ℝ ↦ Complex.exp (I * (p : ℂ) * (x : ℂ)) * (K x : ℂ))
    (F' := fun p x : ℝ ↦ I * (x : ℂ) * Complex.exp (I * (p : ℂ) * (x : ℂ)) * (K x : ℂ))
    (bound := fun x : ℝ ↦ |K x|) (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun p ↦
      ((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (I * (p : ℂ) * (x : ℂ))).aestronglyMeasurable.mul
        hK_int.aestronglyMeasurable))
    (((integrable_kernel_of_assumptionA hA).abs).mono'
      (((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (I * (p₀ : ℂ) * (x : ℂ))).aestronglyMeasurable).mul
        hK_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [norm_mul, Complex.norm_exp, show (I * (p₀ : ℂ) * (x : ℂ)).re = 0 by simp,
          Real.exp_zero, one_mul, Complex.norm_real, Real.norm_eq_abs]))
    (((by fun_prop : Continuous fun x : ℝ ↦
        I * (x : ℂ) * Complex.exp (I * (p₀ : ℂ) * (x : ℂ))).aestronglyMeasurable).mul
      hK_int.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x p _ ↦ by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_exp, show (I * (p : ℂ) * (x : ℂ)).re = 0 by simp,
        Real.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs]
      by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
      · exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr hx)
      · simp [hA.hK_supp x hx])
    (integrable_kernel_of_assumptionA hA).abs
    (Filter.Eventually.of_forall fun x p _ ↦ by
      have hd : HasDerivAt (fun q : ℝ ↦ Complex.exp (I * (q : ℂ) * (x : ℂ)))
          (Complex.exp (I * (p : ℂ) * (x : ℂ)) * (I * (x : ℂ))) p := by
        have hlin : HasDerivAt (fun q : ℝ ↦ I * (q : ℂ) * (x : ℂ)) (I * (x : ℂ)) p := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := p)).const_mul I).mul_const (x : ℂ)
        exact hlin.cexp
      refine (hd.mul_const (K x : ℂ)).congr_deriv ?_; ring)
  rw [kernelFourier_def]
  exact h.2.differentiableAt

private lemma hasDerivAt_deconvIntegrand {K g : ℝ → ℝ} {m : ℕ} {κ c C D : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D) {b : ℝ} (_hb : 0 < b) (p : ℝ) :
    HasDerivAt (deconvIntegrand K g b) (deconvIntegrandDeriv K g b p) p := by
  rw [deconvIntegrand_def]
  have hK := (differentiable_kernelFourier_of_assumptionA hA p).hasDerivAt
  have hdiv : HasDerivAt (fun q : ℝ ↦ q / b) b⁻¹ p := by
    simpa using (hasDerivAt_id p).div_const b
  have hg : HasDerivAt (fun q : ℝ ↦ mellinOne g (q / b))
      (deriv (mellinOne g) (p / b) * (b : ℂ)⁻¹) p := by
    have hg0 : HasDerivAt (mellinOne g) (deriv (mellinOne g) (p / b)) (p / b) :=
      (hB1.hg_diff (p / b)).hasDerivAt
    have h1 := hg0.scomp p hdiv
    refine h1.congr_deriv ?_
    rw [Complex.real_smul, Complex.ofReal_inv, mul_comm]
  exact (hK.div hg (mellinOne_ne_zero_of_assumptionB1 hB1 (p / b))).congr_deriv rfl

private lemma integral_Icc_rpow_add_abs_le {b α : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hα : 0 < α) :
    (∫ p in (-1 : ℝ)..1, (b + |p|) ^ (α - 1)) ≤ 2 * ((2 : ℝ) ^ α / α) := by
  have h01 : (∫ p in (0 : ℝ)..1, (b + |p|) ^ (α - 1)) ≤ (2 : ℝ) ^ α / α := by
    have hcongr : (∫ p in (0 : ℝ)..1, (b + |p|) ^ (α - 1)) =
        ∫ p in (0 : ℝ)..1, (b + p) ^ (α - 1) :=
      intervalIntegral.integral_congr fun p hp ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hp; simp [abs_of_nonneg hp.1]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun p : ℝ ↦ (b + p) ^ α / α) (f' := fun p : ℝ ↦ (b + p) ^ (α - 1)) (a := 0) (b := 1)
      (fun p hp ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hp
        have hbp : 0 < b + p := by linarith [hp.1]
        have hd : HasDerivAt (fun q : ℝ ↦ (b + q) ^ α) (α * (b + p) ^ (α - 1)) p := by
          simpa using ((hasDerivAt_id p).const_add b).rpow_const (Or.inl hbp.ne')
        refine (hd.div_const α).congr_deriv ?_; field_simp [hα.ne'])
      ((ContinuousOn.rpow_const (by fun_prop : Continuous fun q : ℝ ↦ b + q).continuousOn
        (fun p hp ↦ by
          rw [Set.uIcc_of_le zero_le_one] at hp
          exact Or.inl (by linarith [hp.1]))).intervalIntegrable)
    simp only [add_zero] at hftc
    rw [hcongr, hftc]
    have hnn : 0 ≤ b ^ α / α := by positivity
    have hle : (b + 1) ^ α / α ≤ (2 : ℝ) ^ α / α :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) (by linarith) hα.le) hα.le
    linarith
  have hm10 : (∫ p in (-1 : ℝ)..0, (b + |p|) ^ (α - 1)) ≤ (2 : ℝ) ^ α / α := by
    have hcongr : (∫ p in (-1 : ℝ)..0, (b + |p|) ^ (α - 1)) =
        ∫ p in (-1 : ℝ)..0, (b - p) ^ (α - 1) :=
      intervalIntegral.integral_congr fun p hp ↦ by
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hp
        simp [abs_of_nonpos hp.2, sub_eq_add_neg]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun p : ℝ ↦ -((b - p) ^ α / α)) (f' := fun p : ℝ ↦ (b - p) ^ (α - 1))
      (a := -1) (b := 0)
      (fun p hp ↦ by
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hp
        have hbp : 0 < b - p := by linarith [hp.2]
        have hd : HasDerivAt (fun q : ℝ ↦ (b - q) ^ α) (α * (b - p) ^ (α - 1) * (-1)) p := by
          have hsub : HasDerivAt (fun q : ℝ ↦ b - q) (-1) p := by
            simpa using (hasDerivAt_id p).const_sub b
          exact (hsub.rpow_const (Or.inl hbp.ne')).congr_deriv (by ring)
        refine (hd.div_const α).neg.congr_deriv ?_; field_simp [hα.ne'])
      ((ContinuousOn.rpow_const (by fun_prop : Continuous fun q : ℝ ↦ b - q).continuousOn
        (fun p hp ↦ by
          rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hp
          exact Or.inl (by linarith [hp.2]))).intervalIntegrable)
    simp only [sub_zero, sub_neg_eq_add] at hftc
    rw [hcongr, hftc]
    have hnn : 0 ≤ b ^ α / α := by positivity
    have hle : (b + 1) ^ α / α ≤ (2 : ℝ) ^ α / α :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) (by linarith) hα.le) hα.le
    linarith
  have hint_m10 : IntervalIntegrable (fun p : ℝ ↦ (b + |p|) ^ (α - 1)) volume (-1) 0 :=
    (((continuous_const.add continuous_abs).rpow_const
      (fun p ↦ Or.inl (by positivity : (0 : ℝ) < b + |p|).ne')).continuousOn).intervalIntegrable
  have hint_01 : IntervalIntegrable (fun p : ℝ ↦ (b + |p|) ^ (α - 1)) volume 0 1 :=
    (((continuous_const.add continuous_abs).rpow_const
      (fun p ↦ Or.inl (by positivity : (0 : ℝ) < b + |p|).ne')).continuousOn).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_m10 hint_01]
  linarith

private lemma inv_mul_rpow_neg_sub_one {b t : ℝ} (hb : 0 < b) :
    b⁻¹ * b ^ (-(t - 1)) = b ^ (-t) := by
  rw [← Real.rpow_neg_one, ← Real.rpow_add hb]; congr 1; ring

private lemma rpow_neg_two_mul_rpow_neg_sub_two {b t : ℝ} (hb : 0 < b) :
    b ^ (-2 : ℝ) * b ^ (-(t - 2)) = b ^ (-t) := by
  rw [← Real.rpow_add hb]; congr 1; ring

private lemma integrable_deconvIntegrandDeriv_and_bound {K g : ℝ → ℝ} {m : ℕ} {κ c C D : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D) :
    ∃ C_F' : ℝ, 0 < C_F' ∧ ∀ b : ℝ, 0 < b → b ≤ 1 →
      Integrable (deconvIntegrandDeriv K g b) volume ∧
      (∫ p : ℝ, ‖deconvIntegrandDeriv K g b p‖) ≤ C_F' * b ^ (-κ) := by
  let I₁ : ℝ := ∫ p : ℝ, (1 + |p|) ^ κ * ‖deriv (kernelFourier K) p‖
  let I₀ : ℝ := ∫ p : ℝ, (1 + |p|) ^ κ * ‖kernelFourier K p‖
  let M_K : ℝ := ∫ x : ℝ, |K x|
  have hI₁_int : Integrable (fun p : ℝ ↦ (1 + |p|) ^ κ * ‖deriv (kernelFourier K) p‖) volume := by
    have := hB1.hκ
    refine ((hA.hKft_deriv_unweighted_L1.add hA.hKft_deriv_L1).const_mul ((2 : ℝ) ^ κ)).mono'
      ((((continuous_const.add continuous_abs).rpow_const
        (fun p ↦ Or.inl (by positivity : (0 : ℝ) < 1 + |p|).ne')).aestronglyMeasurable).mul
        hA.hKft_deriv_unweighted_L1.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hle : (1 + |p|) ^ κ ≤ (2 : ℝ) ^ κ * (1 + |p| ^ κ) := by
      by_cases hp : |p| ≤ 1
      · calc (1 + |p|) ^ κ ≤ (2 : ℝ) ^ κ :=
              Real.rpow_le_rpow (by positivity) (by linarith) hB1.hκ.le
          _ ≤ _ := le_mul_of_one_le_right (by positivity)
              (by linarith [Real.rpow_nonneg (abs_nonneg p) κ])
      · push Not at hp
        calc (1 + |p|) ^ κ ≤ (2 * |p|) ^ κ :=
              Real.rpow_le_rpow (by positivity) (by linarith) hB1.hκ.le
          _ = (2 : ℝ) ^ κ * |p| ^ κ := Real.mul_rpow (by norm_num) (abs_nonneg p)
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc (1 + |p|) ^ κ * ‖deriv (kernelFourier K) p‖
        ≤ ((2 : ℝ) ^ κ * (1 + |p| ^ κ)) * ‖deriv (kernelFourier K) p‖ :=
          mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      _ = (2 : ℝ) ^ κ * (‖deriv (kernelFourier K) p‖ +
            |p| ^ κ * ‖deriv (kernelFourier K) p‖) := by ring
  let C_F' : ℝ := c⁻¹ * I₁ + (D / c ^ 2) * (I₀ + M_K * (2 * ((2 : ℝ) ^ κ / κ))) + 1
  have hCF'_pos : 0 < C_F' := by
    have : 0 ≤ I₁ := integral_nonneg fun _ ↦ by positivity
    have : 0 ≤ I₀ := integral_nonneg fun _ ↦ by positivity
    have : 0 ≤ M_K := integral_nonneg fun _ ↦ abs_nonneg _
    have := hB1.hc; have := hB1.hD; have := hB1.hκ
    dsimp only [C_F']; positivity
  refine ⟨C_F', hCF'_pos, fun b hb hb1 ↦ ?_⟩
  have hbk_pos : 0 < b ^ (-κ) := Real.rpow_pos_of_pos hb _
  let A₁ : ℝ → ℝ := fun p ↦ c⁻¹ * b ^ (-κ) * ((1 + |p|) ^ κ * ‖deriv (kernelFourier K) p‖)
  let A₂ : ℝ → ℝ := fun p ↦
    (D / c ^ 2) * (b ^ (-κ) * ((1 + |p|) ^ κ * ‖kernelFourier K p‖) +
      Set.indicator (Set.Icc (-1 : ℝ) 1) (fun q ↦ M_K * b ^ (-κ) * (b + |q|) ^ (κ - 1)) p)
  have hA₁_int : Integrable A₁ volume := hI₁_int.const_mul (c⁻¹ * b ^ (-κ))
  have hA₂_int : Integrable A₂ volume := by
    refine (((integrable_rpow_one_add_mul_norm_kernelFourier hA).const_mul (b ^ (-κ))).add
      ?_).const_mul (D / c ^ 2)
    refine IntegrableOn.integrable_indicator ?_ measurableSet_Icc
    exact (((continuous_const.add continuous_abs).rpow_const
      (fun p ↦ Or.inl (by positivity : (0 : ℝ) < b + |p|).ne')).const_mul
      (M_K * b ^ (-κ))).integrableOn_Icc
  have hpt : ∀ p : ℝ, ‖deconvIntegrandDeriv K g b p‖ ≤ A₁ p + A₂ p := by
    intro p
    have hg_ne := mellinOne_ne_zero_of_assumptionB1 hB1 (p / b)
    have hg_inv := norm_mellinOne_div_inv_le hB1 b p
    have hpb_eq : 1 + |p / b| = (b + |p|) * b⁻¹ := by
      rw [abs_div, abs_of_pos hb]; field_simp [hb.ne']
    have hpb_rpow : (1 + |p / b|) ^ κ ≤ (1 + |p|) ^ κ * b ^ (-κ) := by
      rw [hpb_eq, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hb.le,
        ← Real.rpow_neg hb.le]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) (by linarith) hB1.hκ.le) (by positivity)
    have hsplit : deconvIntegrandDeriv K g b p =
        deriv (kernelFourier K) p / mellinOne g (p / b) -
        kernelFourier K p * (deriv (mellinOne g) (p / b) * (b : ℂ)⁻¹) /
          mellinOne g (p / b) ^ 2 := by
      dsimp only [deconvIntegrandDeriv]; rw [sub_div]; congr 1
      rw [sq, mul_div_mul_right _ _ hg_ne]
    have hterm1 : ‖deriv (kernelFourier K) p / mellinOne g (p / b)‖ ≤ A₁ p := by
      have := hB1.hc
      rw [norm_div, div_eq_mul_inv]
      calc ‖deriv (kernelFourier K) p‖ * ‖mellinOne g (p / b)‖⁻¹
          ≤ ‖deriv (kernelFourier K) p‖ * (c⁻¹ * ((1 + |p|) ^ κ * b ^ (-κ))) := by
            gcongr; exact hg_inv.trans (mul_le_mul_of_nonneg_left hpb_rpow (by positivity))
        _ = A₁ p := by dsimp only [A₁]; ring
    have hterm2_raw : ‖kernelFourier K p * (deriv (mellinOne g) (p / b) * (b : ℂ)⁻¹) /
        mellinOne g (p / b) ^ 2‖ ≤
        (D / c ^ 2) * (b⁻¹ * (1 + |p / b|) ^ (κ - 1)) * ‖kernelFourier K p‖ := by
      have := hB1.hD; have := hB1.hc
      rw [norm_div, norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hb.le, div_eq_mul_inv]
      have hsq_inv : (‖mellinOne g (p / b)‖ ^ 2)⁻¹ ≤ c⁻¹ ^ 2 * (1 + |p / b|) ^ (2 * κ) := by
        calc (‖mellinOne g (p / b)‖ ^ 2)⁻¹ = (‖mellinOne g (p / b)‖⁻¹) ^ 2 := (inv_pow _ 2).symm
          _ ≤ (c⁻¹ * (1 + |p / b|) ^ κ) ^ 2 := pow_le_pow_left₀ (by positivity) hg_inv 2
          _ = c⁻¹ ^ 2 * ((1 + |p / b|) ^ κ * (1 + |p / b|) ^ κ) := by ring
          _ = c⁻¹ ^ 2 * (1 + |p / b|) ^ (2 * κ) := by
              rw [← Real.rpow_add (by positivity)]; congr 2; ring
      have hpow_comb : (1 + |p / b|) ^ (-κ - 1) * (1 + |p / b|) ^ (2 * κ) =
          (1 + |p / b|) ^ (κ - 1) := by
        rw [← Real.rpow_add (by positivity)]; congr 1; ring
      calc ‖kernelFourier K p‖ * (‖deriv (mellinOne g) (p / b)‖ * b⁻¹) *
            (‖mellinOne g (p / b)‖ ^ 2)⁻¹
          ≤ ‖kernelFourier K p‖ * (D * (1 + |p / b|) ^ (-κ - 1) * b⁻¹) *
              (c⁻¹ ^ 2 * (1 + |p / b|) ^ (2 * κ)) := by
            have := hB1.hg_deriv (p / b)
            gcongr
        _ = (D / c ^ 2) * (b⁻¹ * ((1 + |p / b|) ^ (-κ - 1) * (1 + |p / b|) ^ (2 * κ))) *
              ‖kernelFourier K p‖ := by ring
        _ = _ := by rw [hpow_comb]
    have hterm2 : ‖kernelFourier K p * (deriv (mellinOne g) (p / b) * (b : ℂ)⁻¹) /
        mellinOne g (p / b) ^ 2‖ ≤ A₂ p := by
      refine hterm2_raw.trans ?_; dsimp only [A₂]
      have hDc_nn : 0 ≤ D / c ^ 2 := by have := hB1.hD; have := hB1.hc; positivity
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hDc_nn
      by_cases hk1 : 1 ≤ κ
      · have hle1 : b⁻¹ * (1 + |p / b|) ^ (κ - 1) ≤ b ^ (-κ) * (1 + |p|) ^ κ := by
          rw [hpb_eq, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hb.le,
            ← Real.rpow_neg hb.le]
          have hb_comb : b⁻¹ * ((b + |p|) ^ (κ - 1) * b ^ (-(κ - 1))) =
              b ^ (-κ) * (b + |p|) ^ (κ - 1) := by
            calc b⁻¹ * ((b + |p|) ^ (κ - 1) * b ^ (-(κ - 1)))
                = (b⁻¹ * b ^ (-(κ - 1))) * (b + |p|) ^ (κ - 1) := by ring
              _ = b ^ (-κ) * (b + |p|) ^ (κ - 1) := by
                  rw [inv_mul_rpow_neg_sub_one hb]
          rw [hb_comb]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc (b + |p|) ^ (κ - 1) ≤ (1 + |p|) ^ (κ - 1) :=
                Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
            _ ≤ (1 + |p|) ^ κ :=
                Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg p]) (by linarith)
        have h_ind_nn : 0 ≤ Set.indicator (Set.Icc (-1 : ℝ) 1)
            (fun q ↦ M_K * b ^ (-κ) * (b + |q|) ^ (κ - 1)) p :=
          Set.indicator_nonneg (fun _ _ ↦ by
            have : 0 ≤ M_K := integral_nonneg fun _ ↦ abs_nonneg _; positivity) p
        nlinarith [norm_nonneg (kernelFourier K p)]
      · push Not at hk1
        by_cases hp : p ∈ Set.Icc (-1 : ℝ) 1
        · rw [Set.indicator_of_mem hp]
          have heq_b : b⁻¹ * (1 + |p / b|) ^ (κ - 1) = b ^ (-κ) * (b + |p|) ^ (κ - 1) := by
            rw [hpb_eq, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hb.le,
              ← Real.rpow_neg hb.le]
            calc b⁻¹ * ((b + |p|) ^ (κ - 1) * b ^ (-(κ - 1)))
                = (b⁻¹ * b ^ (-(κ - 1))) * (b + |p|) ^ (κ - 1) := by ring
              _ = b ^ (-κ) * (b + |p|) ^ (κ - 1) := by rw [inv_mul_rpow_neg_sub_one hb]
          rw [heq_b]
          have h1 : b ^ (-κ) * (b + |p|) ^ (κ - 1) * ‖kernelFourier K p‖ ≤
              M_K * b ^ (-κ) * (b + |p|) ^ (κ - 1) := by
            calc b ^ (-κ) * (b + |p|) ^ (κ - 1) * ‖kernelFourier K p‖
                ≤ b ^ (-κ) * (b + |p|) ^ (κ - 1) * M_K :=
                  mul_le_mul_of_nonneg_left (norm_kernelFourier_le K p) (by positivity)
              _ = M_K * b ^ (-κ) * (b + |p|) ^ (κ - 1) := by ring
          linarith [show 0 ≤ b ^ (-κ) * ((1 + |p|) ^ κ * ‖kernelFourier K p‖) by positivity]
        · rw [Set.indicator_of_notMem hp]
          have habs1 : 1 ≤ |p| := by
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hp
            rcases hp with h | h
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          have hle_out : b⁻¹ * (1 + |p / b|) ^ (κ - 1) ≤ b ^ (-κ) * (1 + |p|) ^ κ := by
            have h1 : (1 + |p / b|) ^ (κ - 1) ≤ (|p| * b⁻¹) ^ (κ - 1) :=
              Real.rpow_le_rpow_of_nonpos (by positivity)
                (by rw [abs_div, abs_of_pos hb, div_eq_mul_inv]; linarith) (by linarith)
            rw [Real.mul_rpow (abs_nonneg p) (by positivity), Real.inv_rpow hb.le,
              ← Real.rpow_neg hb.le] at h1
            have h2 : b⁻¹ * (|p| ^ (κ - 1) * b ^ (-(κ - 1))) = b ^ (-κ) * |p| ^ (κ - 1) := by
              calc b⁻¹ * (|p| ^ (κ - 1) * b ^ (-(κ - 1)))
                  = (b⁻¹ * b ^ (-(κ - 1))) * |p| ^ (κ - 1) := by ring
                _ = b ^ (-κ) * |p| ^ (κ - 1) := by rw [inv_mul_rpow_neg_sub_one hb]
            calc b⁻¹ * (1 + |p / b|) ^ (κ - 1) ≤ b⁻¹ * (|p| ^ (κ - 1) * b ^ (-(κ - 1))) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = b ^ (-κ) * |p| ^ (κ - 1) := h2
              _ ≤ b ^ (-κ) * |p| ^ κ :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_exponent_le habs1 (by linarith)) (by positivity)
              _ ≤ b ^ (-κ) * (1 + |p|) ^ κ :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow (abs_nonneg p) (by linarith) hB1.hκ.le) (by positivity)
          nlinarith [norm_nonneg (kernelFourier K p)]
    rw [hsplit]
    exact (norm_sub_le _ _).trans (add_le_add hterm1 hterm2)
  have hmeas : AEStronglyMeasurable (deconvIntegrandDeriv K g b) volume := by
    have hK' : Measurable (deriv (kernelFourier K)) := measurable_deriv _
    have hg' : Measurable (fun p : ℝ ↦ deriv (mellinOne g) (p / b)) :=
      (measurable_deriv _).comp (measurable_id.div_const b)
    have hK_c : Measurable (kernelFourier K) :=
      (continuous_kernelFourier (integrable_kernel_of_assumptionA hA)).measurable
    have hg_c : Measurable (fun p : ℝ ↦ mellinOne g (p / b)) :=
      (hB1.hg_diff.continuous.comp (continuous_id.div_const b)).measurable
    exact (((hK'.mul hg_c).sub (hK_c.mul (hg'.mul_const _))).div
      (hg_c.pow_const 2)).aestronglyMeasurable
  have hint : Integrable (deconvIntegrandDeriv K g b) volume :=
    (hA₁_int.add hA₂_int).mono' hmeas (Filter.Eventually.of_forall hpt)
  refine ⟨hint, ?_⟩
  have hA₁_val : (∫ p : ℝ, A₁ p) = c⁻¹ * I₁ * b ^ (-κ) := by
    dsimp only [A₁, I₁]; rw [integral_const_mul]; ring
  have hA₂_val : (∫ p : ℝ, A₂ p) ≤
      (D / c ^ 2) * (I₀ + M_K * (2 * ((2 : ℝ) ^ κ / κ))) * b ^ (-κ) := by
    dsimp only [A₂]
    have h_ind_int : Integrable (Set.indicator (Set.Icc (-1 : ℝ) 1)
        (fun q ↦ M_K * b ^ (-κ) * (b + |q|) ^ (κ - 1))) volume :=
      IntegrableOn.integrable_indicator (((continuous_const.add continuous_abs).rpow_const
        (fun p ↦ Or.inl (by positivity : (0 : ℝ) < b + |p|).ne')).const_mul
        (M_K * b ^ (-κ))).integrableOn_Icc measurableSet_Icc
    rw [integral_const_mul, integral_add
      ((integrable_rpow_one_add_mul_norm_kernelFourier hA).const_mul (b ^ (-κ))) h_ind_int,
      integral_const_mul, integral_indicator measurableSet_Icc,
      ← setIntegral_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_const_mul]
    have h1 := integral_Icc_rpow_add_abs_le hb hb1 hB1.hκ
    have hDc : 0 ≤ D / c ^ 2 := by have := hB1.hD; have := hB1.hc; positivity
    have hMK : 0 ≤ M_K := integral_nonneg fun _ ↦ abs_nonneg _
    dsimp only [I₀]
    calc (D / c ^ 2) * (b ^ (-κ) * (∫ p : ℝ, (1 + |p|) ^ κ * ‖kernelFourier K p‖) +
          M_K * b ^ (-κ) * ∫ p in (-1 : ℝ)..1, (b + |p|) ^ (κ - 1))
        ≤ (D / c ^ 2) * (b ^ (-κ) * (∫ p : ℝ, (1 + |p|) ^ κ * ‖kernelFourier K p‖) +
          M_K * b ^ (-κ) * (2 * ((2 : ℝ) ^ κ / κ))) := by gcongr
      _ = (D / c ^ 2) * (I₀ + M_K * (2 * ((2 : ℝ) ^ κ / κ))) * b ^ (-κ) := by
          dsimp only [I₀]; ring
  calc (∫ p : ℝ, ‖deconvIntegrandDeriv K g b p‖)
      ≤ ∫ p : ℝ, (A₁ p + A₂ p) := integral_mono hint.norm (hA₁_int.add hA₂_int) hpt
    _ = (∫ p : ℝ, A₁ p) + (∫ p : ℝ, A₂ p) := integral_add hA₁_int hA₂_int
    _ ≤ C_F' * b ^ (-κ) := by
        have : C_F' * b ^ (-κ) =
            (c⁻¹ * I₁ * b ^ (-κ)) +
              (D / c ^ 2) * (I₀ + M_K * (2 * ((2 : ℝ) ^ κ / κ))) * b ^ (-κ) +
              1 * b ^ (-κ) := by dsimp only [C_F']; ring
        linarith [show 0 ≤ b ^ (-κ) by positivity]

private lemma mul_deconvKernel_eq_fourier_deriv {K g : ℝ → ℝ} {m : ℕ} {κ c C D : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D) {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (u : ℝ) :
    (-I * (u : ℂ)) * deconvKernel K g b u =
      -𝓕 (fun ξ : ℝ ↦ deconvIntegrandDeriv K g b (-2 * Real.pi * ξ)) (-u) := by
  have hF_int := integrable_deconvIntegrand hA hB1 hb
  obtain ⟨_, _, hF'_spec⟩ := integrable_deconvIntegrandDeriv_and_bound hA hB1
  have hF'_int := (hF'_spec b hb hb1).1
  have hF_cont : Continuous (deconvIntegrand K g b) :=
    (continuous_kernelFourier (integrable_kernel_of_assumptionA hA)).div
      (hB1.hg_diff.continuous.comp (continuous_id.div_const b))
      (fun p ↦ mellinOne_ne_zero_of_assumptionB1 hB1 (p / b))
  let G_tail : ℝ → ℝ := fun R ↦ ‖deconvIntegrand K g b R‖ + ‖deconvIntegrand K g b (-R)‖
  have hG_int : Integrable G_tail volume := hF_int.norm.add hF_int.norm.comp_neg
  have h_exists_R : ∀ N : ℕ, ∃ R ∈ Set.Icc (N : ℝ) ((N : ℝ) + 1),
      G_tail R ≤ ∫ t in (N : ℝ)..((N : ℝ) + 1), G_tail t := by
    intro N
    by_contra hnot; push Not at hnot
    have hcont_G : Continuous G_tail := hF_cont.norm.add (hF_cont.comp continuous_neg).norm
    have hlt : (N : ℝ) < (N : ℝ) + 1 := by linarith
    have hstrict := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hlt
      continuousOn_const hcont_G.continuousOn
      (fun R hR ↦ (hnot R (Set.Ioc_subset_Icc_self hR)).le)
      ⟨(N : ℝ), Set.left_mem_Icc.mpr hlt.le, hnot (N : ℝ) (Set.left_mem_Icc.mpr hlt.le)⟩
    simp at hstrict
  choose R hR_mem hR_le using h_exists_R
  have hR_top : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun N ↦ (hR_mem N).1) tendsto_natCast_atTop_atTop
  have hR_bot : Tendsto (fun N ↦ -R N) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hR_top
  have h_tail_zero : Tendsto (fun N : ℕ ↦ ∫ t in (N : ℝ)..((N : ℝ) + 1), G_tail t) atTop (𝓝 0) := by
    have h_ind : ∀ N : ℕ, (∫ t in (N : ℝ)..((N : ℝ) + 1), G_tail t) =
        ∫ t : ℝ, Set.indicator (Set.Ioc (N : ℝ) ((N : ℝ) + 1)) G_tail t := fun N ↦ by
      rw [intervalIntegral.integral_of_le (by linarith), integral_indicator measurableSet_Ioc]
    simp_rw [h_ind]
    rw [show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) from by simp]
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun N : ℕ ↦ Set.indicator (Set.Ioc (N : ℝ) ((N : ℝ) + 1)) G_tail)
      (f := fun _ : ℝ ↦ (0 : ℝ)) G_tail
      (Filter.Eventually.of_forall fun N ↦
        (hG_int.indicator measurableSet_Ioc).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun N ↦ Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg
          (Set.indicator_nonneg (fun _ _ ↦ by dsimp only [G_tail]; positivity) t)]
        exact Set.indicator_apply_le' (fun _ ↦ le_rfl)
          (fun _ ↦ by dsimp only [G_tail]; positivity))
      hG_int (Filter.Eventually.of_forall fun t ↦ ?_)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt t
    refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN ↦ ?_
    have ht_lt : t < (N : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hN)
    exact Set.indicator_of_notMem
      (fun (h : t ∈ Set.Ioc (N : ℝ) ((N : ℝ) + 1)) ↦ not_lt.mpr h.1.le ht_lt) _
  have hGR_zero : Tendsto (fun N : ℕ ↦ G_tail (R N)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_tail_zero
      (fun N ↦ by dsimp only [G_tail]; positivity) hR_le
  have hFR_pos_zero : Tendsto (fun N : ℕ ↦ deconvIntegrand K g b (R N)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hGR_zero (fun _ ↦ norm_nonneg _)
      (fun N ↦ le_add_of_nonneg_right (norm_nonneg _)))
  have hFR_neg_zero : Tendsto (fun N : ℕ ↦ deconvIntegrand K g b (-R N)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hGR_zero (fun _ ↦ norm_nonneg _)
      (fun N ↦ le_add_of_nonneg_left (norm_nonneg _)))
  have h_ibp : ∀ N : ℕ,
      (-I * (u : ℂ)) * ∫ p in (-R N)..(R N),
        Complex.exp (-I * (p : ℂ) * (u : ℂ)) * deconvIntegrand K g b p =
      Complex.exp (-I * (R N : ℂ) * (u : ℂ)) * deconvIntegrand K g b (R N) -
      Complex.exp (-I * ((-R N : ℝ) : ℂ) * (u : ℂ)) * deconvIntegrand K g b (-R N) -
      ∫ p in (-R N)..(R N),
        Complex.exp (-I * (p : ℂ) * (u : ℂ)) * deconvIntegrandDeriv K g b p := by
    intro N
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun p : ℝ ↦ Complex.exp (-I * (p : ℂ) * (u : ℂ)))
      (u' := fun p : ℝ ↦ (-I * (u : ℂ)) * Complex.exp (-I * (p : ℂ) * (u : ℂ)))
      (v := deconvIntegrand K g b) (v' := deconvIntegrandDeriv K g b) (a := -R N) (b := R N)
      (fun p _ ↦ by
        have hlin : HasDerivAt (fun q : ℝ ↦ -I * (q : ℂ) * (u : ℂ)) (-I * (u : ℂ)) p := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := p)).const_mul (-I)).mul_const (u : ℂ)
        exact hlin.cexp.congr_deriv (by ring))
      (fun p _ ↦ hasDerivAt_deconvIntegrand hA hB1 hb p)
      ((by fun_prop : Continuous fun p : ℝ ↦
        (-I * (u : ℂ)) * Complex.exp (-I * (p : ℂ) * (u : ℂ))).intervalIntegrable (-R N) (R N))
      hF'_int.intervalIntegrable
    rw [← intervalIntegral.integral_const_mul]
    have heq : (∫ p in (-R N)..(R N),
        (-I * (u : ℂ)) * (Complex.exp (-I * (p : ℂ) * (u : ℂ)) * deconvIntegrand K g b p)) =
        ∫ p in (-R N)..(R N),
          ((-I * (u : ℂ)) * Complex.exp (-I * (p : ℂ) * (u : ℂ))) * deconvIntegrand K g b p :=
      intervalIntegral.integral_congr fun p _ ↦ by ring
    rw [heq]; linear_combination h1
  have h_lim_L : Tendsto (fun N : ℕ ↦
      (-I * (u : ℂ)) * ∫ p in (-R N)..(R N),
        Complex.exp (-I * (p : ℂ) * (u : ℂ)) * deconvIntegrand K g b p)
      atTop (𝓝 ((-I * (u : ℂ)) * ∫ p : ℝ,
        Complex.exp (-I * (p : ℂ) * (u : ℂ)) * deconvIntegrand K g b p)) := by
    refine Tendsto.const_mul _ (intervalIntegral_tendsto_integral ?_ hR_bot hR_top)
    exact hF_int.norm.mono'
      ((by fun_prop : Continuous fun p : ℝ ↦
        Complex.exp (-I * (p : ℂ) * (u : ℂ))).aestronglyMeasurable.mul
        hF_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p ↦ by
        rw [norm_mul, Complex.norm_exp, show (-I * (p : ℂ) * (u : ℂ)).re = 0 by simp,
          Real.exp_zero, one_mul])
  have h_lim_R : Tendsto (fun N : ℕ ↦
      Complex.exp (-I * (R N : ℂ) * (u : ℂ)) * deconvIntegrand K g b (R N) -
      Complex.exp (-I * ((-R N : ℝ) : ℂ) * (u : ℂ)) * deconvIntegrand K g b (-R N) -
      ∫ p in (-R N)..(R N),
        Complex.exp (-I * (p : ℂ) * (u : ℂ)) * deconvIntegrandDeriv K g b p)
      atTop (𝓝 (0 - 0 - ∫ p : ℝ,
        Complex.exp (-I * (p : ℂ) * (u : ℂ)) * deconvIntegrandDeriv K g b p)) := by
    have hb1_zero : Tendsto (fun N : ℕ ↦
        Complex.exp (-I * (R N : ℂ) * (u : ℂ)) * deconvIntegrand K g b (R N)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds ((norm_zero : ‖(0 : ℂ)‖ = 0) ▸ hFR_pos_zero.norm)
        (fun _ ↦ norm_nonneg _) (fun N ↦ by
          rw [norm_mul, Complex.norm_exp, show (-I * (R N : ℂ) * (u : ℂ)).re = 0 by simp,
            Real.exp_zero, one_mul]))
    have hb2_zero : Tendsto (fun N : ℕ ↦
        Complex.exp (-I * ((-R N : ℝ) : ℂ) * (u : ℂ)) * deconvIntegrand K g b (-R N))
        atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds ((norm_zero : ‖(0 : ℂ)‖ = 0) ▸ hFR_neg_zero.norm)
        (fun _ ↦ norm_nonneg _) (fun N ↦ by
          rw [norm_mul, Complex.norm_exp, show (-I * ((-R N : ℝ) : ℂ) * (u : ℂ)).re = 0 by simp,
            Real.exp_zero, one_mul]))
    refine (hb1_zero.sub hb2_zero).sub (intervalIntegral_tendsto_integral ?_ hR_bot hR_top)
    exact hF'_int.norm.mono'
      ((by fun_prop : Continuous fun p : ℝ ↦
        Complex.exp (-I * (p : ℂ) * (u : ℂ))).aestronglyMeasurable.mul
        hF'_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p ↦ by
        rw [norm_mul, Complex.norm_exp, show (-I * (p : ℂ) * (u : ℂ)).re = 0 by simp,
          Real.exp_zero, one_mul])
  have h_eq_int : (-I * (u : ℂ)) *
      ∫ p : ℝ, Complex.exp (-I * (p : ℂ) * (u : ℂ)) * deconvIntegrand K g b p =
      -∫ p : ℝ, Complex.exp (-I * (p : ℂ) * (u : ℂ)) * deconvIntegrandDeriv K g b p := by
    have h := tendsto_nhds_unique (h_lim_L.congr h_ibp) h_lim_R
    simpa using h
  rw [deconvKernel_def]
  simp_rw [← deconvIntegrand_apply]
  rw [← mul_assoc, mul_comm (-I * (u : ℂ)), mul_assoc, h_eq_int, mul_neg,
    inv_two_pi_mul_integral_exp_neg_eq_fourier]

/-- Logarithmic tail bound on the deconvolution kernel (`eq:63`):
$|u| \, \|W_b(u)\| \le C_1 b^{-\kappa}$ for all $b \in (0, 1]$ and $u \in \mathbb{R}$. -/
theorem abs_log_mul_norm_deconvKernel_le {K g : ℝ → ℝ} {m : ℕ} {κ c C D : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ u : ℝ,
      |u| * ‖deconvKernel K g b u‖ ≤ C₁ * b ^ (-κ) := by
  obtain ⟨C_F', hCF'_pos, hF'_spec⟩ := integrable_deconvIntegrandDeriv_and_bound hA hB1
  refine ⟨(2 * Real.pi)⁻¹ * C_F' + 1, by positivity, fun b hb hb1 u ↦ ?_⟩
  have hpi_norm : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    norm_cast; exact abs_of_pos (by positivity)
  have hid := congrArg norm (mul_deconvKernel_eq_fourier_deriv hA hB1 hb hb1 u)
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_neg, ← inv_two_pi_mul_integral_exp_neg_eq_fourier, norm_mul, norm_inv,
    hpi_norm] at hid
  have h1 : ‖∫ q : ℝ, Complex.exp (-I * (q : ℂ) * (u : ℂ)) * deconvIntegrandDeriv K g b q‖ ≤
      ∫ q : ℝ, ‖deconvIntegrandDeriv K g b q‖ :=
    (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Filter.Eventually.of_forall
      fun q ↦ by
        dsimp only
        rw [norm_mul, Complex.norm_exp, show (-I * (q : ℂ) * (u : ℂ)).re = 0 by simp,
          Real.exp_zero, one_mul]))
  calc |u| * ‖deconvKernel K g b u‖
      = (2 * Real.pi)⁻¹ *
          ‖∫ q : ℝ, Complex.exp (-I * (q : ℂ) * (u : ℂ)) * deconvIntegrandDeriv K g b q‖ := hid
    _ ≤ (2 * Real.pi)⁻¹ * (C_F' * b ^ (-κ)) :=
        mul_le_mul_of_nonneg_left (h1.trans (hF'_spec b hb hb1).2) (by positivity)
    _ ≤ ((2 * Real.pi)⁻¹ * C_F' + 1) * b ^ (-κ) := by
        have : 0 ≤ b ^ (-κ) := by positivity
        nlinarith

/-! ### 3. $L^2$ Derivative Bound, $L^1$/$L^\nu$ Integrability, Continuity, and Reality -/

private lemma memLp_two_and_integral_norm_sq_deconvIntegrandDeriv {K g : ℝ → ℝ} {m : ℕ}
    {κ c C D : ℝ} (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D)
    (hKft_deriv_L2 : Integrable (fun p : ℝ ↦ |p| ^ (2 * κ) * ‖deriv (kernelFourier K) p‖ ^ 2)
      volume)
    (hκ_half : 1 / 2 < κ) :
    ∃ C_d2 : ℝ, 0 < C_d2 ∧ ∀ b : ℝ, 0 < b → b ≤ 1 →
      MemLp (deconvIntegrandDeriv K g b) 2 volume ∧
      (∫ p : ℝ, ‖deconvIntegrandDeriv K g b p‖ ^ 2) ≤ C_d2 * b ^ (-2 * κ) := by
  let M_K : ℝ := ∫ x : ℝ, |K x|
  have hMK_nn : 0 ≤ M_K := integral_nonneg fun _ ↦ abs_nonneg _
  have hK'_bdd : ∀ p : ℝ, ‖deriv (kernelFourier K) p‖ ≤ M_K := by
    intro p₀
    have hK_int := Complex.ofRealCLM.integrable_comp (integrable_kernel_of_assumptionA hA)
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun p x : ℝ ↦ Complex.exp (I * (p : ℂ) * (x : ℂ)) * (K x : ℂ))
      (F' := fun p x : ℝ ↦ I * (x : ℂ) * Complex.exp (I * (p : ℂ) * (x : ℂ)) * (K x : ℂ))
      (bound := fun x : ℝ ↦ |K x|) (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun p ↦
        ((by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp (I * (p : ℂ) * (x : ℂ))).aestronglyMeasurable.mul
          hK_int.aestronglyMeasurable))
      (((integrable_kernel_of_assumptionA hA).abs).mono'
        (((by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp (I * (p₀ : ℂ) * (x : ℂ))).aestronglyMeasurable).mul
          hK_int.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x ↦ by
          rw [norm_mul, Complex.norm_exp, show (I * (p₀ : ℂ) * (x : ℂ)).re = 0 by simp,
            Real.exp_zero, one_mul, Complex.norm_real, Real.norm_eq_abs]))
      (((by fun_prop : Continuous fun x : ℝ ↦
          I * (x : ℂ) * Complex.exp (I * (p₀ : ℂ) * (x : ℂ))).aestronglyMeasurable).mul
        hK_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x p _ ↦ by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_exp, show (I * (p : ℂ) * (x : ℂ)).re = 0 by simp,
          Real.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs]
        by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
        · exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr hx)
        · simp [hA.hK_supp x hx])
      (integrable_kernel_of_assumptionA hA).abs
      (Filter.Eventually.of_forall fun x p _ ↦ by
        have hd : HasDerivAt (fun q : ℝ ↦ Complex.exp (I * (q : ℂ) * (x : ℂ)))
            (Complex.exp (I * (p : ℂ) * (x : ℂ)) * (I * (x : ℂ))) p := by
          have hlin : HasDerivAt (fun q : ℝ ↦ I * (q : ℂ) * (x : ℂ)) (I * (x : ℂ)) p := by
            simpa using ((Complex.ofRealCLM.hasDerivAt (x := p)).const_mul I).mul_const (x : ℂ)
          exact hlin.cexp
        refine (hd.mul_const (K x : ℂ)).congr_deriv ?_; ring)
    rw [kernelFourier_def, h.2.deriv]
    calc ‖∫ x : ℝ, I * (x : ℂ) * Complex.exp (I * (p₀ : ℂ) * (x : ℂ)) * (K x : ℂ)‖
        ≤ ∫ x : ℝ, ‖I * (x : ℂ) * Complex.exp (I * (p₀ : ℂ) * (x : ℂ)) * (K x : ℂ)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x : ℝ, |K x| := integral_mono
          (h.1.norm) (integrable_kernel_of_assumptionA hA).abs fun x ↦ by
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs, Complex.norm_exp, show (I * (p₀ : ℂ) * (x : ℂ)).re = 0 by simp,
              Real.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs]
            by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
            · exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr hx)
            · simp [hA.hK_supp x hx]
  have hK'_meas : AEStronglyMeasurable (fun p : ℝ ↦ ‖deriv (kernelFourier K) p‖ ^ 2) volume :=
    ((measurable_deriv (kernelFourier K)).norm.pow_const 2).aestronglyMeasurable
  have hI1_sq_int : Integrable (fun p : ℝ ↦
      (1 + |p|) ^ (2 * κ) * ‖deriv (kernelFourier K) p‖ ^ 2) volume := by
    have h0 : Integrable (fun p : ℝ ↦ ‖deriv (kernelFourier K) p‖ ^ 2) volume :=
      (hA.hKft_deriv_unweighted_L1.const_mul M_K).mono' hK'_meas
        (Filter.Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), sq]
          exact mul_le_mul_of_nonneg_right (hK'_bdd p) (norm_nonneg _))
    have := hA.hκ
    refine ((h0.add hKft_deriv_L2).const_mul ((2 : ℝ) ^ (2 * κ))).mono'
      ((((continuous_const.add continuous_abs).rpow_const
        (fun p ↦ Or.inl (by positivity : (0 : ℝ) < 1 + |p|).ne')).aestronglyMeasurable).mul
        hK'_meas)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hle : (1 + |p|) ^ (2 * κ) ≤ (2 : ℝ) ^ (2 * κ) * (1 + |p| ^ (2 * κ)) := by
      by_cases hp : |p| ≤ 1
      · calc (1 + |p|) ^ (2 * κ) ≤ (2 : ℝ) ^ (2 * κ) :=
              Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
          _ ≤ _ := le_mul_of_one_le_right (by positivity)
              (by linarith [Real.rpow_nonneg (abs_nonneg p) (2 * κ)])
      · push Not at hp
        calc (1 + |p|) ^ (2 * κ) ≤ (2 * |p|) ^ (2 * κ) :=
              Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
          _ = (2 : ℝ) ^ (2 * κ) * |p| ^ (2 * κ) := Real.mul_rpow (by norm_num) (abs_nonneg p)
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc (1 + |p|) ^ (2 * κ) * ‖deriv (kernelFourier K) p‖ ^ 2
        ≤ ((2 : ℝ) ^ (2 * κ) * (1 + |p| ^ (2 * κ))) * ‖deriv (kernelFourier K) p‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ = (2 : ℝ) ^ (2 * κ) * (‖deriv (kernelFourier K) p‖ ^ 2 +
            |p| ^ (2 * κ) * ‖deriv (kernelFourier K) p‖ ^ 2) := by ring
  let J₁ : ℝ := ∫ p : ℝ, (1 + |p|) ^ (2 * κ) * ‖deriv (kernelFourier K) p‖ ^ 2
  let J₂ : ℝ := ∫ p : ℝ, (1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2
  let C_d2 : ℝ := 2 * (c⁻¹ ^ 2 * J₁ + (D / c ^ 2) ^ 2 *
    (J₂ + M_K ^ 2 * (2 * ((2 : ℝ) ^ (2 * κ - 1) / (2 * κ - 1))))) + 1
  have hCd2_pos : 0 < C_d2 := by
    have : 0 ≤ J₁ := integral_nonneg fun _ ↦ by positivity
    have : 0 ≤ J₂ := integral_nonneg fun _ ↦ by positivity
    have := hB1.hc; have := hB1.hD; have := hB1.hκ
    have : 0 < 2 * κ - 1 := by linarith
    dsimp only [C_d2]; positivity
  refine ⟨C_d2, hCd2_pos, fun b hb hb1 ↦ ?_⟩
  have hb2k_pos : 0 < b ^ (-2 * κ) := Real.rpow_pos_of_pos hb _
  obtain ⟨_, _, hF'_spec⟩ := integrable_deconvIntegrandDeriv_and_bound hA hB1
  have hF'_int := (hF'_spec b hb hb1).1
  let B₁ : ℝ → ℝ := fun p ↦
    2 * (c⁻¹ ^ 2 * b ^ (-2 * κ) * ((1 + |p|) ^ (2 * κ) * ‖deriv (kernelFourier K) p‖ ^ 2))
  let B₂ : ℝ → ℝ := fun p ↦
    2 * (D / c ^ 2) ^ 2 * (b ^ (-2 * κ) * ((1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) +
      Set.indicator (Set.Icc (-1 : ℝ) 1)
        (fun q ↦ M_K ^ 2 * b ^ (-2 * κ) * (b + |q|) ^ ((2 * κ - 1) - 1)) p)
  have hB₁_int : Integrable B₁ volume := by
    rw [show B₁ = fun p : ℝ ↦ (2 * (c⁻¹ ^ 2 * b ^ (-2 * κ))) *
        ((1 + |p|) ^ (2 * κ) * ‖deriv (kernelFourier K) p‖ ^ 2) from funext fun p ↦ by
      dsimp only [B₁]; ring]
    exact hI1_sq_int.const_mul (2 * (c⁻¹ ^ 2 * b ^ (-2 * κ)))
  have hB₂_int : Integrable B₂ volume := by
    refine (((integrable_rpow_two_mul_norm_sq_kernelFourier hA).const_mul (b ^ (-2 * κ))).add
      ?_).const_mul (2 * (D / c ^ 2) ^ 2)
    refine IntegrableOn.integrable_indicator ?_ measurableSet_Icc
    exact (((continuous_const.add continuous_abs).rpow_const
      (fun p ↦ Or.inl (by positivity : (0 : ℝ) < b + |p|).ne')).const_mul
      (M_K ^ 2 * b ^ (-2 * κ))).integrableOn_Icc
  have hpt : ∀ p : ℝ, ‖deconvIntegrandDeriv K g b p‖ ^ 2 ≤ B₁ p + B₂ p := by
    intro p
    have hg_ne := mellinOne_ne_zero_of_assumptionB1 hB1 (p / b)
    have hg_inv := norm_mellinOne_div_inv_le hB1 b p
    have hpb_eq : 1 + |p / b| = (b + |p|) * b⁻¹ := by
      rw [abs_div, abs_of_pos hb]; field_simp [hb.ne']
    have hpb_rpow : (1 + |p / b|) ^ (2 * κ) ≤ (1 + |p|) ^ (2 * κ) * b ^ (-2 * κ) := by
      rw [hpb_eq, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hb.le,
        ← Real.rpow_neg hb.le, neg_mul]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) (by gcongr) (by have := hB1.hκ; positivity))
        (by positivity)
    have hsplit : deconvIntegrandDeriv K g b p =
        deriv (kernelFourier K) p / mellinOne g (p / b) -
        kernelFourier K p * (deriv (mellinOne g) (p / b) * (b : ℂ)⁻¹) /
          mellinOne g (p / b) ^ 2 := by
      dsimp only [deconvIntegrandDeriv]; rw [sub_div]; congr 1
      rw [sq, mul_div_mul_right _ _ hg_ne]
    have hsub_sq : ‖deconvIntegrandDeriv K g b p‖ ^ 2 ≤
        2 * (‖deriv (kernelFourier K) p / mellinOne g (p / b)‖ ^ 2 +
          ‖kernelFourier K p * (deriv (mellinOne g) (p / b) * (b : ℂ)⁻¹) /
            mellinOne g (p / b) ^ 2‖ ^ 2) := by
      rw [hsplit]
      have h1 : ‖deriv (kernelFourier K) p / mellinOne g (p / b) -
          kernelFourier K p * (deriv (mellinOne g) (p / b) * (b : ℂ)⁻¹) /
            mellinOne g (p / b) ^ 2‖ ≤
          ‖deriv (kernelFourier K) p / mellinOne g (p / b)‖ +
          ‖kernelFourier K p * (deriv (mellinOne g) (p / b) * (b : ℂ)⁻¹) /
            mellinOne g (p / b) ^ 2‖ := norm_sub_le _ _
      calc _ ≤ (‖deriv (kernelFourier K) p / mellinOne g (p / b)‖ +
              ‖kernelFourier K p * (deriv (mellinOne g) (p / b) * (b : ℂ)⁻¹) /
                mellinOne g (p / b) ^ 2‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ _ := by nlinarith [sq_nonneg (‖deriv (kernelFourier K) p / mellinOne g (p / b)‖ -
            ‖kernelFourier K p * (deriv (mellinOne g) (p / b) * (b : ℂ)⁻¹) /
              mellinOne g (p / b) ^ 2‖)]
    have hsq1 : 2 * ‖deriv (kernelFourier K) p / mellinOne g (p / b)‖ ^ 2 ≤ B₁ p := by
      have := hB1.hc
      rw [norm_div, div_eq_mul_inv, mul_pow]
      have hinv2 : (‖mellinOne g (p / b)‖⁻¹) ^ 2 ≤
          c⁻¹ ^ 2 * ((1 + |p|) ^ (2 * κ) * b ^ (-2 * κ)) := by
        calc (‖mellinOne g (p / b)‖⁻¹) ^ 2 ≤ (c⁻¹ * (1 + |p / b|) ^ κ) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hg_inv 2
          _ = c⁻¹ ^ 2 * ((1 + |p / b|) ^ κ * (1 + |p / b|) ^ κ) := by ring
          _ = c⁻¹ ^ 2 * (1 + |p / b|) ^ (2 * κ) := by
              rw [← Real.rpow_add (by positivity)]; congr 2; ring
          _ ≤ c⁻¹ ^ 2 * ((1 + |p|) ^ (2 * κ) * b ^ (-2 * κ)) :=
              mul_le_mul_of_nonneg_left hpb_rpow (by positivity)
      calc 2 * (‖deriv (kernelFourier K) p‖ ^ 2 * (‖mellinOne g (p / b)‖⁻¹) ^ 2)
          ≤ 2 * (‖deriv (kernelFourier K) p‖ ^ 2 *
              (c⁻¹ ^ 2 * ((1 + |p|) ^ (2 * κ) * b ^ (-2 * κ)))) := by gcongr
        _ = B₁ p := by dsimp only [B₁]; ring
    have hsq2_raw : ‖kernelFourier K p * (deriv (mellinOne g) (p / b) * (b : ℂ)⁻¹) /
        mellinOne g (p / b) ^ 2‖ ^ 2 ≤
        (D / c ^ 2) ^ 2 * (b ^ (-2 : ℝ) * (1 + |p / b|) ^ (2 * κ - 2)) *
          ‖kernelFourier K p‖ ^ 2 := by
      have := hB1.hD; have := hB1.hc
      rw [norm_div, norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hb.le, div_eq_mul_inv, mul_pow, mul_pow, mul_pow]
      have hinv4 : ((‖mellinOne g (p / b)‖ ^ 2)⁻¹) ^ 2 ≤ c⁻¹ ^ 4 * (1 + |p / b|) ^ (4 * κ) := by
        calc ((‖mellinOne g (p / b)‖ ^ 2)⁻¹) ^ 2 = (‖mellinOne g (p / b)‖⁻¹) ^ 4 := by ring
          _ ≤ (c⁻¹ * (1 + |p / b|) ^ κ) ^ 4 := pow_le_pow_left₀ (by positivity) hg_inv 4
          _ = c⁻¹ ^ 4 * (((1 + |p / b|) ^ κ * (1 + |p / b|) ^ κ) *
                ((1 + |p / b|) ^ κ * (1 + |p / b|) ^ κ)) := by ring
          _ = c⁻¹ ^ 4 * (1 + |p / b|) ^ (4 * κ) := by
              rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]; congr 2; ring
      have hpow_comb : ((1 + |p / b|) ^ (-κ - 1)) ^ 2 * (1 + |p / b|) ^ (4 * κ) =
          (1 + |p / b|) ^ (2 * κ - 2) := by
        rw [sq, ← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]; congr 1; ring
      have hb_inv2 : (b⁻¹) ^ 2 = b ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hb.le, Real.rpow_natCast, inv_pow]
      calc ‖kernelFourier K p‖ ^ 2 * (‖deriv (mellinOne g) (p / b)‖ ^ 2 * (b⁻¹) ^ 2) *
            ((‖mellinOne g (p / b)‖ ^ 2)⁻¹) ^ 2
          ≤ ‖kernelFourier K p‖ ^ 2 * ((D * (1 + |p / b|) ^ (-κ - 1)) ^ 2 * (b⁻¹) ^ 2) *
              (c⁻¹ ^ 4 * (1 + |p / b|) ^ (4 * κ)) := by
            have := hB1.hg_deriv (p / b)
            gcongr
        _ = (D / c ^ 2) ^ 2 * (b ^ (-2 : ℝ) * (((1 + |p / b|) ^ (-κ - 1)) ^ 2 *
              (1 + |p / b|) ^ (4 * κ))) * ‖kernelFourier K p‖ ^ 2 := by rw [hb_inv2]; ring
        _ = _ := by rw [hpow_comb]
    have hsq2 : 2 * ‖kernelFourier K p * (deriv (mellinOne g) (p / b) * (b : ℂ)⁻¹) /
        mellinOne g (p / b) ^ 2‖ ^ 2 ≤ B₂ p := by
      refine (mul_le_mul_of_nonneg_left hsq2_raw (by norm_num)).trans ?_
      dsimp only [B₂]
      have hDc2 : 0 ≤ 2 * (D / c ^ 2) ^ 2 := by positivity
      rw [show 2 * ((D / c ^ 2) ^ 2 * (b ^ (-2 : ℝ) * (1 + |p / b|) ^ (2 * κ - 2)) *
          ‖kernelFourier K p‖ ^ 2) =
        (2 * (D / c ^ 2) ^ 2) *
          (b ^ (-2 : ℝ) * (1 + |p / b|) ^ (2 * κ - 2) * ‖kernelFourier K p‖ ^ 2) by ring]
      refine mul_le_mul_of_nonneg_left ?_ hDc2
      by_cases hp : p ∈ Set.Icc (-1 : ℝ) 1
      · rw [Set.indicator_of_mem hp]
        have heq_b : b ^ (-2 : ℝ) * (1 + |p / b|) ^ (2 * κ - 2) =
            b ^ (-2 * κ) * (b + |p|) ^ ((2 * κ - 1) - 1) := by
          rw [hpb_eq, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hb.le,
            ← Real.rpow_neg hb.le]
          calc b ^ (-2 : ℝ) * ((b + |p|) ^ (2 * κ - 2) * b ^ (-(2 * κ - 2)))
              = (b ^ (-2 : ℝ) * b ^ (-(2 * κ - 2))) * (b + |p|) ^ (2 * κ - 2) := by ring
            _ = b ^ (-2 * κ) * (b + |p|) ^ ((2 * κ - 1) - 1) := by
                rw [rpow_neg_two_mul_rpow_neg_sub_two hb, neg_mul,
                  show 2 * κ - 2 = (2 * κ - 1) - 1 by ring]
        rw [heq_b]
        have h1 : b ^ (-2 * κ) * (b + |p|) ^ ((2 * κ - 1) - 1) * ‖kernelFourier K p‖ ^ 2 ≤
            M_K ^ 2 * b ^ (-2 * κ) * (b + |p|) ^ ((2 * κ - 1) - 1) := by
          have hk2 : ‖kernelFourier K p‖ ^ 2 ≤ M_K ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_kernelFourier_le K p) 2
          calc b ^ (-2 * κ) * (b + |p|) ^ ((2 * κ - 1) - 1) * ‖kernelFourier K p‖ ^ 2
              ≤ b ^ (-2 * κ) * (b + |p|) ^ ((2 * κ - 1) - 1) * M_K ^ 2 :=
                mul_le_mul_of_nonneg_left hk2 (by positivity)
            _ = _ := by ring
        linarith [show 0 ≤ b ^ (-2 * κ) * ((1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) by
          positivity]
      · rw [Set.indicator_of_notMem hp]
        have habs1 : 1 ≤ |p| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hp
          rcases hp with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have hle_out : b ^ (-2 : ℝ) * (1 + |p / b|) ^ (2 * κ - 2) ≤
            b ^ (-2 * κ) * (1 + |p|) ^ (2 * κ) := by
          by_cases hk1 : κ ≤ 1
          · have h1 : (1 + |p / b|) ^ (2 * κ - 2) ≤ (|p| * b⁻¹) ^ (2 * κ - 2) :=
              Real.rpow_le_rpow_of_nonpos (by positivity)
                (by rw [abs_div, abs_of_pos hb, div_eq_mul_inv]; linarith) (by linarith)
            rw [Real.mul_rpow (abs_nonneg p) (by positivity), Real.inv_rpow hb.le,
              ← Real.rpow_neg hb.le] at h1
            have h2 : b ^ (-2 : ℝ) * (|p| ^ (2 * κ - 2) * b ^ (-(2 * κ - 2))) =
                b ^ (-2 * κ) * |p| ^ (2 * κ - 2) := by
              calc b ^ (-2 : ℝ) * (|p| ^ (2 * κ - 2) * b ^ (-(2 * κ - 2)))
                  = (b ^ (-2 : ℝ) * b ^ (-(2 * κ - 2))) * |p| ^ (2 * κ - 2) := by ring
                _ = b ^ (-2 * κ) * |p| ^ (2 * κ - 2) := by
                    rw [rpow_neg_two_mul_rpow_neg_sub_two hb, neg_mul]
            calc b ^ (-2 : ℝ) * (1 + |p / b|) ^ (2 * κ - 2)
                ≤ b ^ (-2 : ℝ) * (|p| ^ (2 * κ - 2) * b ^ (-(2 * κ - 2))) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = b ^ (-2 * κ) * |p| ^ (2 * κ - 2) := h2
              _ ≤ b ^ (-2 * κ) * |p| ^ (2 * κ) :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_exponent_le habs1 (by linarith)) (by positivity)
              _ ≤ b ^ (-2 * κ) * (1 + |p|) ^ (2 * κ) :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow (abs_nonneg p) (by linarith)
                      (by have := hB1.hκ; positivity)) (by positivity)
          · push Not at hk1
            rw [hpb_eq, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hb.le,
              ← Real.rpow_neg hb.le]
            calc b ^ (-2 : ℝ) * ((b + |p|) ^ (2 * κ - 2) * b ^ (-(2 * κ - 2)))
                = (b ^ (-2 : ℝ) * b ^ (-(2 * κ - 2))) * (b + |p|) ^ (2 * κ - 2) := by ring
              _ = b ^ (-2 * κ) * (b + |p|) ^ (2 * κ - 2) := by
                  rw [rpow_neg_two_mul_rpow_neg_sub_two hb, neg_mul]
              _ ≤ b ^ (-2 * κ) * (1 + |p|) ^ (2 * κ - 2) :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)) (by positivity)
              _ ≤ b ^ (-2 * κ) * (1 + |p|) ^ (2 * κ) :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg p]) (by linarith))
                    (by positivity)
        nlinarith [sq_nonneg ‖kernelFourier K p‖]
    linarith
  have hsq_int : Integrable (fun p : ℝ ↦ ‖deconvIntegrandDeriv K g b p‖ ^ 2) volume :=
    (hB₁_int.add hB₂_int).mono' (hF'_int.aestronglyMeasurable.norm.pow 2)
      (Filter.Eventually.of_forall fun p ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt p)
  refine ⟨(memLp_two_iff_integrable_sq_norm hF'_int.aestronglyMeasurable).mpr hsq_int, ?_⟩
  have hB₁_val : (∫ p : ℝ, B₁ p) = 2 * (c⁻¹ ^ 2 * J₁) * b ^ (-2 * κ) := by
    dsimp only [B₁, J₁]
    rw [show (fun p : ℝ ↦ 2 * (c⁻¹ ^ 2 * b ^ (-2 * κ) *
        ((1 + |p|) ^ (2 * κ) * ‖deriv (kernelFourier K) p‖ ^ 2))) =
      fun p : ℝ ↦ (2 * (c⁻¹ ^ 2 * b ^ (-2 * κ))) *
        ((1 + |p|) ^ (2 * κ) * ‖deriv (kernelFourier K) p‖ ^ 2) by ext p; ring,
      integral_const_mul]
    ring
  have hB₂_val : (∫ p : ℝ, B₂ p) ≤
      2 * (D / c ^ 2) ^ 2 * (J₂ + M_K ^ 2 * (2 * ((2 : ℝ) ^ (2 * κ - 1) / (2 * κ - 1)))) *
        b ^ (-2 * κ) := by
    dsimp only [B₂]
    have h_ind_int : Integrable (Set.indicator (Set.Icc (-1 : ℝ) 1)
        (fun q ↦ M_K ^ 2 * b ^ (-2 * κ) * (b + |q|) ^ ((2 * κ - 1) - 1))) volume :=
      IntegrableOn.integrable_indicator (((continuous_const.add continuous_abs).rpow_const
        (fun p ↦ Or.inl (by positivity : (0 : ℝ) < b + |p|).ne')).const_mul
        (M_K ^ 2 * b ^ (-2 * κ))).integrableOn_Icc measurableSet_Icc
    rw [integral_const_mul, integral_add
      ((integrable_rpow_two_mul_norm_sq_kernelFourier hA).const_mul (b ^ (-2 * κ))) h_ind_int,
      integral_const_mul, integral_indicator measurableSet_Icc,
      ← setIntegral_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_const_mul]
    have h1 := integral_Icc_rpow_add_abs_le hb hb1 (by linarith : 0 < 2 * κ - 1)
    have hDc2 : 0 ≤ 2 * (D / c ^ 2) ^ 2 := by positivity
    dsimp only [J₂]
    calc 2 * (D / c ^ 2) ^ 2 * (b ^ (-2 * κ) *
            (∫ p : ℝ, (1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) +
          M_K ^ 2 * b ^ (-2 * κ) * ∫ p in (-1 : ℝ)..1, (b + |p|) ^ ((2 * κ - 1) - 1))
        ≤ 2 * (D / c ^ 2) ^ 2 * (b ^ (-2 * κ) *
            (∫ p : ℝ, (1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) +
          M_K ^ 2 * b ^ (-2 * κ) * (2 * ((2 : ℝ) ^ (2 * κ - 1) / (2 * κ - 1)))) := by
            gcongr
      _ = 2 * (D / c ^ 2) ^ 2 * (J₂ + M_K ^ 2 * (2 * ((2 : ℝ) ^ (2 * κ - 1) / (2 * κ - 1)))) *
            b ^ (-2 * κ) := by dsimp only [J₂]; ring
  calc (∫ p : ℝ, ‖deconvIntegrandDeriv K g b p‖ ^ 2)
      ≤ ∫ p : ℝ, (B₁ p + B₂ p) := integral_mono hsq_int (hB₁_int.add hB₂_int) hpt
    _ = (∫ p : ℝ, B₁ p) + (∫ p : ℝ, B₂ p) := integral_add hB₁_int hB₂_int
    _ ≤ C_d2 * b ^ (-2 * κ) := by
        have : C_d2 * b ^ (-2 * κ) =
            (2 * (c⁻¹ ^ 2 * J₁) * b ^ (-2 * κ)) +
            2 * (D / c ^ 2) ^ 2 * (J₂ + M_K ^ 2 * (2 * ((2 : ℝ) ^ (2 * κ - 1) / (2 * κ - 1)))) *
              b ^ (-2 * κ) + 1 * b ^ (-2 * κ) := by dsimp only [C_d2]; ring
        linarith [show 0 ≤ b ^ (-2 * κ) by positivity]

/-- Continuity of the deconvolution kernel $u \mapsto W_b(u)$ for $b > 0$. -/
lemma continuous_deconvKernel {K g : ℝ → ℝ} {m : ℕ} {κ c C D : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D) {b : ℝ} (hb : 0 < b) :
    Continuous (deconvKernel K g b) := by
  rw [show deconvKernel K g b = fun u : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ *
      ∫ p : ℝ, Complex.exp (-I * (p : ℂ) * (u : ℂ)) * deconvIntegrand K g b p from
    funext fun u ↦ by rw [deconvKernel_def]; simp_rw [deconvIntegrand_apply]]
  exact continuous_const.mul (continuous_of_dominated
    (bound := fun p : ℝ ↦ ‖deconvIntegrand K g b p‖)
    (fun u ↦ ((by fun_prop : Continuous fun p : ℝ ↦
      Complex.exp (-I * (p : ℂ) * (u : ℂ))).aestronglyMeasurable.mul
      (integrable_deconvIntegrand hA hB1 hb).aestronglyMeasurable))
    (fun u ↦ Filter.Eventually.of_forall fun p ↦ by
      rw [norm_mul, Complex.norm_exp, show (-I * (p : ℂ) * (u : ℂ)).re = 0 by simp,
        Real.exp_zero, one_mul])
    (integrable_deconvIntegrand hA hB1 hb).norm
    (Filter.Eventually.of_forall fun p ↦ by fun_prop))

private lemma integrable_and_integral_norm_deconvKernel_le {K g : ℝ → ℝ} {m : ℕ} {κ c C D : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D)
    (hKft_deriv_L2 : Integrable (fun p : ℝ ↦ |p| ^ (2 * κ) * ‖deriv (kernelFourier K) p‖ ^ 2)
      volume)
    (hκ_half : 1 / 2 < κ) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ b : ℝ, 0 < b → b ≤ 1 →
      Integrable (fun u : ℝ ↦ ‖deconvKernel K g b u‖) volume ∧
      (∫ u : ℝ, ‖deconvKernel K g b u‖) ≤ C₂ * b ^ (-κ) := by
  obtain ⟨_, _, hF'_spec⟩ := integrable_deconvIntegrandDeriv_and_bound hA hB1
  obtain ⟨C_d2, hCd2_pos, hF'_L2⟩ :=
    memLp_two_and_integral_norm_sq_deconvIntegrandDeriv hA hB1 hKft_deriv_L2 hκ_half
  let K₀ : ℝ := c⁻¹ ^ 2 * (∫ p : ℝ, (1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2)
  have hK₀_nn : 0 ≤ K₀ := mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ by positivity)
  let C₂ : ℝ := Real.pi / 2 + 2⁻¹ * ((2 * Real.pi)⁻¹ * (K₀ + C_d2)) + 1
  refine ⟨C₂, by positivity, fun b hb hb1 ↦ ?_⟩
  have hbk_pos : 0 < b ^ (-κ) := Real.rpow_pos_of_pos hb _
  obtain ⟨hF_L2, hF_sq_le⟩ := memLp_two_and_integral_norm_sq_deconvIntegrand hA hB1 hb hb1
  obtain ⟨hW_sq_int, hW_sq_eq⟩ := plancherel_inv_two_pi_integral_norm_sq
    (integrable_deconvIntegrand hA hB1 hb) hF_L2
  have hW_sq_int' : Integrable (fun u : ℝ ↦ ‖deconvKernel K g b u‖ ^ 2) volume := by
    simpa only [deconvKernel_def, deconvIntegrand_apply] using hW_sq_int
  have hW_sq_eq' : (∫ u : ℝ, ‖deconvKernel K g b u‖ ^ 2) =
      (2 * Real.pi)⁻¹ * ∫ p : ℝ, ‖deconvIntegrand K g b p‖ ^ 2 := by
    simpa only [deconvKernel_def, deconvIntegrand_apply] using hW_sq_eq
  obtain ⟨hF'_L2_b, hF'_sq_le⟩ := hF'_L2 b hb hb1
  obtain ⟨hWd_sq_int, hWd_sq_eq⟩ := plancherel_inv_two_pi_integral_norm_sq
    (hF'_spec b hb hb1).1 hF'_L2_b
  have hWd_norm_eq : ∀ u : ℝ,
      ‖(2 * Real.pi : ℂ)⁻¹ * ∫ p : ℝ, Complex.exp (-I * (p : ℂ) * (u : ℂ)) *
        deconvIntegrandDeriv K g b p‖ ^ 2 = u ^ 2 * ‖deconvKernel K g b u‖ ^ 2 := by
    intro u
    have hid := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (mul_deconvKernel_eq_fourier_deriv hA hB1 hb hb1 u)
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_neg, ← inv_two_pi_mul_integral_exp_neg_eq_fourier, mul_pow, sq_abs] at hid
    exact hid.symm
  have huW_sq_int : Integrable (fun u : ℝ ↦ u ^ 2 * ‖deconvKernel K g b u‖ ^ 2) volume := by
    simpa only [hWd_norm_eq] using hWd_sq_int
  have huW_sq_eq : (∫ u : ℝ, u ^ 2 * ‖deconvKernel K g b u‖ ^ 2) =
      (2 * Real.pi)⁻¹ * ∫ p : ℝ, ‖deconvIntegrandDeriv K g b p‖ ^ 2 := by
    simpa only [hWd_norm_eq] using hWd_sq_eq
  let B_dom : ℝ → ℝ := fun u ↦
    (b ^ (-κ) / 2) * (1 + u ^ 2)⁻¹ +
      (2 * b ^ (-κ))⁻¹ * (‖deconvKernel K g b u‖ ^ 2 + u ^ 2 * ‖deconvKernel K g b u‖ ^ 2)
  have hB_dom_int : Integrable B_dom volume :=
    (integrable_inv_one_add_sq.const_mul (b ^ (-κ) / 2)).add
      ((hW_sq_int'.add huW_sq_int).const_mul (2 * b ^ (-κ))⁻¹)
  have hpt : ∀ u : ℝ, ‖deconvKernel K g b u‖ ≤ B_dom u := by
    intro u
    let A : ℝ := b ^ (-κ)
    have hA_pos : 0 < A := by positivity
    have ht_pos : 0 < 1 + u ^ 2 := by positivity
    have hsq : 0 ≤ (A * (1 + u ^ 2)⁻¹ - ‖deconvKernel K g b u‖) ^ 2 := sq_nonneg _
    have hmul : 2 * A * (1 + u ^ 2)⁻¹ * ‖deconvKernel K g b u‖ ≤
        A ^ 2 * ((1 + u ^ 2)⁻¹) ^ 2 + ‖deconvKernel K g b u‖ ^ 2 := by linarith
    have hdiv : ‖deconvKernel K g b u‖ ≤
        (A / 2) * (1 + u ^ 2)⁻¹ + (2 * A)⁻¹ * ((1 + u ^ 2) * ‖deconvKernel K g b u‖ ^ 2) := by
      have hpos_den : 0 < 2 * A * (1 + u ^ 2)⁻¹ := by positivity
      refine le_of_mul_le_mul_left ?_ hpos_den
      calc (2 * A * (1 + u ^ 2)⁻¹) * ‖deconvKernel K g b u‖
          ≤ A ^ 2 * ((1 + u ^ 2)⁻¹) ^ 2 + ‖deconvKernel K g b u‖ ^ 2 := hmul
        _ = (2 * A * (1 + u ^ 2)⁻¹) *
              ((A / 2) * (1 + u ^ 2)⁻¹ +
                (2 * A)⁻¹ * ((1 + u ^ 2) * ‖deconvKernel K g b u‖ ^ 2)) := by
            field_simp [hA_pos.ne', ht_pos.ne']
    simpa only [B_dom, A, add_mul, one_mul] using hdiv
  have hW_int : Integrable (fun u : ℝ ↦ ‖deconvKernel K g b u‖) volume :=
    hB_dom_int.mono' (continuous_deconvKernel hA hB1 hb).norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt u)
  refine ⟨hW_int, ?_⟩
  have hW_sum_int : Integrable
      (fun v : ℝ ↦ ‖deconvKernel K g b v‖ ^ 2 + v ^ 2 * ‖deconvKernel K g b v‖ ^ 2) volume :=
    hW_sq_int'.add huW_sq_int
  have hB_val : (∫ u : ℝ, B_dom u) ≤
      (Real.pi / 2 + 2⁻¹ * ((2 * Real.pi)⁻¹ * (K₀ + C_d2))) * b ^ (-κ) := by
    have hB_eq : (∫ u : ℝ, B_dom u) =
        (∫ v : ℝ, (b ^ (-κ) / 2) * (1 + v ^ 2)⁻¹) +
          ∫ v : ℝ, (2 * b ^ (-κ))⁻¹ *
            (‖deconvKernel K g b v‖ ^ 2 + v ^ 2 * ‖deconvKernel K g b v‖ ^ 2) :=
      integral_add (integrable_inv_one_add_sq.const_mul (b ^ (-κ) / 2))
        (hW_sum_int.const_mul (2 * b ^ (-κ))⁻¹)
    rw [hB_eq, integral_const_mul, integral_univ_inv_one_add_sq, integral_const_mul,
      integral_add hW_sq_int' huW_sq_int, hW_sq_eq', huW_sq_eq]
    have hsum_sq : (2 * Real.pi)⁻¹ * (∫ p : ℝ, ‖deconvIntegrand K g b p‖ ^ 2) +
        (2 * Real.pi)⁻¹ * (∫ p : ℝ, ‖deconvIntegrandDeriv K g b p‖ ^ 2) ≤
        (2 * Real.pi)⁻¹ * (K₀ + C_d2) * b ^ (-2 * κ) := by
      have h1 : (∫ p : ℝ, ‖deconvIntegrand K g b p‖ ^ 2) ≤ K₀ * b ^ (-2 * κ) := by
        simpa only [K₀] using hF_sq_le
      nlinarith [show (0 : ℝ) < (2 * Real.pi)⁻¹ by positivity]
    have hb_cancel : (2 * b ^ (-κ))⁻¹ * ((2 * Real.pi)⁻¹ * (K₀ + C_d2) * b ^ (-2 * κ)) =
        2⁻¹ * ((2 * Real.pi)⁻¹ * (K₀ + C_d2)) * b ^ (-κ) := by
      have hb_split : b ^ (-2 * κ) = b ^ (-κ) * b ^ (-κ) := by
        rw [← Real.rpow_add hb]; congr 1; ring
      have hb_ne : b ^ (-κ) ≠ 0 := by positivity
      rw [hb_split, mul_inv]; field_simp [hb_ne]
    calc (b ^ (-κ) / 2) * Real.pi +
          (2 * b ^ (-κ))⁻¹ * ((2 * Real.pi)⁻¹ * (∫ p : ℝ, ‖deconvIntegrand K g b p‖ ^ 2) +
            (2 * Real.pi)⁻¹ * (∫ p : ℝ, ‖deconvIntegrandDeriv K g b p‖ ^ 2))
        ≤ (b ^ (-κ) / 2) * Real.pi +
            (2 * b ^ (-κ))⁻¹ * ((2 * Real.pi)⁻¹ * (K₀ + C_d2) * b ^ (-2 * κ)) :=
          add_le_add le_rfl
            (mul_le_mul_of_nonneg_left hsum_sq (inv_nonneg.mpr (mul_nonneg zero_le_two hbk_pos.le)))
      _ = (Real.pi / 2 + 2⁻¹ * ((2 * Real.pi)⁻¹ * (K₀ + C_d2))) * b ^ (-κ) := by
          rw [hb_cancel]; ring
  calc (∫ u : ℝ, ‖deconvKernel K g b u‖)
      ≤ ∫ u : ℝ, B_dom u := integral_mono hW_int hB_dom_int hpt
    _ ≤ (Real.pi / 2 + 2⁻¹ * ((2 * Real.pi)⁻¹ * (K₀ + C_d2))) * b ^ (-κ) := hB_val
    _ ≤ C₂ * b ^ (-κ) := by
        have : 0 ≤ b ^ (-κ) := by positivity
        dsimp only [C₂]; nlinarith

/-- Integrability of $\|W_b(u)\|$ over $\mathbb{R}$ for $0 < b \le 1$. -/
lemma integrable_norm_deconvKernel {K g : ℝ → ℝ} {m : ℕ} {κ c C D : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D)
    (hKft_deriv_L2 : Integrable (fun p : ℝ ↦ |p| ^ (2 * κ) * ‖deriv (kernelFourier K) p‖ ^ 2)
      volume)
    (hκ_half : 1 / 2 < κ) {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    Integrable (fun u : ℝ ↦ ‖deconvKernel K g b u‖) volume := by
  obtain ⟨_, _, hspec⟩ :=
    integrable_and_integral_norm_deconvKernel_le hA hB1 hKft_deriv_L2 hκ_half
  exact (hspec b hb hb1).1

/-- Uniform $L^1$ bound on the deconvolution kernel:
$\int_{-\infty}^{+\infty} \|W_b(u)\|\,du \le C_2 b^{-\kappa}$ for all $b \in (0, 1]$. -/
theorem integral_norm_deconvKernel_le {K g : ℝ → ℝ} {m : ℕ} {κ c C D : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D)
    (hKft_deriv_L2 : Integrable (fun p : ℝ ↦ |p| ^ (2 * κ) * ‖deriv (kernelFourier K) p‖ ^ 2)
      volume)
    (hκ_half : 1 / 2 < κ) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ b : ℝ, 0 < b → b ≤ 1 →
      (∫ u : ℝ, ‖deconvKernel K g b u‖) ≤ C₂ * b ^ (-κ) := by
  obtain ⟨C₂, hC₂_pos, hspec⟩ :=
    integrable_and_integral_norm_deconvKernel_le hA hB1 hKft_deriv_L2 hκ_half
  exact ⟨C₂, hC₂_pos, fun b hb hb1 ↦ (hspec b hb hb1).2⟩

/-- Integrability of $\|W_b(u)\|^\nu$ over $\mathbb{R}$ for $\nu \ge 1$ and $0 < b \le 1$. -/
lemma integrable_norm_rpow_deconvKernel {K g : ℝ → ℝ} {m : ℕ} {κ c C D : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D)
    (hKft_deriv_L2 : Integrable (fun p : ℝ ↦ |p| ^ (2 * κ) * ‖deriv (kernelFourier K) p‖ ^ 2)
      volume)
    (hκ_half : 1 / 2 < κ) {ν : ℝ} (hν : 1 ≤ ν) {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    Integrable (fun u : ℝ ↦ ‖deconvKernel K g b u‖ ^ ν) volume := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := norm_deconvKernel_le hA hB1
  have hW_int := integrable_norm_deconvKernel hA hB1 hKft_deriv_L2 hκ_half hb hb1
  refine (hW_int.const_mul (C₀ ^ (ν - 1) * b ^ (-(ν - 1) * κ))).mono'
    (((continuous_id.rpow_const (fun _ ↦ Or.inr (by linarith))).measurable.comp_aemeasurable
      hW_int.aemeasurable).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hw_nn : 0 ≤ ‖deconvKernel K g b u‖ := norm_nonneg _
  have hsplit : ‖deconvKernel K g b u‖ ^ ν =
      ‖deconvKernel K g b u‖ ^ (ν - 1) * ‖deconvKernel K g b u‖ := by
    rcases eq_or_lt_of_le hw_nn with hw0 | hwpos
    · rw [← hw0, Real.zero_rpow (by linarith), mul_zero]
    · conv_lhs => rw [show ν = (ν - 1) + 1 by ring, Real.rpow_add hwpos, Real.rpow_one]
  have hpow : ‖deconvKernel K g b u‖ ^ (ν - 1) ≤ C₀ ^ (ν - 1) * b ^ (-(ν - 1) * κ) := by
    calc ‖deconvKernel K g b u‖ ^ (ν - 1) ≤ (C₀ * b ^ (-κ)) ^ (ν - 1) :=
          Real.rpow_le_rpow hw_nn (hC₀ b hb hb1 u) (by linarith)
      _ = C₀ ^ (ν - 1) * (b ^ (-κ)) ^ (ν - 1) := Real.mul_rpow hC₀_pos.le (by positivity)
      _ = C₀ ^ (ν - 1) * b ^ (-(ν - 1) * κ) := by
          rw [← Real.rpow_mul hb.le]; congr 2; ring
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right hpow hw_nn

/-- Uniform $L^\nu$ bound on the deconvolution kernel for $\nu \ge 1$:
$\int_{-\infty}^{+\infty} \|W_b(u)\|^\nu\,du \le C_\nu b^{-\nu\kappa}$ for all $b \in (0, 1]$. -/
theorem integral_norm_rpow_deconvKernel_le {K g : ℝ → ℝ} {m : ℕ} {κ c C D : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D)
    (hKft_deriv_L2 : Integrable (fun p : ℝ ↦ |p| ^ (2 * κ) * ‖deriv (kernelFourier K) p‖ ^ 2)
      volume)
    (hκ_half : 1 / 2 < κ) {ν : ℝ} (hν : 1 ≤ ν) :
    ∃ Cν : ℝ, 0 < Cν ∧ ∀ b : ℝ, 0 < b → b ≤ 1 →
      (∫ u : ℝ, ‖deconvKernel K g b u‖ ^ ν) ≤ Cν * b ^ (-ν * κ) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := norm_deconvKernel_le hA hB1
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := integral_norm_deconvKernel_le hA hB1 hKft_deriv_L2 hκ_half
  refine ⟨C₀ ^ (ν - 1) * C₂, by positivity, fun b hb hb1 ↦ ?_⟩
  have hbk_pos : 0 < b ^ (-κ) := Real.rpow_pos_of_pos hb _
  have hW_int := integrable_norm_deconvKernel hA hB1 hKft_deriv_L2 hκ_half hb hb1
  have hnu_int := integrable_norm_rpow_deconvKernel hA hB1 hKft_deriv_L2 hκ_half hν hb hb1
  have hpt : ∀ u : ℝ, ‖deconvKernel K g b u‖ ^ ν ≤
      C₀ ^ (ν - 1) * b ^ (-(ν - 1) * κ) * ‖deconvKernel K g b u‖ := by
    intro u
    have hw_nn : 0 ≤ ‖deconvKernel K g b u‖ := norm_nonneg _
    have hsplit : ‖deconvKernel K g b u‖ ^ ν =
        ‖deconvKernel K g b u‖ ^ (ν - 1) * ‖deconvKernel K g b u‖ := by
      rcases eq_or_lt_of_le hw_nn with hw0 | hwpos
      · rw [← hw0, Real.zero_rpow (by linarith), mul_zero]
      · conv_lhs => rw [show ν = (ν - 1) + 1 by ring, Real.rpow_add hwpos, Real.rpow_one]
    have hpow : ‖deconvKernel K g b u‖ ^ (ν - 1) ≤ C₀ ^ (ν - 1) * b ^ (-(ν - 1) * κ) := by
      calc ‖deconvKernel K g b u‖ ^ (ν - 1) ≤ (C₀ * b ^ (-κ)) ^ (ν - 1) :=
            Real.rpow_le_rpow hw_nn (hC₀ b hb hb1 u) (by linarith)
        _ = C₀ ^ (ν - 1) * (b ^ (-κ)) ^ (ν - 1) := Real.mul_rpow hC₀_pos.le (by positivity)
        _ = C₀ ^ (ν - 1) * b ^ (-(ν - 1) * κ) := by
            rw [← Real.rpow_mul hb.le]; congr 2; ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right hpow hw_nn
  calc (∫ u : ℝ, ‖deconvKernel K g b u‖ ^ ν)
      ≤ ∫ u : ℝ, C₀ ^ (ν - 1) * b ^ (-(ν - 1) * κ) * ‖deconvKernel K g b u‖ :=
        integral_mono hnu_int (hW_int.const_mul _) hpt
    _ = C₀ ^ (ν - 1) * b ^ (-(ν - 1) * κ) * (∫ u : ℝ, ‖deconvKernel K g b u‖) :=
        integral_const_mul _ _
    _ ≤ C₀ ^ (ν - 1) * b ^ (-(ν - 1) * κ) * (C₂ * b ^ (-κ)) :=
        mul_le_mul_of_nonneg_left (hC₂ b hb hb1) (by positivity)
    _ = (C₀ ^ (ν - 1) * C₂) * b ^ (-ν * κ) := by
        have hb_comb : b ^ (-(ν - 1) * κ) * b ^ (-κ) = b ^ (-ν * κ) := by
          rw [← Real.rpow_add hb]; congr 1; ring
        calc C₀ ^ (ν - 1) * b ^ (-(ν - 1) * κ) * (C₂ * b ^ (-κ))
            = (C₀ ^ (ν - 1) * C₂) * (b ^ (-(ν - 1) * κ) * b ^ (-κ)) := by ring
          _ = _ := by rw [hb_comb]

/-- Symmetry under $p \mapsto -p$ shows that `deconvKernel` is real-valued. -/
lemma im_deconvKernel_eq_zero (K g : ℝ → ℝ) (b u : ℝ) :
    (deconvKernel K g b u).im = 0 := by
  let F : ℝ → ℂ := fun p ↦
    Complex.exp (-I * (p : ℂ) * (u : ℂ)) * (kernelFourier K p / mellinOne g (p / b))
  have hsymm : ∀ p : ℝ, F (-p) = starRingEnd ℂ (F p) := by
    intro p; dsimp only [F]
    rw [map_mul, map_div₀, ← Complex.exp_conj, kernelFourier_neg_param,
      show (-p) / b = -(p / b) by ring, mellinOne_neg_param]
    congr 2; simp [mul_comm]
  have hint_conj : (∫ p : ℝ, F p) = starRingEnd ℂ (∫ p : ℝ, F p) := by
    calc (∫ p : ℝ, F p) = ∫ p : ℝ, F (-p) := (integral_neg_eq_self F volume).symm
      _ = ∫ p : ℝ, starRingEnd ℂ (F p) := by congr 1 with p; exact hsymm p
      _ = starRingEnd ℂ (∫ p : ℝ, F p) := integral_conj
  have him_int : (∫ p : ℝ, F p).im = 0 := by
    have h := congrArg Complex.im hint_conj; simp at h; linarith
  rw [deconvKernel_def]
  change ((2 * Real.pi : ℂ)⁻¹ * ∫ p : ℝ, F p).im = 0
  have hpi_re : ((2 * Real.pi : ℂ)⁻¹).im = 0 := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_inv, Complex.ofReal_im]
  rw [Complex.mul_im, hpi_re, him_int]; ring

end Papers.arxiv_2403_13410
