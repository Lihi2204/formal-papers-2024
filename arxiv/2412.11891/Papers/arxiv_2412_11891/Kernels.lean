module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongxiao Zhao, Hussein Aluie, "Calculating
   Spectra by Sequential High-Pass Filtering", arXiv:2412.11891 (v1),
   https://arxiv.org/abs/2412.11891v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2412_11891.Defs

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# High-Order Filtering Kernels and Fourier Moments

Formalization of Section 3.1 and Section 3.2 of Zhao and Aluie (arXiv:2412.11891v1), covering the
one-dimensional kernel Fourier transform, rapid spatial decay, the moments-derivatives relation,
vanishing odd moments of even kernels, $p$-th order filtering kernels, the Taylor remainder
factorization $\widehat{G}(k) = 1 + k^{p+1}\phi(k)$, and concrete 1st-order and 3rd-order kernels
(top-hat, Gaussian, and multi-Gaussian $G^{\mathrm{p3}}_\ell$).

## Main declarations

- `Papers.arxiv_2412_11891.kernelFourier1D`: 1D kernel Fourier transform
  $\widehat{G}(k) = \int_{-\infty}^\infty G(x) e^{-ikx}\,\mathrm{d}x$.
- `Papers.arxiv_2412_11891.HasRapidDecay1D`: super-polynomial spatial decay
  $|x|^m |G(x)| \le C_m$ for all $m \in \mathbb{N}$.
- `Papers.arxiv_2412_11891.iteratedDeriv_kernelFourier1D_zero`: moments-derivatives relation
  $\widehat{G}^{(n)}(0) = (-i)^n \int_{-\infty}^\infty x^n G(x)\,\mathrm{d}x$.
- `Papers.arxiv_2412_11891.IsPthOrderKernel`: predicate characterizing a normalized, even,
  rapidly-decaying $p$-th order kernel ($p$ odd, vanishing moments up to order $p$, nonvanishing
  $(p+1)$-st moment).
- `Papers.arxiv_2412_11891.kernelRemainderPhi`: Taylor remainder factor $\phi(k)$ in
  $\widehat{G}(k) = 1 + k^{p+1}\phi(k)$ with $\phi(0) \neq 0$ and $\phi'(0) = 0$.
- `Papers.arxiv_2412_11891.topHatKernel`, `Papers.arxiv_2412_11891.gaussianKernel1D`,
  `Papers.arxiv_2412_11891.gaussianKernelND`, and
  `Papers.arxiv_2412_11891.multiGaussianP3Kernel`: concrete 1st- and 3rd-order filtering kernels.

## Source correspondence

- `ex_article.tex`, Section 3.1 (eqs. (8)–(13)) and Section 3.2 (eqs. (14)–(17)).

## Formalization Notes

- Equation (10) omits the $(-i)^n$ phase factor;
  `iteratedDeriv_kernelFourier1D_zero` proves the exact identity with $(-i)^n$.
- The unnumbered parameter equation in Section 3.2 writes $x_0 = \frac{c\ell^2}{12(c-1)} -
  \frac{\ell'^2}{12}$ without squaring $x_0$; `literal_gaussP3_second_moment_ne_zero` exhibits
  nonzero second moment for the un-squared formula at the paper's parameters, while
  `multiGaussianP3Kernel` uses $x_0 = \sqrt{\frac{c\ell^2}{12(c-1)} - \frac{\ell'^2}{12}}$.
-/

public section

open MeasureTheory Set Filter Topology
open scoped FourierTransform Real

namespace Papers.arxiv_2412_11891

/-! ### 1D Kernel Fourier Transform and Basic Properties (Section 3.1) -/

section KernelFourier

/-- One-dimensional kernel Fourier transform
$\widehat{G}(k) = \int_{-\infty}^{\infty} G(x)\,e^{-i k x}\,\mathrm{d}x$
(Section 3.1, eqs. (9)–(12)). -/
@[nolint defsWithUnderscore, expose]
noncomputable def kernelFourier1D (G : ℝ → ℝ) (k : ℝ) : ℂ :=
  ∫ x : ℝ, (G x : ℂ) * Complex.exp (-Complex.I * k * x)

theorem kernelFourier1D_def (G : ℝ → ℝ) (k : ℝ) :
    kernelFourier1D G k = ∫ x : ℝ, (G x : ℂ) * Complex.exp (-Complex.I * k * x) :=
  rfl

/-- Bridge between `kernelFourier1D` (angular wavenumber $k$) and Mathlib's cyclic-frequency
Fourier transform `𝓕` evaluated at $\xi = k / (2\pi)$. -/
theorem kernelFourier1D_eq_fourier (G : ℝ → ℝ) (k : ℝ) :
    kernelFourier1D G k = 𝓕 (fun x : ℝ => (G x : ℂ)) (k / (2 * Real.pi)) := by
  rw [kernelFourier1D, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm (Complex.exp _)]
  congr 2
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  push_cast
  field_simp [hpi]

/-- Evaluation at zero wavenumber: $\widehat{G}(0) = \int_{-\infty}^\infty G(x)\,\mathrm{d}x$. -/
theorem kernelFourier1D_zero (G : ℝ → ℝ) :
    kernelFourier1D G 0 = ((∫ x : ℝ, G x : ℝ) : ℂ) := by
  simp only [kernelFourier1D, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
  exact integral_ofReal

/-- For an even kernel $G(-x) = G(x)$, its Fourier transform is even:
$\widehat{G}(-k) = \widehat{G}(k)$. -/
theorem kernelFourier1D_neg_of_even {G : ℝ → ℝ} (heven : ∀ x, G (-x) = G x) (k : ℝ) :
    kernelFourier1D G (-k) = kernelFourier1D G k := by
  simp only [kernelFourier1D]
  have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ) (volume : Measure ℝ) volume :=
    Measure.measurePreserving_neg volume
  have hcomp := hmp.integral_comp'
    (fun x : ℝ => (G x : ℂ) * Complex.exp (-Complex.I * (-k : ℝ) * x))
  rw [← hcomp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change (G (-x) : ℂ) * Complex.exp (-Complex.I * (-k : ℝ) * (-x : ℝ)) =
    (G x : ℂ) * Complex.exp (-Complex.I * (k : ℝ) * (x : ℝ))
  simp only [heven x, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]

/-- For an integrable even kernel $G$, $\widehat{G}(k) = \int_{-\infty}^\infty G(x)\cos(kx)\,
\mathrm{d}x$ (Section 3.1). -/
theorem kernelFourier1D_real_of_even {G : ℝ → ℝ} (hG : Integrable G volume)
    (heven : ∀ x, G (-x) = G x) (k : ℝ) :
    kernelFourier1D G k = ((∫ x : ℝ, G x * Real.cos (k * x) : ℝ) : ℂ) := by
  have hcos_int : Integrable (fun x : ℝ => G x * Real.cos (k * x)) volume := by
    refine hG.norm.mono' (hG.aestronglyMeasurable.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hsin_int : Integrable (fun x : ℝ => G x * Real.sin (k * x)) volume := by
    refine hG.norm.mono' (hG.aestronglyMeasurable.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hsin_zero : ∫ x : ℝ, G x * Real.sin (k * x) = 0 := by
    have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ) (volume : Measure ℝ) volume :=
      Measure.measurePreserving_neg volume
    have hneg : ∫ x : ℝ, G (-x) * Real.sin (k * (-x)) = ∫ x : ℝ, G x * Real.sin (k * x) :=
      hmp.integral_comp' (fun x : ℝ => G x * Real.sin (k * x))
    have hodd : (fun x : ℝ => G (-x) * Real.sin (k * (-x))) =
        fun x : ℝ => -(G x * Real.sin (k * x)) := by
      ext x
      rw [heven x, mul_neg, Real.sin_neg, mul_neg]
    rw [hodd, integral_neg] at hneg
    linarith
  have hsplit : ∀ x : ℝ, (G x : ℂ) * Complex.exp (-Complex.I * k * x) =
      ((G x * Real.cos (k * x) : ℝ) : ℂ) -
        Complex.I * ((G x * Real.sin (k * x) : ℝ) : ℂ) := by
    intro x
    have hexp : -Complex.I * (k : ℂ) * (x : ℂ) = (-((k * x : ℝ) : ℂ)) * Complex.I := by
      push_cast
      ring
    rw [hexp, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    push_cast
    ring
  have hc_eq : (∫ a : ℝ, ((G a * Real.cos (k * a) : ℝ) : ℂ)) =
      ((∫ x : ℝ, G x * Real.cos (k * x) : ℝ) : ℂ) := integral_ofReal
  have hs_eq : (∫ a : ℝ, ((G a * Real.sin (k * a) : ℝ) : ℂ)) =
      ((∫ x : ℝ, G x * Real.sin (k * x) : ℝ) : ℂ) := integral_ofReal
  simp_rw [kernelFourier1D, hsplit]
  rw [integral_sub (f := fun x => ((G x * Real.cos (k * x) : ℝ) : ℂ))
    (g := fun x => Complex.I * ((G x * Real.sin (k * x) : ℝ) : ℂ))
    (Complex.ofRealCLM.integrable_comp hcos_int)
    ((Complex.ofRealCLM.integrable_comp hsin_int).const_mul Complex.I),
    integral_const_mul, hc_eq, hs_eq, hsin_zero, Complex.ofReal_zero, mul_zero, sub_zero]

/-- For an integrable even kernel $G$, the imaginary part of $\widehat{G}(k)$ vanishes. -/
theorem kernelFourier1D_im_eq_zero_of_even {G : ℝ → ℝ} (hG : Integrable G volume)
    (heven : ∀ x, G (-x) = G x) (k : ℝ) :
    (kernelFourier1D G k).im = 0 := by
  rw [kernelFourier1D_real_of_even hG heven]
  exact Complex.ofReal_im _

end KernelFourier

/-! ### Rapid Spatial Decay and the Moments-Derivatives Relation (Section 3.1, eq. 10) -/

section RapidDecayAndMoments

/-- Super-polynomial spatial decay in 1D (Section 3.1): $G$ is measurable and $|x|^m |G(x)|$ is
uniformly bounded on $\mathbb{R}$ for every $m \in \mathbb{N}$. -/
@[nolint defsWithUnderscore, expose] def HasRapidDecay1D (G : ℝ → ℝ) : Prop :=
  Measurable G ∧ ∀ m : ℕ, ∃ C : ℝ, ∀ x : ℝ, |x| ^ m * |G x| ≤ C

theorem HasRapidDecay1D.integrable_pow_mul_abs {G : ℝ → ℝ} (hG : HasRapidDecay1D G) (m : ℕ) :
    Integrable (fun x : ℝ => |x| ^ m * |G x|) volume := by
  obtain ⟨C₀, hC₀⟩ := hG.2 m
  obtain ⟨C₂, hC₂⟩ := hG.2 (m + 2)
  have hmeas : AEStronglyMeasurable (fun x : ℝ => |x| ^ m * |G x|) volume :=
    ((continuous_abs.pow m).measurable.mul
      (continuous_abs.measurable.comp hG.1)).aestronglyMeasurable
  refine (integrable_inv_one_add_sq.const_mul (|C₀| + |C₂|)).mono' hmeas
    (Filter.Eventually.of_forall fun x => ?_)
  have hnonneg : 0 ≤ |x| ^ m * |G x| := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  have hpos : 0 < 1 + x ^ 2 := by positivity
  rw [le_mul_inv_iff₀ hpos]
  have h1 : |x| ^ m * |G x| ≤ |C₀| := (hC₀ x).trans (le_abs_self C₀)
  have h2 : |x| ^ (m + 2) * |G x| ≤ |C₂| := (hC₂ x).trans (le_abs_self C₂)
  have hsq : |x| ^ m * |G x| * x ^ 2 = |x| ^ (m + 2) * |G x| := by
    rw [← sq_abs, pow_add]
    ring
  nlinarith

theorem HasRapidDecay1D.integrable {G : ℝ → ℝ} (hG : HasRapidDecay1D G) :
    Integrable G volume := by
  refine (hG.integrable_pow_mul_abs 0).mono' hG.1.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  simp [Real.norm_eq_abs]

theorem HasRapidDecay1D.integrable_pow_mul {G : ℝ → ℝ} (hG : HasRapidDecay1D G) (m : ℕ) :
    Integrable (fun x : ℝ => x ^ m * G x) volume := by
  refine (hG.integrable_pow_mul_abs m).mono'
    (((continuous_pow m).measurable.mul hG.1).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]

theorem HasRapidDecay1D.integrable_pow_mul_cexp {G : ℝ → ℝ} (hG : HasRapidDecay1D G)
    (m : ℕ) (k : ℝ) :
    Integrable (fun x : ℝ =>
      ((-Complex.I * (x : ℂ)) ^ m * (G x : ℂ)) * Complex.exp (-Complex.I * k * x)) volume := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ =>
      ((-Complex.I * (x : ℂ)) ^ m * (G x : ℂ)) * Complex.exp (-Complex.I * k * x)) volume := by
    have hm1 : Measurable (fun x : ℝ => (-Complex.I * (x : ℂ)) ^ m * (G x : ℂ)) :=
      ((measurable_const.mul Complex.measurable_ofReal).pow_const m).mul
        (Complex.measurable_ofReal.comp hG.1)
    have hm2 : Measurable (fun x : ℝ => Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) :=
      Complex.measurable_exp.comp (measurable_const.mul Complex.measurable_ofReal)
    exact (hm1.mul hm2).aestronglyMeasurable
  refine (hG.integrable_pow_mul_abs m).mono' hmeas (Filter.Eventually.of_forall fun x => ?_)
  have hexp : ‖Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))‖ = 1 := by
    have harg : -Complex.I * (k : ℂ) * (x : ℂ) = ((-k * x : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, hexp, mul_one, norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]

theorem HasRapidDecay1D.const_mul {G : ℝ → ℝ} (hG : HasRapidDecay1D G) (c : ℝ) :
    HasRapidDecay1D (fun x => c * G x) := by
  refine ⟨measurable_const.mul hG.1, fun m => ?_⟩
  obtain ⟨C, hC⟩ := hG.2 m
  refine ⟨|c| * max C 0, fun x => ?_⟩
  rw [abs_mul, ← mul_assoc, mul_comm (|x| ^ m) |c|, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hC x).trans (le_max_left _ _)) (abs_nonneg c)

theorem HasRapidDecay1D.sub {G₁ G₂ : ℝ → ℝ} (h₁ : HasRapidDecay1D G₁) (h₂ : HasRapidDecay1D G₂) :
    HasRapidDecay1D (fun x => G₁ x - G₂ x) := by
  refine ⟨h₁.1.sub h₂.1, fun m => ?_⟩
  obtain ⟨C₁, hC₁⟩ := h₁.2 m
  obtain ⟨C₂, hC₂⟩ := h₂.2 m
  refine ⟨C₁ + C₂, fun x => ?_⟩
  calc |x| ^ m * |G₁ x - G₂ x|
      ≤ |x| ^ m * (|G₁ x| + |G₂ x|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
    _ = |x| ^ m * |G₁ x| + |x| ^ m * |G₂ x| := by ring
    _ ≤ C₁ + C₂ := add_le_add (hC₁ x) (hC₂ x)

theorem HasRapidDecay1D.comp_sub_const {G : ℝ → ℝ} (hG : HasRapidDecay1D G) (a : ℝ) :
    HasRapidDecay1D (fun x => G (x - a)) := by
  refine ⟨hG.1.comp (measurable_id.sub measurable_const), fun m => ?_⟩
  obtain ⟨Cm, hCm⟩ := hG.2 m
  obtain ⟨C₀, hC₀⟩ := hG.2 0
  simp only [pow_zero, one_mul] at hC₀
  refine ⟨(2 : ℝ) ^ m * (max Cm 0 + |a| ^ m * max C₀ 0), fun x => ?_⟩
  have hx : |x| ≤ |x - a| + |a| := by
    simpa [sub_add_cancel] using abs_add_le (x - a) a
  have hpow : |x| ^ m ≤ (2 : ℝ) ^ m * (|x - a| ^ m + |a| ^ m) := by
    calc |x| ^ m ≤ (|x - a| + |a|) ^ m := pow_le_pow_left₀ (abs_nonneg x) hx m
      _ ≤ (2 * max |x - a| |a|) ^ m := by
        refine pow_le_pow_left₀ (by positivity) ?_ m
        have := le_max_left |x - a| |a|
        have := le_max_right |x - a| |a|
        linarith
      _ = (2 : ℝ) ^ m * (max |x - a| |a|) ^ m := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ m * (|x - a| ^ m + |a| ^ m) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total |x - a| |a| with hle | hle
        · rw [max_eq_right hle]
          linarith [pow_nonneg (abs_nonneg (x - a)) m]
        · rw [max_eq_left hle]
          linarith [pow_nonneg (abs_nonneg a) m]
  calc |x| ^ m * |G (x - a)|
      ≤ (2 : ℝ) ^ m * (|x - a| ^ m + |a| ^ m) * |G (x - a)| :=
        mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
    _ = (2 : ℝ) ^ m * (|x - a| ^ m * |G (x - a)| + |a| ^ m * |G (x - a)|) := by ring
    _ ≤ (2 : ℝ) ^ m * (max Cm 0 + |a| ^ m * max C₀ 0) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · exact (hCm (x - a)).trans (le_max_left _ _)
        · exact mul_le_mul_of_nonneg_left ((hC₀ (x - a)).trans (le_max_left _ _)) (by positivity)

theorem HasRapidDecay1D.comp_add_const {G : ℝ → ℝ} (hG : HasRapidDecay1D G) (a : ℝ) :
    HasRapidDecay1D (fun x => G (x + a)) := by
  simpa [sub_neg_eq_add] using hG.comp_sub_const (-a)

private theorem hasDerivAt_fourier_moment {G : ℝ → ℝ} (hG : HasRapidDecay1D G) (m : ℕ) (k : ℝ) :
    HasDerivAt
      (fun s : ℝ => ∫ x : ℝ,
        ((-Complex.I * (x : ℂ)) ^ m * (G x : ℂ)) * Complex.exp (-Complex.I * s * x))
      (∫ x : ℝ,
        ((-Complex.I * (x : ℂ)) ^ (m + 1) * (G x : ℂ)) * Complex.exp (-Complex.I * k * x))
      k := by
  let F : ℝ → ℝ → ℂ := fun s x =>
    ((-Complex.I * (x : ℂ)) ^ m * (G x : ℂ)) * Complex.exp (-Complex.I * s * x)
  let F' : ℝ → ℝ → ℂ := fun s x =>
    ((-Complex.I * (x : ℂ)) ^ (m + 1) * (G x : ℂ)) * Complex.exp (-Complex.I * s * x)
  have hF_meas : ∀ s : ℝ, AEStronglyMeasurable (F s) volume := fun s =>
    (hG.integrable_pow_mul_cexp m s).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' k) volume :=
    (hG.integrable_pow_mul_cexp (m + 1) k).aestronglyMeasurable
  have h_diff : ∀ᵐ x ∂volume, ∀ s ∈ (univ : Set ℝ), HasDerivAt (fun u => F u x) (F' s x) s := by
    refine Filter.Eventually.of_forall fun x s _ => ?_
    have hlin : HasDerivAt (fun u : ℝ => -Complex.I * (u : ℂ) * (x : ℂ))
        (-Complex.I * (x : ℂ)) s := by
      have h1 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
      refine ((h1.const_mul (-Complex.I)).mul_const (x : ℂ)).congr_deriv ?_
      ring
    have hexp := (Complex.hasDerivAt_exp (-Complex.I * (s : ℂ) * (x : ℂ))).comp (𝕜 := ℝ) s hlin
    refine (hexp.const_mul ((-Complex.I * (x : ℂ)) ^ m * (G x : ℂ))).congr_deriv ?_
    dsimp only [F']
    rw [pow_succ]
    ring
  have h_bound : ∀ᵐ x ∂volume, ∀ s ∈ (univ : Set ℝ), ‖F' s x‖ ≤ |x| ^ (m + 1) * |G x| := by
    refine Filter.Eventually.of_forall fun x s _ => ?_
    change ‖((-Complex.I * (x : ℂ)) ^ (m + 1) * (G x : ℂ)) *
      Complex.exp (-Complex.I * (s : ℂ) * (x : ℂ))‖ ≤ |x| ^ (m + 1) * |G x|
    have hexp : ‖Complex.exp (-Complex.I * (s : ℂ) * (x : ℂ))‖ = 1 := by
      have harg : -Complex.I * (s : ℂ) * (x : ℂ) = ((-s * x : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hexp, mul_one, norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le univ_mem
    (Filter.Eventually.of_forall hF_meas) (hG.integrable_pow_mul_cexp m k)
    hF'_meas h_bound (hG.integrable_pow_mul_abs (m + 1)) h_diff).2

private theorem iteratedDeriv_kernelFourier1D_eq {G : ℝ → ℝ} (hG : HasRapidDecay1D G) (n : ℕ) :
    iteratedDeriv n (kernelFourier1D G) = fun k : ℝ =>
      ∫ x : ℝ, ((-Complex.I * (x : ℂ)) ^ n * (G x : ℂ)) * Complex.exp (-Complex.I * k * x) := by
  induction n with
  | zero =>
    ext k
    simp [kernelFourier1D]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    ext k
    exact (hasDerivAt_fourier_moment hG n k).deriv

/-- Super-polynomial spatial decay guarantees smoothness in wavenumber space:
$\widehat{G} \in C^\infty(\mathbb{R}, \mathbb{C})$ (Section 3.1). -/
theorem contDiff_kernelFourier1D {G : ℝ → ℝ} (hG : HasRapidDecay1D G) :
    ContDiff ℝ (⊤ : ℕ∞) (kernelFourier1D G) := by
  refine contDiff_of_differentiable_iteratedDeriv (𝕜 := ℝ) (n := (⊤ : ℕ∞)) fun m _ => ?_
  rw [iteratedDeriv_kernelFourier1D_eq hG m]
  intro k
  exact (hasDerivAt_fourier_moment hG m k).differentiableAt

/-- **Moments-derivatives relation** (Section 3.1, eq. (10)):
for any rapidly decaying kernel $G$ and $n \in \mathbb{N}$,
$$\widehat{G}^{(n)}(0) = (-i)^n \int_{-\infty}^{\infty} x^n\,G(x)\,\mathrm{d}x.$$
Note: eq. (10) in `ex_article.tex` omits the $(-i)^n$ phase factor. -/
theorem iteratedDeriv_kernelFourier1D_zero {G : ℝ → ℝ} (hG : HasRapidDecay1D G) (n : ℕ) :
    iteratedDeriv n (kernelFourier1D G) 0 =
      (-Complex.I) ^ n * ((∫ x : ℝ, x ^ n * G x : ℝ) : ℂ) := by
  rw [iteratedDeriv_kernelFourier1D_eq hG n]
  dsimp only
  have h1 : (fun x : ℝ => ((-Complex.I * (x : ℂ)) ^ n * (G x : ℂ)) *
      Complex.exp (-Complex.I * (0 : ℝ) * x)) =
      fun x : ℝ => (-Complex.I) ^ n * ((x ^ n * G x : ℝ) : ℂ) := by
    ext x
    rw [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      mul_pow, mul_assoc, Complex.ofReal_mul, Complex.ofReal_pow]
  rw [h1, integral_const_mul]
  congr 1
  exact integral_ofReal

/-- All odd moments of an even kernel vanish: $\int_{-\infty}^\infty x^n G(x)\,\mathrm{d}x = 0$
whenever $G(-x) = G(x)$ and $n$ is odd (Section 3.1). -/
theorem integral_odd_pow_mul_eq_zero_of_even {G : ℝ → ℝ} (heven : ∀ x, G (-x) = G x)
    {n : ℕ} (hn : Odd n) :
    ∫ x : ℝ, x ^ n * G x = 0 := by
  have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ) (volume : Measure ℝ) volume :=
    Measure.measurePreserving_neg volume
  have hneg : ∫ x : ℝ, (-x) ^ n * G (-x) = ∫ x : ℝ, x ^ n * G x :=
    hmp.integral_comp' (fun x : ℝ => x ^ n * G x)
  have hodd : (fun x : ℝ => (-x) ^ n * G (-x)) = fun x : ℝ => -(x ^ n * G x) := by
    ext x
    rw [hn.neg_pow, heven x, neg_mul]
  rw [hodd, integral_neg] at hneg
  linarith

/-- All odd-order derivatives of $\widehat{G}$ at $k = 0$ vanish for an even rapidly-decaying
kernel (Section 3.1). -/
theorem iteratedDeriv_odd_kernelFourier1D_zero_of_even {G : ℝ → ℝ} (hG : HasRapidDecay1D G)
    (heven : ∀ x, G (-x) = G x) {n : ℕ} (hn : Odd n) :
    iteratedDeriv n (kernelFourier1D G) 0 = 0 := by
  rw [iteratedDeriv_kernelFourier1D_zero hG n, integral_odd_pow_mul_eq_zero_of_even heven hn]
  simp

end RapidDecayAndMoments

/-! ### $p$-th Order Kernels and Taylor Remainder Factorization (Section 3.1, eqs. 11–13) -/

section PthOrderAndTaylor

/-- A normalized, even, rapidly-decaying 1D filtering kernel $G$ is of **$p$-th order**
(Section 3.1, eq. (11)) if its moments of orders $1, \dots, p$
vanish and its $(p+1)$-st moment is nonzero. -/
structure IsPthOrderKernel (G : ℝ → ℝ) (p : ℕ) : Prop where
  rapidDecay : HasRapidDecay1D G
  even : ∀ x, G (-x) = G x
  integral_eq_one : ∫ x, G x = 1
  vanishing_moments : ∀ n, 1 ≤ n → n ≤ p → ∫ x, x ^ n * G x = 0
  next_moment_ne_zero : ∫ x, x ^ (p + 1) * G x ≠ 0

/-- Every even $p$-th order kernel has odd order $p$ (Section 3.1). -/
theorem IsPthOrderKernel.odd_order {G : ℝ → ℝ} {p : ℕ} (hG : IsPthOrderKernel G p) : Odd p := by
  by_contra hnot
  have heven : Even p := Nat.not_odd_iff_even.mp hnot
  exact hG.next_moment_ne_zero (integral_odd_pow_mul_eq_zero_of_even hG.even heven.add_one)

/-- Every even $p$-th order kernel has order $p \ge 1$ (Section 3.1). -/
theorem IsPthOrderKernel.one_le_order {G : ℝ → ℝ} {p : ℕ} (hG : IsPthOrderKernel G p) : 1 ≤ p :=
  hG.odd_order.pos

/-- The derivatives $\widehat{G}^{(n)}(0)$ vanish for all $1 \le n \le p$. -/
theorem IsPthOrderKernel.iteratedDeriv_zero_eq_zero {G : ℝ → ℝ} {p : ℕ}
    (hG : IsPthOrderKernel G p) {n : ℕ} (hn1 : 1 ≤ n) (hnp : n ≤ p) :
    iteratedDeriv n (kernelFourier1D G) 0 = 0 := by
  rw [iteratedDeriv_kernelFourier1D_zero hG.rapidDecay n, hG.vanishing_moments n hn1 hnp]
  simp

/-- The $(p+1)$-st derivative $\widehat{G}^{(p+1)}(0)$ has nonzero real part. -/
theorem IsPthOrderKernel.iteratedDeriv_succ_zero_re_ne_zero {G : ℝ → ℝ} {p : ℕ}
    (hG : IsPthOrderKernel G p) :
    (iteratedDeriv (p + 1) (kernelFourier1D G) 0).re ≠ 0 := by
  obtain ⟨m, hm⟩ := hG.odd_order
  have hp1 : p + 1 = 2 * (m + 1) := by omega
  have hnegI2 : (-Complex.I) ^ 2 = ((-1 : ℝ) : ℂ) := by
    calc (-Complex.I) ^ 2 = Complex.I ^ 2 := by ring
      _ = -1 := Complex.I_sq
      _ = ((-1 : ℝ) : ℂ) := by norm_num
  have hpow : (-Complex.I) ^ (p + 1) = (((-1 : ℝ) ^ (m + 1) : ℝ) : ℂ) := by
    rw [hp1, pow_mul, hnegI2, ← Complex.ofReal_pow]
  rw [iteratedDeriv_kernelFourier1D_zero hG.rapidDecay (p + 1), hpow,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hG.next_moment_ne_zero

/-- Explicit Taylor remainder factor $\phi(k)$ in
$\widehat{G}(k) = 1 + k^{p+1}\phi(k)$ (Section 3.1, eq. (12)),
defined via the integral form of the Taylor remainder:
$$\phi(k) = \frac{1}{p!} \int_0^1 (1 - t)^p \mathrm{Re}\!\left(\widehat{G}^{(p+1)}(tk)\right)
\,\mathrm{d}t.$$ -/
@[nolint defsWithUnderscore, expose]
noncomputable def kernelRemainderPhi (G : ℝ → ℝ) (p : ℕ) (k : ℝ) : ℝ :=
  (1 / (Nat.factorial p : ℝ)) *
    ∫ t in (0 : ℝ)..1, (1 - t) ^ p * (iteratedDeriv (p + 1) (kernelFourier1D G) (t * k)).re

theorem kernelRemainderPhi_def (G : ℝ → ℝ) (p : ℕ) (k : ℝ) :
    kernelRemainderPhi G p k = (1 / (Nat.factorial p : ℝ)) *
      ∫ t in (0 : ℝ)..1, (1 - t) ^ p * (iteratedDeriv (p + 1) (kernelFourier1D G) (t * k)).re :=
  rfl

private theorem contDiff_iteratedDeriv_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv k f) := by
  refine contDiff_of_differentiable_iteratedDeriv (𝕜 := ℝ) (n := (⊤ : ℕ∞)) fun m _ => ?_
  have hmk : iteratedDeriv m (iteratedDeriv k f) = iteratedDeriv (m + k) f := by
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
      ← iteratedDeriv_eq_iterate]
  rw [hmk]
  exact hf.differentiable_iteratedDeriv (m + k) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _))

private theorem hasDerivAt_integral_phi_aux {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (p m : ℕ)
    (k : ℝ) :
    HasDerivAt
      (fun s : ℝ => ∫ t in (0 : ℝ)..1, (1 - t) ^ p * t ^ m * iteratedDeriv m g (t * s))
      (∫ t in (0 : ℝ)..1, (1 - t) ^ p * t ^ (m + 1) * iteratedDeriv (m + 1) g (t * k))
      k := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hrewrite : ∀ s : ℝ,
      (∫ t in (0 : ℝ)..1, (1 - t) ^ p * t ^ m * iteratedDeriv m g (t * s)) =
      ∫ t : ℝ, (1 - t) ^ p * t ^ m * iteratedDeriv m g (t * s) ∂μ := fun s =>
    intervalIntegral.integral_of_le zero_le_one
  have hrewrite1 :
      (∫ t in (0 : ℝ)..1, (1 - t) ^ p * t ^ (m + 1) * iteratedDeriv (m + 1) g (t * k)) =
      ∫ t : ℝ, (1 - t) ^ p * t ^ (m + 1) * iteratedDeriv (m + 1) g (t * k) ∂μ :=
    intervalIntegral.integral_of_le zero_le_one
  rw [funext hrewrite, hrewrite1]
  have hm_cont : Continuous (iteratedDeriv m g) :=
    hg.continuous_iteratedDeriv m (WithTop.coe_le_coe.mpr le_top)
  have hm_diff : Differentiable ℝ (iteratedDeriv m g) :=
    hg.differentiable_iteratedDeriv m (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _))
  have hm1_cont : Continuous (iteratedDeriv (m + 1) g) :=
    hg.continuous_iteratedDeriv (m + 1) (WithTop.coe_le_coe.mpr le_top)
  let F : ℝ → ℝ → ℝ := fun s t => (1 - t) ^ p * t ^ m * iteratedDeriv m g (t * s)
  let F' : ℝ → ℝ → ℝ := fun s t => (1 - t) ^ p * t ^ (m + 1) * iteratedDeriv (m + 1) g (t * s)
  have hcontF : ∀ s : ℝ, Continuous (F s) := fun s =>
    (((continuous_const.sub continuous_id).pow p).mul (continuous_pow m)).mul
      (hm_cont.comp (continuous_id.mul continuous_const))
  have hcontF' : Continuous (Function.uncurry F') :=
    ((((continuous_const.sub continuous_snd).pow p).mul (continuous_snd.pow (m + 1))).mul
      (hm1_cont.comp (continuous_snd.mul continuous_fst)))
  let K : Set (ℝ × ℝ) := Icc (k - 1) (k + 1) ×ˢ Icc (0 : ℝ) 1
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK_compact.exists_bound_of_continuousOn hcontF'.continuousOn
  have h_nhds : Icc (k - 1) (k + 1) ∈ 𝓝 k := Icc_mem_nhds (by linarith) (by linarith)
  have hF_int : Integrable (F k) μ :=
    (hcontF k).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h_bound : ∀ᵐ t ∂μ, ∀ s ∈ Icc (k - 1) (k + 1), ‖F' s t‖ ≤ C := by
    refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht s hs => ?_
    exact hC (s, t) ⟨hs, Ioc_subset_Icc_self ht⟩
  have h_diff : ∀ᵐ t ∂μ, ∀ s ∈ Icc (k - 1) (k + 1), HasDerivAt (fun u => F u t) (F' s t) s := by
    refine Filter.Eventually.of_forall fun t s _ => ?_
    have hmul : HasDerivAt (fun u : ℝ => t * u) t s := by
      simpa using (hasDerivAt_id s).const_mul t
    have hdg : HasDerivAt (iteratedDeriv m g) (iteratedDeriv (m + 1) g (t * s)) (t * s) := by
      rw [iteratedDeriv_succ]
      exact (hm_diff (t * s)).hasDerivAt
    refine ((hdg.comp s hmul).const_mul ((1 - t) ^ p * t ^ m)).congr_deriv ?_
    dsimp only [F']
    rw [pow_succ]
    ring
  have hF'k_meas : AEStronglyMeasurable (F' k) μ :=
    (hcontF'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le h_nhds
    (Filter.Eventually.of_forall fun s => (hcontF s).aestronglyMeasurable)
    hF_int hF'k_meas
    h_bound (integrableOn_const (hs := measure_Ioc_lt_top.ne)) h_diff).2

/-- Smoothness of the Taylor remainder factor $\phi \in C^\infty(\mathbb{R}, \mathbb{R})$
(Section 3.1, eq. (12)). -/
theorem contDiff_kernelRemainderPhi {G : ℝ → ℝ} (hG : HasRapidDecay1D G) (p : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (kernelRemainderPhi G p) := by
  let g : ℝ → ℝ := fun y => (iteratedDeriv (p + 1) (kernelFourier1D G) y).re
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    (Complex.reCLM.contDiff.of_le le_top).comp
      (contDiff_iteratedDeriv_top (contDiff_kernelFourier1D hG) (p + 1))
  let I : ℕ → ℝ → ℝ := fun m k =>
    ∫ t in (0 : ℝ)..1, (1 - t) ^ p * t ^ m * iteratedDeriv m g (t * k)
  have hiter : ∀ m : ℕ, iteratedDeriv m (I 0) = I m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [iteratedDeriv_succ, ih]
      ext k
      exact (hasDerivAt_integral_phi_aux hg p m k).deriv
  have hI0 : ContDiff ℝ (⊤ : ℕ∞) (I 0) := by
    refine contDiff_of_differentiable_iteratedDeriv (𝕜 := ℝ) (n := (⊤ : ℕ∞)) fun m _ => ?_
    rw [hiter m]
    intro k
    exact (hasDerivAt_integral_phi_aux hg p m k).differentiableAt
  have hphi_eq : kernelRemainderPhi G p = fun k => (1 / (Nat.factorial p : ℝ)) * I 0 k := by
    ext k
    simp [kernelRemainderPhi, I, g]
  rw [hphi_eq]
  exact contDiff_const.mul hI0

private theorem iteratedDeriv_re_kernelFourier1D {G : ℝ → ℝ} (hG : HasRapidDecay1D G)
    (n : ℕ) (k : ℝ) :
    iteratedDeriv n (fun y : ℝ => (kernelFourier1D G y).re) k =
      (iteratedDeriv n (kernelFourier1D G) k).re := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have hfun : iteratedDeriv n (fun y : ℝ => (kernelFourier1D G y).re) =
        fun y => (iteratedDeriv n (kernelFourier1D G) y).re := funext ih
    rw [iteratedDeriv_succ, hfun, iteratedDeriv_succ]
    have hdiff : DifferentiableAt ℝ (iteratedDeriv n (kernelFourier1D G)) k :=
      ((contDiff_kernelFourier1D hG).differentiable_iteratedDeriv n
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _))) k
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt k hdiff.hasDerivAt).deriv

/-- **Taylor remainder factorization** for the real part of $\widehat{G}(k)$
(Section 3.1, eq. (12)):
$$\mathrm{Re}\widehat{G}(k) = 1 + k^{p+1}\phi(k).$$ -/
theorem kernelFourier1D_re_eq_one_add_pow_mul_phi {G : ℝ → ℝ} {p : ℕ}
    (hG : IsPthOrderKernel G p) (k : ℝ) :
    (kernelFourier1D G k).re = 1 + k ^ (p + 1) * kernelRemainderPhi G p k := by
  by_cases hk : k = 0
  · subst hk
    rw [kernelFourier1D_zero, Complex.ofReal_re, hG.integral_eq_one,
      zero_pow (Nat.succ_ne_zero p), zero_mul, add_zero]
  · let f : ℝ → ℝ := fun y => (kernelFourier1D G y).re
    have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
      (Complex.reCLM.contDiff.of_le le_top).comp (contDiff_kernelFourier1D hG.rapidDecay)
    have htaylor := taylor_integral_remainder (f := f) (x₀ := 0) (x := k) (n := p)
      (hf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
    have hu : UniqueDiffOn ℝ (uIcc (0 : ℝ) k) := uniqueDiffOn_uIcc (Ne.symm hk)
    have hpoly : taylorWithinEval f p (uIcc (0 : ℝ) k) 0 k = 1 := by
      rw [taylor_within_apply, Finset.sum_eq_single 0]
      · simp only [Nat.factorial_zero, Nat.cast_one, inv_one, sub_zero, pow_zero, mul_one,
          iteratedDerivWithin_zero, one_smul, f]
        rw [kernelFourier1D_zero, Complex.ofReal_re, hG.integral_eq_one]
      · intro m hm hm0
        rw [Finset.mem_range] at hm
        have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        have hmp : m ≤ p := Nat.lt_succ_iff.mp hm
        have hid : iteratedDerivWithin m f (uIcc (0 : ℝ) k) 0 = iteratedDeriv m f 0 := by
          rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
            iteratedFDerivWithin_eq_iteratedFDeriv hu
              ((hf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt) left_mem_uIcc]
        rw [hid, iteratedDeriv_re_kernelFourier1D hG.rapidDecay m 0,
          hG.iteratedDeriv_zero_eq_zero hm1 hmp, Complex.zero_re, smul_zero]
      · intro h0
        exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ p)) h0
    rw [hpoly] at htaylor
    have hint_eq : (∫ s in (0 : ℝ)..k, ((k - s) ^ p / (Nat.factorial p : ℝ)) •
        iteratedDerivWithin (p + 1) f (uIcc (0 : ℝ) k) s) =
        k ^ (p + 1) * kernelRemainderPhi G p k := by
      have hae : ∀ s ∈ uIoo (0 : ℝ) k,
          ((k - s) ^ p / (Nat.factorial p : ℝ)) •
            iteratedDerivWithin (p + 1) f (uIcc (0 : ℝ) k) s =
          ((k - s) ^ p / (Nat.factorial p : ℝ)) *
            (iteratedDeriv (p + 1) (kernelFourier1D G) s).re := by
        intro s hs
        have hmem : s ∈ uIcc (0 : ℝ) k := Ioo_subset_Icc_self hs
        rw [smul_eq_mul, iteratedDerivWithin_eq_iteratedFDerivWithin,
          iteratedFDerivWithin_eq_iteratedFDeriv hu
            ((hf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt) hmem,
          ← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_re_kernelFourier1D hG.rapidDecay]
      rw [intervalIntegral.integral_congr_uIoo hae]
      have hsub := intervalIntegral.integral_comp_mul_right
        (fun s : ℝ => ((k - s) ^ p / (Nat.factorial p : ℝ)) *
          (iteratedDeriv (p + 1) (kernelFourier1D G) s).re) hk (a := (0 : ℝ)) (b := 1)
      rw [zero_mul, one_mul, smul_eq_mul] at hsub
      have hsub' : (∫ s in (0 : ℝ)..k, ((k - s) ^ p / (Nat.factorial p : ℝ)) *
          (iteratedDeriv (p + 1) (kernelFourier1D G) s).re) =
          k * ∫ t in (0 : ℝ)..1, ((k - t * k) ^ p / (Nat.factorial p : ℝ)) *
            (iteratedDeriv (p + 1) (kernelFourier1D G) (t * k)).re := by
        rw [hsub, ← mul_assoc, mul_inv_cancel₀ hk, one_mul]
      rw [hsub', kernelRemainderPhi]
      have hfactor : ∀ t : ℝ,
          ((k - t * k) ^ p / (Nat.factorial p : ℝ)) *
            (iteratedDeriv (p + 1) (kernelFourier1D G) (t * k)).re =
          (k ^ p / (Nat.factorial p : ℝ)) *
            ((1 - t) ^ p * (iteratedDeriv (p + 1) (kernelFourier1D G) (t * k)).re) := by
        intro t
        have hks : k - t * k = k * (1 - t) := by ring
        rw [hks, mul_pow]
        ring
      simp_rw [hfactor, intervalIntegral.integral_const_mul]
      rw [pow_succ']
      ring
    rw [hint_eq] at htaylor
    exact sub_eq_iff_eq_add'.mp htaylor

/-- **Taylor remainder factorization** for $\widehat{G}(k)$ of an even $p$-th order kernel
(Section 3.1, eq. (12)):
$$\widehat{G}(k) = 1 + k^{p+1}\phi(k).$$ -/
theorem kernelFourier1D_eq_one_add_pow_mul_phi {G : ℝ → ℝ} {p : ℕ}
    (hG : IsPthOrderKernel G p) (k : ℝ) :
    kernelFourier1D G k = ((1 + k ^ (p + 1) * kernelRemainderPhi G p k : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re, kernelFourier1D_re_eq_one_add_pow_mul_phi hG k]
  · rw [Complex.ofReal_im, kernelFourier1D_im_eq_zero_of_even hG.rapidDecay.integrable hG.even k]

/-- Value of the Taylor remainder factor at zero wavenumber:
$\phi(0) = \mathrm{Re}\widehat{G}^{(p+1)}(0) / (p + 1)!$ (Section 3.1, eqs. (12)–(13)). -/
theorem kernelRemainderPhi_zero (G : ℝ → ℝ) (p : ℕ) :
    kernelRemainderPhi G p 0 =
      (iteratedDeriv (p + 1) (kernelFourier1D G) 0).re / (Nat.factorial (p + 1) : ℝ) := by
  simp only [kernelRemainderPhi, mul_zero, intervalIntegral.integral_mul_const]
  have hpow : ∫ t in (0 : ℝ)..1, (1 - t) ^ p = 1 / ((p : ℝ) + 1) := by
    have hcomp := intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ p) (1 : ℝ)
      (a := (0 : ℝ)) (b := 1)
    simp only [sub_zero, sub_self] at hcomp
    rw [hcomp, integral_pow]
    simp [zero_pow (Nat.succ_ne_zero p)]
  rw [hpow, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  have hfac : (Nat.factorial p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  field_simp [hp1, hfac]

/-- Non-vanishing at the origin: $\phi(0) \neq 0$ for every $p$-th order kernel
(Section 3.1, eq. (13)). -/
theorem kernelRemainderPhi_zero_ne_zero {G : ℝ → ℝ} {p : ℕ} (hG : IsPthOrderKernel G p) :
    kernelRemainderPhi G p 0 ≠ 0 := by
  rw [kernelRemainderPhi_zero]
  exact div_ne_zero hG.iteratedDeriv_succ_zero_re_ne_zero
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p + 1)))

/-- Vanishing first derivative at the origin: $\phi'(0) = 0$ for every $p$-th order kernel
(used in Appendix A, eq. (24)). -/
theorem deriv_kernelRemainderPhi_zero {G : ℝ → ℝ} {p : ℕ} (hG : IsPthOrderKernel G p) :
    deriv (kernelRemainderPhi G p) 0 = 0 := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (kernelFourier1D G) := contDiff_kernelFourier1D hG.rapidDecay
  let g : ℝ → ℝ := fun y => (iteratedDeriv (p + 1) (kernelFourier1D G) y).re
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    (Complex.reCLM.contDiff.of_le le_top).comp (contDiff_iteratedDeriv_top hcd (p + 1))
  have hphi_eq : kernelRemainderPhi G p = fun k =>
      (1 / (Nat.factorial p : ℝ)) *
        ∫ t in (0 : ℝ)..1, (1 - t) ^ p * t ^ 0 * iteratedDeriv 0 g (t * k) := by
    ext k
    simp [kernelRemainderPhi, g]
  rw [hphi_eq]
  have hd := (hasDerivAt_integral_phi_aux hg p 0 0).const_mul (1 / (Nat.factorial p : ℝ))
  rw [hd.deriv]
  have hg1 : iteratedDeriv 1 g 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_zero]
    have hdiff : DifferentiableAt ℝ (iteratedDeriv (p + 1) (kernelFourier1D G)) 0 :=
      (hcd.differentiable_iteratedDeriv (p + 1)
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _))) 0
    have hre : deriv g 0 = (iteratedDeriv (p + 2) (kernelFourier1D G) 0).re := by
      rw [iteratedDeriv_succ]
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hdiff.hasDerivAt).deriv
    have hp2 : Odd (p + 2) := by
      obtain ⟨k, hk⟩ := hG.odd_order
      exact ⟨k + 1, by omega⟩
    rw [hre, iteratedDeriv_odd_kernelFourier1D_zero_of_even hG.rapidDecay hG.even hp2,
      Complex.zero_re]
  simp [hg1]

end PthOrderAndTaylor

/-! ### Concrete Filtering Kernels (Sections 3.1 & 3.2, eqs. 8, 14, 15) -/

section ConcreteKernels

/-- One-dimensional top-hat kernel $H_\ell(x) = \ell^{-1}$ for $|x| < \ell/2$ and $0$ otherwise
(Section 3.1, eq. (8)). -/
@[nolint defsWithUnderscore, expose]
noncomputable def topHatKernel (ℓ x : ℝ) : ℝ :=
  if |x| < ℓ / 2 then ℓ⁻¹ else 0

theorem topHatKernel_def (ℓ x : ℝ) :
    topHatKernel ℓ x = if |x| < ℓ / 2 then ℓ⁻¹ else 0 :=
  rfl

theorem topHatKernel_neg (ℓ x : ℝ) : topHatKernel ℓ (-x) = topHatKernel ℓ x := by
  simp [topHatKernel]

/-- Compactly supported top-hat kernels have rapid spatial decay. -/
theorem hasRapidDecay1D_topHatKernel (ℓ : ℝ) : HasRapidDecay1D (topHatKernel ℓ) := by
  refine ⟨Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const)
    measurable_const measurable_const, fun m => ?_⟩
  refine ⟨(|ℓ| / 2) ^ m * |ℓ⁻¹|, fun x => ?_⟩
  dsimp only [topHatKernel]
  split_ifs with hx
  · have hxle : |x| ≤ |ℓ| / 2 := by
      have := le_abs_self ℓ
      linarith
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hxle m) (abs_nonneg _)
  · simp only [abs_zero, mul_zero]
    positivity

private theorem integral_topHatKernel_one_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (_hg : Continuous g) :
    (∫ x : ℝ, (topHatKernel 1 x) • g x) = ∫ x in (-(1 / 2 : ℝ))..(1 / 2), g x := by
  have hset : {x : ℝ | |x| < (1 : ℝ) / 2} = Ioo (-(1 / 2 : ℝ)) (1 / 2) := by
    ext x
    simp [abs_lt]
  have hfn : (fun x : ℝ => (topHatKernel 1 x) • g x) =
      (Ioo (-(1 / 2 : ℝ)) (1 / 2)).indicator g := by
    ext x
    rw [← hset, Set.indicator_apply]
    simp [topHatKernel]
  rw [hfn, integral_indicator measurableSet_Ioo,
    ← integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)]

/-- The unit top-hat kernel $H_1$ is a 1st-order filtering kernel ($p = 1$, Section 3.1). -/
theorem isPthOrderKernel_topHatKernel_one : IsPthOrderKernel (topHatKernel 1) 1 where
  rapidDecay := hasRapidDecay1D_topHatKernel 1
  even := topHatKernel_neg 1
  integral_eq_one := by
    have h := integral_topHatKernel_one_mul (g := fun _ : ℝ => (1 : ℝ)) continuous_const
    simp only [smul_eq_mul, mul_one, intervalIntegral.integral_const] at h
    linarith
  vanishing_moments := by
    intro n hn1 hn2
    have hn : n = 1 := by omega
    subst hn
    exact integral_odd_pow_mul_eq_zero_of_even (topHatKernel_neg 1) odd_one
  next_moment_ne_zero := by
    have h := integral_topHatKernel_one_mul (g := fun x : ℝ => x ^ 2) (continuous_pow 2)
    have hcomm : (∫ x : ℝ, x ^ 2 * topHatKernel 1 x) =
        ∫ x : ℝ, (topHatKernel 1 x) • x ^ 2 := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [smul_eq_mul, mul_comm]
    rw [hcomm, h, integral_pow]
    norm_num

/-- Fourier transform of the unit top-hat kernel: $\widehat{H}_1(k) = \frac{\sin(k/2)}{k/2}$
for $k \neq 0$. -/
theorem kernelFourier1D_topHatKernel_one {k : ℝ} (hk : k ≠ 0) :
    kernelFourier1D (topHatKernel 1) k = ((Real.sin (k / 2) / (k / 2) : ℝ) : ℂ) := by
  let c : ℂ := -Complex.I * (k : ℂ)
  have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hk)
  have hcont : Continuous (fun x : ℝ => Complex.exp (c * (x : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have h := integral_topHatKernel_one_mul hcont
  have hcomm : kernelFourier1D (topHatKernel 1) k =
      ∫ x : ℝ, (topHatKernel 1 x) • Complex.exp (c * (x : ℂ)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [c]
    rw [Complex.real_smul]
  rw [hcomm, h]
  have hderiv : ∀ x ∈ uIcc (-(1 / 2 : ℝ)) (1 / 2),
      HasDerivAt (fun u : ℝ => Complex.exp (c * (u : ℂ)) / c)
        (Complex.exp (c * (x : ℂ))) x := by
    intro x _
    have h1 : HasDerivAt (fun u : ℝ => c * (u : ℂ)) c x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
    refine (((Complex.hasDerivAt_exp (c * (x : ℂ))).comp (𝕜 := ℝ) x h1).div_const c).congr_deriv ?_
    field_simp [hc]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hsin' : ((Real.sin (k / 2) : ℝ) : ℂ) =
      (Complex.exp (((k : ℂ) / 2) * Complex.I) -
        Complex.exp (-((k : ℂ) / 2) * Complex.I)) / (2 * Complex.I) := by
    rw [Complex.ofReal_sin, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.sin]
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    rw [eq_div_iff h2I]
    calc (Complex.exp (-((k : ℂ) / 2) * Complex.I) - Complex.exp (((k : ℂ) / 2) * Complex.I)) *
            Complex.I / 2 * (2 * Complex.I)
        = (Complex.exp (-((k : ℂ) / 2) * Complex.I) - Complex.exp (((k : ℂ) / 2) * Complex.I)) *
            Complex.I ^ 2 := by ring
      _ = Complex.exp (((k : ℂ) / 2) * Complex.I) - Complex.exp (-((k : ℂ) / 2) * Complex.I) := by
            rw [Complex.I_sq]
            ring
  rw [Complex.ofReal_div (Real.sin (k / 2)) (k / 2), hsin']
  push_cast
  have harg1 : c * (1 / 2 : ℂ) = -((k : ℂ) / 2) * Complex.I := by
    dsimp only [c]
    ring
  have harg2 : c * (-(1 / 2 : ℂ)) = ((k : ℂ) / 2) * Complex.I := by
    dsimp only [c]
    ring
  rw [harg1, harg2]
  dsimp only [c]
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  field_simp [hkC, Complex.I_ne_zero]
  ring

/-- One-dimensional Gaussian filtering kernel
$G_\ell(x) = \sqrt{\frac{6}{\pi \ell^2}} e^{-6 x^2 / \ell^2}$ (Section 3.2, eq. (14)). -/
@[nolint defsWithUnderscore, expose]
noncomputable def gaussianKernel1D (ℓ x : ℝ) : ℝ :=
  Real.sqrt (6 / (Real.pi * ℓ ^ 2)) * Real.exp (-6 * x ^ 2 / ℓ ^ 2)

/-- $n$-dimensional Gaussian filtering kernel
$G_\ell(\mathbf{r}) = \left(\frac{6}{\pi \ell^2}\right)^{n/2} e^{-6 |\mathbf{r}|^2 / \ell^2}$
(Section 3.2, eq. (14)). -/
@[nolint defsWithUnderscore, expose]
noncomputable def gaussianKernelND {n : ℕ} (ℓ : ℝ) (r : Fin n → ℝ) : ℝ :=
  (6 / (Real.pi * ℓ ^ 2)) ^ ((n : ℝ) / 2) * Real.exp (-6 * euclideanNorm r ^ 2 / ℓ ^ 2)

theorem gaussianKernel1D_def (ℓ x : ℝ) :
    gaussianKernel1D ℓ x = Real.sqrt (6 / (Real.pi * ℓ ^ 2)) * Real.exp (-6 * x ^ 2 / ℓ ^ 2) :=
  rfl

theorem gaussianKernelND_def {n : ℕ} (ℓ : ℝ) (r : Fin n → ℝ) :
    gaussianKernelND ℓ r =
      (6 / (Real.pi * ℓ ^ 2)) ^ ((n : ℝ) / 2) * Real.exp (-6 * euclideanNorm r ^ 2 / ℓ ^ 2) :=
  rfl

theorem gaussianKernel1D_neg (ℓ x : ℝ) :
    gaussianKernel1D ℓ (-x) = gaussianKernel1D ℓ x := by
  simp [gaussianKernel1D]

/-- The 1D Gaussian kernel has rapid spatial decay for every scale $\ell$. -/
theorem hasRapidDecay1D_gaussianKernel1D (ℓ : ℝ) : HasRapidDecay1D (gaussianKernel1D ℓ) := by
  refine ⟨measurable_const.mul (Real.measurable_exp.comp
    ((measurable_const.mul (measurable_id.pow_const 2)).div_const _)), fun m => ?_⟩
  by_cases hℓ : ℓ = 0
  · refine ⟨0, fun x => ?_⟩
    simp [gaussianKernel1D, hℓ]
  · let b : ℝ := 6 / ℓ ^ 2
    have hb : 0 < b := by positivity
    let A : ℝ := Real.sqrt (6 / (Real.pi * ℓ ^ 2))
    refine ⟨|A| * (1 + (Nat.factorial m : ℝ) / b ^ m), fun x => ?_⟩
    have hG : |gaussianKernel1D ℓ x| = |A| * Real.exp (-b * x ^ 2) := by
      simp only [gaussianKernel1D, A, b, abs_mul, abs_of_pos (Real.exp_pos _)]
      ring_nf
    rw [hG, ← mul_assoc, mul_comm (|x| ^ m) |A|, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg A)
    have hexp_bound : (b * x ^ 2) ^ m / (Nat.factorial m : ℝ) ≤ Real.exp (b * x ^ 2) :=
      (Finset.single_le_sum (fun i _ => by positivity) (Finset.self_mem_range_succ m)).trans
        (Real.sum_le_exp_of_nonneg (by positivity) (m + 1))
    have hpow2m : |x| ^ (2 * m) ≤ ((Nat.factorial m : ℝ) / b ^ m) * Real.exp (b * x ^ 2) := by
      have h1 : |x| ^ (2 * m) = (b * x ^ 2) ^ m / b ^ m := by
        rw [mul_pow, ← sq_abs, ← pow_mul, mul_comm 2 m]
        field_simp [hb.ne']
      rw [h1, div_le_iff₀ (pow_pos hb m)]
      have h2 : (b * x ^ 2) ^ m ≤ Real.exp (b * x ^ 2) * (Nat.factorial m : ℝ) :=
        (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp hexp_bound
      calc (b * x ^ 2) ^ m ≤ Real.exp (b * x ^ 2) * (Nat.factorial m : ℝ) := h2
        _ = (Nat.factorial m : ℝ) / b ^ m * Real.exp (b * x ^ 2) * b ^ m := by
          field_simp [hb.ne']
    have hxm : |x| ^ m ≤ 1 + |x| ^ (2 * m) := by
      rcases le_total |x| 1 with hx1 | hx1
      · linarith [pow_le_one₀ (abs_nonneg x) hx1 (n := m), pow_nonneg (abs_nonneg x) (2 * m)]
      · have hle : |x| ^ m ≤ |x| ^ (2 * m) := pow_le_pow_right₀ hx1 (by omega)
        linarith
    have hzero : b * x ^ 2 + -b * x ^ 2 = 0 := by ring
    calc |x| ^ m * Real.exp (-b * x ^ 2)
        ≤ (1 + |x| ^ (2 * m)) * Real.exp (-b * x ^ 2) :=
          mul_le_mul_of_nonneg_right hxm (Real.exp_pos _).le
      _ = Real.exp (-b * x ^ 2) + |x| ^ (2 * m) * Real.exp (-b * x ^ 2) := by ring
      _ ≤ 1 + ((Nat.factorial m : ℝ) / b ^ m) * Real.exp (b * x ^ 2) * Real.exp (-b * x ^ 2) := by
          refine add_le_add (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])) ?_
          exact mul_le_mul_of_nonneg_right hpow2m (Real.exp_pos _).le
      _ = 1 + (Nat.factorial m : ℝ) / b ^ m := by
          rw [mul_assoc, ← Real.exp_add, hzero, Real.exp_zero, mul_one]

/-- Normalization of the 1D Gaussian kernel: $\int_{-\infty}^\infty G_\ell(x)\,\mathrm{d}x = 1$
for $\ell > 0$. -/
theorem integral_gaussianKernel1D {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫ x : ℝ, gaussianKernel1D ℓ x = 1 := by
  simp only [gaussianKernel1D, integral_const_mul]
  have hrewrite : (fun x : ℝ => Real.exp (-6 * x ^ 2 / ℓ ^ 2)) =
      fun x : ℝ => Real.exp (-(6 / ℓ ^ 2) * x ^ 2) := by
    ext x
    ring_nf
  rw [hrewrite, integral_gaussian (6 / ℓ ^ 2), ← Real.sqrt_mul (by positivity)]
  have h1 : (6 / (Real.pi * ℓ ^ 2)) * (Real.pi / (6 / ℓ ^ 2)) = 1 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi, hℓ.ne']
  rw [h1, Real.sqrt_one]

private theorem gaussianKernelND_eq_prod {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (r : Fin n → ℝ) :
    gaussianKernelND ℓ r = ∏ i : Fin n, gaussianKernel1D ℓ (r i) := by
  simp only [gaussianKernelND, gaussianKernel1D, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  have hnorm : euclideanNorm r ^ 2 = ∑ i : Fin n, r i ^ 2 := by
    change ‖(WithLp.toLp 2 r : EuclideanSpace ℝ (Fin n))‖ ^ 2 = ∑ i : Fin n, r i ^ 2
    simp [EuclideanSpace.norm_sq_eq, sq_abs]
  have hbase : 0 ≤ 6 / (Real.pi * ℓ ^ 2) := by positivity
  have hcoeff : (6 / (Real.pi * ℓ ^ 2)) ^ ((n : ℝ) / 2) =
      Real.sqrt (6 / (Real.pi * ℓ ^ 2)) ^ n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((6 / (Real.pi * ℓ ^ 2)) ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul hbase]
    congr 1
    ring
  rw [hcoeff, hnorm]
  congr 1
  have hexp_arg : -6 * (∑ i : Fin n, r i ^ 2) / ℓ ^ 2 =
      ∑ i : Fin n, (-6 * r i ^ 2 / ℓ ^ 2) := by
    rw [mul_div_right_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hexp_arg, Real.exp_sum]

/-- Normalization of the $n$-dimensional Gaussian kernel:
$\int_{\mathbb{R}^n} G_\ell(\mathbf{r})\,\mathrm{d}^n\mathbf{r} = 1$ for $\ell > 0$
(Section 3.2, eq. (14)). -/
theorem integral_gaussianKernelND {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫ r : Fin n → ℝ, gaussianKernelND ℓ r = 1 := by
  simp_rw [gaussianKernelND_eq_prod hℓ]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_pow]
  simp [integral_gaussianKernel1D hℓ]

/-- The $n$-dimensional Gaussian kernel `gaussianKernelND ℓ` is a normalized even kernel
(`IsNormalizedEvenKernel`) for every $\ell > 0$ (Section 3.2, eq. (14)). -/
theorem isNormalizedEvenKernel_gaussianKernelND {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) :
    IsNormalizedEvenKernel (gaussianKernelND (n := n) ℓ) where
  integrable := by
    rw [show (gaussianKernelND (n := n) ℓ) = fun r : Fin n → ℝ =>
        ∏ i : Fin n, gaussianKernel1D ℓ (r i) from funext (gaussianKernelND_eq_prod hℓ)]
    exact Integrable.fintype_prod (fun _ => (hasRapidDecay1D_gaussianKernel1D ℓ).integrable)
  even r := by
    have hnorm_neg : euclideanNorm (-r) = euclideanNorm r :=
      norm_neg (WithLp.toLp 2 r : EuclideanSpace ℝ (Fin n))
    rw [gaussianKernelND_def, gaussianKernelND_def, hnorm_neg]
  integral_eq_one := integral_gaussianKernelND hℓ
  first_moment_zero := by
    have heven : ∀ r : Fin n → ℝ, gaussianKernelND ℓ (-r) = gaussianKernelND ℓ r := fun r => by
      have hnorm_neg : euclideanNorm (-r) = euclideanNorm r :=
        norm_neg (WithLp.toLp 2 r : EuclideanSpace ℝ (Fin n))
      rw [gaussianKernelND_def, gaussianKernelND_def, hnorm_neg]
    have hneg : (∫ r : Fin n → ℝ, gaussianKernelND ℓ r • r) =
        -∫ r : Fin n → ℝ, gaussianKernelND ℓ r • r := by
      conv_lhs => rw [← integral_neg_eq_self (fun r : Fin n → ℝ => gaussianKernelND ℓ r • r)]
      simp_rw [heven, smul_neg, integral_neg]
    have h2 : (2 : ℝ) • (∫ r : Fin n → ℝ, gaussianKernelND ℓ r • r) = 0 := by
      rw [two_smul]; conv_lhs => rhs; rw [hneg]
      exact add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Fourier transform of the 1D Gaussian kernel:
$\widehat{G}_\ell(k) = e^{-k^2 \ell^2 / 24}$ for $\ell > 0$. -/
theorem kernelFourier1D_gaussianKernel1D {ℓ : ℝ} (hℓ : 0 < ℓ) (k : ℝ) :
    kernelFourier1D (gaussianKernel1D ℓ) k = ((Real.exp (-k ^ 2 * ℓ ^ 2 / 24) : ℝ) : ℂ) := by
  let b : ℂ := ((6 / ℓ ^ 2 : ℝ) : ℂ)
  have hb : 0 < b.re := by
    dsimp only [b]
    rw [Complex.ofReal_re]
    positivity
  have hfg := fourierIntegral_gaussian hb ((-k : ℝ) : ℂ)
  have hlhs : kernelFourier1D (gaussianKernel1D ℓ) k =
      ((Real.sqrt (6 / (Real.pi * ℓ ^ 2)) : ℝ) : ℂ) *
        ∫ x : ℝ, Complex.exp (Complex.I * ((-k : ℝ) : ℂ) * x) * Complex.exp (-b * x ^ 2) := by
    simp only [kernelFourier1D, gaussianKernel1D, Complex.ofReal_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [mul_assoc]
    congr 1
    rw [mul_comm]
    congr 1
    · congr 1
      push_cast
      ring
    · rw [Complex.ofReal_exp]
      congr 1
      dsimp only [b]
      push_cast
      ring_nf
  rw [hlhs, hfg]
  have hsqrt : (Real.pi / b) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / (6 / ℓ ^ 2)) : ℝ) : ℂ) := by
    have hnonneg : 0 ≤ Real.pi / (6 / ℓ ^ 2) := by positivity
    have hcast : (Real.pi : ℂ) / b = ((Real.pi / (6 / ℓ ^ 2) : ℝ) : ℂ) := by
      dsimp only [b]
      push_cast
      rfl
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hcast, hhalf, ← Complex.ofReal_cpow hnonneg, Real.sqrt_eq_rpow]
  have hexp : Complex.exp (-(((-k : ℝ) : ℂ)) ^ 2 / (4 * b)) =
      ((Real.exp (-k ^ 2 * ℓ ^ 2 / 24) : ℝ) : ℂ) := by
    have harg : -(((-k : ℝ) : ℂ)) ^ 2 / (4 * b) = ((-k ^ 2 * ℓ ^ 2 / 24 : ℝ) : ℂ) := by
      dsimp only [b]
      push_cast
      field_simp [hℓ.ne']
      ring
    rw [harg, Complex.ofReal_exp]
  rw [hsqrt, hexp, ← mul_assoc, ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
  have h1 : (6 / (Real.pi * ℓ ^ 2)) * (Real.pi / (6 / ℓ ^ 2)) = 1 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi, hℓ.ne']
  rw [h1, Real.sqrt_one, Complex.ofReal_one, one_mul]

private theorem iteratedDeriv2_gaussian_fourier (a : ℝ) :
    iteratedDeriv 2 (fun k : ℝ => ((Real.exp (-a * k ^ 2) : ℝ) : ℂ)) 0 = ((-2 * a : ℝ) : ℂ) := by
  let A : ℂ := (a : ℂ)
  let g : ℝ → ℂ := fun k => Complex.exp (-A * (k : ℂ) ^ 2)
  have hg_eq : (fun k : ℝ => ((Real.exp (-a * k ^ 2) : ℝ) : ℂ)) = g := by
    ext k
    dsimp only [g, A]
    rw [Complex.ofReal_exp]
    push_cast
    rfl
  rw [hg_eq]
  let g1 : ℝ → ℂ := fun k => (-2 * A * (k : ℂ)) * g k
  have hd1 : ∀ k : ℝ, HasDerivAt g (g1 k) k := by
    intro k
    have hk : HasDerivAt (fun u : ℝ => -A * (u : ℂ) ^ 2) (-A * (2 * (k : ℂ))) k := by
      simpa using (((Complex.ofRealCLM.hasDerivAt (x := k)).pow 2).const_mul (-A))
    refine ((Complex.hasDerivAt_exp (-A * (k : ℂ) ^ 2)).comp (𝕜 := ℝ) k hk).congr_deriv ?_
    dsimp only [g1, g]
    ring
  have hd2 : HasDerivAt g1 ((-2 * a : ℝ) : ℂ) 0 := by
    have hlin : HasDerivAt (fun u : ℝ => -2 * A * (u : ℂ)) (-2 * A) 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (-2 * A)
    refine (hlin.mul (hd1 0)).congr_deriv ?_
    dsimp only [g1, g, A]
    push_cast
    simp
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun k => (hd1 k).deriv, hd2.deriv]

private theorem iteratedDeriv4_gaussian_fourier (a : ℝ) :
    iteratedDeriv 4 (fun k : ℝ => ((Real.exp (-a * k ^ 2) : ℝ) : ℂ)) 0 =
      ((12 * a ^ 2 : ℝ) : ℂ) := by
  let A : ℂ := (a : ℂ)
  let g : ℝ → ℂ := fun k => Complex.exp (-A * (k : ℂ) ^ 2)
  have hg_eq : (fun k : ℝ => ((Real.exp (-a * k ^ 2) : ℝ) : ℂ)) = g := by
    ext k
    dsimp only [g, A]
    rw [Complex.ofReal_exp]
    push_cast
    rfl
  rw [hg_eq]
  let g1 : ℝ → ℂ := fun k => (-2 * A * (k : ℂ)) * g k
  let g2 : ℝ → ℂ := fun k => (-2 * A + 4 * A ^ 2 * (k : ℂ) ^ 2) * g k
  let g3 : ℝ → ℂ := fun k => (12 * A ^ 2 * (k : ℂ) - 8 * A ^ 3 * (k : ℂ) ^ 3) * g k
  have hd1 : ∀ k : ℝ, HasDerivAt g (g1 k) k := by
    intro k
    have hk : HasDerivAt (fun u : ℝ => -A * (u : ℂ) ^ 2) (-A * (2 * (k : ℂ))) k := by
      simpa using (((Complex.ofRealCLM.hasDerivAt (x := k)).pow 2).const_mul (-A))
    refine ((Complex.hasDerivAt_exp (-A * (k : ℂ) ^ 2)).comp (𝕜 := ℝ) k hk).congr_deriv ?_
    dsimp only [g1, g]
    ring
  have hd2 : ∀ k : ℝ, HasDerivAt g1 (g2 k) k := by
    intro k
    have hlin : HasDerivAt (fun u : ℝ => -2 * A * (u : ℂ)) (-2 * A) k := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := k)).const_mul (-2 * A)
    refine (hlin.mul (hd1 k)).congr_deriv ?_
    dsimp only [g2, g1]
    ring
  have hd3 : ∀ k : ℝ, HasDerivAt g2 (g3 k) k := by
    intro k
    have hp : HasDerivAt (fun u : ℝ => -2 * A + 4 * A ^ 2 * (u : ℂ) ^ 2)
        (4 * A ^ 2 * (2 * (k : ℂ))) k := by
      simpa using
        (((Complex.ofRealCLM.hasDerivAt (x := k)).pow 2).const_mul (4 * A ^ 2)).const_add (-2 * A)
    refine (hp.mul (hd1 k)).congr_deriv ?_
    dsimp only [g3, g2, g1]
    ring
  have hd4 : HasDerivAt g3 ((12 * a ^ 2 : ℝ) : ℂ) 0 := by
    have h1 : HasDerivAt (fun u : ℝ => 12 * A ^ 2 * (u : ℂ)) (12 * A ^ 2) 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (12 * A ^ 2)
    have h3 : HasDerivAt (fun u : ℝ => 8 * A ^ 3 * (u : ℂ) ^ 3)
        (8 * A ^ 3 * (3 * (0 : ℂ) ^ 2)) 0 := by
      simpa using (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).pow 3).const_mul (8 * A ^ 3))
    refine ((h1.sub h3).mul (hd1 0)).congr_deriv ?_
    dsimp only [g3, g1, g, A]
    push_cast
    simp
  have h1 : iteratedDeriv 1 g = g1 := by
    rw [iteratedDeriv_one]
    exact funext fun k => (hd1 k).deriv
  have h2 : iteratedDeriv 2 g = g2 := by
    rw [iteratedDeriv_succ, h1]
    exact funext fun k => (hd2 k).deriv
  have h3 : iteratedDeriv 3 g = g3 := by
    rw [iteratedDeriv_succ, h2]
    exact funext fun k => (hd3 k).deriv
  rw [iteratedDeriv_succ, h3, hd4.deriv]

/-- Second moment of the 1D Gaussian kernel:
$\int_{-\infty}^\infty x^2 G_\ell(x)\,\mathrm{d}x = \ell^2 / 12$ for $\ell > 0$. -/
theorem secondMoment_gaussianKernel1D {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫ x : ℝ, x ^ 2 * gaussianKernel1D ℓ x = ℓ ^ 2 / 12 := by
  have hmom := iteratedDeriv_kernelFourier1D_zero (hasRapidDecay1D_gaussianKernel1D ℓ) 2
  have hfourier : kernelFourier1D (gaussianKernel1D ℓ) =
      fun k : ℝ => ((Real.exp (-(ℓ ^ 2 / 24) * k ^ 2) : ℝ) : ℂ) := by
    ext k
    rw [kernelFourier1D_gaussianKernel1D hℓ k]
    congr 2
    ring
  rw [hfourier, iteratedDeriv2_gaussian_fourier (ℓ ^ 2 / 24)] at hmom
  have hI2 : (-Complex.I) ^ 2 = ((-1 : ℝ) : ℂ) := by
    rw [neg_sq, Complex.I_sq, Complex.ofReal_neg, Complex.ofReal_one]
  rw [hI2, ← Complex.ofReal_mul] at hmom
  have hre := congrArg Complex.re hmom
  simp only [Complex.ofReal_re] at hre
  linarith

/-- Fourth moment of the 1D Gaussian kernel:
$\int_{-\infty}^\infty x^4 G_\ell(x)\,\mathrm{d}x = \ell^4 / 48$ for $\ell > 0$. -/
theorem fourthMoment_gaussianKernel1D {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫ x : ℝ, x ^ 4 * gaussianKernel1D ℓ x = ℓ ^ 4 / 48 := by
  have hmom := iteratedDeriv_kernelFourier1D_zero (hasRapidDecay1D_gaussianKernel1D ℓ) 4
  have hfourier : kernelFourier1D (gaussianKernel1D ℓ) =
      fun k : ℝ => ((Real.exp (-(ℓ ^ 2 / 24) * k ^ 2) : ℝ) : ℂ) := by
    ext k
    rw [kernelFourier1D_gaussianKernel1D hℓ k]
    congr 2
    ring
  rw [hfourier, iteratedDeriv4_gaussian_fourier (ℓ ^ 2 / 24)] at hmom
  have hI4 : (-Complex.I) ^ 4 = ((1 : ℝ) : ℂ) := by
    calc (-Complex.I) ^ 4 = ((-Complex.I) ^ 2) ^ 2 := by ring
      _ = ((-1 : ℂ)) ^ 2 := by rw [neg_sq, Complex.I_sq]
      _ = ((1 : ℝ) : ℂ) := by norm_num
  rw [hI4, ← Complex.ofReal_mul] at hmom
  have hre := congrArg Complex.re hmom
  simp only [Complex.ofReal_re, one_mul] at hre
  linarith

/-- The unit 1D Gaussian kernel $G_1$ is a 1st-order filtering kernel ($p = 1$, Section 3.1–3.2). -/
theorem isPthOrderKernel_gaussianKernel1D_one : IsPthOrderKernel (gaussianKernel1D 1) 1 where
  rapidDecay := hasRapidDecay1D_gaussianKernel1D 1
  even := gaussianKernel1D_neg 1
  integral_eq_one := integral_gaussianKernel1D zero_lt_one
  vanishing_moments := by
    intro n hn1 hn2
    have hn : n = 1 := by omega
    subst hn
    exact integral_odd_pow_mul_eq_zero_of_even (gaussianKernel1D_neg 1) odd_one
  next_moment_ne_zero := by
    rw [secondMoment_gaussianKernel1D zero_lt_one]
    norm_num

/-- Third-order multi-Gaussian kernel constructed from two Gaussians of scales $\ell$ and $\ell'$
(Section 3.2, eqs. (15)–(17)):
$$G^{\mathrm{p3}}_\ell(x) = c\,G_\ell(x) - c'\,G_{\ell'}(x - x_0) - c'\,G_{\ell'}(x + x_0),$$
with $c' = \frac{c - 1}{2}$ and $x_0 = \sqrt{\frac{c\ell^2}{12(c - 1)} - \frac{\ell'^2}{12}}$. -/
@[nolint defsWithUnderscore, expose]
noncomputable def multiGaussianP3Kernel (ℓ ℓ' c x : ℝ) : ℝ :=
  let c' := (c - 1) / 2
  let x0 := Real.sqrt (c * ℓ ^ 2 / (12 * (c - 1)) - ℓ' ^ 2 / 12)
  c * gaussianKernel1D ℓ x - c' * gaussianKernel1D ℓ' (x - x0) -
    c' * gaussianKernel1D ℓ' (x + x0)

theorem hasRapidDecay1D_multiGaussianP3Kernel (ℓ ℓ' c : ℝ) :
    HasRapidDecay1D (multiGaussianP3Kernel ℓ ℓ' c) := by
  exact (((hasRapidDecay1D_gaussianKernel1D ℓ).const_mul c).sub
    (((hasRapidDecay1D_gaussianKernel1D ℓ').comp_sub_const _).const_mul _)).sub
    (((hasRapidDecay1D_gaussianKernel1D ℓ').comp_add_const _).const_mul _)

theorem multiGaussianP3Kernel_neg (ℓ ℓ' c x : ℝ) :
    multiGaussianP3Kernel ℓ ℓ' c (-x) = multiGaussianP3Kernel ℓ ℓ' c x := by
  dsimp only [multiGaussianP3Kernel]
  have h1 : -x - Real.sqrt (c * ℓ ^ 2 / (12 * (c - 1)) - ℓ' ^ 2 / 12) =
      -(x + Real.sqrt (c * ℓ ^ 2 / (12 * (c - 1)) - ℓ' ^ 2 / 12)) := by ring
  have h2 : -x + Real.sqrt (c * ℓ ^ 2 / (12 * (c - 1)) - ℓ' ^ 2 / 12) =
      -(x - Real.sqrt (c * ℓ ^ 2 / (12 * (c - 1)) - ℓ' ^ 2 / 12)) := by ring
  rw [gaussianKernel1D_neg, h1, gaussianKernel1D_neg, h2, gaussianKernel1D_neg]
  ring

private theorem integral_pow_mul_shift_pair {G : ℝ → ℝ} (hG : HasRapidDecay1D G)
    (x0 : ℝ) (n : ℕ) :
    (∫ x : ℝ, x ^ n * G (x - x0)) + (∫ x : ℝ, x ^ n * G (x + x0)) =
      ∫ u : ℝ, ((u + x0) ^ n + (u - x0) ^ n) * G u := by
  have hint1 : Integrable (fun x : ℝ => x ^ n * G (x - x0)) volume :=
    (hG.comp_sub_const x0).integrable_pow_mul n
  have hint2 : Integrable (fun x : ℝ => x ^ n * G (x + x0)) volume :=
    (hG.comp_add_const x0).integrable_pow_mul n
  have hs1 : (∫ x : ℝ, x ^ n * G (x - x0)) = ∫ u : ℝ, (u + x0) ^ n * G u := by
    have h := integral_sub_right_eq_self (μ := volume) (fun u : ℝ => (u + x0) ^ n * G u) x0
    simpa [sub_add_cancel] using h
  have hs2 : (∫ x : ℝ, x ^ n * G (x + x0)) = ∫ u : ℝ, (u - x0) ^ n * G u := by
    have h := integral_add_right_eq_self (μ := volume) (fun u : ℝ => (u - x0) ^ n * G u) x0
    simpa [add_sub_cancel_right] using h
  have hiu1 : Integrable (fun u : ℝ => (u + x0) ^ n * G u) volume := by
    simpa [sub_add_cancel] using hint1.comp_add_right x0
  have hiu2 : Integrable (fun u : ℝ => (u - x0) ^ n * G u) volume := by
    simpa [add_sub_cancel_right] using hint2.comp_sub_right x0
  rw [hs1, hs2, ← integral_add hiu1 hiu2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  ring

private theorem integral_pow_mul_multiGaussianP3Kernel_eq (ℓ ℓ' c : ℝ) (n : ℕ) :
    (∫ x : ℝ, x ^ n * multiGaussianP3Kernel ℓ ℓ' c x) =
      c * (∫ x : ℝ, x ^ n * gaussianKernel1D ℓ x) -
        ((c - 1) / 2) *
          (∫ u : ℝ, ((u + Real.sqrt (c * ℓ ^ 2 / (12 * (c - 1)) - ℓ' ^ 2 / 12)) ^ n +
            (u - Real.sqrt (c * ℓ ^ 2 / (12 * (c - 1)) - ℓ' ^ 2 / 12)) ^ n) *
            gaussianKernel1D ℓ' u) := by
  let c' := (c - 1) / 2
  let x0 := Real.sqrt (c * ℓ ^ 2 / (12 * (c - 1)) - ℓ' ^ 2 / 12)
  have h0 : Integrable (fun x : ℝ => c * (x ^ n * gaussianKernel1D ℓ x)) volume :=
    ((hasRapidDecay1D_gaussianKernel1D ℓ).integrable_pow_mul n).const_mul c
  have h1 : Integrable (fun x : ℝ => c' * (x ^ n * gaussianKernel1D ℓ' (x - x0))) volume :=
    (((hasRapidDecay1D_gaussianKernel1D ℓ').comp_sub_const x0).integrable_pow_mul n).const_mul c'
  have h2 : Integrable (fun x : ℝ => c' * (x ^ n * gaussianKernel1D ℓ' (x + x0))) volume :=
    (((hasRapidDecay1D_gaussianKernel1D ℓ').comp_add_const x0).integrable_pow_mul n).const_mul c'
  have hfn : (fun x : ℝ => x ^ n * multiGaussianP3Kernel ℓ ℓ' c x) =
      fun x : ℝ => (c * (x ^ n * gaussianKernel1D ℓ x) -
        c' * (x ^ n * gaussianKernel1D ℓ' (x - x0))) -
        c' * (x ^ n * gaussianKernel1D ℓ' (x + x0)) := by
    ext x
    dsimp only [multiGaussianP3Kernel, c', x0]
    ring
  rw [hfn,
    integral_sub (f := fun x => c * (x ^ n * gaussianKernel1D ℓ x) -
      c' * (x ^ n * gaussianKernel1D ℓ' (x - x0)))
      (g := fun x => c' * (x ^ n * gaussianKernel1D ℓ' (x + x0))) (h0.sub h1) h2,
    integral_sub h0 h1, integral_const_mul, integral_const_mul, integral_const_mul]
  have hp := integral_pow_mul_shift_pair (hasRapidDecay1D_gaussianKernel1D ℓ') x0 n
  have hsub : ((c * ∫ a : ℝ, a ^ n * gaussianKernel1D ℓ a) -
      c' * ∫ a : ℝ, a ^ n * gaussianKernel1D ℓ' (a - x0)) -
      c' * ∫ a : ℝ, a ^ n * gaussianKernel1D ℓ' (a + x0) =
      (c * ∫ x : ℝ, x ^ n * gaussianKernel1D ℓ x) -
      c' * ((∫ x : ℝ, x ^ n * gaussianKernel1D ℓ' (x - x0)) +
        ∫ x : ℝ, x ^ n * gaussianKernel1D ℓ' (x + x0)) := by ring
  rw [hsub, hp]

/-- Normalization of the 3rd-order multi-Gaussian kernel:
$\int_{-\infty}^\infty G^{\mathrm{p3}}_\ell(x)\,\mathrm{d}x = 1$ for $\ell, \ell' > 0$. -/
theorem integral_multiGaussianP3Kernel {ℓ ℓ' c : ℝ} (hℓ : 0 < ℓ) (hℓ' : 0 < ℓ') :
    ∫ x : ℝ, multiGaussianP3Kernel ℓ ℓ' c x = 1 := by
  have h := integral_pow_mul_multiGaussianP3Kernel_eq ℓ ℓ' c 0
  simp only [pow_zero, one_mul, one_add_one_eq_two, integral_const_mul] at h
  rw [h, integral_gaussianKernel1D hℓ, integral_gaussianKernel1D hℓ']
  ring

/-- Vanishing second moment of the 3rd-order multi-Gaussian kernel:
$\int_{-\infty}^\infty x^2 G^{\mathrm{p3}}_\ell(x)\,\mathrm{d}x = 0$ when $\ell, \ell' > 0$,
$c > 1$, and $\ell'^2 < \frac{c\ell^2}{c - 1}$. -/
theorem secondMoment_multiGaussianP3Kernel {ℓ ℓ' c : ℝ} (hℓ : 0 < ℓ) (hℓ' : 0 < ℓ')
    (hc : 1 < c) (hbound : ℓ' ^ 2 < c * ℓ ^ 2 / (c - 1)) :
    ∫ x : ℝ, x ^ 2 * multiGaussianP3Kernel ℓ ℓ' c x = 0 := by
  have hc1 : 0 < c - 1 := sub_pos.mpr hc
  have hd : 0 < c * ℓ ^ 2 / (12 * (c - 1)) - ℓ' ^ 2 / 12 := by
    have h1 : ℓ' ^ 2 / 12 < (c * ℓ ^ 2 / (c - 1)) / 12 := by linarith
    have h2 : (c * ℓ ^ 2 / (c - 1)) / 12 = c * ℓ ^ 2 / (12 * (c - 1)) := by
      field_simp [hc1.ne']
    linarith
  let x0 := Real.sqrt (c * ℓ ^ 2 / (12 * (c - 1)) - ℓ' ^ 2 / 12)
  have hx0sq : x0 ^ 2 = c * ℓ ^ 2 / (12 * (c - 1)) - ℓ' ^ 2 / 12 := Real.sq_sqrt hd.le
  have h := integral_pow_mul_multiGaussianP3Kernel_eq ℓ ℓ' c 2
  have hG' := hasRapidDecay1D_gaussianKernel1D ℓ'
  have hexp : (fun u : ℝ => ((u + x0) ^ 2 + (u - x0) ^ 2) * gaussianKernel1D ℓ' u) =
      fun u : ℝ => 2 * (u ^ 2 * gaussianKernel1D ℓ' u) + (2 * x0 ^ 2) * gaussianKernel1D ℓ' u := by
    ext u
    ring
  rw [h]
  change c * (∫ x : ℝ, x ^ 2 * gaussianKernel1D ℓ x) -
    ((c - 1) / 2) * (∫ u : ℝ, ((u + x0) ^ 2 + (u - x0) ^ 2) * gaussianKernel1D ℓ' u) = 0
  rw [hexp, integral_add ((hG'.integrable_pow_mul 2).const_mul 2)
    (hG'.integrable.const_mul (2 * x0 ^ 2)),
    integral_const_mul, integral_const_mul,
    secondMoment_gaussianKernel1D hℓ, secondMoment_gaussianKernel1D hℓ',
    integral_gaussianKernel1D hℓ', hx0sq]
  field_simp [hc1.ne']
  ring

/-- Fourth moment of the 3rd-order multi-Gaussian kernel for $\ell, \ell' > 0$, $c > 1$, and
$\ell'^2 < \frac{c\ell^2}{c - 1}$. -/
theorem fourthMoment_multiGaussianP3Kernel {ℓ ℓ' c : ℝ} (hℓ : 0 < ℓ) (hℓ' : 0 < ℓ')
    (hc : 1 < c) (hbound : ℓ' ^ 2 < c * ℓ ^ 2 / (c - 1)) :
    ∫ x : ℝ, x ^ 4 * multiGaussianP3Kernel ℓ ℓ' c x =
      ((2 * c ^ 2 - 3 * c) * ℓ ^ 4 - (4 * c ^ 2 - 4 * c) * ℓ ^ 2 * ℓ' ^ 2 +
        (2 * c ^ 2 - 4 * c + 2) * ℓ' ^ 4) / (144 * (c - 1)) := by
  have hc1 : 0 < c - 1 := sub_pos.mpr hc
  have hd : 0 < c * ℓ ^ 2 / (12 * (c - 1)) - ℓ' ^ 2 / 12 := by
    have h1 : ℓ' ^ 2 / 12 < (c * ℓ ^ 2 / (c - 1)) / 12 := by linarith
    have h2 : (c * ℓ ^ 2 / (c - 1)) / 12 = c * ℓ ^ 2 / (12 * (c - 1)) := by
      field_simp [hc1.ne']
    linarith
  let x0 := Real.sqrt (c * ℓ ^ 2 / (12 * (c - 1)) - ℓ' ^ 2 / 12)
  have hx0sq : x0 ^ 2 = c * ℓ ^ 2 / (12 * (c - 1)) - ℓ' ^ 2 / 12 := Real.sq_sqrt hd.le
  have h := integral_pow_mul_multiGaussianP3Kernel_eq ℓ ℓ' c 4
  have hG' := hasRapidDecay1D_gaussianKernel1D ℓ'
  have hexp : (fun u : ℝ => ((u + x0) ^ 4 + (u - x0) ^ 4) * gaussianKernel1D ℓ' u) =
      fun u : ℝ => (2 * (u ^ 4 * gaussianKernel1D ℓ' u) +
        (12 * x0 ^ 2) * (u ^ 2 * gaussianKernel1D ℓ' u)) +
        (2 * x0 ^ 4) * gaussianKernel1D ℓ' u := by
    ext u
    ring
  rw [h]
  change c * (∫ x : ℝ, x ^ 4 * gaussianKernel1D ℓ x) -
    ((c - 1) / 2) * (∫ u : ℝ, ((u + x0) ^ 4 + (u - x0) ^ 4) * gaussianKernel1D ℓ' u) = _
  rw [hexp,
    integral_add (f := fun u => 2 * (u ^ 4 * gaussianKernel1D ℓ' u) +
      (12 * x0 ^ 2) * (u ^ 2 * gaussianKernel1D ℓ' u))
      (g := fun u => (2 * x0 ^ 4) * gaussianKernel1D ℓ' u)
      (((hG'.integrable_pow_mul 4).const_mul 2).add
        ((hG'.integrable_pow_mul 2).const_mul (12 * x0 ^ 2)))
      (hG'.integrable.const_mul (2 * x0 ^ 4)),
    integral_add ((hG'.integrable_pow_mul 4).const_mul 2)
      ((hG'.integrable_pow_mul 2).const_mul (12 * x0 ^ 2)),
    integral_const_mul, integral_const_mul, integral_const_mul,
    fourthMoment_gaussianKernel1D hℓ, fourthMoment_gaussianKernel1D hℓ',
    secondMoment_gaussianKernel1D hℓ', integral_gaussianKernel1D hℓ']
  have hx04 : x0 ^ 4 = (x0 ^ 2) ^ 2 := by ring
  rw [hx04, hx0sq]
  field_simp [hc1.ne']
  ring

/-- The multi-Gaussian kernel $G^{\mathrm{p3}}_\ell$ is a 3rd-order filtering kernel ($p = 3$,
Section 3.2, eqs. (15)–(17)) whenever $\ell, \ell' > 0$, $c > 1$, $\ell'^2 < \frac{c\ell^2}{c - 1}$,
and its 4th moment does not vanish. -/
theorem isPthOrderKernel_multiGaussianP3Kernel {ℓ ℓ' c : ℝ} (hℓ : 0 < ℓ) (hℓ' : 0 < ℓ')
    (hc : 1 < c) (hbound : ℓ' ^ 2 < c * ℓ ^ 2 / (c - 1))
    (h4 : (2 * c ^ 2 - 3 * c) * ℓ ^ 4 - (4 * c ^ 2 - 4 * c) * ℓ ^ 2 * ℓ' ^ 2 +
      (2 * c ^ 2 - 4 * c + 2) * ℓ' ^ 4 ≠ 0) :
    IsPthOrderKernel (multiGaussianP3Kernel ℓ ℓ' c) 3 where
  rapidDecay := hasRapidDecay1D_multiGaussianP3Kernel ℓ ℓ' c
  even := multiGaussianP3Kernel_neg ℓ ℓ' c
  integral_eq_one := integral_multiGaussianP3Kernel hℓ hℓ'
  vanishing_moments := by
    intro n hn1 hn3
    interval_cases n
    · exact integral_odd_pow_mul_eq_zero_of_even (multiGaussianP3Kernel_neg ℓ ℓ' c) (by decide)
    · exact secondMoment_multiGaussianP3Kernel hℓ hℓ' hc hbound
    · exact integral_odd_pow_mul_eq_zero_of_even (multiGaussianP3Kernel_neg ℓ ℓ' c) (by decide)
  next_moment_ne_zero := by
    rw [fourthMoment_multiGaussianP3Kernel hℓ hℓ' hc hbound]
    exact div_ne_zero h4 (by linarith)

/-- Specialization to the paper's parameters $c = 1.1$, $\ell / \ell' = 2$ (Section 3.2, Fig. 1):
$G^{\mathrm{p3}}_\ell$ is a 3rd-order kernel for every $\ell > 0$. -/
theorem isPthOrderKernel_multiGaussianP3Kernel_paper_params {ℓ : ℝ} (hℓ : 0 < ℓ) :
    IsPthOrderKernel (multiGaussianP3Kernel ℓ (ℓ / 2) (11 / 10)) 3 := by
  refine isPthOrderKernel_multiGaussianP3Kernel hℓ (by linarith) (by norm_num) ?_ ?_
  · have h1 : (11 / 10 : ℝ) * ℓ ^ 2 / (11 / 10 - 1) = 11 * ℓ ^ 2 := by ring
    have h2 : (ℓ / 2) ^ 2 = ℓ ^ 2 / 4 := by ring
    rw [h1, h2]
    nlinarith [sq_pos_of_pos hℓ]
  · have h4 : (2 * (11 / 10 : ℝ) ^ 2 - 3 * (11 / 10)) * ℓ ^ 4 -
        (4 * (11 / 10) ^ 2 - 4 * (11 / 10)) * ℓ ^ 2 * (ℓ / 2) ^ 2 +
        (2 * (11 / 10) ^ 2 - 4 * (11 / 10) + 2) * (ℓ / 2) ^ 4 =
        -(791 / 800) * ℓ ^ 4 := by ring
    rw [h4]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 4 hℓ.ne')

/-- Counterexample for the un-squared $x_0$ formula in Section 3.2 (`ex_article.tex`, eq. (17)):
with $x_0 = \frac{c\ell^2}{12(c - 1)} - \frac{\ell'^2}{12}$ (omitting the square on $x_0$) at the
paper's Fig. 1 parameters $c = 1.1$, $\ell = \pi / 4$, $\ell' = \ell / 2$, the second moment of
$c\,G_\ell(x) - c'\,G_{\ell'}(x - x_0) - c'\,G_{\ell'}(x + x_0)$ is strictly positive. -/
theorem literal_gaussP3_second_moment_ne_zero :
    let c : ℝ := 11 / 10
    let ℓ : ℝ := Real.pi / 4
    let ℓ' : ℝ := ℓ / 2
    let c' : ℝ := (c - 1) / 2
    let x0_lit : ℝ := c * ℓ ^ 2 / (12 * (c - 1)) - ℓ' ^ 2 / 12
    let G_lit : ℝ → ℝ := fun x =>
      c * gaussianKernel1D ℓ x - c' * gaussianKernel1D ℓ' (x - x0_lit) -
        c' * gaussianKernel1D ℓ' (x + x0_lit)
    ∫ x : ℝ, x ^ 2 * G_lit x ≠ 0 := by
  intro c ℓ ℓ' c' x0_lit G_lit
  have hℓ : 0 < ℓ := by
    dsimp only [ℓ]
    linarith [Real.pi_pos]
  have hℓ' : 0 < ℓ' := by
    dsimp only [ℓ']
    linarith
  have h0 : Integrable (fun x : ℝ => c * (x ^ 2 * gaussianKernel1D ℓ x)) volume :=
    ((hasRapidDecay1D_gaussianKernel1D ℓ).integrable_pow_mul 2).const_mul c
  have h1 : Integrable (fun x : ℝ => c' * (x ^ 2 * gaussianKernel1D ℓ' (x - x0_lit))) volume :=
    (((hasRapidDecay1D_gaussianKernel1D ℓ').comp_sub_const x0_lit).integrable_pow_mul
      2).const_mul c'
  have h2 : Integrable (fun x : ℝ => c' * (x ^ 2 * gaussianKernel1D ℓ' (x + x0_lit))) volume :=
    (((hasRapidDecay1D_gaussianKernel1D ℓ').comp_add_const x0_lit).integrable_pow_mul
      2).const_mul c'
  have hfn : (fun x : ℝ => x ^ 2 * G_lit x) =
      fun x : ℝ => (c * (x ^ 2 * gaussianKernel1D ℓ x) -
        c' * (x ^ 2 * gaussianKernel1D ℓ' (x - x0_lit))) -
        c' * (x ^ 2 * gaussianKernel1D ℓ' (x + x0_lit)) := by
    ext x
    dsimp only [G_lit]
    ring
  have hG' := hasRapidDecay1D_gaussianKernel1D ℓ'
  have hexp : (fun u : ℝ => ((u + x0_lit) ^ 2 + (u - x0_lit) ^ 2) * gaussianKernel1D ℓ' u) =
      fun u : ℝ => 2 * (u ^ 2 * gaussianKernel1D ℓ' u) +
        (2 * x0_lit ^ 2) * gaussianKernel1D ℓ' u := by
    ext u
    ring
  rw [hfn,
    integral_sub (f := fun x => c * (x ^ 2 * gaussianKernel1D ℓ x) -
      c' * (x ^ 2 * gaussianKernel1D ℓ' (x - x0_lit)))
      (g := fun x => c' * (x ^ 2 * gaussianKernel1D ℓ' (x + x0_lit))) (h0.sub h1) h2,
    integral_sub h0 h1, integral_const_mul, integral_const_mul, integral_const_mul]
  have hp := integral_pow_mul_shift_pair hG' x0_lit 2
  rw [hexp, integral_add ((hG'.integrable_pow_mul 2).const_mul 2)
    (hG'.integrable.const_mul (2 * x0_lit ^ 2)),
    integral_const_mul, integral_const_mul,
    secondMoment_gaussianKernel1D hℓ', integral_gaussianKernel1D hℓ'] at hp
  have hval : ((c * ∫ a : ℝ, a ^ 2 * gaussianKernel1D ℓ a) -
      c' * ∫ a : ℝ, a ^ 2 * gaussianKernel1D ℓ' (a - x0_lit)) -
      c' * ∫ a : ℝ, a ^ 2 * gaussianKernel1D ℓ' (a + x0_lit) =
      (43 * ℓ ^ 2 / 480) * (1 - 43 * ℓ ^ 2 / 48) := by
    have hgroup : ((c * ∫ a : ℝ, a ^ 2 * gaussianKernel1D ℓ a) -
        c' * ∫ a : ℝ, a ^ 2 * gaussianKernel1D ℓ' (a - x0_lit)) -
        c' * ∫ a : ℝ, a ^ 2 * gaussianKernel1D ℓ' (a + x0_lit) =
        c * (∫ x : ℝ, x ^ 2 * gaussianKernel1D ℓ x) -
        c' * ((∫ x : ℝ, x ^ 2 * gaussianKernel1D ℓ' (x - x0_lit)) +
          ∫ x : ℝ, x ^ 2 * gaussianKernel1D ℓ' (x + x0_lit)) := by ring
    rw [hgroup, hp, secondMoment_gaussianKernel1D hℓ]
    have hc'_val : c' = 1 / 20 := by dsimp only [c', c]; norm_num
    have hx0_val : x0_lit = 43 * ℓ ^ 2 / 48 := by dsimp only [x0_lit, c, ℓ']; ring
    rw [hc'_val, hx0_val]
    dsimp only [c, ℓ']
    ring
  rw [hval]
  have hℓlt1 : ℓ < 1 := by
    dsimp only [ℓ]
    linarith [Real.pi_lt_four]
  have hℓsq : ℓ ^ 2 < 1 := by nlinarith
  exact mul_ne_zero (by positivity) (by nlinarith)

end ConcreteKernels

end Papers.arxiv_2412_11891
