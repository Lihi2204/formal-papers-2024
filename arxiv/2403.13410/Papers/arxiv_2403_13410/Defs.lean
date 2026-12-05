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

public import PaperLib.Analysis.MellinTransform.Strip
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Definitions and Basic Properties for Multiplicative Deconvolution Density Estimation

Core mathematical definitions and foundational properties for nonparametric density estimation of
a stationary process $X_t$ under multiplicative measurement errors $Y_t = X_t U_t$ via the Mellin
transform.

## Main declarations

- `Papers.«arxiv-2403.13410».mellinOne`: Mellin transform $\mathcal{M}_1[f](p) = \int_0^\infty
  x^{ip} f(x)\,dx$ along the vertical line $\mathrm{Re}(s) = 1$.
- `Papers.«arxiv-2403.13410».multConv`: multiplicative convolution
  $(f * g)(y) = \int_0^\infty f(x) g(y/x) x^{-1}\,dx$ on $(0, \infty)$.
- `Papers.«arxiv-2403.13410».kernelFourier`: Fourier transform $K^{ft}(p) = \int_{\mathbb{R}}
  e^{ipx} K(x)\,dx$.
- `Papers.«arxiv-2403.13410».AssumptionA`: kernel support, vanishing moments, and Fourier
  integrability conditions.
- `Papers.«arxiv-2403.13410».gaussianCombKernel`: higher-order Gaussian-combination kernel of
  Remark 2.1.
- `Papers.«arxiv-2403.13410».AssumptionB1` and `Papers.«arxiv-2403.13410».AssumptionB2`:
  ordinary-smooth error density Mellin decay and bivariate density boundedness.
- `Papers.«arxiv-2403.13410».localHolderDensityClass`: local Hölder ball
  $\mathcal{F}_{x,r}(A, s)$ on $[r^{-1}x, rx]$.
- `Papers.«arxiv-2403.13410».deconvKernel` and
  `Papers.«arxiv-2403.13410».mellinDeconvEstimator`: deconvolution kernel $W_b$ and Mellin
  deconvolution density estimator $\widehat{f}_n(x)$.

## Source correspondence

- `main.tex` (`arXiv:2403.13410`): Sections 1–3 (`eq:11`, `eq:12`,
  `eq:21`, `eq:22`, `eq:23`, `Assumption A`, `Assumption B`, `eq:24`, `eq:25`, local Hölder
  class $\mathcal{F}_{x,r}(A, s)$, and kernel representation in Section 5.1).

## Formalization notes

- In `AssumptionB1`, the derivative bound for $(g^{mt})'$ uses decay $(1 + |p|)^{-\kappa - 1}$
  rather than $(1 + |p|)^{-\kappa}$ (and `AssumptionA` includes integrability of $(K^{ft})'$),
  needed for the uniform tail bound in Lemma 1 (`lem1`); see `Papers/arxiv-2403.13410/README.md`.
- In `AssumptionB2`, the joint density requirement applies to distinct indices $j \ne k$
  (`j ≠ k`), since for $j = k$ the pair $(Y_j, Y_j)$ concentrates on the Lebesgue-null diagonal
  and has no 2-dimensional Lebesgue density; see `Papers/arxiv-2403.13410/README.md`.
- The Gaussian-combination kernel in Remark 2.1 (`eq:24`, `eq:25`) has full support $\mathbb{R}$
  rather than $[-1, 1]$ while satisfying all moment and Fourier integrability properties; see
  `Papers/arxiv-2403.13410/README.md`.
-/

public section

namespace Papers.arxiv_2403_13410

open MeasureTheory Complex Filter
open scoped Topology

/-- Mellin transform along the vertical line $\mathrm{Re}(s) = 1$, defined by
$\mathcal{M}_1[f](p) = \mathcal{M}[f](1 + ip) = \int_0^\infty x^{ip} f(x)\,dx$. -/
noncomputable def mellinOne (f : ℝ → ℝ) (p : ℝ) : ℂ :=
  mellin (fun x : ℝ ↦ (f x : ℂ)) (1 + (p : ℂ) * I)

lemma mellinOne_def (f : ℝ → ℝ) :
    mellinOne f = fun p : ℝ ↦ mellin (fun x : ℝ ↦ (f x : ℂ)) (1 + (p : ℂ) * I) := by
  rfl

@[simp]
lemma mellinOne_apply (f : ℝ → ℝ) (p : ℝ) :
    mellinOne f p = mellin (fun x : ℝ ↦ (f x : ℂ)) (1 + (p : ℂ) * I) := by
  rfl

/-- Integral representation of `mellinOne` on `(0, ∞)`. -/
theorem mellinOne_eq_integral (f : ℝ → ℝ) (p : ℝ) :
    mellinOne f p = ∫ x : ℝ in Set.Ioi (0 : ℝ), (x : ℂ) ^ ((p : ℂ) * I) * (f x : ℂ) := by
  simp only [mellinOne_apply, mellin]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  simp [add_sub_cancel_left]

/-- Conjugate symmetry of `mellinOne` for real-valued functions:
$f^{mt}(-p) = \overline{f^{mt}(p)}$. -/
theorem mellinOne_neg_param (f : ℝ → ℝ) (p : ℝ) :
    mellinOne f (-p) = starRingEnd ℂ (mellinOne f p) := by
  rw [mellinOne_eq_integral, mellinOne_eq_integral, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hxpos : (0 : ℝ) < x := hx
  rw [map_mul, Complex.conj_ofReal]
  congr 1
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hxpos.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hxpos.ne'),
    ← Complex.exp_conj, ← Complex.ofReal_log hxpos.le]
  congr 1
  simp [mul_comm]

/-- For a nonnegative density on `(0, ∞)` with integral `1`, `‖mellinOne f p‖ ≤ 1`. -/
theorem norm_mellinOne_le_one {f : ℝ → ℝ} (hf_nonneg : ∀ x > 0, 0 ≤ f x)
    (hf_one : (∫ x in Set.Ioi (0 : ℝ), f x) = 1) (p : ℝ) :
    ‖mellinOne f p‖ ≤ 1 := by
  rw [mellinOne_eq_integral]
  have h_norm : ∀ x ∈ Set.Ioi (0 : ℝ),
      ‖(x : ℂ) ^ ((p : ℂ) * I) * (f x : ℂ)‖ = f x := by
    intro x hx
    have hxpos : (0 : ℝ) < x := hx
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
    simp [abs_of_nonneg (hf_nonneg x hxpos)]
  calc ‖∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ ((p : ℂ) * I) * (f x : ℂ)‖
      ≤ ∫ x in Set.Ioi (0 : ℝ), ‖(x : ℂ) ^ ((p : ℂ) * I) * (f x : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x in Set.Ioi (0 : ℝ), f x := setIntegral_congr_fun measurableSet_Ioi h_norm
    _ = 1 := hf_one

/-- Multiplicative convolution on $(0, \infty)$:
$(f * g)(y) = \int_0^\infty f(x) g(y / x) x^{-1}\,dx$. -/
noncomputable def multConv (f g : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), f x * g (y / x) * x⁻¹

lemma multConv_def (f g : ℝ → ℝ) :
    multConv f g = fun y : ℝ ↦ ∫ x in Set.Ioi (0 : ℝ), f x * g (y / x) * x⁻¹ := by
  rfl

@[simp]
lemma multConv_apply (f g : ℝ → ℝ) (y : ℝ) :
    multConv f g y = ∫ x in Set.Ioi (0 : ℝ), f x * g (y / x) * x⁻¹ := by
  rfl

/-- Nonnegativity of multiplicative convolution $(f * g)(y)$ for $y > 0$ when $f$ and $g$ are
nonnegative on $(0, \infty)$. -/
theorem multConv_nonneg {f g : ℝ → ℝ} (hf : ∀ x > 0, 0 ≤ f x) (hg : ∀ x > 0, 0 ≤ g x)
    {y : ℝ} (hy : 0 < y) : 0 ≤ multConv f g y := by
  rw [multConv_apply]
  refine setIntegral_nonneg measurableSet_Ioi fun x hx ↦ ?_
  have hxpos : (0 : ℝ) < x := hx
  exact mul_nonneg (mul_nonneg (hf x hxpos) (hg (y / x) (div_pos hy hxpos)))
    (inv_nonneg.mpr hxpos.le)

/-- Fourier transform of a real kernel $K : \mathbb{R} \to \mathbb{R}$:
$K^{ft}(p) = \int_{-\infty}^{+\infty} e^{ipx} K(x)\,dx$. -/
noncomputable def kernelFourier (K : ℝ → ℝ) (p : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (I * (p : ℂ) * (x : ℂ)) * (K x : ℂ)

lemma kernelFourier_def (K : ℝ → ℝ) :
    kernelFourier K = fun p : ℝ ↦ ∫ x : ℝ, Complex.exp (I * (p : ℂ) * (x : ℂ)) * (K x : ℂ) := by
  rfl

@[simp]
lemma kernelFourier_apply (K : ℝ → ℝ) (p : ℝ) :
    kernelFourier K p = ∫ x : ℝ, Complex.exp (I * (p : ℂ) * (x : ℂ)) * (K x : ℂ) := by
  rfl

/-- Conjugate symmetry of `kernelFourier` for real-valued kernels:
$K^{ft}(-p) = \overline{K^{ft}(p)}$. -/
theorem kernelFourier_neg_param (K : ℝ → ℝ) (p : ℝ) :
    kernelFourier K (-p) = starRingEnd ℂ (kernelFourier K p) := by
  rw [kernelFourier_apply, kernelFourier_apply, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 1
  simp [mul_comm]

/-- Sup-norm bound `‖kernelFourier K p‖ ≤ ∫ x, |K x|`. -/
theorem norm_kernelFourier_le (K : ℝ → ℝ) (p : ℝ) :
    ‖kernelFourier K p‖ ≤ ∫ x : ℝ, |K x| := by
  rw [kernelFourier_apply]
  calc ‖∫ x : ℝ, Complex.exp (I * (p : ℂ) * (x : ℂ)) * (K x : ℂ)‖
      ≤ ∫ x : ℝ, ‖Complex.exp (I * (p : ℂ) * (x : ℂ)) * (K x : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x : ℝ, |K x| := by
        congr 1 with x
        have hre : (I * (p : ℂ) * (x : ℂ)).re = 0 := by simp
        rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, one_mul, Complex.norm_real,
          Real.norm_eq_abs]

/-- Continuity of `kernelFourier K` when `K` is integrable on `ℝ`. -/
theorem continuous_kernelFourier {K : ℝ → ℝ} (hK : Integrable K volume) :
    Continuous (kernelFourier K) := by
  rw [kernelFourier_def]
  refine continuous_of_dominated (bound := fun x : ℝ ↦ |K x|) ?_ ?_ hK.abs ?_
  · intro p
    have h1 : Continuous fun x : ℝ ↦ Complex.exp (I * (p : ℂ) * (x : ℂ)) := by fun_prop
    exact h1.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hK.aestronglyMeasurable)
  · intro p
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have hre : (I * (p : ℂ) * (x : ℂ)).re = 0 := by simp
    rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    fun_prop

/-- **Assumption A** (Section 2.3): kernel $K : \mathbb{R} \to \mathbb{R}$ of order $m \ge 1$
supported on $[-1, 1]$, bounded, integrating to $1$ with vanishing moments up to order $m$,
and weighted $L^1$/$L^2$ integrability of $K^{ft}$ and $(K^{ft})'$. -/
structure AssumptionA (K : ℝ → ℝ) (m : ℕ) (κ : ℝ) : Prop where
  hm : 1 ≤ m
  hκ : 0 < κ
  hK_meas : Measurable K
  hK_supp : ∀ x : ℝ, x ∉ Set.Icc (-1 : ℝ) 1 → K x = 0
  hK_bdd : ∃ M : ℝ, ∀ x : ℝ, |K x| ≤ M
  hK_int_one : (∫ x in (-1 : ℝ)..1, K x) = 1
  hK_moments : ∀ k ∈ Finset.Icc 1 m, (∫ x in (-1 : ℝ)..1, x ^ k * K x) = 0
  hKft_L1 : Integrable (fun p : ℝ ↦ |p| ^ κ * ‖kernelFourier K p‖) volume
  hKft_L2 : Integrable (fun p : ℝ ↦ |p| ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) volume
  hKft_deriv_L1 : Integrable (fun p : ℝ ↦ |p| ^ κ * ‖deriv (kernelFourier K) p‖) volume
  hKft_deriv_unweighted_L1 : Integrable (fun p : ℝ ↦ ‖deriv (kernelFourier K) p‖) volume

/-- Literal **Assumption A** from `main.tex` (Section 2.3), omitting the weighted and unweighted
$L^1$ bounds on $(K^{ft})'$ needed for the uniform tail estimate in Lemma 1 (`lem1`). -/
structure AssumptionALiteral (K : ℝ → ℝ) (m : ℕ) (κ : ℝ) : Prop where
  hm : 1 ≤ m
  hκ : 0 < κ
  hK_meas : Measurable K
  hK_supp : ∀ x : ℝ, x ∉ Set.Icc (-1 : ℝ) 1 → K x = 0
  hK_bdd : ∃ M : ℝ, ∀ x : ℝ, |K x| ≤ M
  hK_int_one : (∫ x in (-1 : ℝ)..1, K x) = 1
  hK_moments : ∀ k ∈ Finset.Icc 1 m, (∫ x in (-1 : ℝ)..1, x ^ k * K x) = 0
  hKft_L1 : Integrable (fun p : ℝ ↦ |p| ^ κ * ‖kernelFourier K p‖) volume
  hKft_L2 : Integrable (fun p : ℝ ↦ |p| ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) volume

/-- Standard Gaussian density $w(x) = e^{-x^2/2} / \sqrt{2\pi}$ from Remark 2.1. -/
noncomputable def stdGaussianDensity (x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi)

lemma stdGaussianDensity_def (x : ℝ) :
    stdGaussianDensity x = Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi) := by
  rfl

/-- Higher-order Gaussian-combination kernel of Remark 2.1 (`eq:24`):
$K_m(x) = \sum_{j=1}^{m+1} \binom{m+1}{j} (-1)^{j+1} \frac{1}{j} w(x/j)$. -/
noncomputable def gaussianCombKernel (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 (m + 1),
    ((Nat.choose (m + 1) j : ℝ) * (-1 : ℝ) ^ (j + 1) * (j : ℝ)⁻¹) *
      stdGaussianDensity (x / (j : ℝ))

lemma gaussianCombKernel_def (m : ℕ) (x : ℝ) :
    gaussianCombKernel m x =
      ∑ j ∈ Finset.Icc 1 (m + 1),
        ((Nat.choose (m + 1) j : ℝ) * (-1 : ℝ) ^ (j + 1) * (j : ℝ)⁻¹) *
          stdGaussianDensity (x / (j : ℝ)) := by
  rfl

/-- Closed-form Fourier transform of `gaussianCombKernel m` from Remark 2.1 (`eq:25`):
$K_m^{ft}(p) = \sum_{j=1}^{m+1} \binom{m+1}{j} (-1)^{j+1} e^{-j^2 p^2 / 2}$. -/
noncomputable def gaussianCombKernelFourier (m : ℕ) (p : ℝ) : ℂ :=
  ∑ j ∈ Finset.Icc 1 (m + 1),
    (((Nat.choose (m + 1) j : ℝ) * (-1 : ℝ) ^ (j + 1) : ℝ) : ℂ) *
      Complex.exp (-((j : ℂ) ^ 2 * (p : ℂ) ^ 2 / 2))

lemma gaussianCombKernelFourier_def (m : ℕ) (p : ℝ) :
    gaussianCombKernelFourier m p =
      ∑ j ∈ Finset.Icc 1 (m + 1),
        (((Nat.choose (m + 1) j : ℝ) * (-1 : ℝ) ^ (j + 1) : ℝ) : ℂ) *
          Complex.exp (-((j : ℂ) ^ 2 * (p : ℂ) ^ 2 / 2)) := by
  rfl

/-- Alternating binomial identity $\sum_{j=1}^{m+1} \binom{m+1}{j} (-1)^{j+1} = 1$. -/
theorem sum_choose_alt_eq_one (m : ℕ) :
    (∑ j ∈ Finset.Icc 1 (m + 1), (Nat.choose (m + 1) j : ℝ) * (-1 : ℝ) ^ (j + 1)) = 1 := by
  have hbin : (∑ j ∈ Finset.range (m + 2),
      (Nat.choose (m + 1) j : ℝ) * (-1 : ℝ) ^ j) = 0 := by
    have h := add_pow (-1 : ℝ) (1 : ℝ) (m + 1)
    simp only [neg_add_cancel, zero_pow (Nat.succ_ne_zero m), one_pow, mul_one] at h
    calc (∑ j ∈ Finset.range (m + 2), (Nat.choose (m + 1) j : ℝ) * (-1 : ℝ) ^ j)
        = ∑ j ∈ Finset.range (m + 1 + 1), (-1 : ℝ) ^ j * (Nat.choose (m + 1) j : ℝ) := by
          refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      _ = 0 := h.symm
  have hsplit : (∑ j ∈ Finset.range (m + 2), (Nat.choose (m + 1) j : ℝ) * (-1 : ℝ) ^ j) =
      1 + ∑ j ∈ Finset.Icc 1 (m + 1), (Nat.choose (m + 1) j : ℝ) * (-1 : ℝ) ^ j := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.zero_lt_succ (m + 1))]
    have hico : Finset.Ico 1 (m + 1).succ = Finset.Icc 1 (m + 1) := rfl
    rw [hico]
    simp
  have hneg : (∑ j ∈ Finset.Icc 1 (m + 1), (Nat.choose (m + 1) j : ℝ) * (-1 : ℝ) ^ (j + 1)) =
      -(∑ j ∈ Finset.Icc 1 (m + 1), (Nat.choose (m + 1) j : ℝ) * (-1 : ℝ) ^ j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ]
    ring
  linarith

private lemma integral_finset_sum_helper {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ℕ) (F : ℕ → ℝ → E) (hF : ∀ j ∈ s, Integrable (F j) volume) :
    (∫ x : ℝ, ∑ j ∈ s, F j x) = ∑ j ∈ s, ∫ x : ℝ, F j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hF' : ∀ j ∈ s, Integrable (F j) volume :=
      fun j hj ↦ hF j (Finset.mem_insert.mpr (Or.inr hj))
    have hsum_int : Integrable (fun x : ℝ ↦ ∑ j ∈ s, F j x) volume := by
      convert Finset.sum_induction F (fun g ↦ Integrable g volume)
        (fun _ _ hg₁ hg₂ ↦ hg₁.add hg₂) (integrable_zero _ _ _) hF' using 1
      ext x; simp
    simp only [Finset.sum_insert ha]
    rw [integral_add (hF a (Finset.mem_insert_self a s)) hsum_int, ih hF']

/-- Integral normalization $\int_{-\infty}^{+\infty} K_m(x)\,dx = 1$ for the Remark 2.1 kernel. -/
theorem integral_gaussianCombKernel_eq_one (m : ℕ) :
    (∫ x : ℝ, gaussianCombKernel m x) = 1 := by
  have hw_int : (∫ x : ℝ, stdGaussianDensity x) = 1 := by
    simp only [stdGaussianDensity]
    have h1 : (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi)) =
        fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
      ext x; rw [div_eq_inv_mul, show -x ^ 2 / 2 = -(1 / 2 : ℝ) * x ^ 2 by ring]
    rw [h1, integral_const_mul, integral_gaussian (1 / 2 : ℝ)]
    have hsq : Real.sqrt (Real.pi / (1 / 2 : ℝ)) = Real.sqrt (2 * Real.pi) := by
      congr 1; ring
    rw [hsq]
    exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity))
  have hw_base : Integrable stdGaussianDensity volume := by
    have hgauss := integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
    have h_eq : stdGaussianDensity =
        fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
      ext x; simp only [stdGaussianDensity]
      rw [div_eq_inv_mul, show -x ^ 2 / 2 = -(1 / 2 : ℝ) * x ^ 2 by ring]
    rw [h_eq]
    exact hgauss.const_mul _
  have hterm : ∀ j ∈ Finset.Icc 1 (m + 1),
      Integrable (fun x : ℝ ↦
        ((Nat.choose (m + 1) j : ℝ) * (-1 : ℝ) ^ (j + 1) * (j : ℝ)⁻¹) *
          stdGaussianDensity (x / (j : ℝ))) volume := by
    intro j hj
    have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1
    exact (Integrable.comp_div hw_base hjpos.ne').const_mul _
  simp only [gaussianCombKernel]
  rw [integral_finset_sum_helper _ _ hterm]
  have hsum : (∑ j ∈ Finset.Icc 1 (m + 1),
      ∫ x : ℝ, ((Nat.choose (m + 1) j : ℝ) * (-1 : ℝ) ^ (j + 1) * (j : ℝ)⁻¹) *
        stdGaussianDensity (x / (j : ℝ))) =
      ∑ j ∈ Finset.Icc 1 (m + 1), (Nat.choose (m + 1) j : ℝ) * (-1 : ℝ) ^ (j + 1) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1
    rw [integral_const_mul]
    have hsub : (∫ x : ℝ, stdGaussianDensity (x / (j : ℝ))) =
        ∫ x : ℝ, stdGaussianDensity ((j : ℝ)⁻¹ * x) := by
      congr 1 with x; rw [div_eq_inv_mul]
    rw [hsub, Measure.integral_comp_mul_left stdGaussianDensity (j : ℝ)⁻¹,
      inv_inv, abs_of_pos hjpos, smul_eq_mul, hw_int, mul_one]
    field_simp [hjpos.ne']
  rw [hsum, sum_choose_alt_eq_one]

/-- **Assumption B1** (Section 2.3): ordinary-smooth error density
$g : \mathbb{R}_+ \to \mathbb{R}_+$ with smoothness index $\kappa > 0$, bounds $0 < c \le C$,
$D > 0$, satisfying $c(1+|p|)^{-\kappa} \le |g^{mt}(p)| \le C(1+|p|)^{-\kappa}$ and
$|(g^{mt})'(p)| \le D(1+|p|)^{-\kappa - 1}$ for all $p \in \mathbb{R}$. -/
structure AssumptionB1 (g : ℝ → ℝ) (κ c C D : ℝ) : Prop where
  hκ : 0 < κ
  hc : 0 < c
  hcC : c ≤ C
  hD : 0 < D
  hg_meas : Measurable g
  hg_nonneg : ∀ x : ℝ, 0 ≤ g x
  hg_int_one : (∫ x in Set.Ioi (0 : ℝ), g x) = 1
  hg_diff : Differentiable ℝ (mellinOne g)
  hg_lower : ∀ p : ℝ, c * (1 + |p|) ^ (-κ) ≤ ‖mellinOne g p‖
  hg_upper : ∀ p : ℝ, ‖mellinOne g p‖ ≤ C * (1 + |p|) ^ (-κ)
  hg_deriv : ∀ p : ℝ, ‖deriv (mellinOne g) p‖ ≤ D * (1 + |p|) ^ (-κ - 1)

/-- Literal **Assumption B1** from `main.tex` (Section 2.3), with $(1 + |p|)^{-\kappa}$ in
place of $(1 + |p|)^{-\kappa - 1}$ for $(g^{mt})'$. -/
structure AssumptionB1Literal (g : ℝ → ℝ) (κ c C D : ℝ) : Prop where
  hκ : 0 < κ
  hc : 0 < c
  hcC : c ≤ C
  hD : 0 < D
  hg_meas : Measurable g
  hg_nonneg : ∀ x : ℝ, 0 ≤ g x
  hg_int_one : (∫ x in Set.Ioi (0 : ℝ), g x) = 1
  hg_diff : Differentiable ℝ (mellinOne g)
  hg_lower : ∀ p : ℝ, c * (1 + |p|) ^ (-κ) ≤ ‖mellinOne g p‖
  hg_upper : ∀ p : ℝ, ‖mellinOne g p‖ ≤ C * (1 + |p|) ^ (-κ)
  hg_deriv : ∀ p : ℝ, ‖deriv (mellinOne g) p‖ ≤ D * (1 + |p|) ^ (-κ)

/-- **Assumption B2** (Section 2.3): bivariate joint density $f_{Y_j, Y_k}$ for distinct indices
$j \ne k$ exists and is uniformly bounded across lags. -/
structure AssumptionB2 {Ω : Type*} (Y : ℕ → Ω → ℝ) [MeasurableSpace Ω] (P : Measure Ω)
    (fY2 : ℕ → ℕ → ℝ → ℝ → ℝ) (M : ℝ) : Prop where
  hM : 0 < M
  hfY2_meas : ∀ j k, Measurable (Function.uncurry (fY2 j k))
  hfY2_nonneg : ∀ j k u v, 0 ≤ fY2 j k u v
  hfY2_bdd : ∀ j k u v, fY2 j k u v ≤ M
  hfY2_law : ∀ j k, j ≠ k → P.map (fun ω ↦ (Y j ω, Y k ω)) =
    (volume.prod volume).withDensity fun z ↦ ENNReal.ofReal (fY2 j k z.1 z.2)

/-- Literal **Assumption B2** from `main.tex` (Section 2.3), quantifying over all $j, k$ including
the diagonal $j = k$. -/
structure AssumptionB2Literal {Ω : Type*} (Y : ℕ → Ω → ℝ) [MeasurableSpace Ω] (P : Measure Ω)
    (fY2 : ℕ → ℕ → ℝ → ℝ → ℝ) (M : ℝ) : Prop where
  hM : 0 < M
  hfY2_meas : ∀ j k, Measurable (Function.uncurry (fY2 j k))
  hfY2_nonneg : ∀ j k u v, 0 ≤ fY2 j k u v
  hfY2_bdd : ∀ j k u v, fY2 j k u v ≤ M
  hfY2_law : ∀ j k, P.map (fun ω ↦ (Y j ω, Y k ω)) =
    (volume.prod volume).withDensity fun z ↦ ENNReal.ofReal (fY2 j k z.1 z.2)

/-- Asymptotic lower Mellin constant
$C_1 = \liminf_{u \to \infty} \inf_{|p| \ge u} |g^{mt}(p)| |p|^\kappa$. -/
noncomputable def mellinLowerConst (g : ℝ → ℝ) (κ : ℝ) : ℝ :=
  liminf (fun u : ℝ ↦ sInf {r : ℝ | ∃ p : ℝ, u ≤ |p| ∧ r = ‖mellinOne g p‖ * |p| ^ κ}) atTop

lemma mellinLowerConst_def (g : ℝ → ℝ) (κ : ℝ) :
    mellinLowerConst g κ =
      liminf
        (fun u : ℝ ↦ sInf {r : ℝ | ∃ p : ℝ, u ≤ |p| ∧ r = ‖mellinOne g p‖ * |p| ^ κ})
        atTop := by
  rfl

/-- Asymptotic upper Mellin constant
$C_2 = \limsup_{u \to \infty} \sup_{|p| \ge u} |g^{mt}(p)| |p|^\kappa$. -/
noncomputable def mellinUpperConst (g : ℝ → ℝ) (κ : ℝ) : ℝ :=
  limsup (fun u : ℝ ↦ sSup {r : ℝ | ∃ p : ℝ, u ≤ |p| ∧ r = ‖mellinOne g p‖ * |p| ^ κ}) atTop

lemma mellinUpperConst_def (g : ℝ → ℝ) (κ : ℝ) :
    mellinUpperConst g κ =
      limsup
        (fun u : ℝ ↦ sSup {r : ℝ | ∃ p : ℝ, u ≤ |p| ∧ r = ‖mellinOne g p‖ * |p| ^ κ})
        atTop := by
  rfl

/-- Standard uniform density on $(0, 1]$, $g(x) = \mathbf{1}_{(0, 1]}(x)$. -/
noncomputable def uniform01Density (x : ℝ) : ℝ :=
  Set.indicator (Set.Ioc (0 : ℝ) 1) 1 x

lemma uniform01Density_def (x : ℝ) :
    uniform01Density x = Set.indicator (Set.Ioc (0 : ℝ) 1) 1 x := by
  rfl

/-- Exact Mellin transform of `uniform01Density` at $1 + ip$:
$g^{mt}(p) = \int_0^1 x^{ip}\,dx = (1 + ip)^{-1}$. -/
theorem mellinOne_uniform01Density (p : ℝ) :
    mellinOne uniform01Density p = (1 + (p : ℂ) * I)⁻¹ := by
  rw [mellinOne_eq_integral]
  have heq : Set.EqOn (fun x : ℝ ↦ (x : ℂ) ^ ((p : ℂ) * I) * (uniform01Density x : ℂ))
      (fun x : ℝ ↦ (x : ℂ) ^ ((p : ℂ) * I)) (Set.Ioc (0 : ℝ) 1) := by
    intro x hx
    simp [uniform01Density, hx]
  have hzero : Set.EqOn (fun x : ℝ ↦ (x : ℂ) ^ ((p : ℂ) * I) * (uniform01Density x : ℂ))
      0 (Set.Ioi (0 : ℝ) \ Set.Ioc (0 : ℝ) 1) := by
    intro x hx
    simp [uniform01Density, hx.2]
  have hint_cpow : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ ((p : ℂ) * I)) (Set.Ioc (0 : ℝ) 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_cpow' (by simp : (-1 : ℝ) < ((p : ℂ) * I).re)
  rw [← Set.inter_union_sdiff (Set.Ioi (0 : ℝ)) (Set.Ioc (0 : ℝ) 1),
    Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self,
    setIntegral_union disjoint_sdiff_self_right
      (measurableSet_Ioi.diff measurableSet_Ioc)
      (hint_cpow.congr_fun heq.symm measurableSet_Ioc)
      (integrableOn_zero.congr_fun hzero.symm (measurableSet_Ioi.diff measurableSet_Ioc)),
    setIntegral_congr_fun measurableSet_Ioc heq,
    setIntegral_congr_fun (measurableSet_Ioi.diff measurableSet_Ioc) hzero]
  simp only [Pi.zero_apply, integral_zero, add_zero, ← intervalIntegral.integral_of_le zero_le_one]
  rw [integral_cpow (Or.inl (by simp : (-1 : ℝ) < ((p : ℂ) * I).re)),
    Complex.ofReal_one, Complex.ofReal_zero, Complex.one_cpow,
    Complex.zero_cpow (by
      intro h
      have hre := congrArg Complex.re h
      simp at hre)]
  ring_nf

/-- Non-vacuity witness: `uniform01Density` satisfies `AssumptionB1` with $\kappa = 1$. -/
theorem assumptionB1_uniform01Density :
    AssumptionB1 uniform01Density 1 (1 / Real.sqrt 2) (Real.sqrt 2) 2 := by
  have h_eq : mellinOne uniform01Density = fun p : ℝ ↦ (1 + (p : ℂ) * I)⁻¹ :=
    funext mellinOne_uniform01Density
  have h_norm : ∀ p : ℝ, ‖mellinOne uniform01Density p‖ = (Real.sqrt (1 + p ^ 2))⁻¹ := by
    intro p
    rw [mellinOne_uniform01Density, norm_inv]
    congr 1
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [sq]
  have h_ne : ∀ p : ℝ, (1 + (p : ℂ) * I) ≠ 0 := by
    intro p h
    have hre := congrArg Complex.re h
    simp at hre
  refine
    { hκ := zero_lt_one
      hc := by positivity
      hcC := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      hD := by norm_num
      hg_meas := Measurable.indicator measurable_const measurableSet_Ioc
      hg_nonneg := fun x ↦ by
        by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1 <;> simp [uniform01Density, hx]
      hg_int_one := by
        have heq : Set.EqOn uniform01Density (fun _ ↦ (1 : ℝ)) (Set.Ioc (0 : ℝ) 1) := by
          intro x hx; simp [uniform01Density, hx]
        have hzero : Set.EqOn uniform01Density 0 (Set.Ioi (0 : ℝ) \ Set.Ioc (0 : ℝ) 1) := by
          intro x hx; simp [uniform01Density, hx.2]
        rw [← Set.inter_union_sdiff (Set.Ioi (0 : ℝ)) (Set.Ioc (0 : ℝ) 1),
          Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self,
          setIntegral_union disjoint_sdiff_self_right (measurableSet_Ioi.diff measurableSet_Ioc)
            ((integrableOn_const (by simp : volume (Set.Ioc (0 : ℝ) 1) ≠ ⊤)).congr_fun
              heq.symm measurableSet_Ioc)
            (integrableOn_zero.congr_fun hzero.symm (measurableSet_Ioi.diff measurableSet_Ioc)),
          setIntegral_congr_fun measurableSet_Ioc heq,
          setIntegral_congr_fun (measurableSet_Ioi.diff measurableSet_Ioc) hzero]
        simp
      hg_diff := by
        rw [h_eq]
        intro p
        have hd : DifferentiableAt ℝ (fun t : ℝ ↦ (1 : ℂ) + (t : ℂ) * I) p := by fun_prop
        exact hd.inv (h_ne p)
      hg_lower := by
        intro p
        rw [h_norm p, Real.rpow_neg_one]
        have h1 : Real.sqrt (1 + p ^ 2) ≤ (1 + |p|) * Real.sqrt 2 := by
          have hsq : 1 + p ^ 2 ≤ ((1 + |p|) * Real.sqrt 2) ^ 2 := by
            have habs : p ^ 2 = |p| ^ 2 := (sq_abs p).symm
            rw [habs, mul_pow, Real.sq_sqrt (by norm_num)]
            nlinarith [abs_nonneg p]
          calc Real.sqrt (1 + p ^ 2) ≤ Real.sqrt (((1 + |p|) * Real.sqrt 2) ^ 2) :=
                Real.sqrt_le_sqrt hsq
            _ = (1 + |p|) * Real.sqrt 2 := Real.sqrt_sq (by positivity)
        have hinv : ((1 + |p|) * Real.sqrt 2)⁻¹ = (1 / Real.sqrt 2) * (1 + |p|)⁻¹ := by
          rw [mul_inv, one_div, mul_comm]
        rw [← hinv]
        exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) h1
      hg_upper := by
        intro p
        rw [h_norm p, Real.rpow_neg_one]
        have h4 : 1 + |p| ≤ Real.sqrt (1 + p ^ 2) * Real.sqrt 2 := by
          have hsq : (1 + |p|) ^ 2 ≤ (Real.sqrt (1 + p ^ 2) * Real.sqrt 2) ^ 2 := by
            have habs : p ^ 2 = |p| ^ 2 := (sq_abs p).symm
            rw [habs, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
            nlinarith [sq_nonneg (1 - |p|)]
          calc 1 + |p| ≤ Real.sqrt ((Real.sqrt (1 + p ^ 2) * Real.sqrt 2) ^ 2) :=
                Real.le_sqrt_of_sq_le hsq
            _ = Real.sqrt (1 + p ^ 2) * Real.sqrt 2 := Real.sqrt_sq (by positivity)
        have hpos1 : 0 < 1 + |p| := by positivity
        have hinv := inv_anti₀ hpos1 h4
        rw [mul_inv, mul_comm] at hinv
        calc (Real.sqrt (1 + p ^ 2))⁻¹
            = Real.sqrt 2 * ((Real.sqrt 2)⁻¹ * (Real.sqrt (1 + p ^ 2))⁻¹) := by
              rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)), one_mul]
          _ ≤ Real.sqrt 2 * (1 + |p|)⁻¹ :=
              mul_le_mul_of_nonneg_left hinv (Real.sqrt_nonneg 2)
      hg_deriv := by
        intro p
        have hderiv : deriv (mellinOne uniform01Density) p = -I / (1 + (p : ℂ) * I) ^ 2 := by
          rw [h_eq]
          have h1 : HasDerivAt (fun t : ℝ ↦ (1 : ℂ) + (t : ℂ) * I) I p := by
            simpa using ((Complex.ofRealCLM.hasDerivAt (x := p)).mul_const I).const_add (1 : ℂ)
          have h2 := h1.inv (h_ne p)
          exact h2.deriv
        rw [hderiv, norm_div, norm_neg, Complex.norm_I, norm_pow,
          show (-1 : ℝ) - 1 = -(2 : ℝ) by ring, Real.rpow_neg (by positivity),
          Real.rpow_two, one_div]
        have hnorm_sq : ‖(1 : ℂ) + (p : ℂ) * I‖ ^ 2 = 1 + p ^ 2 := by
          rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _), Complex.normSq_apply]
          simp [sq]
        have hsq_ge' : (1 + |p|) ^ 2 ≤ 2 * (1 + p ^ 2) := by
          have habs : p ^ 2 = |p| ^ 2 := (sq_abs p).symm
          rw [habs]; nlinarith [sq_nonneg (1 - |p|)]
        rw [hnorm_sq, inv_le_iff_one_le_mul₀ (by positivity)]
        have hpos : 0 < (1 + |p|) ^ 2 := by positivity
        calc (1 : ℝ) = ((1 + |p|) ^ 2)⁻¹ * (1 + |p|) ^ 2 := (inv_mul_cancel₀ hpos.ne').symm
          _ ≤ ((1 + |p|) ^ 2)⁻¹ * (2 * (1 + p ^ 2)) :=
              mul_le_mul_of_nonneg_left hsq_ge' (inv_nonneg.mpr hpos.le)
          _ = 2 * ((1 + |p|) ^ 2)⁻¹ * (1 + p ^ 2) := by ring }

/-- Strict integer floor $l = \lfloor s \rfloor := \max \{k \in \mathbb{N}_0 : k < s\}$
from Section 3 (so $l = \lceil s \rceil - 1$ for $s > 0$). -/
noncomputable def strictFloor (s : ℝ) : ℕ :=
  Nat.ceil s - 1

lemma strictFloor_def (s : ℝ) : strictFloor s = Nat.ceil s - 1 := by
  rfl

/-- Local Hölder smoothness class $\mathcal{F}_{x,r}(A, s)$ from Section 3: probability densities
$f : \mathbb{R} \to \mathbb{R}$ on $(0, \infty)$ whose derivatives up to order
$l = \lfloor s \rfloor$ are bounded by $A$ and whose $l$-th derivative is $(s - l)$-Hölder
continuous with constant $A$ on $[r^{-1}x, rx]$. -/
def localHolderDensityClass (x r A s : ℝ) : Set (ℝ → ℝ) :=
  {f : ℝ → ℝ |
    Measurable f ∧
    (∀ y : ℝ, 0 ≤ f y) ∧
    (∫ y in Set.Ioi (0 : ℝ), f y) = 1 ∧
    ContDiffOn ℝ (strictFloor s : ℕ) f (Set.Icc (r⁻¹ * x) (r * x)) ∧
    (∀ k ∈ Finset.Icc 1 (strictFloor s), ∀ x₁ ∈ Set.Icc (r⁻¹ * x) (r * x),
      |iteratedDeriv k f x₁| ≤ A) ∧
    ∀ x₁ ∈ Set.Icc (r⁻¹ * x) (r * x), ∀ x₂ ∈ Set.Icc (r⁻¹ * x) (r * x),
      |iteratedDeriv (strictFloor s) f x₁ - iteratedDeriv (strictFloor s) f x₂| ≤
        A * |x₁ - x₂| ^ (s - (strictFloor s : ℝ))}

lemma mem_localHolderDensityClass_iff {x r A s : ℝ} {f : ℝ → ℝ} :
    f ∈ localHolderDensityClass x r A s ↔
      Measurable f ∧
      (∀ y : ℝ, 0 ≤ f y) ∧
      (∫ y in Set.Ioi (0 : ℝ), f y) = 1 ∧
      ContDiffOn ℝ (strictFloor s : ℕ) f (Set.Icc (r⁻¹ * x) (r * x)) ∧
      (∀ k ∈ Finset.Icc 1 (strictFloor s), ∀ x₁ ∈ Set.Icc (r⁻¹ * x) (r * x),
        |iteratedDeriv k f x₁| ≤ A) ∧
      ∀ x₁ ∈ Set.Icc (r⁻¹ * x) (r * x), ∀ x₂ ∈ Set.Icc (r⁻¹ * x) (r * x),
        |iteratedDeriv (strictFloor s) f x₁ - iteratedDeriv (strictFloor s) f x₂| ≤
          A * |x₁ - x₂| ^ (s - (strictFloor s : ℝ)) :=
  Iff.rfl

/-- Deconvolution kernel $W_b(u) = \frac{1}{2\pi} \int_{-\infty}^{+\infty}
e^{-ipu} \frac{K^{ft}(p)}{g^{mt}(p/b)}\,dp$ from Section 5.1. -/
noncomputable def deconvKernel (K g : ℝ → ℝ) (b u : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ p : ℝ, Complex.exp (-I * (p : ℂ) * (u : ℂ)) * (kernelFourier K p / mellinOne g (p / b))

lemma deconvKernel_def (K g : ℝ → ℝ) (b u : ℝ) :
    deconvKernel K g b u = (2 * Real.pi : ℂ)⁻¹ *
      ∫ p : ℝ, Complex.exp (-I * (p : ℂ) * (u : ℂ)) *
        (kernelFourier K p / mellinOne g (p / b)) := by
  rfl

/-- Mellin deconvolution density estimator (`eq:23`):
$\widehat{f}_n(x) = \frac{1}{2\pi} \int_{-\infty}^{+\infty} x^{-1 - ip}
\frac{K^{ft}(p b_n)}{g^{mt}(p)} \frac{1}{n} \sum_{j=0}^{n-1} Y_j^{ip}\,dp$. -/
noncomputable def mellinDeconvEstimator {Ω : Type*} (K g : ℝ → ℝ) (b : ℝ)
    (Y : ℕ → Ω → ℝ) (n : ℕ) (x : ℝ) (ω : Ω) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ p : ℝ, (x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I) *
      (kernelFourier K (p * b) / mellinOne g p) *
      ((n : ℂ)⁻¹ * ∑ j ∈ Finset.range n, (Y j ω : ℂ) ^ ((p : ℂ) * I))

/-- Real-valued part of the Mellin deconvolution estimator $\widehat{f}_n(x)$. -/
noncomputable def realMellinDeconvEstimator {Ω : Type*} (K g : ℝ → ℝ) (b : ℝ)
    (Y : ℕ → Ω → ℝ) (n : ℕ) (x : ℝ) (ω : Ω) : ℝ :=
  (mellinDeconvEstimator K g b Y n x ω).re

lemma mellinDeconvEstimator_def {Ω : Type*} (K g : ℝ → ℝ) (b : ℝ)
    (Y : ℕ → Ω → ℝ) (n : ℕ) (x : ℝ) (ω : Ω) :
    mellinDeconvEstimator K g b Y n x ω =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ p : ℝ, (x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I) *
          (kernelFourier K (p * b) / mellinOne g p) *
          ((n : ℂ)⁻¹ * ∑ j ∈ Finset.range n, (Y j ω : ℂ) ^ ((p : ℂ) * I)) := by
  rfl

lemma realMellinDeconvEstimator_def {Ω : Type*} (K g : ℝ → ℝ) (b : ℝ)
    (Y : ℕ → Ω → ℝ) (n : ℕ) (x : ℝ) (ω : Ω) :
    realMellinDeconvEstimator K g b Y n x ω = (mellinDeconvEstimator K g b Y n x ω).re := by
  rfl

/-- Symmetry under $p \mapsto -p$ implies that the imaginary part of
`mellinDeconvEstimator` vanishes identically when $x > 0$ and $Y_j(\omega) > 0$. -/
theorem im_mellinDeconvEstimator_eq_zero {Ω : Type*} (K g : ℝ → ℝ) (b : ℝ)
    (Y : ℕ → Ω → ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) {ω : Ω} (hY : ∀ j < n, 0 < Y j ω) :
    (mellinDeconvEstimator K g b Y n x ω).im = 0 := by
  let F : ℝ → ℂ := fun p ↦
    (x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I) *
      (kernelFourier K (p * b) / mellinOne g p) *
      ((n : ℂ)⁻¹ * ∑ j ∈ Finset.range n, (Y j ω : ℂ) ^ ((p : ℂ) * I))
  have hsymm : ∀ p : ℝ, F (-p) = starRingEnd ℂ (F p) := by
    intro p
    simp only [F]
    rw [map_mul, map_mul, map_div₀, map_mul, map_inv₀, Complex.conj_natCast, map_sum]
    have h1 : (x : ℂ) ^ (-(1 : ℂ) - ((-p : ℝ) : ℂ) * I) =
        starRingEnd ℂ ((x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
        ← Complex.exp_conj, ← Complex.ofReal_log hx.le]
      congr 1
      simp [mul_comm]
    have h2 : kernelFourier K ((-p) * b) = starRingEnd ℂ (kernelFourier K (p * b)) := by
      have : (-p) * b = -(p * b) := by ring
      rw [this, kernelFourier_neg_param]
    have h3 : mellinOne g (-p) = starRingEnd ℂ (mellinOne g p) :=
      mellinOne_neg_param g p
    have h4 : ∑ j ∈ Finset.range n, (Y j ω : ℂ) ^ (((-p : ℝ) : ℂ) * I) =
        ∑ j ∈ Finset.range n, starRingEnd ℂ ((Y j ω : ℂ) ^ ((p : ℂ) * I)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hYj : 0 < Y j ω := hY j (Finset.mem_range.mp hj)
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hYj.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hYj.ne'),
        ← Complex.exp_conj, ← Complex.ofReal_log hYj.le]
      congr 1
      simp [mul_comm]
    rw [h1, h2, h3, h4]
  have hint_neg : (∫ p : ℝ, F (-p)) = ∫ p : ℝ, F p := integral_neg_eq_self F volume
  have hint_conj : (∫ p : ℝ, F p) = starRingEnd ℂ (∫ p : ℝ, F p) := by
    calc (∫ p : ℝ, F p) = ∫ p : ℝ, F (-p) := hint_neg.symm
      _ = ∫ p : ℝ, starRingEnd ℂ (F p) := by congr 1 with p; exact hsymm p
      _ = starRingEnd ℂ (∫ p : ℝ, F p) := integral_conj
  have him_int : (∫ p : ℝ, F p).im = 0 := by
    have h := congrArg Complex.im hint_conj
    simp at h
    linarith
  rw [mellinDeconvEstimator_def]
  change ((2 * Real.pi : ℂ)⁻¹ * ∫ p : ℝ, F p).im = 0
  have hpi_re : ((2 * Real.pi : ℂ)⁻¹).im = 0 := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_inv, Complex.ofReal_im]
  rw [Complex.mul_im, hpi_re, him_int]
  ring

/-- Kernel-sum representation of the Mellin deconvolution estimator (`eq:511`–`eq:512`):
$\widehat{f}_n(x) = \frac{1}{n x} \sum_{j=0}^{n-1} \frac{1}{b_n}
W_{b_n}\left(\frac{\ln x - \ln Y_j}{b_n}\right)$. -/
theorem mellinDeconvEstimator_eq_sum_deconvKernel {Ω : Type*} (K g : ℝ → ℝ) {b : ℝ} (hb : 0 < b)
    (hint : Integrable (fun p : ℝ ↦ kernelFourier K (p * b) / mellinOne g p) volume)
    (Y : ℕ → Ω → ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) {ω : Ω} (hY : ∀ j < n, 0 < Y j ω) :
    mellinDeconvEstimator K g b Y n x ω =
      ((n : ℂ) * (x : ℂ))⁻¹ *
        ∑ j ∈ Finset.range n, (b : ℂ)⁻¹ *
          deconvKernel K g b ((Real.log x - Real.log (Y j ω)) / b) := by
  rw [mellinDeconvEstimator_def]
  have h_integrand : ∀ p : ℝ,
      (x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I) *
        (kernelFourier K (p * b) / mellinOne g p) *
        ((n : ℂ)⁻¹ * ∑ j ∈ Finset.range n, (Y j ω : ℂ) ^ ((p : ℂ) * I)) =
      ((n : ℂ) * (x : ℂ))⁻¹ *
        ∑ j ∈ Finset.range n,
          Complex.exp
              (-I * ((p * b : ℝ) : ℂ) * (((Real.log x - Real.log (Y j ω)) / b : ℝ) : ℂ)) *
            (kernelFourier K (p * b) / mellinOne g p) := by
    intro p
    have hx_split : (x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I) =
        (x : ℂ)⁻¹ * Complex.exp (-I * (p : ℂ) * (Real.log x : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
        ← Complex.ofReal_log hx.le]
      have hsub : (Real.log x : ℂ) * (-(1 : ℂ) - (p : ℂ) * I) =
          -(Real.log x : ℂ) + (-I * (p : ℂ) * (Real.log x : ℂ)) := by ring
      rw [hsub, Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hx]
    rw [hx_split, Finset.mul_sum]
    have h_move : ∀ j ∈ Finset.range n,
        (x : ℂ)⁻¹ * Complex.exp (-I * (p : ℂ) * (Real.log x : ℂ)) *
          (kernelFourier K (p * b) / mellinOne g p) *
          ((n : ℂ)⁻¹ * (Y j ω : ℂ) ^ ((p : ℂ) * I)) =
        ((n : ℂ) * (x : ℂ))⁻¹ *
          (Complex.exp
              (-I * ((p * b : ℝ) : ℂ) * (((Real.log x - Real.log (Y j ω)) / b : ℝ) : ℂ)) *
            (kernelFourier K (p * b) / mellinOne g p)) := by
      intro j hj
      have hYj : 0 < Y j ω := hY j (Finset.mem_range.mp hj)
      have hy_pow : (Y j ω : ℂ) ^ ((p : ℂ) * I) =
          Complex.exp (I * (p : ℂ) * (Real.log (Y j ω) : ℂ)) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hYj.ne'),
          ← Complex.ofReal_log hYj.le]
        congr 1; ring
      rw [hy_pow]
      have hexp_comb :
          Complex.exp (-I * (p : ℂ) * (Real.log x : ℂ)) *
            Complex.exp (I * (p : ℂ) * (Real.log (Y j ω) : ℂ)) =
          Complex.exp (-I * ((p * b : ℝ) : ℂ) *
            (((Real.log x - Real.log (Y j ω)) / b : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        field_simp [hb.ne']
        ring
      calc (x : ℂ)⁻¹ * Complex.exp (-I * (p : ℂ) * (Real.log x : ℂ)) *
            (kernelFourier K (p * b) / mellinOne g p) *
            ((n : ℂ)⁻¹ * Complex.exp (I * (p : ℂ) * (Real.log (Y j ω) : ℂ)))
          = ((n : ℂ) * (x : ℂ))⁻¹ *
              ((Complex.exp (-I * (p : ℂ) * (Real.log x : ℂ)) *
                Complex.exp (I * (p : ℂ) * (Real.log (Y j ω) : ℂ))) *
                (kernelFourier K (p * b) / mellinOne g p)) := by
            rw [mul_inv]; ring
        _ = ((n : ℂ) * (x : ℂ))⁻¹ *
              (Complex.exp (-I * ((p * b : ℝ) : ℂ) *
                (((Real.log x - Real.log (Y j ω)) / b : ℝ) : ℂ)) *
                (kernelFourier K (p * b) / mellinOne g p)) := by
            rw [hexp_comb]
    calc (x : ℂ)⁻¹ * Complex.exp (-I * (p : ℂ) * (Real.log x : ℂ)) *
          (kernelFourier K (p * b) / mellinOne g p) *
          ∑ j ∈ Finset.range n, (n : ℂ)⁻¹ * (Y j ω : ℂ) ^ ((p : ℂ) * I)
        = ∑ j ∈ Finset.range n,
            (x : ℂ)⁻¹ * Complex.exp (-I * (p : ℂ) * (Real.log x : ℂ)) *
              (kernelFourier K (p * b) / mellinOne g p) *
              ((n : ℂ)⁻¹ * (Y j ω : ℂ) ^ ((p : ℂ) * I)) := by
          rw [Finset.mul_sum]
      _ = ∑ j ∈ Finset.range n,
            ((n : ℂ) * (x : ℂ))⁻¹ *
              (Complex.exp (-I * ((p * b : ℝ) : ℂ) *
                (((Real.log x - Real.log (Y j ω)) / b : ℝ) : ℂ)) *
                (kernelFourier K (p * b) / mellinOne g p)) :=
          Finset.sum_congr rfl h_move
      _ = ((n : ℂ) * (x : ℂ))⁻¹ *
            ∑ j ∈ Finset.range n,
              Complex.exp (-I * ((p * b : ℝ) : ℂ) *
                (((Real.log x - Real.log (Y j ω)) / b : ℝ) : ℂ)) *
                (kernelFourier K (p * b) / mellinOne g p) := by
          rw [Finset.mul_sum]
  have hint_all : ∀ j ∈ Finset.range n,
      Integrable (fun p : ℝ ↦
        Complex.exp
            (-I * ((p * b : ℝ) : ℂ) * (((Real.log x - Real.log (Y j ω)) / b : ℝ) : ℂ)) *
          (kernelFourier K (p * b) / mellinOne g p)) volume := by
    intro j _
    have hcont : Continuous fun p : ℝ ↦
        Complex.exp (-I * ((p * b : ℝ) : ℂ) *
          (((Real.log x - Real.log (Y j ω)) / b : ℝ) : ℂ)) := by fun_prop
    refine hint.norm.mono'
      (hcont.aestronglyMeasurable.mul hint.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul, Complex.norm_exp]
    have hre : (-I * ((p * b : ℝ) : ℂ) *
        (((Real.log x - Real.log (Y j ω)) / b : ℝ) : ℂ)).re = 0 := by simp
    rw [hre, Real.exp_zero, one_mul]
  have heq_fn :
      (fun p : ℝ ↦
        (x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I) *
          (kernelFourier K (p * b) / mellinOne g p) *
          ((n : ℂ)⁻¹ * ∑ j ∈ Finset.range n, (Y j ω : ℂ) ^ ((p : ℂ) * I))) =
      fun p : ℝ ↦
        ((n : ℂ) * (x : ℂ))⁻¹ *
          ∑ j ∈ Finset.range n,
            Complex.exp
                (-I * ((p * b : ℝ) : ℂ) * (((Real.log x - Real.log (Y j ω)) / b : ℝ) : ℂ)) *
              (kernelFourier K (p * b) / mellinOne g p) :=
    funext h_integrand
  rw [heq_fn, integral_const_mul, integral_finset_sum_helper _ _ hint_all]
  have h_scale : ∀ j ∈ Finset.range n,
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ p : ℝ, Complex.exp (-I * ((p * b : ℝ) : ℂ) *
          (((Real.log x - Real.log (Y j ω)) / b : ℝ) : ℂ)) *
            (kernelFourier K (p * b) / mellinOne g p) =
      (b : ℂ)⁻¹ * deconvKernel K g b ((Real.log x - Real.log (Y j ω)) / b) := by
    intro j _
    let H : ℝ → ℂ := fun q ↦
      Complex.exp (-I * (q : ℂ) * (((Real.log x - Real.log (Y j ω)) / b : ℝ) : ℂ)) *
        (kernelFourier K q / mellinOne g (q / b))
    have hcomp : (∫ p : ℝ, H (p * b)) = (∫ p : ℝ, H (b * p)) := by
      congr 1 with p; simp [mul_comm]
    have h_eq_H : (∫ p : ℝ, Complex.exp (-I * ((p * b : ℝ) : ℂ) *
          (((Real.log x - Real.log (Y j ω)) / b : ℝ) : ℂ)) *
            (kernelFourier K (p * b) / mellinOne g p)) = ∫ p : ℝ, H (p * b) := by
      congr 1 with p
      have hpb : p * b / b = p := mul_div_cancel_right₀ p hb.ne'
      simp only [H]
      rw [hpb]
    rw [h_eq_H, hcomp, Measure.integral_comp_mul_left H b, abs_inv, abs_of_pos hb,
      Complex.real_smul, Complex.ofReal_inv, deconvKernel_def]
    change (2 * Real.pi : ℂ)⁻¹ * ((b : ℂ)⁻¹ * ∫ q : ℝ, H q) =
      (b : ℂ)⁻¹ * ((2 * Real.pi : ℂ)⁻¹ * ∫ q : ℝ, H q)
    ring
  calc (2 * Real.pi : ℂ)⁻¹ *
        (((n : ℂ) * (x : ℂ))⁻¹ *
          ∑ j ∈ Finset.range n,
            ∫ p : ℝ, Complex.exp (-I * ((p * b : ℝ) : ℂ) *
              (((Real.log x - Real.log (Y j ω)) / b : ℝ) : ℂ)) *
                (kernelFourier K (p * b) / mellinOne g p))
      = ((n : ℂ) * (x : ℂ))⁻¹ *
          ∑ j ∈ Finset.range n,
            (2 * Real.pi : ℂ)⁻¹ *
              ∫ p : ℝ, Complex.exp (-I * ((p * b : ℝ) : ℂ) *
                (((Real.log x - Real.log (Y j ω)) / b : ℝ) : ℂ)) *
                  (kernelFourier K (p * b) / mellinOne g p) := by
        rw [← mul_assoc, mul_comm (2 * Real.pi : ℂ)⁻¹, mul_assoc, Finset.mul_sum]
    _ = ((n : ℂ) * (x : ℂ))⁻¹ *
          ∑ j ∈ Finset.range n, (b : ℂ)⁻¹ *
            deconvKernel K g b ((Real.log x - Real.log (Y j ω)) / b) := by
        congr 1
        exact Finset.sum_congr rfl h_scale

end Papers.arxiv_2403_13410
