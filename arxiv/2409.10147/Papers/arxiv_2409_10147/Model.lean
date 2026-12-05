module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan R. Potts, "Aggregation-diffusion
   in heterogeneous environments", arXiv:2409.10147 (v1), https://arxiv.org/abs/2409.10147v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convolution
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import TauCeti.Probability.Distributions.Laplace.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Fourier.ExpNegAbs

/-!
# Aggregation-Diffusion Models in Heterogeneous Environments

Formalizes the 1D aggregation-diffusion PDE models, non-local convolution operators, Laplace and
top-hat interaction kernels, periodic Fourier resource landscapes, non-dimensionalisation maps,
and the Laplace kernel Green's operator identity from Section 2 and Appendix A of
Jonathan R. Potts, "Aggregation-diffusion in heterogeneous environments" (`arXiv:2409.10147v1`).

## Main declarations

- `laplaceKernel` and `topHatKernel`: symmetric non-local interaction kernels $K_m$ and
  $\mathcal{K}_\delta$.
- `nonlocalConv`: spatial convolution $(K \ast u)(x) = \int_{-\infty}^\infty K(z) u(x + z)\,dz$.
- `fourierLandscape` and `periodicFourierLandscape`: Fourier series expansions of $A(x)$.
- `IsGeneralAggDiffSol`, `IsQuadDiffAggDiffSol`, `IsFourthOrderAggDiffSol`,
  `IsNondimLaplaceSol`, and `IsNondimFourthOrderSol`: dimensional and dimensionless PDE models.
- `laplaceConv_green_identity`: pointwise Green's identity
  $(m^2 - \frac{\mathrm{d}^2}{\mathrm{d}x^2})(K_m \ast u) = m^2 u$.
- `laplaceConv_cos` and `laplaceConv_sin`: exact Laplace convolution of trigonometric modes.

## Source correspondence

- `adh_potts.tex`, Section 2 (`sec:model`, lines 138–201):
  Equations (`eq:aggdiff_gen`), (`eq:conv`), (`eq:aggdiff`), (`eq:approx`), (`eq:adfo`),
  (`eq:ax`), (`eq:nondim`), (`eq:aggdiffnd`), (`eq:adfond`), (`eq:axnd`), (`eq:p`).
- Section 3 (`sec:ssem`, lines 230–284): Equations (`eq:aggdiff_ssl`), (`eq:lap_loc`),
  (`eq:aggdiff_ss`), (`eq:adfo_ss`).
- Section 5 (`sec:num`, lines 456–460): Equation (`eq:th`).
- Appendix A (`sec:AppA`, lines 574–611): Equations (`eq:r1`), (`eq:kmcos1`)–(`eq:kmsin2`).

## Formalization Notes

- In Appendix A (`eq:kmcos2`, `eq:kmsin2`, lines 608–610), the right-hand sides are printed with
  argument $n \pi x$ instead of $x \pi / r_1$. `laplaceConv_cos_div_r1` and
  `laplaceConv_sin_div_r1` state and prove the corrected identities with argument $x \pi / r_1$.
-/

namespace Papers.arxiv_2409_10147

open MeasureTheory Set

public section

/-! ### Non-local Kernels and Spatial Convolution -/

/-- The symmetric Laplace interaction kernel $K_m(x) = \frac{m}{2} e^{-m|x|}$, defined via
`TauCeti.Probability.laplacePDFReal 0 m⁻¹ x`. -/
noncomputable def laplaceKernel (m x : ℝ) : ℝ :=
  TauCeti.Probability.laplacePDFReal 0 m⁻¹ x

theorem laplaceKernel_def (m x : ℝ) :
    laplaceKernel m x = TauCeti.Probability.laplacePDFReal 0 m⁻¹ x := by
  unfold laplaceKernel
  rfl

/-- Explicit formula $K_m(x) = \frac{m}{2} e^{-m|x|}$ for $m > 0$. -/
theorem laplaceKernel_eq_of_pos {m : ℝ} (hm : 0 < m) (x : ℝ) :
    laplaceKernel m x = (m / 2) * Real.exp (-m * |x|) := by
  rw [laplaceKernel_def, TauCeti.Probability.laplacePDFReal_of_pos (inv_pos.mpr hm)]
  simp only [sub_zero, div_inv_eq_mul, mul_inv_rev, inv_inv]
  ring_nf

/-- Non-negativity of the Laplace kernel. -/
theorem laplaceKernel_nonneg (m x : ℝ) : 0 ≤ laplaceKernel m x :=
  TauCeti.Probability.laplacePDFReal_nonneg 0 m⁻¹ x

/-- Symmetry $K_m(-x) = K_m(x)$ of the Laplace kernel. -/
theorem laplaceKernel_neg (m x : ℝ) : laplaceKernel m (-x) = laplaceKernel m x := by
  by_cases hm : 0 < m
  · simp [laplaceKernel_eq_of_pos hm]
  · rw [laplaceKernel_def, laplaceKernel_def,
      TauCeti.Probability.laplacePDFReal_of_nonpos (inv_nonpos.mpr (not_lt.mp hm)),
      TauCeti.Probability.laplacePDFReal_of_nonpos (inv_nonpos.mpr (not_lt.mp hm))]

/-- Integrability of the Laplace kernel on $\mathbb{R}$. -/
theorem integrable_laplaceKernel (m : ℝ) : Integrable (laplaceKernel m) :=
  TauCeti.Probability.integrable_laplacePDFReal 0

/-- Unit total mass $\int_{-\infty}^\infty K_m(x)\,dx = 1$ for $m > 0$. -/
@[simp]
theorem integral_laplaceKernel {m : ℝ} (hm : 0 < m) : ∫ x, laplaceKernel m x = 1 :=
  TauCeti.Probability.integral_laplacePDFReal (inv_pos.mpr hm) 0

/-- Variance $\sigma^2 = 2 / m^2$ of the Laplace distribution with rate $m > 0$. -/
theorem variance_laplaceKernel {m : ℝ} (hm : 0 < m) :
    ProbabilityTheory.variance id (TauCeti.Probability.laplaceMeasure 0 m⁻¹) = 2 / m ^ 2 := by
  rw [TauCeti.Probability.variance_id_laplaceMeasure (inv_pos.mpr hm) 0]
  ring

/-- The top-hat interaction kernel
$\mathcal{K}_\delta(x) = \frac{1}{2\delta}\mathbf{1}_{|x|<\delta}$ from Equation (`eq:th`). -/
noncomputable def topHatKernel (δ x : ℝ) : ℝ :=
  if |x| < δ then (2 * δ)⁻¹ else 0

theorem topHatKernel_def (δ x : ℝ) :
    topHatKernel δ x = if |x| < δ then (2 * δ)⁻¹ else 0 := by
  unfold topHatKernel
  rfl

/-- Symmetry $\mathcal{K}_\delta(-x) = \mathcal{K}_\delta(x)$ of the top-hat kernel. -/
theorem topHatKernel_neg (δ x : ℝ) : topHatKernel δ (-x) = topHatKernel δ x := by
  simp [topHatKernel_def]

/-- Non-negativity of the top-hat kernel for $\delta > 0$. -/
theorem topHatKernel_nonneg {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : 0 ≤ topHatKernel δ x := by
  rw [topHatKernel_def]
  split_ifs
  · positivity
  · exact le_rfl

/-- Unit integral $\int_{-\infty}^\infty \mathcal{K}_\delta(x)\,dx = 1$ for $\delta > 0$. -/
@[simp]
theorem integral_topHatKernel {δ : ℝ} (hδ : 0 < δ) : ∫ x, topHatKernel δ x = 1 := by
  have hfn : topHatKernel δ = (Ioo (-δ) δ).indicator (fun _ ↦ (2 * δ)⁻¹) := by
    ext x
    rw [topHatKernel_def, Set.indicator_apply]
    have hx : x ∈ Ioo (-δ) δ ↔ |x| < δ := by simp [abs_lt]
    by_cases h : |x| < δ
    · simp [h, hx.mpr h]
    · simp [h, mt hx.mp h]
  rw [hfn, integral_indicator measurableSet_Ioo, setIntegral_const, Measure.real,
    Real.volume_Ioo]
  have h2δ : 0 < δ - -δ := by linarith
  rw [ENNReal.toReal_ofReal h2δ.le, smul_eq_mul]
  field_simp [hδ.ne']
  ring

/-- Spatial convolution $(K \ast u)(x)$ defined via Mathlib's `MeasureTheory.convolution`. -/
noncomputable def nonlocalConv (K u : ℝ → ℝ) (x : ℝ) : ℝ :=
  convolution K u (ContinuousLinearMap.mul ℝ ℝ) volume x

theorem nonlocalConv_def (K u : ℝ → ℝ) (x : ℝ) :
    nonlocalConv K u x = convolution K u (ContinuousLinearMap.mul ℝ ℝ) volume x := by
  unfold nonlocalConv
  rfl

/-- Standard integral form $(K \ast u)(x) = \int_{-\infty}^\infty K(x - y) u(y)\,dy$. -/
theorem nonlocalConv_eq_integral (K u : ℝ → ℝ) (x : ℝ) :
    nonlocalConv K u x = ∫ y, K (x - y) * u y := by
  rw [nonlocalConv_def, convolution_def]
  have hsub : (∫ t, K t * u (x - t)) = ∫ y, K (x - y) * u y := by
    simpa using integral_sub_left_eq_self (fun y ↦ K (x - y) * u y) (μ := volume) x
  rw [← hsub]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp [ContinuousLinearMap.mul_apply']

/-- Shifted integral form $(K \ast u)(x) = \int_{-\infty}^\infty K(z) u(x + z)\,dz$ for symmetric
kernels $K(-z) = K(z)$, matching Equation (`eq:conv`). -/
theorem nonlocalConv_eq_integral_add {K : ℝ → ℝ} (hK : ∀ z, K (-z) = K z) (u : ℝ → ℝ) (x : ℝ) :
    nonlocalConv K u x = ∫ z, K z * u (x + z) := by
  rw [nonlocalConv_eq_integral]
  have h1 : (∫ y, K (x - y) * u y) = ∫ z, K (x - (x + z)) * u (x + z) := by
    simpa using (integral_add_left_eq_self (fun y ↦ K (x - y) * u y) x).symm
  rw [h1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  have hsub : x - (x + z) = -z := by ring
  rw [hsub, hK z]

/-! ### Periodic Fourier Resource Landscapes and Total Mass -/

/-- Periodic Fourier expansion of the environmental landscape $A(x)$ on $[-L, L]$ from
Equation (`eq:ax`). -/
noncomputable def periodicFourierLandscape (L a₀ : ℝ) (a b : ℕ → ℝ) (x : ℝ) : ℝ :=
  a₀ + ∑' n : ℕ,
    (a (n + 1) * Real.cos ((n + 1 : ℝ) * Real.pi * x / L) +
     b (n + 1) * Real.sin ((n + 1 : ℝ) * Real.pi * x / L))

theorem periodicFourierLandscape_def (L a₀ : ℝ) (a b : ℕ → ℝ) (x : ℝ) :
    periodicFourierLandscape L a₀ a b x =
      a₀ + ∑' n : ℕ,
        (a (n + 1) * Real.cos ((n + 1 : ℝ) * Real.pi * x / L) +
         b (n + 1) * Real.sin ((n + 1 : ℝ) * Real.pi * x / L)) := by
  unfold periodicFourierLandscape
  rfl

/-- Dimensionless periodic Fourier expansion of $A(x)$ on $[-1, 1]$ from Equation (`eq:axnd`). -/
noncomputable def fourierLandscape (a₀ : ℝ) (a b : ℕ → ℝ) (x : ℝ) : ℝ :=
  a₀ + ∑' n : ℕ,
    (a (n + 1) * Real.cos ((n + 1 : ℝ) * Real.pi * x) +
     b (n + 1) * Real.sin ((n + 1 : ℝ) * Real.pi * x))

theorem fourierLandscape_def (a₀ : ℝ) (a b : ℕ → ℝ) (x : ℝ) :
    fourierLandscape a₀ a b x =
      a₀ + ∑' n : ℕ,
        (a (n + 1) * Real.cos ((n + 1 : ℝ) * Real.pi * x) +
         b (n + 1) * Real.sin ((n + 1 : ℝ) * Real.pi * x)) := by
  unfold fourierLandscape
  rfl

/-- At $L = 1$, `periodicFourierLandscape` reduces to `fourierLandscape`. -/
@[simp]
theorem periodicFourierLandscape_one (a₀ : ℝ) (a b : ℕ → ℝ) (x : ℝ) :
    periodicFourierLandscape 1 a₀ a b x = fourierLandscape a₀ a b x := by
  simp [periodicFourierLandscape_def, fourierLandscape_def]

/-- Total population mass $p = \int_{-\infty}^\infty u(x)\,dx$ from Equation (`eq:p`). -/
noncomputable def totalMass (u : ℝ → ℝ) : ℝ :=
  ∫ x, u x

theorem totalMass_def (u : ℝ → ℝ) : totalMass u = ∫ x, u x := by
  unfold totalMass
  rfl

private lemma one_le_mode_freq (n : ℕ) : (1 : ℝ) ≤ ((n : ℝ) + 1) * Real.pi := by
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpi : (1 : ℝ) ≤ Real.pi := le_trans (by norm_num) Real.two_le_pi
  nlinarith

private lemma hasDerivAt_fourier_mode (c s ω y : ℝ) :
    HasDerivAt (fun z ↦ c * Real.cos (ω * z) + s * Real.sin (ω * z))
      (ω * (-c * Real.sin (ω * y) + s * Real.cos (ω * y))) y := by
  have hlin : HasDerivAt (fun z ↦ ω * z) ω y := by
    simpa using (hasDerivAt_id y).const_mul ω
  have hc : HasDerivAt (fun z ↦ c * Real.cos (ω * z)) (c * (-Real.sin (ω * y) * ω)) y :=
    ((Real.hasDerivAt_cos (ω * y)).comp y hlin).const_mul c
  have hs : HasDerivAt (fun z ↦ s * Real.sin (ω * z)) (s * (Real.cos (ω * y) * ω)) y :=
    ((Real.hasDerivAt_sin (ω * y)).comp y hlin).const_mul s
  have hsum := hc.add hs
  have hval : c * (-Real.sin (ω * y) * ω) + s * (Real.cos (ω * y) * ω) =
      ω * (-c * Real.sin (ω * y) + s * Real.cos (ω * y)) := by ring
  rwa [hval] at hsum

private lemma hasDerivAt_fourier_mode_deriv (c s ω y : ℝ) :
    HasDerivAt (fun z ↦ ω * (-c * Real.sin (ω * z) + s * Real.cos (ω * z)))
      (-ω ^ 2 * (c * Real.cos (ω * y) + s * Real.sin (ω * y))) y := by
  have hlin : HasDerivAt (fun z ↦ ω * z) ω y := by
    simpa using (hasDerivAt_id y).const_mul ω
  have hs : HasDerivAt (fun z ↦ -c * Real.sin (ω * z)) (-c * (Real.cos (ω * y) * ω)) y :=
    ((Real.hasDerivAt_sin (ω * y)).comp y hlin).const_mul (-c)
  have hc : HasDerivAt (fun z ↦ s * Real.cos (ω * z)) (s * (-Real.sin (ω * y) * ω)) y :=
    ((Real.hasDerivAt_cos (ω * y)).comp y hlin).const_mul s
  have hprod := (hs.add hc).const_mul ω
  have hval : ω * (-c * (Real.cos (ω * y) * ω) + s * (-Real.sin (ω * y) * ω)) =
      -ω ^ 2 * (c * Real.cos (ω * y) + s * Real.sin (ω * y)) := by ring
  rwa [hval] at hprod

private lemma norm_fourier_mode_deriv_le (c s ω y : ℝ) (hω : 0 ≤ ω) :
    ‖ω * (-c * Real.sin (ω * y) + s * Real.cos (ω * y))‖ ≤ ω * (|c| + |s|) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hω]
  refine mul_le_mul_of_nonneg_left ?_ hω
  calc |-c * Real.sin (ω * y) + s * Real.cos (ω * y)|
      ≤ |-c * Real.sin (ω * y)| + |s * Real.cos (ω * y)| := abs_add_le _ _
    _ = |c| * |Real.sin (ω * y)| + |s| * |Real.cos (ω * y)| := by
        rw [abs_mul, abs_neg, abs_mul]
    _ ≤ |c| * 1 + |s| * 1 := by
        gcongr
        · exact Real.abs_sin_le_one _
        · exact Real.abs_cos_le_one _
    _ = |c| + |s| := by ring

private lemma norm_fourier_mode_second_le (c s ω y : ℝ) :
    ‖-ω ^ 2 * (c * Real.cos (ω * y) + s * Real.sin (ω * y))‖ ≤ ω ^ 2 * (|c| + |s|) := by
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_sq]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  calc |c * Real.cos (ω * y) + s * Real.sin (ω * y)|
      ≤ |c * Real.cos (ω * y)| + |s * Real.sin (ω * y)| := abs_add_le _ _
    _ = |c| * |Real.cos (ω * y)| + |s| * |Real.sin (ω * y)| := by rw [abs_mul, abs_mul]
    _ ≤ |c| * 1 + |s| * 1 := by
        gcongr
        · exact Real.abs_cos_le_one _
        · exact Real.abs_sin_le_one _
    _ = |c| + |s| := by ring

/-- Second derivative of the dimensionless Fourier landscape `fourierLandscape`. -/
theorem iteratedDeriv_two_fourierLandscape {a₀ : ℝ} {a b : ℕ → ℝ}
    (hsum : Summable (fun n : ℕ ↦
      ((n + 1 : ℝ) * Real.pi) ^ 2 * (|a (n + 1)| + |b (n + 1)|))) (x : ℝ) :
    iteratedDeriv 2 (fourierLandscape a₀ a b) x =
      ∑' n : ℕ, -((n + 1 : ℝ) * Real.pi) ^ 2 *
        (a (n + 1) * Real.cos ((n + 1 : ℝ) * Real.pi * x) +
         b (n + 1) * Real.sin ((n + 1 : ℝ) * Real.pi * x)) := by
  have hu₁ : Summable (fun n : ℕ ↦
      ((n + 1 : ℝ) * Real.pi) * (|a (n + 1)| + |b (n + 1)|)) := by
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hsum
    have h1 := one_le_mode_freq n
    have hnn : 0 ≤ |a (n + 1)| + |b (n + 1)| := by positivity
    have hsq : ((n + 1 : ℝ) * Real.pi) ≤ ((n + 1 : ℝ) * Real.pi) ^ 2 := by
      rw [sq]
      exact le_mul_of_one_le_left (by linarith) h1
    exact mul_le_mul_of_nonneg_right hsq hnn
  have hg0 : Summable (fun n : ℕ ↦
      a (n + 1) * Real.cos ((n + 1 : ℝ) * Real.pi * 0) +
      b (n + 1) * Real.sin ((n + 1 : ℝ) * Real.pi * 0)) := by
    refine Summable.of_norm_bounded hu₁ fun n ↦ ?_
    have h1 := one_le_mode_freq n
    simp only [mul_zero, Real.cos_zero, mul_one, Real.sin_zero, add_zero, Real.norm_eq_abs]
    have hab : |a (n + 1)| ≤ |a (n + 1)| + |b (n + 1)| := le_add_of_nonneg_right (abs_nonneg _)
    exact le_trans hab (le_mul_of_one_le_left (by positivity) h1)
  have hd1 : ∀ y : ℝ, HasDerivAt (fourierLandscape a₀ a b)
      (∑' n : ℕ, ((n + 1 : ℝ) * Real.pi) *
        (-a (n + 1) * Real.sin ((n + 1 : ℝ) * Real.pi * y) +
         b (n + 1) * Real.cos ((n + 1 : ℝ) * Real.pi * y))) y := by
    intro y
    have hts := hasDerivAt_tsum hu₁
      (fun n z ↦ hasDerivAt_fourier_mode (a (n + 1)) (b (n + 1)) ((n + 1 : ℝ) * Real.pi) z)
      (fun n z ↦ norm_fourier_mode_deriv_le (a (n + 1)) (b (n + 1))
        ((n + 1 : ℝ) * Real.pi) z (by linarith [one_le_mode_freq n]))
      hg0 y
    have hfun : fourierLandscape a₀ a b = fun z ↦ a₀ + ∑' n : ℕ,
        (a (n + 1) * Real.cos ((n + 1 : ℝ) * Real.pi * z) +
         b (n + 1) * Real.sin ((n + 1 : ℝ) * Real.pi * z)) :=
      funext fun z ↦ fourierLandscape_def a₀ a b z
    rw [hfun]
    exact hts.const_add a₀
  have hg'0 : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) * Real.pi) *
      (-a (n + 1) * Real.sin ((n + 1 : ℝ) * Real.pi * 0) +
       b (n + 1) * Real.cos ((n + 1 : ℝ) * Real.pi * 0))) := by
    refine Summable.of_norm_bounded hu₁ fun n ↦ ?_
    have h1 := one_le_mode_freq n
    simp only [mul_zero, Real.sin_zero, mul_one, Real.cos_zero, zero_add,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith : 0 ≤ ((n + 1 : ℝ) * Real.pi))]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) (by linarith)
  have hd2 := hasDerivAt_tsum hsum
    (fun n z ↦ hasDerivAt_fourier_mode_deriv (a (n + 1)) (b (n + 1)) ((n + 1 : ℝ) * Real.pi) z)
    (fun n z ↦ norm_fourier_mode_second_le (a (n + 1)) (b (n + 1)) ((n + 1 : ℝ) * Real.pi) z)
    hg'0 x
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have heq : deriv (fourierLandscape a₀ a b) = fun y ↦ ∑' n : ℕ, ((n + 1 : ℝ) * Real.pi) *
      (-a (n + 1) * Real.sin ((n + 1 : ℝ) * Real.pi * y) +
       b (n + 1) * Real.cos ((n + 1 : ℝ) * Real.pi * y)) :=
    funext fun y ↦ (hd1 y).deriv
  rw [heq]
  exact hd2.deriv

/-! ### Aggregation-Diffusion PDE Models and Non-dimensionalisation -/

/-- General 1D aggregation-diffusion PDE (`eq:aggdiff_gen`) with diffusion exponent $k > 0$:
$\partial_t u = \frac{D}{k} \partial_x^2(u^k) -
\partial_x[u(\gamma \partial_x(K \ast u) + \partial_x A)]$. -/
def IsGeneralAggDiffSol (D γ : ℝ) (k : ℕ) (K A : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    deriv (fun s ↦ u x s) t =
      (D / (k : ℝ)) * iteratedDeriv 2 (fun y ↦ (u y t) ^ k) x -
      deriv (fun y ↦ u y t *
        (γ * deriv (nonlocalConv K (fun z ↦ u z t)) y + deriv A y)) x

theorem isGeneralAggDiffSol_iff (D γ : ℝ) (k : ℕ) (K A : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsGeneralAggDiffSol D γ k K A u ↔
      ∀ x t : ℝ,
        deriv (fun s ↦ u x s) t =
          (D / (k : ℝ)) * iteratedDeriv 2 (fun y ↦ (u y t) ^ k) x -
          deriv (fun y ↦ u y t *
            (γ * deriv (nonlocalConv K (fun z ↦ u z t)) y + deriv A y)) x :=
  Iff.rfl

/-- Quadratic-diffusion ($k = 2$) aggregation-diffusion PDE (`eq:aggdiff`):
$\partial_t u = \partial_x[u(D \partial_x u - \gamma \partial_x(K \ast u) - \partial_x A)]$. -/
def IsQuadDiffAggDiffSol (D γ : ℝ) (K A : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    deriv (fun s ↦ u x s) t =
      deriv (fun y ↦ u y t *
        (D * deriv (fun z ↦ u z t) y -
         γ * deriv (nonlocalConv K (fun z ↦ u z t)) y - deriv A y)) x

theorem isQuadDiffAggDiffSol_iff (D γ : ℝ) (K A : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsQuadDiffAggDiffSol D γ K A u ↔
      ∀ x t : ℝ,
        deriv (fun s ↦ u x s) t =
          deriv (fun y ↦ u y t *
            (D * deriv (fun z ↦ u z t) y -
             γ * deriv (nonlocalConv K (fun z ↦ u z t)) y - deriv A y)) x :=
  Iff.rfl

/-- Equivalence of `IsGeneralAggDiffSol` at $k = 2$ and `IsQuadDiffAggDiffSol` for smooth
solutions, using $\frac{D}{2} \partial_x^2(u^2) = \partial_x(u D \partial_x u)$. -/
theorem isGeneralAggDiffSol_two_iff_isQuadDiffAggDiffSol
    {D γ : ℝ} {K A : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ∀ t, ContDiff ℝ 2 (fun y ↦ u y t))
    (hflux : ∀ t, Differentiable ℝ (fun y ↦ u y t *
      (γ * deriv (nonlocalConv K (fun z ↦ u z t)) y + deriv A y))) :
    IsGeneralAggDiffSol D γ 2 K A u ↔ IsQuadDiffAggDiffSol D γ K A u := by
  have hid : ∀ t x,
      (D / (2 : ℕ)) * iteratedDeriv 2 (fun y ↦ (u y t) ^ 2) x -
      deriv (fun y ↦ u y t * (γ * deriv (nonlocalConv K (fun z ↦ u z t)) y + deriv A y)) x =
      deriv (fun y ↦ u y t *
        (D * deriv (fun z ↦ u z t) y -
         γ * deriv (nonlocalConv K (fun z ↦ u z t)) y - deriv A y)) x := by
    intro t x
    have hu1 : Differentiable ℝ (fun y ↦ u y t) := (hu t).differentiable (by decide)
    have hu2 : Differentiable ℝ (deriv (fun y ↦ u y t)) := by
      have h2 : ContDiff ℝ (1 + 1 : WithTop ℕ∞) (fun y ↦ u y t) := hu t
      exact (contDiff_succ_iff_deriv.mp h2).2.2.differentiable (by decide)
    have hsq1 : deriv (fun y ↦ (u y t) ^ 2) = fun y ↦ 2 * u y t * deriv (fun z ↦ u z t) y := by
      ext y
      have hpow : (fun z ↦ (u z t) ^ 2) = (fun z ↦ u z t) * (fun z ↦ u z t) := by
        ext z
        exact sq (u z t)
      have hring : 2 * u y t * deriv (fun z ↦ u z t) y =
          deriv (fun z ↦ u z t) y * u y t + u y t * deriv (fun z ↦ u z t) y := by ring
      rw [hpow, hring]
      exact ((hu1 y).hasDerivAt.mul (hu1 y).hasDerivAt).deriv
    have hiter : iteratedDeriv 2 (fun y ↦ (u y t) ^ 2) x =
        deriv (fun y ↦ 2 * u y t * deriv (fun z ↦ u z t) y) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hsq1]
    have hdiff_ud : Differentiable ℝ (fun y ↦ u y t * (D * deriv (fun z ↦ u z t) y)) :=
      hu1.mul (hu2.const_mul D)
    have hsplit : (fun y ↦ u y t *
        (D * deriv (fun z ↦ u z t) y -
         γ * deriv (nonlocalConv K (fun z ↦ u z t)) y - deriv A y)) =
        (fun y ↦ u y t * (D * deriv (fun z ↦ u z t) y)) -
        (fun y ↦ u y t * (γ * deriv (nonlocalConv K (fun z ↦ u z t)) y + deriv A y)) := by
      ext y
      simp only [Pi.sub_apply]
      ring
    rw [hiter, hsplit, deriv_sub (hdiff_ud x) (hflux t x)]
    by_cases hD : D = 0
    · subst hD
      simp
    · have hscale : (fun y ↦ 2 * u y t * deriv (fun z ↦ u z t) y) =
          fun y ↦ (2 / D) * (u y t * (D * deriv (fun z ↦ u z t) y)) := by
        ext y
        field_simp [hD]
      rw [hscale, deriv_const_mul _ (hdiff_ud x)]
      simp only [Nat.cast_ofNat]
      field_simp [hD]
  exact ⟨fun h x t ↦ (hid t x) ▸ h x t, fun h x t ↦ (hid t x).symm ▸ h x t⟩

/-- Fourth-order Cahn–Hilliard-type local approximation (`eq:adfo`):
$\partial_t u = \partial_x[u((D - \gamma)\partial_x u -
\frac{\gamma\sigma^2}{2}\partial_x^3 u - \partial_x A)]$. -/
def IsFourthOrderAggDiffSol (D γ sigma : ℝ) (A : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    deriv (fun s ↦ u x s) t =
      deriv (fun y ↦ u y t *
        (D * deriv (fun z ↦ u z t) y -
         γ * deriv (fun z ↦ u z t) y -
         (γ * sigma ^ 2 / 2) * iteratedDeriv 3 (fun z ↦ u z t) y -
         deriv A y)) x

theorem isFourthOrderAggDiffSol_iff (D γ sigma : ℝ) (A : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsFourthOrderAggDiffSol D γ sigma A u ↔
      ∀ x t : ℝ,
        deriv (fun s ↦ u x s) t =
          deriv (fun y ↦ u y t *
            (D * deriv (fun z ↦ u z t) y -
             γ * deriv (fun z ↦ u z t) y -
             (γ * sigma ^ 2 / 2) * iteratedDeriv 3 (fun z ↦ u z t) y -
             deriv A y)) x :=
  Iff.rfl

/-- Non-dimensionalised Laplace aggregation-diffusion PDE (`eq:aggdiffnd`):
$\partial_t u = \partial_x(u \partial_x[u - \gamma(K_m \ast u) - A])$. -/
def IsNondimLaplaceSol (γ m : ℝ) (A : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    deriv (fun s ↦ u x s) t =
      deriv (fun y ↦ u y t *
        deriv (fun z ↦ u z t -
          γ * nonlocalConv (laplaceKernel m) (fun w ↦ u w t) z - A z) y) x

theorem isNondimLaplaceSol_iff (γ m : ℝ) (A : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsNondimLaplaceSol γ m A u ↔
      ∀ x t : ℝ,
        deriv (fun s ↦ u x s) t =
          deriv (fun y ↦ u y t *
            deriv (fun z ↦ u z t -
              γ * nonlocalConv (laplaceKernel m) (fun w ↦ u w t) z - A z) y) x :=
  Iff.rfl

/-- Non-dimensionalised fourth-order aggregation-diffusion PDE (`eq:adfond`):
$\partial_t u = \partial_x(u \partial_x[(1 - \gamma)u -
\frac{\gamma\sigma^2}{2}\partial_x^2 u - A])$. -/
def IsNondimFourthOrderSol (γ sigma : ℝ) (A : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    deriv (fun s ↦ u x s) t =
      deriv (fun y ↦ u y t *
        deriv (fun z ↦ (1 - γ) * u z t -
          (γ * sigma ^ 2 / 2) * iteratedDeriv 2 (fun w ↦ u w t) z - A z) y) x

theorem isNondimFourthOrderSol_iff (γ sigma : ℝ) (A : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsNondimFourthOrderSol γ sigma A u ↔
      ∀ x t : ℝ,
        deriv (fun s ↦ u x s) t =
          deriv (fun y ↦ u y t *
            deriv (fun z ↦ (1 - γ) * u z t -
              (γ * sigma ^ 2 / 2) * iteratedDeriv 2 (fun w ↦ u w t) z - A z) y) x :=
  Iff.rfl

/-- Steady-state equation (`eq:aggdiff_ssl`) for the non-dimensional Laplace model (`eq:aggdiffnd`):
$u_\ast \frac{\mathrm{d}}{\mathrm{d}x}[u_\ast - \gamma(K_m \ast u_\ast) - A] = C$. -/
def IsLaplaceSteadyState (γ m : ℝ) (A u : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ x : ℝ,
    u x * deriv (fun z ↦ u z - γ * nonlocalConv (laplaceKernel m) u z - A z) x = C

theorem isLaplaceSteadyState_iff (γ m : ℝ) (A u : ℝ → ℝ) :
    IsLaplaceSteadyState γ m A u ↔
      ∃ C : ℝ, ∀ x : ℝ,
        u x * deriv (fun z ↦ u z - γ * nonlocalConv (laplaceKernel m) u z - A z) x = C :=
  Iff.rfl

/-- Steady-state equation (`eq:adfo_ss`) for the non-dimensional fourth-order model (`eq:adfond`):
$u_\ast \frac{\mathrm{d}}{\mathrm{d}x}[(1 - \gamma)u_\ast -
\frac{\gamma\sigma^2}{2}u_\ast'' - A] = C$. -/
def IsFourthOrderSteadyState (γ sigma : ℝ) (A u : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ x : ℝ,
    u x * deriv (fun z ↦ (1 - γ) * u z -
      (γ * sigma ^ 2 / 2) * iteratedDeriv 2 u z - A z) x = C

theorem isFourthOrderSteadyState_iff (γ sigma : ℝ) (A u : ℝ → ℝ) :
    IsFourthOrderSteadyState γ sigma A u ↔
      ∃ C : ℝ, ∀ x : ℝ,
        u x * deriv (fun z ↦ (1 - γ) * u z -
          (γ * sigma ^ 2 / 2) * iteratedDeriv 2 u z - A z) x = C :=
  Iff.rfl

/-! ### Laplace Kernel Green's Operator Identity (`eq:lap_loc`) -/

private noncomputable def laplaceLeftAux (m : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Iic x, Real.exp (m * y) * u y

private noncomputable def laplaceRightAux (m : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Ioi x, Real.exp (-m * y) * u y

private lemma integrableOn_exp_mul_Iic {m : ℝ} (hm : 0 < m) {u : ℝ → ℝ} (hu : Integrable u)
    (b : ℝ) : IntegrableOn (fun y ↦ Real.exp (m * y) * u y) (Iic b) := by
  refine ((hu.norm.const_mul (Real.exp (m * b))).integrableOn).mono' ?_ ?_
  · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
      hu.aestronglyMeasurable.restrict)
  · filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy hm.le)) (abs_nonneg _)

private lemma integrableOn_exp_neg_mul_Ioi {m : ℝ} (hm : 0 < m) {u : ℝ → ℝ} (hu : Integrable u)
    (a : ℝ) : IntegrableOn (fun y ↦ Real.exp (-m * y) * u y) (Ioi a) := by
  refine ((hu.norm.const_mul (Real.exp (-m * a))).integrableOn).mono' ?_ ?_
  · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
      hu.aestronglyMeasurable.restrict)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
    nlinarith [le_of_lt hy]

private lemma laplaceLeftAux_eq_add_interval {m : ℝ} (hm : 0 < m) {u : ℝ → ℝ}
    (hu : Integrable u) (x : ℝ) :
    laplaceLeftAux m u x =
      laplaceLeftAux m u 0 + ∫ y in (0 : ℝ)..x, Real.exp (m * y) * u y := by
  let g : ℝ → ℝ := fun y ↦ Real.exp (m * y) * u y
  by_cases hx : 0 ≤ x
  · have hunion : Iic x = Iic 0 ∪ Ioc 0 x := (Iic_union_Ioc_eq_Iic hx).symm
    have hdisj : Disjoint (Iic (0 : ℝ)) (Ioc 0 x) := Iic_disjoint_Ioc le_rfl
    have hint1 : IntegrableOn g (Iic 0) := integrableOn_exp_mul_Iic hm hu 0
    have hint2 : IntegrableOn g (Ioc 0 x) :=
      (integrableOn_exp_mul_Iic hm hu x).mono_set Ioc_subset_Iic_self
    rw [laplaceLeftAux, laplaceLeftAux, hunion,
      setIntegral_union hdisj measurableSet_Ioc hint1 hint2,
      intervalIntegral.integral_of_le hx]
  · push Not at hx
    have hunion : Iic (0 : ℝ) = Iic x ∪ Ioc x 0 := (Iic_union_Ioc_eq_Iic hx.le).symm
    have hdisj : Disjoint (Iic x) (Ioc x 0) := Iic_disjoint_Ioc le_rfl
    have hint1 : IntegrableOn g (Iic x) := integrableOn_exp_mul_Iic hm hu x
    have hint2 : IntegrableOn g (Ioc x 0) :=
      (integrableOn_exp_mul_Iic hm hu 0).mono_set Ioc_subset_Iic_self
    have h0 : laplaceLeftAux m u 0 =
        laplaceLeftAux m u x + ∫ y in x..(0 : ℝ), g y := by
      rw [laplaceLeftAux, laplaceLeftAux, hunion,
        setIntegral_union hdisj measurableSet_Ioc hint1 hint2,
        intervalIntegral.integral_of_le hx.le]
    rw [h0, intervalIntegral.integral_symm 0 x]
    ring

private lemma laplaceRightAux_eq_sub_interval {m : ℝ} (hm : 0 < m) {u : ℝ → ℝ}
    (hu : Integrable u) (x : ℝ) :
    laplaceRightAux m u x =
      laplaceRightAux m u 0 - ∫ y in (0 : ℝ)..x, Real.exp (-m * y) * u y := by
  let g : ℝ → ℝ := fun y ↦ Real.exp (-m * y) * u y
  by_cases hx : 0 ≤ x
  · have hunion : Ioi (0 : ℝ) = Ioc 0 x ∪ Ioi x := (Ioc_union_Ioi_eq_Ioi hx).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) x) (Ioi x) := Ioc_disjoint_Ioi_same
    have hint1 : IntegrableOn g (Ioc 0 x) :=
      (integrableOn_exp_neg_mul_Ioi hm hu 0).mono_set Ioc_subset_Ioi_self
    have hint2 : IntegrableOn g (Ioi x) := integrableOn_exp_neg_mul_Ioi hm hu x
    have h0 : laplaceRightAux m u 0 =
        (∫ y in (0 : ℝ)..x, g y) + laplaceRightAux m u x := by
      rw [laplaceRightAux, laplaceRightAux, hunion,
        setIntegral_union hdisj measurableSet_Ioi hint1 hint2,
        intervalIntegral.integral_of_le hx]
    linarith
  · push Not at hx
    have hunion : Ioi x = Ioc x 0 ∪ Ioi 0 := (Ioc_union_Ioi_eq_Ioi hx.le).symm
    have hdisj : Disjoint (Ioc x 0) (Ioi (0 : ℝ)) := Ioc_disjoint_Ioi_same
    have hint1 : IntegrableOn g (Ioc x 0) :=
      (integrableOn_exp_neg_mul_Ioi hm hu x).mono_set Ioc_subset_Ioi_self
    have hint2 : IntegrableOn g (Ioi 0) := integrableOn_exp_neg_mul_Ioi hm hu 0
    rw [laplaceRightAux, laplaceRightAux, hunion,
      setIntegral_union hdisj measurableSet_Ioi hint1 hint2,
      ← intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_symm 0 x]
    ring

private lemma hasDerivAt_laplaceLeftAux {m : ℝ} (hm : 0 < m) {u : ℝ → ℝ}
    (hu_cont : Continuous u) (hu_int : Integrable u) (x : ℝ) :
    HasDerivAt (laplaceLeftAux m u) (Real.exp (m * x) * u x) x := by
  have hg_cont : Continuous (fun y ↦ Real.exp (m * y) * u y) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hu_cont
  have hd := (intervalIntegral.integral_hasDerivAt_right
    (hg_cont.intervalIntegrable 0 x)
    (hg_cont.stronglyMeasurableAtFilter volume (nhds x))
    hg_cont.continuousAt).const_add (laplaceLeftAux m u 0)
  have heq : (fun z ↦ laplaceLeftAux m u 0 + ∫ y in (0 : ℝ)..z, Real.exp (m * y) * u y) =
      laplaceLeftAux m u := funext fun z ↦ (laplaceLeftAux_eq_add_interval hm hu_int z).symm
  rwa [heq] at hd

private lemma hasDerivAt_laplaceRightAux {m : ℝ} (hm : 0 < m) {u : ℝ → ℝ}
    (hu_cont : Continuous u) (hu_int : Integrable u) (x : ℝ) :
    HasDerivAt (laplaceRightAux m u) (-Real.exp (-m * x) * u x) x := by
  have hg_cont : Continuous (fun y ↦ Real.exp (-m * y) * u y) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hu_cont
  have hd := (intervalIntegral.integral_hasDerivAt_right
    (hg_cont.intervalIntegrable 0 x)
    (hg_cont.stronglyMeasurableAtFilter volume (nhds x))
    hg_cont.continuousAt).const_sub (laplaceRightAux m u 0)
  have heq : (fun z ↦ laplaceRightAux m u 0 - ∫ y in (0 : ℝ)..z, Real.exp (-m * y) * u y) =
      laplaceRightAux m u := funext fun z ↦ (laplaceRightAux_eq_sub_interval hm hu_int z).symm
  rw [heq] at hd
  convert hd using 1
  ring

private lemma nonlocalConv_laplace_split {m : ℝ} (hm : 0 < m) {u : ℝ → ℝ}
    (hu_int : Integrable u) (x : ℝ) :
    nonlocalConv (laplaceKernel m) u x =
      (m / 2) * Real.exp (-m * x) * laplaceLeftAux m u x +
      (m / 2) * Real.exp (m * x) * laplaceRightAux m u x := by
  rw [nonlocalConv_eq_integral]
  have hint : Integrable (fun y ↦ laplaceKernel m (x - y) * u y) := by
    refine (hu_int.norm.const_mul (m / 2)).mono' ?_ ?_
    · exact ((TauCeti.Probability.measurable_laplacePDFReal 0 m⁻¹).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hu_int.aestronglyMeasurable
    · filter_upwards with y
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (laplaceKernel_nonneg m _),
        laplaceKernel_eq_of_pos hm, Real.norm_eq_abs, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have hexp : Real.exp (-m * |x - y|) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (x - y)])
      exact mul_le_of_le_one_left (abs_nonneg _) hexp
  rw [← integral_add_compl measurableSet_Iic hint,
    show (Iic x)ᶜ = Ioi x from compl_Iic]
  congr 1
  · rw [laplaceLeftAux, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iic fun y hy ↦ ?_
    rw [laplaceKernel_eq_of_pos hm, abs_of_nonneg (sub_nonneg.mpr hy)]
    have hexp : Real.exp (-m * (x - y)) = Real.exp (-m * x) * Real.exp (m * y) := by
      rw [← Real.exp_add]
      ring_nf
    rw [hexp]
    ring
  · rw [laplaceRightAux, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [laplaceKernel_eq_of_pos hm, abs_of_neg (sub_neg.mpr hy), neg_sub]
    have hexp : Real.exp (-m * (y - x)) = Real.exp (m * x) * Real.exp (-m * y) := by
      rw [← Real.exp_add]
      ring_nf
    rw [hexp]
    ring

/-- Pointwise Green's operator identity (`eq:lap_loc`): for $m > 0$ and continuous integrable
$u : \mathbb{R} \to \mathbb{R}$,
$$m^2 (K_m \ast u)(x) - \frac{\mathrm{d}^2}{\mathrm{d}x^2}(K_m \ast u)(x) = m^2 u(x).$$ -/
theorem laplaceConv_green_identity {m : ℝ} (hm : 0 < m) {u : ℝ → ℝ}
    (hu_cont : Continuous u) (hu_int : Integrable u) (x : ℝ) :
    m ^ 2 * nonlocalConv (laplaceKernel m) u x -
      iteratedDeriv 2 (nonlocalConv (laplaceKernel m) u) x = m ^ 2 * u x := by
  let F : ℝ → ℝ := fun z ↦
    (m / 2) * Real.exp (-m * z) * laplaceLeftAux m u z +
    (m / 2) * Real.exp (m * z) * laplaceRightAux m u z
  let F' : ℝ → ℝ := fun z ↦
    -(m ^ 2 / 2) * Real.exp (-m * z) * laplaceLeftAux m u z +
    (m ^ 2 / 2) * Real.exp (m * z) * laplaceRightAux m u z
  have hF_eq : nonlocalConv (laplaceKernel m) u = F :=
    funext fun z ↦ nonlocalConv_laplace_split hm hu_int z
  have hd1 : ∀ z, HasDerivAt F (F' z) z := by
    intro z
    have he1 : HasDerivAt (fun w ↦ (m / 2) * Real.exp (-m * w))
        ((m / 2) * (-m * Real.exp (-m * z))) z := by
      have hlin : HasDerivAt (fun w ↦ -m * w) (-m) z := by
        simpa using (hasDerivAt_id z).const_mul (-m)
      simpa [mul_comm] using ((Real.hasDerivAt_exp (-m * z)).comp z hlin).const_mul (m / 2)
    have he2 : HasDerivAt (fun w ↦ (m / 2) * Real.exp (m * w))
        ((m / 2) * (m * Real.exp (m * z))) z := by
      have hlin : HasDerivAt (fun w ↦ m * w) m z := by
        simpa using (hasDerivAt_id z).const_mul m
      simpa [mul_comm] using ((Real.hasDerivAt_exp (m * z)).comp z hlin).const_mul (m / 2)
    have hL := he1.mul (hasDerivAt_laplaceLeftAux hm hu_cont hu_int z)
    have hR := he2.mul (hasDerivAt_laplaceRightAux hm hu_cont hu_int z)
    have hsum := hL.add hR
    have hval :
        (m / 2) * (-m * Real.exp (-m * z)) * laplaceLeftAux m u z +
          (m / 2) * Real.exp (-m * z) * (Real.exp (m * z) * u z) +
          ((m / 2) * (m * Real.exp (m * z)) * laplaceRightAux m u z +
          (m / 2) * Real.exp (m * z) * (-Real.exp (-m * z) * u z)) = F' z := by
      dsimp [F']
      have hcancel : Real.exp (-m * z) * Real.exp (m * z) = 1 := by
        rw [← Real.exp_add]
        simp
      have hcancel' : Real.exp (m * z) * Real.exp (-m * z) = 1 := by
        rw [← Real.exp_add]
        simp
      calc (m / 2) * (-m * Real.exp (-m * z)) * laplaceLeftAux m u z +
            (m / 2) * Real.exp (-m * z) * (Real.exp (m * z) * u z) +
            ((m / 2) * (m * Real.exp (m * z)) * laplaceRightAux m u z +
            (m / 2) * Real.exp (m * z) * (-Real.exp (-m * z) * u z))
          = -(m ^ 2 / 2) * Real.exp (-m * z) * laplaceLeftAux m u z +
            (m / 2) * (Real.exp (-m * z) * Real.exp (m * z)) * u z +
            (m ^ 2 / 2) * Real.exp (m * z) * laplaceRightAux m u z -
            (m / 2) * (Real.exp (m * z) * Real.exp (-m * z)) * u z := by ring
        _ = -(m ^ 2 / 2) * Real.exp (-m * z) * laplaceLeftAux m u z +
            (m ^ 2 / 2) * Real.exp (m * z) * laplaceRightAux m u z := by
            rw [hcancel, hcancel']
            ring
    rwa [hval] at hsum
  have hd2 : HasDerivAt F' (m ^ 2 * F x - m ^ 2 * u x) x := by
    have he1 : HasDerivAt (fun w ↦ -(m ^ 2 / 2) * Real.exp (-m * w))
        (-(m ^ 2 / 2) * (-m * Real.exp (-m * x))) x := by
      have hlin : HasDerivAt (fun w ↦ -m * w) (-m) x := by
        simpa using (hasDerivAt_id x).const_mul (-m)
      simpa [mul_comm] using
        ((Real.hasDerivAt_exp (-m * x)).comp x hlin).const_mul (-(m ^ 2 / 2))
    have he2 : HasDerivAt (fun w ↦ (m ^ 2 / 2) * Real.exp (m * w))
        ((m ^ 2 / 2) * (m * Real.exp (m * x))) x := by
      have hlin : HasDerivAt (fun w ↦ m * w) m x := by
        simpa using (hasDerivAt_id x).const_mul m
      simpa [mul_comm] using
        ((Real.hasDerivAt_exp (m * x)).comp x hlin).const_mul (m ^ 2 / 2)
    have hL := he1.mul (hasDerivAt_laplaceLeftAux hm hu_cont hu_int x)
    have hR := he2.mul (hasDerivAt_laplaceRightAux hm hu_cont hu_int x)
    have hsum := hL.add hR
    have hval :
        -(m ^ 2 / 2) * (-m * Real.exp (-m * x)) * laplaceLeftAux m u x +
          -(m ^ 2 / 2) * Real.exp (-m * x) * (Real.exp (m * x) * u x) +
          ((m ^ 2 / 2) * (m * Real.exp (m * x)) * laplaceRightAux m u x +
          (m ^ 2 / 2) * Real.exp (m * x) * (-Real.exp (-m * x) * u x)) =
          m ^ 2 * F x - m ^ 2 * u x := by
      dsimp [F]
      have hcancel : Real.exp (-m * x) * Real.exp (m * x) = 1 := by
        rw [← Real.exp_add]
        simp
      have hcancel' : Real.exp (m * x) * Real.exp (-m * x) = 1 := by
        rw [← Real.exp_add]
        simp
      calc -(m ^ 2 / 2) * (-m * Real.exp (-m * x)) * laplaceLeftAux m u x +
            -(m ^ 2 / 2) * Real.exp (-m * x) * (Real.exp (m * x) * u x) +
            ((m ^ 2 / 2) * (m * Real.exp (m * x)) * laplaceRightAux m u x +
            (m ^ 2 / 2) * Real.exp (m * x) * (-Real.exp (-m * x) * u x))
          = m ^ 2 * ((m / 2) * Real.exp (-m * x) * laplaceLeftAux m u x +
            (m / 2) * Real.exp (m * x) * laplaceRightAux m u x) -
            (m ^ 2 / 2) * (Real.exp (-m * x) * Real.exp (m * x)) * u x -
            (m ^ 2 / 2) * (Real.exp (m * x) * Real.exp (-m * x)) * u x := by ring
        _ = m ^ 2 * ((m / 2) * Real.exp (-m * x) * laplaceLeftAux m u x +
            (m / 2) * Real.exp (m * x) * laplaceRightAux m u x) - m ^ 2 * u x := by
            rw [hcancel, hcancel']
            ring
    rwa [hval] at hsum
  rw [hF_eq, iteratedDeriv_succ, iteratedDeriv_one]
  have hderivF : deriv F = F' := funext fun z ↦ (hd1 z).deriv
  rw [hderivF, hd2.deriv]
  ring

/-! ### Laplace Convolution of Trigonometric Modes (Appendix A) -/

private lemma integrable_exp_neg_abs_trig {m : ℝ} (hm : 0 < m) (ω : ℝ) :
    Integrable (fun y : ℝ ↦
      Complex.exp ((ω : ℂ) * (y : ℂ) * Complex.I) * (Real.exp (-(m * |y|)) : ℂ)) := by
  have hint_real : Integrable (fun y : ℝ ↦ Real.exp (-(m * |y|))) := by
    have h := (integrable_laplaceKernel m).const_mul (2 / m)
    refine h.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [laplaceKernel_eq_of_pos hm]
    field_simp [hm.ne']
  refine hint_real.mono' ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    fun_prop
  · filter_upwards with y
    have hmul : (ω : ℂ) * (y : ℂ) * Complex.I = ((ω * y : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [norm_mul, hmul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

private lemma integral_exp_neg_abs_mul_cos {m : ℝ} (hm : 0 < m) (ω : ℝ) :
    ∫ y : ℝ, Real.exp (-m * |y|) * Real.cos (ω * y) = 2 * m / (m ^ 2 + ω ^ 2) := by
  have hcomplex := TauCeti.integral_exp_mul_I_mul_exp_neg_mul_abs hm ω
  have hre := congrArg Complex.re hcomplex
  rw [← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (integrable_exp_neg_abs_trig hm ω)] at hre
  simp only [Complex.ofReal_re] at hre
  rw [← hre]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have hmul : (ω : ℂ) * (y : ℂ) * Complex.I = ((ω * y : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [Complex.reCLM_apply, hmul, Complex.exp_mul_I]
  simp only [Complex.mul_re, Complex.add_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
    Complex.sin_ofReal_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring_nf

private lemma integral_exp_neg_abs_mul_sin {m : ℝ} (hm : 0 < m) (ω : ℝ) :
    ∫ y : ℝ, Real.exp (-m * |y|) * Real.sin (ω * y) = 0 := by
  have hcomplex := TauCeti.integral_exp_mul_I_mul_exp_neg_mul_abs hm ω
  have him := congrArg Complex.im hcomplex
  rw [← Complex.imCLM_apply,
    ← Complex.imCLM.integral_comp_comm (integrable_exp_neg_abs_trig hm ω)] at him
  simp only [Complex.ofReal_im] at him
  rw [← him]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have hmul : (ω : ℂ) * (y : ℂ) * Complex.I = ((ω * y : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [Complex.imCLM_apply, hmul, Complex.exp_mul_I]
  simp only [Complex.mul_im, Complex.add_im, Complex.cos_ofReal_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring_nf

private lemma integrable_exp_neg_abs_const {m : ℝ} (hm : 0 < m) (c : ℝ) :
    Integrable (fun y : ℝ ↦ c * Real.exp (-m * |y|)) := by
  have h := (integrable_laplaceKernel m).const_mul (c * (2 / m))
  refine h.congr (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [laplaceKernel_eq_of_pos hm]
  field_simp [hm.ne']

private lemma integrable_exp_neg_abs_mul_trig_cos {m : ℝ} (hm : 0 < m) (c ω : ℝ) :
    Integrable (fun z : ℝ ↦ c * (Real.exp (-m * |z|) * Real.cos (ω * z))) := by
  refine (integrable_exp_neg_abs_const hm |c|).mono' ?_ ?_
  · fun_prop
  · filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)) (abs_nonneg _)

private lemma integrable_exp_neg_abs_mul_trig_sin {m : ℝ} (hm : 0 < m) (c ω : ℝ) :
    Integrable (fun z : ℝ ↦ c * (Real.exp (-m * |z|) * Real.sin (ω * z))) := by
  refine (integrable_exp_neg_abs_const hm |c|).mono' ?_ ?_
  · fun_prop
  · filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)) (abs_nonneg _)

/-- General cosine convolution identity for the Laplace kernel ($m > 0$):
$(K_m \ast \cos(\omega \cdot))(x) = \frac{m^2}{m^2 + \omega^2} \cos(\omega x)$. -/
theorem laplaceConv_cos {m : ℝ} (hm : 0 < m) (ω x : ℝ) :
    nonlocalConv (laplaceKernel m) (fun y ↦ Real.cos (ω * y)) x =
      (m ^ 2 / (m ^ 2 + ω ^ 2)) * Real.cos (ω * x) := by
  rw [nonlocalConv_eq_integral_add (laplaceKernel_neg m)]
  have hexp : ∀ z : ℝ, laplaceKernel m z * Real.cos (ω * (x + z)) =
      ((m / 2) * Real.cos (ω * x)) * (Real.exp (-m * |z|) * Real.cos (ω * z)) -
      ((m / 2) * Real.sin (ω * x)) * (Real.exp (-m * |z|) * Real.sin (ω * z)) := by
    intro z
    rw [laplaceKernel_eq_of_pos hm, mul_add, Real.cos_add]
    ring
  simp_rw [hexp]
  rw [integral_sub
      (integrable_exp_neg_abs_mul_trig_cos hm ((m / 2) * Real.cos (ω * x)) ω)
      (integrable_exp_neg_abs_mul_trig_sin hm ((m / 2) * Real.sin (ω * x)) ω),
    integral_const_mul, integral_const_mul,
    integral_exp_neg_abs_mul_cos hm ω, integral_exp_neg_abs_mul_sin hm ω]
  have hpos : 0 < m ^ 2 + ω ^ 2 := by positivity
  field_simp [hpos.ne']
  ring

/-- General sine convolution identity for the Laplace kernel ($m > 0$):
$(K_m \ast \sin(\omega \cdot))(x) = \frac{m^2}{m^2 + \omega^2} \sin(\omega x)$. -/
theorem laplaceConv_sin {m : ℝ} (hm : 0 < m) (ω x : ℝ) :
    nonlocalConv (laplaceKernel m) (fun y ↦ Real.sin (ω * y)) x =
      (m ^ 2 / (m ^ 2 + ω ^ 2)) * Real.sin (ω * x) := by
  rw [nonlocalConv_eq_integral_add (laplaceKernel_neg m)]
  have hexp : ∀ z : ℝ, laplaceKernel m z * Real.sin (ω * (x + z)) =
      ((m / 2) * Real.sin (ω * x)) * (Real.exp (-m * |z|) * Real.cos (ω * z)) +
      ((m / 2) * Real.cos (ω * x)) * (Real.exp (-m * |z|) * Real.sin (ω * z)) := by
    intro z
    rw [laplaceKernel_eq_of_pos hm, mul_add, Real.sin_add]
    ring
  simp_rw [hexp]
  rw [integral_add
      (integrable_exp_neg_abs_mul_trig_cos hm ((m / 2) * Real.sin (ω * x)) ω)
      (integrable_exp_neg_abs_mul_trig_sin hm ((m / 2) * Real.cos (ω * x)) ω),
    integral_const_mul, integral_const_mul,
    integral_exp_neg_abs_mul_cos hm ω, integral_exp_neg_abs_mul_sin hm ω]
  have hpos : 0 < m ^ 2 + ω ^ 2 := by positivity
  field_simp [hpos.ne']
  ring

/-- Equation (`eq:kmcos1`):
$K_m \ast \cos(n \pi \cdot)(x) = \frac{m^2}{m^2 + \pi^2 n^2} \cos(n \pi x)$. -/
theorem laplaceConv_cos_pi_mul {m : ℝ} (hm : 0 < m) (n : ℕ) (x : ℝ) :
    nonlocalConv (laplaceKernel m) (fun y ↦ Real.cos ((n : ℝ) * Real.pi * y)) x =
      (m ^ 2 / (m ^ 2 + Real.pi ^ 2 * (n : ℝ) ^ 2)) * Real.cos ((n : ℝ) * Real.pi * x) := by
  convert laplaceConv_cos hm ((n : ℝ) * Real.pi) x using 2
  ring

/-- Equation (`eq:kmsin1`):
$K_m \ast \sin(n \pi \cdot)(x) = \frac{m^2}{m^2 + \pi^2 n^2} \sin(n \pi x)$. -/
theorem laplaceConv_sin_pi_mul {m : ℝ} (hm : 0 < m) (n : ℕ) (x : ℝ) :
    nonlocalConv (laplaceKernel m) (fun y ↦ Real.sin ((n : ℝ) * Real.pi * y)) x =
      (m ^ 2 / (m ^ 2 + Real.pi ^ 2 * (n : ℝ) ^ 2)) * Real.sin ((n : ℝ) * Real.pi * x) := by
  convert laplaceConv_sin hm ((n : ℝ) * Real.pi) x using 2
  ring

/-- Repaired Equation (`eq:kmcos2`): for $r_1 = \sqrt{\frac{\pi^2}{m^2(\gamma - 1)}}$ ($m > 0$,
$\gamma > 1$),
$(K_m \ast \cos(\frac{\cdot \pi}{r_1}))(x) = \frac{1}{\gamma} \cos(\frac{x \pi}{r_1})$. -/
theorem laplaceConv_cos_div_r1 {m γ : ℝ} (hm : 0 < m) (hγ : 1 < γ) (x : ℝ) :
    let r₁ := Real.sqrt (Real.pi ^ 2 / (m ^ 2 * (γ - 1)))
    nonlocalConv (laplaceKernel m) (fun y ↦ Real.cos (y * Real.pi / r₁)) x =
      γ⁻¹ * Real.cos (x * Real.pi / r₁) := by
  intro r₁
  have hγsub : 0 < γ - 1 := by linarith
  have hr₁_sq : r₁ ^ 2 = Real.pi ^ 2 / (m ^ 2 * (γ - 1)) :=
    Real.sq_sqrt (by positivity)
  have hr₁_ne : r₁ ≠ 0 := by
    intro h0
    rw [h0, sq, zero_mul] at hr₁_sq
    have hpos : 0 < Real.pi ^ 2 / (m ^ 2 * (γ - 1)) := by positivity
    linarith
  have hconv : (fun y ↦ Real.cos (y * Real.pi / r₁)) =
      fun y ↦ Real.cos ((Real.pi / r₁) * y) := by
    ext y
    ring_nf
  rw [hconv, laplaceConv_cos hm (Real.pi / r₁) x]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hγ_ne : γ ≠ 0 := by linarith
  have hdenom : m ^ 2 + (Real.pi / r₁) ^ 2 = m ^ 2 * γ := by
    rw [div_pow, hr₁_sq]
    field_simp [hm.ne', hpi_ne, hγsub.ne']
    ring
  rw [hdenom]
  have hfrac : m ^ 2 / (m ^ 2 * γ) = γ⁻¹ := by
    field_simp [hm.ne', hγ_ne]
  rw [hfrac]
  ring_nf

/-- Repaired Equation (`eq:kmsin2`): for $r_1 = \sqrt{\frac{\pi^2}{m^2(\gamma - 1)}}$ ($m > 0$,
$\gamma > 1$),
$(K_m \ast \sin(\frac{\cdot \pi}{r_1}))(x) = \frac{1}{\gamma} \sin(\frac{x \pi}{r_1})$. -/
theorem laplaceConv_sin_div_r1 {m γ : ℝ} (hm : 0 < m) (hγ : 1 < γ) (x : ℝ) :
    let r₁ := Real.sqrt (Real.pi ^ 2 / (m ^ 2 * (γ - 1)))
    nonlocalConv (laplaceKernel m) (fun y ↦ Real.sin (y * Real.pi / r₁)) x =
      γ⁻¹ * Real.sin (x * Real.pi / r₁) := by
  intro r₁
  have hγsub : 0 < γ - 1 := by linarith
  have hr₁_sq : r₁ ^ 2 = Real.pi ^ 2 / (m ^ 2 * (γ - 1)) :=
    Real.sq_sqrt (by positivity)
  have hr₁_ne : r₁ ≠ 0 := by
    intro h0
    rw [h0, sq, zero_mul] at hr₁_sq
    have hpos : 0 < Real.pi ^ 2 / (m ^ 2 * (γ - 1)) := by positivity
    linarith
  have hconv : (fun y ↦ Real.sin (y * Real.pi / r₁)) =
      fun y ↦ Real.sin ((Real.pi / r₁) * y) := by
    ext y
    ring_nf
  rw [hconv, laplaceConv_sin hm (Real.pi / r₁) x]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hγ_ne : γ ≠ 0 := by linarith
  have hdenom : m ^ 2 + (Real.pi / r₁) ^ 2 = m ^ 2 * γ := by
    rw [div_pow, hr₁_sq]
    field_simp [hm.ne', hpi_ne, hγsub.ne']
    ring
  rw [hdenom]
  have hfrac : m ^ 2 / (m ^ 2 * γ) = γ⁻¹ := by
    field_simp [hm.ne', hγ_ne]
  rw [hfrac]
  ring_nf

end

end Papers.arxiv_2409_10147
