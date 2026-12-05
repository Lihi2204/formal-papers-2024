module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Changxiao Nigel Shen, Antoine Cerfon,
Sriramkrishnan Muralikrishnan, "A particle-in-Fourier method with semi-discrete energy
conservation for non-periodic boundary conditions", arXiv:2403.13911 (v3),
https://arxiv.org/abs/2403.13911. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import PaperLib.Analysis.SpecialFunctions.Mehler
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import PaperLib.Analysis.Fourier.RadialBessel
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Radially Symmetric Shape Functions, Gaussian Poisson Benchmark, and Beam Distribution

Analytical shape-function formulas, manufactured two-dimensional free-space Gaussian Poisson
benchmark, and initial magnetized beam phase-space distribution from Sections 4.1, 4.2, and
Appendix A of Shen, Cerfon, and Muralikrishnan (`arXiv:2403.13911v3`).

## Main declarations

* `Papers.arxiv_2403_13911.radialBSpline2D`, `Papers.arxiv_2403_13911.radialBSpline2DFourier`,
  `Papers.arxiv_2403_13911.integral_radialBSpline2D`,
  `Papers.arxiv_2403_13911.continuous_radialBSpline2D_succ`,
  `Papers.arxiv_2403_13911.fourierPhys_radialBSpline2D`:
  two-dimensional radially symmetric B-splines $S_0 = \frac{4}{\pi}\mathbf{1}_{\|\cdot\| < 1/2}$,
  $S_{l+1} = S_0 * S_l$, unit mass, continuity for $l + 1 \ge 1$, and exact Fourier transform
  $\widehat{S}_l(\mathbf{k}) = (2 J_1(\|\mathbf{k}\| / 2) / (\|\mathbf{k}\| / 2))^{l+1}$.
* `Papers.arxiv_2403_13911.fourierPhys_truncGaussian1D`,
  `Papers.arxiv_2403_13911.truncGaussian2D`, `Papers.arxiv_2403_13911.truncGaussian2DPaper`,
  `Papers.arxiv_2403_13911.fourierPhys_truncGaussian2D`,
  `Papers.arxiv_2403_13911.fourierPhys_truncGaussian2DPaper`:
  one-dimensional truncated Gaussian Fourier transform via `Complex.erf` and two-dimensional
  radial Fourier--Bessel transforms.
* `Papers.arxiv_2403_13911.gaussianCharge2D`, `Papers.arxiv_2403_13911.gaussianPotential2D`,
  `Papers.arxiv_2403_13911.gaussianPotential2DPrinted`,
  `Papers.arxiv_2403_13911.gaussianPotential2D_eq_cauchyExpIntegral`,
  `Papers.arxiv_2403_13911.contDiff_gaussianPotential2D`,
  `Papers.arxiv_2403_13911.neg_laplacian_gaussianPotential2D`:
  two-dimensional Gaussian charge density and real-analytic electrostatic potential via
  `Real.expIntegralSeries` and `Real.cauchyExpIntegral`, solving $-\Delta \varphi = \rho$ across
  all of $\mathbb{R}^2$.
* `Papers.arxiv_2403_13911.beamSpatialDensity`, `Papers.arxiv_2403_13911.beamPhaseSpaceDensity`,
  `Papers.arxiv_2403_13911.integral_velocity_beamPhaseSpaceDensity`,
  `Papers.arxiv_2403_13911.integral_beamSpatialDensity`,
  `Papers.arxiv_2403_13911.integral_beamPhaseSpaceDensity`:
  initial beam configuration and phase-space densities with exact marginal and normalizations.

## Source correspondence

* `arXiv:2403.13911v3`, §4.1 (`\label{fspp}`, Eqs. (108)--(110) `\label{eq:ana}`):
  `Papers.arxiv_2403_13911.gaussianCharge2D`, `Papers.arxiv_2403_13911.gaussianPotential2D`,
  `Papers.arxiv_2403_13911.gaussianPotential2D_eq_cauchyExpIntegral`,
  `Papers.arxiv_2403_13911.contDiff_gaussianPotential2D`,
  `Papers.arxiv_2403_13911.neg_laplacian_gaussianPotential2D`,
  `Papers.arxiv_2403_13911.neg_laplacian_gaussianPotential2DPrinted_single`,
  `Papers.arxiv_2403_13911.neg_laplacian_gaussianPotential2DPrinted_ne_charge`.
* `arXiv:2403.13911v3`, §4.2 (`\label{cb}`, Eqs. (111)--(112)):
  `Papers.arxiv_2403_13911.beamSpatialDensity`, `Papers.arxiv_2403_13911.beamPhaseSpaceDensity`,
  `Papers.arxiv_2403_13911.integral_velocity_beamPhaseSpaceDensity`,
  `Papers.arxiv_2403_13911.integral_beamSpatialDensity`,
  `Papers.arxiv_2403_13911.integral_beamPhaseSpaceDensity`,
  `Papers.arxiv_2403_13911.integral_beamSpatialDensity_paper`,
  `Papers.arxiv_2403_13911.integral_beamPhaseSpaceDensity_paper`.
* `arXiv:2403.13911v3`, Appendix A (`\label{rssf}`, Eqs. (117)--(121)):
  `Papers.arxiv_2403_13911.radialBSpline2D`, `Papers.arxiv_2403_13911.radialBSpline2DFourier`,
  `Papers.arxiv_2403_13911.continuous_radialBSpline2D_succ`,
  `Papers.arxiv_2403_13911.fourierPhys_radialBSpline2D`,
  `Papers.arxiv_2403_13911.tendsto_besselJ_one_div_pow`,
  `Papers.arxiv_2403_13911.exists_fourierPhys_radialBSpline2D_one_ne_printed`,
  `Papers.arxiv_2403_13911.exists_fourierPhys_radialBSpline2D_zero_ne_printed`,
  `Papers.arxiv_2403_13911.fourierPhys_truncGaussian1D`,
  `Papers.arxiv_2403_13911.truncGaussian2DPaper`, `Papers.arxiv_2403_13911.truncGaussian2D`,
  `Papers.arxiv_2403_13911.fourierPhys_truncGaussian2D`,
  `Papers.arxiv_2403_13911.fourierPhys_truncGaussian2DPaper`,
  `Papers.arxiv_2403_13911.truncGaussian2D_zero_lt_erf_one_lt_truncGaussian2DPaper`,
  `Papers.arxiv_2403_13911.exists_fourierPhys_truncGaussian2D_ne_erf_formula`.

## Formalization notes

1. **Appendix A, Eq. (119)**: For $S_0(\mathbf{x}) =
   \frac{4}{\pi}\mathbf{1}_{\|\mathbf{x}\| < 1/2}$ and $S_l = S_0 * S_{l-1}$ (`l ≥ 1`, Eqs. (117)
   and (118)), Eq. (119) prints $\widehat{S}_l(\mathbf{k}) = (J_1(k)/k)^l$. Since
   $S_0$ has radius $1/2$ and unit mass, $\widehat{S}_0(\mathbf{k}) = 2 J_1(k/2)/(k/2)$ and $l$
   convolutions with $S_0$ yield $(l+1)$ factors (`fourierPhys_radialBSpline2D`), whereas
   $(J_1(k)/k)^l \to (1/2)^l \neq 1$ as $k \to 0$ for $l \ge 1$ (`tendsto_besselJ_one_div_pow`) and
   $(J_1(k)/k)^0 = 1 \neq \widehat{S}_0(\mathbf{k})$
   (`exists_fourierPhys_radialBSpline2D_zero_ne_printed`).
2. **Appendix A, Eqs. (120)--(121)**: Eq. (120) writes the one-dimensional prefactor
   $(2\pi\sigma^2)^{-1/2}$ on $\mathbb{R}^2$, and Eq. (121) states the one-dimensional transform
   $\exp(-\sigma^2 k^2 / 2)\,\mathrm{Re}\,\mathrm{erf}(R/(\sqrt{2}\sigma) +
   i\mathbf{k}\sigma/\sqrt{2})$ (`fourierPhys_truncGaussian1D`). On $\|\mathbf{x}\| < R$ in
   $\mathbb{R}^2$, the transform is given by the Hankel integral (`fourierPhys_truncGaussian2D`,
   `fourierPhys_truncGaussian2DPaper`), and at $\sigma = 1$, $R = \sqrt{2}$, $\mathbf{k} = 0$ one
   has $1 - e^{-1} < \mathrm{erf}(1) < \sqrt{2\pi}(1 - e^{-1})$
   (`truncGaussian2D_zero_lt_erf_one_lt_truncGaussian2DPaper`).
3. **Section 4.1, Eq. (109) (`\label{eq:ana}`)**: Eq. (109) prints
   $\varphi(\mathbf{x}) = \frac{q}{4\pi}\sum_j -(\mathrm{Ei}(\|\mathbf{X}_j - \mathbf{x}\|^2 /
   (2\sigma^2)) - \log(\|\mathbf{X}_j - \mathbf{x}\|^2))$ with positive argument inside
   $\mathrm{Ei}$ and an outer minus sign, giving $-\Delta\varphi_{\mathrm{printed}}(\mathbf{x}) =
   \frac{q}{2\pi\sigma^2}\exp(+\|\mathbf{X}_0 - \mathbf{x}\|^2/(2\sigma^2)) \neq \rho(\mathbf{x})$
   (`neg_laplacian_gaussianPotential2DPrinted_single`,
   `neg_laplacian_gaussianPotential2DPrinted_ne_charge`). The repaired formula with
   $\mathrm{Ei}(-\|\mathbf{X}_j - \mathbf{x}\|^2 / (2\sigma^2)) -
   \log(\|\mathbf{X}_j - \mathbf{x}\|^2)$ extends real-analytically across $\mathbf{x} =
   \mathbf{X}_j$ (`gaussianPotential2D`) and solves $-\Delta \varphi = \rho$ everywhere on
   $\mathbb{R}^2$ (`neg_laplacian_gaussianPotential2D`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Convolution ContDiff FourierTransform Real RealInnerProductSpace Topology

namespace Papers.arxiv_2403_13911

/-! ### Part 1: Two-Dimensional Radially Symmetric B-Splines -/

/-- Two-dimensional radially symmetric B-spline family $S_l : \mathbb{R}^2 \to \mathbb{R}$ defined
by $S_0(\mathbf{x}) = \frac{4}{\pi}\mathbf{1}_{\|\mathbf{x}\| < 1/2}$ and $S_{l+1} = S_0 * S_l$. -/
def radialBSpline2D : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ
  | 0 => fun x ↦ if ‖x‖ < 1 / 2 then 4 / Real.pi else 0
  | l + 1 => MeasureTheory.convolution (radialBSpline2D 0) (radialBSpline2D l)
      (ContinuousLinearMap.mul ℝ ℝ) volume

lemma radialBSpline2D_def (l : ℕ) : radialBSpline2D l =
    Nat.rec (fun x : EuclideanSpace ℝ (Fin 2) ↦ if ‖x‖ < 1 / 2 then 4 / Real.pi else 0)
      (fun _ rec ↦ MeasureTheory.convolution
        (fun x ↦ if ‖x‖ < 1 / 2 then 4 / Real.pi else 0) rec
        (ContinuousLinearMap.mul ℝ ℝ) volume) l := by
  induction l with
  | zero => simp [radialBSpline2D]
  | succ m ih => simp [radialBSpline2D, ih]

@[simp, grind =]
theorem radialBSpline2D_zero (x : EuclideanSpace ℝ (Fin 2)) :
    radialBSpline2D 0 x = if ‖x‖ < 1 / 2 then 4 / Real.pi else 0 := by simp [radialBSpline2D]

theorem radialBSpline2D_succ (l : ℕ) : radialBSpline2D (l + 1) =
    MeasureTheory.convolution (radialBSpline2D 0) (radialBSpline2D l)
      (ContinuousLinearMap.mul ℝ ℝ) volume := by simp [radialBSpline2D]

@[simp, grind =]
theorem radialBSpline2D_succ_apply (l : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    radialBSpline2D (l + 1) x = ∫ t, radialBSpline2D 0 t * radialBSpline2D l (x - t) := by
  simp [radialBSpline2D, MeasureTheory.convolution_mul]

/-- Every radially symmetric two-dimensional B-spline $S_l$ is pointwise nonnegative. -/
theorem radialBSpline2D_nonneg (l : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ radialBSpline2D l x := by
  induction l generalizing x with
  | zero => rw [radialBSpline2D_zero]; split_ifs <;> positivity
  | succ _ ih =>
    rw [radialBSpline2D_succ_apply]
    exact integral_nonneg fun t ↦
      mul_nonneg (by rw [radialBSpline2D_zero]; split_ifs <;> positivity) (ih (x - t))

/-- Every two-dimensional B-spline $S_l$ is radially symmetric (`‖x‖ = ‖y‖ → S_l x = S_l y`). -/
theorem radialBSpline2D_eq_of_norm_eq (l : ℕ) {x y : EuclideanSpace ℝ (Fin 2)}
    (hxy : ‖x‖ = ‖y‖) : radialBSpline2D l x = radialBSpline2D l y := by
  induction l generalizing x y with
  | zero => simp [hxy]
  | succ m ih =>
    let g : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := (ℝ ∙ (x - y))ᗮ.reflection
    let e := g.toHomeomorph.toMeasurableEquiv
    have hmp : MeasurePreserving e volume volume := g.measurePreserving
    rw [← Submodule.reflection_sub hxy, radialBSpline2D_succ_apply, radialBSpline2D_succ_apply,
      ← hmp.integral_comp' (g := fun t ↦ radialBSpline2D 0 t * radialBSpline2D m (g x - t))]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only [e, Homeomorph.toMeasurableEquiv_coe, LinearIsometryEquiv.coe_toHomeomorph]
    have hdiff : radialBSpline2D m (g x - g u) = radialBSpline2D m (x - u) :=
      ih (by rw [← g.map_sub, g.norm_map])
    rw [show radialBSpline2D 0 (g u) = radialBSpline2D 0 u by simp [g.norm_map], hdiff]

@[simp, grind =]
theorem radialBSpline2D_neg (l : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    radialBSpline2D l (-x) = radialBSpline2D l x := radialBSpline2D_eq_of_norm_eq l (norm_neg x)

/-- Exact support of $S_0$: the open disk `Metric.ball 0 (1 / 2)`. -/
theorem support_radialBSpline2D_zero :
    Function.support (radialBSpline2D 0) = Metric.ball 0 (1 / 2) := by
  ext x; simp [Function.mem_support, Metric.mem_ball, dist_zero_right, Real.pi_ne_zero]

/-- The support of $S_l$ is contained in `Metric.ball 0 ((l + 1) / 2)`. -/
theorem support_radialBSpline2D_subset_ball (l : ℕ) :
    Function.support (radialBSpline2D l) ⊆ Metric.ball 0 (((l : ℝ) + 1) / 2) := by
  induction l with
  | zero => simp [support_radialBSpline2D_zero]
  | succ m ih =>
    rw [radialBSpline2D_succ]
    refine (MeasureTheory.support_convolution_subset (ContinuousLinearMap.mul ℝ ℝ)).trans ?_
    rintro _ ⟨u, hu, v, hv, rfl⟩
    have hu' : ‖u‖ < 1 / 2 := by
      simpa [support_radialBSpline2D_zero, Metric.mem_ball, dist_zero_right] using hu
    have hv' : ‖v‖ < ((m : ℝ) + 1) / 2 := by simpa [Metric.mem_ball, dist_zero_right] using ih hv
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
      _ < 1 / 2 + ((m : ℝ) + 1) / 2 := add_lt_add hu' hv'
      _ = (((m + 1 : ℕ) : ℝ) + 1) / 2 := by push_cast; ring

/-- The support of $S_l$ is contained in `Metric.closedBall 0 ((l + 1) / 2)`. -/
theorem support_radialBSpline2D_subset_closedBall (l : ℕ) :
    Function.support (radialBSpline2D l) ⊆ Metric.closedBall 0 (((l : ℝ) + 1) / 2) :=
  (support_radialBSpline2D_subset_ball l).trans Metric.ball_subset_closedBall

private lemma radialBSpline2D_zero_eq_indicator : radialBSpline2D 0 =
    (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)).indicator (fun _ ↦ 4 / Real.pi) := by
  ext x; simp [Set.indicator, Metric.mem_ball, dist_zero_right]

private lemma integrable_radialBSpline2D_zero : Integrable (radialBSpline2D 0) volume := by
  rw [radialBSpline2D_zero_eq_indicator, integrable_indicator_iff measurableSet_ball]
  exact integrableOn_const measure_ball_ne_top

/-- Every two-dimensional radially symmetric B-spline $S_l$ is integrable on $\mathbb{R}^2$. -/
theorem integrable_radialBSpline2D (l : ℕ) : Integrable (radialBSpline2D l) volume := by
  induction l with
  | zero => exact integrable_radialBSpline2D_zero
  | succ _ ih =>
    rw [radialBSpline2D_succ]
    exact integrable_radialBSpline2D_zero.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) ih

private lemma integral_radialBSpline2D_zero : ∫ x, radialBSpline2D 0 x = 1 := by
  rw [radialBSpline2D_zero_eq_indicator, integral_indicator_const _ measurableSet_ball,
    smul_eq_mul, measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal Real.pi_pos.le]
  field_simp [Real.pi_ne_zero]; ring

/-- Every two-dimensional radially symmetric B-spline $S_l$ has unit integral. -/
theorem integral_radialBSpline2D (l : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin 2), radialBSpline2D l x = 1 := by
  induction l with
  | zero => exact integral_radialBSpline2D_zero
  | succ m ih =>
    rw [radialBSpline2D_succ, MeasureTheory.integral_convolution (ContinuousLinearMap.mul ℝ ℝ)
      integrable_radialBSpline2D_zero (integrable_radialBSpline2D m),
      ContinuousLinearMap.mul_apply', integral_radialBSpline2D_zero, ih, mul_one]

/-- Every radially symmetric two-dimensional B-spline $S_{l+1}$ of order $l + 1 \ge 1$ is
continuous on $\mathbb{R}^2$. -/
theorem continuous_radialBSpline2D_succ (l : ℕ) : Continuous (radialBSpline2D (l + 1)) := by
  have hg := integrable_radialBSpline2D l
  have h0_bdd (t : EuclideanSpace ℝ (Fin 2)) : ‖radialBSpline2D 0 t‖ ≤ 4 / Real.pi := by
    rw [radialBSpline2D_zero]
    split_ifs <;> [rw [Real.norm_of_nonneg (by positivity)]; (rw [norm_zero]; positivity)]
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) (by simpa only [mul_zero] using
      (hg.tendsto_integral_norm_translate_sub tendsto_id (b := x₀)).const_mul (4 / Real.pi))
  have hex (y : EuclideanSpace ℝ (Fin 2)) := (hg.comp_sub_right y).bdd_mul
    integrable_radialBSpline2D_zero.aestronglyMeasurable (Eventually.of_forall h0_bdd)
  have heq (y : EuclideanSpace ℝ (Fin 2)) : radialBSpline2D (l + 1) y =
      ∫ t, radialBSpline2D 0 t * radialBSpline2D l (t - y) := by
    simp_rw [radialBSpline2D_succ_apply, show ∀ t, y - t = -(t - y) from fun _ ↦ by abel,
      radialBSpline2D_neg]
  rw [heq x, heq x₀, ← integral_sub (hex x) (hex x₀), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (((hg.comp_sub_right x).sub
    (hg.comp_sub_right x₀)).norm.const_mul (4 / Real.pi)) (Eventually.of_forall fun t ↦ ?_)
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_right (h0_bdd t) (norm_nonneg _)

/-- Exact two-dimensional physics Fourier transform of `radialBSpline2D l`. -/
def radialBSpline2DFourier (l : ℕ) (k : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if k = 0 then 1 else (2 * Real.besselJ 1 (‖k‖ / 2) / (‖k‖ / 2)) ^ (l + 1)

lemma radialBSpline2DFourier_def (l : ℕ) (k : EuclideanSpace ℝ (Fin 2)) :
    radialBSpline2DFourier l k =
      if k = 0 then 1 else (2 * Real.besselJ 1 (‖k‖ / 2) / (‖k‖ / 2)) ^ (l + 1) := by rfl

@[simp, grind =]
theorem radialBSpline2DFourier_zero (l : ℕ) : radialBSpline2DFourier l 0 = 1 := by
  simp [radialBSpline2DFourier]

theorem radialBSpline2DFourier_of_ne_zero (l : ℕ) {k : EuclideanSpace ℝ (Fin 2)} (hk : k ≠ 0) :
    radialBSpline2DFourier l k = (2 * Real.besselJ 1 (‖k‖ / 2) / (‖k‖ / 2)) ^ (l + 1) := by
  simp [radialBSpline2DFourier, hk]

@[simp, grind =]
theorem radialBSpline2DFourier_neg (l : ℕ) (k : EuclideanSpace ℝ (Fin 2)) :
    radialBSpline2DFourier l (-k) = radialBSpline2DFourier l k := by simp [radialBSpline2DFourier]

/-- Small-argument limit $\lim_{s \to 0, s \neq 0} J_1(s) / s = 1 / 2$. -/
theorem tendsto_besselJ_one_div :
    Tendsto (fun s : ℝ ↦ Real.besselJ 1 s / s) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  have hd : HasDerivAt (Real.besselJ 1) (1 / 2) 0 := by
    have h0 := Real.hasDerivAt_besselJ_int 1 0
    have hb0 : Real.besselJ (((1 : ℤ) : ℝ) - 1) 0 = 1 := by norm_num
    have hb2 : Real.besselJ (((1 : ℤ) : ℝ) + 1) 0 = 0 := by norm_num
    rw [hb0, hb2] at h0; simpa using h0
  have hb1 : Real.besselJ 1 0 = 0 := by simp
  exact hd.tendsto_slope_zero.congr fun s ↦ by simp [hb1, div_eq_inv_mul]

/-- `radialBSpline2DFourier l` is continuous at $\mathbf{k} = 0$. -/
theorem continuousAt_radialBSpline2DFourier_zero (l : ℕ) :
    ContinuousAt (radialBSpline2DFourier l) 0 := by
  have h1d : Tendsto (fun s : ℝ ↦ (2 * Real.besselJ 1 s / s) ^ (l + 1)) (𝓝[≠] 0) (𝓝 1) := by
    have h := tendsto_besselJ_one_div.const_mul (2 : ℝ)
    rw [show (2 : ℝ) * (1 / 2) = 1 by ring] at h
    simpa using (h.congr fun s ↦ by ring :
      Tendsto (fun s : ℝ ↦ 2 * Real.besselJ 1 s / s) (𝓝[≠] 0) (𝓝 1)).pow (l + 1)
  rw [ContinuousAt, radialBSpline2DFourier_zero, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.tendsto_nhdsWithin_nhds.mp h1d ε hε
  refine Metric.eventually_nhds_iff.mpr ⟨2 * δ, by positivity, fun k hk ↦ ?_⟩
  by_cases hk0 : k = 0
  · simp [hk0, hε]
  · rw [radialBSpline2DFourier_of_ne_zero l hk0]
    have hpos : 0 < ‖k‖ / 2 := div_pos (norm_pos_iff.mpr hk0) two_pos
    exact hclose hpos.ne' (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hpos]; rw [dist_zero_right] at hk; linarith)

private lemma fourierPhys_eq_fourier {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (f : E → ℂ) (k : E) :
    ∫ x : E, Complex.exp (-Complex.I * (⟪x, k⟫ : ℂ)) * f x = 𝓕 f ((2 * Real.pi)⁻¹ • k) := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [inner_smul_right, smul_eq_mul]
  have h2pi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  congr 1; congr 1; push_cast; field_simp [h2pi_c]

private lemma continuous_fourierPhys {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f : E → ℂ} (hf : Integrable f) :
    Continuous fun k : E ↦ ∫ x : E, Complex.exp (-Complex.I * (⟪x, k⟫ : ℂ)) * f x := by
  simp_rw [fourierPhys_eq_fourier]
  exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf).comp (continuous_const.smul continuous_id)

private lemma fourierPhys_radial_disk_finTwo {R : ℝ} (hR : 0 < R) {u : ℝ → ℝ}
    (hu_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ if ‖x‖ < R then u ‖x‖ else 0) volume)
    {k : EuclideanSpace ℝ (Fin 2)} (hk : k ≠ 0) :
    ∫ x : EuclideanSpace ℝ (Fin 2),
        Complex.exp (-Complex.I * (⟪x, k⟫ : ℂ)) * ((if ‖x‖ < R then u ‖x‖ else 0 : ℝ) : ℂ) =
      ((2 * Real.pi * ∫ r in (0 : ℝ)..R, r * u r * Real.besselJ 0 (r * ‖k‖) : ℝ) : ℂ) := by
  let g : ℝ → ℂ := fun r ↦ if r < R then (u r : ℂ) else 0
  have hg_eq (x : EuclideanSpace ℝ (Fin 2)) :
      ((if ‖x‖ < R then u ‖x‖ else 0 : ℝ) : ℂ) = g ‖x‖ := by
    dsimp only [g]; split_ifs <;> [rfl; exact Complex.ofReal_zero]
  simp_rw [hg_eq]
  rw [MeasureTheory.fourierPhys_radial (n := 2) le_rfl ((funext hg_eq) ▸ hu_int.ofReal) hk,
    show (((2 : ℕ) : ℝ) - 2) / 2 = 0 by norm_num, show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num,
    neg_zero, Real.rpow_zero, Real.rpow_one, mul_one]
  have hIoi : ∫ r in Ioi (0 : ℝ),
        g r * (Real.besselJ 0 (r * ‖k‖) : ℂ) * ((r ^ (1 : ℝ) : ℝ) : ℂ) =
      ∫ r in (0 : ℝ)..R, ((r * u r * Real.besselJ 0 (r * ‖k‖) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]
    have hind : ∫ r in Ioi (0 : ℝ),
          g r * (Real.besselJ 0 (r * ‖k‖) : ℂ) * ((r ^ (1 : ℝ) : ℝ) : ℂ) =
        ∫ r in Ioi (0 : ℝ), (Ioo (0 : ℝ) R).indicator
          (fun r ↦ ((r * u r * Real.besselJ 0 (r * ‖k‖) : ℝ) : ℂ)) r := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      rw [Real.rpow_one]; by_cases hrR : r < R
      · have hmem : r ∈ Ioo (0 : ℝ) R := ⟨hr, hrR⟩
        simp only [g, hrR, ↓reduceIte, indicator_of_mem hmem]; push_cast; ring
      · simp [g, hrR]
    rw [hind, setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self]
  rw [hIoi, intervalIntegral.integral_ofReal, ← Complex.ofReal_mul]

private lemma fourierPhys_radialBSpline2D_zero (k : EuclideanSpace ℝ (Fin 2)) :
    ∫ x, Complex.exp (-Complex.I * (⟪x, k⟫ : ℂ)) * (radialBSpline2D 0 x : ℂ) =
      (radialBSpline2DFourier 0 k : ℂ) := by
  by_cases hk : k = 0
  · subst hk
    have h0 : ∫ x : EuclideanSpace ℝ (Fin 2),
          Complex.exp (-Complex.I * (⟪x, (0 : EuclideanSpace ℝ (Fin 2))⟫ : ℂ)) *
            (radialBSpline2D 0 x : ℂ) = ((∫ x, radialBSpline2D 0 x : ℝ) : ℂ) :=
      (integral_congr_ae (Eventually.of_forall fun x ↦ by simp)).trans integral_ofReal
    rw [h0, integral_radialBSpline2D 0, radialBSpline2DFourier_zero, Complex.ofReal_one]
  · have hk_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk
    have hint0 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        if ‖x‖ < 1 / 2 then 4 / Real.pi else 0) volume := by
      rw [← funext radialBSpline2D_zero]; exact integrable_radialBSpline2D 0
    have hdisk := fourierPhys_radial_disk_finTwo (R := 1 / 2) (by norm_num)
      (u := fun _ ↦ 4 / Real.pi) hint0 hk
    simp_rw [← radialBSpline2D_zero] at hdisk
    let F : ℝ → ℝ := fun r ↦ ((fun y ↦ y * Real.besselJ 1 y) ∘ fun s ↦ s * ‖k‖) r / ‖k‖ ^ 2
    have hd : ∀ r ∈ uIcc (0 : ℝ) (1 / 2), HasDerivAt F (r * Real.besselJ 0 (r * ‖k‖)) r :=
      fun r _ ↦ (((Real.hasDerivAt_mul_besselJ_one (r * ‖k‖)).comp r
        (((hasDerivAt_id r).mul_const ‖k‖).congr_deriv (one_mul ‖k‖))).div_const
        (‖k‖ ^ 2)).congr_deriv (by field_simp [hk_pos.ne'])
    have hJ0 : Continuous (Real.besselJ 0) := by simpa using Real.continuous_besselJ_int 0
    have hbessel : ∫ r in (0 : ℝ)..(1 / 2), r * Real.besselJ 0 (r * ‖k‖) =
        (1 / 2) * Real.besselJ 1 (1 / 2 * ‖k‖) / ‖k‖ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun r : ℝ ↦ r * Real.besselJ 0 (r * ‖k‖)).intervalIntegrable
          0 (1 / 2))]
      dsimp only [F, Function.comp_apply]
      have hb0 : Real.besselJ 1 0 = 0 := by simp
      simp only [zero_mul, hb0, mul_zero, zero_div, sub_zero]; field_simp [hk_pos.ne']
    rw [hdisk, show (fun r : ℝ ↦ r * (4 / Real.pi) * Real.besselJ 0 (r * ‖k‖)) =
      fun r ↦ (4 / Real.pi) * (r * Real.besselJ 0 (r * ‖k‖)) by ext r; ring,
      intervalIntegral.integral_const_mul, hbessel, radialBSpline2DFourier_of_ne_zero 0 hk,
      pow_one, show (1 / 2 : ℝ) * ‖k‖ = ‖k‖ / 2 by ring]
    push_cast; field_simp [Real.pi_ne_zero, hk_pos.ne']; ring

/-- **Exact 2D Fourier transform of the radially symmetric B-splines**:
$\int_{\mathbb{R}^2} e^{-i \langle \mathbf{x}, \mathbf{k} \rangle} S_l(\mathbf{x})\,d\mathbf{x} =
\mathrm{radialBSpline2DFourier}\, l\, \mathbf{k}$. -/
theorem fourierPhys_radialBSpline2D (l : ℕ) (k : EuclideanSpace ℝ (Fin 2)) :
    ∫ x : EuclideanSpace ℝ (Fin 2),
        Complex.exp (-Complex.I * (⟪x, k⟫ : ℂ)) * (radialBSpline2D l x : ℂ) =
      (radialBSpline2DFourier l k : ℂ) := by
  induction l with
  | zero => exact fourierPhys_radialBSpline2D_zero k
  | succ m ih =>
    have hconv_c : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (radialBSpline2D (m + 1) x : ℂ)) =
        ((fun x ↦ (radialBSpline2D 0 x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
          (fun x ↦ (radialBSpline2D m x : ℂ))) := funext fun x ↦ by
      rw [radialBSpline2D_succ_apply, MeasureTheory.convolution_mul]
      exact ((integral_congr_ae (Eventually.of_forall fun _ ↦
        (Complex.ofReal_mul _ _).symm)).trans integral_ofReal).symm
    have hfour := Real.fourier_mul_convolution_eq (E := EuclideanSpace ℝ (Fin 2)) (R := ℂ)
      integrable_radialBSpline2D_zero.ofReal (integrable_radialBSpline2D m).ofReal
      ((2 * Real.pi)⁻¹ • k)
    calc ∫ x, Complex.exp (-Complex.I * (⟪x, k⟫ : ℂ)) * (radialBSpline2D (m + 1) x : ℂ)
        = 𝓕 (fun x ↦ (radialBSpline2D (m + 1) x : ℂ)) ((2 * Real.pi)⁻¹ • k) :=
          fourierPhys_eq_fourier _ k
      _ = 𝓕 ((fun x ↦ (radialBSpline2D 0 x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
            (fun x ↦ (radialBSpline2D m x : ℂ))) ((2 * Real.pi)⁻¹ • k) := by rw [hconv_c]
      _ = 𝓕 (fun x ↦ (radialBSpline2D 0 x : ℂ)) ((2 * Real.pi)⁻¹ • k) *
            𝓕 (fun x ↦ (radialBSpline2D m x : ℂ)) ((2 * Real.pi)⁻¹ • k) := hfour
      _ = (radialBSpline2DFourier 0 k : ℂ) * (radialBSpline2DFourier m k : ℂ) := by
          rw [← fourierPhys_eq_fourier, ← fourierPhys_eq_fourier,
            fourierPhys_radialBSpline2D_zero k, ih]
      _ = (radialBSpline2DFourier (m + 1) k : ℂ) := by
          by_cases hk : k = 0
          · simp [hk]
          · simp only [radialBSpline2DFourier_of_ne_zero _ hk, pow_succ]; push_cast; ring

private lemma exists_seq_single_inv : ∃ seq : ℕ → EuclideanSpace ℝ (Fin 2),
    (∀ n, seq n ≠ 0) ∧ (∀ n, ‖seq n‖ = ((n : ℝ) + 1)⁻¹) ∧ Tendsto seq atTop (𝓝 0) := by
  let seq : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ EuclideanSpace.single 0 (((n : ℝ) + 1)⁻¹)
  have hnorm (n : ℕ) : ‖seq n‖ = ((n : ℝ) + 1)⁻¹ := by
    rw [PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
  refine ⟨seq, fun n h0 ↦ ?_, hnorm, ?_⟩
  · have hn := congrArg norm h0; rw [norm_zero, hnorm] at hn
    exact (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹).ne' hn
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by rw [hnorm, one_div]

/-- Small-wavenumber limit $(J_1(s)/s)^l \to (1/2)^l \neq 1 = \int_{\mathbb{R}^2} S_l$ for
$l \ge 1$. -/
theorem tendsto_besselJ_one_div_pow {l : ℕ} (hl : 1 ≤ l) :
    Tendsto (fun s : ℝ ↦ (Real.besselJ 1 s / s) ^ l) (𝓝[≠] 0) (𝓝 ((1 / 2 : ℝ) ^ l)) ∧
      (∫ x : EuclideanSpace ℝ (Fin 2), radialBSpline2D l x) ≠ (1 / 2 : ℝ) ^ l := by
  refine ⟨tendsto_besselJ_one_div.pow l, ?_⟩
  rw [integral_radialBSpline2D l]
  exact (pow_lt_one₀ (by norm_num) (by norm_num) (by omega) : (1 / 2 : ℝ) ^ l < 1).ne'

/-- For every $l \in \mathbb{N}$, there exists $\mathbf{k} \neq 0$ at which the Fourier transform
of `radialBSpline2D l` differs from $(J_1(\|\mathbf{k}\|) / \|\mathbf{k}\|)^l$. -/
theorem exists_fourierPhys_radialBSpline2D_ne_printed (l : ℕ) :
    ∃ k : EuclideanSpace ℝ (Fin 2), k ≠ 0 ∧
      ∫ x : EuclideanSpace ℝ (Fin 2),
          Complex.exp (-Complex.I * (⟪x, k⟫ : ℂ)) * (radialBSpline2D l x : ℂ) ≠
        (((Real.besselJ 1 ‖k‖ / ‖k‖) ^ l : ℝ) : ℂ) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · let k : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 6
    have hk_norm : ‖k‖ = 6 := by simp [k, PiLp.norm_single]
    have hk_ne : k ≠ 0 := fun h ↦ by simp [h] at hk_norm
    refine ⟨k, hk_ne, ?_⟩
    rw [fourierPhys_radialBSpline2D 0 k, radialBSpline2DFourier_of_ne_zero 0 hk_ne, hk_norm,
      pow_zero, pow_one, ne_eq, Complex.ofReal_inj]
    have h1 := Real.abs_besselJ_natCast_le_one 1 3
    norm_num at h1; linarith [(le_abs_self _).trans h1]
  · by_contra! hall
    obtain ⟨seq, hne, hnorm, ht0⟩ := exists_seq_single_inv
    have htNE : Tendsto (fun n : ℕ ↦ ‖seq n‖) atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by rw [hnorm, one_div])
        (Eventually.of_forall fun n ↦ norm_ne_zero_iff.mpr (hne n))
    have hL : Tendsto (fun n : ℕ ↦ radialBSpline2DFourier l (seq n)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, radialBSpline2DFourier_zero] using
        (continuousAt_radialBSpline2DFourier_zero l).tendsto.comp ht0
    have hlim := tendsto_nhds_unique hL (((tendsto_besselJ_one_div_pow hl).1.comp htNE).congr
      fun n ↦ by
        have hc := hall (seq n) (hne n)
        rw [fourierPhys_radialBSpline2D] at hc; exact (Complex.ofReal_injective hc).symm)
    linarith [pow_lt_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hl.ne']

/-- Specialization at $l = 1$ refuting $J_1(\|\mathbf{k}\|) / \|\mathbf{k}\|$ for $S_1$. -/
theorem exists_fourierPhys_radialBSpline2D_one_ne_printed :
    ∃ k : EuclideanSpace ℝ (Fin 2), k ≠ 0 ∧
      ∫ x : EuclideanSpace ℝ (Fin 2),
          Complex.exp (-Complex.I * (⟪x, k⟫ : ℂ)) * (radialBSpline2D 1 x : ℂ) ≠
        ((Real.besselJ 1 ‖k‖ / ‖k‖ : ℝ) : ℂ) := by
  simpa using exists_fourierPhys_radialBSpline2D_ne_printed 1

/-- Specialization at $l = 0$ refuting $(J_1(\|\mathbf{k}\|) / \|\mathbf{k}\|)^0$ for $S_0$. -/
theorem exists_fourierPhys_radialBSpline2D_zero_ne_printed :
    ∃ k : EuclideanSpace ℝ (Fin 2), k ≠ 0 ∧
      ∫ x : EuclideanSpace ℝ (Fin 2),
          Complex.exp (-Complex.I * (⟪x, k⟫ : ℂ)) * (radialBSpline2D 0 x : ℂ) ≠
        (((Real.besselJ 1 ‖k‖ / ‖k‖) ^ 0 : ℝ) : ℂ) :=
  exists_fourierPhys_radialBSpline2D_ne_printed 0

/-! ### Part 2: Spatially Truncated Gaussians via `Complex.erf` -/

private lemma erf_mul_I_re (y : ℝ) : (Complex.erf (Complex.I * (y : ℂ))).re = 0 := by
  have hsum := Complex.reCLM.hasSum (Complex.hasSum_erf (Complex.I * (y : ℂ)))
  have hterm : (fun n : ℕ ↦ Complex.reCLM ((2 / Real.sqrt Real.pi : ℂ) *
      ((-1 : ℂ) ^ n * (Complex.I * (y : ℂ)) ^ (2 * n + 1) /
        ((Nat.factorial n : ℂ) * (2 * n + 1 : ℂ))))) = fun _ ↦ (0 : ℝ) := funext fun n ↦ by
    have hIpow : (-1 : ℂ) ^ n * (Complex.I * (y : ℂ)) ^ (2 * n + 1) =
        ((y ^ (2 * n + 1) : ℝ) : ℂ) * Complex.I := by
      rw [mul_pow, pow_succ, pow_mul, Complex.I_sq, Complex.ofReal_pow]
      have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
        rw [← mul_pow]; norm_num
      linear_combination (y : ℂ) ^ (2 * n + 1) * Complex.I * hsign
    have hrew : (2 / Real.sqrt Real.pi : ℂ) *
        ((-1 : ℂ) ^ n * (Complex.I * (y : ℂ)) ^ (2 * n + 1) /
          ((Nat.factorial n : ℂ) * (2 * n + 1 : ℂ))) =
        (((2 / Real.sqrt Real.pi) *
          (y ^ (2 * n + 1) / ((Nat.factorial n : ℝ) * (2 * n + 1 : ℝ))) : ℝ) : ℂ) * Complex.I := by
      rw [hIpow]; push_cast; ring
    dsimp only [Complex.reCLM_apply]
    rw [hrew, Complex.re_ofReal_mul, Complex.I_re, mul_zero]
  rw [hterm] at hsum
  exact hsum.unique (hasSum_zero)

/-- **Exact 1D truncated Gaussian Fourier transform**: for $\sigma > 0$, $R > 0$, and
$k \in \mathbb{R}$,
$\int_{-R}^R \frac{1}{\sqrt{2\pi\sigma^2}} e^{-x^2/(2\sigma^2)} e^{-i k x}\,dx =
e^{-\sigma^2 k^2 / 2}\,\mathrm{Re}\,\mathrm{erf}\!\left(\frac{R}{\sqrt{2}\sigma} +
i\frac{k\sigma}{\sqrt{2}}\right)$. -/
theorem fourierPhys_truncGaussian1D {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R) (k : ℝ) :
    ∫ x in (-R)..R,
        ((1 / Real.sqrt (2 * Real.pi * σ ^ 2) * Real.exp (-x ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) =
      ((Real.exp (-σ ^ 2 * k ^ 2 / 2) *
        (Complex.erf ((R / (Real.sqrt 2 * σ) : ℝ) +
          Complex.I * (k * σ / Real.sqrt 2 : ℝ))).re : ℝ) : ℂ) := by
  set c : ℝ := 1 / Real.sqrt (2 * Real.pi * σ ^ 2)
  set a : ℝ := Real.sqrt 2 * σ
  set b : ℝ := k * σ / Real.sqrt 2
  let h : ℝ → ℂ := fun x ↦
    ((c * Real.exp (-x ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))
  have hh_cont : Continuous h := by dsimp only [h]; fun_prop
  let L : ℝ → ℂ := fun r ↦ ∫ x in (-r)..r, h x
  let M : ℝ → ℂ := fun r ↦
    ((Real.exp (-σ ^ 2 * k ^ 2 / 2) * (Complex.erf ((r / a : ℝ) + Complex.I * (b : ℂ))).re : ℝ) : ℂ)
  have hdL : ∀ r : ℝ, HasDerivAt L
      (((2 * c * Real.exp (-r ^ 2 / (2 * σ ^ 2)) * Real.cos (k * r) : ℝ) : ℂ)) r := fun r ↦ by
    have hsplit : L = fun s : ℝ ↦ (∫ x in (0 : ℝ)..s, h x) -
        ((fun u : ℝ ↦ ∫ x in (0 : ℝ)..u, h x) ∘ Neg.neg) s := funext fun s ↦ by
      dsimp only [L, Function.comp_apply, Neg.neg]
      rw [sub_eq_add_neg, ← intervalIntegral.integral_symm, add_comm,
        intervalIntegral.integral_add_adjacent_intervals (hh_cont.intervalIntegrable (-s) 0)
          (hh_cont.intervalIntegrable 0 s)]
    rw [hsplit]
    have hd1 := (hh_cont.integral_hasStrictDerivAt 0 r).hasDerivAt
    have hd2 : HasDerivAt ((fun u : ℝ ↦ ∫ x in (0 : ℝ)..u, h x) ∘ Neg.neg) (-h (-r)) r :=
      (((hh_cont.integral_hasStrictDerivAt 0 (-r)).hasDerivAt).scomp r
        (hasDerivAt_neg r)).congr_deriv (neg_one_smul ℝ (h (-r)))
    refine (hd1.sub hd2).congr_deriv ?_
    dsimp only [h]
    rw [neg_sq, sub_neg_eq_add, Complex.ofReal_neg, mul_neg,
      show -(-Complex.I * (k : ℂ) * (r : ℂ)) = Complex.I * (k : ℂ) * (r : ℂ) by ring, ← mul_add]
    have hcos : Complex.exp (-Complex.I * (k : ℂ) * (r : ℂ)) +
          Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) = 2 * (Real.cos (k * r) : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos]; push_cast
      rw [show ((k : ℂ) * (r : ℂ)) * Complex.I = Complex.I * (k : ℂ) * (r : ℂ) by ring,
        show -((k : ℂ) * (r : ℂ)) * Complex.I = -Complex.I * (k : ℂ) * (r : ℂ) by ring]; ring
    rw [hcos]; push_cast; ring
  have hdM : ∀ r : ℝ, HasDerivAt M
      (((2 * c * Real.exp (-r ^ 2 / (2 * σ ^ 2)) * Real.cos (k * r) : ℝ) : ℂ)) r := fun r ↦ by
    let γ : ℝ → ℂ := fun s ↦ ((s / a : ℝ) : ℂ) + Complex.I * (b : ℂ)
    have hdγ : HasDerivAt γ (((1 / a : ℝ) : ℂ)) r := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s / a) (1 / a) r :=
        ((hasDerivAt_id r).div_const a).congr_deriv (by ring)
      simpa [γ] using h1.ofReal_comp.add_const (Complex.I * (b : ℂ))
    have hdre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r
      ((Complex.hasDerivAt_erf (γ r)).comp r hdγ)
    refine ((hdre.const_mul (Real.exp (-σ ^ 2 * k ^ 2 / 2))).ofReal_comp).congr_deriv ?_
    congr 1
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hexp_sq : -(γ r) ^ 2 =
        (((-r ^ 2 / (2 * σ ^ 2) + σ ^ 2 * k ^ 2 / 2 : ℝ) : ℂ) +
          ((-k * r : ℝ) : ℂ) * Complex.I) := by
      dsimp only [γ, a, b]
      have hre_p : -(r / (Real.sqrt 2 * σ)) ^ 2 + (k * σ / Real.sqrt 2) ^ 2 =
          -r ^ 2 / (2 * σ ^ 2) + σ ^ 2 * k ^ 2 / 2 := by
        field_simp [hs2_ne, hσ.ne']; rw [hs2_sq]; ring
      have him_p : -(2 * (r / (Real.sqrt 2 * σ)) * (k * σ / Real.sqrt 2)) = -k * r := by
        field_simp [hs2_ne, hσ.ne']; rw [hs2_sq]; ring
      rw [← hre_p, ← him_p]; push_cast
      linear_combination -((k : ℂ) * (σ : ℂ) / (Real.sqrt 2 : ℂ)) ^ 2 * Complex.I_sq
    have hcexp_re : (Complex.exp (-(γ r) ^ 2)).re =
        Real.exp (-r ^ 2 / (2 * σ ^ 2)) * Real.exp (σ ^ 2 * k ^ 2 / 2) * Real.cos (k * r) := by
      rw [hexp_sq, Complex.exp_add, ← Complex.ofReal_exp, Complex.re_ofReal_mul,
        Complex.exp_ofReal_mul_I_re, show -k * r = -(k * r) by ring, Real.cos_neg, Real.exp_add]
    have hc_eq : 2 / (Real.sqrt Real.pi * a) = 2 * c := by
      dsimp only [c, a]
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        Real.sqrt_mul zero_le_two, Real.sqrt_sq hσ.le]; ring
    have hprod_re : (((2 / Real.sqrt Real.pi : ℂ) * Complex.exp (-(γ r) ^ 2) *
          (((1 / a : ℝ) : ℂ))).re) = (2 * c) * (Complex.exp (-(γ r) ^ 2)).re := by
      rw [show (2 / Real.sqrt Real.pi : ℂ) * Complex.exp (-(γ r) ^ 2) * (((1 / a : ℝ) : ℂ)) =
        (((2 / (Real.sqrt Real.pi * a) : ℝ) : ℂ)) * Complex.exp (-(γ r) ^ 2) by push_cast; ring,
        Complex.re_ofReal_mul, hc_eq]
    have hexp_cancel : Real.exp (-σ ^ 2 * k ^ 2 / 2) * Real.exp (σ ^ 2 * k ^ 2 / 2) = 1 := by
      rw [← Real.exp_add, show -σ ^ 2 * k ^ 2 / 2 + σ ^ 2 * k ^ 2 / 2 = 0 by ring, Real.exp_zero]
    dsimp only [Complex.reCLM_apply]
    rw [hprod_re, hcexp_re]
    linear_combination 2 * c * Real.exp (-r ^ 2 / (2 * σ ^ 2)) * Real.cos (k * r) * hexp_cancel
  let g' : ℝ → ℂ := fun r ↦ ((2 * c * Real.exp (-r ^ 2 / (2 * σ ^ 2)) * Real.cos (k * r) : ℝ) : ℂ)
  have hg'_int : IntervalIntegrable g' volume 0 R :=
    (by dsimp only [g']; fun_prop : Continuous g').intervalIntegrable 0 R
  have hL_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le
    (fun r _ ↦ (hdL r).continuousAt.continuousWithinAt) (fun r _ ↦ hdL r) hg'_int
  have hM_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le
    (fun r _ ↦ (hdM r).continuousAt.continuousWithinAt) (fun r _ ↦ hdM r) hg'_int
  have hL0 : L 0 = 0 := by simp [L]
  have hM0 : M 0 = 0 := by
    dsimp only [M]; rw [zero_div, Complex.ofReal_zero, zero_add, erf_mul_I_re, mul_zero,
      Complex.ofReal_zero]
  rw [hL0, sub_zero] at hL_ftc; rw [hM0, sub_zero] at hM_ftc
  exact hL_ftc.symm.trans hM_ftc

/-- Two-dimensional radially truncated Gaussian with the $(2\pi\sigma^2)^{-1/2}$ prefactor written
in Appendix A of `arXiv:2403.13911v3`. -/
def truncGaussian2DPaper (R σ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if ‖x‖ < R then (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2)) else 0

lemma truncGaussian2DPaper_def (R σ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    truncGaussian2DPaper R σ x = if ‖x‖ < R then
      (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2)) else 0 := by rfl

@[simp, grind =]
theorem truncGaussian2DPaper_neg (R σ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    truncGaussian2DPaper R σ (-x) = truncGaussian2DPaper R σ x := by simp [truncGaussian2DPaper]

/-- Two-dimensional radially truncated Gaussian with unit-mass prefactor $(2\pi\sigma^2)^{-1}$. -/
def truncGaussian2D (R σ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if ‖x‖ < R then (1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2)) else 0

lemma truncGaussian2D_def (R σ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    truncGaussian2D R σ x = if ‖x‖ < R then
      (1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2)) else 0 := by rfl

@[simp, grind =]
theorem truncGaussian2D_neg (R σ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    truncGaussian2D R σ (-x) = truncGaussian2D R σ x := by simp [truncGaussian2D]

/-- For $\sigma > 0$, `truncGaussian2DPaper R σ` equals
$\sqrt{2\pi}\sigma \cdot \mathrm{truncGaussian2D}\,R\,\sigma$. -/
theorem truncGaussian2DPaper_eq_mul_truncGaussian2D (R : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    truncGaussian2DPaper R σ x = Real.sqrt (2 * Real.pi) * σ * truncGaussian2D R σ x := by
  rw [truncGaussian2DPaper_def, truncGaussian2D_def]; split_ifs
  · have hs : Real.sqrt (2 * Real.pi * σ ^ 2) = Real.sqrt (2 * Real.pi) * σ := by
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Real.sqrt_sq hσ.le]
    have hs2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [hs]; field_simp [hs2pi, hσ.ne', Real.pi_ne_zero]
    rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  · ring

/-- `truncGaussian2D R σ` is integrable on `EuclideanSpace ℝ (Fin 2)`. -/
theorem integrable_truncGaussian2D (R σ : ℝ) : Integrable (truncGaussian2D R σ) volume := by
  have heq : truncGaussian2D R σ = (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator
      (fun x ↦ (1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2))) := by
    ext x; simp [truncGaussian2D_def, Set.indicator, Metric.mem_ball, dist_zero_right]
  rw [heq, integrable_indicator_iff measurableSet_ball]
  exact ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
    (1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2))
    ).continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
    Metric.ball_subset_closedBall

/-- `truncGaussian2DPaper R σ` is integrable on `EuclideanSpace ℝ (Fin 2)` for $\sigma > 0$. -/
theorem integrable_truncGaussian2DPaper (R : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (truncGaussian2DPaper R σ) volume := by
  rw [funext (truncGaussian2DPaper_eq_mul_truncGaussian2D R hσ)]
  exact (integrable_truncGaussian2D R σ).const_mul _

/-- **Exact 2D radial Fourier--Bessel formula for `truncGaussian2D`**: for $R > 0$, $\sigma > 0$,
and every $\mathbf{k} \in \mathbb{R}^2$,
$\int_{\mathbb{R}^2} e^{-i \langle \mathbf{x}, \mathbf{k} \rangle}
\mathrm{truncGaussian2D}(R, \sigma, \mathbf{x})\,d\mathbf{x} =
\frac{1}{\sigma^2} \int_0^R r e^{-r^2 / (2\sigma^2)} J_0(r \|\mathbf{k}\|)\,dr$. -/
theorem fourierPhys_truncGaussian2D {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ)
    (k : EuclideanSpace ℝ (Fin 2)) :
    ∫ x : EuclideanSpace ℝ (Fin 2),
        Complex.exp (-Complex.I * (⟪x, k⟫ : ℂ)) * (truncGaussian2D R σ x : ℂ) =
      (((1 / σ ^ 2) * ∫ r in (0 : ℝ)..R,
        r * Real.exp (-r ^ 2 / (2 * σ ^ 2)) * Real.besselJ 0 (r * ‖k‖) : ℝ) : ℂ) := by
  have hne : ∀ q : EuclideanSpace ℝ (Fin 2), q ≠ 0 →
      ∫ x, Complex.exp (-Complex.I * (⟪x, q⟫ : ℂ)) * (truncGaussian2D R σ x : ℂ) =
        (((1 / σ ^ 2) * ∫ r in (0 : ℝ)..R,
          r * Real.exp (-r ^ 2 / (2 * σ ^ 2)) * Real.besselJ 0 (r * ‖q‖) : ℝ) : ℂ) := fun q hq ↦ by
    have hint_g : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        if ‖x‖ < R then (1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2))
        else 0) volume := by
      rw [← funext (truncGaussian2D_def R σ)]; exact integrable_truncGaussian2D R σ
    have hdisk := fourierPhys_radial_disk_finTwo hR
      (u := fun r ↦ (1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-r ^ 2 / (2 * σ ^ 2))) hint_g hq
    simp_rw [← truncGaussian2D_def] at hdisk
    rw [hdisk, show (fun r : ℝ ↦
        r * ((1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-r ^ 2 / (2 * σ ^ 2))) *
          Real.besselJ 0 (r * ‖q‖)) =
      fun r ↦ (1 / (2 * Real.pi * σ ^ 2)) *
        (r * Real.exp (-r ^ 2 / (2 * σ ^ 2)) * Real.besselJ 0 (r * ‖q‖)) by ext r; ring,
      intervalIntegral.integral_const_mul]
    set I : ℝ := ∫ r in (0 : ℝ)..R, r * Real.exp (-r ^ 2 / (2 * σ ^ 2)) * Real.besselJ 0 (r * ‖q‖)
    congr 1; field_simp [Real.pi_ne_zero, hσ.ne']
  by_cases hk : k = 0
  · subst hk
    obtain ⟨seq, hseq_ne, _, ht0⟩ := exists_seq_single_inv
    have hL_cont := continuous_fourierPhys (integrable_truncGaussian2D R σ).ofReal
    have hJ0_1d : Continuous (Real.besselJ 0) := by simpa using Real.continuous_besselJ_int 0
    have hJ0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        p.2 * Real.exp (-p.2 ^ 2 / (2 * σ ^ 2)) * Real.besselJ 0 (p.2 * ‖p.1‖) := by fun_prop
    have hR_cont : Continuous fun q : EuclideanSpace ℝ (Fin 2) ↦
        (((1 / σ ^ 2) * ∫ r in (0 : ℝ)..R,
          r * Real.exp (-r ^ 2 / (2 * σ ^ 2)) * Real.besselJ 0 (r * ‖q‖) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hJ0 0 R))
    exact tendsto_nhds_unique (hL_cont.continuousAt.tendsto.comp ht0)
      ((hR_cont.continuousAt.tendsto.comp ht0).congr fun n ↦ (hne (seq n) (hseq_ne n)).symm)
  · exact hne k hk

/-- **Exact 2D radial Fourier--Bessel formula for `truncGaussian2DPaper`**. -/
theorem fourierPhys_truncGaussian2DPaper {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ)
    (k : EuclideanSpace ℝ (Fin 2)) :
    ∫ x : EuclideanSpace ℝ (Fin 2),
        Complex.exp (-Complex.I * (⟪x, k⟫ : ℂ)) * (truncGaussian2DPaper R σ x : ℂ) =
      (((Real.sqrt (2 * Real.pi) / σ) * ∫ r in (0 : ℝ)..R,
        r * Real.exp (-r ^ 2 / (2 * σ ^ 2)) * Real.besselJ 0 (r * ‖k‖) : ℝ) : ℂ) := by
  have hfac : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (-Complex.I * (⟪x, k⟫ : ℂ)) * (truncGaussian2DPaper R σ x : ℂ)) =
      fun x ↦ ((Real.sqrt (2 * Real.pi) * σ : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * (⟪x, k⟫ : ℂ)) * (truncGaussian2D R σ x : ℂ)) := by
    ext x; rw [truncGaussian2DPaper_eq_mul_truncGaussian2D R hσ x]; push_cast; ring
  rw [hfac, integral_const_mul, fourierPhys_truncGaussian2D hR hσ k, ← Complex.ofReal_mul]
  set I : ℝ := ∫ r in (0 : ℝ)..R, r * Real.exp (-r ^ 2 / (2 * σ ^ 2)) * Real.besselJ 0 (r * ‖k‖)
  congr 1; field_simp [hσ.ne']

/-- Exact $L^1$ mass of `truncGaussian2D R σ` ($R > 0$, $\sigma > 0$):
$1 - e^{-R^2 / (2\sigma^2)}$. -/
theorem integral_truncGaussian2D {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ) :
    ∫ x : EuclideanSpace ℝ (Fin 2), truncGaussian2D R σ x =
      1 - Real.exp (-R ^ 2 / (2 * σ ^ 2)) := by
  have h0 := fourierPhys_truncGaussian2D hR hσ 0
  have hlhs : ∫ x : EuclideanSpace ℝ (Fin 2),
        Complex.exp (-Complex.I * (⟪x, (0 : EuclideanSpace ℝ (Fin 2))⟫ : ℂ)) *
          (truncGaussian2D R σ x : ℂ) = ((∫ x, truncGaussian2D R σ x : ℝ) : ℂ) :=
    (integral_congr_ae (Eventually.of_forall fun x ↦ by simp)).trans integral_ofReal
  rw [norm_zero, hlhs, Complex.ofReal_inj] at h0
  simp only [mul_zero, Real.besselJ_zero_zero, mul_one] at h0; rw [h0]
  let G : ℝ → ℝ := fun r ↦ -σ ^ 2 * Real.exp (-r ^ 2 / (2 * σ ^ 2))
  have hdG : ∀ r ∈ uIcc (0 : ℝ) R, HasDerivAt G (r * Real.exp (-r ^ 2 / (2 * σ ^ 2))) r :=
      fun r _ ↦ by
    have hq : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / (2 * σ ^ 2)) (-r / σ ^ 2) r :=
      (((hasDerivAt_pow 2 r).neg).div_const (2 * σ ^ 2)).congr_deriv
        (by push_cast; field_simp [hσ.ne'])
    exact (hq.exp.const_mul (-σ ^ 2)).congr_deriv (by field_simp [hσ.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdG
    ((by fun_prop : Continuous fun r : ℝ ↦ r * Real.exp (-r ^ 2 / (2 * σ ^ 2))).intervalIntegrable
      0 R)]
  dsimp only [G]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero, mul_one]
  set E : ℝ := Real.exp (-R ^ 2 / (2 * σ ^ 2)); field_simp [hσ.ne']; ring

/-- Exact $L^1$ mass of `truncGaussian2DPaper R σ` ($R > 0$, $\sigma > 0$):
$\sqrt{2\pi}\sigma (1 - e^{-R^2 / (2\sigma^2)})$. -/
theorem integral_truncGaussian2DPaper {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ) :
    ∫ x : EuclideanSpace ℝ (Fin 2), truncGaussian2DPaper R σ x =
      Real.sqrt (2 * Real.pi) * σ * (1 - Real.exp (-R ^ 2 / (2 * σ ^ 2))) := by
  rw [funext (truncGaussian2DPaper_eq_mul_truncGaussian2D R hσ), integral_const_mul,
    integral_truncGaussian2D hR hσ, mul_assoc]

/-- At $\sigma = 1$, $R = \sqrt{2}$, and $\mathbf{k} = 0$, the two-dimensional transforms
$1 - e^{-1}$ and $\sqrt{2\pi}(1 - e^{-1})$ strictly bracket $\mathrm{erf}(1)$. -/
theorem truncGaussian2D_zero_lt_erf_one_lt_truncGaussian2DPaper :
    ∫ x : EuclideanSpace ℝ (Fin 2), truncGaussian2D (Real.sqrt 2) 1 x < TauCeti.Real.erf 1 ∧
      TauCeti.Real.erf 1 <
        ∫ x : EuclideanSpace ℝ (Fin 2), truncGaussian2DPaper (Real.sqrt 2) 1 x := by
  have hR : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have h2d : ∫ x, truncGaussian2D (Real.sqrt 2) 1 x = 1 - Real.exp (-1) := by
    rw [integral_truncGaussian2D hR one_pos, Real.sq_sqrt zero_le_two]; ring_nf
  have h2dp : ∫ x, truncGaussian2DPaper (Real.sqrt 2) 1 x =
      Real.sqrt (2 * Real.pi) * (1 - Real.exp (-1)) := by
    rw [integral_truncGaussian2DPaper hR one_pos, Real.sq_sqrt zero_le_two]; ring_nf
  have hsqrt4 : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [h2d, h2dp]; refine ⟨?_, ?_⟩
  · have hexp_inv : 1 / 3 < Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 3) (Real.exp_pos 1)).mpr
        (Real.exp_one_lt_d9.trans (by norm_num))
    have hint_ge : 2 / 3 ≤ ∫ t in (0 : ℝ)..1, Real.exp (-t ^ 2) := by
      have hpoly : ∫ t in (0 : ℝ)..1, (1 - t ^ 2) = 2 / 3 := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const
          ((continuous_pow 2).intervalIntegrable 0 1),
          intervalIntegral.integral_const, integral_pow]; norm_num
      rw [← hpoly]
      exact intervalIntegral.integral_mono_on zero_le_one
        ((by fun_prop : Continuous fun t : ℝ ↦ 1 - t ^ 2).intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable 0 1)
        fun t _ ↦ by linarith [Real.add_one_le_exp (-t ^ 2)]
    have h2_div : 1 < 2 / Real.sqrt Real.pi :=
      (one_lt_div (Real.sqrt_pos.mpr Real.pi_pos)).mpr
        ((Real.sqrt_lt_sqrt Real.pi_pos.le Real.pi_lt_four).trans_eq hsqrt4.symm)
    rw [TauCeti.Real.erf_def]; nlinarith
  · have herf_lt : TauCeti.Real.erf 1 < 1 := TauCeti.Real.erf_lt_one 1
    have hexp_inv_le : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact (inv_le_inv₀ (Real.exp_pos 1) two_pos).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have hsqrt_gt : 2 < Real.sqrt (2 * Real.pi) :=
      hsqrt4.trans_lt (Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_three]))
    nlinarith

private lemma eventually_fourierPhys_ne {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Integrable f)
    {g : EuclideanSpace ℝ (Fin 2) → ℂ} (hg : Continuous g) (hne : ((∫ x, f x : ℝ) : ℂ) ≠ g 0) :
    ∀ᶠ k in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      ∫ x, Complex.exp (-Complex.I * (⟪x, k⟫ : ℂ)) * (f x : ℂ) ≠ g k := by
  have hf0 : ∫ x, Complex.exp (-Complex.I * (⟪x, (0 : EuclideanSpace ℝ (Fin 2))⟫ : ℂ)) *
      (f x : ℂ) = ((∫ x, f x : ℝ) : ℂ) :=
    (integral_congr_ae (Eventually.of_forall fun x ↦ by simp)).trans integral_ofReal
  exact ((continuous_fourierPhys hf.ofReal).continuousAt.tendsto.sub
    hg.continuousAt.tendsto).eventually_ne (sub_ne_zero.mpr (hf0 ▸ hne)) |>
    Filter.Eventually.mono <| fun _ hk ↦ sub_ne_zero.mp hk

/-- At $\sigma = 1$ and $R = \sqrt{2}$, there exists $\mathbf{k} \neq 0$ at which both
`truncGaussian2D` and `truncGaussian2DPaper` disagree with the one-dimensional error-function
expression evaluated at $\|\mathbf{k}\|$. -/
theorem exists_fourierPhys_truncGaussian2D_ne_erf_formula :
    ∃ k : EuclideanSpace ℝ (Fin 2), k ≠ 0 ∧
      ∫ x : EuclideanSpace ℝ (Fin 2),
          Complex.exp (-Complex.I * (⟪x, k⟫ : ℂ)) *
            (truncGaussian2D (Real.sqrt 2) 1 x : ℂ) ≠
        ((Real.exp (-1 ^ 2 * ‖k‖ ^ 2 / 2) *
          (Complex.erf ((Real.sqrt 2 / (Real.sqrt 2 * 1) : ℝ) +
            Complex.I * (‖k‖ * 1 / Real.sqrt 2 : ℝ))).re : ℝ) : ℂ) ∧
      ∫ x : EuclideanSpace ℝ (Fin 2),
          Complex.exp (-Complex.I * (⟪x, k⟫ : ℂ)) *
            (truncGaussian2DPaper (Real.sqrt 2) 1 x : ℂ) ≠
        ((Real.exp (-1 ^ 2 * ‖k‖ ^ 2 / 2) *
          (Complex.erf ((Real.sqrt 2 / (Real.sqrt 2 * 1) : ℝ) +
            Complex.I * (‖k‖ * 1 / Real.sqrt 2 : ℝ))).re : ℝ) : ℂ) := by
  let g : EuclideanSpace ℝ (Fin 2) → ℂ := fun k ↦
    ((Real.exp (-1 ^ 2 * ‖k‖ ^ 2 / 2) *
      (Complex.erf ((Real.sqrt 2 / (Real.sqrt 2 * 1) : ℝ) +
        Complex.I * (‖k‖ * 1 / Real.sqrt 2 : ℝ))).re : ℝ) : ℂ)
  have hg_cont : Continuous g := by
    have herf_c : Continuous Complex.erf := Complex.differentiable_erf.continuous
    dsimp only [g]; fun_prop
  obtain ⟨hlt1, hlt2⟩ := truncGaussian2D_zero_lt_erf_one_lt_truncGaussian2DPaper
  have hg0 : g 0 = (TauCeti.Real.erf 1 : ℂ) := by
    dsimp only [g]
    have hs2 : Real.sqrt 2 / (Real.sqrt 2 * 1) = 1 := by
      rw [mul_one, div_self (Real.sqrt_pos.mpr two_pos).ne']
    rw [norm_zero, hs2, show ((1 : ℝ) : ℂ) + Complex.I * ((0 * 1 / Real.sqrt 2 : ℝ) : ℂ) =
      ((1 : ℝ) : ℂ) by push_cast; ring, Complex.erf_ofReal, Complex.ofReal_re]
    congr 1; norm_num
  have hev := (eventually_fourierPhys_ne (integrable_truncGaussian2D _ _) hg_cont
    (hg0 ▸ Complex.ofReal_inj.not.mpr hlt1.ne)).and
    (eventually_fourierPhys_ne (integrable_truncGaussian2DPaper _ one_pos) hg_cont
      (hg0 ▸ Complex.ofReal_inj.not.mpr hlt2.ne'))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let k₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (r / 2)
  have hk₀_norm : ‖k₀‖ = r / 2 := by rw [PiLp.norm_single, Real.norm_of_nonneg (half_pos hr).le]
  refine ⟨k₀, fun h ↦ ?_, hball (by rw [dist_zero_right, hk₀_norm]; linarith)⟩
  have hn := congrArg norm h; rw [norm_zero, hk₀_norm] at hn; linarith

/-! ### Part 3: Manufactured 2D Gaussian Poisson Solution via `Real.expIntegralSeries` -/

private lemma contDiff_expIntegralSeries : ContDiff ℝ ⊤ Real.expIntegralSeries := by
  have hcd_C : ContDiff ℝ ⊤ SiegelShidlovsky.complexExpIntegralSeries :=
    SiegelShidlovsky.differentiable_complexExpIntegralSeries.contDiff.restrict_scalars ℝ
  have hfun : Real.expIntegralSeries =
      fun x : ℝ ↦ Complex.reCLM (SiegelShidlovsky.complexExpIntegralSeries (Complex.ofRealCLM x)) :=
    funext fun x ↦ by
      simp only [Complex.reCLM_apply, Complex.ofRealCLM_apply,
        SiegelShidlovsky.complexExpIntegralSeries_ofReal, Complex.ofReal_re]
  rw [hfun]
  exact Complex.reCLM.contDiff.comp (hcd_C.comp Complex.ofRealCLM.contDiff)

/-- Two-dimensional multi-particle Gaussian charge density
$\rho(\mathbf{x}) = \frac{q}{2\pi\sigma^2} \sum_j \exp(-\|\mathbf{X}_j - \mathbf{x}\|^2 /
(2\sigma^2))$. -/
def gaussianCharge2D {Np : ℕ} (q σ : ℝ) (X : Fin Np → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (q / (2 * Real.pi * σ ^ 2)) * ∑ j, Real.exp (-‖X j - x‖ ^ 2 / (2 * σ ^ 2))

lemma gaussianCharge2D_def {Np : ℕ} (q σ : ℝ) (X : Fin Np → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : gaussianCharge2D q σ X x =
    (q / (2 * Real.pi * σ ^ 2)) * ∑ j, Real.exp (-‖X j - x‖ ^ 2 / (2 * σ ^ 2)) := by rfl

/-- Smooth repaired two-dimensional electrostatic potential for `gaussianCharge2D`, expressed via
`Real.expIntegralSeries`. -/
def gaussianPotential2D {Np : ℕ} (q σ : ℝ) (X : Fin Np → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (q / (4 * Real.pi)) * ∑ j, (Real.eulerMascheroniConstant - Real.log (2 * σ ^ 2) +
    Real.expIntegralSeries (-‖X j - x‖ ^ 2 / (2 * σ ^ 2)))

lemma gaussianPotential2D_def {Np : ℕ} (q σ : ℝ) (X : Fin Np → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : gaussianPotential2D q σ X x =
    (q / (4 * Real.pi)) * ∑ j, (Real.eulerMascheroniConstant - Real.log (2 * σ ^ 2) +
      Real.expIntegralSeries (-‖X j - x‖ ^ 2 / (2 * σ ^ 2))) := by rfl

/-- Printed positive-argument potential formula from Section 4.1 of `arXiv:2403.13911v3`, using
`Real.cauchyExpIntegral`. -/
def gaussianPotential2DPrinted {Np : ℕ} (q σ : ℝ) (X : Fin Np → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (q / (4 * Real.pi)) * ∑ j,
    -(Real.cauchyExpIntegral (‖X j - x‖ ^ 2 / (2 * σ ^ 2)) - Real.log (‖X j - x‖ ^ 2))

lemma gaussianPotential2DPrinted_def {Np : ℕ} (q σ : ℝ) (X : Fin Np → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : gaussianPotential2DPrinted q σ X x =
    (q / (4 * Real.pi)) * ∑ j,
      -(Real.cauchyExpIntegral (‖X j - x‖ ^ 2 / (2 * σ ^ 2)) - Real.log (‖X j - x‖ ^ 2)) := by
  rfl

/-- Away from particle centers (`∀ j, x ≠ X j`), `gaussianPotential2D` agrees identically with
$\frac{q}{4\pi}\sum_j (\mathrm{Ei}(-\|\mathbf{X}_j - \mathbf{x}\|^2 / (2\sigma^2)) -
\log(\|\mathbf{X}_j - \mathbf{x}\|^2))$. -/
theorem gaussianPotential2D_eq_cauchyExpIntegral {Np : ℕ} (q : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (X : Fin Np → EuclideanSpace ℝ (Fin 2)) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ j, x ≠ X j) :
    gaussianPotential2D q σ X x = (q / (4 * Real.pi)) * ∑ j,
      (Real.cauchyExpIntegral (-‖X j - x‖ ^ 2 / (2 * σ ^ 2)) - Real.log (‖X j - x‖ ^ 2)) := by
  rw [gaussianPotential2D_def]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hr : 0 < ‖X j - x‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr (hx j).symm)
  have h2s : 0 < 2 * σ ^ 2 := by positivity
  have hne : -‖X j - x‖ ^ 2 / (2 * σ ^ 2) ≠ 0 := by
    rw [neg_div]; exact neg_ne_zero.mpr (div_pos hr h2s).ne'
  rw [Real.cauchyExpIntegral_of_ne_zero hne, neg_div, abs_neg, abs_of_pos (div_pos hr h2s),
    Real.log_div hr.ne' h2s.ne']
  ring

/-- `gaussianPotential2D q σ X` is globally real-analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_gaussianPotential2D {Np : ℕ} (q σ : ℝ)
    (X : Fin Np → EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ ⊤ (gaussianPotential2D q σ X) := by
  rw [funext (gaussianPotential2D_def q σ X)]
  exact contDiff_const.mul (ContDiff.sum fun _ _ ↦ contDiff_const.add
    (contDiff_expIntegralSeries.comp
      ((((contDiff_norm_sq ℝ).comp (contDiff_const.sub contDiff_id)).neg).div_const (2 * σ ^ 2))))

private lemma laplacian_comp_norm_sub_sq {g : ℝ → ℝ} (c x : EuclideanSpace ℝ (Fin 2))
    (hg : ContDiffAt ℝ 2 g (‖c - x‖ ^ 2)) :
    Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin 2) ↦ g (‖c - y‖ ^ 2)) x =
      4 * ‖c - x‖ ^ 2 * deriv (deriv g) (‖c - x‖ ^ 2) + 4 * deriv g (‖c - x‖ ^ 2) := by
  set ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ g (‖c - y‖ ^ 2)
  set r2 : ℝ := ‖c - x‖ ^ 2
  let b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    EuclideanSpace.basisFun (Fin 2) ℝ
  have hψ_cd : ContDiffAt ℝ 2 ψ x :=
    hg.comp x (((contDiff_norm_sq ℝ).comp (contDiff_const.sub contDiff_id)).contDiffAt)
  have hψ_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ ψ y :=
    (hψ_cd.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (hψ_cd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hg_ev : ∀ᶠ s in 𝓝 r2, DifferentiableAt ℝ g s :=
    (hg.eventually (by simp)).mono fun _ hs ↦ hs.differentiableAt (by norm_num)
  have hdg_diff : DifferentiableAt ℝ (deriv g) r2 :=
    (hg.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hdir (i : Fin 2) : iteratedFDeriv ℝ 2 ψ x ![b i, b i] =
      4 * ⟪c - x, b i⟫ ^ 2 * deriv (deriv g) r2 + 2 * deriv g r2 := by
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ x + t • b i
    have hγ_cont : Continuous γ := by dsimp only [γ]; fun_prop
    have hγ0 : γ 0 = x := by simp [γ]
    have hdγ : ∀ t : ℝ, HasFDerivAt γ ((ContinuousLinearMap.id ℝ ℝ).smulRight (b i)) t :=
      fun t ↦ by simpa [γ] using ((hasFDerivAt_id t).smul_const (b i)).const_add x
    have hd1_ev : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (ψ ∘ γ) (fderiv ℝ ψ (γ t) (b i)) t := by
      filter_upwards [hγ_cont.continuousAt.preimage_mem_nhds (hγ0.symm ▸ hψ_ev)] with t ht
      simpa [Function.comp_def] using (ht.hasFDerivAt.comp t (hdγ t)).hasDerivAt
    have hd2_lhs : HasDerivAt (deriv (ψ ∘ γ)) (iteratedFDeriv ℝ 2 ψ x ![b i, b i]) 0 :=
      ((((ContinuousLinearMap.apply ℝ ℝ (b i)).hasFDerivAt.comp 0
        ((hγ0.symm ▸ hfderiv_diff).hasFDerivAt.comp 0 (hdγ 0))).hasDerivAt).congr_of_eventuallyEq
        (hd1_ev.mono fun _ ht ↦ ht.deriv)).congr_deriv (by simp [iteratedFDeriv_two_apply, hγ0])
    set a : ℝ := ⟪c - x, b i⟫
    let p : ℝ → ℝ := fun t ↦ r2 - 2 * a * t + t ^ 2
    have hp_cont : Continuous p := by dsimp only [p]; fun_prop
    have hp0 : p 0 = r2 := by simp [p]
    have hψγ_eq : ψ ∘ γ = g ∘ p := funext fun t ↦ congrArg g <| by
      rw [show c - γ t = (c - x) - t • b i by dsimp only [γ]; abel, norm_sub_sq_real,
        inner_smul_right, norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs, sq_abs]
      dsimp only [p, r2, a]; ring
    have hdp : ∀ t : ℝ, HasDerivAt p (-2 * a + 2 * t) t := fun t ↦
      (((hasDerivAt_const t r2).sub ((hasDerivAt_id t).const_mul (2 * a))).add
        (hasDerivAt_pow 2 t)).congr_deriv (by push_cast; ring)
    have hd1_rhs_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
        HasDerivAt (g ∘ p) (deriv g (p t) * (-2 * a + 2 * t)) t := by
      filter_upwards [hp_cont.continuousAt.preimage_mem_nhds (hp0.symm ▸ hg_ev)] with t ht
      exact ht.hasDerivAt.comp t (hdp t)
    have hd_dg : HasDerivAt (deriv g ∘ p) (deriv (deriv g) (p 0) * (-2 * a + 2 * 0)) 0 :=
      (hp0.symm ▸ hdg_diff.hasDerivAt).comp 0 (hdp 0)
    have hd_lin : HasDerivAt (fun t : ℝ ↦ -2 * a + 2 * t) 2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (-2 * a)
    have hd2_rhs : HasDerivAt (deriv (g ∘ p))
        (4 * a ^ 2 * deriv (deriv g) r2 + 2 * deriv g r2) 0 :=
      ((hd_dg.mul hd_lin).congr_of_eventuallyEq
        (hd1_rhs_ev.mono fun _ ht ↦ ht.deriv)).congr_deriv
        (by dsimp only [Function.comp_apply]; rw [hp0]; ring)
    rw [hψγ_eq] at hd2_lhs; exact hd2_lhs.unique hd2_rhs
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis ψ b) x]
  simp_rw [hdir]
  have hparseval : ∑ i : Fin 2, ⟪c - x, b i⟫ ^ 2 = r2 := by
    simpa [r2, real_inner_comm] using b.sum_sq_inner_right (c - x)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hparseval, Finset.sum_const,
    Finset.card_fin]
  norm_num; ring

private lemma laplacian_Finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x) :
    Laplacian.laplacian (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, Laplacian.laplacian (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [show (fun y ↦ ∑ i ∈ insert a t, f i y) = f a + fun y ↦ ∑ i ∈ t, f i y from
      funext fun _ ↦ Finset.sum_insert ha,
      (hf a (Finset.mem_insert_self a t)).laplacian_add
        (ContDiffAt.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private def radialExpAux (a c₀ s : ℝ) : ℝ := c₀ + Real.expIntegralSeries (a * s)

private lemma contDiff_radialExpAux (a c₀ : ℝ) : ContDiff ℝ ⊤ (radialExpAux a c₀) :=
  contDiff_const.add (contDiff_expIntegralSeries.comp (contDiff_const.mul contDiff_id))

private lemma ode_radialExpAux (a c₀ s : ℝ) :
    s * deriv (deriv (radialExpAux a c₀)) s + deriv (radialExpAux a c₀) s =
      a * Real.exp (a * s) := by
  have hg_cd := contDiff_radialExpAux a c₀
  have hlin : ∀ r : ℝ, HasDerivAt (fun u : ℝ ↦ a * u) a r :=
    fun r ↦ ((hasDerivAt_id r).const_mul a).congr_deriv (mul_one a)
  have hdg : ∀ r : ℝ,
      HasDerivAt (radialExpAux a c₀) (deriv Real.expIntegralSeries (a * r) * a) r := fun r ↦
    (((Real.differentiable_expIntegralSeries (a * r)).hasDerivAt).comp r (hlin r)).const_add c₀
  have hsg : ∀ r : ℝ, r * deriv (radialExpAux a c₀) r = Real.exp (a * r) - 1 := fun r ↦ by
    rw [(hdg r).deriv,
      show r * (deriv Real.expIntegralSeries (a * r) * a) =
        (a * r) * deriv Real.expIntegralSeries (a * r) by ring,
      Real.mul_deriv_expIntegralSeries]
  have hd_lhs : HasDerivAt (fun r : ℝ ↦ r * deriv (radialExpAux a c₀) r)
      (1 * deriv (radialExpAux a c₀) s + s * deriv (deriv (radialExpAux a c₀)) s) s :=
    (hasDerivAt_id s).mul
      ((hg_cd.of_le (by simp : (2 : ℕ∞ω) ≤ ⊤)).differentiable_deriv_two s).hasDerivAt
  have hd_rhs := ((hlin s).exp.sub_const 1).congr_deriv (mul_comm _ a)
  linarith [(hd_lhs.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ (hsg r).symm)).unique
    hd_rhs]

/-- **Exact 2D Gaussian Poisson PDE**: for $\sigma > 0$, `gaussianPotential2D q σ X` satisfies
$-\Delta \varphi(\mathbf{x}) = \rho(\mathbf{x})$ at every point $\mathbf{x} \in \mathbb{R}^2$
(including at $\mathbf{x} = \mathbf{X}_j$). -/
theorem neg_laplacian_gaussianPotential2D {Np : ℕ} (q : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (X : Fin Np → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    -Laplacian.laplacian (gaussianPotential2D q σ X) x = gaussianCharge2D q σ X x := by
  set a : ℝ := -1 / (2 * σ ^ 2)
  set c₀ : ℝ := Real.eulerMascheroniConstant - Real.log (2 * σ ^ 2)
  have hg_cd := (contDiff_radialExpAux a c₀).of_le (by simp : (2 : ℕ∞ω) ≤ ⊤)
  let term : Fin Np → EuclideanSpace ℝ (Fin 2) → ℝ := fun j y ↦ radialExpAux a c₀ (‖X j - y‖ ^ 2)
  have hpot_eq : gaussianPotential2D q σ X =
      (q / (4 * Real.pi)) • fun y ↦ ∑ j : Fin Np, term j y := by
    ext y; rw [gaussianPotential2D_def, Pi.smul_apply, smul_eq_mul]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [term, radialExpAux, a, c₀]
    rw [show -1 / (2 * σ ^ 2) * ‖X j - y‖ ^ 2 = -‖X j - y‖ ^ 2 / (2 * σ ^ 2) by ring]
  have hterm_cd (j : Fin Np) : ContDiffAt ℝ 2 (term j) x :=
    hg_cd.contDiffAt.comp x
      (((contDiff_norm_sq ℝ).comp (contDiff_const.sub contDiff_id)).contDiffAt)
  rw [hpot_eq, InnerProductSpace.laplacian_smul (q / (4 * Real.pi))
    (ContDiffAt.sum fun j _ ↦ hterm_cd j), smul_eq_mul,
    laplacian_Finset_sum Finset.univ (fun j _ ↦ hterm_cd j), gaussianCharge2D_def]
  have hval (j : Fin Np) : Laplacian.laplacian (term j) x =
      -(2 / σ ^ 2) * Real.exp (-‖X j - x‖ ^ 2 / (2 * σ ^ 2)) := by
    dsimp only [term]; rw [laplacian_comp_norm_sub_sq (X j) x hg_cd.contDiffAt]
    have ho := ode_radialExpAux a c₀ (‖X j - x‖ ^ 2); dsimp only [a] at ho
    rw [show -1 / (2 * σ ^ 2) * ‖X j - x‖ ^ 2 = -‖X j - x‖ ^ 2 / (2 * σ ^ 2) by ring] at ho
    linear_combination 4 * ho
  simp_rw [hval, ← Finset.mul_sum]; field_simp [Real.pi_ne_zero, hσ.ne']; ring

/-- Single-particle Laplacian of `gaussianPotential2DPrinted` at $\mathbf{x} \neq \mathbf{X}_0$:
$-\Delta \varphi_{\mathrm{printed}}(\mathbf{x}) =
\frac{q}{2\pi\sigma^2} \exp(+\|\mathbf{X}_0 - \mathbf{x}\|^2 / (2\sigma^2))$. -/
theorem neg_laplacian_gaussianPotential2DPrinted_single (q : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (X : Fin 1 → EuclideanSpace ℝ (Fin 2)) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ X 0) :
    -Laplacian.laplacian (gaussianPotential2DPrinted q σ X) x =
      (q / (2 * Real.pi * σ ^ 2)) * Real.exp (‖X 0 - x‖ ^ 2 / (2 * σ ^ 2)) := by
  set a : ℝ := 1 / (2 * σ ^ 2)
  set c₀ : ℝ := Real.eulerMascheroniConstant - Real.log (2 * σ ^ 2)
  have hg_cd := (contDiff_radialExpAux a c₀).of_le (by simp : (2 : ℕ∞ω) ≤ ⊤)
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ radialExpAux a c₀ (‖X 0 - y‖ ^ 2)
  have h2s : 0 < 2 * σ ^ 2 := by positivity
  have hr2 : 0 < ‖X 0 - x‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hx.symm)
  have hpot_nhds : gaussianPotential2DPrinted q σ X =ᶠ[𝓝 x] ((-q / (4 * Real.pi)) • ψ) := by
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖X 0 - y‖ ^ 2) :=
      ((contDiff_norm_sq ℝ (n := 1)).comp (contDiff_const.sub contDiff_id)).continuous
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (eventually_gt_nhds hr2)] with y hy
    have hy_pos : 0 < ‖X 0 - y‖ ^ 2 := hy
    have hy_ne : ‖X 0 - y‖ ^ 2 / (2 * σ ^ 2) ≠ 0 := (div_pos hy_pos h2s).ne'
    rw [gaussianPotential2DPrinted_def, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul]
    dsimp only [ψ, radialExpAux, a, c₀]
    rw [Real.cauchyExpIntegral_of_ne_zero hy_ne, abs_of_pos (div_pos hy_pos h2s),
      Real.log_div hy_pos.ne' h2s.ne',
      show 1 / (2 * σ ^ 2) * ‖X 0 - y‖ ^ 2 = ‖X 0 - y‖ ^ 2 / (2 * σ ^ 2) by ring]; ring
  have hψ_cd : ContDiffAt ℝ 2 ψ x :=
    hg_cd.contDiffAt.comp x
      (((contDiff_norm_sq ℝ).comp (contDiff_const.sub contDiff_id)).contDiffAt)
  rw [(InnerProductSpace.laplacian_congr_nhds hpot_nhds).self_of_nhds,
    InnerProductSpace.laplacian_smul (-q / (4 * Real.pi)) hψ_cd, smul_eq_mul]
  dsimp only [ψ]; rw [laplacian_comp_norm_sub_sq (X 0) x hg_cd.contDiffAt]
  have ho := ode_radialExpAux a c₀ (‖X 0 - x‖ ^ 2); dsimp only [a] at ho
  rw [show 1 / (2 * σ ^ 2) * ‖X 0 - x‖ ^ 2 = ‖X 0 - x‖ ^ 2 / (2 * σ ^ 2) by ring] at ho
  have h4 : 4 * ‖X 0 - x‖ ^ 2 * deriv (deriv (radialExpAux a c₀)) (‖X 0 - x‖ ^ 2) +
        4 * deriv (radialExpAux a c₀) (‖X 0 - x‖ ^ 2) =
      (2 / σ ^ 2) * Real.exp (‖X 0 - x‖ ^ 2 / (2 * σ ^ 2)) := by linear_combination 4 * ho
  rw [h4]; field_simp [Real.pi_ne_zero, hσ.ne']; ring

/-- For $q \neq 0$, $\sigma > 0$, and $\mathbf{x} \neq \mathbf{X}_0$, `gaussianPotential2DPrinted`
strictly fails to satisfy $-\Delta \varphi = \rho$. -/
theorem neg_laplacian_gaussianPotential2DPrinted_ne_charge {q σ : ℝ} (hq : q ≠ 0) (hσ : 0 < σ)
    (X : Fin 1 → EuclideanSpace ℝ (Fin 2)) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ X 0) :
    -Laplacian.laplacian (gaussianPotential2DPrinted q σ X) x ≠ gaussianCharge2D q σ X x := by
  rw [neg_laplacian_gaussianPotential2DPrinted_single q hσ X hx, gaussianCharge2D_def,
    Fin.sum_univ_one]
  intro heq
  have hu := Real.exp_injective (mul_left_cancel₀ (div_ne_zero hq (by positivity)) heq)
  have hpos : 0 < ‖X 0 - x‖ ^ 2 / (2 * σ ^ 2) :=
    div_pos (sq_pos_of_pos (norm_sub_pos_iff.mpr hx.symm)) (by positivity)
  rw [neg_div] at hu; linarith

/-! ### Part 4: Initial Charged-Beam Phase-Space Distribution -/

/-- Elongated normal spatial beam density
$n(x, y) = \frac{1}{\pi\sigma_x\sigma_y} \exp(-x^2/\sigma_x^2) \exp(-y^2/\sigma_y^2)$. -/
def beamSpatialDensity (σx σy x y : ℝ) : ℝ :=
  (1 / (Real.pi * σx * σy)) * Real.exp (-x ^ 2 / σx ^ 2) * Real.exp (-y ^ 2 / σy ^ 2)

lemma beamSpatialDensity_def (σx σy x y : ℝ) : beamSpatialDensity σx σy x y =
    (1 / (Real.pi * σx * σy)) * Real.exp (-x ^ 2 / σx ^ 2) * Real.exp (-y ^ 2 / σy ^ 2) := by rfl

/-- Initial beam phase-space density
$f(x, y, v_x, v_y, 0) = \frac{n(x, y)}{2\pi} \exp(-(v_x^2 + v_y^2)/2)$. -/
def beamPhaseSpaceDensity (σx σy x y vx vy : ℝ) : ℝ :=
  (beamSpatialDensity σx σy x y / (2 * Real.pi)) * Real.exp (-(vx ^ 2 + vy ^ 2) / 2)

lemma beamPhaseSpaceDensity_def (σx σy x y vx vy : ℝ) : beamPhaseSpaceDensity σx σy x y vx vy =
    (beamSpatialDensity σx σy x y / (2 * Real.pi)) * Real.exp (-(vx ^ 2 + vy ^ 2) / 2) := by rfl

/-- `beamSpatialDensity` is strictly positive everywhere for $\sigma_x, \sigma_y > 0$. -/
theorem beamSpatialDensity_pos {σx σy : ℝ} (hσx : 0 < σx) (hσy : 0 < σy) (x y : ℝ) :
    0 < beamSpatialDensity σx σy x y := by rw [beamSpatialDensity_def]; positivity

/-- `beamPhaseSpaceDensity` is strictly positive everywhere for $\sigma_x, \sigma_y > 0$. -/
theorem beamPhaseSpaceDensity_pos {σx σy : ℝ} (hσx : 0 < σx) (hσy : 0 < σy) (x y vx vy : ℝ) :
    0 < beamPhaseSpaceDensity σx σy x y vx vy := by
  rw [beamPhaseSpaceDensity_def]; have hn := beamSpatialDensity_pos hσx hσy x y; positivity

private lemma maxwellian2D_eq_mul (vx vy : ℝ) :
    (1 / (2 * Real.pi)) * Real.exp (-(vx ^ 2 + vy ^ 2) / 2) =
      ((1 / (2 * Real.pi)) * Real.exp (-(1 / 2 : ℝ) * vx ^ 2)) *
        Real.exp (-(1 / 2 : ℝ) * vy ^ 2) := by
  rw [show -(vx ^ 2 + vy ^ 2) / 2 = -(1 / 2 : ℝ) * vx ^ 2 + -(1 / 2 : ℝ) * vy ^ 2 by ring,
    Real.exp_add]; ring

private lemma integrable_maxwellian2D :
    Integrable (fun v : ℝ × ℝ ↦ (1 / (2 * Real.pi)) * Real.exp (-(v.1 ^ 2 + v.2 ^ 2) / 2))
      volume := by
  simp_rw [maxwellian2D_eq_mul]; rw [Measure.volume_eq_prod ℝ ℝ]
  exact Integrable.mul_prod
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _)
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2))

private lemma integral_maxwellian2D :
    ∫ v : ℝ × ℝ, (1 / (2 * Real.pi)) * Real.exp (-(v.1 ^ 2 + v.2 ^ 2) / 2) = 1 := by
  simp_rw [maxwellian2D_eq_mul]
  rw [Measure.volume_eq_prod ℝ ℝ, integral_prod_mul
    (fun vx : ℝ ↦ (1 / (2 * Real.pi)) * Real.exp (-(1 / 2 : ℝ) * vx ^ 2))
    (fun vy : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * vy ^ 2)),
    integral_const_mul, integral_gaussian (1 / 2),
    show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring, mul_assoc,
    Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  field_simp [Real.pi_ne_zero]

/-- Velocity-space integrability of `beamPhaseSpaceDensity` at every $(x, y) \in \mathbb{R}^2$. -/
theorem integrable_velocity_beamPhaseSpaceDensity (σx σy x y : ℝ) :
    Integrable (fun v : ℝ × ℝ ↦ beamPhaseSpaceDensity σx σy x y v.1 v.2) volume := by
  have h : (fun v : ℝ × ℝ ↦ beamPhaseSpaceDensity σx σy x y v.1 v.2) =
      fun v ↦ beamSpatialDensity σx σy x y *
        ((1 / (2 * Real.pi)) * Real.exp (-(v.1 ^ 2 + v.2 ^ 2) / 2)) := by
    ext v; rw [beamPhaseSpaceDensity_def]; ring
  rw [h]; exact integrable_maxwellian2D.const_mul _

/-- **Exact velocity marginal of the beam phase-space density**. -/
theorem integral_velocity_beamPhaseSpaceDensity (σx σy x y : ℝ) :
    ∫ v : ℝ × ℝ, beamPhaseSpaceDensity σx σy x y v.1 v.2 = beamSpatialDensity σx σy x y := by
  have h : (fun v : ℝ × ℝ ↦ beamPhaseSpaceDensity σx σy x y v.1 v.2) =
      fun v ↦ beamSpatialDensity σx σy x y *
        ((1 / (2 * Real.pi)) * Real.exp (-(v.1 ^ 2 + v.2 ^ 2) / 2)) := by
    ext v; rw [beamPhaseSpaceDensity_def]; ring
  rw [h, integral_const_mul, integral_maxwellian2D, mul_one]

/-- Configuration-space integrability of `beamSpatialDensity` for $\sigma_x, \sigma_y > 0$. -/
theorem integrable_beamSpatialDensity {σx σy : ℝ} (hσx : 0 < σx) (hσy : 0 < σy) :
    Integrable (fun p : ℝ × ℝ ↦ beamSpatialDensity σx σy p.1 p.2) volume := by
  let g₁ : ℝ → ℝ := fun x ↦ (1 / (Real.pi * σx * σy)) * Real.exp (-(1 / σx ^ 2) * x ^ 2)
  let g₂ : ℝ → ℝ := fun y ↦ Real.exp (-(1 / σy ^ 2) * y ^ 2)
  have hprod : (fun p : ℝ × ℝ ↦ beamSpatialDensity σx σy p.1 p.2) = fun p ↦ g₁ p.1 * g₂ p.2 := by
    ext p; dsimp only [g₁, g₂]; rw [beamSpatialDensity_def]; congr 2 <;> congr 1 <;> ring
  rw [hprod, Measure.volume_eq_prod ℝ ℝ]
  exact Integrable.mul_prod
    ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / σx ^ 2)).const_mul _)
    (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / σy ^ 2))

/-- **Exact configuration-space unit normalization**: for $\sigma_x, \sigma_y > 0$,
$\int_{\mathbb{R}^2} n(x, y)\,dx\,dy = 1$. -/
theorem integral_beamSpatialDensity {σx σy : ℝ} (hσx : 0 < σx) (hσy : 0 < σy) :
    ∫ p : ℝ × ℝ, beamSpatialDensity σx σy p.1 p.2 = 1 := by
  let g₁ : ℝ → ℝ := fun x ↦ (1 / (Real.pi * σx * σy)) * Real.exp (-(1 / σx ^ 2) * x ^ 2)
  let g₂ : ℝ → ℝ := fun y ↦ Real.exp (-(1 / σy ^ 2) * y ^ 2)
  have hprod : (fun p : ℝ × ℝ ↦ beamSpatialDensity σx σy p.1 p.2) = fun p ↦ g₁ p.1 * g₂ p.2 := by
    ext p; dsimp only [g₁, g₂]; rw [beamSpatialDensity_def]; congr 2 <;> congr 1 <;> ring
  have hsx : Real.sqrt (Real.pi / (1 / σx ^ 2)) = Real.sqrt Real.pi * σx := by
    rw [show Real.pi / (1 / σx ^ 2) = Real.pi * σx ^ 2 by field_simp [hσx.ne'],
      Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hσx.le]
  have hsy : Real.sqrt (Real.pi / (1 / σy ^ 2)) = Real.sqrt Real.pi * σy := by
    rw [show Real.pi / (1 / σy ^ 2) = Real.pi * σy ^ 2 by field_simp [hσy.ne'],
      Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hσy.le]
  rw [hprod, Measure.volume_eq_prod ℝ ℝ, integral_prod_mul g₁ g₂]
  dsimp only [g₁, g₂]
  rw [integral_const_mul, integral_gaussian (1 / σx ^ 2), integral_gaussian (1 / σy ^ 2), hsx, hsy,
    show 1 / (Real.pi * σx * σy) * (Real.sqrt Real.pi * σx) * (Real.sqrt Real.pi * σy) =
      (Real.sqrt Real.pi * Real.sqrt Real.pi) * σx * σy / (Real.pi * σx * σy) by ring,
    Real.mul_self_sqrt Real.pi_pos.le, div_self (by positivity)]

/-- Four-dimensional phase-space integrability of `beamPhaseSpaceDensity` for
$\sigma_x, \sigma_y > 0$. -/
theorem integrable_beamPhaseSpaceDensity {σx σy : ℝ} (hσx : 0 < σx) (hσy : 0 < σy) :
    Integrable (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦
      beamPhaseSpaceDensity σx σy w.1.1 w.1.2 w.2.1 w.2.2) volume := by
  have hprod : (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦
        beamPhaseSpaceDensity σx σy w.1.1 w.1.2 w.2.1 w.2.2) =
      fun w ↦ beamSpatialDensity σx σy w.1.1 w.1.2 *
        ((1 / (2 * Real.pi)) * Real.exp (-(w.2.1 ^ 2 + w.2.2 ^ 2) / 2)) := by
    ext w; rw [beamPhaseSpaceDensity_def]; ring
  rw [hprod, Measure.volume_eq_prod (ℝ × ℝ) (ℝ × ℝ)]
  exact Integrable.mul_prod (integrable_beamSpatialDensity hσx hσy) integrable_maxwellian2D

/-- **Exact four-dimensional phase-space unit normalization**: for $\sigma_x, \sigma_y > 0$,
$\int_{\mathbb{R}^2 \times \mathbb{R}^2} f(x, y, v_x, v_y, 0)\,dx\,dy\,dv_x\,dv_y = 1$. -/
theorem integral_beamPhaseSpaceDensity {σx σy : ℝ} (hσx : 0 < σx) (hσy : 0 < σy) :
    ∫ w : (ℝ × ℝ) × (ℝ × ℝ), beamPhaseSpaceDensity σx σy w.1.1 w.1.2 w.2.1 w.2.2 = 1 := by
  let h₁ : ℝ × ℝ → ℝ := fun p ↦ beamSpatialDensity σx σy p.1 p.2
  let h₂ : ℝ × ℝ → ℝ := fun v ↦ (1 / (2 * Real.pi)) * Real.exp (-(v.1 ^ 2 + v.2 ^ 2) / 2)
  have hprod : (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦
        beamPhaseSpaceDensity σx σy w.1.1 w.1.2 w.2.1 w.2.2) = fun w ↦ h₁ w.1 * h₂ w.2 := by
    ext w; dsimp only [h₁, h₂]; rw [beamPhaseSpaceDensity_def]; ring
  rw [hprod, Measure.volume_eq_prod (ℝ × ℝ) (ℝ × ℝ), integral_prod_mul h₁ h₂,
    integral_beamSpatialDensity hσx hσy, integral_maxwellian2D, mul_one]

/-- Strict positivity of `beamSpatialDensity` at $\sigma_x = 1/30$, $\sigma_y = 1/10$. -/
theorem beamSpatialDensity_paper_pos (x y : ℝ) :
    0 < beamSpatialDensity (1 / 30) (1 / 10) x y :=
  beamSpatialDensity_pos (by norm_num) (by norm_num) x y

/-- Strict positivity of `beamPhaseSpaceDensity` at $\sigma_x = 1/30$, $\sigma_y = 1/10$. -/
theorem beamPhaseSpaceDensity_paper_pos (x y vx vy : ℝ) :
    0 < beamPhaseSpaceDensity (1 / 30) (1 / 10) x y vx vy :=
  beamPhaseSpaceDensity_pos (by norm_num) (by norm_num) x y vx vy

/-- Exact velocity marginal at $\sigma_x = 1/30$, $\sigma_y = 1/10$. -/
theorem integral_velocity_beamPhaseSpaceDensity_paper (x y : ℝ) :
    ∫ v : ℝ × ℝ, beamPhaseSpaceDensity (1 / 30) (1 / 10) x y v.1 v.2 =
      beamSpatialDensity (1 / 30) (1 / 10) x y :=
  integral_velocity_beamPhaseSpaceDensity (1 / 30) (1 / 10) x y

/-- Exact configuration-space unit normalization at $\sigma_x = 1/30$, $\sigma_y = 1/10$. -/
theorem integral_beamSpatialDensity_paper :
    ∫ p : ℝ × ℝ, beamSpatialDensity (1 / 30) (1 / 10) p.1 p.2 = 1 :=
  integral_beamSpatialDensity (by norm_num) (by norm_num)

/-- Exact four-dimensional phase-space unit normalization at $\sigma_x = 1/30$,
$\sigma_y = 1/10$. -/
theorem integral_beamPhaseSpaceDensity_paper :
    ∫ w : (ℝ × ℝ) × (ℝ × ℝ),
      beamPhaseSpaceDensity (1 / 30) (1 / 10) w.1.1 w.1.2 w.2.1 w.2.2 = 1 :=
  integral_beamPhaseSpaceDensity (by norm_num) (by norm_num)

end Papers.arxiv_2403_13911
end
end
