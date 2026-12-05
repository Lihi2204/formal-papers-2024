module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Virginia X. He, Matt P. Wand, "The Grouped
   Horseshoe distribution and its statistical properties", arXiv:2407.11423,
   https://arxiv.org/abs/2407.11423. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Generalized
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Grouped Horseshoe Density Function and Scale-Mixture Representation

This module formalizes Section 1.1, Section 2, and Section 6 of Virginia X. He and Matt P. Wand,
*The Grouped Horseshoe distribution and its statistical properties* (`arXiv:2407.11423`).

## Main declarations

- `Papers.arxiv_2407_11423.expIntegralReal`: the generalized exponential integral
  $E_\nu(x) = \int_1^\infty e^{-x t} t^{-\nu}\,dt$.
- `Papers.arxiv_2407_11423.halfCauchyPDFReal`: the standard half-Cauchy density
  $\mathfrak{p}(\lambda) = \frac{2 I(\lambda > 0)}{\pi(1 + \lambda^2)}$.
- `Papers.arxiv_2407_11423.isotropicGaussianPDFReal` and
  `Papers.arxiv_2407_11423.isotropicGaussianPDFReal_eq_multivariateGaussianPDFReal`: the
  isotropic multivariate normal density $N(\mathbf{0}, v \mathbf{I}_d)$ and its bridge to
  `TauCeti.Probability.multivariateGaussianPDFReal`.
- `Papers.arxiv_2407_11423.groupedHorseshoePDFReal` and
  `Papers.arxiv_2407_11423.groupedHorseshoeMeasure`: the $d$-dimensional Grouped Horseshoe
  density $\mathfrak{p}_{\mathrm{HS}, d}(\mathbf{x})$ and induced probability measure on
  `EuclideanSpace ℝ (Fin d)`.
- `Papers.arxiv_2407_11423.integral_Ioi_rpow_mul_exp_neg_div_one_add`: the integral identity
  $\int_0^\infty t^{\nu - 1} e^{-a t} (1 + t)^{-1}\,dt = \Gamma(\nu) a^{1 - \nu} e^a E_\nu(a)$.
- `groupedHorseshoe_scaleMixture_integral`: Result 1, expressing $\mathfrak{p}_{\mathrm{HS},
  d}(\mathbf{x})$ for
  $\mathbf{x} \ne \mathbf{0}$ by integrating out the half-Cauchy scale parameter $\lambda$ in the
  hierarchical model $\mathbf{x} \mid \lambda \sim N(\mathbf{0}, \lambda^2 \mathbf{I}_d)$.
- `Papers.arxiv_2407_11423.groupedHorseshoePDFReal_one`,
  `Papers.arxiv_2407_11423.groupedHorseshoePDFReal_two`, and
  `Papers.arxiv_2407_11423.isProbabilityMeasure_groupedHorseshoeMeasure`: the univariate and
  bivariate specializations and total probability normalization.

## Source correspondence

- `ghspapPreSplit.tex`:
  - Eq.: `halfCauchyPDFReal`,
    `isotropicGaussianPDFReal_eq_multivariateGaussianPDFReal`.
  - Section 2: `expIntegralReal`, `groupedHorseshoeConst`,
    `groupedHorseshoePDFReal`, `groupedHorseshoeMeasure`.
  - Result 1 & Section 6:
    `integral_Ioi_rpow_mul_exp_neg_div_one_add`, `groupedHorseshoe_scaleMixture_integral`,
    `groupedHorseshoePDFReal_one`, `groupedHorseshoePDFReal_two`,
    `integral_groupedHorseshoePDFReal_eq_one`, `isProbabilityMeasure_groupedHorseshoeMeasure`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2407_11423

/-! ### Generalized Exponential Integral -/

/-- The real generalized exponential integral $E_\nu(x) = \int_1^\infty e^{-x t} t^{-\nu}\,dt$. -/
@[expose] def expIntegralReal (ν x : ℝ) : ℝ :=
  ∫ t in Ioi (1 : ℝ), Real.exp (-x * t) / t ^ ν

/-- Definitional unfolding lemma for `expIntegralReal`. -/
theorem expIntegralReal_def (ν x : ℝ) :
    expIntegralReal ν x = ∫ t in Ioi (1 : ℝ), Real.exp (-x * t) / t ^ ν := rfl

/-- For $x > 0$, `expIntegralReal ν x` agrees with the real part of `Complex.expIntegralTail`. -/
theorem expIntegralReal_eq_expIntegralTail_re (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    expIntegralReal ν x = (Complex.expIntegralTail (ν : ℂ) x).re := by
  rw [expIntegralReal_def, Complex.expIntegralTail_ofReal_re ν hx]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 < t := zero_lt_one.trans ht
  rw [div_eq_mul_inv, ← rpow_neg ht0.le, mul_comm, neg_mul]

/-- For $x > 0$ and $\nu = 1$, `expIntegralReal 1 x` reduces to `Real.expIntegralE1 x`. -/
theorem expIntegralReal_one_of_pos {x : ℝ} (hx : 0 < x) :
    expIntegralReal 1 x = Real.expIntegralE1 x := by
  rw [expIntegralReal_eq_expIntegralTail_re 1 hx]
  have h1 : ((1 : ℝ) : ℂ) = 1 := Complex.ofReal_one
  rw [h1, Complex.expIntegralTail_one_eq_expIntegralE1 hx, Complex.ofReal_re]

/-- For $x > 0$, `expIntegralReal ν x` is strictly positive for every real order $\nu$. -/
theorem expIntegralReal_pos_of_pos (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < expIntegralReal ν x := by
  rw [expIntegralReal_eq_expIntegralTail_re ν hx]
  exact Complex.expIntegralTail_ofReal_re_pos ν hx

/-- For $x > 0$, `expIntegralReal ν x` is nonnegative. -/
theorem expIntegralReal_nonneg (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    0 ≤ expIntegralReal ν x :=
  (expIntegralReal_pos_of_pos ν hx).le

/-- At $x = 0$ and $\nu > 1$, `expIntegralReal ν 0 = 1 / (ν - 1)`. -/
theorem expIntegralReal_zero_of_one_lt {ν : ℝ} (hν : 1 < ν) :
    expIntegralReal ν 0 = 1 / (ν - 1) := by
  rw [expIntegralReal_def]
  have hcongr : EqOn (fun t : ℝ ↦ Real.exp (-0 * t) / t ^ ν)
      (fun t : ℝ ↦ t ^ (-ν)) (Ioi (1 : ℝ)) := by
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    simp [rpow_neg ht0.le]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_Ioi_rpow_of_lt (by linarith) zero_lt_one]
  simp only [Real.one_rpow]
  have hν1 : ν - 1 ≠ 0 := by linarith
  have hν2 : -ν + 1 ≠ 0 := by linarith
  rw [div_eq_div_iff hν2 hν1]
  ring

/-- The integrand $t \mapsto e^{-x t} / t^\nu$ is integrable on $(1, \infty)$ for $x > 0$. -/
theorem integrableOn_expIntegralReal_Ioi (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-x * t) / t ^ ν) (Ioi (1 : ℝ)) := by
  have hint := Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := 1 - ν) hx zero_lt_one
  refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  dsimp only
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hsub : 1 - ν - 1 = -ν := by ring
  rw [hsub, rpow_neg ht0.le, div_eq_mul_inv, mul_comm, neg_mul]

/-- For $\nu \ge 0$ and $x > 0$, $E_\nu(x) \le e^{-x} / x$. -/
theorem expIntegralReal_le_exp_neg_div {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 < x) :
    expIntegralReal ν x ≤ Real.exp (-x) / x := by
  rw [expIntegralReal_eq_expIntegralTail_re ν hx]
  have hz : 0 ≤ ((ν : ℂ)).re := by simpa using hν
  exact (Complex.re_le_norm _).trans (Complex.norm_expIntegralTail_le_of_nonneg hz hx)

/-! ### Half-Cauchy Scale Density and Isotropic Multivariate Normal Density -/

/-- The standard half-Cauchy density
$\mathfrak{p}(\lambda) = \frac{2 I(\lambda > 0)}{\pi(1+\lambda^2)}$. -/
@[expose] def halfCauchyPDFReal (lam : ℝ) : ℝ :=
  if 0 < lam then 2 / (Real.pi * (1 + lam ^ 2)) else 0

/-- Definitional unfolding lemma for `halfCauchyPDFReal`. -/
theorem halfCauchyPDFReal_def (lam : ℝ) :
    halfCauchyPDFReal lam = if 0 < lam then 2 / (Real.pi * (1 + lam ^ 2)) else 0 := rfl

@[simp]
theorem halfCauchyPDFReal_of_pos {lam : ℝ} (hlam : 0 < lam) :
    halfCauchyPDFReal lam = 2 / (Real.pi * (1 + lam ^ 2)) :=
  ite_eq_left_iff.mpr fun h ↦ (h hlam).elim

@[simp]
theorem halfCauchyPDFReal_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) :
    halfCauchyPDFReal lam = 0 :=
  ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hlam h).elim

theorem halfCauchyPDFReal_nonneg (lam : ℝ) : 0 ≤ halfCauchyPDFReal lam := by
  rw [halfCauchyPDFReal_def]
  split_ifs with h
  · positivity
  · exact le_rfl

theorem measurable_halfCauchyPDFReal : Measurable halfCauchyPDFReal := by
  have heq : halfCauchyPDFReal =
      (Ioi (0 : ℝ)).indicator (fun lam ↦ 2 / (Real.pi * (1 + lam ^ 2))) := by
    ext lam
    simp [halfCauchyPDFReal_def, Set.indicator_apply]
  rw [heq]
  exact ((measurable_const.div (measurable_const.mul (measurable_const.add
    (measurable_id.pow_const 2)))).indicator measurableSet_Ioi)

/-- The half-Cauchy density is integrable on $(0, \infty)$. -/
theorem integrableOn_Ioi_halfCauchyPDFReal :
    IntegrableOn halfCauchyPDFReal (Ioi (0 : ℝ)) := by
  have hlim : Tendsto (fun lam : ℝ ↦ (2 / Real.pi) * Real.arctan lam) atTop
      (𝓝 ((2 / Real.pi) * (Real.pi / 2))) :=
    tendsto_const_nhds.mul (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)
  have hint : IntegrableOn (fun lam : ℝ ↦ 2 / (Real.pi * (1 + lam ^ 2))) (Ioi (0 : ℝ)) := by
    refine integrableOn_Ioi_deriv_of_nonneg'
      (fun lam _ ↦ ?_)
      (fun lam _ ↦ by positivity)
      hlim
    have h1 := (Real.hasDerivAt_arctan lam).const_mul (2 / Real.pi)
    refine h1.congr_deriv ?_
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  exact hint.congr_fun (fun lam hlam ↦ (halfCauchyPDFReal_of_pos hlam).symm) measurableSet_Ioi

/-- The half-Cauchy density integrates to $1$ on $(0, \infty)$. -/
theorem integral_Ioi_halfCauchyPDFReal :
    ∫ lam in Ioi (0 : ℝ), halfCauchyPDFReal lam = 1 := by
  have hlim : Tendsto (fun lam : ℝ ↦ (2 / Real.pi) * Real.arctan lam) atTop
      (𝓝 ((2 / Real.pi) * (Real.pi / 2))) :=
    tendsto_const_nhds.mul (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)
  have hval : ∫ lam in Ioi (0 : ℝ), halfCauchyPDFReal lam =
      (2 / Real.pi) * (Real.pi / 2) - (2 / Real.pi) * Real.arctan 0 := by
    refine integral_Ioi_of_hasDerivAt_of_tendsto
      (continuous_const.mul Real.continuous_arctan).continuousWithinAt
      (fun lam hlam ↦ ?_)
      integrableOn_Ioi_halfCauchyPDFReal
      hlim
    have h1 := (Real.hasDerivAt_arctan lam).const_mul (2 / Real.pi)
    rw [halfCauchyPDFReal_of_pos hlam]
    refine h1.congr_deriv ?_
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  rw [hval, Real.arctan_zero, mul_zero, sub_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- The explicit isotropic multivariate Gaussian density
$(2\pi v)^{-d/2} \exp(-\|\mathbf{x}\|^2 / (2v))$ for $v > 0$ on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def isotropicGaussianPDFReal (d : ℕ) (v : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 < v then (2 * Real.pi * v) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * v)) else 0

/-- Definitional unfolding lemma for `isotropicGaussianPDFReal`. -/
theorem isotropicGaussianPDFReal_def (d : ℕ) (v : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    isotropicGaussianPDFReal d v x =
      if 0 < v then (2 * Real.pi * v) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * v)) else 0 :=
  rfl

@[simp]
theorem isotropicGaussianPDFReal_of_pos (d : ℕ) {v : ℝ} (hv : 0 < v)
    (x : EuclideanSpace ℝ (Fin d)) :
    isotropicGaussianPDFReal d v x =
      (2 * Real.pi * v) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * v)) :=
  ite_eq_left_iff.mpr fun h ↦ (h hv).elim

@[simp]
theorem isotropicGaussianPDFReal_of_nonpos (d : ℕ) {v : ℝ} (hv : v ≤ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    isotropicGaussianPDFReal d v x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hv h).elim

theorem isotropicGaussianPDFReal_nonneg (d : ℕ) (v : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ isotropicGaussianPDFReal d v x := by
  rw [isotropicGaussianPDFReal_def]
  split_ifs with hv
  · positivity
  · exact le_rfl

/-- Bridge between `isotropicGaussianPDFReal` and `TauCeti.Probability.multivariateGaussianPDFReal`
at mean $\mathbf{0}$ and covariance $v \mathbf{I}_d$. -/
theorem isotropicGaussianPDFReal_eq_multivariateGaussianPDFReal (d : ℕ) {v : ℝ} (hv : 0 < v)
    (x : EuclideanSpace ℝ (Fin d)) :
    isotropicGaussianPDFReal d v x =
      TauCeti.Probability.multivariateGaussianPDFReal 0
        (v • (1 : Matrix (Fin d) (Fin d) ℝ)) x := by
  rw [isotropicGaussianPDFReal_of_pos d hv, TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [Fintype.card_fin, sub_zero, Matrix.det_smul, Matrix.det_one, mul_one]
  have hv_ne : v ≠ 0 := hv.ne'
  have hinv : (v • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = v⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hv_ne,
      one_smul]
  rw [hinv]
  have hlin : ((v⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin x) = v⁻¹ • x := by
    ext i
    simp [Matrix.toEuclideanLin]
  rw [hlin, inner_smul_right, real_inner_self_eq_norm_sq]
  have hdet : (v ^ d) ^ (-(1 : ℝ) / 2) = v ^ (-(d : ℝ) / 2) := by
    rw [← rpow_natCast v d, ← rpow_mul hv.le]
    congr 1
    ring
  rw [hdet, ← mul_rpow (by positivity) hv.le]
  congr 2
  ring

/-- The isotropic multivariate Gaussian density integrates to $1$ on `EuclideanSpace ℝ (Fin d)`
for every $d \ge 1$ and $v > 0$. -/
theorem integral_isotropicGaussianPDFReal_eq_one {d : ℕ} (_hd : 1 ≤ d) {v : ℝ} (hv : 0 < v) :
    ∫ x : EuclideanSpace ℝ (Fin d), isotropicGaussianPDFReal d v x = 1 := by
  have hposdef : (v • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := Matrix.PosDef.one.smul hv
  have hmeas := TauCeti.Probability.multivariateGaussian_eq_withDensity hposdef
    (0 : EuclideanSpace ℝ (Fin d))
  have hprob : (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
      (v • (1 : Matrix (Fin d) (Fin d) ℝ))) univ = 1 := measure_univ
  rw [hmeas, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hprob
  have hcongr : (fun x : EuclideanSpace ℝ (Fin d) ↦ isotropicGaussianPDFReal d v x) =
      fun x ↦ (TauCeti.Probability.multivariateGaussianPDF (0 : EuclideanSpace ℝ (Fin d))
        (v • (1 : Matrix (Fin d) (Fin d) ℝ)) x).toReal := by
    ext x
    rw [TauCeti.Probability.toReal_multivariateGaussianPDF,
      isotropicGaussianPDFReal_eq_multivariateGaussianPDFReal d hv x]
  rw [hcongr, integral_toReal]
  · rw [hprob, ENNReal.toReal_one]
  · exact (TauCeti.Probability.measurable_multivariateGaussianPDF _ _).aemeasurable
  · exact Filter.Eventually.of_forall fun x ↦
      TauCeti.Probability.multivariateGaussianPDF_lt_top _ _ x

/-! ### Grouped Horseshoe Density and Measure -/

/-- The dimensional normalizing constant
$K_d = \frac{\Gamma(\frac{1}{2}(d+1))}{\sqrt{2\pi^{d+2}}}$. -/
@[expose] def groupedHorseshoeConst (d : ℕ) : ℝ :=
  Real.Gamma ((d + 1 : ℝ) / 2) / Real.sqrt (2 * Real.pi ^ (d + 2))

/-- Definitional unfolding lemma for `groupedHorseshoeConst`. -/
theorem groupedHorseshoeConst_def (d : ℕ) :
    groupedHorseshoeConst d =
      Real.Gamma ((d + 1 : ℝ) / 2) / Real.sqrt (2 * Real.pi ^ (d + 2)) := rfl

theorem groupedHorseshoeConst_pos (d : ℕ) : 0 < groupedHorseshoeConst d := by
  rw [groupedHorseshoeConst_def]
  have h1 : 0 < Real.Gamma ((d + 1 : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : 0 < Real.sqrt (2 * Real.pi ^ (d + 2)) := by positivity
  exact div_pos h1 h2

/-- The $d$-dimensional Grouped Horseshoe density function
$\mathfrak{p}_{\mathrm{HS}, d}(\mathbf{x}) = K_d \exp(\|\mathbf{x}\|^2 / 2)
E_{(d+1)/2}(\|\mathbf{x}\|^2 / 2) / \|\mathbf{x}\|^{d-1}$ on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def groupedHorseshoePDFReal (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  groupedHorseshoeConst d * Real.exp (‖x‖ ^ 2 / 2) *
    expIntegralReal ((d + 1 : ℝ) / 2) (‖x‖ ^ 2 / 2) / ‖x‖ ^ (d - 1)

/-- Definitional unfolding lemma for `groupedHorseshoePDFReal`. -/
theorem groupedHorseshoePDFReal_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    groupedHorseshoePDFReal d x =
      groupedHorseshoeConst d * Real.exp (‖x‖ ^ 2 / 2) *
        expIntegralReal ((d + 1 : ℝ) / 2) (‖x‖ ^ 2 / 2) / ‖x‖ ^ (d - 1) := rfl

theorem groupedHorseshoePDFReal_nonneg (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ groupedHorseshoePDFReal d x := by
  rw [groupedHorseshoePDFReal_def]
  by_cases hx : x = 0
  · subst hx
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · have h0 : expIntegralReal (1 / 2) 0 = 0 := by
        rw [expIntegralReal_def]
        have hnot : ¬ IntegrableOn
            (fun t : ℝ ↦ Real.exp (-0 * t) / t ^ (1 / 2 : ℝ)) (Ioi (1 : ℝ)) := by
          have hcongr : EqOn (fun t : ℝ ↦ Real.exp (-0 * t) / t ^ (1 / 2 : ℝ))
              (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (Ioi (1 : ℝ)) := by
            intro t ht
            dsimp only
            have ht0 : 0 < t := zero_lt_one.trans ht
            rw [neg_zero, zero_mul, Real.exp_zero, one_div, rpow_neg ht0.le]
          rw [integrableOn_congr_fun hcongr measurableSet_Ioi,
            integrableOn_Ioi_rpow_iff zero_lt_one]
          norm_num
        exact integral_undef hnot
      have hcast : ((↑(0 : ℕ) + 1 : ℝ) / 2) = 1 / 2 := by norm_num
      rw [norm_zero, zero_pow two_ne_zero, zero_div, Real.exp_zero, mul_one, hcast, h0,
        mul_zero, zero_div]
    · by_cases hd1 : d = 1
      · subst hd1
        have h0 : expIntegralReal 1 0 = 0 := by
          rw [expIntegralReal_def]
          have hnot : ¬ IntegrableOn
              (fun t : ℝ ↦ Real.exp (-0 * t) / t ^ (1 : ℝ)) (Ioi (1 : ℝ)) := by
            have hcongr : EqOn (fun t : ℝ ↦ Real.exp (-0 * t) / t ^ (1 : ℝ))
                (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Ioi (1 : ℝ)) := by
              intro t ht
              dsimp only
              have ht0 : 0 < t := zero_lt_one.trans ht
              rw [neg_zero, zero_mul, Real.exp_zero, one_div, rpow_neg ht0.le, rpow_one]
            rw [integrableOn_congr_fun hcongr measurableSet_Ioi,
              integrableOn_Ioi_rpow_iff zero_lt_one]
            norm_num
          exact integral_undef hnot
        have hcast : ((↑(1 : ℕ) + 1 : ℝ) / 2) = 1 := by norm_num
        rw [norm_zero, zero_pow two_ne_zero, zero_div, Real.exp_zero, mul_one, hcast, h0,
          mul_zero, zero_div]
      · have hne : d - 1 ≠ 0 := by omega
        simp [norm_zero, zero_pow hne]
  · have hxpos : 0 < ‖x‖ ^ 2 / 2 := by positivity
    have hE := expIntegralReal_nonneg ((d + 1 : ℝ) / 2) hxpos
    have hK := (groupedHorseshoeConst_pos d).le
    positivity

theorem groupedHorseshoePDFReal_pos_of_ne_zero (d : ℕ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ≠ 0) : 0 < groupedHorseshoePDFReal d x := by
  rw [groupedHorseshoePDFReal_def]
  have hxpos : 0 < ‖x‖ ^ 2 / 2 := by positivity
  have hE := expIntegralReal_pos_of_pos ((d + 1 : ℝ) / 2) hxpos
  have hK := groupedHorseshoeConst_pos d
  positivity

/-- The Grouped Horseshoe probability measure on `EuclideanSpace ℝ (Fin d)` induced by
`groupedHorseshoePDFReal`. -/
@[expose] def groupedHorseshoeMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun x ↦ ENNReal.ofReal (groupedHorseshoePDFReal d x)

/-- Definitional unfolding lemma for `groupedHorseshoeMeasure`. -/
theorem groupedHorseshoeMeasure_def (d : ℕ) :
    groupedHorseshoeMeasure d =
      volume.withDensity fun x ↦ ENNReal.ofReal (groupedHorseshoePDFReal d x) := rfl

/-! ### Result 1: Scale-Mixture Derivation of the Grouped Horseshoe Density -/

private lemma integrableOn_rpow_mul_exp_neg_div_one_add {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t ^ (ν - 1) * Real.exp (-a * t) / (1 + t)) (Ioi (0 : ℝ)) := by
  have hint := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hν ha
  have hmeas : Measurable fun t : ℝ ↦ t ^ (ν - 1) * Real.exp (-a * t) / (1 + t) :=
    ((measurable_id.pow_const _).mul
      (Real.measurable_exp.comp (measurable_const.mul measurable_id))).div
      (measurable_const.add measurable_id)
  refine hint.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  have hpos : 0 < 1 + t := by linarith
  have hnum : 0 ≤ t ^ (ν - 1) * Real.exp (-a * t) := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hnum, abs_of_pos hpos]
  have hle : 1 ≤ 1 + t := by linarith
  have heq : t ^ (ν - 1) * Real.exp (-a * t) = t ^ (ν - 1) * Real.exp (-(a * t)) := by
    rw [neg_mul]
  exact (div_le_self hnum hle).trans_eq heq

/-- Key integral identity (DLMF 8.19.4, Section 6 of the paper):
$\int_0^\infty \frac{t^{\nu - 1} e^{-a t}}{1 + t}\,dt = \Gamma(\nu) a^{1 - \nu} e^a E_\nu(a)$
for $\nu > 0$ and $a > 0$. -/
theorem integral_Ioi_rpow_mul_exp_neg_div_one_add {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), t ^ (ν - 1) * Real.exp (-a * t) / (1 + t) =
      Real.Gamma ν * a ^ (1 - ν) * Real.exp a * expIntegralReal ν a := by
  let μt : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let μy : Measure ℝ := volume.restrict (Ioi a)
  let f : ℝ → ℝ → ℝ≥0∞ := fun t y ↦ ENNReal.ofReal (t ^ (ν - 1) * Real.exp (-y * (t + 1)))
  have hFmeas : Measurable (Function.uncurry f) := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact (measurable_fst.pow_const _).mul
      (Real.measurable_exp.comp (measurable_snd.neg.mul (measurable_fst.add measurable_const)))
  have htonelli := lintegral_lintegral_swap (μ := μt) (ν := μy) hFmeas.aemeasurable
  have hlhs_inner : ∀ t ∈ Ioi (0 : ℝ),
      ∫⁻ y in Ioi a, f t y =
        ENNReal.ofReal (Real.exp (-a) * (t ^ (ν - 1) * Real.exp (-a * t) / (1 + t))) := by
    intro t ht
    have ht0 : 0 < t := ht
    have ht1 : 0 < t + 1 := by linarith
    have hint : IntegrableOn (fun y : ℝ ↦ t ^ (ν - 1) * Real.exp (-y * (t + 1))) (Ioi a) := by
      have h1 := Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos zero_lt_one
        (by linarith : 0 < t + 1) le_rfl
      refine IntegrableOn.congr_fun
        ((h1.mono_set (Ioi_subset_Ioi ha.le)).const_mul (t ^ (ν - 1)))
        (fun y _ ↦ ?_) measurableSet_Ioi
      norm_num
      left
      ring
    dsimp only [f]
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun y ↦ by positivity)]
    congr 1
    have hval : ∫ y in Ioi a, t ^ (ν - 1) * Real.exp (-y * (t + 1)) =
        0 - t ^ (ν - 1) * (-Real.exp (-a * (t + 1)) / (t + 1)) := by
      refine integral_Ioi_of_hasDerivAt_of_tendsto
        (f := fun y : ℝ ↦ t ^ (ν - 1) * (-Real.exp (-y * (t + 1)) / (t + 1)))
        (f' := fun y : ℝ ↦ t ^ (ν - 1) * Real.exp (-y * (t + 1)))
        ?_ (fun y _ ↦ ?_) hint ?_
      · exact (continuous_const.mul ((Real.continuous_exp.comp
          (continuous_id.neg.mul continuous_const)).neg.div_const _)).continuousWithinAt
      · have hd1 : HasDerivAt (fun y : ℝ ↦ -y * (t + 1)) (-(t + 1)) y := by
          simpa using (hasDerivAt_id y).neg.mul_const (t + 1)
        have hd2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y * (t + 1)))
            (Real.exp (-y * (t + 1)) * -(t + 1)) y := by
          simpa [Function.comp_def] using (Real.hasDerivAt_exp (-y * (t + 1))).comp y hd1
        have hd3 := (hd2.neg.div_const (t + 1)).const_mul (t ^ (ν - 1))
        refine hd3.congr_deriv ?_
        field_simp
      · have hlim1 : Tendsto (fun y : ℝ ↦ -y * (t + 1)) atTop atBot :=
          tendsto_neg_atTop_atBot.atBot_mul_const (by linarith : 0 < t + 1)
        have hlim2 : Tendsto (fun y : ℝ ↦ Real.exp (-y * (t + 1))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp hlim1
        have hlim3 : Tendsto (fun y : ℝ ↦ t ^ (ν - 1) * (-Real.exp (-y * (t + 1)) / (t + 1)))
            atTop (𝓝 (t ^ (ν - 1) * (-0 / (t + 1)))) :=
          tendsto_const_nhds.mul (hlim2.neg.div_const _)
        simpa using hlim3
    rw [hval]
    have hexp : Real.exp (-a * (t + 1)) = Real.exp (-a) * Real.exp (-a * t) := by
      rw [← Real.exp_add]
      ring_nf
    rw [hexp]
    field_simp
    ring
  have hrhs_inner : ∀ y ∈ Ioi a,
      ∫⁻ t in Ioi (0 : ℝ), f t y =
        ENNReal.ofReal (Real.Gamma ν * (Real.exp (-y) / y ^ ν)) := by
    intro y hy
    have hy0 : 0 < y := ha.trans hy
    have hint := Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hν hy0 le_rfl
    have hint' : IntegrableOn (fun t : ℝ ↦ Real.exp (-y) * (t ^ (ν - 1) * Real.exp (-(y * t))))
        (Ioi (0 : ℝ)) := hint.const_mul _
    have hcongr : EqOn (fun t : ℝ ↦ f t y)
        (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-y) * (t ^ (ν - 1) * Real.exp (-(y * t)))))
        (Ioi (0 : ℝ)) := by
      intro t _
      dsimp only [f]
      congr 1
      have hexp : Real.exp (-y * (t + 1)) = Real.exp (-y) * Real.exp (-(y * t)) := by
        rw [← Real.exp_add]
        ring_nf
      rw [hexp]
      ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      ← ofReal_integral_eq_lintegral_ofReal hint'
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
          have ht0 : 0 < t := ht; positivity)]
    congr 1
    rw [integral_const_mul, Real.integral_Ioi_zero_rpow_mul_exp_neg_mul hν hy0,
      rpow_neg hy0.le, div_eq_mul_inv]
    ring
  have hlhs_eq : (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in Ioi a, f t y) =
      ENNReal.ofReal (Real.exp (-a) * ∫ t in Ioi (0 : ℝ),
        t ^ (ν - 1) * Real.exp (-a * t) / (1 + t)) := by
    rw [setLIntegral_congr_fun measurableSet_Ioi hlhs_inner]
    have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-a) *
        (t ^ (ν - 1) * Real.exp (-a * t) / (1 + t))) (Ioi (0 : ℝ)) :=
      (integrableOn_rpow_mul_exp_neg_div_one_add hν ha).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        have ht0 : 0 < t := ht; positivity), integral_const_mul]
  have hrhs_eq : (∫⁻ y in Ioi a, ∫⁻ t in Ioi (0 : ℝ), f t y) =
      ENNReal.ofReal (Real.Gamma ν * a ^ (1 - ν) * expIntegralReal ν a) := by
    rw [setLIntegral_congr_fun measurableSet_Ioi hrhs_inner]
    have hint_y : IntegrableOn (fun y : ℝ ↦ Real.Gamma ν * (Real.exp (-y) / y ^ ν)) (Ioi a) := by
      have h1 := Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := 1 - ν) zero_lt_one ha
      have h1' : IntegrableOn (fun y : ℝ ↦ Real.Gamma ν * (y ^ (1 - ν - 1) *
          Real.exp (-(1 * y)))) (Ioi a) := h1.const_mul (Real.Gamma ν)
      refine h1'.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
      dsimp only
      have hy0 : 0 < y := ha.trans hy
      have hsub : 1 - ν - 1 = -ν := by ring
      rw [hsub, rpow_neg hy0.le, div_eq_mul_inv, one_mul, mul_comm (Real.exp (-y))]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_y
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ by
        have hy0 : 0 < y := ha.trans hy; positivity)]
    congr 1
    rw [integral_const_mul, expIntegralReal_def]
    have hcov : ∫ y in Ioi a, Real.exp (-y) / y ^ ν =
        ∫ s in Ioi (1 : ℝ), a * (Real.exp (-(a * s)) / (a * s) ^ ν) := by
      have himg : (fun s : ℝ ↦ a * s) '' Ioi (1 : ℝ) = Ioi a := by
        ext y
        simp only [mem_image, mem_Ioi]
        constructor
        · rintro ⟨s, hs, rfl⟩
          nlinarith
        · intro hy
          refine ⟨y / a, (one_lt_div ha).mpr hy, mul_div_cancel₀ y ha.ne'⟩
      rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (f' := fun _ : ℝ ↦ a)
        (fun s _ ↦ by simpa using ((hasDerivAt_id s).const_mul a).hasDerivWithinAt)
        (fun s₁ _ s₂ _ h ↦ mul_left_cancel₀ ha.ne' h)]
      refine setIntegral_congr_fun measurableSet_Ioi fun s (_ : s ∈ Ioi (1 : ℝ)) ↦ ?_
      rw [abs_of_pos ha, smul_eq_mul]
    rw [hcov]
    have hcongr2 : EqOn (fun s : ℝ ↦ a * (Real.exp (-(a * s)) / (a * s) ^ ν))
        (fun s : ℝ ↦ a ^ (1 - ν) * (Real.exp (-a * s) / s ^ ν)) (Ioi (1 : ℝ)) := by
      intro s hs
      dsimp only
      have hs0 : 0 < s := zero_lt_one.trans hs
      rw [mul_rpow ha.le hs0.le, rpow_sub ha, rpow_one]
      have hexp : -(a * s) = -a * s := by ring
      rw [hexp]
      field_simp
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr2, integral_const_mul]
    ring
  change (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in Ioi a, f t y) =
      ∫⁻ y in Ioi a, ∫⁻ t in Ioi (0 : ℝ), f t y at htonelli
  rw [hlhs_eq, hrhs_eq] at htonelli
  have hnonneg1 : 0 ≤ Real.exp (-a) * ∫ t in Ioi (0 : ℝ),
      t ^ (ν - 1) * Real.exp (-a * t) / (1 + t) :=
    mul_nonneg (Real.exp_pos _).le (setIntegral_nonneg measurableSet_Ioi fun t ht ↦ by
      have ht0 : 0 < t := ht; positivity)
  have hnonneg2 : 0 ≤ Real.Gamma ν * a ^ (1 - ν) * expIntegralReal ν a :=
    mul_nonneg (mul_nonneg (Real.Gamma_pos_of_pos hν).le (rpow_nonneg ha.le _))
      (expIntegralReal_nonneg ν ha)
  have heq := (ENNReal.ofReal_eq_ofReal_iff hnonneg1 hnonneg2).mp htonelli
  calc
    ∫ t in Ioi (0 : ℝ), t ^ (ν - 1) * Real.exp (-a * t) / (1 + t)
        = Real.exp a * (Real.exp (-a) *
            ∫ t in Ioi (0 : ℝ), t ^ (ν - 1) * Real.exp (-a * t) / (1 + t)) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ = Real.exp a * (Real.Gamma ν * a ^ (1 - ν) * expIntegralReal ν a) := by rw [heq]
    _ = Real.Gamma ν * a ^ (1 - ν) * Real.exp a * expIntegralReal ν a := by ring

/-- **Result 1** (`\label{res:explicDens}`, Eq. `\label{eq:GilbertGrape}`):
For every dimension $d \ge 1$ and every $\mathbf{x} \in \mathbb{R}^d \setminus \{\mathbf{0}\}$,
integrating out the half-Cauchy scale parameter $\lambda > 0$ in the Gaussian scale mixture
$\mathbf{x} \mid \lambda \sim N(\mathbf{0}, \lambda^2 \mathbf{I}_d)$ yields the explicit Grouped
Horseshoe density $\mathfrak{p}_{\mathrm{HS}, d}(\mathbf{x})$. -/
theorem groupedHorseshoe_scaleMixture_integral {d : ℕ} (hd : 1 ≤ d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ∫ lam in Ioi (0 : ℝ),
      TauCeti.Probability.multivariateGaussianPDFReal 0
        (lam ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) x * halfCauchyPDFReal lam =
      groupedHorseshoePDFReal d x := by
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have ha : 0 < ‖x‖ ^ 2 / 2 := by positivity
  have hν : 0 < (d + 1 : ℝ) / 2 := by positivity
  have hcongr1 : EqOn (fun lam : ℝ ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0
        (lam ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) x * halfCauchyPDFReal lam)
      (fun lam : ℝ ↦ (2 * Real.pi * lam ^ 2) ^ (-(d : ℝ) / 2) *
        Real.exp (-‖x‖ ^ 2 / (2 * lam ^ 2)) * (2 / (Real.pi * (1 + lam ^ 2)))) (Ioi (0 : ℝ)) := by
    intro lam hlam
    dsimp only
    have hlam_pos : 0 < lam := hlam
    rw [← isotropicGaussianPDFReal_eq_multivariateGaussianPDFReal d (sq_pos_of_pos hlam_pos) x,
      isotropicGaussianPDFReal_of_pos d (sq_pos_of_pos hlam_pos), halfCauchyPDFReal_of_pos hlam_pos]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr1]
  have himg : (fun t : ℝ ↦ t ^ (-(1 : ℝ) / 2)) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext lam
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact rpow_pos_of_pos ht _
    · intro hlam
      refine ⟨lam ^ (-2 : ℝ), rpow_pos_of_pos hlam _, ?_⟩
      rw [← rpow_mul hlam.le]
      norm_num
  have hcov : ∫ lam in Ioi (0 : ℝ), (2 * Real.pi * lam ^ 2) ^ (-(d : ℝ) / 2) *
      Real.exp (-‖x‖ ^ 2 / (2 * lam ^ 2)) * (2 / (Real.pi * (1 + lam ^ 2))) =
      ∫ t in Ioi (0 : ℝ), |(1 / 2 : ℝ) * t ^ (-(3 : ℝ) / 2)| *
        ((2 * Real.pi * (t ^ (-(1 : ℝ) / 2)) ^ 2) ^ (-(d : ℝ) / 2) *
          Real.exp (-‖x‖ ^ 2 / (2 * (t ^ (-(1 : ℝ) / 2)) ^ 2)) *
          (2 / (Real.pi * (1 + (t ^ (-(1 : ℝ) / 2)) ^ 2)))) := by
    have hcov0 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (f := fun t : ℝ ↦ t ^ (-(1 : ℝ) / 2))
      (f' := fun t : ℝ ↦ -(1 / 2 : ℝ) * t ^ (-(3 : ℝ) / 2))
      (fun t ht ↦ by
        have ht0 : 0 < t := ht
        have hderiv : HasDerivWithinAt (fun u : ℝ ↦ u ^ (-(1 : ℝ) / 2))
            (-(1 : ℝ) / 2 * t ^ (-(1 : ℝ) / 2 - 1)) (Ioi (0 : ℝ)) t :=
          (Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 2) (Or.inl ht0.ne')).hasDerivWithinAt
        convert hderiv using 1
        have h32 : -(3 : ℝ) / 2 = -(1 : ℝ) / 2 - 1 := by norm_num
        rw [h32]
        ring)
      (fun t₁ ht₁ t₂ ht₂ heq ↦ by
        have ht₁0 : 0 < t₁ := ht₁
        have ht₂0 : 0 < t₂ := ht₂
        have hpow := congrArg (fun u : ℝ ↦ u ^ (-2 : ℝ)) heq
        dsimp only at hpow
        rw [← rpow_mul ht₁0.le, ← rpow_mul ht₂0.le] at hpow
        norm_num at hpow
        exact hpow)
      (fun lam : ℝ ↦ (2 * Real.pi * lam ^ 2) ^ (-(d : ℝ) / 2) *
        Real.exp (-‖x‖ ^ 2 / (2 * lam ^ 2)) * (2 / (Real.pi * (1 + lam ^ 2))))
    rw [himg] at hcov0
    rw [hcov0]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (_ : t ∈ Ioi (0 : ℝ)) ↦ ?_
    rw [neg_mul, abs_neg, smul_eq_mul]
  rw [hcov]
  let C : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.pi⁻¹
  have hcongr2 : EqOn (fun t : ℝ ↦ |(1 / 2 : ℝ) * t ^ (-(3 : ℝ) / 2)| *
      ((2 * Real.pi * (t ^ (-(1 : ℝ) / 2)) ^ 2) ^ (-(d : ℝ) / 2) *
        Real.exp (-‖x‖ ^ 2 / (2 * (t ^ (-(1 : ℝ) / 2)) ^ 2)) *
        (2 / (Real.pi * (1 + (t ^ (-(1 : ℝ) / 2)) ^ 2)))))
      (fun t : ℝ ↦ C * (t ^ ((d + 1 : ℝ) / 2 - 1) *
        Real.exp (-(‖x‖ ^ 2 / 2) * t) / (1 + t))) (Ioi (0 : ℝ)) := by
    intro t ht
    dsimp only
    have ht0 : 0 < t := ht
    have habs : |(1 / 2 : ℝ) * t ^ (-(3 : ℝ) / 2)| = (1 / 2 : ℝ) * t ^ (-(3 : ℝ) / 2) :=
      abs_of_pos (by positivity)
    have hsq : (t ^ (-(1 : ℝ) / 2)) ^ 2 = t⁻¹ := by
      rw [← rpow_natCast, ← rpow_mul ht0.le]
      norm_num
      rw [rpow_neg ht0.le, rpow_one]
    rw [habs, hsq, mul_rpow (by positivity) (inv_nonneg.mpr ht0.le),
      inv_rpow ht0.le, ← rpow_neg ht0.le]
    have hexp : -‖x‖ ^ 2 / (2 * t⁻¹) = -(‖x‖ ^ 2 / 2) * t := by
      field_simp
    have hfrac : 2 / (Real.pi * (1 + t⁻¹)) = 2 * Real.pi⁻¹ * t / (1 + t) := by
      have htne : t ≠ 0 := ht0.ne'
      have ht1ne : 1 + t ≠ 0 := by linarith
      field_simp
      ring
    rw [hexp, hfrac]
    have hpow_comb : t ^ (-(3 : ℝ) / 2) * (t ^ (-(-(d : ℝ) / 2)) * t) =
        t ^ ((d + 1 : ℝ) / 2 - 1) := by
      calc
        t ^ (-(3 : ℝ) / 2) * (t ^ (-(-(d : ℝ) / 2)) * t)
            = t ^ (-(3 : ℝ) / 2) * t ^ (-(-(d : ℝ) / 2)) * t ^ (1 : ℝ) := by
              rw [rpow_one]
              ring
        _ = t ^ (-(3 : ℝ) / 2 + -(-(d : ℝ) / 2) + 1) := by
              rw [← rpow_add ht0, ← rpow_add ht0]
        _ = t ^ ((d + 1 : ℝ) / 2 - 1) := by
              congr 1
              ring
    dsimp only [C]
    calc
      (1 / 2 : ℝ) * t ^ (-(3 : ℝ) / 2) *
          ((2 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(-(d : ℝ) / 2)) *
            Real.exp (-(‖x‖ ^ 2 / 2) * t) * (2 * Real.pi⁻¹ * t / (1 + t)))
          = ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.pi⁻¹) *
              ((t ^ (-(3 : ℝ) / 2) * (t ^ (-(-(d : ℝ) / 2)) * t)) *
                Real.exp (-(‖x‖ ^ 2 / 2) * t) / (1 + t)) := by ring
      _ = (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.pi⁻¹ *
            (t ^ ((d + 1 : ℝ) / 2 - 1) * Real.exp (-(‖x‖ ^ 2 / 2) * t) / (1 + t)) := by
          rw [hpow_comb]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr2, integral_const_mul,
    integral_Ioi_rpow_mul_exp_neg_div_one_add hν ha, groupedHorseshoePDFReal_def,
    groupedHorseshoeConst_def]
  have h2pi : (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.pi⁻¹ * (2 : ℝ) ^ ((d - 1 : ℝ) / 2) =
      (Real.sqrt (2 * Real.pi ^ (d + 2)))⁻¹ := by
    have hsqrt : Real.sqrt (2 * Real.pi ^ (d + 2)) =
        (2 : ℝ) ^ (1 / 2 : ℝ) * Real.pi ^ ((↑(d + 2) : ℝ) * (1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, mul_rpow zero_le_two (pow_nonneg Real.pi_nonneg _),
        ← rpow_natCast Real.pi (d + 2), ← rpow_mul Real.pi_nonneg]
    rw [hsqrt, mul_inv, ← rpow_neg zero_le_two, ← rpow_neg Real.pi_nonneg,
      mul_rpow zero_le_two Real.pi_nonneg]
    have hp1 : Real.pi⁻¹ = Real.pi ^ (-1 : ℝ) := (rpow_neg_one Real.pi).symm
    rw [hp1]
    calc
      (2 : ℝ) ^ (-(d : ℝ) / 2) * Real.pi ^ (-(d : ℝ) / 2) * Real.pi ^ (-1 : ℝ) *
          (2 : ℝ) ^ ((d - 1 : ℝ) / 2)
          = ((2 : ℝ) ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ ((d - 1 : ℝ) / 2)) *
              (Real.pi ^ (-(d : ℝ) / 2) * Real.pi ^ (-1 : ℝ)) := by ring
      _ = (2 : ℝ) ^ (-(d : ℝ) / 2 + (d - 1 : ℝ) / 2) *
            Real.pi ^ (-(d : ℝ) / 2 + -1) := by
          rw [← rpow_add zero_lt_two, ← rpow_add Real.pi_pos]
      _ = (2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.pi ^ (-((↑(d + 2) : ℝ) * (1 / 2 : ℝ))) := by
          push_cast
          congr 2 <;> ring
  have hconst_eq : C * (Real.Gamma ((d + 1 : ℝ) / 2) * (‖x‖ ^ 2 / 2) ^ (1 - (d + 1 : ℝ) / 2)) =
      Real.Gamma ((d + 1 : ℝ) / 2) / Real.sqrt (2 * Real.pi ^ (d + 2)) / ‖x‖ ^ (d - 1) := by
    have hexp1 : 1 - (d + 1 : ℝ) / 2 = -((d - 1 : ℝ) / 2) := by ring
    rw [hexp1, div_rpow (sq_nonneg _) zero_le_two,
      ← rpow_natCast ‖x‖ 2, ← rpow_mul hxnorm.le]
    have hexp2 : ((2 : ℕ) : ℝ) * -((d - 1 : ℝ) / 2) = -((d - 1 : ℝ)) := by norm_num; ring
    rw [hexp2, rpow_neg hxnorm.le]
    have hnorm_pow : ‖x‖ ^ (d - 1 : ℝ) = ‖x‖ ^ (d - 1) := by
      rw [← Nat.cast_one, ← Nat.cast_sub hd, rpow_natCast]
    rw [hnorm_pow]
    dsimp only [C]
    calc
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.pi⁻¹ *
          (Real.Gamma ((d + 1 : ℝ) / 2) * ((‖x‖ ^ (d - 1))⁻¹ / (2 : ℝ) ^ (-((d - 1 : ℝ) / 2))))
          = Real.Gamma ((d + 1 : ℝ) / 2) *
              ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.pi⁻¹ *
                ((2 : ℝ) ^ (-((d - 1 : ℝ) / 2)))⁻¹) *
              (‖x‖ ^ (d - 1))⁻¹ := by ring
      _ = Real.Gamma ((d + 1 : ℝ) / 2) *
            ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.pi⁻¹ *
              (2 : ℝ) ^ ((d - 1 : ℝ) / 2)) *
            (‖x‖ ^ (d - 1))⁻¹ := by
          rw [← rpow_neg zero_le_two, neg_neg]
      _ = Real.Gamma ((d + 1 : ℝ) / 2) * (Real.sqrt (2 * Real.pi ^ (d + 2)))⁻¹ *
            (‖x‖ ^ (d - 1))⁻¹ := by rw [h2pi]
      _ = Real.Gamma ((d + 1 : ℝ) / 2) / Real.sqrt (2 * Real.pi ^ (d + 2)) / ‖x‖ ^ (d - 1) := by
          simp only [div_eq_mul_inv]
  calc
    C * (Real.Gamma ((d + 1 : ℝ) / 2) * (‖x‖ ^ 2 / 2) ^ (1 - (d + 1 : ℝ) / 2) *
        Real.exp (‖x‖ ^ 2 / 2) * expIntegralReal ((d + 1 : ℝ) / 2) (‖x‖ ^ 2 / 2))
        = (C * (Real.Gamma ((d + 1 : ℝ) / 2) * (‖x‖ ^ 2 / 2) ^ (1 - (d + 1 : ℝ) / 2))) *
            Real.exp (‖x‖ ^ 2 / 2) * expIntegralReal ((d + 1 : ℝ) / 2) (‖x‖ ^ 2 / 2) := by ring
    _ = Real.Gamma ((d + 1 : ℝ) / 2) / Real.sqrt (2 * Real.pi ^ (d + 2)) / ‖x‖ ^ (d - 1) *
          Real.exp (‖x‖ ^ 2 / 2) * expIntegralReal ((d + 1 : ℝ) / 2) (‖x‖ ^ 2 / 2) := by
        rw [hconst_eq]
    _ = Real.Gamma ((d + 1 : ℝ) / 2) / Real.sqrt (2 * Real.pi ^ (d + 2)) *
          Real.exp (‖x‖ ^ 2 / 2) * expIntegralReal ((d + 1 : ℝ) / 2) (‖x‖ ^ 2 / 2) /
          ‖x‖ ^ (d - 1) := by ring

/-- Univariate ($d = 1$) specialization of the Grouped Horseshoe density (Section 2 of the paper):
$\mathfrak{p}_{\mathrm{HS}, 1}(x) = \frac{1}{\sqrt{2\pi^3}} \exp(\|x\|^2/2) E_1(\|x\|^2/2)$. -/
theorem groupedHorseshoePDFReal_one (x : EuclideanSpace ℝ (Fin 1)) :
    groupedHorseshoePDFReal 1 x =
      1 / Real.sqrt (2 * Real.pi ^ 3) * Real.exp (‖x‖ ^ 2 / 2) *
        expIntegralReal 1 (‖x‖ ^ 2 / 2) := by
  rw [groupedHorseshoePDFReal_def, groupedHorseshoeConst_def]
  have h1 : ((1 : ℕ) + 1 : ℝ) / 2 = 1 := by norm_num
  rw [h1, Real.Gamma_one]
  norm_num

/-- Bivariate ($d = 2$) specialization of the Grouped Horseshoe density (Section 2 of the paper):
$\mathfrak{p}_{\mathrm{HS}, 2}(\mathbf{x}) = \frac{1}{2\sqrt{2\pi^3}} \exp(\|\mathbf{x}\|^2/2)
E_{3/2}(\|\mathbf{x}\|^2/2) / \|\mathbf{x}\|$. -/
theorem groupedHorseshoePDFReal_two (x : EuclideanSpace ℝ (Fin 2)) :
    groupedHorseshoePDFReal 2 x =
      1 / (2 * Real.sqrt (2 * Real.pi ^ 3)) * Real.exp (‖x‖ ^ 2 / 2) *
        expIntegralReal (3 / 2) (‖x‖ ^ 2 / 2) / ‖x‖ := by
  rw [groupedHorseshoePDFReal_def, groupedHorseshoeConst_def]
  have h32 : ((2 : ℕ) + 1 : ℝ) / 2 = 1 / 2 + 1 := by norm_num
  have h32' : ((2 : ℕ) + 1 : ℝ) / 2 = 3 / 2 := by norm_num
  rw [h32, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hden : Real.sqrt (2 * Real.pi ^ (2 + 2)) =
      Real.sqrt Real.pi * Real.sqrt (2 * Real.pi ^ 3) := by
    rw [← Real.sqrt_mul Real.pi_nonneg]
    congr 1
    ring
  rw [hden, ← h32, h32']
  have hsqrtpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  simp only [Nat.reduceSubDiff, pow_one]
  field_simp

/-! ### Integrability and Probability Normalization -/

theorem measurable_groupedHorseshoePDFReal (d : ℕ) :
    Measurable (groupedHorseshoePDFReal d) := by
  have heq : groupedHorseshoePDFReal d = fun x : EuclideanSpace ℝ (Fin d) ↦
      groupedHorseshoeConst d * Real.exp (‖x‖ ^ 2 / 2) *
        (∫ t in Ioi (1 : ℝ), Real.exp (-(‖x‖ ^ 2 / 2) * t) / t ^ ((d + 1 : ℝ) / 2)) /
        ‖x‖ ^ (d - 1) := rfl
  rw [heq]
  have hmeas_int : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
      ∫ t in Ioi (1 : ℝ), Real.exp (-(‖x‖ ^ 2 / 2) * t) / t ^ ((d + 1 : ℝ) / 2) := by
    refine StronglyMeasurable.measurable ?_
    refine StronglyMeasurable.integral_prod_right'
      (f := fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        Real.exp (-(‖p.1‖ ^ 2 / 2) * p.2) / p.2 ^ ((d + 1 : ℝ) / 2)) ?_
    refine Measurable.stronglyMeasurable ?_
    exact (Real.measurable_exp.comp
      (((measurable_fst.norm.pow_const 2).div_const 2).neg.mul measurable_snd)).div
      (measurable_snd.pow_const _)
  exact (((measurable_const.mul (Real.measurable_exp.comp
    ((measurable_norm.pow_const 2).div_const 2))).mul hmeas_int).div
    (measurable_norm.pow_const _))

/-- The Grouped Horseshoe density is integrable on `EuclideanSpace ℝ (Fin d)` for $d \ge 1$,
integrates to $1$, and induces a probability measure. -/
theorem integrable_groupedHorseshoePDFReal_and_integral_eq_one {d : ℕ} (hd : 1 ≤ d) :
    Integrable (groupedHorseshoePDFReal d) ∧
      ∫ x : EuclideanSpace ℝ (Fin d), groupedHorseshoePDFReal d x = 1 := by
  have hne : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  have hsingleton : (volume : Measure (EuclideanSpace ℝ (Fin d))) ({0} : Set _) = 0 :=
    measure_singleton 0
  have hint_hc : IntegrableOn halfCauchyPDFReal (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_halfCauchyPDFReal
  have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
      ENNReal.ofReal (groupedHorseshoePDFReal d x) =
        ∫⁻ lam in Ioi (0 : ℝ), ENNReal.ofReal
          (isotropicGaussianPDFReal d (lam ^ 2) x * halfCauchyPDFReal lam) := by
    rw [ae_iff]
    have hsub : {x : EuclideanSpace ℝ (Fin d) | ¬ ENNReal.ofReal (groupedHorseshoePDFReal d x) =
        ∫⁻ lam in Ioi (0 : ℝ), ENNReal.ofReal
          (isotropicGaussianPDFReal d (lam ^ 2) x * halfCauchyPDFReal lam)} ⊆ {0} := by
      intro x hx
      rw [mem_singleton_iff]
      by_contra hx0
      apply hx
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hint_lam : IntegrableOn (fun lam : ℝ ↦
          isotropicGaussianPDFReal d (lam ^ 2) x * halfCauchyPDFReal lam) (Ioi (0 : ℝ)) := by
        let M : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * (‖x‖ ^ (-((d : ℝ)))) *
          ((d : ℝ) / 2) ^ ((d : ℝ) / 2) * Real.exp (-((d : ℝ) / 2)) * 2 ^ ((d : ℝ) / 2)
        have hmeas_lam : Measurable fun lam : ℝ ↦
            isotropicGaussianPDFReal d (lam ^ 2) x * halfCauchyPDFReal lam := by
          have h1 : Measurable fun lam : ℝ ↦ isotropicGaussianPDFReal d (lam ^ 2) x := by
            have heq : (fun lam : ℝ ↦ isotropicGaussianPDFReal d (lam ^ 2) x) =
                fun lam : ℝ ↦ if 0 < lam ^ 2 then
                  (2 * Real.pi * lam ^ 2) ^ (-(d : ℝ) / 2) *
                    Real.exp (-‖x‖ ^ 2 / (2 * lam ^ 2)) else 0 := rfl
            rw [heq]
            refine Measurable.ite (measurableSet_lt measurable_const (measurable_id.pow_const 2))
              ?_ measurable_const
            exact ((measurable_const.mul (measurable_id.pow_const 2)).pow_const _).mul
              (Real.measurable_exp.comp (measurable_const.div
                (measurable_const.mul (measurable_id.pow_const 2))))
          exact h1.mul measurable_halfCauchyPDFReal
        refine (hint_hc.const_mul M).mono' hmeas_lam.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
        have hlam_pos : 0 < lam := hlam
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (isotropicGaussianPDFReal_nonneg _ _ _)
          (halfCauchyPDFReal_nonneg _)),
          isotropicGaussianPDFReal_of_pos d (sq_pos_of_pos hlam_pos)]
        refine mul_le_mul_of_nonneg_right ?_ (halfCauchyPDFReal_nonneg lam)
        have hu : 0 < ‖x‖ ^ 2 / (2 * lam ^ 2) := by positivity
        have hdpos : 0 < (d : ℝ) / 2 := by positivity
        have hexp_bound : (‖x‖ ^ 2 / (2 * lam ^ 2)) ^ ((d : ℝ) / 2) *
            Real.exp (-‖x‖ ^ 2 / (2 * lam ^ 2)) ≤
            ((d : ℝ) / 2) ^ ((d : ℝ) / 2) * Real.exp (-((d : ℝ) / 2)) := by
          have hlog := Real.log_le_sub_one_of_pos (div_pos hu hdpos)
          rw [Real.log_div hu.ne' hdpos.ne', sub_le_iff_le_add] at hlog
          have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog hdpos.le)
          rw [mul_comm ((d : ℝ) / 2), Real.exp_mul, Real.exp_log hu] at hexp
          calc
            (‖x‖ ^ 2 / (2 * lam ^ 2)) ^ ((d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * lam ^ 2))
                ≤ Real.exp ((d : ℝ) / 2 * ((‖x‖ ^ 2 / (2 * lam ^ 2)) / ((d : ℝ) / 2) - 1 +
                    Real.log ((d : ℝ) / 2))) * Real.exp (-‖x‖ ^ 2 / (2 * lam ^ 2)) :=
                  mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
            _ = Real.exp ((d : ℝ) / 2 * Real.log ((d : ℝ) / 2)) *
                  Real.exp (-((d : ℝ) / 2)) := by
                rw [← Real.exp_add, ← Real.exp_add]
                congr 1
                rw [mul_add, mul_sub, mul_div_cancel₀ _ hdpos.ne']
                ring
            _ = ((d : ℝ) / 2) ^ ((d : ℝ) / 2) * Real.exp (-((d : ℝ) / 2)) := by
                rw [mul_comm ((d : ℝ) / 2), Real.exp_mul, Real.exp_log hdpos]
        have hscale : (2 * Real.pi * lam ^ 2) ^ (-(d : ℝ) / 2) =
            (2 * Real.pi) ^ (-(d : ℝ) / 2) * ‖x‖ ^ (-(d : ℝ)) *
              (‖x‖ ^ 2 / (2 * lam ^ 2)) ^ ((d : ℝ) / 2) * 2 ^ ((d : ℝ) / 2) := by
          rw [mul_rpow (by positivity) (sq_nonneg lam),
            div_rpow (sq_nonneg _) (by positivity),
            mul_rpow zero_le_two (sq_nonneg lam),
            ← rpow_natCast ‖x‖ 2, ← rpow_natCast lam 2,
            ← rpow_mul hxpos.le, ← rpow_mul hlam_pos.le, ← rpow_mul hlam_pos.le]
          have h1 : ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = (d : ℝ) := by norm_num; ring
          have h2 : ((2 : ℕ) : ℝ) * (-(d : ℝ) / 2) = -(d : ℝ) := by norm_num; ring
          rw [h1, h2, rpow_neg hxpos.le, rpow_neg hlam_pos.le]
          have h2ne : (2 : ℝ) ^ ((d : ℝ) / 2) ≠ 0 := by positivity
          have hlamne : lam ^ (d : ℝ) ≠ 0 := by positivity
          have hxne : ‖x‖ ^ (d : ℝ) ≠ 0 := by positivity
          field_simp
        rw [hscale]
        dsimp only [M]
        have hpos_pref : 0 ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) * ‖x‖ ^ (-(d : ℝ)) := by positivity
        have hpos_2 : 0 ≤ (2 : ℝ) ^ ((d : ℝ) / 2) := by positivity
        calc
          (2 * Real.pi) ^ (-(d : ℝ) / 2) * ‖x‖ ^ (-(d : ℝ)) *
              (‖x‖ ^ 2 / (2 * lam ^ 2)) ^ ((d : ℝ) / 2) * 2 ^ ((d : ℝ) / 2) *
              Real.exp (-‖x‖ ^ 2 / (2 * lam ^ 2))
              = ((2 * Real.pi) ^ (-(d : ℝ) / 2) * ‖x‖ ^ (-(d : ℝ))) *
                  ((‖x‖ ^ 2 / (2 * lam ^ 2)) ^ ((d : ℝ) / 2) *
                    Real.exp (-‖x‖ ^ 2 / (2 * lam ^ 2))) * 2 ^ ((d : ℝ) / 2) := by ring
          _ ≤ ((2 * Real.pi) ^ (-(d : ℝ) / 2) * ‖x‖ ^ (-(d : ℝ))) *
                (((d : ℝ) / 2) ^ ((d : ℝ) / 2) * Real.exp (-((d : ℝ) / 2))) *
                2 ^ ((d : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_bound hpos_pref) hpos_2
          _ = (2 * Real.pi) ^ (-(d : ℝ) / 2) * ‖x‖ ^ (-((d : ℝ))) *
                ((d : ℝ) / 2) ^ ((d : ℝ) / 2) * Real.exp (-((d : ℝ) / 2)) *
                2 ^ ((d : ℝ) / 2) := by ring
      rw [← ofReal_integral_eq_lintegral_ofReal hint_lam
        (Filter.Eventually.of_forall fun lam ↦ mul_nonneg
          (isotropicGaussianPDFReal_nonneg _ _ _) (halfCauchyPDFReal_nonneg _))]
      congr 1
      have hcongr : EqOn (fun lam : ℝ ↦
          isotropicGaussianPDFReal d (lam ^ 2) x * halfCauchyPDFReal lam)
          (fun lam : ℝ ↦ TauCeti.Probability.multivariateGaussianPDFReal 0
            (lam ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) x * halfCauchyPDFReal lam)
          (Ioi (0 : ℝ)) := by
        intro lam hlam
        dsimp only
        rw [isotropicGaussianPDFReal_eq_multivariateGaussianPDFReal d (sq_pos_of_pos hlam) x]
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
        groupedHorseshoe_scaleMixture_integral hd hx0]
    exact measure_mono_null hsub hsingleton
  let g : EuclideanSpace ℝ (Fin d) → ℝ → ℝ≥0∞ := fun x lam ↦
    ENNReal.ofReal (isotropicGaussianPDFReal d (lam ^ 2) x * halfCauchyPDFReal lam)
  have hGmeas : Measurable (Function.uncurry g) := by
    refine ENNReal.measurable_ofReal.comp ?_
    have h1 : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        isotropicGaussianPDFReal d (p.2 ^ 2) p.1 := by
      have heq : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
          isotropicGaussianPDFReal d (p.2 ^ 2) p.1) =
          (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
            if 0 < p.2 ^ 2 then (2 * Real.pi * p.2 ^ 2) ^ (-(d : ℝ) / 2) *
              Real.exp (-‖p.1‖ ^ 2 / (2 * p.2 ^ 2)) else 0) := rfl
      rw [heq]
      refine Measurable.ite (measurableSet_lt measurable_const (measurable_snd.pow_const 2)) ?_
        measurable_const
      exact ((measurable_const.mul (measurable_snd.pow_const 2)).pow_const _).mul
        (Real.measurable_exp.comp ((measurable_fst.norm.pow_const 2).neg.div
          (measurable_const.mul (measurable_snd.pow_const 2))))
    exact h1.mul (measurable_halfCauchyPDFReal.comp measurable_snd)
  have hlint :
      ∫⁻ x : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (groupedHorseshoePDFReal d x) = 1 := by
    rw [lintegral_congr_ae hae]
    change (∫⁻ x : EuclideanSpace ℝ (Fin d), ∫⁻ lam in Ioi (0 : ℝ), g x lam) = 1
    rw [lintegral_lintegral_swap hGmeas.aemeasurable]
    have hinner : EqOn (fun lam : ℝ ↦ ∫⁻ x : EuclideanSpace ℝ (Fin d), g x lam)
        (fun lam : ℝ ↦ ENNReal.ofReal (halfCauchyPDFReal lam)) (Ioi (0 : ℝ)) := by
      intro lam hlam
      have hlam_pos : 0 < lam := hlam
      dsimp only
      have hmeas_x : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (isotropicGaussianPDFReal d (lam ^ 2) x) := by
        refine ENNReal.measurable_ofReal.comp ?_
        have heq : isotropicGaussianPDFReal d (lam ^ 2) = fun x : EuclideanSpace ℝ (Fin d) ↦
            (2 * Real.pi * lam ^ 2) ^ (-(d : ℝ) / 2) *
              Real.exp (-‖x‖ ^ 2 / (2 * lam ^ 2)) := by
          ext x
          exact isotropicGaussianPDFReal_of_pos d (sq_pos_of_pos hlam_pos) x
        rw [heq]
        fun_prop
      have hcongr : (fun x : EuclideanSpace ℝ (Fin d) ↦ g x lam) =
          fun x ↦ ENNReal.ofReal (halfCauchyPDFReal lam) *
            ENNReal.ofReal (isotropicGaussianPDFReal d (lam ^ 2) x) := by
        ext x
        dsimp only [g]
        rw [mul_comm, ENNReal.ofReal_mul (halfCauchyPDFReal_nonneg lam)]
      rw [hcongr, lintegral_const_mul _ hmeas_x]
      have hint_x : Integrable (isotropicGaussianPDFReal d (lam ^ 2)) := by
        have hposdef : ((lam ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
          Matrix.PosDef.one.smul (sq_pos_of_pos hlam_pos)
        have hmeas := TauCeti.Probability.multivariateGaussian_eq_withDensity hposdef
          (0 : EuclideanSpace ℝ (Fin d))
        have hlt : ∫⁻ x : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (isotropicGaussianPDFReal d (lam ^ 2) x) < ⊤ := by
          have hcongr2 : (fun x : EuclideanSpace ℝ (Fin d) ↦
              ENNReal.ofReal (isotropicGaussianPDFReal d (lam ^ 2) x)) =
              TauCeti.Probability.multivariateGaussianPDF (0 : EuclideanSpace ℝ (Fin d))
                ((lam ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
            ext x
            rw [TauCeti.Probability.multivariateGaussianPDF_def,
              isotropicGaussianPDFReal_eq_multivariateGaussianPDFReal d (sq_pos_of_pos hlam_pos) x]
          rw [hcongr2, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hmeas]
          exact measure_lt_top _ _
        have haes : AEStronglyMeasurable (isotropicGaussianPDFReal d (lam ^ 2)) volume := by
          have heq : isotropicGaussianPDFReal d (lam ^ 2) = fun x : EuclideanSpace ℝ (Fin d) ↦
              (2 * Real.pi * lam ^ 2) ^ (-(d : ℝ) / 2) *
                Real.exp (-‖x‖ ^ 2 / (2 * lam ^ 2)) := by
            ext x
            exact isotropicGaussianPDFReal_of_pos d (sq_pos_of_pos hlam_pos) x
          rw [heq]
          fun_prop
        refine ⟨haes, ?_⟩
        rw [HasFiniteIntegral]
        have hnorm_x : (fun x : EuclideanSpace ℝ (Fin d) ↦
            ‖isotropicGaussianPDFReal d (lam ^ 2) x‖ₑ) =
            fun x ↦ ENNReal.ofReal (isotropicGaussianPDFReal d (lam ^ 2) x) := by
          ext x
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (isotropicGaussianPDFReal_nonneg _ _ x)]
        rw [hnorm_x]
        exact hlt
      rw [← ofReal_integral_eq_lintegral_ofReal hint_x
        (Filter.Eventually.of_forall fun x ↦ isotropicGaussianPDFReal_nonneg _ _ x),
        integral_isotropicGaussianPDFReal_eq_one hd (sq_pos_of_pos hlam_pos),
        ENNReal.ofReal_one, mul_one]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
      ← ofReal_integral_eq_lintegral_ofReal hint_hc
        (Filter.Eventually.of_forall fun lam ↦ halfCauchyPDFReal_nonneg lam),
      integral_Ioi_halfCauchyPDFReal, ENNReal.ofReal_one]
  refine ⟨⟨(measurable_groupedHorseshoePDFReal d).aestronglyMeasurable, ?_⟩, ?_⟩
  · have hnorm : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖groupedHorseshoePDFReal d x‖ₑ) =
        fun x ↦ ENNReal.ofReal (groupedHorseshoePDFReal d x) := by
      ext x
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (groupedHorseshoePDFReal_nonneg d x)]
    rw [HasFiniteIntegral, hnorm, hlint]
    exact ENNReal.one_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun x ↦ groupedHorseshoePDFReal_nonneg d x)
      (measurable_groupedHorseshoePDFReal d).aestronglyMeasurable, hlint, ENNReal.toReal_one]

/-- Integrability of `groupedHorseshoePDFReal d` for $d \ge 1$. -/
theorem integrable_groupedHorseshoePDFReal {d : ℕ} (hd : 1 ≤ d) :
    Integrable (groupedHorseshoePDFReal d) :=
  (integrable_groupedHorseshoePDFReal_and_integral_eq_one hd).1

/-- Total probability integral
$\int_{\mathbb{R}^d} \mathfrak{p}_{\mathrm{HS}, d}(\mathbf{x})\,d\mathbf{x} = 1$ for $d \ge 1$. -/
theorem integral_groupedHorseshoePDFReal_eq_one {d : ℕ} (hd : 1 ≤ d) :
    ∫ x : EuclideanSpace ℝ (Fin d), groupedHorseshoePDFReal d x = 1 :=
  (integrable_groupedHorseshoePDFReal_and_integral_eq_one hd).2

/-- The Grouped Horseshoe measure `groupedHorseshoeMeasure d` is a probability measure
for $d \ge 1$. -/
theorem isProbabilityMeasure_groupedHorseshoeMeasure {d : ℕ} (hd : 1 ≤ d) :
    IsProbabilityMeasure (groupedHorseshoeMeasure d) := by
  refine ⟨?_⟩
  rw [groupedHorseshoeMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_groupedHorseshoePDFReal hd)
      (Filter.Eventually.of_forall fun x ↦ groupedHorseshoePDFReal_nonneg d x),
    integral_groupedHorseshoePDFReal_eq_one hd, ENNReal.ofReal_one]

end Papers.arxiv_2407_11423
