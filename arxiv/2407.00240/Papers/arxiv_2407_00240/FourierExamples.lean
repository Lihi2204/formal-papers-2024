module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Rebecca Morrison and Estelle Basor, "Exact mean and covariance formulas after diagonal
   transformations of a multivariate normal", arXiv:2407.00240 (v1),
   https://arxiv.org/abs/2407.00240v1. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement
   by the original authors is implied. See README.md. -/

public import Papers.arxiv_2407_00240.Defs
public import Papers.arxiv_2407_00240.FourierTransform
public import Papers.arxiv_2407_00240.GaussianHermiteTransform
public import Papers.arxiv_2407_00240.IntegralFormulas

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Section 4.1.1: Gaussian Fourier Example (`ex:gauss`) and General Bounded-Spectrum Covariance

This module formalizes Example `\ref{ex:gauss}` and the general bounded-spectrum Fourier covariance
representation used across Section 4.1.1 of *Exact mean and covariance formulas after diagonal
transformations of a multivariate normal* (Examples `\ref{ex:char}` and `\ref{ex:uni}` live in
`Papers.arxiv_2407_00240.FourierCharAndUniformExamples` and Example `\ref{ex:char-x}` lives in
`Papers.arxiv_2407_00240.FourierIdIndicatorExample`):

1. **Example `\ref{ex:gauss}` (Gaussian function)**:
   `angularFourierScaled_gaussian_eq` and `transformedCovPair_gaussian_pdf` give
   `τ_{ij} = (2π)⁻¹ (((a + σ_{ii})(b + σ_{jj}) - σ_{ij}^2)^(-1/2)` minus
   `((a + σ_{ii})(b + σ_{jj}))^(-1/2))`
   for `f_i(x) = (2π a)^(-1/2) exp(-x^2 / (2a))` and `f_j(x) = (2π b)^(-1/2) exp(-x^2 / (2b))`.
2. **General bounded-spectrum Fourier covariance (`transformedCovPair_eq_fourier_of_bdd_ae`)**:
   Under unit variances `σ_{ii} = σ_{jj} = 1` and `|σ_{ij}| < 1`, if `f ∈ L^1(ℝ)` has
   `HasGaussianIntegrability f` and `angularFourierScaled f = (2π)⁻¹ g` a.e. with `g` bounded,
   then `τ_{ij}(f, f) = (4π^2)⁻¹ ∬ g(y) g(z) (exp(-σ_{ij} y z) - 1) exp(-(y^2 + z^2)/2) dy dz`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Polynomial Real Filter
open scoped BigOperators FourierTransform Interval NNReal Topology

namespace Papers.arxiv_2407_00240

/-! ### 1. Example `\ref{ex:gauss}`: Gaussian PDF Transformations -/

/-- Scaled angular Fourier transform of the unnormalized Gaussian `y ↦ exp(-a y^2 / 2)` (`a > 0`):
`angularFourierScaled (fun y ↦ exp(-a y^2 / 2)) x = (2π a)^(-1/2) exp(-x^2 / (2a))`. -/
theorem angularFourierScaled_gaussian_eq {a : ℝ} (ha : 0 < a) (x : ℝ) :
    angularFourierScaled (fun y : ℝ ↦ Complex.exp (-((a : ℂ) * (y : ℂ) ^ 2 / 2))) x =
      ((1 / Real.sqrt (2 * Real.pi * a) * Real.exp (-(x ^ 2 / (2 * a))) : ℝ) : ℂ) := by
  rw [angularFourierScaled_apply]
  have hb : (-((a / 2 : ℝ) : ℂ)).re < 0 := by simp [half_pos ha]
  have hint := integral_cexp_quadratic hb (-Complex.I * (x : ℂ)) 0
  have hrew : (∫ y : ℝ, Complex.exp (-((a : ℂ) * (y : ℂ) ^ 2 / 2)) *
        Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ))) =
      ∫ y : ℝ, Complex.exp (-((a / 2 : ℝ) : ℂ) * (y : ℂ) ^ 2 +
        (-Complex.I * (x : ℂ)) * (y : ℂ) + 0) := by
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [← Complex.exp_add, add_zero]
    congr 1; push_cast; ring
  rw [hrew, hint, neg_neg, zero_sub]
  have hpi_a : ((Real.pi : ℂ) / ((a / 2 : ℝ) : ℂ)) ^ ((1 : ℂ) / 2) =
      ((Real.sqrt (2 * Real.pi / a) : ℝ) : ℂ) := by
    have hdiv : ((Real.pi : ℂ) / ((a / 2 : ℝ) : ℂ)) = (((2 * Real.pi / a : ℝ) : ℂ)) := by
      push_cast; field_simp [ha.ne']
    rw [hdiv, show ((1 : ℂ) / 2) = (((1 / 2 : ℝ) : ℂ)) by norm_num,
      ← Complex.ofReal_cpow (by positivity : 0 ≤ 2 * Real.pi / a),
      ← Real.sqrt_eq_rpow]
  have hexp_c : Complex.exp (-((-Complex.I * (x : ℂ)) ^ 2 / (4 * -((a / 2 : ℝ) : ℂ)))) =
      ((Real.exp (-(x ^ 2 / (2 * a))) : ℝ) : ℂ) := by
    have harg : -((-Complex.I * (x : ℂ)) ^ 2 / (4 * -((a / 2 : ℝ) : ℂ))) =
        (((-(x ^ 2 / (2 * a)) : ℝ) : ℂ)) := by
      have hi2 : (-Complex.I * (x : ℂ)) ^ 2 = -((x : ℂ) ^ 2) := by
        calc (-Complex.I * (x : ℂ)) ^ 2 = Complex.I ^ 2 * (x : ℂ) ^ 2 := by ring
          _ = -1 * (x : ℂ) ^ 2 := by rw [Complex.I_sq]
          _ = -((x : ℂ) ^ 2) := by ring
      rw [hi2]
      push_cast
      field_simp [ha.ne']
      ring
    rw [harg, Complex.ofReal_exp]
  rw [hpi_a, hexp_c]
  norm_cast
  have hsqrt_div : Real.sqrt (2 * Real.pi / a) = Real.sqrt (2 * Real.pi) / Real.sqrt a :=
    Real.sqrt_div (by positivity) a
  have hsqrt_mul : Real.sqrt (2 * Real.pi * a) = Real.sqrt (2 * Real.pi) * Real.sqrt a :=
    Real.sqrt_mul (by positivity) a
  have hpi_sq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
  have ha_ne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  rw [hsqrt_div, hsqrt_mul]
  calc (2 * Real.pi)⁻¹ * (Real.sqrt (2 * Real.pi) / Real.sqrt a * Real.exp (-(x ^ 2 / (2 * a))))
      = (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.sqrt (2 * Real.pi) / Real.sqrt a * Real.exp (-(x ^ 2 / (2 * a)))) := by
        rw [hpi_sq]
    _ = 1 / (Real.sqrt (2 * Real.pi) * Real.sqrt a) * Real.exp (-(x ^ 2 / (2 * a))) := by
        field_simp [hpi_ne, ha_ne]

/-- **Example `\ref{ex:gauss}` (lines 621–634)**: for `a, b > 0` and
`f_i(x) = (2π a)^(-1/2) exp(-x^2 / (2a))`, `f_j(x) = (2π b)^(-1/2) exp(-x^2 / (2b))`,
`τ_{ij} = (2π)⁻¹ (((a + σ_{ii})(b + σ_{jj}) - σ_{ij}^2)^(-1/2)
  - ((a + σ_{ii})(b + σ_{jj}))^(-1/2))`. -/
theorem transformedCovPair_gaussian_pdf {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    transformedCovPair S i j
        (fun x : ℝ ↦ 1 / Real.sqrt (2 * Real.pi * a) * Real.exp (-(x ^ 2 / (2 * a))))
        (fun x : ℝ ↦ 1 / Real.sqrt (2 * Real.pi * b) * Real.exp (-(x ^ 2 / (2 * b)))) =
      (2 * Real.pi)⁻¹ *
        (((a + S i i) * (b + S j j) - S i j ^ 2) ^ (-(1 / 2 : ℝ)) -
          ((a + S i i) * (b + S j j)) ^ (-(1 / 2 : ℝ))) := by
  let g₁ : ℝ → ℂ := fun y ↦ Complex.exp (-((a : ℂ) * (y : ℂ) ^ 2 / 2))
  let g₂ : ℝ → ℂ := fun z ↦ Complex.exp (-((b : ℂ) * (z : ℂ) ^ 2 / 2))
  have hg₁_int : Integrable g₁ volume := by
    refine ((_root_.integrable_exp_neg_mul_sq (half_pos ha)).const_mul 1).mono' (by fun_prop)
      (.of_forall fun y ↦ ?_)
    rw [Complex.norm_exp]
    have hre : (-((a : ℂ) * (y : ℂ) ^ 2 / 2)).re = -(a / 2 * y ^ 2) := by
      have hc : -((a : ℂ) * (y : ℂ) ^ 2 / 2) = (((-(a / 2 * y ^ 2) : ℝ) : ℂ)) := by
        push_cast; ring
      rw [hc, Complex.ofReal_re]
    rw [hre, one_mul]; ring_nf; exact le_rfl
  have hg₂_int : Integrable g₂ volume := by
    refine ((_root_.integrable_exp_neg_mul_sq (half_pos hb)).const_mul 1).mono' (by fun_prop)
      (.of_forall fun z ↦ ?_)
    rw [Complex.norm_exp]
    have hre : (-((b : ℂ) * (z : ℂ) ^ 2 / 2)).re = -(b / 2 * z ^ 2) := by
      have hc : -((b : ℂ) * (z : ℂ) ^ 2 / 2) = (((-(b / 2 * z ^ 2) : ℝ) : ℂ)) := by
        push_cast; ring
      rw [hc, Complex.ofReal_re]
    rw [hre, one_mul]; ring_nf; exact le_rfl
  have hft := transformedCovPair_eq_fourier_integral_of_integrable hS i j hg₁_int hg₂_int
    (angularFourierScaled_gaussian_eq ha) (angularFourierScaled_gaussian_eq hb)
  have hii := hS.diag_nonneg (i := i)
  have hjj := hS.diag_nonneg (i := j)
  have hdet_S : S i j ^ 2 ≤ S i i * S j j := by
    have hnn := (hS.submatrix ![i, j]).det_nonneg
    rw [Matrix.det_fin_two] at hnn
    simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hnn
    have hsymm : S j i = S i j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hS.isHermitian i) j
    rw [hsymm] at hnn
    linarith
  have ha_ii : 0 < a + S i i := by linarith
  have hb_jj : 0 < b + S j j := by linarith
  have hdet_pos : 0 < (a + S i i) * (b + S j j) - S i j ^ 2 := by
    nlinarith
  have hiter_gauss : ∀ (c : ℝ), 0 ≤ c → c ^ 2 < (a + S i i) * (b + S j j) →
      (∫ p : ℝ × ℝ, Real.exp (-p.1 * p.2 * c) *
        Real.exp (-((a + S i i) * p.1 ^ 2 + (b + S j j) * p.2 ^ 2) / 2)
        ∂((volume : Measure ℝ).prod volume)) =
      2 * Real.pi * ((a + S i i) * (b + S j j) - c ^ 2) ^ (-(1 / 2 : ℝ)) := by
    intro c _ hc_det
    let α : ℝ := (a + S i i) / 2
    let γ : ℝ := ((a + S i i) * (b + S j j) - c ^ 2) / (2 * (a + S i i))
    have hα : 0 < α := half_pos ha_ii
    have hγ : 0 < γ := div_pos (by linarith) (by linarith)
    have h1d_y : ∀ z : ℝ,
        (∫ y : ℝ, Real.exp (-y * z * c) *
          Real.exp (-((a + S i i) * y ^ 2 + (b + S j j) * z ^ 2) / 2)) =
        Real.sqrt (Real.pi / α) * Real.exp (-γ * z ^ 2) := by
      intro z
      have hrew : (fun y : ℝ ↦ Real.exp (-y * z * c) *
            Real.exp (-((a + S i i) * y ^ 2 + (b + S j j) * z ^ 2) / 2)) =
          fun y : ℝ ↦ Real.exp (-γ * z ^ 2) *
            Real.exp (-α * (y + c * z / (2 * α)) ^ 2) := by
        ext y
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; dsimp only [α, γ]; field_simp [ha_ii.ne']; ring
      rw [hrew, integral_const_mul,
        integral_add_right_eq_self (fun y : ℝ ↦ Real.exp (-α * y ^ 2)) (c * z / (2 * α)),
        integral_gaussian α, mul_comm]
    have hint_prod : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-p.1 * p.2 * c) *
          Real.exp (-((a + S i i) * p.1 ^ 2 + (b + S j j) * p.2 ^ 2) / 2))
        ((volume : Measure ℝ).prod volume) := by
      let q₁ : ℝ := ((a + S i i) * (b + S j j) - c ^ 2) / (4 * (b + S j j))
      let q₂ : ℝ := (b + S j j) * ((a + S i i) * (b + S j j) - c ^ 2) /
        (2 * ((a + S i i) * (b + S j j) + c ^ 2))
      have hq₁ : 0 < q₁ := div_pos (by linarith) (by linarith)
      have hq₂ : 0 < q₂ := div_pos (mul_pos hb_jj (by linarith)) (by positivity)
      have hrem : 0 < (a + S i i) / 2 - q₁ := by
        dsimp only [q₁]
        rw [sub_pos, div_lt_div_iff₀ (by linarith) two_pos]
        nlinarith [sq_nonneg c]
      refine ((_root_.integrable_exp_neg_mul_sq hq₁).mul_prod
        (_root_.integrable_exp_neg_mul_sq hq₂)).mono' (by fun_prop) (.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (by positivity), ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsq : 0 ≤ ((a + S i i) / 2 - q₁) *
          (p.1 + c / (2 * ((a + S i i) / 2 - q₁)) * p.2) ^ 2 :=
        mul_nonneg hrem.le (sq_nonneg _)
      have h1_ne : (a + S i i) * (b + S j j) + c ^ 2 ≠ 0 := by positivity
      have hA_sub : (a + S i i) / 2 - q₁ =
          ((a + S i i) * (b + S j j) + c ^ 2) / (4 * (b + S j j)) := by
        dsimp only [q₁]; field_simp [hb_jj.ne']; ring
      have hB_sub : (b + S j j) / 2 - q₂ =
          (b + S j j) * c ^ 2 / ((a + S i i) * (b + S j j) + c ^ 2) := by
        dsimp only [q₂]; field_simp [h1_ne]; ring
      have hdiff : -q₁ * p.1 ^ 2 + -q₂ * p.2 ^ 2 -
            (-p.1 * p.2 * c + -((a + S i i) * p.1 ^ 2 + (b + S j j) * p.2 ^ 2) / 2) =
          ((a + S i i) / 2 - q₁) *
            (p.1 + c / (2 * ((a + S i i) / 2 - q₁)) * p.2) ^ 2 := by
        have hlin : -q₁ * p.1 ^ 2 + -q₂ * p.2 ^ 2 -
              (-p.1 * p.2 * c + -((a + S i i) * p.1 ^ 2 + (b + S j j) * p.2 ^ 2) / 2) =
            ((a + S i i) / 2 - q₁) * p.1 ^ 2 + c * p.1 * p.2 +
              ((b + S j j) / 2 - q₂) * p.2 ^ 2 := by ring
        rw [hlin, hA_sub, hB_sub]
        field_simp [hb_jj.ne', h1_ne]
        ring
      linarith
    rw [integral_prod_symm _ hint_prod]
    simp_rw [h1d_y]
    rw [integral_const_mul, integral_gaussian γ]
    have hsqrt_prod : Real.sqrt (Real.pi / α) * Real.sqrt (Real.pi / γ) =
        2 * Real.pi * ((a + S i i) * (b + S j j) - c ^ 2) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.sqrt_mul (by positivity)]
      have harg : Real.pi / α * (Real.pi / γ) =
          (2 * Real.pi) ^ 2 * ((a + S i i) * (b + S j j) - c ^ 2)⁻¹ := by
        dsimp only [α, γ]
        field_simp [ha_ii.ne', (show (a + S i i) * (b + S j j) - c ^ 2 ≠ 0 by linarith)]
      rw [harg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
        Real.sqrt_eq_rpow, Real.inv_rpow (by linarith), ← Real.rpow_neg (by linarith)]
    rw [hsqrt_prod]
  have h1 := hiter_gauss |S i j| (abs_nonneg _) (by rw [sq_abs]; linarith)
  have h0 := hiter_gauss 0 le_rfl
    (by simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity)
  simp only [mul_zero, Real.exp_zero, one_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero] at h0
  have hint_pos : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-p.1 * p.2 * |S i j|) *
        Real.exp (-((a + S i i) * p.1 ^ 2 + (b + S j j) * p.2 ^ 2) / 2))
      ((volume : Measure ℝ).prod volume) := by
    let q₁ : ℝ := ((a + S i i) * (b + S j j) - S i j ^ 2) / (4 * (b + S j j))
    let q₂ : ℝ := (b + S j j) * ((a + S i i) * (b + S j j) - S i j ^ 2) /
      (2 * ((a + S i i) * (b + S j j) + S i j ^ 2))
    have hq₁ : 0 < q₁ := div_pos hdet_pos (by linarith)
    have hq₂ : 0 < q₂ := div_pos (mul_pos hb_jj hdet_pos) (by positivity)
    have hrem : 0 < (a + S i i) / 2 - q₁ := by
      dsimp only [q₁]
      rw [sub_pos, div_lt_div_iff₀ (by linarith) two_pos]
      nlinarith [sq_nonneg (S i j)]
    refine ((_root_.integrable_exp_neg_mul_sq hq₁).mul_prod
      (_root_.integrable_exp_neg_mul_sq hq₂)).mono' (by fun_prop) (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ ((a + S i i) / 2 - q₁) *
        (p.1 + |S i j| / (2 * ((a + S i i) / 2 - q₁)) * p.2) ^ 2 :=
      mul_nonneg hrem.le (sq_nonneg _)
    have h1_ne : (a + S i i) * (b + S j j) + S i j ^ 2 ≠ 0 := by positivity
    have hA_sub : (a + S i i) / 2 - q₁ =
        ((a + S i i) * (b + S j j) + S i j ^ 2) / (4 * (b + S j j)) := by
      dsimp only [q₁]; field_simp [hb_jj.ne']; ring
    have hB_sub : (b + S j j) / 2 - q₂ =
        (b + S j j) * S i j ^ 2 / ((a + S i i) * (b + S j j) + S i j ^ 2) := by
      dsimp only [q₂]; field_simp [h1_ne]; ring
    have hdiff : -q₁ * p.1 ^ 2 + -q₂ * p.2 ^ 2 -
          (-p.1 * p.2 * |S i j| + -((a + S i i) * p.1 ^ 2 + (b + S j j) * p.2 ^ 2) / 2) =
        ((a + S i i) / 2 - q₁) *
          (p.1 + |S i j| / (2 * ((a + S i i) / 2 - q₁)) * p.2) ^ 2 := by
      have hlin : -q₁ * p.1 ^ 2 + -q₂ * p.2 ^ 2 -
            (-p.1 * p.2 * |S i j| + -((a + S i i) * p.1 ^ 2 + (b + S j j) * p.2 ^ 2) / 2) =
          ((a + S i i) / 2 - q₁) * p.1 ^ 2 + |S i j| * p.1 * p.2 +
            ((b + S j j) / 2 - q₂) * p.2 ^ 2 := by ring
      rw [hlin, hA_sub, hB_sub]
      field_simp [hb_jj.ne', h1_ne]
      rw [← sq_abs (S i j)]
      ring
    linarith
  have hint_zero : Integrable (fun p : ℝ × ℝ ↦
        Real.exp (-((a + S i i) * p.1 ^ 2 + (b + S j j) * p.2 ^ 2) / 2))
      ((volume : Measure ℝ).prod volume) := by
    refine ((_root_.integrable_exp_neg_mul_sq (half_pos ha_ii)).mul_prod
      (_root_.integrable_exp_neg_mul_sq (half_pos hb_jj))).congr (.of_forall fun p ↦ ?_)
    dsimp only; rw [← Real.exp_add]; congr 1; ring
  have hre_ft := congrArg Complex.re hft
  rw [Complex.ofReal_re] at hre_ft
  rw [hre_ft]
  have hcast_int : ((4 * (Real.pi : ℂ) ^ 2)⁻¹ *
        ∫ p : ℝ × ℝ, g₁ p.1 * g₂ p.2 *
          (Complex.exp (-((p.1 : ℂ) * (p.2 : ℂ) * (S i j : ℂ))) - 1) *
          Complex.exp (-(((p.1 : ℂ) ^ 2 * (S i i : ℂ) + (p.2 : ℂ) ^ 2 * (S j j : ℂ)) / 2))
        ∂((volume : Measure ℝ).prod volume)).re =
      (4 * Real.pi ^ 2)⁻¹ *
        ∫ p : ℝ × ℝ, (Real.exp (-p.1 * p.2 * S i j) - 1) *
          Real.exp (-((a + S i i) * p.1 ^ 2 + (b + S j j) * p.2 ^ 2) / 2)
        ∂((volume : Measure ℝ).prod volume) := by
    have hpt : (fun p : ℝ × ℝ ↦ g₁ p.1 * g₂ p.2 *
          (Complex.exp (-((p.1 : ℂ) * (p.2 : ℂ) * (S i j : ℂ))) - 1) *
          Complex.exp (-(((p.1 : ℂ) ^ 2 * (S i i : ℂ) + (p.2 : ℂ) ^ 2 * (S j j : ℂ)) / 2))) =
        fun p : ℝ × ℝ ↦ (((Real.exp (-p.1 * p.2 * S i j) - 1) *
          Real.exp (-((a + S i i) * p.1 ^ 2 + (b + S j j) * p.2 ^ 2) / 2) : ℝ) : ℂ) := by
      ext p
      dsimp only [g₁, g₂]
      push_cast
      calc Complex.exp (-((a : ℂ) * (p.1 : ℂ) ^ 2 / 2)) *
              Complex.exp (-((b : ℂ) * (p.2 : ℂ) ^ 2 / 2)) *
              (Complex.exp (-((p.1 : ℂ) * (p.2 : ℂ) * (S i j : ℂ))) - 1) *
              Complex.exp (-(((p.1 : ℂ) ^ 2 * (S i i : ℂ) + (p.2 : ℂ) ^ 2 * (S j j : ℂ)) / 2))
          = (Complex.exp (-((p.1 : ℂ) * (p.2 : ℂ) * (S i j : ℂ))) - 1) *
              (Complex.exp (-((a : ℂ) * (p.1 : ℂ) ^ 2 / 2)) *
                Complex.exp (-((b : ℂ) * (p.2 : ℂ) ^ 2 / 2)) *
                Complex.exp
                  (-(((p.1 : ℂ) ^ 2 * (S i i : ℂ) + (p.2 : ℂ) ^ 2 * (S j j : ℂ)) / 2))) := by
              ring
        _ = (Complex.exp (-(p.1 : ℂ) * (p.2 : ℂ) * (S i j : ℂ)) - 1) *
              Complex.exp (-(((a : ℂ) + (S i i : ℂ)) * (p.1 : ℂ) ^ 2 +
                ((b : ℂ) + (S j j : ℂ)) * (p.2 : ℂ) ^ 2) / 2) := by
              rw [← Complex.exp_add, ← Complex.exp_add]
              congr 1
              · congr 2; ring
              · congr 1; ring
    rw [hpt]
    norm_cast
  rw [Measure.volume_eq_prod ℝ ℝ, hcast_int]
  have hsign : (∫ p : ℝ × ℝ, (Real.exp (-p.1 * p.2 * S i j) - 1) *
        Real.exp (-((a + S i i) * p.1 ^ 2 + (b + S j j) * p.2 ^ 2) / 2)
      ∂((volume : Measure ℝ).prod volume)) =
    ∫ p : ℝ × ℝ, (Real.exp (-p.1 * p.2 * |S i j|) - 1) *
        Real.exp (-((a + S i i) * p.1 ^ 2 + (b + S j j) * p.2 ^ 2) / 2)
      ∂((volume : Measure ℝ).prod volume) := by
    rcases le_or_gt 0 (S i j) with hnonneg | hneg
    · rw [abs_of_nonneg hnonneg]
    · rw [abs_of_neg hneg]
      let eNeg : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
        (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ)
      have hmp : MeasurePreserving eNeg
          ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) :=
        (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)
      rw [← hmp.integral_comp']
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      change (Real.exp (-(-p.1) * p.2 * S i j) - 1) *
          Real.exp (-((a + S i i) * (-p.1) ^ 2 + (b + S j j) * p.2 ^ 2) / 2) =
        (Real.exp (-p.1 * p.2 * -S i j) - 1) *
          Real.exp (-((a + S i i) * p.1 ^ 2 + (b + S j j) * p.2 ^ 2) / 2)
      have harg1 : -(-p.1) * p.2 * S i j = -p.1 * p.2 * -S i j := by ring
      have harg2 : -((a + S i i) * (-p.1) ^ 2 + (b + S j j) * p.2 ^ 2) / 2 =
          -((a + S i i) * p.1 ^ 2 + (b + S j j) * p.2 ^ 2) / 2 := by ring
      rw [harg1, harg2]
  rw [hsign]
  have hsub_fn : (fun p : ℝ × ℝ ↦ (Real.exp (-p.1 * p.2 * |S i j|) - 1) *
        Real.exp (-((a + S i i) * p.1 ^ 2 + (b + S j j) * p.2 ^ 2) / 2)) =
      fun p : ℝ × ℝ ↦
        Real.exp (-p.1 * p.2 * |S i j|) *
          Real.exp (-((a + S i i) * p.1 ^ 2 + (b + S j j) * p.2 ^ 2) / 2) -
        Real.exp (-((a + S i i) * p.1 ^ 2 + (b + S j j) * p.2 ^ 2) / 2) := by
    ext p; ring
  rw [hsub_fn, integral_sub hint_pos hint_zero, h1, h0, sq_abs]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi_ne]
  ring

/-! ### 2. Parseval / Fubini Bridge for `L¹ ∩ ℱ⁻¹(L∞)` Functions at Unit Variance -/

/-- Parseval identity against a shifted Gaussian density for `f ∈ L¹(ℝ)` whose Fourier transform
agrees a.e. with `(2π)⁻¹ g`. -/
theorem integral_mul_gaussian_pdf_eq_fourier {f : ℝ → ℝ} (hf_int : Integrable f volume)
    {g : ℝ → ℂ}
    (hfg : ∀ᵐ y ∂volume,
      angularFourierScaled (fun x : ℝ ↦ (f x : ℂ)) y = (2 * Real.pi : ℂ)⁻¹ * g y)
    {v : ℝ} (hv : 0 < v) (t : ℝ) :
    ((∫ x : ℝ, f x * (1 / Real.sqrt (2 * Real.pi * v) *
        Real.exp (-((x - t) ^ 2 / (2 * v)))) : ℝ) : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ y : ℝ, g y * Complex.exp (-((v : ℂ) * (y : ℂ) ^ 2 / 2)) *
          Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) := by
  let h₁ : ℝ → ℂ := fun x ↦ (f x : ℂ)
  let h₂ : ℝ → ℂ := fun y ↦
    Complex.exp (-((v : ℂ) * (y : ℂ) ^ 2 / 2)) * Complex.exp (Complex.I * (t : ℂ) * (y : ℂ))
  have hh₁_int : Integrable h₁ volume := hf_int.ofReal
  have hh₂_int : Integrable h₂ volume := by
    refine ((_root_.integrable_exp_neg_mul_sq (half_pos hv)).const_mul 1).mono'
      (by fun_prop) (.of_forall fun y ↦ ?_)
    have hexp : ‖Complex.exp (Complex.I * (t : ℂ) * (y : ℂ))‖ = 1 := by
      rw [show Complex.I * (t : ℂ) * (y : ℂ) = (((t * y : ℝ) : ℂ) * Complex.I) by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hexp, mul_one, Complex.norm_exp]
    have hre : (-((v : ℂ) * (y : ℂ) ^ 2 / 2)).re = -(v / 2 * y ^ 2) := by
      have hc : -((v : ℂ) * (y : ℂ) ^ 2 / 2) = (((-(v / 2 * y ^ 2) : ℝ) : ℂ)) := by
        push_cast; ring
      rw [hc, Complex.ofReal_re]
    rw [hre, one_mul]; ring_nf; exact le_rfl
  have hfub : (∫ x : ℝ, h₁ x * angularFourierScaled h₂ x) =
      ∫ y : ℝ, h₂ y * angularFourierScaled h₁ y := by
    let K : ℝ × ℝ → ℂ := fun p ↦
      (2 * (Real.pi : ℂ))⁻¹ * (h₁ p.1 * h₂ p.2 *
        Complex.exp (-Complex.I * (p.1 : ℂ) * (p.2 : ℂ)))
    have hK_int : Integrable K ((volume : Measure ℝ).prod volume) := by
      have hK_meas : AEStronglyMeasurable K ((volume : Measure ℝ).prod volume) := by
        dsimp only [K]
        exact (((hh₁_int.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).mul
          (hh₂_int.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd)).mul (by fun_prop)).const_mul _
      refine ((hh₁_int.norm.mul_prod hh₂_int.norm).const_mul ((2 * Real.pi)⁻¹)).mono'
        hK_meas (.of_forall fun p ↦ ?_)
      have hexp : ‖Complex.exp (-Complex.I * (p.1 : ℂ) * (p.2 : ℂ))‖ = 1 := by
        rw [show -Complex.I * (p.1 : ℂ) * (p.2 : ℂ) = ((-(p.1 * p.2) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      simp only [K, norm_mul, norm_inv, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, hexp, mul_one]
      rfl
    have hL : (∫ x : ℝ, h₁ x * angularFourierScaled h₂ x) =
        ∫ p : ℝ × ℝ, K p ∂((volume : Measure ℝ).prod volume) := by
      rw [integral_prod K hK_int]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only [K]
      rw [angularFourierScaled_apply, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      ring
    have hR : (∫ y : ℝ, h₂ y * angularFourierScaled h₁ y) =
        ∫ p : ℝ × ℝ, K p ∂((volume : Measure ℝ).prod volume) := by
      rw [integral_prod_symm K hK_int]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only [K]
      rw [angularFourierScaled_apply, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      have hexp : Complex.exp (-Complex.I * (y : ℂ) * (x : ℂ)) =
          Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) := by congr 1; ring
      rw [hexp]; ring
    rw [hL, hR]
  have hft_h2 : ∀ x : ℝ, angularFourierScaled h₂ x =
      ((1 / Real.sqrt (2 * Real.pi * v) * Real.exp (-((x - t) ^ 2 / (2 * v))) : ℝ) : ℂ) := by
    intro x
    have hshift : angularFourierScaled h₂ x =
        angularFourierScaled (fun y : ℝ ↦ Complex.exp (-((v : ℂ) * (y : ℂ) ^ 2 / 2)))
          (x - t) := by
      rw [angularFourierScaled_apply, angularFourierScaled_apply, mul_eq_mul_left_iff]
      left
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only [h₂]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hshift, angularFourierScaled_gaussian_eq hv (x - t)]
  have hL_eq : (∫ x : ℝ, h₁ x * angularFourierScaled h₂ x) =
      ((∫ x : ℝ, f x * (1 / Real.sqrt (2 * Real.pi * v) *
        Real.exp (-((x - t) ^ 2 / (2 * v)))) : ℝ) : ℂ) := by
    have hpt : (fun x : ℝ ↦ h₁ x * angularFourierScaled h₂ x) =
        fun x : ℝ ↦ (((f x * (1 / Real.sqrt (2 * Real.pi * v) *
          Real.exp (-((x - t) ^ 2 / (2 * v)))) : ℝ) : ℂ)) := by
      ext x; rw [hft_h2 x]; dsimp only [h₁]; push_cast; rfl
    have hint_r : Integrable (fun x : ℝ ↦ f x * (1 / Real.sqrt (2 * Real.pi * v) *
        Real.exp (-((x - t) ^ 2 / (2 * v))))) volume := by
      refine (hf_int.norm.const_mul (1 / Real.sqrt (2 * Real.pi * v))).mono'
        (hf_int.aestronglyMeasurable.mul (by fun_prop)) (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (by positivity : 0 < 1 / Real.sqrt (2 * Real.pi * v)),
        abs_of_pos (Real.exp_pos _)]
      calc |f x| * (1 / Real.sqrt (2 * Real.pi * v) * Real.exp (-((x - t) ^ 2 / (2 * v))))
          ≤ |f x| * (1 / Real.sqrt (2 * Real.pi * v) * 1) := by
            gcongr; rw [Real.exp_le_one_iff]
            exact neg_nonpos.mpr (div_nonneg (sq_nonneg (x - t)) (by positivity))
        _ = 1 / Real.sqrt (2 * Real.pi * v) * ‖f x‖ := by rw [Real.norm_eq_abs]; ring
    change _ = Complex.ofRealCLM (∫ x : ℝ, _)
    rw [← Complex.ofRealCLM.integral_comp_comm hint_r]
    simp only [Complex.ofRealCLM_apply]
    exact integral_congr_ae (.of_forall fun x ↦ congrFun hpt x)
  have hR_eq : (∫ y : ℝ, h₂ y * angularFourierScaled h₁ y) =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ y : ℝ, g y * Complex.exp (-((v : ℂ) * (y : ℂ) ^ 2 / 2)) *
          Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) := by
    have hae : ∀ᵐ y ∂volume, h₂ y * angularFourierScaled h₁ y =
        (2 * Real.pi : ℂ)⁻¹ *
          (g y * Complex.exp (-((v : ℂ) * (y : ℂ) ^ 2 / 2)) *
            Complex.exp (Complex.I * (t : ℂ) * (y : ℂ))) := by
      filter_upwards [hfg] with y hy
      dsimp only [h₁, h₂]
      rw [hy]
      ring
    rw [integral_congr_ae hae, integral_const_mul]
  rw [← hL_eq, hfub, hR_eq]

/-- Fourier covariance representation `(\ref{tau.fint})` at unit variances (`σ_{ii} = σ_{jj} = 1`,
`|σ_{ij}| < 1`) for `f ∈ L¹(ℝ)` whose Fourier transform agrees a.e. with `(2π)⁻¹ g` for a
bounded measurable `g`. -/
theorem transformedCovPair_eq_fourier_of_bdd_ae {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {i j : ι}
    (hii : S i i = 1) (hjj : S j j = 1) (hij : |S i j| < 1)
    {f : ℝ → ℝ} (hf_int : Integrable f volume) (hgauss : HasGaussianIntegrability f)
    {g : ℝ → ℂ} (hg_meas : AEStronglyMeasurable g volume) {M : ℝ} (hM : 0 ≤ M)
    (hg_bd : ∀ y : ℝ, ‖g y‖ ≤ M)
    (hfg : ∀ᵐ y ∂volume,
      angularFourierScaled (fun x : ℝ ↦ (f x : ℂ)) y = (2 * Real.pi : ℂ)⁻¹ * g y) :
    ((transformedCovPair S i j f f : ℝ) : ℂ) =
      (4 * (Real.pi : ℂ) ^ 2)⁻¹ *
        ∫ p : ℝ × ℝ, g p.1 * g p.2 *
          (Complex.exp (-((p.1 : ℂ) * (p.2 : ℂ) * (S i j : ℂ))) - 1) *
          Complex.exp (-(((p.1 : ℂ) ^ 2 * (S i i : ℂ) + (p.2 : ℂ) ^ 2 * (S j j : ℂ)) / 2))
        ∂((volume : Measure ℝ).prod volume) := by
  let ρ : ℝ := S i j
  let d : ℝ := 1 - ρ ^ 2
  have hd : 0 < d := by
    dsimp only [d, ρ]
    rw [← sq_abs]
    nlinarith [abs_nonneg (S i j)]
  have hdet : 0 < S i i * S j j - S i j ^ 2 := by simpa [hii, hjj, ρ, d] using hd
  rw [transformedCovPair_eq_integral hS hdet hgauss hgauss, Complex.ofReal_sub]
  -- Evaluate `transformedMean 1 f` via `integral_mul_gaussian_pdf_eq_fourier` at `v = 1, t = 0`
  have hmean_c : ((transformedMean (S i i) f : ℝ) : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ y : ℝ, g y * Complex.exp (-((y : ℂ) ^ 2 / 2)) := by
    rw [hii, transformedMean_eq_integral_gaussian zero_lt_one]
    have h1 := integral_mul_gaussian_pdf_eq_fourier hf_int hfg zero_lt_one 0
    have h1_rew : (∫ x : ℝ, f x * (1 / Real.sqrt (2 * Real.pi * 1) *
          Real.exp (-((x - 0) ^ 2 / (2 * 1))))) =
        (Real.sqrt (2 * Real.pi * 1))⁻¹ * ∫ x : ℝ, f x * Real.exp (-x ^ 2 / (2 * 1)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp [neg_div]; ring
    rw [h1_rew] at h1
    simpa using h1
  have hmean_j_c : ((transformedMean (S j j) f : ℝ) : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ z : ℝ, g z * Complex.exp (-((z : ℂ) ^ 2 / 2)) := by
    rw [hjj, ← hii]; exact hmean_c
  have h1d_g_int : Integrable (fun y : ℝ ↦ g y * Complex.exp (-((y : ℂ) ^ 2 / 2))) volume := by
    refine ((_root_.integrable_exp_neg_mul_sq (half_pos zero_lt_one)).const_mul M).mono'
      (hg_meas.mul (by fun_prop)) (.of_forall fun y ↦ ?_)
    rw [norm_mul, Complex.norm_exp]
    have hre : (-((y : ℂ) ^ 2 / 2)).re = -(1 / 2 * y ^ 2) := by norm_cast; simp; ring
    rw [hre]
    calc ‖g y‖ * Real.exp (-(1 / 2 * y ^ 2)) ≤ M * Real.exp (-(1 / 2 * y ^ 2)) := by
          gcongr; exact hg_bd y
      _ = M * Real.exp (-(1 / 2) * y ^ 2) := by ring_nf
  have hmean_prod_c : ((transformedMean (S i i) f : ℝ) : ℂ) *
        ((transformedMean (S j j) f : ℝ) : ℂ) =
      (4 * (Real.pi : ℂ) ^ 2)⁻¹ *
        ∫ p : ℝ × ℝ, g p.1 * g p.2 * 1 *
          Complex.exp (-(((p.1 : ℂ) ^ 2 * (S i i : ℂ) + (p.2 : ℂ) ^ 2 * (S j j : ℂ)) / 2))
        ∂((volume : Measure ℝ).prod volume) := by
    rw [hmean_c, hmean_j_c, ← mul_assoc, mul_comm _ ((2 * (Real.pi : ℂ))⁻¹),
      ← mul_assoc, ← mul_inv,
      show (2 * (Real.pi : ℂ)) * (2 * (Real.pi : ℂ)) = 4 * (Real.pi : ℂ) ^ 2 by ring,
      mul_assoc, ← integral_prod_mul]
    congr 1
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only
    rw [hii, hjj]
    push_cast
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    ring_nf
  -- Evaluate the 2D Gaussian integral via `integral_mul_gaussian_pdf_eq_fourier` and Fubini
  have h2d_c : (((Real.sqrt (S i i * S j j - S i j ^ 2) * (2 * Real.pi))⁻¹ *
        ∫ p : ℝ × ℝ, f p.1 * f p.2 *
          Real.exp (-(S j j * p.1 ^ 2) / (2 * (S i i * S j j - S i j ^ 2))) *
          Real.exp (S i j * p.1 * p.2 / (S i i * S j j - S i j ^ 2)) *
          Real.exp (-(S i i * p.2 ^ 2) / (2 * (S i i * S j j - S i j ^ 2))) : ℝ) : ℂ) =
      (4 * (Real.pi : ℂ) ^ 2)⁻¹ *
        ∫ p : ℝ × ℝ, g p.1 * g p.2 *
          Complex.exp (-((p.1 : ℂ) * (p.2 : ℂ) * (S i j : ℂ))) *
          Complex.exp (-(((p.1 : ℂ) ^ 2 * (S i i : ℂ) + (p.2 : ℂ) ^ 2 * (S j j : ℂ)) / 2))
        ∂((volume : Measure ℝ).prod volume) := by
    have h2d_int_r : Integrable (fun p : ℝ × ℝ ↦ f p.1 * f p.2 *
          Real.exp (-(S j j * p.1 ^ 2) / (2 * (S i i * S j j - S i j ^ 2))) *
          Real.exp (S i j * p.1 * p.2 / (S i i * S j j - S i j ^ 2)) *
          Real.exp (-(S i i * p.2 ^ 2) / (2 * (S i i * S j j - S i j ^ 2))))
        ((volume : Measure ℝ).prod volume) := by
      refine ((hf_int.norm.mul_prod hf_int.norm).const_mul 1).mono'
        (((((hf_int.aestronglyMeasurable.comp_fst).mul
          (hf_int.aestronglyMeasurable.comp_snd)).mul (by fun_prop)).mul (by fun_prop)).mul
          (by fun_prop))
        (.of_forall fun p ↦ ?_)
      have hexp3 : Real.exp (-(S j j * p.1 ^ 2) / (2 * (S i i * S j j - S i j ^ 2))) *
            Real.exp (S i j * p.1 * p.2 / (S i i * S j j - S i j ^ 2)) *
            Real.exp (-(S i i * p.2 ^ 2) / (2 * (S i i * S j j - S i j ^ 2))) =
          Real.exp (-((S j j * p.1 ^ 2 - 2 * S i j * p.1 * p.2 + S i i * p.2 ^ 2) /
            (2 * (S i i * S j j - S i j ^ 2)))) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        field_simp [hdet.ne']
        ring
      have hmul3 : f p.1 * f p.2 *
            Real.exp (-(S j j * p.1 ^ 2) / (2 * (S i i * S j j - S i j ^ 2))) *
            Real.exp (S i j * p.1 * p.2 / (S i i * S j j - S i j ^ 2)) *
            Real.exp (-(S i i * p.2 ^ 2) / (2 * (S i i * S j j - S i j ^ 2))) =
          f p.1 * f p.2 * Real.exp (-((S j j * p.1 ^ 2 - 2 * S i j * p.1 * p.2 + S i i * p.2 ^ 2) /
            (2 * (S i i * S j j - S i j ^ 2)))) := by
        rw [mul_assoc (f p.1 * f p.2), mul_assoc (f p.1 * f p.2), hexp3]
      rw [hmul3, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), one_mul]
      have hquad : 0 ≤ (S j j * p.1 ^ 2 - 2 * S i j * p.1 * p.2 + S i i * p.2 ^ 2) /
          (2 * (S i i * S j j - S i j ^ 2)) := by
        refine div_nonneg ?_ (by linarith)
        rw [hii, hjj]
        nlinarith [sq_nonneg (p.1 - ρ * p.2), sq_nonneg p.2, show (1 - ρ ^ 2) = d from rfl]
      have hexp_le : Real.exp (-((S j j * p.1 ^ 2 - 2 * S i j * p.1 * p.2 + S i i * p.2 ^ 2) /
          (2 * (S i i * S j j - S i j ^ 2)))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        linarith
      calc |f p.1| * |f p.2| * Real.exp _ ≤ |f p.1| * |f p.2| * 1 := by gcongr
        _ = ‖f p.1‖ * ‖f p.2‖ := by simp [Real.norm_eq_abs]
    have hiter_r : ((Real.sqrt (S i i * S j j - S i j ^ 2) * (2 * Real.pi))⁻¹ *
          ∫ p : ℝ × ℝ, f p.1 * f p.2 *
            Real.exp (-(S j j * p.1 ^ 2) / (2 * (S i i * S j j - S i j ^ 2))) *
            Real.exp (S i j * p.1 * p.2 / (S i i * S j j - S i j ^ 2)) *
            Real.exp (-(S i i * p.2 ^ 2) / (2 * (S i i * S j j - S i j ^ 2)))) =
        ∫ x₁ : ℝ, (f x₁ * (1 / Real.sqrt (2 * Real.pi) * Real.exp (-(x₁ ^ 2 / 2)))) *
          ∫ x₂ : ℝ, f x₂ * (1 / Real.sqrt (2 * Real.pi * d) *
            Real.exp (-((x₂ - ρ * x₁) ^ 2 / (2 * d)))) := by
      rw [Measure.volume_eq_prod ℝ ℝ, integral_prod _ h2d_int_r, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x₁ ↦ ?_)
      dsimp only
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x₂ ↦ ?_)
      dsimp only
      have hdet_eq : S i i * S j j - S i j ^ 2 = d := by rw [hii, hjj]; dsimp only [d, ρ]; ring
      rw [hdet_eq, hii, hjj]
      have hsqrt_mul : Real.sqrt (2 * Real.pi * d) = Real.sqrt (2 * Real.pi) * Real.sqrt d :=
        Real.sqrt_mul (by positivity) d
      have hexp_eq : Real.exp (-(1 * x₁ ^ 2) / (2 * d)) *
            Real.exp (ρ * x₁ * x₂ / d) *
            Real.exp (-(1 * x₂ ^ 2) / (2 * d)) =
          Real.exp (-(x₁ ^ 2 / 2)) * Real.exp (-((x₂ - ρ * x₁) ^ 2 / (2 * d))) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        field_simp [hd.ne']
        dsimp only [d]
        ring
      have h2pi_sq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
      rw [mul_assoc (f x₁ * f x₂), mul_assoc (f x₁ * f x₂), hexp_eq, hsqrt_mul]
      calc (Real.sqrt d * (2 * Real.pi))⁻¹ *
              (f x₁ * f x₂ *
                (Real.exp (-(x₁ ^ 2 / 2)) * Real.exp (-((x₂ - ρ * x₁) ^ 2 / (2 * d)))))
          = (Real.sqrt d * Real.sqrt (2 * Real.pi) ^ 2)⁻¹ *
              (f x₁ * f x₂ *
                (Real.exp (-(x₁ ^ 2 / 2)) * Real.exp (-((x₂ - ρ * x₁) ^ 2 / (2 * d))))) := by
            rw [h2pi_sq]
        _ = f x₁ * (1 / Real.sqrt (2 * Real.pi) * Real.exp (-(x₁ ^ 2 / 2))) *
              (f x₂ * (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt d) *
                Real.exp (-((x₂ - ρ * x₁) ^ 2 / (2 * d))))) := by
            ring
    rw [hiter_r]
    -- Cast outer `x₁` integral to `ℂ` and apply `integral_mul_gaussian_pdf_eq_fourier` inside
    have houter_int_r : Integrable (fun x₁ : ℝ ↦
        (f x₁ * (1 / Real.sqrt (2 * Real.pi) * Real.exp (-(x₁ ^ 2 / 2)))) *
          ∫ x₂ : ℝ, f x₂ * (1 / Real.sqrt (2 * Real.pi * d) *
            Real.exp (-((x₂ - ρ * x₁) ^ 2 / (2 * d))))) volume := by
      have hint_left := h2d_int_r.integral_prod_left
      refine (hint_left.const_mul ((Real.sqrt (S i i * S j j - S i j ^ 2) * (2 * Real.pi))⁻¹)).congr
        (.of_forall fun x₁ ↦ ?_)
      dsimp only
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x₂ ↦ ?_)
      dsimp only
      have hdet_eq : S i i * S j j - S i j ^ 2 = d := by rw [hii, hjj]; dsimp only [d, ρ]; ring
      rw [hdet_eq, hii, hjj]
      have hsqrt_mul : Real.sqrt (2 * Real.pi * d) = Real.sqrt (2 * Real.pi) * Real.sqrt d :=
        Real.sqrt_mul (by positivity) d
      have hexp_eq : Real.exp (-(1 * x₁ ^ 2) / (2 * d)) *
            Real.exp (ρ * x₁ * x₂ / d) *
            Real.exp (-(1 * x₂ ^ 2) / (2 * d)) =
          Real.exp (-(x₁ ^ 2 / 2)) * Real.exp (-((x₂ - ρ * x₁) ^ 2 / (2 * d))) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        field_simp [hd.ne']
        dsimp only [d]
        ring
      have h2pi_sq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
      rw [mul_assoc (f x₁ * f x₂), mul_assoc (f x₁ * f x₂), hexp_eq, hsqrt_mul]
      calc (Real.sqrt d * (2 * Real.pi))⁻¹ *
              (f x₁ * f x₂ *
                (Real.exp (-(x₁ ^ 2 / 2)) * Real.exp (-((x₂ - ρ * x₁) ^ 2 / (2 * d)))))
          = (Real.sqrt d * Real.sqrt (2 * Real.pi) ^ 2)⁻¹ *
              (f x₁ * f x₂ *
                (Real.exp (-(x₁ ^ 2 / 2)) * Real.exp (-((x₂ - ρ * x₁) ^ 2 / (2 * d))))) := by
            rw [h2pi_sq]
        _ = f x₁ * (1 / Real.sqrt (2 * Real.pi) * Real.exp (-(x₁ ^ 2 / 2))) *
              (f x₂ * (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt d) *
                Real.exp (-((x₂ - ρ * x₁) ^ 2 / (2 * d))))) := by
            ring
    have hcast_outer : ((∫ x₁ : ℝ, (f x₁ * (1 / Real.sqrt (2 * Real.pi) *
          Real.exp (-(x₁ ^ 2 / 2)))) *
        ∫ x₂ : ℝ, f x₂ * (1 / Real.sqrt (2 * Real.pi * d) *
          Real.exp (-((x₂ - ρ * x₁) ^ 2 / (2 * d)))) : ℝ) : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ x₁ : ℝ, ((f x₁ : ℂ) *
            ((1 / Real.sqrt (2 * Real.pi) * Real.exp (-(x₁ ^ 2 / 2)) : ℝ) : ℂ)) *
          ∫ z : ℝ, g z * Complex.exp (-((d : ℂ) * (z : ℂ) ^ 2 / 2)) *
            Complex.exp (Complex.I * ((ρ * x₁ : ℝ) : ℂ) * (z : ℂ)) := by
      have hpt : (fun x₁ : ℝ ↦ (((f x₁ * (1 / Real.sqrt (2 * Real.pi) *
            Real.exp (-(x₁ ^ 2 / 2)))) *
          ∫ x₂ : ℝ, f x₂ * (1 / Real.sqrt (2 * Real.pi * d) *
            Real.exp (-((x₂ - ρ * x₁) ^ 2 / (2 * d)))) : ℝ) : ℂ)) =
          fun x₁ : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ *
            (((f x₁ : ℂ) *
              ((1 / Real.sqrt (2 * Real.pi) * Real.exp (-(x₁ ^ 2 / 2)) : ℝ) : ℂ)) *
            ∫ z : ℝ, g z * Complex.exp (-((d : ℂ) * (z : ℂ) ^ 2 / 2)) *
              Complex.exp (Complex.I * ((ρ * x₁ : ℝ) : ℂ) * (z : ℂ))) := by
        ext x₁
        rw [Complex.ofReal_mul,
          integral_mul_gaussian_pdf_eq_fourier hf_int hfg hd (ρ * x₁),
          Complex.ofReal_mul]
        ring
      change Complex.ofRealCLM (∫ x₁ : ℝ, _) = _
      rw [← Complex.ofRealCLM.integral_comp_comm houter_int_r]
      simp only [Complex.ofRealCLM_apply]
      rw [hpt, integral_const_mul]
    rw [hcast_outer]
    -- Swap `x₁` and `z` integrals via Fubini
    let K₂ : ℝ × ℝ → ℂ := fun q ↦
      ((f q.1 : ℂ) * ((1 / Real.sqrt (2 * Real.pi) * Real.exp (-(q.1 ^ 2 / 2)) : ℝ) : ℂ)) *
        (g q.2 * Complex.exp (-((d : ℂ) * (q.2 : ℂ) ^ 2 / 2)) *
          Complex.exp (Complex.I * ((ρ * q.1 : ℝ) : ℂ) * (q.2 : ℂ)))
    have hK₂_int : Integrable K₂ ((volume : Measure ℝ).prod volume) := by
      refine (((hf_int.norm.const_mul (1 / Real.sqrt (2 * Real.pi))).mul_prod
          ((_root_.integrable_exp_neg_mul_sq (half_pos hd)).const_mul M))).mono'
        (((hf_int.ofReal.aestronglyMeasurable.comp_fst.mul (by fun_prop)).mul
          ((hg_meas.comp_snd.mul (by fun_prop)).mul (by fun_prop))))
        (.of_forall fun q ↦ ?_)
      have hexp : ‖Complex.exp (Complex.I * ((ρ * q.1 : ℝ) : ℂ) * (q.2 : ℂ))‖ = 1 := by
        rw [show Complex.I * ((ρ * q.1 : ℝ) : ℂ) * (q.2 : ℂ) =
          (((ρ * q.1 * q.2 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      simp only [K₂, norm_mul, Complex.norm_real, Real.norm_eq_abs, hexp, mul_one]
      have h1 : |f q.1| * (|1 / Real.sqrt (2 * Real.pi)| * |Real.exp (-(q.1 ^ 2 / 2))|) ≤
          1 / Real.sqrt (2 * Real.pi) * |f q.1| := by
        rw [abs_of_pos (by positivity : 0 < 1 / Real.sqrt (2 * Real.pi)),
          abs_of_pos (Real.exp_pos _)]
        calc |f q.1| * (1 / Real.sqrt (2 * Real.pi) * Real.exp (-(q.1 ^ 2 / 2)))
            ≤ |f q.1| * (1 / Real.sqrt (2 * Real.pi) * 1) := by
              gcongr; rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg q.1]
          _ = 1 / Real.sqrt (2 * Real.pi) * |f q.1| := by ring
      have h2 : ‖g q.2‖ * ‖Complex.exp (-((d : ℂ) * (q.2 : ℂ) ^ 2 / 2))‖ ≤
          M * Real.exp (-(d / 2) * q.2 ^ 2) := by
        rw [Complex.norm_exp]
        have hre : (-((d : ℂ) * (q.2 : ℂ) ^ 2 / 2)).re = -(d / 2 * q.2 ^ 2) := by
          norm_cast; simp; ring
        rw [hre]
        calc ‖g q.2‖ * Real.exp (-(d / 2 * q.2 ^ 2))
            ≤ M * Real.exp (-(d / 2 * q.2 ^ 2)) := by gcongr; exact hg_bd q.2
          _ = M * Real.exp (-(d / 2) * q.2 ^ 2) := by ring_nf
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hswap : (∫ x₁ : ℝ, ((f x₁ : ℂ) *
            ((1 / Real.sqrt (2 * Real.pi) * Real.exp (-(x₁ ^ 2 / 2)) : ℝ) : ℂ)) *
          ∫ z : ℝ, g z * Complex.exp (-((d : ℂ) * (z : ℂ) ^ 2 / 2)) *
            Complex.exp (Complex.I * ((ρ * x₁ : ℝ) : ℂ) * (z : ℂ))) =
        ∫ z : ℝ, (g z * Complex.exp (-((d : ℂ) * (z : ℂ) ^ 2 / 2))) *
          ∫ x₁ : ℝ, ((f x₁ : ℂ) * Complex.exp (Complex.I * ((ρ * z : ℝ) : ℂ) * (x₁ : ℂ))) *
            ((1 / Real.sqrt (2 * Real.pi) * Real.exp (-(x₁ ^ 2 / 2)) : ℝ) : ℂ) := by
      have hL : (∫ x₁ : ℝ, ((f x₁ : ℂ) *
              ((1 / Real.sqrt (2 * Real.pi) * Real.exp (-(x₁ ^ 2 / 2)) : ℝ) : ℂ)) *
            ∫ z : ℝ, g z * Complex.exp (-((d : ℂ) * (z : ℂ) ^ 2 / 2)) *
              Complex.exp (Complex.I * ((ρ * x₁ : ℝ) : ℂ) * (z : ℂ))) =
          ∫ q : ℝ × ℝ, K₂ q ∂((volume : Measure ℝ).prod volume) := by
        rw [integral_prod K₂ hK₂_int]
        refine integral_congr_ae (.of_forall fun x₁ ↦ ?_)
        dsimp only [K₂]; rw [integral_const_mul]
      have hR : (∫ z : ℝ, (g z * Complex.exp (-((d : ℂ) * (z : ℂ) ^ 2 / 2))) *
            ∫ x₁ : ℝ, ((f x₁ : ℂ) * Complex.exp (Complex.I * ((ρ * z : ℝ) : ℂ) * (x₁ : ℂ))) *
              ((1 / Real.sqrt (2 * Real.pi) * Real.exp (-(x₁ ^ 2 / 2)) : ℝ) : ℂ)) =
          ∫ q : ℝ × ℝ, K₂ q ∂((volume : Measure ℝ).prod volume) := by
        rw [integral_prod_symm K₂ hK₂_int]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        dsimp only [K₂]; rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x₁ ↦ ?_)
        dsimp only
        have hexp : Complex.exp (Complex.I * ((ρ * z : ℝ) : ℂ) * (x₁ : ℂ)) =
            Complex.exp (Complex.I * ((ρ * x₁ : ℝ) : ℂ) * (z : ℂ)) := by
          congr 1; push_cast; ring
        rw [hexp]; ring
      rw [hL, hR]
    rw [hswap]
    -- Apply Fubini for each `z` to `h̃₁(x₁) = f(x₁) exp(i ρ z x₁)` and `h₀(y') = exp(-y'^2 / 2)`
    have hinner_z : ∀ z : ℝ,
        (∫ x₁ : ℝ, ((f x₁ : ℂ) * Complex.exp (Complex.I * ((ρ * z : ℝ) : ℂ) * (x₁ : ℂ))) *
          ((1 / Real.sqrt (2 * Real.pi) * Real.exp (-(x₁ ^ 2 / 2)) : ℝ) : ℂ)) =
        (2 * Real.pi : ℂ)⁻¹ *
          ∫ y : ℝ, g y * Complex.exp (-((y : ℂ) + (ρ : ℂ) * (z : ℂ)) ^ 2 / 2) := by
      intro z
      let htilde1 : ℝ → ℂ := fun x₁ ↦
        (f x₁ : ℂ) * Complex.exp (Complex.I * ((ρ * z : ℝ) : ℂ) * (x₁ : ℂ))
      let h₀ : ℝ → ℂ := fun y' ↦ Complex.exp (-((y' : ℂ) ^ 2 / 2))
      have hhtilde1_int : Integrable htilde1 volume := by
        refine hf_int.norm.mono' (hf_int.ofReal.aestronglyMeasurable.mul (by fun_prop))
          (.of_forall fun x₁ ↦ ?_)
        have hexp : ‖Complex.exp (Complex.I * ((ρ * z : ℝ) : ℂ) * (x₁ : ℂ))‖ = 1 := by
          rw [show Complex.I * ((ρ * z : ℝ) : ℂ) * (x₁ : ℂ) =
            (((ρ * z * x₁ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, hexp, mul_one, Complex.norm_real]
      have hh₀_int : Integrable h₀ volume := by
        refine ((_root_.integrable_exp_neg_mul_sq (half_pos zero_lt_one)).const_mul 1).mono'
          (by fun_prop) (.of_forall fun y' ↦ ?_)
        rw [Complex.norm_exp]
        have hre : (-((y' : ℂ) ^ 2 / 2)).re = -(1 / 2 * y' ^ 2) := by norm_cast; simp; ring
        rw [hre, one_mul]; ring_nf; exact le_rfl
      have hfub_z : (∫ x₁ : ℝ, htilde1 x₁ * angularFourierScaled h₀ x₁) =
          ∫ y' : ℝ, h₀ y' * angularFourierScaled htilde1 y' := by
        let K₃ : ℝ × ℝ → ℂ := fun p ↦
          (2 * (Real.pi : ℂ))⁻¹ * (htilde1 p.1 * h₀ p.2 *
            Complex.exp (-Complex.I * (p.1 : ℂ) * (p.2 : ℂ)))
        have hK₃_meas : AEStronglyMeasurable K₃ ((volume : Measure ℝ).prod volume) := by
          dsimp only [K₃]
          exact (((hhtilde1_int.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst).mul
            (hh₀_int.aestronglyMeasurable.comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_snd)).mul (by fun_prop)).const_mul _
        have hK₃_int : Integrable K₃ ((volume : Measure ℝ).prod volume) := by
          refine ((hhtilde1_int.norm.mul_prod hh₀_int.norm).const_mul ((2 * Real.pi)⁻¹)).mono'
            hK₃_meas (.of_forall fun p ↦ ?_)
          have hexp : ‖Complex.exp (-Complex.I * (p.1 : ℂ) * (p.2 : ℂ))‖ = 1 := by
            rw [show -Complex.I * (p.1 : ℂ) * (p.2 : ℂ) = ((-(p.1 * p.2) : ℝ) : ℂ) * Complex.I by
              push_cast; ring, Complex.norm_exp_ofReal_mul_I]
          simp only [K₃, norm_mul, norm_inv, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le, hexp, mul_one]
          rfl
        have hL : (∫ x₁ : ℝ, htilde1 x₁ * angularFourierScaled h₀ x₁) =
            ∫ p : ℝ × ℝ, K₃ p ∂((volume : Measure ℝ).prod volume) := by
          rw [integral_prod K₃ hK₃_int]
          refine integral_congr_ae (.of_forall fun x₁ ↦ ?_)
          dsimp only [K₃]
          rw [angularFourierScaled_apply, ← integral_const_mul, ← integral_const_mul]
          refine integral_congr_ae (.of_forall fun y' ↦ ?_)
          ring
        have hR : (∫ y' : ℝ, h₀ y' * angularFourierScaled htilde1 y') =
            ∫ p : ℝ × ℝ, K₃ p ∂((volume : Measure ℝ).prod volume) := by
          rw [integral_prod_symm K₃ hK₃_int]
          refine integral_congr_ae (.of_forall fun y' ↦ ?_)
          dsimp only [K₃]
          rw [angularFourierScaled_apply, ← integral_const_mul, ← integral_const_mul]
          refine integral_congr_ae (.of_forall fun x₁ ↦ ?_)
          dsimp only
          have hexp : Complex.exp (-Complex.I * (y' : ℂ) * (x₁ : ℂ)) =
              Complex.exp (-Complex.I * (x₁ : ℂ) * (y' : ℂ)) := by congr 1; ring
          rw [hexp]; ring
        rw [hL, hR]
      have hft_h0 : ∀ x₁ : ℝ, angularFourierScaled h₀ x₁ =
          ((1 / Real.sqrt (2 * Real.pi) * Real.exp (-(x₁ ^ 2 / 2)) : ℝ) : ℂ) := by
        intro x₁
        simpa [h₀] using angularFourierScaled_gaussian_eq zero_lt_one x₁
      have hft_h1 : ∀ y' : ℝ, angularFourierScaled htilde1 y' =
          angularFourierScaled (fun x₁ : ℝ ↦ (f x₁ : ℂ)) (y' - ρ * z) := by
        intro y'
        rw [angularFourierScaled_apply, angularFourierScaled_apply]
        congr 1
        refine integral_congr_ae (.of_forall fun x₁ ↦ ?_)
        dsimp only [htilde1]
        rw [mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      have hae_shift : ∀ᵐ y' ∂volume,
          h₀ y' * angularFourierScaled htilde1 y' =
            (2 * Real.pi : ℂ)⁻¹ * (h₀ y' * g (y' - ρ * z)) := by
        have hqmp := (measurePreserving_sub_right volume (ρ * z)).quasiMeasurePreserving
        filter_upwards [hqmp.ae hfg] with y' hy'
        rw [hft_h1 y', hy']
        ring
      have hshift_int : (∫ y' : ℝ, h₀ y' * g (y' - ρ * z)) =
          ∫ y : ℝ, g y * Complex.exp (-((y : ℂ) + (ρ : ℂ) * (z : ℂ)) ^ 2 / 2) := by
        rw [← integral_add_right_eq_self (fun y' : ℝ ↦ h₀ y' * g (y' - ρ * z)) (ρ * z)]
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        dsimp only [h₀]
        simp only [add_sub_cancel_right]
        push_cast
        ring_nf
      simp_rw [← hft_h0]
      change (∫ x₁ : ℝ, htilde1 x₁ * angularFourierScaled h₀ x₁) = _
      rw [hfub_z, integral_congr_ae hae_shift, integral_const_mul, hshift_int]
    simp_rw [hinner_z]
    have hpull : (∫ z : ℝ, (g z * Complex.exp (-((d : ℂ) * (z : ℂ) ^ 2 / 2))) *
          ((2 * Real.pi : ℂ)⁻¹ *
            ∫ y : ℝ, g y * Complex.exp (-((y : ℂ) + (ρ : ℂ) * (z : ℂ)) ^ 2 / 2))) =
        (2 * Real.pi : ℂ)⁻¹ *
          ∫ z : ℝ, ∫ y : ℝ, g y * g z *
            Complex.exp (-((y : ℂ) * (z : ℂ) * (S i j : ℂ))) *
            Complex.exp (-(((y : ℂ) ^ 2 * (S i i : ℂ) + (z : ℂ) ^ 2 * (S j j : ℂ)) / 2)) := by
      -- Pull `(2π)⁻¹` outside and recombine exponents
      have hpt_z : (fun z : ℝ ↦ (g z * Complex.exp (-((d : ℂ) * (z : ℂ) ^ 2 / 2))) *
            ((2 * Real.pi : ℂ)⁻¹ *
              ∫ y : ℝ, g y * Complex.exp (-((y : ℂ) + (ρ : ℂ) * (z : ℂ)) ^ 2 / 2))) =
          fun z : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ *
            ∫ y : ℝ, g y * g z *
              Complex.exp (-((y : ℂ) * (z : ℂ) * (S i j : ℂ))) *
              Complex.exp (-(((y : ℂ) ^ 2 * (S i i : ℂ) + (z : ℂ) ^ 2 * (S j j : ℂ)) / 2)) := by
        ext z
        rw [← mul_assoc, mul_comm (g z * Complex.exp (-((d : ℂ) * (z : ℂ) ^ 2 / 2))),
          mul_assoc, ← integral_const_mul]
        congr 1
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        rw [hii, hjj]
        dsimp only [d, ρ]
        push_cast
        rw [mul_mul_mul_comm, ← Complex.exp_add, mul_comm (g z) (g y)]
        calc (g y * g z) * Complex.exp (-(((1 - (S i j : ℂ) ^ 2) * (z : ℂ) ^ 2) / 2) +
                -(((y : ℂ) + (S i j : ℂ) * (z : ℂ)) ^ 2) / 2)
            = g y * g z * Complex.exp (-((y : ℂ) * (z : ℂ) * (S i j : ℂ)) +
                -(((y : ℂ) ^ 2 * 1 + (z : ℂ) ^ 2 * 1) / 2)) := by congr 2; ring
          _ = g y * g z * Complex.exp (-((y : ℂ) * (z : ℂ) * (S i j : ℂ))) *
                Complex.exp (-(((y : ℂ) ^ 2 * 1 + (z : ℂ) ^ 2 * 1) / 2)) := by
              rw [Complex.exp_add]; ring
      rw [hpt_z, integral_const_mul]
    rw [hpull, ← mul_assoc, ← mul_inv,
      show (2 * (Real.pi : ℂ)) * (2 * (Real.pi : ℂ)) = 4 * (Real.pi : ℂ) ^ 2 by ring]
    congr 1
    -- Combine iterated `∫ z, ∫ y` into `∫ p : ℝ × ℝ` on `volume.prod volume`
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦ g p.1 * g p.2 *
          Complex.exp (-((p.1 : ℂ) * (p.2 : ℂ) * (S i j : ℂ))) *
          Complex.exp (-(((p.1 : ℂ) ^ 2 * (S i i : ℂ) + (p.2 : ℂ) ^ 2 * (S j j : ℂ)) / 2)))
        ((volume : Measure ℝ).prod volume) := by
      have hdom : Integrable (fun p : ℝ × ℝ ↦
          (M * Real.exp (-((1 - ρ ^ 2) / 4 * p.1 ^ 2))) *
            (M * Real.exp (-((1 - ρ ^ 2) / 4 * p.2 ^ 2))))
          ((volume : Measure ℝ).prod volume) := by
        have h1d := (_root_.integrable_exp_neg_mul_sq
          (div_pos hd (by norm_num : (0 : ℝ) < 4))).const_mul M
        refine (h1d.mul_prod h1d).congr (.of_forall fun p ↦ ?_)
        dsimp only [d]; ring_nf
      refine hdom.mono' (((hg_meas.comp_fst.mul hg_meas.comp_snd).mul (by fun_prop)).mul
          (by fun_prop)) (.of_forall fun p ↦ ?_)
      simp only [norm_mul, Complex.norm_exp]
      have hre1 : (-((p.1 : ℂ) * (p.2 : ℂ) * (S i j : ℂ))).re = -(p.1 * p.2 * ρ) := by
        norm_cast
      have hre2 : (-(((p.1 : ℂ) ^ 2 * (S i i : ℂ) + (p.2 : ℂ) ^ 2 * (S j j : ℂ)) / 2)).re =
          -((p.1 ^ 2 + p.2 ^ 2) / 2) := by
        rw [hii, hjj]; norm_cast; ring
      rw [hre1, hre2, mul_assoc (‖g p.1‖ * ‖g p.2‖), ← Real.exp_add]
      have hnorm_g : ‖g p.1‖ * ‖g p.2‖ ≤ M * M :=
        mul_le_mul (hg_bd p.1) (hg_bd p.2) (norm_nonneg _) hM
      have hexp_le : Real.exp (-(p.1 * p.2 * ρ) + -((p.1 ^ 2 + p.2 ^ 2) / 2)) ≤
          Real.exp (-((1 - ρ ^ 2) / 4 * p.1 ^ 2) + -((1 - ρ ^ 2) / 4 * p.2 ^ 2)) := by
        rw [Real.exp_le_exp]
        nlinarith [sq_nonneg (p.1 + ρ * p.2), sq_nonneg (p.2 + ρ * p.1)]
      calc ‖g p.1‖ * ‖g p.2‖ * Real.exp (-(p.1 * p.2 * ρ) + -((p.1 ^ 2 + p.2 ^ 2) / 2))
          ≤ (M * M) * Real.exp (-((1 - ρ ^ 2) / 4 * p.1 ^ 2) + -((1 - ρ ^ 2) / 4 * p.2 ^ 2)) :=
            mul_le_mul hnorm_g hexp_le (Real.exp_pos _).le (mul_nonneg hM hM)
        _ = (M * Real.exp (-((1 - ρ ^ 2) / 4 * p.1 ^ 2))) *
              (M * Real.exp (-((1 - ρ ^ 2) / 4 * p.2 ^ 2))) := by
            rw [Real.exp_add]; ring
    rw [integral_prod_symm _ hprod_int]
  rw [Measure.volume_eq_prod ℝ ℝ] at h2d_c
  rw [Measure.volume_eq_prod ℝ ℝ, h2d_c, Complex.ofReal_mul, hmean_prod_c, ← mul_sub]
  congr 1
  -- Subtract the two integrable 2D integrals
  have hint1 : Integrable (fun p : ℝ × ℝ ↦ g p.1 * g p.2 *
        Complex.exp (-((p.1 : ℂ) * (p.2 : ℂ) * (S i j : ℂ))) *
        Complex.exp (-(((p.1 : ℂ) ^ 2 * (S i i : ℂ) + (p.2 : ℂ) ^ 2 * (S j j : ℂ)) / 2)))
      ((volume : Measure ℝ).prod volume) := by
    have hdom : Integrable (fun p : ℝ × ℝ ↦
        (M * Real.exp (-((1 - ρ ^ 2) / 4 * p.1 ^ 2))) *
          (M * Real.exp (-((1 - ρ ^ 2) / 4 * p.2 ^ 2))))
        ((volume : Measure ℝ).prod volume) := by
      have h1d := (_root_.integrable_exp_neg_mul_sq
        (div_pos hd (by norm_num : (0 : ℝ) < 4))).const_mul M
      refine (h1d.mul_prod h1d).congr (.of_forall fun p ↦ ?_)
      dsimp only [d]; ring_nf
    refine hdom.mono' (((hg_meas.comp_fst.mul hg_meas.comp_snd).mul (by fun_prop)).mul
        (by fun_prop)) (.of_forall fun p ↦ ?_)
    simp only [norm_mul, Complex.norm_exp]
    have hre1 : (-((p.1 : ℂ) * (p.2 : ℂ) * (S i j : ℂ))).re = -(p.1 * p.2 * ρ) := by
      norm_cast
    have hre2 : (-(((p.1 : ℂ) ^ 2 * (S i i : ℂ) + (p.2 : ℂ) ^ 2 * (S j j : ℂ)) / 2)).re =
        -((p.1 ^ 2 + p.2 ^ 2) / 2) := by
      rw [hii, hjj]; norm_cast; ring
    rw [hre1, hre2, mul_assoc (‖g p.1‖ * ‖g p.2‖), ← Real.exp_add]
    have hnorm_g : ‖g p.1‖ * ‖g p.2‖ ≤ M * M :=
      mul_le_mul (hg_bd p.1) (hg_bd p.2) (norm_nonneg _) hM
    have hexp_le : Real.exp (-(p.1 * p.2 * ρ) + -((p.1 ^ 2 + p.2 ^ 2) / 2)) ≤
        Real.exp (-((1 - ρ ^ 2) / 4 * p.1 ^ 2) + -((1 - ρ ^ 2) / 4 * p.2 ^ 2)) := by
      rw [Real.exp_le_exp]
      nlinarith [sq_nonneg (p.1 + ρ * p.2), sq_nonneg (p.2 + ρ * p.1)]
    calc ‖g p.1‖ * ‖g p.2‖ * Real.exp (-(p.1 * p.2 * ρ) + -((p.1 ^ 2 + p.2 ^ 2) / 2))
        ≤ (M * M) * Real.exp (-((1 - ρ ^ 2) / 4 * p.1 ^ 2) + -((1 - ρ ^ 2) / 4 * p.2 ^ 2)) :=
          mul_le_mul hnorm_g hexp_le (Real.exp_pos _).le (mul_nonneg hM hM)
      _ = (M * Real.exp (-((1 - ρ ^ 2) / 4 * p.1 ^ 2))) *
            (M * Real.exp (-((1 - ρ ^ 2) / 4 * p.2 ^ 2))) := by
          rw [Real.exp_add]; ring
  have hint2 : Integrable (fun p : ℝ × ℝ ↦ g p.1 * g p.2 * 1 *
        Complex.exp (-(((p.1 : ℂ) ^ 2 * (S i i : ℂ) + (p.2 : ℂ) ^ 2 * (S j j : ℂ)) / 2)))
      ((volume : Measure ℝ).prod volume) := by
    refine (h1d_g_int.mul_prod h1d_g_int).congr (.of_forall fun p ↦ ?_)
    rw [hii, hjj]; push_cast; rw [mul_mul_mul_comm, ← Complex.exp_add]; ring_nf
  rw [← integral_sub hint1 hint2]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  ring

end Papers.arxiv_2407_00240
