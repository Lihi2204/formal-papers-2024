module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kayyunnapara Divya Joseph, P. A Dinesh,
   "Initial Boundary Value Problem For A Non-conservative System In Elastodynamics",
   arXiv:2408.08748, https://arxiv.org/abs/2408.08748, DOI:
   https://doi.org/10.1016/S0252-9602(18)30800-2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08748.Section3HeatDefs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# Section 3 (Part III-B): Half-Line Heat Kernels & Constant-Robin Green's Function

This module develops the analytic kernel theory supporting the parabolic Hopf–Cole solution
and vanishing-viscosity convergence in Section 3 (`\label{e3.18}`, Theorem 3.1, `main.tex`,
lines 662–688, 734–798) of K. D. Joseph and P. A. Dinesh (`arXiv:2408.08748`):

1. **Gaussian kernels, `halfLineHeatMode`, and shared helpers**: normalization of
   `halfLineHeatKernel` on `ℝ` and `Ioi 0`, space/time derivatives of `halfLineHeatKernel`,
   Mills'-ratio factorization and heat equation for `halfLineHeatMode`, plus shared Gaussian
   integrability, mode bounds, and parametric differentiation helpers.
2. **Constant-Robin Green's function `constRobinHeatKernel`**: strict positivity for all `β ∈ ℝ`
   via Mills'-ratio monotonicity, sharp upper/lower Varadhan action bounds in terms of
   `constCombinedAction`, `C^3` regularity, heat PDE `∂_t R = ε ∂_{xx} R`, and Robin boundary
   condition `2 ε R_x(0, y, t) + β R(0, y, t) = 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_08748

open Set Filter Topology MeasureTheory ProbabilityTheory

/-! ### 1. Gaussian kernel integrals and derivatives -/

/-- Full-line normalization `∫ y : ℝ, halfLineHeatKernel ε (x - y) t = 1` for `ε > 0, t > 0`. -/
theorem halfLineHeatKernel_integral_eq_one {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (x : ℝ) :
    ∫ y : ℝ, halfLineHeatKernel ε (x - y) t = 1 := by
  have hrad_pos : 0 < 4 * Real.pi * ε * t := by positivity
  have hsqrt_ne : Real.sqrt (4 * Real.pi * ε * t) ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
  simp_rw [halfLineHeatKernel_def]
  rw [integral_const_mul, integral_sub_left_eq_self
    (fun y : ℝ ↦ Real.exp (-y ^ 2 / (4 * ε * t))) volume x]
  have hfun : (fun y : ℝ ↦ Real.exp (-y ^ 2 / (4 * ε * t))) =
      fun y : ℝ ↦ Real.exp (-(4 * ε * t)⁻¹ * y ^ 2) := by
    ext y; ring_nf
  rw [hfun, integral_gaussian ((4 * ε * t)⁻¹), div_inv_eq_mul,
    show Real.pi * (4 * ε * t) = 4 * Real.pi * ε * t by ring, inv_mul_cancel₀ hsqrt_ne]

/-- Half-line normalization `∫ y in Ioi 0, halfLineHeatKernel ε y t = 1 / 2` for `ε > 0, t > 0`. -/
theorem halfLineHeatKernel_integral_Ioi {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    ∫ y in Ioi (0 : ℝ), halfLineHeatKernel ε y t = 1 / 2 := by
  have hrad_pos : 0 < 4 * Real.pi * ε * t := by positivity
  have hsqrt_ne : Real.sqrt (4 * Real.pi * ε * t) ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
  simp_rw [halfLineHeatKernel_def]
  rw [integral_const_mul]
  have hfun : (fun y : ℝ ↦ Real.exp (-y ^ 2 / (4 * ε * t))) =
      fun y : ℝ ↦ Real.exp (-(4 * ε * t)⁻¹ * y ^ 2) := by
    ext y; ring_nf
  rw [hfun, integral_gaussian_Ioi ((4 * ε * t)⁻¹), div_inv_eq_mul,
    show Real.pi * (4 * ε * t) = 4 * Real.pi * ε * t by ring]
  field_simp [hsqrt_ne]

/-- Spatial and temporal derivatives of `halfLineHeatKernel`:
`∂_x G = -(x / (2 ε t)) G`, `∂_{xx} G = ((x^2 - 2 ε t) / (4 ε^2 t^2)) G`, `∂_t G = ε ∂_{xx} G`. -/
theorem hasDerivAt_halfLineHeatKernel_all {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun z ↦ halfLineHeatKernel ε z t)
      (-(x / (2 * ε * t)) * halfLineHeatKernel ε x t) x ∧
    HasDerivAt (fun z ↦ deriv (fun w ↦ halfLineHeatKernel ε w t) z)
      (((x ^ 2 - 2 * ε * t) / (4 * ε ^ 2 * t ^ 2)) * halfLineHeatKernel ε x t) x ∧
    HasDerivAt (fun s ↦ halfLineHeatKernel ε x s)
      (ε * (((x ^ 2 - 2 * ε * t) / (4 * ε ^ 2 * t ^ 2)) * halfLineHeatKernel ε x t)) t := by
  have hd_x : ∀ y : ℝ, HasDerivAt (fun z ↦ halfLineHeatKernel ε z t)
      (-(y / (2 * ε * t)) * halfLineHeatKernel ε y t) y := by
    intro y
    simp_rw [halfLineHeatKernel_def]
    have hin : HasDerivAt (fun z : ℝ ↦ -z ^ 2 / (4 * ε * t)) (-(y / (2 * ε * t))) y := by
      have hp2 := (hasDerivAt_pow 2 y).neg.div_const (4 * ε * t)
      convert hp2 using 1
      field_simp [hε.ne', ht.ne']
      ring
    convert hin.exp.const_mul (Real.sqrt (4 * Real.pi * ε * t))⁻¹ using 1
    ring
  have hd_xx : HasDerivAt (fun z ↦ deriv (fun w ↦ halfLineHeatKernel ε w t) z)
      (((x ^ 2 - 2 * ε * t) / (4 * ε ^ 2 * t ^ 2)) * halfLineHeatKernel ε x t) x := by
    have heq : (fun z ↦ deriv (fun w ↦ halfLineHeatKernel ε w t) z) =
        fun z ↦ -(z / (2 * ε * t)) * halfLineHeatKernel ε z t :=
      funext (fun z ↦ (hd_x z).deriv)
    rw [heq]
    have hlin : HasDerivAt (fun z : ℝ ↦ -(z / (2 * ε * t))) (-(1 / (2 * ε * t))) x := by
      convert ((hasDerivAt_id' x).div_const (2 * ε * t)).fun_neg using 1
    refine (hlin.fun_mul (hd_x x)).congr_deriv ?_
    field_simp [hε.ne', ht.ne']
    ring
  have hd_t : HasDerivAt (fun s ↦ halfLineHeatKernel ε x s)
      (ε * (((x ^ 2 - 2 * ε * t) / (4 * ε ^ 2 * t ^ 2)) * halfLineHeatKernel ε x t)) t := by
    simp_rw [halfLineHeatKernel_def]
    have hrad_pos : 0 < 4 * Real.pi * ε * t := by positivity
    have hrad_d : HasDerivAt (fun s : ℝ ↦ 4 * Real.pi * ε * s) (4 * Real.pi * ε) t := by
      simpa using (hasDerivAt_id' t).const_mul (4 * Real.pi * ε)
    have hsqrt_d := hrad_d.sqrt hrad_pos.ne'
    have hinv_d : HasDerivAt (fun s : ℝ ↦ (Real.sqrt (4 * Real.pi * ε * s))⁻¹)
        (-(1 / (2 * t)) * (Real.sqrt (4 * Real.pi * ε * t))⁻¹) t := by
      have hc := (hasDerivAt_inv (Real.sqrt_pos.mpr hrad_pos).ne').comp t hsqrt_d
      refine (by simpa [Function.comp_def] using hc : HasDerivAt _ _ t).congr_deriv ?_
      have hsq : Real.sqrt (4 * Real.pi * ε * t) ^ 2 = 4 * Real.pi * ε * t :=
        Real.sq_sqrt hrad_pos.le
      have hs_ne : Real.sqrt (4 * Real.pi * ε * t) ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
      rw [hsq]
      field_simp [hs_ne, hrad_pos.ne', ht.ne', Real.pi_pos.ne', hε.ne']
    have hexp_in : HasDerivAt (fun s : ℝ ↦ -x ^ 2 / (4 * ε) * s⁻¹)
        (x ^ 2 / (4 * ε * t ^ 2)) t := by
      have hm := (hasDerivAt_inv ht.ne').const_mul (-x ^ 2 / (4 * ε))
      convert hm using 1
      field_simp [hε.ne', ht.ne']
    have hexp_fun : (fun s : ℝ ↦ -x ^ 2 / (4 * ε) * s⁻¹) = fun s : ℝ ↦ -x ^ 2 / (4 * ε * s) := by
      ext s; ring
    rw [hexp_fun] at hexp_in
    refine (hinv_d.fun_mul hexp_in.exp).congr_deriv ?_
    field_simp [hε.ne', ht.ne']
    ring
  exact ⟨hd_x x, hd_xx, hd_t⟩

private theorem exp_mul_gaussianPDFReal_div_sqrt_eq_halfLineHeatKernel {ε t : ℝ} (hε : 0 < ε)
    (ht : 0 < t) (α x : ℝ) :
    Real.exp (-(α * x - α ^ 2 * t / 2) / (2 * ε)) *
      gaussianPDFReal 0 1 ((α * t - x) / Real.sqrt (2 * ε * t)) / Real.sqrt (2 * ε * t) =
      halfLineHeatKernel ε x t := by
  set σ := Real.sqrt (2 * ε * t)
  have h2εt : 0 < 2 * ε * t := by positivity
  have hσ_sq : σ ^ 2 = 2 * ε * t := Real.sq_sqrt h2εt.le
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, halfLineHeatKernel_def]
  have hexp_eq : -(α * x - α ^ 2 * t / 2) / (2 * ε) + -(((α * t - x) / σ) ^ 2 / 2) =
      -x ^ 2 / (4 * ε * t) := by
    rw [div_pow, hσ_sq]
    field_simp [hε.ne', ht.ne']
    ring
  have hsqrt_eq : Real.sqrt (2 * Real.pi) * σ = Real.sqrt (4 * Real.pi * ε * t) := by
    dsimp only [σ]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  calc
    Real.exp (-(α * x - α ^ 2 * t / 2) / (2 * ε)) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(((α * t - x) / σ) ^ 2 / 2))) / σ
        = (Real.sqrt (2 * Real.pi) * σ)⁻¹ *
          (Real.exp (-(α * x - α ^ 2 * t / 2) / (2 * ε)) *
            Real.exp (-(((α * t - x) / σ) ^ 2 / 2))) := by
          rw [mul_inv_rev]
          ring
    _ = (Real.sqrt (4 * Real.pi * ε * t))⁻¹ * Real.exp (-x ^ 2 / (4 * ε * t)) := by
          rw [hsqrt_eq, ← Real.exp_add, hexp_eq]

/-- Factorization `halfLineHeatMode ε α x t = √(2 ε t) * halfLineHeatKernel ε x t *
millsRatio ((α t - x) / √(2 ε t))`. -/
theorem halfLineHeatMode_eq_sqrt_mul_heatKernel_mul_millsRatio {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t)
    (α x : ℝ) :
    halfLineHeatMode ε α x t =
      Real.sqrt (2 * ε * t) * halfLineHeatKernel ε x t *
        millsRatio ((α * t - x) / Real.sqrt (2 * ε * t)) := by
  have hσ_ne : Real.sqrt (2 * ε * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [halfLineHeatMode_def, gaussianQ_eq_millsRatio_mul_gaussianPDFReal]
  calc
    Real.exp (-(α * x - α ^ 2 * t / 2) / (2 * ε)) *
        (millsRatio ((α * t - x) / Real.sqrt (2 * ε * t)) *
          gaussianPDFReal 0 1 ((α * t - x) / Real.sqrt (2 * ε * t)))
        = (Real.exp (-(α * x - α ^ 2 * t / 2) / (2 * ε)) *
            gaussianPDFReal 0 1 ((α * t - x) / Real.sqrt (2 * ε * t)) /
              Real.sqrt (2 * ε * t) * Real.sqrt (2 * ε * t)) *
            millsRatio ((α * t - x) / Real.sqrt (2 * ε * t)) := by
          rw [div_mul_cancel₀ _ hσ_ne]; ring
    _ = Real.sqrt (2 * ε * t) * halfLineHeatKernel ε x t *
          millsRatio ((α * t - x) / Real.sqrt (2 * ε * t)) := by
          rw [exp_mul_gaussianPDFReal_div_sqrt_eq_halfLineHeatKernel hε ht α x]; ring

/-- Spatial derivative `∂_x E_ε(α, x, t) = -(α / (2 ε)) E_ε(α, x, t) + G_ε(x, t)` and reflected
spatial derivative `∂_x (E_ε(α, -x, t)) = (α / (2 ε)) E_ε(α, -x, t) - G_ε(x, t)`. -/
theorem hasDerivAt_halfLineHeatMode_x {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (α x : ℝ) :
    HasDerivAt (fun z ↦ halfLineHeatMode ε α z t)
      (-(α / (2 * ε)) * halfLineHeatMode ε α x t + halfLineHeatKernel ε x t) x ∧
    HasDerivAt (fun z ↦ halfLineHeatMode ε α (-z) t)
      ((α / (2 * ε)) * halfLineHeatMode ε α (-x) t - halfLineHeatKernel ε x t) x := by
  set σ := Real.sqrt (2 * ε * t)
  have hσ_ne : σ ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hd_fwd : ∀ y : ℝ, HasDerivAt (fun z ↦ halfLineHeatMode ε α z t)
      (-(α / (2 * ε)) * halfLineHeatMode ε α y t + halfLineHeatKernel ε y t) y := by
    intro y
    simp_rw [halfLineHeatMode_def]
    have hexp_in : HasDerivAt (fun z : ℝ ↦ -(α * z - α ^ 2 * t / 2) / (2 * ε))
        (-(α / (2 * ε))) y := by
      have h1 : HasDerivAt (fun z : ℝ ↦ α * z - α ^ 2 * t / 2) α y := by
        simpa using ((hasDerivAt_id' y).const_mul α).sub_const (α ^ 2 * t / 2)
      convert h1.neg.div_const (2 * ε) using 1
      ring
    have hexp := hexp_in.exp
    have hq_in : HasDerivAt (fun z : ℝ ↦ (α * t - z) / σ) (-σ⁻¹) y := by
      have h1 : HasDerivAt (fun z : ℝ ↦ α * t - z) (-1) y := (hasDerivAt_id' y).const_sub (α * t)
      convert h1.div_const σ using 1
      ring
    have hq : HasDerivAt (fun z ↦ gaussianQ ((α * t - z) / σ))
        (-gaussianPDFReal 0 1 ((α * t - y) / σ) * (-σ⁻¹)) y := by
      simpa [Function.comp_def] using (hasDerivAt_gaussianQ ((α * t - y) / σ)).comp y hq_in
    refine (hexp.fun_mul hq).congr_deriv ?_
    have hk := exp_mul_gaussianPDFReal_div_sqrt_eq_halfLineHeatKernel hε ht α y
    dsimp only [σ] at hk ⊢
    rw [← hk]
    field_simp [hσ_ne]
  refine ⟨hd_fwd x, ?_⟩
  have href := (hd_fwd (-x)).comp x (hasDerivAt_id' x).neg
  refine (by simpa [Function.comp_def] using href : HasDerivAt _ _ x).congr_deriv ?_
  ring

/-- `halfLineHeatMode ε α` and its reflection `x ↦ halfLineHeatMode ε α (-x) t` solve the linear
heat equation `w_t = ε w_{xx}` for all `ε > 0, t > 0, α, x ∈ ℝ`. -/
theorem halfLineHeatMode_heat_eq {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (α x : ℝ) :
    HasDerivAt (fun z ↦ deriv (fun w ↦ halfLineHeatMode ε α w t) z)
      ((α / (2 * ε)) ^ 2 * halfLineHeatMode ε α x t -
        (α / (2 * ε) + x / (2 * ε * t)) * halfLineHeatKernel ε x t) x ∧
    HasDerivAt (fun s ↦ halfLineHeatMode ε α x s)
      (ε * ((α / (2 * ε)) ^ 2 * halfLineHeatMode ε α x t -
        (α / (2 * ε) + x / (2 * ε * t)) * halfLineHeatKernel ε x t)) t ∧
    HasDerivAt (fun z ↦ deriv (fun w ↦ halfLineHeatMode ε α (-w) t) z)
      ((α / (2 * ε)) ^ 2 * halfLineHeatMode ε α (-x) t -
        (α / (2 * ε) - x / (2 * ε * t)) * halfLineHeatKernel ε x t) x ∧
    HasDerivAt (fun s ↦ halfLineHeatMode ε α (-x) s)
      (ε * ((α / (2 * ε)) ^ 2 * halfLineHeatMode ε α (-x) t -
        (α / (2 * ε) - x / (2 * ε * t)) * halfLineHeatKernel ε x t)) t := by
  have hd_xx_all : ∀ y : ℝ, HasDerivAt (fun z ↦ deriv (fun w ↦ halfLineHeatMode ε α w t) z)
      ((α / (2 * ε)) ^ 2 * halfLineHeatMode ε α y t -
        (α / (2 * ε) + y / (2 * ε * t)) * halfLineHeatKernel ε y t) y := by
    intro y
    have heq : (fun z ↦ deriv (fun w ↦ halfLineHeatMode ε α w t) z) =
        fun z ↦ -(α / (2 * ε)) * halfLineHeatMode ε α z t + halfLineHeatKernel ε z t :=
      funext (fun z ↦ (hasDerivAt_halfLineHeatMode_x hε ht α z).1.deriv)
    rw [heq]
    have h1 := ((hasDerivAt_halfLineHeatMode_x hε ht α y).1.const_mul (-(α / (2 * ε)))).fun_add
      (hasDerivAt_halfLineHeatKernel_all hε ht y).1
    refine h1.congr_deriv ?_
    ring
  have hd_t_all : ∀ y : ℝ, HasDerivAt (fun s ↦ halfLineHeatMode ε α y s)
      (ε * ((α / (2 * ε)) ^ 2 * halfLineHeatMode ε α y t -
        (α / (2 * ε) + y / (2 * ε * t)) * halfLineHeatKernel ε y t)) t := by
    intro y
    simp_rw [halfLineHeatMode_def]
    set σ := Real.sqrt (2 * ε * t)
    have h2εt : 0 < 2 * ε * t := by positivity
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr h2εt
    have hexp_in : HasDerivAt (fun s : ℝ ↦ -(α * y - α ^ 2 * s / 2) / (2 * ε))
        (α ^ 2 / (4 * ε)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ α ^ 2 * s / 2) (α ^ 2 / 2) t := by
        simpa using ((hasDerivAt_id' t).const_mul (α ^ 2)).div_const 2
      have h2 := (h1.const_sub (α * y)).neg.div_const (2 * ε)
      convert h2 using 1
      ring
    have hσ_d : HasDerivAt (fun s : ℝ ↦ Real.sqrt (2 * ε * s)) (ε / σ) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 * ε * s) (2 * ε) t := by
        simpa using (hasDerivAt_id' t).const_mul (2 * ε)
      convert h1.sqrt h2εt.ne' using 1
      dsimp only [σ] at hσ_pos ⊢
      field_simp [hσ_pos.ne']
    have hq_in : HasDerivAt (fun s : ℝ ↦ (α * s - y) / Real.sqrt (2 * ε * s))
        ((α * t + y) / (2 * t * σ)) t := by
      have hnum : HasDerivAt (fun s : ℝ ↦ α * s - y) α t := by
        simpa using ((hasDerivAt_id' t).const_mul α).sub_const y
      refine (hnum.fun_div hσ_d hσ_pos.ne').congr_deriv ?_
      have hsq : σ ^ 2 = 2 * ε * t := Real.sq_sqrt h2εt.le
      dsimp only [σ] at hsq hσ_pos ⊢
      field_simp [hσ_pos.ne', ht.ne', hε.ne']
      rw [hsq]
      ring
    have hq : HasDerivAt (fun s ↦ gaussianQ ((α * s - y) / Real.sqrt (2 * ε * s)))
        (-gaussianPDFReal 0 1 ((α * t - y) / σ) * ((α * t + y) / (2 * t * σ))) t := by
      simpa [Function.comp_def, σ] using
        (hasDerivAt_gaussianQ ((α * t - y) / σ)).comp t hq_in
    refine (hexp_in.exp.fun_mul hq).congr_deriv ?_
    have hk := exp_mul_gaussianPDFReal_div_sqrt_eq_halfLineHeatKernel hε ht α y
    dsimp only [σ] at hk ⊢
    have hrew : Real.exp (-(α * y - α ^ 2 * t / 2) / (2 * ε)) *
        (-gaussianPDFReal 0 1 ((α * t - y) / Real.sqrt (2 * ε * t)) *
          ((α * t + y) / (2 * t * Real.sqrt (2 * ε * t)))) =
        -((α * t + y) / (2 * t)) *
          (Real.exp (-(α * y - α ^ 2 * t / 2) / (2 * ε)) *
            gaussianPDFReal 0 1 ((α * t - y) / Real.sqrt (2 * ε * t)) /
              Real.sqrt (2 * ε * t)) := by
      field_simp [hσ_pos.ne', ht.ne']
    rw [hrew, hk]
    field_simp [hε.ne', ht.ne']
    ring
  have hd_xx_ref : HasDerivAt (fun z ↦ deriv (fun w ↦ halfLineHeatMode ε α (-w) t) z)
      ((α / (2 * ε)) ^ 2 * halfLineHeatMode ε α (-x) t -
        (α / (2 * ε) - x / (2 * ε * t)) * halfLineHeatKernel ε x t) x := by
    have heq : (fun z ↦ deriv (fun w ↦ halfLineHeatMode ε α (-w) t) z) =
        fun z ↦ (α / (2 * ε)) * halfLineHeatMode ε α (-z) t - halfLineHeatKernel ε z t :=
      funext (fun z ↦ (hasDerivAt_halfLineHeatMode_x hε ht α z).2.deriv)
    rw [heq]
    have h1 := ((hasDerivAt_halfLineHeatMode_x hε ht α x).2.const_mul (α / (2 * ε))).fun_sub
      (hasDerivAt_halfLineHeatKernel_all hε ht x).1
    refine h1.congr_deriv ?_
    ring
  have hd_t_ref : HasDerivAt (fun s ↦ halfLineHeatMode ε α (-x) s)
      (ε * ((α / (2 * ε)) ^ 2 * halfLineHeatMode ε α (-x) t -
        (α / (2 * ε) - x / (2 * ε * t)) * halfLineHeatKernel ε x t)) t := by
    convert hd_t_all (-x) using 1
    rw [halfLineHeatKernel_neg_x]
    ring
  exact ⟨hd_xx_all x, hd_t_all x, hd_xx_ref, hd_t_ref⟩

/-! ### Shared Gaussian integrability, mode bounds, and parametric differentiation helpers -/

/-- Integrability of `(1 + |y|)^m exp(-c y^2 + L |y|)` on `ℝ` for `c > 0` and `L ≥ 0`. -/
theorem integrable_pow_abs_mul_exp_neg {c L : ℝ} (hc : 0 < c) (_hL : 0 ≤ L) (m : ℕ) :
    Integrable (fun y : ℝ ↦ (1 + |y|) ^ m * Real.exp (-c * y ^ 2 + L * |y|)) := by
  have hc2 : 0 < c / 2 := by positivity
  have hint0 : Integrable (fun y : ℝ ↦ Real.exp (-(c / 2) * y ^ 2)) :=
    integrable_exp_neg_mul_sq hc2
  have hintm : Integrable (fun y : ℝ ↦ |y| ^ m * Real.exp (-(c / 2) * y ^ 2)) := by
    refine (integrable_rpow_mul_exp_neg_mul_sq hc2 (s := (m : ℝ))
      (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])).norm.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [Real.rpow_natCast, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_pos (Real.exp_pos _)]
  have hdom : Integrable (fun y : ℝ ↦
      (2 : ℝ) ^ m * Real.exp (L ^ 2 / (2 * c)) * ((1 + |y| ^ m) * Real.exp (-(c / 2) * y ^ 2))) :=
    ((hint0.add hintm).congr (ae_of_all _ fun y ↦ by simp only [Pi.add_apply]; ring)).const_mul _
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hpow : (1 + |y|) ^ m ≤ (2 : ℝ) ^ m * (1 + |y| ^ m) := by
    have h2 := pow_le_pow_left₀ (by positivity)
      (by linarith [le_max_left 1 |y|, le_max_right 1 |y|] : 1 + |y| ≤ 2 * max 1 |y|) m
    rw [mul_pow] at h2
    have h3 : (max 1 |y|) ^ m ≤ 1 + |y| ^ m := by
      rcases le_total 1 |y| with h | h
      · rw [max_eq_right h]; linarith [pow_nonneg (abs_nonneg y) m]
      · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (abs_nonneg y) m]
    exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have hexp : Real.exp (-c * y ^ 2 + L * |y|) ≤
      Real.exp (L ^ 2 / (2 * c)) * Real.exp (-(c / 2) * y ^ 2) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have hsq : 0 ≤ (c * |y| - L) ^ 2 / (2 * c) := by positivity
    have hid : -(c / 2) * y ^ 2 + L ^ 2 / (2 * c) - (-c * y ^ 2 + L * |y|) =
        (c * |y| - L) ^ 2 / (2 * c) := by field_simp [hc.ne']; nlinarith [sq_abs y]
    linarith
  exact (mul_le_mul hpow hexp (by positivity) (by positivity)).trans_eq (by ring)

/-- Integrability and uniform exponential growth bound for `G_ε(x - y, t) exp(A |y|)` on
`0 < t ≤ T`. -/
theorem halfLineHeatKernel_mul_exp_bound {ε T A : ℝ} (hε : 0 < ε) (_hT : 0 < T)
    (hA : 0 ≤ A) (x : ℝ) {t : ℝ} (ht : 0 < t) (htT : t ≤ T) :
    Integrable (fun y : ℝ ↦ halfLineHeatKernel ε (x - y) t * Real.exp (A * |y|)) ∧
    ∫ y : ℝ, halfLineHeatKernel ε (x - y) t * Real.exp (A * |y|) ≤
      Real.sqrt 2 * Real.exp (2 * ε * T * A ^ 2) * Real.exp (A * |x|) := by
  have hrad_pos : 0 < 4 * Real.pi * ε * t := by positivity
  have hpt : ∀ y : ℝ, halfLineHeatKernel ε (x - y) t * Real.exp (A * |y|) ≤
      Real.exp (A * |x| + 2 * ε * T * A ^ 2) * (Real.sqrt (4 * Real.pi * ε * t))⁻¹ *
        Real.exp (-(8 * ε * t)⁻¹ * (x - y) ^ 2) := by
    intro y; rw [halfLineHeatKernel_def]
    have hy : |y| ≤ |x| + |x - y| := by
      have h1 := abs_sub_le y x 0; simp only [sub_zero] at h1; rw [abs_sub_comm] at h1; linarith
    have hquad : -(x - y) ^ 2 / (4 * ε * t) + A * |x - y| ≤
        -(8 * ε * t)⁻¹ * (x - y) ^ 2 + 2 * ε * T * A ^ 2 := by
      have hsq : 0 ≤ (|x - y| - 4 * ε * t * A) ^ 2 / (8 * ε * t) := by positivity
      have hid : -(8 * ε * t)⁻¹ * (x - y) ^ 2 + 2 * ε * t * A ^ 2 -
          (-(x - y) ^ 2 / (4 * ε * t) + A * |x - y|) =
          (|x - y| - 4 * ε * t * A) ^ 2 / (8 * ε * t) := by
        field_simp [hε.ne', ht.ne']; nlinarith [sq_abs (x - y)]
      have ht_le : 2 * ε * t * A ^ 2 ≤ 2 * ε * T * A ^ 2 := by gcongr
      linarith
    have hle : Real.exp (-(x - y) ^ 2 / (4 * ε * t)) * Real.exp (A * |y|) ≤
        Real.exp (A * |x| + 2 * ε * T * A ^ 2) * Real.exp (-(8 * ε * t)⁻¹ * (x - y) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]; nlinarith
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq
      (by ring)
  have hint_g : Integrable (fun y : ℝ ↦ Real.exp (-(8 * ε * t)⁻¹ * (x - y) ^ 2)) := by
    refine ((integrable_exp_neg_mul_sq (by positivity : 0 < (16 * ε * t)⁻¹)).const_mul
      (Real.exp (x ^ 2 / (8 * ε * t)))).mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp]
    have hsq : 0 ≤ (2 * x - y) ^ 2 / (16 * ε * t) := by positivity
    have hid : x ^ 2 / (8 * ε * t) + -(16 * ε * t)⁻¹ * y ^ 2 -
        (-(8 * ε * t)⁻¹ * (x - y) ^ 2) = (2 * x - y) ^ 2 / (16 * ε * t) := by
      field_simp [hε.ne', ht.ne']; ring
    linarith
  have hdom := hint_g.const_mul
    (Real.exp (A * |x| + 2 * ε * T * A ^ 2) * (Real.sqrt (4 * Real.pi * ε * t))⁻¹)
  have hint : Integrable (fun y : ℝ ↦ halfLineHeatKernel ε (x - y) t * Real.exp (A * |y|)) := by
    refine hdom.mono' ?_ (ae_of_all _ fun y ↦ ?_)
    · simp_rw [halfLineHeatKernel_def]; exact (by fun_prop : Continuous _).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (halfLineHeatKernel_nonneg hε.le ht.le _)
        (Real.exp_pos _).le)]; exact hpt y
  refine ⟨hint, ?_⟩
  have hle_int := integral_mono hint hdom hpt
  rw [integral_const_mul, integral_sub_left_eq_self
    (fun u : ℝ ↦ Real.exp (-(8 * ε * t)⁻¹ * u ^ 2)) volume x, integral_gaussian ((8 * ε * t)⁻¹),
    div_inv_eq_mul, show Real.pi * (8 * ε * t) = 2 * (4 * Real.pi * ε * t) by ring,
    Real.sqrt_mul two_pos.le] at hle_int
  refine hle_int.trans_eq ?_; rw [Real.exp_add]
  field_simp [(Real.sqrt_pos.mpr hrad_pos).ne']

/-- Dominated parametric Fréchet differentiation of an integral on an open set `S ⊆ ℝ × ℝ` from
bounds on partial derivatives. -/
theorem hasFDerivAt_integral_of_partials {μ : Measure ℝ} {S : Set (ℝ × ℝ)}
    (hS : IsOpen S) {F Fx Ft : (ℝ × ℝ) → ℝ → ℝ} {Bx Bt : ℝ → ℝ}
    (hFx_int : Integrable Bx μ) (hFt_int : Integrable Bt μ)
    (hF_meas : ∀ q ∈ S, AEStronglyMeasurable (F q) μ)
    (hF_int0 : ∀ q ∈ S, Integrable (F q) μ)
    (hFx_meas : ∀ q ∈ S, AEStronglyMeasurable (Fx q) μ)
    (hFt_meas : ∀ q ∈ S, AEStronglyMeasurable (Ft q) μ)
    (hFx_bd : ∀ᵐ y ∂μ, ∀ q ∈ S, |Fx q y| ≤ Bx y)
    (hFt_bd : ∀ᵐ y ∂μ, ∀ q ∈ S, |Ft q y| ≤ Bt y)
    (hF_diff : ∀ᵐ y ∂μ, ∀ q ∈ S, HasFDerivAt (fun r ↦ F r y)
      (Fx q y • ContinuousLinearMap.fst ℝ ℝ ℝ + Ft q y • ContinuousLinearMap.snd ℝ ℝ ℝ) q) :
    ∀ q ∈ S, HasFDerivAt (fun r ↦ ∫ y, F r y ∂μ)
      ((∫ y, Fx q y ∂μ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (∫ y, Ft q y ∂μ) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  intro q₀ hq₀
  let F' : (ℝ × ℝ) → ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun q y ↦
    Fx q y • ContinuousLinearMap.fst ℝ ℝ ℝ + Ft q y • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfst_le : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by simp [Prod.norm_def]
  have hsnd_le : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by simp [Prod.norm_def]
  have hF'_meas : ∀ q ∈ S, AEStronglyMeasurable (F' q) μ := fun q hq ↦
    ((hFx_meas q hq).smul_const _).add ((hFt_meas q hq).smul_const _)
  have h_bd : ∀ᵐ y ∂μ, ∀ q ∈ S, ‖F' q y‖ ≤ Bx y + Bt y := by
    filter_upwards [hFx_bd, hFt_bd] with y hyx hyt q hq
    have h1 : ‖Fx q y • ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ Bx y := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hfst_le (abs_nonneg _)).trans
        (by rw [mul_one]; exact hyx q hq)
    have h2 : ‖Ft q y • ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ Bt y := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hsnd_le (abs_nonneg _)).trans
        (by rw [mul_one]; exact hyt q hq)
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le (hS.mem_nhds hq₀)
    (eventually_of_mem (hS.mem_nhds hq₀) hF_meas) (hF_int0 q₀ hq₀) (hF'_meas q₀ hq₀)
    h_bd (hFx_int.add hFt_int) hF_diff
  refine hd.congr_fderiv ?_
  have hF'q₀_int : Integrable (F' q₀) μ :=
    (hFx_int.add hFt_int).mono' (hF'_meas q₀ hq₀)
      (by filter_upwards [h_bd] with y hy; exact hy q₀ hq₀)
  have hFx_q₀_int : Integrable (Fx q₀) μ :=
    hFx_int.mono' (hFx_meas q₀ hq₀) (by filter_upwards [hFx_bd] with y hy; simpa using hy q₀ hq₀)
  have hFt_q₀_int : Integrable (Ft q₀) μ :=
    hFt_int.mono' (hFt_meas q₀ hq₀) (by filter_upwards [hFt_bd] with y hy; simpa using hy q₀ hq₀)
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [ContinuousLinearMap.integral_apply hF'q₀_int]
  simp only [F', add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  rw [integral_add (hFx_q₀_int.mul_const v.1) (hFt_q₀_int.mul_const v.2),
    integral_mul_const, integral_mul_const]

/-- Extract one-dimensional partial `HasDerivAt` slices from a bivariate `HasFDerivAt` on
`ℝ × ℝ`. -/
theorem hasDerivAt_prod_partials {f : ℝ × ℝ → ℝ} {fx ft x t : ℝ}
    (hf : HasFDerivAt f
      (fx • ContinuousLinearMap.fst ℝ ℝ ℝ + ft • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, t)) :
    HasDerivAt (fun z ↦ f (z, t)) fx x ∧ HasDerivAt (fun s ↦ f (x, s)) ft t :=
  ⟨by simpa [Function.comp_def] using
      hf.comp_hasDerivAt x (HasDerivAt.prodMk (hasDerivAt_id' x) (hasDerivAt_const x t)),
   by simpa [Function.comp_def] using
      hf.comp_hasDerivAt t (HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id' t))⟩

/-- Pointwise exponential upper bounds for the reflected mode `halfLineHeatMode ε (-β) (-z) t`
in the two regimes `β t ≤ z` and `z < β t`. -/
theorem halfLineHeatMode_neg_le_exp {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (β z : ℝ) :
    (β * t ≤ z →
      halfLineHeatMode ε (-β) (-z) t ≤ (1 / 2) * Real.exp (-z ^ 2 / (4 * ε * t))) ∧
    (z < β * t →
      halfLineHeatMode ε (-β) (-z) t ≤ Real.exp (-(β * z - β ^ 2 * t / 2) / (2 * ε))) := by
  rw [halfLineHeatMode_def]; set σ := Real.sqrt (2 * ε * t)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hσ_sq : σ ^ 2 = 2 * ε * t := Real.sq_sqrt (by positivity)
  rw [show ((-β) * t - -z) / σ = (z - β * t) / σ by ring,
    show -((-β) * (-z) - (-β) ^ 2 * t / 2) / (2 * ε) = -(β * z - β ^ 2 * t / 2) / (2 * ε) by ring]
  refine ⟨fun hbt ↦ ?_, fun _ ↦ ?_⟩
  · have hq := gaussianQ_le_half_mul_exp_neg_sq_div_two (div_nonneg (sub_nonneg.mpr hbt) hσ_pos.le)
    have hsum : -(β * z - β ^ 2 * t / 2) / (2 * ε) + -((z - β * t) / σ) ^ 2 / 2 =
        -z ^ 2 / (4 * ε * t) := by rw [div_pow, hσ_sq]; field_simp [hε.ne', ht.ne']; ring
    exact (mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le).trans_eq
      (by rw [← hsum, Real.exp_add]; ring)
  · exact (mul_le_mul_of_nonneg_left (gaussianQ_lt_one _).le (Real.exp_pos _).le).trans_eq
      (mul_one _)

/-- Domination of `halfLineHeatMode ε (-β) (-z) t` by `halfLineHeatKernel ε z t` for
`z ≥ 0`. -/
theorem halfLineHeatMode_neg_bound_nonneg {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t)
    (β : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    halfLineHeatMode ε (-β) (-z) t ≤
      Real.sqrt (4 * Real.pi * ε * t) * Real.exp (β ^ 2 * t / (2 * ε)) *
        halfLineHeatKernel ε z t := by
  have hsqrt_ne : Real.sqrt (4 * Real.pi * ε * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [halfLineHeatKernel_def,
    show Real.sqrt (4 * Real.pi * ε * t) * Real.exp (β ^ 2 * t / (2 * ε)) *
    ((Real.sqrt (4 * Real.pi * ε * t))⁻¹ * Real.exp (-z ^ 2 / (4 * ε * t))) =
    Real.exp (β ^ 2 * t / (2 * ε) + -z ^ 2 / (4 * ε * t)) by
      rw [Real.exp_add]; field_simp [hsqrt_ne]]
  by_cases hbt : β * t ≤ z
  · exact ((halfLineHeatMode_neg_le_exp hε ht β z).1 hbt).trans (by
      rw [Real.exp_add]; exact mul_le_mul_of_nonneg_right
        (le_trans (by norm_num) (Real.one_le_exp (by positivity))) (Real.exp_pos _).le)
  · have hz_lt : z < β * t := lt_of_not_ge hbt
    have hβ_pos : 0 < β := by nlinarith
    have hz_sq : z ^ 2 ≤ (β * t) ^ 2 := (sq_le_sq₀ hz (by positivity)).mpr hz_lt.le
    refine ((halfLineHeatMode_neg_le_exp hε ht β z).2 hz_lt).trans (Real.exp_le_exp.mpr ?_)
    have h1 : -(β * z - β ^ 2 * t / 2) / (2 * ε) ≤ (β ^ 2 * t / 2) / (2 * ε) :=
      div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hβ_pos.le hz]) (by positivity)
    have h2 : -(β * t) ^ 2 / (4 * ε * t) ≤ -z ^ 2 / (4 * ε * t) :=
      div_le_div_of_nonneg_right (neg_le_neg hz_sq) (by positivity)
    have h3 : (β ^ 2 * t / 2) / (2 * ε) = β ^ 2 * t / (2 * ε) + -(β * t) ^ 2 / (4 * ε * t) := by
      field_simp [hε.ne', ht.ne']; ring
    linarith

/-- Uniform domination of `halfLineHeatMode ε (-β) (-(x + y)) t` by `halfLineHeatKernel ε (x + y) t`
on the box `|x| ≤ R`, `y ≥ 0`, `t ∈ [t₁, t₂]`. -/
theorem halfLineHeatMode_neg_bound_box {ε β R t₁ t₂ : ℝ} (hε : 0 < ε) (hR : 0 ≤ R)
    (ht₁ : 0 < t₁) (_ht₁₂ : t₁ ≤ t₂) {x y t : ℝ} (hx : |x| ≤ R) (hy : 0 ≤ y)
    (ht1 : t₁ ≤ t) (ht2 : t ≤ t₂) :
    halfLineHeatMode ε (-β) (-(x + y)) t ≤
      Real.sqrt (4 * Real.pi * ε * t₂) *
        Real.exp ((|β| * (R + |β| * t₂) + β ^ 2 * t₂ / 2) / (2 * ε) +
          (R + |β| * t₂) ^ 2 / (4 * ε * t₁)) *
        halfLineHeatKernel ε (x + y) t := by
  have ht_pos : 0 < t := lt_of_lt_of_le ht₁ ht1
  have ht₂_pos : 0 < t₂ := lt_of_lt_of_le ht_pos ht2
  have hsqrt_le : Real.sqrt (4 * Real.pi * ε * t) ≤ Real.sqrt (4 * Real.pi * ε * t₂) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht2 (by positivity))
  have hsqrt_ne : Real.sqrt (4 * Real.pi * ε * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  set M_arg := (|β| * (R + |β| * t₂) + β ^ 2 * t₂ / 2) / (2 * ε) +
    (R + |β| * t₂) ^ 2 / (4 * ε * t₁)
  suffices hle : halfLineHeatMode ε (-β) (-(x + y)) t ≤
      Real.exp (M_arg + -(x + y) ^ 2 / (4 * ε * t)) by
    rw [halfLineHeatKernel_def]
    calc _ ≤ Real.exp (M_arg + -(x + y) ^ 2 / (4 * ε * t)) := hle
      _ = Real.sqrt (4 * Real.pi * ε * t) * Real.exp M_arg *
            ((Real.sqrt (4 * Real.pi * ε * t))⁻¹ * Real.exp (-(x + y) ^ 2 / (4 * ε * t))) := by
          rw [Real.exp_add]; field_simp [hsqrt_ne]
      _ ≤ _ := by gcongr
  by_cases hbt : β * t ≤ x + y
  · exact ((halfLineHeatMode_neg_le_exp hε ht_pos β (x + y)).1 hbt).trans (by
      rw [Real.exp_add]; exact mul_le_mul_of_nonneg_right
        (le_trans (by norm_num) (Real.one_le_exp (by positivity))) (Real.exp_pos _).le)
  · have hxy_lt : x + y < β * t := lt_of_not_ge hbt
    have hbt_ub : β * t ≤ |β| * t₂ :=
      (by rw [← abs_mul]; exact le_abs_self _ : β * t ≤ |β| * |t|).trans
        (by rw [abs_of_pos ht_pos]; exact mul_le_mul_of_nonneg_left ht2 (abs_nonneg _))
    have hxy_abs : |x + y| ≤ R + |β| * t₂ :=
      abs_le.mpr ⟨by linarith [(abs_le.mp hx).1, mul_nonneg (abs_nonneg β) ht₂_pos.le], by linarith⟩
    have hxy_sq : (x + y) ^ 2 ≤ (R + |β| * t₂) ^ 2 := by
      rw [← sq_abs (x + y)]; exact pow_le_pow_left₀ (abs_nonneg _) hxy_abs 2
    refine ((halfLineHeatMode_neg_le_exp hε ht_pos β (x +
      y)).2 hxy_lt).trans (Real.exp_le_exp.mpr ?_)
    have hbx : -(β * (x + y)) ≤ |β| * (R + |β| * t₂) :=
      (by rw [← abs_mul]; exact neg_le_abs _ : -(β * (x + y)) ≤ |β| * |x + y|).trans
        (mul_le_mul_of_nonneg_left hxy_abs (abs_nonneg _))
    have hbt2 : β ^ 2 * t / 2 ≤ β ^ 2 * t₂ / 2 := by nlinarith [sq_nonneg β]
    have h1 : -(β * (x + y) - β ^ 2 * t / 2) / (2 * ε) ≤
        (|β| * (R + |β| * t₂) + β ^ 2 * t₂ / 2) / (2 * ε) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 : -((R + |β| * t₂) ^ 2 / (4 * ε * t₁)) ≤ -(x + y) ^ 2 / (4 * ε * t) := by
      rw [neg_div]; exact neg_le_neg (by gcongr)
    dsimp only [M_arg]; linarith [h1, h2]

/-! ### 2. Constant-Robin Green's function: positivity, Varadhan bounds, regularity & PDE -/

/-- Strict positivity of the constant-Robin Green's function `constRobinHeatKernel ε β x y t > 0`
for all `ε > 0`, `t > 0`, `β ∈ ℝ`, and `x, y ≥ 0`. -/
theorem constRobinHeatKernel_pos {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (β : ℝ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < constRobinHeatKernel ε β x y t := by
  rw [constRobinHeatKernel_def]
  have hG_le : halfLineHeatKernel ε (x + y) t ≤ halfLineHeatKernel ε (x - y) t := by
    rw [halfLineHeatKernel_def, halfLineHeatKernel_def]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg (by nlinarith)) (by positivity))) (by positivity)
  set σ := Real.sqrt (2 * ε * t)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hσ_sq : σ ^ 2 = 2 * ε * t := Real.sq_sqrt (by positivity)
  set z := (x + y - β * t) / σ; set ξ := (x + y) / σ
  have hm_eq : halfLineHeatMode ε (-β) (-(x + y)) t =
      σ * halfLineHeatKernel ε (x + y) t * millsRatio z := by
    rw [halfLineHeatMode_eq_sqrt_mul_heatKernel_mul_millsRatio hε ht (-β) (-(x + y)),
      halfLineHeatKernel_neg_x]; congr 2; dsimp only [z]; ring
  have hcomb : 2 * halfLineHeatKernel ε (x + y) t + (β / ε) * halfLineHeatMode ε (-β) (-(x + y)) t =
      2 * halfLineHeatKernel ε (x + y) t * (1 - z * millsRatio z + ξ * millsRatio z) := by
    rw [hm_eq, show β / ε = 2 * β * t / σ ^ 2 by rw [hσ_sq]; field_simp [hε.ne', ht.ne']]
    dsimp only [z, ξ]; field_simp [hσ_pos.ne']; ring
  have hfac_pos : 0 < 1 - z * millsRatio z + ξ * millsRatio z := by
    linarith [sub_pos.mpr (mul_millsRatio_lt_one z),
      mul_nonneg (div_nonneg (by linarith) hσ_pos.le : 0 ≤ ξ) (millsRatio_nonneg z)]
  linarith [mul_pos (mul_pos two_pos (halfLineHeatKernel_pos hε ht (x + y))) hfac_pos]

/-- Varadhan upper bound for `constRobinHeatKernel`:
`R_ε^β(x, y, t) ≤ (2 / √(4 π ε t) + |β| / ε) exp(-Q_β(x, y, t) / (2 ε))`. -/
theorem constRobinHeatKernel_upper {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (β : ℝ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    constRobinHeatKernel ε β x y t ≤
      (2 / Real.sqrt (4 * Real.pi * ε * t) + |β| / ε) *
        Real.exp (-constCombinedAction β x y t / (2 * ε)) := by
  rw [constRobinHeatKernel_def]
  have hQ_le_A : constCombinedAction β x y t ≤ interiorAction x y t := by
    rw [constCombinedAction_def]; exact min_le_left _ _
  have hQ_le_B : constCombinedAction β x y t ≤ constBoundaryMinAction β x y t := by
    rw [constCombinedAction_def]; exact min_le_right _ _
  have hA_le_sum : interiorAction x y t ≤ (x + y) ^ 2 / (2 * t) := by
    rw [interiorAction_def]; exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hG1 : halfLineHeatKernel ε (x - y) t ≤
      (Real.sqrt (4 * Real.pi * ε * t))⁻¹ * Real.exp (-constCombinedAction β x y t / (2 * ε)) := by
    rw [halfLineHeatKernel_def, show -(x - y) ^ 2 / (4 * ε * t) = -interiorAction x y t / (2 * ε) by
      rw [interiorAction_def]; ring]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg hQ_le_A) (by positivity))) (by positivity)
  have hex_sum : Real.exp (-(x + y) ^ 2 / (4 * ε * t)) ≤
      Real.exp (-constCombinedAction β x y t / (2 * ε)) := by
    rw [show -(x + y) ^ 2 / (4 * ε * t) = -((x + y) ^ 2 / (2 * t)) / (2 * ε) by ring]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (neg_le_neg (hQ_le_A.trans hA_le_sum)) (by positivity))
  have hG2 : halfLineHeatKernel ε (x + y) t ≤
      (Real.sqrt (4 * Real.pi * ε * t))⁻¹ * Real.exp (-constCombinedAction β x y t / (2 * ε)) := by
    rw [halfLineHeatKernel_def]; exact mul_le_mul_of_nonneg_left hex_sum (by positivity)
  have hM : (β / ε) * halfLineHeatMode ε (-β) (-(x + y)) t ≤
      (|β| / ε) * Real.exp (-constCombinedAction β x y t / (2 * ε)) := by
    rcases le_or_gt β 0 with hβ | hβ
    · exact (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hβ hε.le)
        (halfLineHeatMode_nonneg _ _ _ _)).trans
        (mul_nonneg (div_nonneg (abs_nonneg _) hε.le) (Real.exp_pos _).le)
    · rw [abs_of_pos hβ]; refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hβ.le hε.le)
      by_cases hlt : x + y < β * t
      · have hB_eq : constBoundaryMinAction β x y t = β * (x + y) - β ^ 2 * t / 2 := by
          rw [constBoundaryMinAction_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hβ, hlt⟩ h]
        exact ((halfLineHeatMode_neg_le_exp hε ht β (x + y)).2 hlt).trans
          (Real.exp_le_exp.mpr (by rw [← hB_eq]; gcongr))
      · have h1 := (halfLineHeatMode_neg_le_exp hε ht β (x + y)).1 (not_lt.mp hlt)
        nlinarith [Real.exp_pos (-constCombinedAction β x y t / (2 * ε))]
  exact (add_le_add (add_le_add hG1 hG2) hM).trans_eq (by ring)

private theorem one_sub_mul_millsRatio_lower (z : ℝ) :
    (Real.pi * (z ^ 2 + 1))⁻¹ ≤ 1 - z * millsRatio z := by
  rcases le_or_gt z 0 with hz | hz
  · exact (inv_le_one_of_one_le₀ (by nlinarith [Real.two_le_pi, sq_nonneg z])).trans
      (by linarith [mul_nonpos_of_nonpos_of_nonneg hz (millsRatio_nonneg z)])
  · set s := Real.sqrt (z ^ 2 + 8 / Real.pi)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hs_sq : s ^ 2 = z ^ 2 + 8 / Real.pi := Real.sq_sqrt (by positivity)
    have hzs_pos : 0 < z + s := by positivity
    have hm1 : z * millsRatio z < 2 * z / (z + s) :=
      (mul_lt_mul_of_pos_left (millsRatio_lt_mitrinovic hz) hz).trans_eq (by ring)
    have hid : 1 - 2 * z / (z + s) = (8 / Real.pi) / (z + s) ^ 2 := by
      rw [one_sub_div hzs_pos.ne', div_eq_div_iff hzs_pos.ne' (pow_ne_zero 2 hzs_pos.ne')]
      linear_combination (z + s) * hs_sq
    have hden : (z + s) ^ 2 ≤ 8 * (z ^ 2 + 1) := by
      have hsq2 : (z + s) ^ 2 ≤ 2 * (z ^ 2 + s ^ 2) := by nlinarith [sq_nonneg (z - s)]
      have hpi : 8 / Real.pi ≤ 4 := (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.two_le_pi])
      linarith [hs_sq, sq_nonneg z]
    have h2 : (Real.pi * (z ^ 2 + 1))⁻¹ ≤ (8 / Real.pi) / (z + s) ^ 2 := by
      rw [show (Real.pi * (z ^ 2 + 1))⁻¹ = (8 / Real.pi) / (8 * (z ^ 2 + 1)) by
        field_simp [Real.pi_pos.ne', (by positivity : z ^ 2 + 1 ≠ 0)]]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    linarith

private theorem constRobinHeatKernel_lower_interior {β Δt R' ε x y : ℝ} (hΔt : 0 < Δt)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hx0 : 0 ≤ x) (hxR : x ≤ R') (hy0 : 0 ≤ y) (hyR : y ≤ R') :
    let c₁ : ℝ := (Real.pi * ((2 * R' + |β| * Δt) ^ 2 / (2 * Δt) + 1))⁻¹
    2 * c₁ * ε * halfLineHeatKernel ε (x - y) Δt ≤ constRobinHeatKernel ε β x y Δt := by
  intro c₁
  have hc₁_lt : 2 * c₁ < 1 := by
    have hge1 : 1 ≤ (2 * R' + |β| * Δt) ^ 2 / (2 * Δt) + 1 := by
      linarith [show 0 ≤ (2 * R' + |β| * Δt) ^ 2 / (2 * Δt) by positivity]
    have hden : 3 < Real.pi * ((2 * R' + |β| * Δt) ^ 2 / (2 * Δt) + 1) := by
      nlinarith [Real.pi_gt_three]
    have hinv : c₁ < 1 / 3 := by
      dsimp only [c₁]; rw [← one_div, div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  have hG_le : halfLineHeatKernel ε (x + y) Δt ≤ halfLineHeatKernel ε (x - y) Δt := by
    rw [halfLineHeatKernel_def, halfLineHeatKernel_def]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg (by nlinarith)) (by positivity))) (by positivity)
  set σ := Real.sqrt (2 * ε * Δt)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hσ_sq : σ ^ 2 = 2 * ε * Δt := Real.sq_sqrt (by positivity)
  set z := (x + y - β * Δt) / σ; set ξ := (x + y) / σ
  have hm_eq : halfLineHeatMode ε (-β) (-(x + y)) Δt =
      σ * halfLineHeatKernel ε (x + y) Δt * millsRatio z := by
    rw [halfLineHeatMode_eq_sqrt_mul_heatKernel_mul_millsRatio hε0 hΔt (-β) (-(x + y)),
      halfLineHeatKernel_neg_x]; congr 2; dsimp only [z]; ring
  have hcomb : 2 * halfLineHeatKernel ε (x + y) Δt + (β / ε) * halfLineHeatMode ε (-β) (-(x +
    y)) Δt =
      2 * halfLineHeatKernel ε (x + y) Δt * (1 - z * millsRatio z + ξ * millsRatio z) := by
    rw [hm_eq, show β / ε = 2 * β * Δt / σ ^ 2 by rw [hσ_sq]; field_simp [hε0.ne', hΔt.ne']]
    dsimp only [z, ξ]; field_simp [hσ_pos.ne']; ring
  have hz_bd : z ^ 2 + 1 ≤ ((2 * R' + |β| * Δt) ^ 2 / (2 * Δt) + 1) / ε := by
    have habs : |x + y - β * Δt| ≤ 2 * R' + |β| * Δt := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (add_nonneg hx0 hy0), abs_mul, abs_of_pos hΔt]; linarith
    have hsq : (x + y - β * Δt) ^ 2 ≤ (2 * R' + |β| * Δt) ^ 2 := by
      rw [← sq_abs (x + y - β * Δt)]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hz2 : z ^ 2 ≤ ((2 * R' + |β| * Δt) ^ 2 / (2 * Δt)) / ε := by
      dsimp only [z]; rw [div_pow, hσ_sq, show ((2 * R' + |β| * Δt) ^ 2 / (2 * Δt)) / ε =
        (2 * R' + |β| * Δt) ^ 2 / (2 * ε * Δt) by field_simp [hε0.ne', hΔt.ne']]
      exact div_le_div_of_nonneg_right hsq (by positivity)
    linarith [(one_le_div hε0).mpr hε1.le, show ((2 * R' + |β| * Δt) ^ 2 / (2 * Δt) + 1) / ε =
      ((2 * R' + |β| * Δt) ^ 2 / (2 * Δt)) / ε + 1 / ε by ring]
  have hlb : c₁ * ε ≤ (Real.pi * (z ^ 2 + 1))⁻¹ := by
    dsimp only [c₁]; rw [← div_eq_inv_mul, div_le_iff₀ (by positivity), mul_comm _ (Real.pi * _),
      ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have hm := mul_le_mul_of_nonneg_left hz_bd Real.pi_pos.le
    rw [← mul_div_assoc] at hm; linarith [(le_div_iff₀ hε0).mp hm]
  have hc₁_lb : c₁ * ε ≤ 1 - z * millsRatio z + ξ * millsRatio z := by
    linarith [hlb, one_sub_mul_millsRatio_lower z,
      mul_nonneg (div_nonneg (by linarith) hσ_pos.le : 0 ≤ ξ) (millsRatio_nonneg z)]
  have hG_pos : 0 < halfLineHeatKernel ε (x + y) Δt := halfLineHeatKernel_pos hε0 hΔt (x + y)
  have hp_lt : 2 * c₁ * ε < 1 := by nlinarith
  have hA : 2 * c₁ * ε * (halfLineHeatKernel ε (x - y) Δt - halfLineHeatKernel ε (x + y) Δt) ≤
      halfLineHeatKernel ε (x - y) Δt - halfLineHeatKernel ε (x + y) Δt := by
    nlinarith [sub_nonneg.mpr hG_le]
  have hB : 2 * c₁ * ε * halfLineHeatKernel ε (x + y) Δt ≤
      2 * halfLineHeatKernel ε (x + y) Δt * (1 - z * millsRatio z + ξ * millsRatio z) :=
    (by ring : _ = 2 * (halfLineHeatKernel ε (x + y) Δt * (c₁ * ε))).trans_le
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc₁_lb hG_pos.le) two_pos.le).trans_eq
        (by ring))
  have hsplit : halfLineHeatKernel ε (x - y) Δt + halfLineHeatKernel ε (x + y) Δt +
      (β / ε) * halfLineHeatMode ε (-β) (-(x + y)) Δt =
      (halfLineHeatKernel ε (x - y) Δt - halfLineHeatKernel ε (x + y) Δt) +
        (2 * halfLineHeatKernel ε (x + y) Δt + (β / ε) * halfLineHeatMode ε (-β) (-(x +
          y)) Δt) := by
    ring
  rw [constRobinHeatKernel_def, hsplit, hcomb]; linarith [hA, hB]

/-- Varadhan lower bound for `constRobinHeatKernel`: on any compact `[0, R']^2`,
`c ε exp(-Q_β(x, y, Δt) / (2 ε)) ≤ R_ε^β(x, y, Δt)` uniformly for `ε ∈ (0, 1)`. -/
theorem constRobinHeatKernel_lower (β : ℝ) {Δt R' : ℝ} (hΔt : 0 < Δt) (hR' : 0 < R') :
    ∃ c > 0, ∀ ε ∈ Ioo 0 1, ∀ x ∈ Icc 0 R', ∀ y ∈ Icc 0 R',
      c * ε * Real.exp (-constCombinedAction β x y Δt / (2 * ε)) ≤
        constRobinHeatKernel ε β x y Δt := by
  set c₁ : ℝ := (Real.pi * ((2 * R' + |β| * Δt) ^ 2 / (2 * Δt) + 1))⁻¹
  set c₂ : ℝ := if 0 < β then min (Real.sqrt (4 * Real.pi * Δt))⁻¹ (β / 2) else 1
  have hc₂_pos : 0 < c₂ := by
    dsimp only [c₂]; split_ifs with hβ
    · exact lt_min (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (by positivity)
    · exact zero_lt_one
  set c : ℝ := min (2 * c₁ * (Real.sqrt (4 * Real.pi * Δt))⁻¹) c₂
  refine ⟨c, lt_min (mul_pos (mul_pos two_pos (by positivity))
    (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))) hc₂_pos,
    fun ε ⟨hε0, hε1⟩ x ⟨hx0, hxR⟩ y ⟨hy0, hyR⟩ ↦ ?_⟩
  have hsqrt_ge : (Real.sqrt (4 * Real.pi * Δt))⁻¹ ≤ (Real.sqrt (4 * Real.pi * ε * Δt))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (by nlinarith [mul_pos Real.pi_pos hΔt]))
  by_cases hcase : 0 < β ∧ x + y < β * Δt
  · obtain ⟨hβ, hlt⟩ := hcase
    have hc₂_eq : c₂ = min (Real.sqrt (4 * Real.pi * Δt))⁻¹ (β / 2) := by
      dsimp only [c₂]; exact ite_eq_left_iff.mpr fun h ↦ absurd hβ h
    have hc_le_s : c ≤ (Real.sqrt (4 * Real.pi * Δt))⁻¹ :=
      (min_le_right _ _).trans (hc₂_eq ▸ min_le_left _ _)
    have hc_le_β : c ≤ β / 2 := (min_le_right _ _).trans (hc₂_eq ▸ min_le_right _ _)
    have hG1_pos := halfLineHeatKernel_pos hε0 hΔt (x - y)
    have hG2_pos := halfLineHeatKernel_pos hε0 hΔt (x + y)
    have hM_pos : 0 < (β / ε) * halfLineHeatMode ε (-β) (-(x + y)) Δt :=
      mul_pos (div_pos hβ hε0) (halfLineHeatMode_pos _ _ _ _)
    rw [constRobinHeatKernel_def]
    rcases le_total (interiorAction x y Δt) (constBoundaryMinAction β x y Δt) with hAB | hBA
    · have hQ_eq : constCombinedAction β x y Δt = interiorAction x y Δt := by
        rw [constCombinedAction_def, min_eq_left hAB]
      have hcε : c * ε ≤ (Real.sqrt (4 * Real.pi * ε * Δt))⁻¹ :=
        (mul_le_mul hc_le_s hε1.le hε0.le (by positivity)).trans ((mul_one _).trans_le hsqrt_ge)
      have h1 : c * ε * Real.exp (-constCombinedAction β x y Δt / (2 * ε)) ≤
          halfLineHeatKernel ε (x - y) Δt := by
        rw [hQ_eq, interiorAction_def, halfLineHeatKernel_def,
          show -((x - y) ^ 2 / (2 * Δt)) / (2 * ε) = -(x - y) ^ 2 / (4 * ε * Δt) by ring]
        exact mul_le_mul_of_nonneg_right hcε (Real.exp_pos _).le
      linarith
    · have hQ_eq : constCombinedAction β x y Δt = constBoundaryMinAction β x y Δt := by
        rw [constCombinedAction_def, min_eq_right hBA]
      have hB_eq : constBoundaryMinAction β x y Δt = β * (x + y) - β ^ 2 * Δt / 2 := by
        rw [constBoundaryMinAction_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hβ, hlt⟩ h]
      have hq_gt : 1 / 2 < gaussianQ (((-β) * Δt - -(x + y)) / Real.sqrt (2 * ε * Δt)) :=
        half_lt_gaussianQ_of_neg
          (div_neg_of_neg_of_pos (by linarith) (Real.sqrt_pos.mpr (by positivity)))
      have hcε : c * ε ≤ (β / ε) * (1 / 2) := by
        have hε_inv : ε ≤ ε⁻¹ := by rw [← one_div, le_div_iff₀ hε0]; nlinarith
        exact ((mul_le_mul_of_nonneg_right hc_le_β hε0.le).trans
          (mul_le_mul_of_nonneg_left hε_inv (by positivity))).trans_eq (by ring)
      have hexp_eq : -constCombinedAction β x y Δt / (2 * ε) =
          -((-β) * (-(x + y)) - (-β) ^ 2 * Δt / 2) / (2 * ε) := by rw [hQ_eq, hB_eq]; ring
      have h1 : c * ε * Real.exp (-constCombinedAction β x y Δt / (2 * ε)) ≤
          (β / ε) * halfLineHeatMode ε (-β) (-(x + y)) Δt := by
        rw [halfLineHeatMode_def, ← hexp_eq]
        calc _ ≤ (β / ε) * (1 / 2) * Real.exp (-constCombinedAction β x y Δt / (2 * ε)) :=
              mul_le_mul_of_nonneg_right hcε (Real.exp_pos _).le
          _ ≤ (β / ε) * (gaussianQ (((-β) * Δt - -(x + y)) / Real.sqrt (2 * ε * Δt)) *
                Real.exp (-constCombinedAction β x y Δt / (2 * ε))) := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hq_gt.le (Real.exp_pos _).le) (div_nonneg hβ.le hε0.le)
          _ = _ := by ring
      linarith
  · have hB_eq : constBoundaryMinAction β x y Δt = (x + y) ^ 2 / (2 * Δt) := by
      rw [constBoundaryMinAction_def, ite_eq_right_iff.mpr fun h ↦ absurd h hcase]
    have hAB : interiorAction x y Δt ≤ constBoundaryMinAction β x y Δt := by
      rw [interiorAction_def,
        hB_eq]; exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have hQ_eq : constCombinedAction β x y Δt = interiorAction x y Δt := by
      rw [constCombinedAction_def, min_eq_left hAB]
    refine le_trans ?_ (constRobinHeatKernel_lower_interior (β := β) hΔt hε0 hε1 hx0 hxR hy0 hyR)
    have h1 : c * ε * Real.exp (-constCombinedAction β x y Δt / (2 * ε)) ≤
        2 * c₁ * ε *
          ((Real.sqrt (4 * Real.pi * Δt))⁻¹ * Real.exp (-(x - y) ^ 2 / (4 * ε * Δt))) := by
      rw [hQ_eq, interiorAction_def, show -((x - y) ^ 2 / (2 * Δt)) / (2 * ε) =
        -(x - y) ^ 2 / (4 * ε * Δt) by ring]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hε0.le)
        (Real.exp_pos _).le).trans_eq (by ring)
    have h2 : 2 * c₁ * ε *
          ((Real.sqrt (4 * Real.pi * Δt))⁻¹ * Real.exp (-(x - y) ^ 2 / (4 * ε * Δt))) ≤
        2 * c₁ * ε * halfLineHeatKernel ε (x - y) Δt := by
      rw [halfLineHeatKernel_def]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt_ge (Real.exp_pos _).le)
        (by positivity)
    exact h1.trans h2

/-- Smoothness (`ContDiffOn ℝ 3` on `univ ×ˢ Ioi 0`), classical heat equation `∂_t R = ε ∂_{xx} R`,
and exact Robin boundary condition `2 ε R_x(0, y, t) + β R(0, y, t) = 0` for
`constRobinHeatKernel`. -/
theorem constRobinHeatKernel_smooth_heat_robin {ε : ℝ} (hε : 0 < ε) (β y : ℝ) :
    ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ constRobinHeatKernel ε β p.1 y p.2) (univ ×ˢ Ioi 0) ∧
    (∀ x : ℝ, ∀ t > 0,
      HasDerivAt (fun s ↦ constRobinHeatKernel ε β x y s)
        (deriv (fun s ↦ constRobinHeatKernel ε β x y s) t) t ∧
      HasDerivAt (fun z ↦ constRobinHeatKernel ε β z y t)
        (deriv (fun z ↦ constRobinHeatKernel ε β z y t) x) x ∧
      HasDerivAt (fun z ↦ deriv (fun w ↦ constRobinHeatKernel ε β w y t) z)
        (deriv (fun z ↦ deriv (fun w ↦ constRobinHeatKernel ε β w y t) z) x) x ∧
      deriv (fun s ↦ constRobinHeatKernel ε β x y s) t =
        ε * deriv (fun z ↦ deriv (fun w ↦ constRobinHeatKernel ε β w y t) z) x) ∧
    (∀ t > 0,
      2 * ε * deriv (fun z ↦ constRobinHeatKernel ε β z y t) 0 +
        β * constRobinHeatKernel ε β 0 y t = 0) := by
  have hc3_ker : ∀ sgn : ℝ,
      ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ halfLineHeatKernel ε (p.1 + sgn * y) p.2)
        (univ ×ˢ Ioi 0) := by
    intro sgn p ⟨_, ht⟩; rw [mem_Ioi] at ht
    have hrad : 0 < 4 * Real.pi * ε * p.2 := by positivity
    rw [show (fun q : ℝ × ℝ ↦ halfLineHeatKernel ε (q.1 + sgn * y) q.2) = fun q ↦
      (Real.sqrt (4 * Real.pi * ε * q.2))⁻¹ * Real.exp (-(q.1 + sgn * y) ^ 2 / (4 * ε * q.2)) from
      funext fun q ↦ halfLineHeatKernel_def ε _ q.2]
    exact ((((contDiff_const.mul contDiff_snd).contDiffAt.sqrt hrad.ne').inv
      (Real.sqrt_pos.mpr hrad).ne').mul (Real.contDiff_exp.contDiffAt.comp p
      (((contDiff_fst.add contDiff_const).pow 2).neg.contDiffAt.div
        (contDiff_const.mul contDiff_snd).contDiffAt (by positivity)))).contDiffWithinAt
  have hc3_mode :
      ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ halfLineHeatMode ε (-β) (-(p.1 + y)) p.2)
        (univ ×ˢ Ioi 0) := by
    intro p ⟨_, ht⟩; rw [mem_Ioi] at ht
    have hrad : 0 < 2 * ε * p.2 := by positivity
    rw [show (fun q : ℝ × ℝ ↦ halfLineHeatMode ε (-β) (-(q.1 + y)) q.2) = fun q ↦
      Real.exp (-((-β) * (-(q.1 + y)) - (-β) ^ 2 * q.2 / 2) / (2 * ε)) *
        gaussianQ (((-β) * q.2 - -(q.1 + y)) / Real.sqrt (2 * ε * q.2)) from
      funext fun q ↦ halfLineHeatMode_def ε (-β) (-(q.1 + y)) q.2]
    exact (((((contDiff_const.mul (contDiff_fst.add contDiff_const).neg).sub
      ((contDiff_const.mul contDiff_snd).div_const 2)).neg).div_const (2 * ε)).exp.contDiffAt.mul
      ((contDiff_gaussianQ (n := 3)).contDiffAt.comp p (((contDiff_const.mul contDiff_snd).sub
        (contDiff_fst.add contDiff_const).neg).contDiffAt.div
        ((contDiff_const.mul contDiff_snd).contDiffAt.sqrt hrad.ne')
        (Real.sqrt_pos.mpr hrad).ne'))).contDiffWithinAt
  have hc3 :
      ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ constRobinHeatKernel ε β p.1 y p.2) (univ ×ˢ Ioi 0) := by
    rw [show (fun p : ℝ × ℝ ↦ constRobinHeatKernel ε β p.1 y p.2) = fun p ↦
      halfLineHeatKernel ε (p.1 + (-1) * y) p.2 + halfLineHeatKernel ε (p.1 + 1 * y) p.2 +
        (β / ε) * halfLineHeatMode ε (-β) (-(p.1 + y)) p.2 from by
      ext ⟨x, t⟩; rw [constRobinHeatKernel_def, show x + (-1) * y = x - y by ring, one_mul]]
    exact ((hc3_ker (-1)).add (hc3_ker 1)).add (contDiffOn_const.mul hc3_mode)
  have hd_ker : ∀ t > 0, ∀ z sgn : ℝ, HasDerivAt (fun w ↦ halfLineHeatKernel ε (w + sgn * y) t)
      (-((z + sgn * y) / (2 * ε * t)) * halfLineHeatKernel ε (z + sgn * y) t) z :=
        fun t ht z sgn ↦ by
    simpa [Function.comp_def] using (hasDerivAt_halfLineHeatKernel_all hε ht (z + sgn * y)).1.comp
      z ((hasDerivAt_id' z).add_const (sgn * y))
  have hd_mode : ∀ t > 0, ∀ z : ℝ, HasDerivAt (fun w ↦ halfLineHeatMode ε (-β) (-(w + y)) t)
      (((-β) / (2 * ε)) * halfLineHeatMode ε (-β) (-(z + y)) t -
        halfLineHeatKernel ε (z + y) t) z := fun t ht z ↦ by
    simpa [Function.comp_def] using
      (hasDerivAt_halfLineHeatMode_x hε ht (-β) (z + y)).2.comp z ((hasDerivAt_id' z).add_const y)
  have hd_x_fn : ∀ t > 0, ∀ z : ℝ, HasDerivAt (fun w ↦ constRobinHeatKernel ε β w y t)
      (-((z - y) / (2 * ε * t)) * halfLineHeatKernel ε (z - y) t -
        ((z + y) / (2 * ε * t)) * halfLineHeatKernel ε (z + y) t +
        (β / ε) * (((-β) / (2 * ε)) * halfLineHeatMode ε (-β) (-(z + y)) t -
          halfLineHeatKernel ε (z + y) t)) z := fun t ht z ↦ by
    have h1 : HasDerivAt (fun w ↦ halfLineHeatKernel ε (w - y) t)
        (-((z - y) / (2 * ε * t)) * halfLineHeatKernel ε (z - y) t) z := by
      simpa [sub_eq_add_neg] using hd_ker t ht z (-1)
    have h2 : HasDerivAt (fun w ↦ halfLineHeatKernel ε (w + y) t)
        (-((z + y) / (2 * ε * t)) * halfLineHeatKernel ε (z + y) t) z := by
      simpa [one_mul] using hd_ker t ht z 1
    rw [show (fun w ↦ constRobinHeatKernel ε β w y t) = fun w ↦
      halfLineHeatKernel ε (w - y) t + halfLineHeatKernel ε (w + y) t +
        (β / ε) * halfLineHeatMode ε (-β) (-(w + y)) t from
      funext fun w ↦ constRobinHeatKernel_def ε β w y t]
    exact ((h1.fun_add h2).fun_add ((hd_mode t ht z).const_mul (β / ε))).congr_deriv (by ring)
  refine ⟨hc3, fun x t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h_sub_t := (((hasDerivAt_halfLineHeatKernel_all hε ht (x - y)).2.2.fun_add
      (hasDerivAt_halfLineHeatKernel_all hε ht (x + y)).2.2).fun_add
      (((halfLineHeatMode_heat_eq hε ht (-β) (x +
        y)).2.2.2).const_mul (β / ε))).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ constRobinHeatKernel_def ε β x y s)
    have hd1 : HasDerivAt (fun w ↦ halfLineHeatKernel ε (w - y) t)
        (-((x - y) / (2 * ε * t)) * halfLineHeatKernel ε (x - y) t) x := by
      simpa [sub_eq_add_neg] using hd_ker t ht x (-1)
    have hd2 : HasDerivAt (fun w ↦ halfLineHeatKernel ε (w + y) t)
        (-((x + y) / (2 * ε * t)) * halfLineHeatKernel ε (x + y) t) x := by
      simpa [one_mul] using hd_ker t ht x 1
    have hl1 : HasDerivAt (fun z ↦ -((z - y) / (2 * ε * t))) (-(1 / (2 * ε * t))) x := by
      convert (((hasDerivAt_id' x).sub_const y).div_const (2 * ε * t)).neg using 1
    have hl2 : HasDerivAt (fun z ↦ ((z + y) / (2 * ε * t))) (1 / (2 * ε * t)) x := by
      convert ((hasDerivAt_id' x).add_const y).div_const (2 * ε * t) using 1
    have h_xx := (((hl1.fun_mul hd1).fun_sub (hl2.fun_mul hd2)).fun_add
      ((((hd_mode t ht x).const_mul ((-β) / (2 * ε))).fun_sub hd2).const_mul
        (β / ε))).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ (hd_x_fn t ht z).deriv)
    have hpde : deriv (fun s ↦ constRobinHeatKernel ε β x y s) t =
        ε * deriv (fun z ↦ deriv (fun w ↦ constRobinHeatKernel ε β w y t) z) x := by
      rw [h_sub_t.deriv, h_xx.deriv]; field_simp [hε.ne', ht.ne']; ring
    exact ⟨h_sub_t.deriv ▸ h_sub_t, (hd_x_fn t ht x).deriv ▸ hd_x_fn t ht x,
      h_xx.deriv ▸ h_xx, hpde⟩
  · rw [(hd_x_fn t ht 0).deriv, constRobinHeatKernel_def]
    simp only [zero_sub, zero_add, halfLineHeatKernel_neg_x]; field_simp [hε.ne', ht.ne']; ring

end Papers.arxiv_2408_08748
