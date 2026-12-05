module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul G. Beckman, Michael O’Neil, "A
   Nonuniform Fast Hankel Transform", arXiv:2411.09583, https://arxiv.org/abs/2411.09583, DOI:
   https://doi.org/10.1137/25m1796758. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.HankelTransform
public import PaperLib.Analysis.Fourier.RadialBessel
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto

import PaperLib.Analysis.SpecialFunctions.BesselApproximation.SiegelBound
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polar Fourier–Hankel Transforms, Worst-Case Area Analysis, and Unit-Disk Quadratures

This module formalizes the motivating 2D polar Fourier–Hankel identities, the worst-case
space-frequency area maximizer for exponentially distributed nodes, and the `d`-dimensional radial
Fourier transform and unit-disk Gauss–Legendre / polar trapezoidal discretizations (with `ℕ+`
angular node counts, zero-frequency exactness, and circle-by-circle trapezoidal convergence),
together with counterexample witnesses for the angular-mode phase/sign and quadrature normalization,
all proved under standard Lean axioms.

## Source correspondence

* `src/intro.tex` (lines 25–77: `eq:ftpolar`, `eq:HT`, `eq:FB-integral` and its repaired sign
  and angular phase factor).
* `src/results.tex` (lines 66–84: exponential-node worst-case area maximizer; lines 162–201:
  `eq:radial-fourier`, unit-disk specialization, Gauss–Legendre / 2D polar quadratures, and their
  `4 π²` normalization mismatch) of `arXiv:2411.09583`.
-/

namespace Papers.arxiv_2411_09583

open MeasureTheory Real Complex
open scoped InnerProductSpace

public section

/-! ## 2D Polar Fourier Transform and Angular Modes -/

/-- Polar-coordinate representation of the 2D Fourier transform normalized by `(4 π²)⁻¹`. -/
theorem fourierPhys2D_polar {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : Integrable f volume)
    (ω α : ℝ) :
    (4 * (Real.pi : ℂ) ^ 2)⁻¹ * MeasureTheory.fourierPhys2D f (MeasureTheory.polarVec2D ω α) =
      (4 * (Real.pi : ℂ) ^ 2)⁻¹ *
        ∫ r in Set.Ioi (0 : ℝ), (r : ℂ) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (-Complex.I * ((ω * r * Real.cos (α - θ) : ℝ) : ℂ)) *
              f (MeasureTheory.polarVec2D r θ) := by
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (-Complex.I * (⟪x, MeasureTheory.polarVec2D ω α⟫_ℝ : ℂ)) * f x) volume := by
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (-Complex.I * (⟪x, MeasureTheory.polarVec2D ω α⟫_ℝ : ℂ)) := by fun_prop
    refine Integrable.bdd_mul (c := 1) hf hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [show -Complex.I * (⟪x, MeasureTheory.polarVec2D ω α⟫_ℝ : ℂ) =
        ((-⟪x, MeasureTheory.polarVec2D ω α⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  congr 1
  rw [MeasureTheory.fourierPhys2D_def,
    MeasureTheory.integral_eq_polar_euclideanFinTwo_zero_two_pi hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  rw [Complex.real_smul]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [MeasureTheory.inner_polarVec2D, mul_comm r ω, ← Real.cos_neg (θ - α), neg_sub]

/-- Repaired 2D Fourier transform of an angular mode `W(r, θ) = g(r) e^{i ν θ}` with the
`(4 π²)⁻¹` normalization, including both the `(-i)^ν` factor and the angular phase `e^{i ν α}`. -/
theorem fourierPhys2D_angularMode_scaled {ν : ℤ} {g : ℝ → ℂ}
    {W : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hW : ∀ r > 0, ∀ θ,
      W (MeasureTheory.polarVec2D r θ) = g r * Complex.exp (Complex.I * (ν : ℂ) * (θ : ℂ)))
    (hint : Integrable W volume) (ω α : ℝ) :
    (4 * (Real.pi : ℂ) ^ 2)⁻¹ * MeasureTheory.fourierPhys2D W (MeasureTheory.polarVec2D ω α) =
      (-Complex.I) ^ ν * Complex.exp (Complex.I * (ν : ℂ) * (α : ℂ)) *
        (2 * (Real.pi : ℂ))⁻¹ * MeasureTheory.hankelTransform ν g ω := by
  rw [MeasureTheory.fourierPhys2D_angularMode hW hint ω α]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]
  norm_num

/-- Radial (`ν = 0`) specialization of the 2D polar Fourier transform to the zeroth-order
Hankel transform. -/
theorem fourierPhys2D_radial_eq_hankelTransform {g : ℝ → ℂ}
    {W : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hW : ∀ r > 0, ∀ θ, W (MeasureTheory.polarVec2D r θ) = g r)
    (hint : Integrable W volume) (ω α : ℝ) :
    (4 * (Real.pi : ℂ) ^ 2)⁻¹ * MeasureTheory.fourierPhys2D W (MeasureTheory.polarVec2D ω α) =
      (2 * (Real.pi : ℂ))⁻¹ * MeasureTheory.hankelTransform 0 g ω := by
  have hW0 : ∀ r > 0, ∀ θ,
      W (MeasureTheory.polarVec2D r θ) =
        g r * Complex.exp (Complex.I * ((0 : ℤ) : ℂ) * (θ : ℂ)) := by
    intro r hr θ
    simp [hW r hr θ]
  simpa using fourierPhys2D_angularMode_scaled hW0 hint ω α

/-- Compactly supported first angular mode `1_{(0, 1]}(r) e^{i θ}` on `ℝ²`, used as a concrete
integrable witness for the angular-mode Fourier transform counterexample. -/
noncomputable def unitDiskAngularModeOne (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  if 0 < ‖x‖ ∧ ‖x‖ ≤ 1 then
    ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) / (‖x‖ : ℂ)
  else 0

theorem unitDiskAngularModeOne_def :
    unitDiskAngularModeOne = fun x : EuclideanSpace ℝ (Fin 2) ↦
      if 0 < ‖x‖ ∧ ‖x‖ ≤ 1 then
        ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) / (‖x‖ : ℂ)
      else 0 := by rfl

@[simp]
theorem unitDiskAngularModeOne_apply (x : EuclideanSpace ℝ (Fin 2)) :
    unitDiskAngularModeOne x =
      if 0 < ‖x‖ ∧ ‖x‖ ≤ 1 then
        ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) / (‖x‖ : ℂ)
      else 0 := by rfl

/-- Polar representation of `unitDiskAngularModeOne` for positive radius `r > 0`. -/
theorem unitDiskAngularModeOne_polar {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    unitDiskAngularModeOne (MeasureTheory.polarVec2D r θ) =
      (if r ≤ 1 then (1 : ℂ) else 0) *
        Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (θ : ℂ)) := by
  rw [unitDiskAngularModeOne_apply, MeasureTheory.norm_polarVec2D_of_nonneg hr.le,
    MeasureTheory.polarVec2D_apply_zero, MeasureTheory.polarVec2D_apply_one]
  by_cases h1 : r ≤ 1
  · have hcond : 0 < r ∧ r ≤ 1 := ⟨hr, h1⟩
    simp only [hcond, and_self, ↓reduceIte, one_mul]
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hexp : Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (θ : ℂ)) =
        (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
      rw [show Complex.I * ((1 : ℤ) : ℂ) * (θ : ℂ) = (θ : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      ring
    rw [hexp]
    push_cast
    field_simp [hrC]
  · simp [h1]

/-- `unitDiskAngularModeOne` is integrable on `ℝ²`. -/
theorem integrable_unitDiskAngularModeOne : Integrable unitDiskAngularModeOne volume := by
  rw [MeasureTheory.integrable_angularMode_iff (n := 1)
    (g := fun r : ℝ ↦ if r ≤ 1 then (1 : ℂ) else 0)
    (fun r hr θ ↦ unitDiskAngularModeOne_polar hr θ)]
  have heq : Set.EqOn (fun r : ℝ ↦ (if r ≤ 1 then (1 : ℂ) else 0) * (r : ℂ))
      ((Set.Ioc (0 : ℝ) 1).indicator (fun r : ℝ ↦ (r : ℂ))) (Set.Ioi (0 : ℝ)) := by
    intro r hr
    simp only [Set.mem_Ioi] at hr
    by_cases h1 : r ≤ 1
    · simp [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hr, h1⟩), h1]
    · simp [h1]
  refine IntegrableOn.congr_fun ?_ heq.symm measurableSet_Ioi
  have hint : IntegrableOn (fun r : ℝ ↦ (r : ℂ)) (Set.Ioc (0 : ℝ) 1) volume :=
    (Complex.continuous_ofReal.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  exact (integrable_indicator_iff measurableSet_Ioc).mpr hint |>.integrableOn

private lemma integral_besselJ_one_mul_pos :
    0 < ∫ r in (0 : ℝ)..1, Real.besselJ 1 r * r := by
  have hcont : ContinuousOn (fun r : ℝ ↦ Real.besselJ 1 r * r) (Set.Icc 0 1) := by
    have h1 : Continuous (Real.besselJ (1 : ℤ)) := Real.continuous_besselJ_int 1
    exact ((by simpa using h1 : Continuous (Real.besselJ 1)).mul continuous_id).continuousOn
  refine intervalIntegral.integral_pos zero_lt_one hcont ?_ ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  · intro r hr
    have hle : r ≤ Real.sqrt (1 * (1 + 2)) := by
      have hsq : (1 : ℝ) ≤ Real.sqrt (1 * (1 + 2)) := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]
        norm_num
      exact hr.2.trans hsq
    have hpos : 0 < Real.besselJ 1 r :=
      Real.besselJ_pos_of_le_sqrt_mul_add_two zero_lt_one hr.1 hle
    exact (mul_pos hpos hr.1).le
  · have hle : (1 : ℝ) ≤ Real.sqrt (1 * (1 + 2)) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have hpos : 0 < Real.besselJ 1 1 :=
      Real.besselJ_pos_of_le_sqrt_mul_add_two zero_lt_one zero_lt_one hle
    linarith

private lemma hankelTransform_unitDiskIndicator_one_ne_zero :
    MeasureTheory.hankelTransform 1 (fun r : ℝ ↦ if r ≤ 1 then (1 : ℂ) else 0) 1 ≠ 0 := by
  have heq : MeasureTheory.hankelTransform 1 (fun r : ℝ ↦ if r ≤ 1 then (1 : ℂ) else 0) 1 =
      ((∫ r in (0 : ℝ)..1, Real.besselJ 1 r * r : ℝ) : ℂ) := by
    rw [MeasureTheory.hankelTransform_def]
    have hcongr : Set.EqOn
        (fun r : ℝ ↦ (if r ≤ 1 then (1 : ℂ) else 0) * (Real.besselJ (1 : ℤ) (r * 1) : ℂ) * (r : ℂ))
        ((Set.Ioc (0 : ℝ) 1).indicator (fun r : ℝ ↦ ((Real.besselJ 1 r * r : ℝ) : ℂ)))
        (Set.Ioi (0 : ℝ)) := by
      intro r hr
      simp only [Set.mem_Ioi] at hr
      by_cases h1 : r ≤ 1
      · simp [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hr, h1⟩), h1, mul_one]
      · simp [h1]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_ofReal]
  rw [heq]
  exact Complex.ofReal_ne_zero.mpr integral_besselJ_one_mul_pos.ne'

/-- Counterexample showing that the un-repaired angular-mode Fourier transform formula with
`i^ν / (2π)` and no `e^{i ν α}` phase factor fails for `W = unitDiskAngularModeOne` (`ν = 1`,
`ω = 1`), both in sign at `α = 0` and in missing angular dependence between `α = 0` and
`α = π / 2`. -/
theorem fourierPhys2D_angularMode_counterexample :
    let g : ℝ → ℂ := fun r ↦ if r ≤ 1 then 1 else 0
    (4 * (Real.pi : ℂ) ^ 2)⁻¹ *
        MeasureTheory.fourierPhys2D unitDiskAngularModeOne (MeasureTheory.polarVec2D 1 0) ≠
      Complex.I ^ (1 : ℤ) / (2 * (Real.pi : ℂ)) * MeasureTheory.hankelTransform 1 g 1 ∧
    MeasureTheory.fourierPhys2D unitDiskAngularModeOne (MeasureTheory.polarVec2D 1 0) ≠
      MeasureTheory.fourierPhys2D unitDiskAngularModeOne
        (MeasureTheory.polarVec2D 1 (Real.pi / 2)) := by
  intro g
  have hH : MeasureTheory.hankelTransform 1 g 1 ≠ 0 :=
    hankelTransform_unitDiskIndicator_one_ne_zero
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hval : ∀ α : ℝ,
      (4 * (Real.pi : ℂ) ^ 2)⁻¹ *
          MeasureTheory.fourierPhys2D unitDiskAngularModeOne (MeasureTheory.polarVec2D 1 α) =
        (-Complex.I) * Complex.exp (Complex.I * (α : ℂ)) *
          (2 * (Real.pi : ℂ))⁻¹ * MeasureTheory.hankelTransform 1 g 1 := by
    intro α
    simpa [g] using fourierPhys2D_angularMode_scaled
      (fun r hr θ ↦ unitDiskAngularModeOne_polar hr θ) integrable_unitDiskAngularModeOne 1 α
  refine ⟨?_, ?_⟩
  · rw [hval 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, zpow_one, div_eq_mul_inv]
    intro heq
    have hdiff : (-Complex.I - Complex.I) * ((2 * (Real.pi : ℂ))⁻¹ *
        MeasureTheory.hankelTransform 1 g 1) = 0 := by
      linear_combination heq
    have h2I : (-Complex.I - Complex.I : ℂ) ≠ 0 := by
      intro h
      have him := congr_arg Complex.im h
      simp only [Complex.sub_im, Complex.neg_im, Complex.I_im] at him
      norm_num at him
    have hfac : (2 * (Real.pi : ℂ))⁻¹ * MeasureTheory.hankelTransform 1 g 1 ≠ 0 :=
      mul_ne_zero (inv_ne_zero (mul_ne_zero two_ne_zero hpi)) hH
    exact mul_ne_zero h2I hfac hdiff
  · intro heq
    have h0 := hval 0
    have h1 := hval (Real.pi / 2)
    rw [heq] at h0
    have hcomb := h0.symm.trans h1
    have hexp_half : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
      rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, hexp_half] at hcomb
    have hdiff : (-Complex.I - (-Complex.I * Complex.I)) * ((2 * (Real.pi : ℂ))⁻¹ *
        MeasureTheory.hankelTransform 1 g 1) = 0 := by
      linear_combination hcomb
    have hc : (-Complex.I - (-Complex.I * Complex.I) : ℂ) ≠ 0 := by
      intro h
      have hre := congr_arg Complex.re h
      simp only [Complex.sub_re, Complex.neg_re, Complex.I_re, Complex.mul_re,
        Complex.I_im] at hre
      norm_num at hre
    have hfac : (2 * (Real.pi : ℂ))⁻¹ * MeasureTheory.hankelTransform 1 g 1 ≠ 0 :=
      mul_ne_zero (inv_ne_zero (mul_ne_zero two_ne_zero hpi)) hH
    exact mul_ne_zero hc hfac hdiff

/-! ## Exponential-Node Worst-Case Area Maximizer -/

/-- The geometric mean `√(Ω z / R)` lies in `[z / R, Ω]`, uniquely maximizes the asymptotic
sub-block space-frequency area `(Ω - ω) (R - z / ω)` over `[z / R, Ω]`, and equals the
logarithmic midpoint of `[z / R, Ω]`. -/
theorem maxAsyArea_maximizer {Ω R z : ℝ} (hΩ : 0 < Ω) (hR : 0 < R) (hz : 0 < z)
    (hzΩR : z ≤ Ω * R) :
    Real.sqrt (Ω * z / R) ∈ Set.Icc (z / R) Ω ∧
    (∀ ω ∈ Set.Icc (z / R) Ω,
      (Ω - ω) * (R - z / ω) ≤
        (Ω - Real.sqrt (Ω * z / R)) * (R - z / Real.sqrt (Ω * z / R)) ∧
      ((Ω - ω) * (R - z / ω) =
        (Ω - Real.sqrt (Ω * z / R)) * (R - z / Real.sqrt (Ω * z / R)) ↔
        ω = Real.sqrt (Ω * z / R))) ∧
    Real.log (Real.sqrt (Ω * z / R)) = (Real.log (z / R) + Real.log Ω) / 2 := by
  set ωStar : ℝ := Real.sqrt (Ω * z / R)
  have harg_pos : 0 < Ω * z / R := div_pos (mul_pos hΩ hz) hR
  have hωStar_pos : 0 < ωStar := Real.sqrt_pos.mpr harg_pos
  have hωStar_sq : ωStar ^ 2 = Ω * z / R := Real.sq_sqrt harg_pos.le
  have hmem : ωStar ∈ Set.Icc (z / R) Ω := by
    refine ⟨?_, ?_⟩
    · rw [Real.le_sqrt (div_pos hz hR).le harg_pos.le]
      have h1 : z * z ≤ Ω * R * z := mul_le_mul_of_nonneg_right hzΩR hz.le
      have h2 : (z / R) ^ 2 = z * z / (R * R) := by ring
      have h3 : Ω * z / R = Ω * R * z / (R * R) := by field_simp [hR.ne']
      rw [h2, h3]
      exact div_le_div_of_nonneg_right h1 (mul_pos hR hR).le
    · rw [Real.sqrt_le_left hΩ.le]
      rw [div_le_iff₀ hR]
      nlinarith
  have hmax : ∀ ω ∈ Set.Icc (z / R) Ω,
      (Ω - ω) * (R - z / ω) ≤ (Ω - ωStar) * (R - z / ωStar) ∧
      ((Ω - ω) * (R - z / ω) = (Ω - ωStar) * (R - z / ωStar) ↔ ω = ωStar) := by
    intro ω hω
    have hω_pos : 0 < ω := lt_of_lt_of_le (div_pos hz hR) hω.1
    have hdiff : (Ω - ωStar) * (R - z / ωStar) - (Ω - ω) * (R - z / ω) =
        R * (ω - ωStar) ^ 2 / ω := by
      have hΩz : Ω * z = R * ωStar ^ 2 := by
        field_simp [hR.ne'] at hωStar_sq
        linarith
      field_simp [hω_pos.ne', hωStar_pos.ne']
      linear_combination (ωStar - ω) * hΩz
    refine ⟨?_, ?_⟩
    · have hnn : 0 ≤ R * (ω - ωStar) ^ 2 / ω :=
        div_nonneg (mul_nonneg hR.le (sq_nonneg _)) hω_pos.le
      linarith
    · constructor
      · intro heq
        have hzero : R * (ω - ωStar) ^ 2 / ω = 0 := by linarith
        have hsq : (ω - ωStar) ^ 2 = 0 := by
          have hmul : R * (ω - ωStar) ^ 2 = 0 := (div_eq_zero_iff.mp hzero).resolve_right hω_pos.ne'
          exact (mul_eq_zero.mp hmul).resolve_left hR.ne'
        linarith [sq_eq_zero_iff.mp hsq]
      · intro heq
        rw [heq]
  have hlog : Real.log ωStar = (Real.log (z / R) + Real.log Ω) / 2 := by
    rw [Real.log_sqrt harg_pos.le, Real.log_div (mul_pos hΩ hz).ne' hR.ne',
      Real.log_mul hΩ.ne' hz.ne', Real.log_div hz.ne' hR.ne']
    ring
  exact ⟨hmem, hmax, hlog⟩

/-! ## Higher-Dimensional Radial Fourier Transform and Unit-Disk Quadratures -/

/-- The `d`-dimensional (`d ≥ 2`) Fourier transform of an integrable radial function reduces to
a single Hankel transform of order `d / 2 - 1`. -/
theorem radial_fourier_eq_hankel {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℂ}
    (hf : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ f ‖x‖) volume)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ≠ 0) :
    ∫ x : EuclideanSpace ℝ (Fin d), Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * f ‖x‖ =
      (((2 * Real.pi) ^ ((d : ℝ) / 2) / ‖ξ‖ ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) *
        ∫ r in Set.Ioi (0 : ℝ),
          f r * (Real.besselJ ((d : ℝ) / 2 - 1) (‖ξ‖ * r) : ℂ) *
            ((r ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
  rw [MeasureTheory.fourierPhys_pos_radial hd hf hξ]
  have hexp : ((d : ℝ) - 2) / 2 = (d : ℝ) / 2 - 1 := by ring
  rw [hexp, Real.rpow_neg (norm_nonneg ξ), ← div_eq_mul_inv]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  rw [mul_comm r ‖ξ‖]

/-- Exact radial Hankel integral of the unit-disk indicator `1_{[0, 1]}` for `ω ≠ 0`:
`∫_0^1 r J_0(ω r) dr = J_1(ω) / ω`. -/
theorem integral_mul_besselJ_zero_unit {ω : ℝ} (hω : ω ≠ 0) :
    ∫ r in (0 : ℝ)..1, r * Real.besselJ 0 (ω * r) = Real.besselJ 1 ω / ω := by
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ ↦ y * Real.besselJ 1 (ω * y) / ω)
        (r * Real.besselJ 0 (ω * r)) r := by
    intro r _
    have hJ1 : HasDerivAt (fun y : ℝ ↦ Real.besselJ 1 (ω * y))
        (ω * ((Real.besselJ 0 (ω * r) - Real.besselJ 2 (ω * r)) / 2)) r := by
      have h1 := Real.hasDerivAt_besselJ_natCast_mul 1 ω r
      have hder := Real.deriv_besselJ_int_eq_sub_div 1 (ω * r)
      norm_num at h1 hder
      rwa [hder] at h1
    have hprod := (((hasDerivAt_id' r).mul hJ1).div_const ω).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp only [Pi.mul_apply]; rfl)
    refine hprod.congr_deriv ?_
    have hrec := Real.two_mul_self_mul_besselJ 1 (ω * r)
    norm_num at hrec ⊢
    field_simp [hω]
    linarith
  have hint : IntervalIntegrable (fun r : ℝ ↦ r * Real.besselJ 0 (ω * r)) volume 0 1 := by
    have h0 : Continuous (Real.besselJ (0 : ℤ)) := Real.continuous_besselJ_int 0
    exact (continuous_id.mul
      ((by simpa using h0 : Continuous (Real.besselJ 0)).comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

/-- Closed-form 2D Fourier transform of the unit-disk indicator `1_{[0, 1]}(‖x‖)` at nonzero
frequency `ξ`: it equals `2 π ∫_0^1 r J_0(‖ξ‖ r) dr = 2 π J_1(‖ξ‖) / ‖ξ‖`. -/
theorem fourierPhys_pos_unitDiskIndicator {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ≠ 0) :
    ∫ x : EuclideanSpace ℝ (Fin 2),
        Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) *
          (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) ‖x‖ =
      (2 * Real.pi : ℂ) * (Real.besselJ 1 ‖ξ‖ / ‖ξ‖ : ℝ) := by
  have hf_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) ‖x‖) volume := by
    have hset : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) ‖x‖) =
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator (fun _ ↦ (1 : ℂ)) := by
      ext x
      by_cases hx : ‖x‖ ≤ 1
      · have h1 : ‖x‖ ∈ Set.Icc (0 : ℝ) 1 := ⟨norm_nonneg x, hx⟩
        have h2 : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hx
        simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · have h1 : ‖x‖ ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ hx h.2
        have h2 : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hx
        simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    rw [hset]
    exact (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  rw [radial_fourier_eq_hankel le_rfl hf_int hξ]
  have hpref : (((2 * Real.pi) ^ ((2 : ℝ) / 2) / ‖ξ‖ ^ ((2 : ℝ) / 2 - 1) : ℝ) : ℂ) =
      (2 * Real.pi : ℂ) := by
    norm_num
  have horder : ((2 : ℝ) / 2 - 1 : ℝ) = 0 := by norm_num
  have hpow : ((2 : ℝ) / 2 : ℝ) = 1 := by norm_num
  simp only [Nat.cast_ofNat]
  rw [hpref, horder, hpow]
  simp only [Real.rpow_one]
  congr 1
  have hcongr : Set.EqOn
      (fun r : ℝ ↦ (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) r *
        (Real.besselJ 0 (‖ξ‖ * r) : ℂ) * (r : ℂ))
      ((Set.Ioc (0 : ℝ) 1).indicator (fun r : ℝ ↦ ((r * Real.besselJ 0 (‖ξ‖ * r) : ℝ) : ℂ)))
      (Set.Ioi (0 : ℝ)) := by
    intro r hr
    simp only [Set.mem_Ioi] at hr
    by_cases h1 : r ≤ 1
    · simp only [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hr.le, h1⟩),
        Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hr, h1⟩), one_mul]
      push_cast; ring
    · simp only [Set.indicator_of_notMem (show r ∉ Set.Icc (0 : ℝ) 1 from fun h ↦ h1 h.2),
        Set.indicator_of_notMem (show r ∉ Set.Ioc (0 : ℝ) 1 from fun h ↦ h1 h.2), zero_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_ofReal,
    integral_mul_besselJ_zero_unit (norm_ne_zero_iff.mpr hξ)]

/-- One-dimensional `(M + 1)`-node Gauss–Legendre radial quadrature approximation to the 2D
radial Fourier integral `2 π ∫_0^1 f(r) J_0(ω r) r dr`. -/
noncomputable def radialGaussLegendreApprox (M : ℕ) (f : ℝ → ℂ) (ω : ℝ) : ℂ :=
  (2 * Real.pi : ℂ) *
    (Quadrature.gaussLegendreUnitRule M).eval
      (fun r ↦ f r * (Real.besselJ 0 (ω * r) : ℂ) * (r : ℂ))

theorem radialGaussLegendreApprox_def (M : ℕ) (f : ℝ → ℂ) (ω : ℝ) :
    radialGaussLegendreApprox M f ω =
      (2 * Real.pi : ℂ) *
        (Quadrature.gaussLegendreUnitRule M).eval
          (fun r ↦ f r * (Real.besselJ 0 (ω * r) : ℂ) * (r : ℂ)) := by rfl

@[simp]
theorem radialGaussLegendreApprox_apply (M : ℕ) (f : ℝ → ℂ) (ω : ℝ) :
    radialGaussLegendreApprox M f ω =
      (2 * Real.pi : ℂ) *
        ∑ k : Fin (M + 1),
          ((Quadrature.gaussLegendreUnitRule M).weights k : ℂ) *
            (f ((Quadrature.gaussLegendreUnitRule M).nodes k) *
              (Real.besselJ 0 (ω * (Quadrature.gaussLegendreUnitRule M).nodes k) : ℂ) *
              ((Quadrature.gaussLegendreUnitRule M).nodes k : ℂ)) := by
  simp [radialGaussLegendreApprox_def, Quadrature.UnitRule.eval_apply, Complex.real_smul]

/-- At zero frequency `ω = 0`, the `(M + 1)`-node Gauss–Legendre radial quadrature reproduces
the exact unit-disk area `π` for every `M : ℕ`. -/
theorem radialGaussLegendreApprox_unitDisk_zero (M : ℕ) :
    radialGaussLegendreApprox M (fun _ ↦ (1 : ℂ)) 0 = (Real.pi : ℂ) := by
  have hJ0 : Real.besselJ 0 0 = 1 := by
    have h := Real.besselJ_natCast_eq_pow_mul_besselJReduced 0 0
    rw [Nat.cast_zero, zero_pow two_ne_zero, Real.besselJReduced_zero, Nat.factorial_zero,
      Nat.cast_one, inv_one, mul_one, zero_div, pow_zero] at h
    exact h
  have hexact : (Quadrature.gaussLegendreUnitRule M).eval (fun r : ℝ ↦ r ^ 1) =
      ((1 : ℝ) + 1)⁻¹ := by
    convert (Quadrature.isExactOfDegree_gaussLegendreUnitRule M).eval_pow (k := 1) (by omega)
    norm_num
  rw [radialGaussLegendreApprox_apply]
  have hsum : ∑ k : Fin (M + 1),
      ((Quadrature.gaussLegendreUnitRule M).weights k : ℂ) *
        (1 * (Real.besselJ 0 (0 * (Quadrature.gaussLegendreUnitRule M).nodes k) : ℂ) *
          ((Quadrature.gaussLegendreUnitRule M).nodes k : ℂ)) =
      (((Quadrature.gaussLegendreUnitRule M).eval (fun r : ℝ ↦ r ^ 1) : ℝ) : ℂ) := by
    rw [Quadrature.UnitRule.eval_apply]
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [hJ0]
  rw [hsum, hexact]
  push_cast
  ring

/-- Two-dimensional polar quadrature combining an `(M + 1)`-node Gauss–Legendre rule in `r` with
a positive `t k`-node periodic trapezoidal rule in `θ` on each circle of radius `r_k`. -/
noncomputable def polarGaussTrapezoidalApprox (M : ℕ) (t : Fin (M + 1) → ℕ+)
    (f : ℝ → ℂ) (ω : ℝ) : ℂ :=
  (4 * (Real.pi : ℂ) ^ 2)⁻¹ *
    ∑ k : Fin (M + 1),
      ((Quadrature.gaussLegendreUnitRule M).weights k : ℂ) *
        ((Quadrature.gaussLegendreUnitRule M).nodes k : ℂ) *
        f ((Quadrature.gaussLegendreUnitRule M).nodes k) *
        ((2 * Real.pi : ℂ) / ((t k : ℕ) : ℂ)) *
        ∑ s : Fin (t k : ℕ),
          Complex.exp (-Complex.I *
            ((ω * (Quadrature.gaussLegendreUnitRule M).nodes k *
              Real.cos (2 * Real.pi * ((s : ℕ) + 1 : ℝ) / ((t k : ℕ) : ℝ)) : ℝ) : ℂ))

theorem polarGaussTrapezoidalApprox_def (M : ℕ) (t : Fin (M + 1) → ℕ+) (f : ℝ → ℂ)
    (ω : ℝ) :
    polarGaussTrapezoidalApprox M t f ω =
      (4 * (Real.pi : ℂ) ^ 2)⁻¹ *
        ∑ k : Fin (M + 1),
          ((Quadrature.gaussLegendreUnitRule M).weights k : ℂ) *
            ((Quadrature.gaussLegendreUnitRule M).nodes k : ℂ) *
            f ((Quadrature.gaussLegendreUnitRule M).nodes k) *
            ((2 * Real.pi : ℂ) / ((t k : ℕ) : ℂ)) *
            ∑ s : Fin (t k : ℕ),
              Complex.exp (-Complex.I *
                ((ω * (Quadrature.gaussLegendreUnitRule M).nodes k *
                  Real.cos (2 * Real.pi * ((s : ℕ) + 1 : ℝ) / ((t k : ℕ) : ℝ)) : ℝ) : ℂ)) := by
  rfl

@[simp]
theorem polarGaussTrapezoidalApprox_apply (M : ℕ) (t : Fin (M + 1) → ℕ+) (f : ℝ → ℂ)
    (ω : ℝ) :
    polarGaussTrapezoidalApprox M t f ω =
      (4 * (Real.pi : ℂ) ^ 2)⁻¹ *
        ∑ k : Fin (M + 1),
          ((Quadrature.gaussLegendreUnitRule M).weights k : ℂ) *
            ((Quadrature.gaussLegendreUnitRule M).nodes k : ℂ) *
            f ((Quadrature.gaussLegendreUnitRule M).nodes k) *
            ((2 * Real.pi : ℂ) / ((t k : ℕ) : ℂ)) *
            ∑ s : Fin (t k : ℕ),
              Complex.exp (-Complex.I *
                ((ω * (Quadrature.gaussLegendreUnitRule M).nodes k *
                  Real.cos (2 * Real.pi * ((s : ℕ) + 1 : ℝ) / ((t k : ℕ) : ℝ)) : ℝ) : ℂ)) := by
  rfl

/-- At zero frequency `ω = 0`, the 2D polar Gauss–Legendre trapezoidal quadrature on the unit disk
evaluates to `(4 π)⁻¹` for every `M : ℕ` and positive angular node counts `t : Fin (M + 1) → ℕ+`
(differing from `radialGaussLegendreApprox_unitDisk_zero` by `4 π²`). -/
theorem polarGaussTrapezoidalApprox_unitDisk_zero (M : ℕ) (t : Fin (M + 1) → ℕ+) :
    polarGaussTrapezoidalApprox M t (fun _ ↦ (1 : ℂ)) 0 = (4 * Real.pi : ℂ)⁻¹ := by
  have hexact : (Quadrature.gaussLegendreUnitRule M).eval (fun r : ℝ ↦ r ^ 1) =
      ((1 : ℝ) + 1)⁻¹ := by
    convert (Quadrature.isExactOfDegree_gaussLegendreUnitRule M).eval_pow (k := 1) (by omega)
    norm_num
  rw [polarGaussTrapezoidalApprox_apply]
  have hsum : ∑ k : Fin (M + 1),
      ((Quadrature.gaussLegendreUnitRule M).weights k : ℂ) *
        ((Quadrature.gaussLegendreUnitRule M).nodes k : ℂ) * 1 *
        ((2 * Real.pi : ℂ) / ((t k : ℕ) : ℂ)) *
        ∑ s : Fin (t k : ℕ), Complex.exp (-Complex.I *
          ((0 * (Quadrature.gaussLegendreUnitRule M).nodes k *
            Real.cos (2 * Real.pi * ((s : ℕ) + 1 : ℝ) / ((t k : ℕ) : ℝ)) : ℝ) : ℂ)) =
      (2 * Real.pi : ℂ) *
        (((Quadrature.gaussLegendreUnitRule M).eval (fun r : ℝ ↦ r ^ 1) : ℝ) : ℂ) := by
    simp only [Quadrature.UnitRule.eval_apply, smul_eq_mul, pow_one, Complex.ofReal_sum,
      Complex.ofReal_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have htk : ((t k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (PNat.ne_zero (t k))
    simp; field_simp [htk]
  rw [hsum, hexact]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi]; norm_num

private lemma integral_cexp_neg_I_mul_cos (a : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * ((a * Real.cos θ : ℝ) : ℂ)) =
      (2 * Real.pi : ℂ) * (Real.besselJ 0 a : ℂ) := by
  let g : ℝ → ℂ := fun θ ↦ Complex.exp (-Complex.I * ((a * Real.cos θ : ℝ) : ℂ))
  have hg_per : Function.Periodic g (2 * Real.pi) := fun θ ↦ by simp only [g, Real.cos_add_two_pi]
  have hshift := hg_per.intervalIntegral_add_eq 0 (-Real.pi - Real.pi / 2)
  rw [zero_add, show (-Real.pi - Real.pi / 2) + 2 * Real.pi = Real.pi - Real.pi / 2 by ring]
    at hshift
  have hcomp : ∫ θ in (-Real.pi)..Real.pi, g (θ - Real.pi / 2) =
      ∫ θ in (-Real.pi - Real.pi / 2)..(Real.pi - Real.pi / 2), g θ :=
    intervalIntegral.integral_comp_sub_right g (Real.pi / 2)
  have hJ : (Real.besselJ 0 a : ℂ) =
      (2 * (Real.pi : ℂ))⁻¹ * ∫ θ in (-Real.pi)..Real.pi, g (θ - Real.pi / 2) := by
    have hb := Complex.besselJ_int_eq_integral 0 (-a : ℂ)
    have h1 := Complex.besselJ_int_neg 0 (a : ℂ)
    have h2 := Real.ofReal_besselJ_intCast 0 a
    rw [zpow_zero, one_mul] at h1; rw [Int.cast_zero] at h2
    rw [h1.trans h2.symm] at hb
    rw [hb]; congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [g, Real.cos_sub_pi_div_two, Int.cast_zero, zero_mul, sub_zero]
    congr 1; push_cast; ring
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  calc
    ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ =
        ∫ θ in (-Real.pi)..Real.pi, g (θ - Real.pi / 2) := hshift.trans hcomp.symm
    _ = (2 * Real.pi : ℂ) * (Real.besselJ 0 a : ℂ) := by rw [hJ, mul_inv_cancel_left₀ hpi]

private lemma norm_trapezoidal_cexp_cos_sub_integral_le (N : ℕ+) (a : ℝ) :
    ‖((2 * Real.pi : ℂ) / ((N : ℕ) : ℂ)) * ∑ s : Fin (N : ℕ),
        Complex.exp (-Complex.I *
          ((a * Real.cos (2 * Real.pi * ((s : ℕ) + 1 : ℝ) / ((N : ℕ) : ℝ)) : ℝ) : ℂ)) -
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * ((a * Real.cos θ : ℝ) : ℂ))‖ ≤
      (2 * Real.pi) ^ 2 * |a| / ((N : ℕ) : ℝ) := by
  let g : ℝ → ℂ := fun θ ↦ Complex.exp (-Complex.I * ((a * Real.cos θ : ℝ) : ℂ))
  have hg_deriv : ∀ θ : ℝ, HasDerivAt g (Complex.I * ((a * Real.sin θ : ℝ) : ℂ) * g θ) θ :=
    fun θ ↦ ((((Real.hasDerivAt_cos θ).const_mul a).ofReal_comp.const_mul
      (-Complex.I)).cexp).congr_deriv
      (by simp only [g, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_sin,
        Complex.ofReal_cos]; ring)
  have hg_lip : ∀ x y : ℝ, ‖g y - g x‖ ≤ |a| * |y - x| := fun x y ↦ by
    have hdiff : ∀ θ ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ g θ :=
      fun θ _ ↦ (hg_deriv θ).differentiableAt
    have hbound : ∀ θ ∈ (Set.univ : Set ℝ), ‖deriv g θ‖ ≤ |a| := fun θ _ ↦ by
      have hgn : ‖g θ‖ = 1 := by
        dsimp only [g]
        rw [show -Complex.I * ((a * Real.cos θ : ℝ) : ℂ) =
            ((-(a * Real.cos θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [(hg_deriv θ).deriv, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, hgn, mul_one, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg a) (Real.abs_sin_le_one θ)
    simpa [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbound convex_univ trivial trivial
  set h : ℝ := 2 * Real.pi / ((N : ℕ) : ℝ)
  have hh_pos : 0 < h := div_pos Real.two_pi_pos (Nat.cast_pos.mpr N.pos)
  have hN_ne : ((N : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (PNat.ne_zero N)
  let x : ℕ → ℝ := fun k ↦ (k : ℝ) * h
  have hx0 : x 0 = 0 := by simp [x]
  have hxN : x (N : ℕ) = 2 * Real.pi := by simp [x, h, mul_div_cancel₀ _ hN_ne]
  have hx_step : ∀ k : ℕ, x (k + 1) - x k = h := fun k ↦ by simp [x]; ring
  have hcont : Continuous g := by fun_prop
  have hint_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ =
      ∑ s : Fin (N : ℕ), ∫ θ in (x s)..(x (s + 1)), g θ := by
    rw [← hx0, ← hxN, Fin.sum_univ_eq_sum_range (fun k ↦ ∫ θ in (x k)..(x (k + 1)), g θ)]
    exact (intervalIntegral.sum_integral_adjacent_intervals
      (fun k _ ↦ hcont.intervalIntegrable _ _)).symm
  have htrap_eq : ((2 * Real.pi : ℂ) / ((N : ℕ) : ℂ)) * ∑ s : Fin (N : ℕ),
      g (2 * Real.pi * ((s : ℕ) + 1 : ℝ) / ((N : ℕ) : ℝ)) =
      ∑ s : Fin (N : ℕ), ∫ _ in (x s)..(x (s + 1)), g (x (s + 1)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    have harg : 2 * Real.pi * ((s : ℕ) + 1 : ℝ) / ((N : ℕ) : ℝ) = x (s + 1) := by
      simp [x, h]; ring
    rw [intervalIntegral.integral_const, hx_step, Complex.real_smul, harg]
    dsimp only [h]; push_cast; rfl
  rw [htrap_eq, hint_eq, ← Finset.sum_sub_distrib]
  have hsub_eq : ∀ s : Fin (N : ℕ),
      (∫ _ in (x s)..(x (s + 1)), g (x (s + 1))) - ∫ θ in (x s)..(x (s + 1)), g θ =
        ∫ θ in (x s)..(x (s + 1)), (g (x (s + 1)) - g θ) := fun s ↦
    (intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable _ _)).symm
  simp_rw [hsub_eq]
  calc
    ‖∑ s : Fin (N : ℕ), ∫ θ in (x s)..(x (s + 1)), (g (x (s + 1)) - g θ)‖
      ≤ ∑ s : Fin (N : ℕ), ‖∫ θ in (x s)..(x (s + 1)), (g (x (s + 1)) - g θ)‖ := norm_sum_le _ _
    _ ≤ ∑ _s : Fin (N : ℕ), (|a| * h) * h := by
        refine Finset.sum_le_sum fun s _ ↦ ?_
        have hbd : ∀ θ ∈ Set.uIoc (x s) (x (s + 1)), ‖g (x (s + 1)) - g θ‖ ≤ |a| * h := by
          intro θ hθ
          rw [Set.uIoc_of_le (by linarith [hx_step (s : ℕ)])] at hθ
          have hdist : |x (s + 1) - θ| ≤ h := by
            rw [abs_of_nonneg (sub_nonneg.mpr hθ.2)]; linarith [hθ.1, hx_step (s : ℕ)]
          exact (hg_lip θ (x (s + 1))).trans (mul_le_mul_of_nonneg_left hdist (abs_nonneg a))
        simpa [hx_step, abs_of_pos hh_pos] using
          intervalIntegral.norm_integral_le_of_norm_le_const hbd
    _ = (2 * Real.pi) ^ 2 * |a| / ((N : ℕ) : ℝ) := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, h]; field_simp [hN_ne]

/-- Quantitative circle-by-circle trapezoidal quadrature bound: as the angular node counts
`t k → ∞`, `polarGaussTrapezoidalApprox M t f ω` converges to `(4 π²)⁻¹` times
`radialGaussLegendreApprox M f ω`. -/
theorem polarGaussTrapezoidalApprox_sub_radial_norm_le (M : ℕ) (t : Fin (M + 1) → ℕ+)
    (f : ℝ → ℂ) (ω : ℝ) :
    ‖polarGaussTrapezoidalApprox M t f ω -
        (4 * (Real.pi : ℂ) ^ 2)⁻¹ * radialGaussLegendreApprox M f ω‖ ≤
      ∑ k : Fin (M + 1),
        |(Quadrature.gaussLegendreUnitRule M).weights k| *
          (Quadrature.gaussLegendreUnitRule M).nodes k ^ 2 *
          ‖f ((Quadrature.gaussLegendreUnitRule M).nodes k)‖ * |ω| / ((t k : ℕ) : ℝ) := by
  have hrad : (4 * (Real.pi : ℂ) ^ 2)⁻¹ * radialGaussLegendreApprox M f ω =
      (4 * (Real.pi : ℂ) ^ 2)⁻¹ * ∑ k : Fin (M + 1),
        ((Quadrature.gaussLegendreUnitRule M).weights k : ℂ) *
          ((Quadrature.gaussLegendreUnitRule M).nodes k : ℂ) *
          f ((Quadrature.gaussLegendreUnitRule M).nodes k) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (-Complex.I *
              ((ω * (Quadrature.gaussLegendreUnitRule M).nodes k * Real.cos θ : ℝ) : ℂ)) := by
    rw [radialGaussLegendreApprox_apply, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_cexp_neg_I_mul_cos]; ring
  rw [polarGaussTrapezoidalApprox_apply, hrad, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul,
    show ‖(4 * (Real.pi : ℂ) ^ 2)⁻¹‖ = (4 * Real.pi ^ 2)⁻¹ by
      rw [norm_inv, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _)
    (inv_nonneg.mpr (mul_nonneg (by norm_num) (sq_nonneg _)))).trans ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [mul_assoc _ ((2 * Real.pi : ℂ) / ((t k : ℕ) : ℂ)), ← mul_sub, norm_mul, norm_mul,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
  have hr_pos : 0 < (Quadrature.gaussLegendreUnitRule M).nodes k := by
    rw [Quadrature.gaussLegendreUnitRule_nodes]
    exact (Quadrature.gaussLegendreUnitNodes_mem_Ioo M k).1
  rw [abs_of_pos hr_pos]
  have htrap := norm_trapezoidal_cexp_cos_sub_integral_le (t k)
    (ω * (Quadrature.gaussLegendreUnitRule M).nodes k)
  have hbd := mul_le_mul_of_nonneg_left htrap
    (mul_nonneg (mul_nonneg (abs_nonneg ((Quadrature.gaussLegendreUnitRule M).weights k)) hr_pos.le)
      (norm_nonneg (f ((Quadrature.gaussLegendreUnitRule M).nodes k))))
  refine (mul_le_mul_of_nonneg_left hbd
    (inv_nonneg.mpr (mul_nonneg (by norm_num) (sq_nonneg _)))).trans_eq ?_
  rw [abs_mul, abs_of_pos hr_pos]; field_simp [Real.pi_ne_zero]; ring

/-- Counterexample showing the `4 π²` normalization discrepancy (alongside the `+i` vs `-i` kernel
switch) in `src/results.tex` between the radial Gauss–Legendre rule (`src/results.tex:181-185`,
giving `π` on the unit disk at `ω = 0`) and the 2D polar rule (`src/results.tex:194-200`, giving
`(4 π)⁻¹`). -/
theorem radial_vs_polar_quadrature_normalization_counterexample :
    polarGaussTrapezoidalApprox 0 (fun _ ↦ 1) (fun _ ↦ (1 : ℂ)) 0 = (4 * Real.pi : ℂ)⁻¹ ∧
    radialGaussLegendreApprox 0 (fun _ ↦ (1 : ℂ)) 0 = (Real.pi : ℂ) ∧
    polarGaussTrapezoidalApprox 0 (fun _ ↦ 1) (fun _ ↦ (1 : ℂ)) 0 ≠
      radialGaussLegendreApprox 0 (fun _ ↦ (1 : ℂ)) 0 := by
  refine ⟨polarGaussTrapezoidalApprox_unitDisk_zero 0 _, radialGaussLegendreApprox_unitDisk_zero 0,
    ?_⟩
  rw [polarGaussTrapezoidalApprox_unitDisk_zero, radialGaussLegendreApprox_unitDisk_zero]
  intro heq
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsq : (4 * (Real.pi : ℂ) ^ 2 : ℂ) = 1 := by
    have h1 := congrArg (fun z : ℂ ↦ (4 * (Real.pi : ℂ)) * z) heq
    rw [mul_inv_cancel₀ (mul_ne_zero (by norm_num) hpiC)] at h1
    linear_combination -h1
  have hre := congrArg Complex.re hsq
  simp only [Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, sq, Complex.one_re, Complex.im_ofNat] at hre
  nlinarith [Real.pi_gt_three]


end

end Papers.arxiv_2411_09583
