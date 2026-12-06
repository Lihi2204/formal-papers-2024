module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Coghi, "Current fluctuations of a
   self-interacting diffusion on a ring", arXiv:2406.15561 (v1),
   https://arxiv.org/abs/2406.15561v1, DOI: https://doi.org/10.1088/1751-8121/ad9788. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Ratio
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.RatioDerivative
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2406_15561.Defs
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Papers.arxiv_2406_15561.FokkerPlanck

/-!
# Phase Diagram, Bessel Self-Consistency, and Criticality for the Ring SID

Formalization of §2.2.2 of `arXiv:2406.15561v1`: localization extremum of `gibbsDensity`, `O(2)`
polar reduction, modified Bessel ratio equations, criticality at `k_c = 2` (`c / D = 1 / 2`),
monotone bifurcation branch `orderParam`, and square-root critical scaling.

## Main declarations

* `hasDerivAt_gibbsDensity`, `gibbsDensity_deriv_eq_zero_iff`,
  `gibbsDensity_deriv_eq_zero_tan_iff`: derivative and localization extremum condition for
  `gibbsDensity`.
* `gibbsZ_polar`, `alpha1_gibbsDensity_polar`, `alpha2_gibbsDensity_polar`,
  `polar_selfConsistency_iff_of_angle`, `polar_selfConsistency_iff`: polar reduction and `O(2)`
  rotational symmetry of the self-consistency equations.
* `gibbsZ_polar_eq_two_pi_mul_besselI_zero`, `integral_cos_mul_exp_cos_eq_two_pi_mul_besselI_one`,
  `selfConsistency_phi_zero_iff`, `unique_orderParam_phi_zero`, `selfConsistency_phi_pi_iff`:
  modified Bessel ratio reformulation at `φ = 0` and `φ = π`.
* `besselIRatio_scaled_hasDerivAt_zero`, `besselIRatio_scaled_deriv_eq`,
  `orderParam_phi_pi_subcritical_unique`, `existsUnique_pos_orderParam_phi_pi`, `orderParam`,
  `orderParam_def`, `orderParam_of_le_two`, `orderParam_mem_Ioo`, `orderParam_pos`,
  `orderParam_nonneg`, `orderParam_lt_one`, `orderParam_spec`, `orderParam_eq`,
  `orderParam_eq_of_pos`, `strictMonoOn_orderParam`, `tendsto_orderParam_nhdsGT_two`,
  `tendsto_orderParam_atTop`, `besselIRatio_zero_cubic_isBigO`, `orderParam_sqrt_asymptotic`:
  criticality at `k_c = 2` (`c / D = 1 / 2`), bifurcation branch `orderParam`, and `√(2κ)` scaling.
* `unique_stationary_of_subcritical`, `exists_distinct_stationary_gibbs_of_supercritical`,
  `o2_circle_stationary_gibbs_of_supercritical`, `gibbsDensity_max_at_angle`: uniqueness of the
  uniform stationary density in the subcritical/critical regime (`φ ≠ π` or `c / D ≤ 1 / 2`)
  and `O(2)` circle of distinct localized Gibbs densities in the supercritical regime
  (`c / D > 1 / 2` at `φ = π`).
* `erratum_localization_tan_sign`, `erratum_polar_sin_sign`, `erratum_polar_sin_sign_witness`:
  disproofs and concrete witness for the source sign discrepancies in §2.2.2.

## Source correspondence

* `SIDRing_JPAResub.tex` (`arXiv:2406.15561v1`, §2.2.2,
  `:256–336`):
  - Eq. (21) (`:289`): `gibbsDensity_deriv_eq_zero_iff`, `gibbsDensity_deriv_eq_zero_tan_iff`.
  - Eqs. (22)–(25) (`:291–310`): `gibbsZ_polar`, `alpha1_gibbsDensity_polar`,
    `alpha2_gibbsDensity_polar`, `polar_selfConsistency_iff_of_angle`, `polar_selfConsistency_iff`.
  - Eqs. (26)–(27) (`:312–322`): `gibbsZ_polar_eq_two_pi_mul_besselI_zero`,
    `integral_cos_mul_exp_cos_eq_two_pi_mul_besselI_one`, `selfConsistency_phi_zero_iff`,
    `unique_orderParam_phi_zero`, `selfConsistency_phi_pi_iff`.
  - Criticality & Eq. (29) (`:324–335`): `besselIRatio_scaled_hasDerivAt_zero`,
    `besselIRatio_scaled_deriv_eq`, `orderParam_phi_pi_subcritical_unique`,
    `existsUnique_pos_orderParam_phi_pi`, `orderParam`, `strictMonoOn_orderParam`,
    `tendsto_orderParam_nhdsGT_two`, `tendsto_orderParam_atTop`,
    `besselIRatio_zero_cubic_isBigO`, `orderParam_sqrt_asymptotic`,
    `unique_stationary_of_subcritical`, `o2_circle_stationary_gibbs_of_supercritical`.

## Formalization Notes

* In `:289` (Eq. (21)), `-α₂` traces to `- sin(θ - φ) α₂` in `:236` (`paperGibbsDensity`);
  `gibbsDensity` satisfies `α₁ * tan (θ - φ) = α₂` (`erratum_localization_tan_sign`).
* In `:294, :296` (Eqs. (22)–(23)), `cos(ψ - φ + θ)` reverses the sine moment sign to
  `-r * sin ψ` when `r * sin ψ ≠ 0` (`erratum_polar_sin_sign`, `erratum_polar_sin_sign_witness`);
  `gibbsDensity` yields `cos(θ - φ - ψ)`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Asymptotics
open scoped Real Topology

namespace Papers.arxiv_2406_15561

/-! ### Localization extremum -/

private lemma hasDerivAt_signedGibbs (c D φ α₁ α₂ s Z θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp
        (-(4 * c / D) * (Real.cos (t - φ) * α₁ + s * (Real.sin (t - φ) * α₂))) / Z)
      ((Real.exp (-(4 * c / D) * (Real.cos (θ - φ) * α₁ + s * (Real.sin (θ - φ) * α₂))) / Z) *
        ((4 * c / D) * (α₁ * Real.sin (θ - φ) - s * α₂ * Real.cos (θ - φ)))) θ := by
  have hsub : HasDerivAt (fun t : ℝ ↦ t - φ) 1 θ := (hasDerivAt_id' θ).sub_const φ
  have hc := ((hsub.cos.mul_const α₁).fun_add ((hsub.sin.mul_const α₂).const_mul s)).const_mul
    (-(4 * c / D))
  exact (hc.exp.div_const Z).congr_deriv (by ring)

/-- Derivative of `gibbsDensity c D φ α₁ α₂` with respect to `θ`. -/
theorem hasDerivAt_gibbsDensity (c D φ α₁ α₂ θ : ℝ) :
    HasDerivAt (gibbsDensity c D φ α₁ α₂)
      (gibbsDensity c D φ α₁ α₂ θ *
        ((4 * c / D) * (α₁ * Real.sin (θ - φ) - α₂ * Real.cos (θ - φ)))) θ := by
  have hfun : (fun t : ℝ ↦ Real.exp (-(4 * c / D) * (Real.cos (t - φ) * α₁ +
      1 * (Real.sin (t - φ) * α₂))) / gibbsZ c D φ α₁ α₂) = gibbsDensity c D φ α₁ α₂ := by
    ext t; simp [gibbsDensity_apply]
  have hd := hasDerivAt_signedGibbs c D φ α₁ α₂ 1 (gibbsZ c D φ α₁ α₂) θ
  rw [hfun] at hd; simpa [gibbsDensity_apply] using hd

/-- For `0 < D`, stationary points of `gibbsDensity` are characterized by
`c * (α₁ * sin (θ - φ) - α₂ * cos (θ - φ)) = 0`. -/
theorem gibbsDensity_deriv_eq_zero_iff {c D φ α₁ α₂ θ : ℝ} (hD : 0 < D) :
    deriv (gibbsDensity c D φ α₁ α₂) θ = 0 ↔
      c * (α₁ * Real.sin (θ - φ) - α₂ * Real.cos (θ - φ)) = 0 := by
  rw [(hasDerivAt_gibbsDensity c D φ α₁ α₂ θ).deriv, mul_eq_zero,
    or_iff_right (gibbsDensity_pos c D φ α₁ α₂ θ).ne',
    show (4 * c / D) * (α₁ * Real.sin (θ - φ) - α₂ * Real.cos (θ - φ)) =
      (4 / D) * (c * (α₁ * Real.sin (θ - φ) - α₂ * Real.cos (θ - φ))) by ring,
    mul_eq_zero, or_iff_right (div_ne_zero (by norm_num) hD.ne')]

private lemma tan_eq_iff_sin_sub_cos {α₁ α₂ t : ℝ} (hcos : Real.cos t ≠ 0) :
    α₁ * Real.sin t - α₂ * Real.cos t = 0 ↔ α₁ * Real.tan t = α₂ := by
  rw [Real.tan_eq_sin_div_cos, sub_eq_zero]
  exact ⟨fun h ↦ by field_simp [hcos]; linarith, fun h ↦ by
    have hm := congrArg (· * Real.cos t) h; rwa [mul_assoc, div_mul_cancel₀ _ hcos] at hm⟩

/-- For `0 < D`, `c ≠ 0`, and `cos (θ - φ) ≠ 0`, `gibbsDensity` has zero derivative at `θ` if
and only if `α₁ * tan (θ - φ) = α₂`. -/
theorem gibbsDensity_deriv_eq_zero_tan_iff {c D φ α₁ α₂ θ : ℝ}
    (hD : 0 < D) (hc : c ≠ 0) (hcos : Real.cos (θ - φ) ≠ 0) :
    deriv (gibbsDensity c D φ α₁ α₂) θ = 0 ↔ α₁ * Real.tan (θ - φ) = α₂ := by
  rw [gibbsDensity_deriv_eq_zero_iff hD, mul_eq_zero, or_iff_right hc,
    tan_eq_iff_sin_sub_cos hcos]

/-- Under the literal `- sin (θ - φ) * α₂` sign in `paperGibbsDensity`, stationary points with
`0 < D`, `c ≠ 0`, and `cos (θ - φ) ≠ 0` satisfy `α₁ * tan (θ - φ) = -α₂`. -/
theorem erratum_localization_tan_sign {c D φ α₁ α₂ θ : ℝ}
    (hD : 0 < D) (hc : c ≠ 0) (hcos : Real.cos (θ - φ) ≠ 0) :
    deriv (paperGibbsDensity c D φ α₁ α₂) θ = 0 ↔ α₁ * Real.tan (θ - φ) = -α₂ := by
  have hZ : 0 < paperGibbsZ c D φ α₁ α₂ := by
    rw [paperGibbsZ_apply]
    exact intervalIntegral.intervalIntegral_pos_of_pos
      ((Real.continuous_exp.comp (by fun_prop)).intervalIntegrable 0 (2 * π))
      (fun _ ↦ Real.exp_pos _) Real.two_pi_pos
  have hfun : (fun t : ℝ ↦ Real.exp (-(4 * c / D) * (Real.cos (t - φ) * α₁ +
      (-1) * (Real.sin (t - φ) * α₂))) / paperGibbsZ c D φ α₁ α₂) =
      paperGibbsDensity c D φ α₁ α₂ := by ext t; simp [paperGibbsDensity_apply, sub_eq_add_neg]
  have hd := hasDerivAt_signedGibbs c D φ α₁ α₂ (-1) (paperGibbsZ c D φ α₁ α₂) θ
  rw [hfun] at hd
  rw [hd.deriv, mul_eq_zero, or_iff_right (div_pos (Real.exp_pos _) hZ).ne',
    show (4 * c / D) * (α₁ * Real.sin (θ - φ) - -1 * α₂ * Real.cos (θ - φ)) =
      (4 / D) * (c * (α₁ * Real.sin (θ - φ) - (-α₂) * Real.cos (θ - φ))) by ring,
    mul_eq_zero, or_iff_right (div_ne_zero (by norm_num) hD.ne'),
    mul_eq_zero, or_iff_right hc, tan_eq_iff_sin_sub_cos hcos]

/-! ### Polar reduction and `O(2)` symmetry -/

private lemma integral_periodic_shift {f : ℝ → ℝ} (hf : Function.Periodic f (2 * π)) (s : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), f θ = ∫ θ' in (0 : ℝ)..(2 * π), f (θ' + s) := by
  have hs := hf.intervalIntegral_add_eq 0 s
  rw [zero_add, add_comm s (2 * π)] at hs
  rw [hs, intervalIntegral.integral_comp_add_right f s]; simp

private lemma integral_sin_add_mul_exp_cos_eq_zero {φ : ℝ} (hφ : φ = 0 ∨ φ = π) (κ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), Real.sin (φ + θ) * Real.exp (κ * Real.cos θ) = 0 := by
  have h0 : ∫ θ in (0 : ℝ)..(2 * π), Real.sin θ * Real.exp (κ * Real.cos θ) = 0 := by
    let g : ℝ → ℝ := fun θ ↦ Real.sin θ * Real.exp (κ * Real.cos θ)
    have hper : Function.Periodic g (2 * π) := fun θ ↦ by
      simp [g, Real.sin_add_two_pi, Real.cos_add_two_pi]
    have hshift := hper.intervalIntegral_add_eq 0 (-π)
    rw [zero_add, show -π + 2 * π = π by ring] at hshift
    have hneg := intervalIntegral.integral_comp_neg (a := -π) (b := π) g
    rw [neg_neg] at hneg
    have hodd : ∫ θ in -π..π, g (-θ) = -∫ θ in -π..π, g θ := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun θ _ ↦ by simp [g, Real.sin_neg, Real.cos_neg]
    change ∫ θ in (0 : ℝ)..(2 * π), g θ = 0; linarith
  rcases hφ with rfl | rfl
  · simpa using h0
  · have heq : (fun θ : ℝ ↦ Real.sin (π + θ) * Real.exp (κ * Real.cos θ)) =
        fun θ ↦ -(Real.sin θ * Real.exp (κ * Real.cos θ)) := by
      ext θ; rw [add_comm π θ, Real.sin_add_pi]; ring
    rw [heq, intervalIntegral.integral_neg, h0, neg_zero]

private lemma integral_exp_cos_sub_eq (κ α : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), Real.exp (κ * Real.cos (θ - α)) =
      ∫ θ' in (0 : ℝ)..(2 * π), Real.exp (κ * Real.cos θ') := by
  have hf : Function.Periodic (fun θ ↦ Real.exp (κ * Real.cos (θ - α))) (2 * π) := fun θ ↦ by
    dsimp only; rw [show θ + 2 * π - α = θ - α + 2 * π by ring, Real.cos_add_two_pi]
  rw [integral_periodic_shift hf α]; simp

private lemma integral_exp_cos_sub_mul_cos {φ : ℝ} (hφ : φ = 0 ∨ φ = π) (κ α : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), Real.exp (κ * Real.cos (θ - (φ + α))) * Real.cos θ =
      Real.cos α *
        ∫ θ' in (0 : ℝ)..(2 * π), Real.cos (φ + θ') * Real.exp (κ * Real.cos θ') := by
  have hf : Function.Periodic (fun θ ↦ Real.exp (κ * Real.cos (θ - (φ + α))) * Real.cos θ)
      (2 * π) := fun θ ↦ by
    dsimp only
    rw [show θ + 2 * π - (φ + α) = θ - (φ + α) + 2 * π by ring,
      Real.cos_add_two_pi, Real.cos_add_two_pi]
  rw [integral_periodic_shift hf (φ + α)]
  have hs : (fun θ' : ℝ ↦ Real.exp (κ * Real.cos (θ' + (φ + α) - (φ + α))) *
      Real.cos (θ' + (φ + α))) = fun θ' ↦ Real.cos α * (Real.cos (φ + θ') *
        Real.exp (κ * Real.cos θ')) - Real.sin α * (Real.sin (φ + θ') *
        Real.exp (κ * Real.cos θ')) := by
    ext θ'; have hc := Real.cos_add (φ + θ') α
    rw [show φ + θ' + α = θ' + (φ + α) by ring] at hc; simp [hc]; ring
  rw [hs, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_sin_add_mul_exp_cos_eq_zero hφ,
    mul_zero, sub_zero]

private lemma integral_exp_cos_sub_mul_sin {φ : ℝ} (hφ : φ = 0 ∨ φ = π) (κ α : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), Real.exp (κ * Real.cos (θ - (φ + α))) * Real.sin θ =
      Real.sin α *
        ∫ θ' in (0 : ℝ)..(2 * π), Real.cos (φ + θ') * Real.exp (κ * Real.cos θ') := by
  have hf : Function.Periodic (fun θ ↦ Real.exp (κ * Real.cos (θ - (φ + α))) * Real.sin θ)
      (2 * π) := fun θ ↦ by
    dsimp only
    rw [show θ + 2 * π - (φ + α) = θ - (φ + α) + 2 * π by ring,
      Real.cos_add_two_pi, Real.sin_add_two_pi]
  rw [integral_periodic_shift hf (φ + α)]
  have hs : (fun θ' : ℝ ↦ Real.exp (κ * Real.cos (θ' + (φ + α) - (φ + α))) *
      Real.sin (θ' + (φ + α))) = fun θ' ↦ Real.cos α * (Real.sin (φ + θ') *
        Real.exp (κ * Real.cos θ')) + Real.sin α * (Real.cos (φ + θ') *
        Real.exp (κ * Real.cos θ')) := by
    ext θ'; have hs' := Real.sin_add (φ + θ') α
    rw [show φ + θ' + α = θ' + (φ + α) by ring] at hs'; simp [hs']; ring
  rw [hs, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_sin_add_mul_exp_cos_eq_zero hφ,
    mul_zero, zero_add]

private lemma polar_exponent_eq (c D φ r ψ θ : ℝ) :
    -(4 * c / D) * (Real.cos (θ - φ) * (r * Real.cos ψ) +
      Real.sin (θ - φ) * (r * Real.sin ψ)) = -(4 * c * r / D) * Real.cos (θ - (φ + ψ)) := by
  have h := Real.cos_sub (θ - φ) ψ; rw [show θ - φ - ψ = θ - (φ + ψ) by ring] at h; rw [h]; ring

private lemma paper_polar_exponent_eq (c D φ r ψ θ : ℝ) :
    -(4 * c / D) * (Real.cos (θ - φ) * (r * Real.cos ψ) -
      Real.sin (θ - φ) * (r * Real.sin ψ)) = -(4 * c * r / D) * Real.cos (θ - (φ + (-ψ))) := by
  have h := Real.cos_add (θ - φ) ψ; rw [show θ - φ + ψ = θ - (φ + (-ψ)) by ring] at h; rw [h]; ring

/-- Polar-coordinate expression for the Gibbs partition function `gibbsZ`. -/
theorem gibbsZ_polar (c D φ r ψ : ℝ) :
    gibbsZ c D φ (r * Real.cos ψ) (r * Real.sin ψ) =
      ∫ θ' in (0 : ℝ)..(2 * π), Real.exp (-(4 * c * r / D) * Real.cos θ') := by
  rw [gibbsZ_apply]; simp_rw [polar_exponent_eq]; exact integral_exp_cos_sub_eq _ _

/-- First trigonometric moment `alpha1` of `gibbsDensity` in polar coordinates for
`φ ∈ {0, π}`. -/
theorem alpha1_gibbsDensity_polar {c D φ r ψ : ℝ} (hφ : φ = 0 ∨ φ = π) :
    alpha1 (gibbsDensity c D φ (r * Real.cos ψ) (r * Real.sin ψ)) =
      Real.cos ψ *
        ((∫ θ' in (0 : ℝ)..(2 * π),
            Real.cos (φ + θ') * Real.exp (-(4 * c * r / D) * Real.cos θ')) /
          (∫ θ' in (0 : ℝ)..(2 * π), Real.exp (-(4 * c * r / D) * Real.cos θ'))) := by
  rw [alpha1_apply]
  simp_rw [gibbsDensity_apply, div_mul_eq_mul_div, intervalIntegral.integral_div,
    gibbsZ_polar, polar_exponent_eq]
  rw [integral_exp_cos_sub_mul_cos hφ, mul_div_assoc]

/-- Second trigonometric moment `alpha2` of `gibbsDensity` in polar coordinates for
`φ ∈ {0, π}`. -/
theorem alpha2_gibbsDensity_polar {c D φ r ψ : ℝ} (hφ : φ = 0 ∨ φ = π) :
    alpha2 (gibbsDensity c D φ (r * Real.cos ψ) (r * Real.sin ψ)) =
      Real.sin ψ *
        ((∫ θ' in (0 : ℝ)..(2 * π),
            Real.cos (φ + θ') * Real.exp (-(4 * c * r / D) * Real.cos θ')) /
          (∫ θ' in (0 : ℝ)..(2 * π), Real.exp (-(4 * c * r / D) * Real.cos θ'))) := by
  rw [alpha2_apply]
  simp_rw [gibbsDensity_apply, div_mul_eq_mul_div, intervalIntegral.integral_div,
    gibbsZ_polar, polar_exponent_eq]
  rw [integral_exp_cos_sub_mul_sin hφ, mul_div_assoc]

/-- For fixed `φ ∈ {0, π}` and angle `ψ`, polar self-consistency of both Fourier moments holds
if and only if the scalar amplitude equation holds for `r`. -/
theorem polar_selfConsistency_iff_of_angle {c D φ r ψ : ℝ} (hφ : φ = 0 ∨ φ = π) :
    (alpha1 (gibbsDensity c D φ (r * Real.cos ψ) (r * Real.sin ψ)) = r * Real.cos ψ ∧
        alpha2 (gibbsDensity c D φ (r * Real.cos ψ) (r * Real.sin ψ)) = r * Real.sin ψ) ↔
      r = (∫ θ' in (0 : ℝ)..(2 * π),
          Real.cos (φ + θ') * Real.exp (-(4 * c * r / D) * Real.cos θ')) /
        (∫ θ' in (0 : ℝ)..(2 * π), Real.exp (-(4 * c * r / D) * Real.cos θ')) := by
  rw [alpha1_gibbsDensity_polar hφ, alpha2_gibbsDensity_polar hφ]
  set R : ℝ := (∫ θ' in (0 : ℝ)..(2 * π),
      Real.cos (φ + θ') * Real.exp (-(4 * c * r / D) * Real.cos θ')) /
    (∫ θ' in (0 : ℝ)..(2 * π), Real.exp (-(4 * c * r / D) * Real.cos θ'))
  exact ⟨fun ⟨h1, h2⟩ ↦ by
      have hsq : (R - r) ^ 2 = 0 := by nlinarith [Real.cos_sq_add_sin_sq ψ]
      linarith [sq_eq_zero_iff.mp hsq],
    fun hr ↦ by rw [← hr]; exact ⟨mul_comm _ _, mul_comm _ _⟩⟩

/-- `O(2)` polar self-consistency characterization for `φ ∈ {0, π}` simultaneously across all
angles `ψ : ℝ`. -/
theorem polar_selfConsistency_iff {c D φ r : ℝ} (hφ : φ = 0 ∨ φ = π) :
    (∀ ψ : ℝ,
        alpha1 (gibbsDensity c D φ (r * Real.cos ψ) (r * Real.sin ψ)) = r * Real.cos ψ ∧
        alpha2 (gibbsDensity c D φ (r * Real.cos ψ) (r * Real.sin ψ)) = r * Real.sin ψ) ↔
      r = (∫ θ' in (0 : ℝ)..(2 * π),
          Real.cos (φ + θ') * Real.exp (-(4 * c * r / D) * Real.cos θ')) /
        (∫ θ' in (0 : ℝ)..(2 * π), Real.exp (-(4 * c * r / D) * Real.cos θ')) :=
  ⟨fun h ↦ (polar_selfConsistency_iff_of_angle hφ (ψ := 0)).mp (h 0),
    fun hr ψ ↦ (polar_selfConsistency_iff_of_angle hφ (ψ := ψ)).mpr hr⟩

/-- Under the literal `cos(ψ - φ + θ)` integrand in `paperGibbsDensity`, the sine moment equals
`-r * sin ψ` whenever `r` satisfies the scalar equation (incompatible when `r * sin ψ ≠ 0`). -/
theorem erratum_polar_sin_sign {c D φ r ψ : ℝ} (hφ : φ = 0 ∨ φ = π)
    (hr : r = (∫ θ' in (0 : ℝ)..(2 * π),
        Real.cos (φ + θ') * Real.exp (-(4 * c * r / D) * Real.cos θ')) /
      (∫ θ' in (0 : ℝ)..(2 * π), Real.exp (-(4 * c * r / D) * Real.cos θ'))) :
    alpha2 (paperGibbsDensity c D φ (r * Real.cos ψ) (r * Real.sin ψ)) = -(r * Real.sin ψ) ∧
      (r * Real.sin ψ ≠ 0 →
        alpha2 (paperGibbsDensity c D φ (r * Real.cos ψ) (r * Real.sin ψ)) ≠
          r * Real.sin ψ) := by
  have hZ : paperGibbsZ c D φ (r * Real.cos ψ) (r * Real.sin ψ) =
      ∫ θ' in (0 : ℝ)..(2 * π), Real.exp (-(4 * c * r / D) * Real.cos θ') := by
    rw [paperGibbsZ_apply]; simp_rw [paper_polar_exponent_eq]; exact integral_exp_cos_sub_eq _ _
  have hα2 : alpha2 (paperGibbsDensity c D φ (r * Real.cos ψ) (r * Real.sin ψ)) =
      -(r * Real.sin ψ) := by
    rw [alpha2_apply]; simp_rw [paperGibbsDensity_apply, div_mul_eq_mul_div,
      intervalIntegral.integral_div, hZ, paper_polar_exponent_eq]
    rw [integral_exp_cos_sub_mul_sin hφ, Real.sin_neg, mul_div_assoc, ← hr]; ring
  exact ⟨hα2, fun hne heq ↦ hne (by linarith [hα2 ▸ heq])⟩

/-! ### Modified Bessel ratio equations -/

/-- Circle partition integral `∫ θ in 0..2π, exp (κ * cos θ) = 2π * I₀(κ)`. -/
theorem gibbsZ_polar_eq_two_pi_mul_besselI_zero (κ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), Real.exp (κ * Real.cos θ) = 2 * π * Real.besselI 0 κ := by
  have hper : Function.Periodic (fun θ ↦ Real.exp (κ * Real.cos θ)) (2 * π) := fun θ ↦ by
    simp [Real.cos_add_two_pi]
  have hshift := hper.intervalIntegral_add_eq 0 (-π)
  rw [zero_add, show -π + 2 * π = π by ring] at hshift
  have hbes := Real.integral_exp_mul_cos_mul_cos κ 0
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at hbes
  exact hshift.trans hbes

/-- First cosine moment `∫ θ in 0..2π, cos θ * exp (κ * cos θ) = 2π * I₁(κ)`. -/
theorem integral_cos_mul_exp_cos_eq_two_pi_mul_besselI_one (κ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), Real.cos θ * Real.exp (κ * Real.cos θ) =
      2 * π * Real.besselI 1 κ := by
  have hper : Function.Periodic (fun θ ↦ Real.cos θ * Real.exp (κ * Real.cos θ)) (2 * π) :=
    fun θ ↦ by simp [Real.cos_add_two_pi]
  have hshift := hper.intervalIntegral_add_eq 0 (-π)
  rw [zero_add, show -π + 2 * π = π by ring] at hshift
  have hbes := Real.integral_exp_mul_cos_mul_cos κ 1
  simp only [Nat.cast_one, one_mul] at hbes
  rw [hshift, ← hbes]; exact intervalIntegral.integral_congr fun θ _ ↦ by ring

private lemma besselI_zero_neg (κ : ℝ) : Real.besselI 0 (-κ) = Real.besselI 0 κ := by
  have h := Real.hasSum_besselI_natCast 0 (-κ)
  simp_rw [Nat.cast_zero, add_zero, neg_div, pow_mul, neg_sq, ← pow_mul] at h
  exact h.unique (by simpa using Real.hasSum_besselI_natCast 0 κ)

private lemma besselI_one_neg (κ : ℝ) : Real.besselI 1 (-κ) = -Real.besselI 1 κ := by
  have h : HasSum (fun j : ℕ ↦ -((-κ / 2) ^ (2 * j + 1) / (j.factorial * (j + 1).factorial)))
      (-Real.besselI 1 (-κ)) := by simpa using (Real.hasSum_besselI_natCast 1 (-κ)).neg
  have h2 : HasSum (fun j : ℕ ↦ (κ / 2) ^ (2 * j + 1) / (j.factorial * (j + 1).factorial))
      (-Real.besselI 1 (-κ)) := h.congr_fun fun j ↦ by
    rw [neg_div, neg_pow, show ((-1 : ℝ) ^ (2 * j + 1)) = -1 by simp [pow_add],
      neg_mul, one_mul, neg_div, neg_neg]
  linarith [h2.unique (by simpa using Real.hasSum_besselI_natCast 1 κ)]

private lemma besselIRatio_zero_eq_div (κ : ℝ) :
    Real.besselIRatio 0 κ = Real.besselI 1 κ / Real.besselI 0 κ := by
  rcases lt_trichotomy κ 0 with hneg | rfl | hpos
  · have h := Real.besselIRatio_eq_div 0 (neg_pos.mpr hneg)
    rw [zero_add, besselI_one_neg, besselI_zero_neg, Real.besselIRatio_neg, neg_div] at h
    linarith
  · simp
  · simpa using Real.besselIRatio_eq_div 0 hpos

/-- For `φ = 0`, polar self-consistency holds if and only if
`r = - Real.besselIRatio 0 (4 * c * r / D)`. -/
theorem selfConsistency_phi_zero_iff {c D r : ℝ} :
    (∀ ψ : ℝ,
        alpha1 (gibbsDensity c D 0 (r * Real.cos ψ) (r * Real.sin ψ)) = r * Real.cos ψ ∧
        alpha2 (gibbsDensity c D 0 (r * Real.cos ψ) (r * Real.sin ψ)) = r * Real.sin ψ) ↔
      r = -Real.besselIRatio 0 (4 * c * r / D) := by
  rw [polar_selfConsistency_iff (Or.inl rfl)]
  simp_rw [zero_add]
  rw [integral_cos_mul_exp_cos_eq_two_pi_mul_besselI_one,
    gibbsZ_polar_eq_two_pi_mul_besselI_zero, mul_div_mul_left _ _ Real.two_pi_pos.ne',
    ← besselIRatio_zero_eq_div, Real.besselIRatio_neg]

/-- For `φ = 0`, `0 < c`, and `0 < D`, `r = 0` is the unique nonnegative solution to
`r = - Real.besselIRatio 0 (4 * c * r / D)`. -/
theorem unique_orderParam_phi_zero {c D r : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hr : 0 ≤ r) (heq : r = -Real.besselIRatio 0 (4 * c * r / D)) : r = 0 := by
  have hnonneg : 0 ≤ Real.besselIRatio 0 (4 * c * r / D) :=
    Real.besselIRatio_nonneg (by norm_num) (by positivity)
  linarith

/-- For `φ = π`, polar self-consistency holds if and only if
`r = Real.besselIRatio 0 (4 * c * r / D)`. -/
theorem selfConsistency_phi_pi_iff {c D r : ℝ} :
    (∀ ψ : ℝ,
        alpha1 (gibbsDensity c D π (r * Real.cos ψ) (r * Real.sin ψ)) = r * Real.cos ψ ∧
        alpha2 (gibbsDensity c D π (r * Real.cos ψ) (r * Real.sin ψ)) = r * Real.sin ψ) ↔
      r = Real.besselIRatio 0 (4 * c * r / D) := by
  rw [polar_selfConsistency_iff (Or.inr rfl)]
  have hcos : (fun θ' : ℝ ↦ Real.cos (π + θ') * Real.exp (-(4 * c * r / D) * Real.cos θ')) =
      fun θ' ↦ -(Real.cos θ' * Real.exp (-(4 * c * r / D) * Real.cos θ')) := by
    ext θ'; rw [add_comm π θ', Real.cos_add_pi]; ring
  rw [hcos, intervalIntegral.integral_neg, integral_cos_mul_exp_cos_eq_two_pi_mul_besselI_one,
    gibbsZ_polar_eq_two_pi_mul_besselI_zero, neg_div, mul_div_mul_left _ _ Real.two_pi_pos.ne',
    ← besselIRatio_zero_eq_div, Real.besselIRatio_neg, neg_neg]

/-! ### Criticality `k_c = 2`, bifurcation branch `orderParam`, and square-root scaling -/

/-- Origin derivative `(d/dr)|_{r=0} A₀(k * r) = k / 2`. -/
theorem besselIRatio_scaled_hasDerivAt_zero (k : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Real.besselIRatio 0 (k * r)) (k / 2) 0 := by
  have hd0 : HasDerivAt (Real.besselIRatio 0) (2 * ((0 : ℝ) + 1))⁻¹ (k * 0) := by
    rw [mul_zero]; exact Real.hasDerivAt_besselIRatio_zero (ν := 0) (by norm_num)
  exact (hd0.comp (0 : ℝ) (by simpa using (hasDerivAt_id' (0 : ℝ)).const_mul k)).congr_deriv
    (by ring)

/-- Derivative of `x ↦ A₀(k * x)` for `0 < k` and `0 < r`, expressed via `I₀`, `I₁`, and `I₂`. -/
theorem besselIRatio_scaled_deriv_eq {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    deriv (fun x : ℝ ↦ Real.besselIRatio 0 (k * x)) r =
      k / 2 + (k / 2) * (Real.besselI 2 (k * r) / Real.besselI 0 (k * r)) -
        k * (Real.besselI 1 (k * r) / Real.besselI 0 (k * r)) ^ 2 := by
  have hkr : 0 < k * r := mul_pos hk hr
  have hd : HasDerivAt (fun x : ℝ ↦ Real.besselIRatio 0 (k * x)) _ r :=
    (Real.hasDerivAt_besselIRatio (ν := 0) (by norm_num) hkr.ne').comp r
      ((hasDerivAt_id' r).const_mul k)
  rw [hd.deriv, besselIRatio_zero_eq_div (k * r)]
  have hrec := Real.besselI_sub_besselI 1 hkr.ne'
  rw [sub_self, show (1 : ℝ) + 1 = 2 by norm_num] at hrec
  have hrec2 : Real.besselI 2 (k * r) =
      Real.besselI 0 (k * r) - 2 / (k * r) * Real.besselI 1 (k * r) := by linarith
  have hI0 : Real.besselI 0 (k * r) ≠ 0 := (Real.besselI_zero_left_pos (k * r)).ne'
  rw [hrec2]; field_simp [hk.ne', hr.ne', hI0]; ring

/-- In the subcritical and critical regime `0 ≤ k ≤ 2`, the only nonnegative solution to
`r = A₀(k * r)` is `r = 0`. -/
theorem orderParam_phi_pi_subcritical_unique {k r : ℝ} (hk0 : 0 ≤ k) (hk2 : k ≤ 2)
    (hr : 0 ≤ r) (heq : r = Real.besselIRatio 0 (k * r)) : r = 0 := by
  by_contra hr0
  have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  rcases hk0.eq_or_lt with rfl | hk_pos
  · rw [zero_mul, Real.besselIRatio_zero] at heq; exact hr0 heq
  · have hlt := Real.besselIRatio_div_lt_inv (ν := 0) le_rfl (mul_pos hk_pos hr_pos)
    rw [← heq, zero_add, mul_one, show r / (k * r) = k⁻¹ by field_simp [hr_pos.ne'],
      inv_lt_inv₀ hk_pos zero_lt_two] at hlt
    linarith

/-- For `2 < k`, there exists a unique `r ∈ (0, 1)` solving `r = A₀(k * r)`. -/
theorem existsUnique_pos_orderParam_phi_pi {k : ℝ} (hk : 2 < k) :
    ∃! r : ℝ, r ∈ Ioo (0 : ℝ) 1 ∧ r = Real.besselIRatio 0 (k * r) := by
  have hk_pos : 0 < k := by linarith
  have hcont : ContinuousOn (fun r : ℝ ↦ Real.besselIRatioDiv 0 (k * r)) (Icc 0 1) :=
    ((Real.continuous_besselIRatioDiv (by norm_num)).comp
      (continuous_const.mul continuous_id)).continuousOn
  have h0 : 1 / k < Real.besselIRatioDiv 0 (k * 0) := by
    rw [mul_zero, Real.besselIRatioDiv_zero (by norm_num), zero_add, mul_one, one_div]
    exact inv_strictAnti₀ zero_lt_two hk
  have h1 : Real.besselIRatioDiv 0 (k * 1) < 1 / k := by
    rw [mul_one, Real.besselIRatioDiv_eq_div 0 hk_pos.ne']
    exact div_lt_div_of_pos_right (Real.besselIRatio_lt_one (by norm_num) k) hk_pos
  obtain ⟨r, hr_icc, hr_eq⟩ := intermediate_value_Icc' zero_le_one hcont ⟨h1.le, h0.le⟩
  dsimp only at hr_eq
  have hr_ioo : r ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hr_icc.1 (by rintro rfl; linarith),
    lt_of_le_of_ne hr_icc.2 (by rintro rfl; linarith)⟩
  refine ⟨r, ⟨hr_ioo, ?_⟩, ?_⟩
  · rw [Real.besselIRatio_def, hr_eq]; field_simp [hk_pos.ne']
  · rintro r' ⟨hr'_ioo, hr'_eq⟩
    have hdiv2 : Real.besselIRatioDiv 0 (k * r') = 1 / k := by
      rw [Real.besselIRatioDiv_eq_div 0 (mul_pos hk_pos hr'_ioo.1).ne', ← hr'_eq]
      field_simp [hr'_ioo.1.ne']
    exact mul_left_cancel₀ hk_pos.ne' ((Real.strictAntiOn_besselIRatioDiv_Ioi (ν := 0) le_rfl).injOn
      (mul_pos hk_pos hr'_ioo.1) (mul_pos hk_pos hr_ioo.1) (hdiv2.trans hr_eq.symm))

/-- Bifurcation branch `r(k)` solving `r = A₀(k * r)` for `k > 2` (and `0` for `k ≤ 2`). -/
@[nolint defsWithUnderscore]
def orderParam (k : ℝ) : ℝ :=
  if hk : 2 < k then Classical.choose (existsUnique_pos_orderParam_phi_pi hk).exists else 0

/-- Unfolding definition of `orderParam`. -/
theorem orderParam_def (k : ℝ) : orderParam k =
    if hk : 2 < k then Classical.choose (existsUnique_pos_orderParam_phi_pi hk).exists else 0 := by
  rfl

/-- Below and at criticality `k ≤ 2`, `orderParam k = 0`. -/
@[simp] theorem orderParam_of_le_two {k : ℝ} (hk : k ≤ 2) : orderParam k = 0 := by
  rw [orderParam_def]; split_ifs <;> [linarith; rfl]

/-- Above criticality `2 < k`, `orderParam k ∈ (0, 1)`. -/
theorem orderParam_mem_Ioo {k : ℝ} (hk : 2 < k) : orderParam k ∈ Ioo (0 : ℝ) 1 := by
  rw [orderParam_def]; split_ifs
  exact (Classical.choose_spec (existsUnique_pos_orderParam_phi_pi hk).exists).1

/-- Above criticality `2 < k`, `0 < orderParam k`. -/
theorem orderParam_pos {k : ℝ} (hk : 2 < k) : 0 < orderParam k := (orderParam_mem_Ioo hk).1

/-- For every `k : ℝ`, `0 ≤ orderParam k`. -/
theorem orderParam_nonneg (k : ℝ) : 0 ≤ orderParam k :=
  if hk : 2 < k then (orderParam_pos hk).le else (orderParam_of_le_two (not_lt.mp hk)).ge

/-- Above criticality `2 < k`, `orderParam k < 1`. -/
theorem orderParam_lt_one {k : ℝ} (hk : 2 < k) : orderParam k < 1 := (orderParam_mem_Ioo hk).2

/-- Above criticality `2 < k`, `orderParam k` solves `r = A₀(k * r)`. -/
theorem orderParam_spec {k : ℝ} (hk : 2 < k) :
    orderParam k = Real.besselIRatio 0 (k * orderParam k) := by
  rw [orderParam_def]; split_ifs
  exact (Classical.choose_spec (existsUnique_pos_orderParam_phi_pi hk).exists).2

/-- Self-consistency equation `orderParam k = A₀(k * orderParam k)` holds for every `k : ℝ`. -/
theorem orderParam_eq (k : ℝ) : orderParam k = Real.besselIRatio 0 (k * orderParam k) :=
  if hk : 2 < k then orderParam_spec hk else by simp [orderParam_of_le_two (not_lt.mp hk)]

/-- Any positive solution `r > 0` to `r = A₀(k * r)` for `2 < k` equals `orderParam k`. -/
theorem orderParam_eq_of_pos {k r : ℝ} (hk : 2 < k) (hr : 0 < r)
    (heq : r = Real.besselIRatio 0 (k * r)) : r = orderParam k :=
  (existsUnique_pos_orderParam_phi_pi hk).unique
    ⟨⟨hr, by rw [heq]; exact Real.besselIRatio_lt_one (by norm_num) (k * r)⟩, heq⟩
    ⟨orderParam_mem_Ioo hk, orderParam_spec hk⟩

private lemma besselIRatioDiv_orderParam {k : ℝ} (hk : 2 < k) :
    Real.besselIRatioDiv 0 (k * orderParam k) = 1 / k := by
  rw [Real.besselIRatioDiv_eq_div 0 (mul_pos (by linarith) (orderParam_pos hk)).ne',
    ← orderParam_spec hk]
  field_simp [(orderParam_pos hk).ne']

/-- `orderParam` is strictly increasing on `[2, ∞)`. -/
theorem strictMonoOn_orderParam : StrictMonoOn orderParam (Ici (2 : ℝ)) := by
  intro k₁ hk₁ k₂ hk₂ hklt
  rcases hk₁.eq_or_lt with rfl | hk₁_gt
  · rw [orderParam_of_le_two le_rfl]; exact orderParam_pos hklt
  · have hr₁ := orderParam_pos hk₁_gt; have hk₂_gt := hk₁_gt.trans hklt
    have hkr₁ := mul_pos (by linarith : 0 < k₂) hr₁
    have hlt_ratio : orderParam k₁ < Real.besselIRatio 0 (k₂ * orderParam k₁) := by
      conv_lhs => rw [orderParam_spec hk₁_gt]
      exact (Real.strictMono_besselIRatio (by norm_num)).lt_iff_lt.mpr
        (mul_lt_mul_of_pos_right hklt hr₁)
    have hdiv_lt : Real.besselIRatioDiv 0 (k₂ * orderParam k₂) <
        Real.besselIRatioDiv 0 (k₂ * orderParam k₁) := by
      rw [besselIRatioDiv_orderParam hk₂_gt, Real.besselIRatioDiv_eq_div 0 hkr₁.ne',
        show 1 / k₂ = orderParam k₁ / (k₂ * orderParam k₁) by
          field_simp [(by linarith : k₂ ≠ 0), hr₁.ne']]
      exact div_lt_div_of_pos_right hlt_ratio hkr₁
    exact lt_of_mul_lt_mul_left (((Real.strictAntiOn_besselIRatioDiv_Ioi (ν := 0) le_rfl).lt_iff_gt
      (mul_pos (by linarith) (orderParam_pos hk₂_gt)) hkr₁).mp hdiv_lt) (by linarith)

/-- Right-hand continuity at criticality: `orderParam k → 0` as `k → 2⁺`. -/
theorem tendsto_orderParam_nhdsGT_two : Tendsto orderParam (𝓝[>] (2 : ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have h2ε : 0 < 2 * ε := by linarith
  have hdiv_pos := Real.besselIRatioDiv_pos (by norm_num : (-1 : ℝ) < 0) (2 * ε)
  have hk₀_gt : 2 < (Real.besselIRatioDiv 0 (2 * ε))⁻¹ := by
    rw [lt_inv_comm₀ zero_lt_two hdiv_pos]
    simpa [zero_add, mul_one] using Real.besselIRatioDiv_lt_inv (ν := 0) le_rfl h2ε
  filter_upwards [Ioo_mem_nhdsGT hk₀_gt] with k hk
  have hr_pos := orderParam_pos hk.1
  have hr_lt : orderParam k < ε := by
    by_contra! hge
    have hdiv_le := (Real.strictAntiOn_besselIRatioDiv_Ioi (ν := 0) le_rfl).antitoneOn h2ε
      (mul_pos (by linarith [hk.1]) hr_pos) (mul_le_mul hk.1.le hge hε.le (by linarith [hk.1]))
    rw [besselIRatioDiv_orderParam hk.1, one_div] at hdiv_le
    linarith [hk.2, (inv_le_comm₀ (by linarith [hk.1]) hdiv_pos).mp hdiv_le]
  rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]; exact hr_lt

/-- Large-coupling limit: `orderParam k → 1` as `k → +∞`. -/
theorem tendsto_orderParam_atTop : Tendsto orderParam atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let a : ℝ := max (1 / 2) (1 - ε / 2)
  have ha_pos : 0 < a := lt_max_of_lt_left (by norm_num)
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((Real.tendsto_besselIRatio_atTop 0).eventually
    (Ioi_mem_nhds (max_lt (by norm_num) (by linarith) : a < 1)))
  refine eventually_atTop.mpr ⟨max 3 (M / a), fun k hk ↦ ?_⟩
  have hk2 : 2 < k := by linarith [le_max_left 3 (M / a)]
  have hka_pos : 0 < k * a := mul_pos (by linarith) ha_pos
  have ha_lt_bes := hM (k * a) ((div_le_iff₀ ha_pos).mp (le_trans (le_max_right 3 (M / a)) hk))
  have hdiv_lt : Real.besselIRatioDiv 0 (k * orderParam k) < Real.besselIRatioDiv 0 (k * a) := by
    rw [besselIRatioDiv_orderParam hk2, Real.besselIRatioDiv_eq_div 0 hka_pos.ne',
      show 1 / k = a / (k * a) by field_simp [(by linarith : k ≠ 0), ha_pos.ne']]
    exact div_lt_div_of_pos_right ha_lt_bes hka_pos
  have ha_lt_r : a < orderParam k := lt_of_mul_lt_mul_left
    (((Real.strictAntiOn_besselIRatioDiv_Ioi (ν := 0) le_rfl).lt_iff_gt
      (mul_pos (by linarith) (orderParam_pos hk2)) hka_pos).mp hdiv_lt) (by linarith)
  have hr_lt1 := orderParam_lt_one hk2
  have h1a : 1 - ε < a := by linarith [le_max_right (1 / 2) (1 - ε / 2)]
  rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith

private lemma besselI_nat_taylor_bound (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |Real.besselI n x - ∑ j ∈ Finset.range 2,
        (x / 2) ^ (2 * j + n) / ((j.factorial : ℝ) * (j + n).factorial)| ≤
      Real.besselI n 1 * |x| ^ (4 + n) := by
  let f : ℝ → ℕ → ℝ := fun y j ↦ (y / 2) ^ (2 * j + n) / ((j.factorial : ℝ) * (j + n).factorial)
  have hs (y : ℝ) : HasSum (fun k ↦ f y (k + 2)) (Real.besselI n y - ∑ j ∈ Finset.range 2, f y j) :=
    (hasSum_nat_add_iff' 2).mpr (by simpa [f] using Real.hasSum_besselI_natCast n y)
  have hle (k : ℕ) : ‖f x (k + 2)‖ ≤ |x| ^ (4 + n) * f 1 (k + 2) := by
    have hpow : |(x / 2) ^ (2 * (k + 2) + n)| =
        |x| ^ (4 + n) * |x| ^ (2 * k) * (1 / 2 : ℝ) ^ (2 * (k + 2) + n) := by
      rw [show 2 * (k + 2) + n = (4 + n) + 2 * k by ring, abs_pow, abs_div, abs_two,
        div_pow, div_pow, one_pow, pow_add]; ring
    rw [Real.norm_eq_abs]; dsimp [f]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (k + 2).factorial * (k + 2 + n).factorial),
      hpow, show |x| ^ (4 + n) * |x| ^ (2 * k) * (1 / 2 : ℝ) ^ (2 * (k + 2) + n) /
        ((k + 2).factorial * (k + 2 + n).factorial) =
        |x| ^ (2 * k) * (|x| ^ (4 + n) * f 1 (k + 2)) by dsimp [f]; ring]
    exact mul_le_of_le_one_left (mul_nonneg (by positivity) (by dsimp [f]; positivity))
      (pow_le_one₀ (abs_nonneg x) hx)
  have hts : |Real.besselI n x - ∑ j ∈ Finset.range 2, f x j| ≤
      |x| ^ (4 + n) * (Real.besselI n 1 - ∑ j ∈ Finset.range 2, f 1 j) := by
    rw [← (hs x).tsum_eq, ← Real.norm_eq_abs, ← (hs 1).tsum_eq, ← tsum_mul_left]
    exact (norm_tsum_le_tsum_norm (hs x).summable.norm).trans
      ((hs x).summable.norm.tsum_le_tsum hle ((hs 1).summable.mul_left _))
  have hsum1 : 0 ≤ ∑ j ∈ Finset.range 2, f 1 j :=
    Finset.sum_nonneg fun j _ ↦ by dsimp [f]; positivity
  nlinarith [pow_nonneg (abs_nonneg x) (4 + n)]

/-- Fifth-order small-argument expansion of `Real.besselIRatio 0` at `0`:
`A₀(x) - (x / 2 - x ^ 3 / 16) = O(x ^ 5)` as `x → 0`. -/
theorem besselIRatio_zero_cubic_isBigO :
    (fun x : ℝ ↦ Real.besselIRatio 0 x - (x / 2 - x ^ 3 / 16)) =O[𝓝 0] (fun x : ℝ ↦ x ^ 5) := by
  have hball := Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one
  have hI0 : (fun x : ℝ ↦ Real.besselI 0 x - (1 + x ^ 2 / 4)) =O[𝓝 0] (fun x : ℝ ↦ x ^ 4) :=
    Asymptotics.IsBigO.of_bound (Real.besselI 0 1) (by
      filter_upwards [hball] with x hx; rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hx
      have hb := besselI_nat_taylor_bound 0 hx
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_zero,
        add_zero, Nat.factorial_zero, Nat.cast_zero, Nat.cast_one, mul_one, div_one,
        Nat.factorial_one] at hb
      rw [show (1 : ℝ) + (x / 2) ^ 2 = 1 + x ^ 2 / 4 by ring] at hb
      simpa [Real.norm_eq_abs, abs_pow] using hb)
  have hI1 : (fun x : ℝ ↦ Real.besselI 1 x - (x / 2 + x ^ 3 / 16)) =O[𝓝 0] (fun x : ℝ ↦ x ^ 5) :=
    Asymptotics.IsBigO.of_bound (Real.besselI 1 1) (by
      filter_upwards [hball] with x hx; rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hx
      have hb := besselI_nat_taylor_bound 1 hx
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_zero,
        Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, one_mul, pow_one, div_one,
        show (2 : ℕ) * 1 + 1 = 3 by decide, show 1 + 1 = 2 by decide, Nat.factorial_two,
        Nat.cast_ofNat] at hb
      rw [show x / 2 + (x / 2) ^ 3 / 2 = x / 2 + x ^ 3 / 16 by ring,
        show (4 : ℕ) + 1 = 5 by decide] at hb
      simpa [Real.norm_eq_abs, abs_pow] using hb)
  have hp : (fun x : ℝ ↦ x / 2 - x ^ 3 / 16) =O[𝓝 0] (fun x : ℝ ↦ x) :=
    Asymptotics.IsBigO.of_bound (1 : ℝ) (by
      filter_upwards [hball] with x hx; rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hx
      have hsq : x ^ 2 ≤ 1 := by nlinarith [abs_le.mp hx]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
        show x / 2 - x ^ 3 / 16 = x * (1 / 2 - x ^ 2 / 16) by ring, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg x)
        (abs_le.mpr ⟨by linarith [sq_nonneg x], by linarith [sq_nonneg x]⟩))
  have hcubic : (fun x : ℝ ↦ x ^ 5 / 64) =O[𝓝 0] (fun x : ℝ ↦ x ^ 5) :=
    ((Asymptotics.isBigO_refl (fun x : ℝ ↦ x ^ 5) (𝓝 0)).const_mul_left (1 / 64)).congr_left
      fun x ↦ by ring
  have hnum : (fun x : ℝ ↦ Real.besselI 1 x - (x / 2 - x ^ 3 / 16) * Real.besselI 0 x) =O[𝓝 0]
      (fun x : ℝ ↦ x ^ 5) :=
    ((hI1.sub ((hp.mul hI0).congr_right fun x ↦ by ring)).add hcubic).congr_left fun x ↦ by ring
  have hinv : (fun x : ℝ ↦ (Real.besselI 0 x)⁻¹) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
    Asymptotics.IsBigO.of_bound (1 : ℝ) (by
      filter_upwards with x; have h1 := Real.one_le_besselI_zero_left x
      rw [Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), Real.norm_eq_abs, abs_one, mul_one]
      exact inv_le_one_of_one_le₀ h1)
  refine (hinv.mul hnum).congr (fun x ↦ ?_) (fun x ↦ by ring)
  rw [besselIRatio_zero_eq_div]; field_simp [(Real.besselI_zero_left_pos x).ne']

/-- Square-root critical scaling at `k → 2⁺`:
`orderParam k / √(8 * (k - 2) / k ^ 3) → 1` and `orderParam k / √(2 * ((k - 2) / 2)) → 1`. -/
theorem orderParam_sqrt_asymptotic :
    Tendsto (fun k : ℝ ↦ orderParam k / Real.sqrt (8 * (k - 2) / k ^ 3)) (𝓝[>] 2) (𝓝 1) ∧
      Tendsto (fun k : ℝ ↦ orderParam k / Real.sqrt (2 * ((k - 2) / 2))) (𝓝[>] 2) (𝓝 1) := by
  have hx0 : Tendsto (fun k : ℝ ↦ k * orderParam k) (𝓝[>] (2 : ℝ)) (𝓝 0) := by
    simpa using (continuous_id.tendsto 2 |>.mono_left nhdsWithin_le_nhds).mul
      tendsto_orderParam_nhdsGT_two
  obtain ⟨C, _, hbd⟩ := (besselIRatio_zero_cubic_isBigO.comp_tendsto hx0).exists_pos
  have hquot_inv : Tendsto (fun k : ℝ ↦ (8 * (k - 2) / k ^ 3) / orderParam k ^ 2)
      (𝓝[>] (2 : ℝ)) (𝓝 1) := by
    have hzero : Tendsto (fun k : ℝ ↦ 16 * C * k ^ 2 * orderParam k ^ 2) (𝓝[>] (2 : ℝ)) (𝓝 0) := by
      have hk_lim : Tendsto (fun k : ℝ ↦ 16 * C * k ^ 2) (𝓝[>] (2 : ℝ)) (𝓝 (16 * C * 2 ^ 2)) :=
        ((by fun_prop : Continuous fun k : ℝ ↦ 16 * C * k ^ 2).tendsto 2).mono_left
          nhdsWithin_le_nhds
      simpa using hk_lim.mul (tendsto_orderParam_nhdsGT_two.pow 2)
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [hbd.bound, Ioo_mem_nhdsGT (by norm_num : (2 : ℝ) < 3),
      hzero.eventually (Metric.ball_mem_nhds (0 : ℝ) hε)] with k hkb hkIoo hzk
    have hk_pos : 0 < k := by linarith [hkIoo.1]
    have hr_pos : 0 < orderParam k := orderParam_pos hkIoo.1
    have hdiff : (8 * (k - 2) / k ^ 3) / orderParam k ^ 2 - 1 =
        -(16 / (k ^ 3 * orderParam k ^ 3)) * (Real.besselIRatio 0 (k * orderParam k) -
          (k * orderParam k / 2 - (k * orderParam k) ^ 3 / 16)) := by
      rw [← orderParam_spec hkIoo.1]; field_simp [hk_pos.ne', hr_pos.ne']; ring
    rw [Real.dist_eq, hdiff, abs_mul, abs_neg,
      abs_of_pos (by positivity : 0 < 16 / (k ^ 3 * orderParam k ^ 3))]
    have hk_norm := hkb; dsimp only [Function.comp_apply] at hk_norm
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (pow_pos (mul_pos hk_pos hr_pos) 5)] at hk_norm
    have hle : (16 / (k ^ 3 * orderParam k ^ 3)) * |Real.besselIRatio 0 (k * orderParam k) -
        (k * orderParam k / 2 - (k * orderParam k) ^ 3 / 16)| ≤
        16 * C * k ^ 2 * orderParam k ^ 2 := by
      calc _ ≤ (16 / (k ^ 3 * orderParam k ^ 3)) * (C * (k * orderParam k) ^ 5) :=
            mul_le_mul_of_nonneg_left hk_norm (by positivity)
        _ = 16 * C * k ^ 2 * orderParam k ^ 2 := by field_simp [hk_pos.ne', hr_pos.ne']
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (by positivity : 0 ≤ 16 * C * k ^ 2 * orderParam k ^ 2)] at hzk
    linarith
  have hsqrt1 : Tendsto (fun k : ℝ ↦ orderParam k / Real.sqrt (8 * (k - 2) / k ^ 3))
      (𝓝[>] (2 : ℝ)) (𝓝 1) := by
    have hst := (Real.continuous_sqrt.tendsto 1).comp
      (by simpa [inv_div] using hquot_inv.inv₀ one_ne_zero)
    rw [Real.sqrt_one] at hst
    refine hst.congr' ?_; filter_upwards [self_mem_nhdsWithin] with k (hk : 2 < k)
    rw [Function.comp_apply, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (orderParam_pos hk).le]
  have hscale : Tendsto (fun k : ℝ ↦ Real.sqrt (8 / k ^ 3)) (𝓝[>] (2 : ℝ)) (𝓝 1) := by
    have hcont : ContinuousAt (fun k : ℝ ↦ Real.sqrt (8 / k ^ 3)) 2 :=
      (continuousAt_const.div (continuousAt_id.pow 3) (by norm_num)).sqrt
    convert hcont.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num
  refine ⟨hsqrt1, ?_⟩
  simpa only [mul_one] using (hsqrt1.mul hscale).congr' (by
    filter_upwards [self_mem_nhdsWithin] with k (hk : 2 < k)
    have hk_pos : 0 < k := by linarith
    have hk2_pos : 0 < k - 2 := sub_pos.mpr hk
    rw [show 8 * (k - 2) / k ^ 3 = (2 * ((k - 2) / 2)) * (8 / k ^ 3) by ring,
      Real.sqrt_mul (by positivity : 0 ≤ 2 * ((k - 2) / 2)), ← div_div,
      div_mul_cancel₀ _ (Real.sqrt_pos.mpr (by positivity : 0 < 8 / k ^ 3)).ne'])

/-- Above criticality (`c / D > 1 / 2`) at `φ = π`, ergodicity breaks: there exist at least two
distinct `C^2` self-consistent stationary densities (`r` at `ψ = 0` and `ψ = π`). -/
theorem exists_distinct_stationary_gibbs_of_supercritical {c D : ℝ} (hD : 0 < D)
    (hcrit : 1 / 2 < c / D) :
    ∃ ρ₁ ρ₂ : ℝ → ℝ,
      IsRingDensity ρ₁ ∧ IsRingDensity ρ₂ ∧
        ContDiff ℝ 2 ρ₁ ∧ ContDiff ℝ 2 ρ₂ ∧
        (∀ θ, ringFPOperator c D π ρ₁ θ = 0) ∧
        (∀ θ, ringFPOperator c D π ρ₂ θ = 0) ∧ ρ₁ ≠ ρ₂ := by
  let k : ℝ := 4 * c / D
  have hk2 : 2 < k := by
    dsimp only [k]
    rw [lt_div_iff₀ hD]
    rw [lt_div_iff₀ hD] at hcrit
    linarith
  let r := orderParam k
  have hr_pos : 0 < r := orderParam_pos hk2
  have hsc : ∀ ψ : ℝ,
      alpha1 (gibbsDensity c D π (r * Real.cos ψ) (r * Real.sin ψ)) = r * Real.cos ψ ∧
      alpha2 (gibbsDensity c D π (r * Real.cos ψ) (r * Real.sin ψ)) = r * Real.sin ψ :=
    selfConsistency_phi_pi_iff.mpr (by
      show r = Real.besselIRatio 0 (4 * c * r / D)
      rw [show 4 * c * r / D = k * r by dsimp only [k]; ring]
      exact orderParam_spec hk2)
  have h0 := hsc 0
  have hpi := hsc π
  simp only [Real.cos_zero, mul_one, Real.sin_zero, mul_zero, Real.cos_pi, mul_neg,
    Real.sin_pi] at h0 hpi
  let ρ₁ := gibbsDensity c D π r 0
  let ρ₂ := gibbsDensity c D π (-r) 0
  have hcd₁ : ContDiff ℝ 2 ρ₁ := by dsimp only [ρ₁]; rw [gibbsDensity_def]; fun_prop
  have hcd₂ : ContDiff ℝ 2 ρ₂ := by dsimp only [ρ₂]; rw [gibbsDensity_def]; fun_prop
  refine ⟨ρ₁, ρ₂, isRingDensity_gibbsDensity _ _ _ _ _, isRingDensity_gibbsDensity _ _ _ _ _,
    hcd₁, hcd₂, (gibbsDensity_solves_fokkerPlanck c D π r 0 hD h0.1 h0.2).2,
    (gibbsDensity_solves_fokkerPlanck c D π (-r) 0 hD hpi.1 hpi.2).2, ?_⟩
  intro heq
  have ha := congrArg alpha1 heq
  rw [show alpha1 ρ₁ = r from h0.1, show alpha1 ρ₂ = -r from hpi.1] at ha
  linarith

/-- At `φ = π` and polar moments `(r cos ψ, r sin ψ)` with `r > 0`, `gibbsDensity` attains its
global maximum on the ring at `θ = ψ` (with `deriv = 0` and `α₁ tan(ψ - π) = α₂`). -/
theorem gibbsDensity_max_at_angle {c D r ψ : ℝ} (hc : 0 < c) (hD : 0 < D) (hr : 0 < r) :
    (∀ θ, gibbsDensity c D π (r * Real.cos ψ) (r * Real.sin ψ) θ ≤
        gibbsDensity c D π (r * Real.cos ψ) (r * Real.sin ψ) ψ) ∧
      (∀ θ, Real.cos (θ - ψ) < 1 →
        gibbsDensity c D π (r * Real.cos ψ) (r * Real.sin ψ) θ <
          gibbsDensity c D π (r * Real.cos ψ) (r * Real.sin ψ) ψ) ∧
      deriv (gibbsDensity c D π (r * Real.cos ψ) (r * Real.sin ψ)) ψ = 0 := by
  have hZ := gibbsZ_pos c D π (r * Real.cos ψ) (r * Real.sin ψ)
  have hexp : ∀ θ, -(4 * c / D) * (Real.cos (θ - π) * (r * Real.cos ψ) +
      Real.sin (θ - π) * (r * Real.sin ψ)) = (4 * c * r / D) * Real.cos (θ - ψ) := fun θ ↦ by
    rw [Real.cos_sub_pi, Real.sin_sub_pi, Real.cos_sub]; ring
  have hle : ∀ θ, gibbsDensity c D π (r * Real.cos ψ) (r * Real.sin ψ) θ ≤
      gibbsDensity c D π (r * Real.cos ψ) (r * Real.sin ψ) ψ := fun θ ↦ by
    simp only [gibbsDensity_apply, hexp, sub_self, Real.cos_zero, mul_one]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_of_le_one_right (by positivity) (Real.cos_le_one _))) hZ.le
  have hlt : ∀ θ, Real.cos (θ - ψ) < 1 →
      gibbsDensity c D π (r * Real.cos ψ) (r * Real.sin ψ) θ <
        gibbsDensity c D π (r * Real.cos ψ) (r * Real.sin ψ) ψ := fun θ hcos ↦ by
    simp only [gibbsDensity_apply, hexp, sub_self, Real.cos_zero, mul_one]
    exact div_lt_div_of_pos_right (Real.exp_lt_exp.mpr
      (by nlinarith [show 0 < 4 * c * r / D by positivity])) hZ
  have hder : deriv (gibbsDensity c D π (r * Real.cos ψ) (r * Real.sin ψ)) ψ = 0 := by
    rw [gibbsDensity_deriv_eq_zero_iff hD, Real.sin_sub_pi, Real.cos_sub_pi]; ring
  exact ⟨hle, hlt, hder⟩

/-- Uniqueness of the uniform stationary density in the subcritical/critical regime: when `0 < c`,
`0 < D`, `φ ∈ [0, 2π)`, and either `φ ≠ π` or `c / D ≤ 1 / 2`, any `C^2` positive normalized
`2π`-periodic stationary solution equals `(2π)⁻¹` everywhere (`:269`, `:335`). -/
theorem unique_stationary_of_subcritical {c D φ : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hφ : φ ∈ Ico 0 (2 * π)) (hsub : φ ≠ π ∨ c / D ≤ 1 / 2) {ρ : ℝ → ℝ}
    (hρ_dens : IsRingDensity ρ) (hρ_cd : ContDiff ℝ 2 ρ)
    (hfp : ∀ θ, ringFPOperator c D φ ρ θ = 0) (θ : ℝ) :
    ρ θ = (2 * π)⁻¹ := by
  rcases stationary_classification c D φ hc hD hφ hρ_dens hρ_cd hfp with
    ⟨_, _, hunif⟩ | ⟨hφ0pi, hgibbs⟩
  · exact hunif θ
  · let z : ℂ := ⟨alpha1 ρ, alpha2 ρ⟩
    let r : ℝ := ‖z‖
    let ψ : ℝ := z.arg
    have hr : 0 ≤ r := norm_nonneg z
    have ha1 : alpha1 ρ = r * Real.cos ψ := by simp [z, r, ψ]
    have ha2 : alpha2 ρ = r * Real.sin ψ := by simp [z, r, ψ]
    have hfun : ρ = gibbsDensity c D φ (r * Real.cos ψ) (r * Real.sin ψ) :=
      funext fun t ↦ by rw [hgibbs t, ha1, ha2]
    have h1 : alpha1 (gibbsDensity c D φ (r * Real.cos ψ) (r * Real.sin ψ)) =
        r * Real.cos ψ := by rw [← hfun, ha1]
    have h2 : alpha2 (gibbsDensity c D φ (r * Real.cos ψ) (r * Real.sin ψ)) =
        r * Real.sin ψ := by rw [← hfun, ha2]
    have hr_eq := (polar_selfConsistency_iff_of_angle hφ0pi).mp ⟨h1, h2⟩
    have hr0 : r = 0 := by
      rcases hφ0pi with rfl | rfl
      · have h0 := selfConsistency_phi_zero_iff.mp
          ((polar_selfConsistency_iff (Or.inl rfl)).mpr hr_eq)
        exact unique_orderParam_phi_zero hc hD hr h0
      · have hpi := selfConsistency_phi_pi_iff.mp
          ((polar_selfConsistency_iff (Or.inr rfl)).mpr hr_eq)
        have hcd : c / D ≤ 1 / 2 := hsub.resolve_left (not_not.mpr rfl)
        have hk0 : 0 ≤ 4 * c / D := by positivity
        have hk2 : 4 * c / D ≤ 2 := by
          rw [div_le_iff₀ hD]
          rw [div_le_iff₀ hD] at hcd
          linarith
        exact orderParam_phi_pi_subcritical_unique hk0 hk2 hr
          (by rw [show 4 * c / D * r = 4 * c * r / D by ring]; exact hpi)
    rw [hgibbs θ, ha1, ha2, hr0, zero_mul, zero_mul, gibbsDensity_apply]
    simp [gibbsZ_apply, intervalIntegral.integral_const, smul_eq_mul]

/-- Full `O(2)` circle of distinct localized stationary Gibbs densities in the supercritical
regime (`c / D > 1 / 2` at `φ = π`) parameterized by `ψ ∈ [0, 2π)` (`:269`, `:335`). -/
theorem o2_circle_stationary_gibbs_of_supercritical {c D : ℝ} (hD : 0 < D)
    (hcrit : 1 / 2 < c / D) :
    let r := orderParam (4 * c / D)
    let ρ_ψ := fun ψ ↦ gibbsDensity c D π (r * Real.cos ψ) (r * Real.sin ψ)
    0 < r ∧
      (∀ ψ : ℝ, IsRingDensity (ρ_ψ ψ) ∧
        (∀ θ, ringFPOperator c D π (ρ_ψ ψ) θ = 0) ∧
        alpha1 (ρ_ψ ψ) ^ 2 + alpha2 (ρ_ψ ψ) ^ 2 = r ^ 2) ∧
      (∀ ψ₁ ∈ Ico (0 : ℝ) (2 * π), ∀ ψ₂ ∈ Ico (0 : ℝ) (2 * π),
        ρ_ψ ψ₁ = ρ_ψ ψ₂ ↔ ψ₁ = ψ₂) := by
  intro r ρ_ψ
  have hk2 : 2 < 4 * c / D := by
    rw [lt_div_iff₀ hD]
    rw [lt_div_iff₀ hD] at hcrit
    linarith
  have hr_pos : 0 < r := orderParam_pos hk2
  have hsc : ∀ ψ : ℝ, alpha1 (ρ_ψ ψ) = r * Real.cos ψ ∧ alpha2 (ρ_ψ ψ) = r * Real.sin ψ :=
    selfConsistency_phi_pi_iff.mpr (by
      show r = Real.besselIRatio 0 (4 * c * r / D)
      rw [show 4 * c * r / D = (4 * c / D) * r by ring]
      exact orderParam_spec hk2)
  refine ⟨hr_pos, fun ψ ↦ ⟨isRingDensity_gibbsDensity _ _ _ _ _,
      (gibbsDensity_solves_fokkerPlanck c D π _ _ hD (hsc ψ).1 (hsc ψ).2).2, ?_⟩, ?_⟩
  · rw [(hsc ψ).1, (hsc ψ).2]
    calc (r * Real.cos ψ) ^ 2 + (r * Real.sin ψ) ^ 2
        = r ^ 2 * (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  · intro ψ₁ hψ₁ ψ₂ hψ₂
    refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
    have ha1 : r * Real.cos ψ₁ = r * Real.cos ψ₂ := by rw [← (hsc ψ₁).1, ← (hsc ψ₂).1, heq]
    have ha2 : r * Real.sin ψ₁ = r * Real.sin ψ₂ := by rw [← (hsc ψ₁).2, ← (hsc ψ₂).2, heq]
    have hcos_sub : Real.cos (ψ₁ - ψ₂) = 1 := by
      rw [Real.cos_sub, mul_left_cancel₀ hr_pos.ne' ha1, mul_left_cancel₀ hr_pos.ne' ha2,
        ← sq, ← sq]
      exact Real.cos_sq_add_sin_sq ψ₂
    have hzero := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hψ₁.1, hψ₂.2])
      (by linarith [hψ₁.2, hψ₂.1])).mp hcos_sub
    linarith

/-- Concrete existential witness (`c = 1, D = 1, φ = π, r = orderParam 4, ψ = π / 2`)
instantiating `erratum_polar_sin_sign` (Eqs. (22)–(23), `:294, 296`). -/
theorem erratum_polar_sin_sign_witness :
    ∃ c D φ r ψ : ℝ, 0 < c ∧ 0 < D ∧ (φ = 0 ∨ φ = π) ∧ 0 < r ∧
      r = (∫ θ' in (0 : ℝ)..(2 * π),
          Real.cos (φ + θ') * Real.exp (-(4 * c * r / D) * Real.cos θ')) /
        (∫ θ' in (0 : ℝ)..(2 * π), Real.exp (-(4 * c * r / D) * Real.cos θ')) ∧
      alpha2 (paperGibbsDensity c D φ (r * Real.cos ψ) (r * Real.sin ψ)) ≠
        r * Real.sin ψ := by
  let r := orderParam 4
  have hr_pos : 0 < r := orderParam_pos (by norm_num : (2 : ℝ) < 4)
  have hr_eq : r = (∫ θ' in (0 : ℝ)..(2 * π),
      Real.cos (π + θ') * Real.exp (-(4 * 1 * r / 1) * Real.cos θ')) /
    (∫ θ' in (0 : ℝ)..(2 * π), Real.exp (-(4 * 1 * r / 1) * Real.cos θ')) := by
    refine (polar_selfConsistency_iff (Or.inr rfl)).mp (selfConsistency_phi_pi_iff.mpr ?_)
    show r = Real.besselIRatio 0 (4 * 1 * r / 1)
    rw [show 4 * 1 * r / 1 = 4 * r by ring]
    exact orderParam_spec (by norm_num : (2 : ℝ) < 4)
  refine ⟨1, 1, π, r, π / 2, zero_lt_one, zero_lt_one, Or.inr rfl, hr_pos, hr_eq, ?_⟩
  refine (erratum_polar_sin_sign (Or.inr rfl) hr_eq).2 ?_
  rw [Real.sin_pi_div_two, mul_one]
  exact hr_pos.ne'

end Papers.arxiv_2406_15561
