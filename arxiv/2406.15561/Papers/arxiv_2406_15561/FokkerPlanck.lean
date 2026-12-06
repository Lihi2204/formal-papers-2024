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

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2406_15561.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.IntermediateValue
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Ratio
import TauCeti.Analysis.SpecialFunctions.BesselI

/-!
# Stationary Ring Fokker–Planck Equation and Invariant Densities

Stationary Fokker–Planck analysis of the self-interacting diffusion on `[0, 2π)` from
`arXiv:2406.15561v1`: drift reductions, empirical-occupation drift, probability current,
zero-current theorem, Gibbs densities, stationary classification, and non-autonomous equilibria.

## Main declarations

* `effectiveDrift_eq_neg_integral_deriv_potential`, `effectiveDrift_eq_trig`,
  `effectiveDrift_eq_phi_moments`, `effectiveDrift_periodic`, `effectiveDrift_smooth`,
  `integral_effectiveDrift_eq_zero`, `effectiveDrift_pi_eq_sine`: trigonometric expansions,
  regularity, and vanishing period average of `effectiveDrift`.
* `measureDrift_empiricalOccupation_eq`, `integral_cos_add_empiricalOccupation`,
  `integral_sin_add_empiricalOccupation`, `measureDrift_empiricalOccupation_eq_phi_moments`,
  `measureDrift_empiricalOccupation_pi_eq_sine`: empirical-occupation drift and phase-shifted
  moment identities.
* `alpha1_uniform`, `alpha2_uniform`, `effectiveDrift_uniform`, `uniform_solves_fokkerPlanck`,
  `ringFPOperator_eq_neg_deriv_ringFPCurrent`, `ringFPOperator_eq_zero_iff_current_const`,
  `integral_ringFPCurrent_eq`, `current_eq_of_const_periodic`,
  `current_eq_zero_of_pos_periodic`: stationary probability current, periodicity formula, and
  zero-current theorem.
* `logDeriv_eq_drift_of_current_zero`, `gibbsDensity_solves_fokkerPlanck`,
  `stationary_classification`, `stationary_iff_uniform_or_selfConsistent_gibbs`,
  `nonautonomous_equilibrium_iff`, `gibbsDensity_eq_exp_pos_integral`: Gibbs stationary family,
  full stationary classification, and non-autonomous flow equilibria.
* `sidPotential_phi_zero_extrema`, `sidPotential_phi_pi_extrema`: potential extrema at
  `φ = 0` and `φ = π`.
* `alpha1Phi_timeAvg_hasDerivAt`, `alpha2Phi_timeAvg_hasDerivAt`, `extendedDrift3D`,
  `extendedDrift3DInf`, `tendsto_extendedDrift3D_atTop`, `isRingSIDSolution_threeDim_drift`,
  `extendedFPOperator3D_eq`, `extendedFPOperator3DInf_eq_ringFPOperator`: Appendix A 3D
  Markovian embedding and long-time Fokker–Planck reduction.
* `erratum_statFokkerPlanckCurrent_sign`, `erratum_logDeriv_sign`,
  `erratum_paperGibbsDensity_not_stationary`, `paperGibbsDensity_not_selfConsistent_pi`,
  `erratum_integralExponent_sign`: source sign-discrepancy disproofs.

## Source correspondence

* `SIDRing_JPAResub.tex` (`arXiv:2406.15561v1`):
  §2.1 Eqs. (1)–(9) (`:109–184`), §2.2.1 Eqs. (10)–(19) (`:196–253`),
  Appendix A Eqs. (95)–(102) (`:863–930`).

## Formalization Notes

* Eq. (13) (`:215`): `+ c (α₁² + α₂²) sin φ / π` has the wrong sign
  (`erratum_statFokkerPlanckCurrent_sign`).
* Eq. (16) (`:229`): `(D/2) d ln ρ_inv / dθ = - F_{ρ_inv}(θ)` has the wrong sign
  (`erratum_logDeriv_sign`).
* Eqs. (17)–(19) (`:235–252`): `-2/D` and `- sin(θ - φ) α₂` (`paperGibbsDensity`) fail
  stationarity and self-consistency (`erratum_paperGibbsDensity_not_stationary`,
  `paperGibbsDensity_not_selfConsistent_pi`); the repaired family is `gibbsDensity`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Real Topology NNReal

namespace Papers.arxiv_2406_15561

/-! ### Effective drift, trigonometric reductions, and empirical occupation -/

private lemma integral_zero_two_pi_eq_neg_pi_pi (f : ℝ → ℝ)
    (hper : Function.Periodic f (2 * π)) :
    ∫ θ in (0 : ℝ)..(2 * π), f θ = ∫ θ in (-π)..π, f θ := by
  have hpi : -π + 2 * π = π := by ring
  rw [← zero_add (2 * π), hper.intervalIntegral_add_eq 0 (-π), hpi]

private lemma integral_zero_two_pi_shift (f : ℝ → ℝ)
    (hper : Function.Periodic f (2 * π)) (s : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), f θ = ∫ θ in (0 : ℝ)..(2 * π), f (θ + s) := by
  calc ∫ θ in (0 : ℝ)..(2 * π), f θ
      = ∫ θ in (0 : ℝ)..(0 + 2 * π), f θ := by rw [zero_add]
    _ = ∫ θ in s..(s + 2 * π), f θ := hper.intervalIntegral_add_eq 0 s
    _ = ∫ θ in (0 + s)..(2 * π + s), f θ := by rw [zero_add, add_comm s]
    _ = ∫ θ in (0 : ℝ)..(2 * π), f (θ + s) :=
        (intervalIntegral.integral_comp_add_right f s).symm

/-- The effective drift equals minus the density-weighted integral of the potential's
derivative. -/
theorem effectiveDrift_eq_neg_integral_deriv_potential (c φ : ℝ) (ρ : ℝ → ℝ) (θ' : ℝ) :
    - ∫ θ in (0 : ℝ)..(2 * π), deriv (fun t ↦ sidPotential c φ θ t) θ' * ρ θ =
      effectiveDrift c φ ρ θ' := by
  rw [effectiveDrift_apply]; congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hd : HasDerivAt (fun t ↦ sidPotential c φ θ t) (2 * c * Real.sin (θ - θ' + φ)) θ' := by
    simp_rw [sidPotential_apply]
    have harg : HasDerivAt (fun t : ℝ ↦ θ - t + φ) (-1) θ' := by
      simpa using ((hasDerivAt_const θ' θ).sub (hasDerivAt_id θ')).add_const φ
    exact ((harg.cos).const_mul (2 * c)).congr_deriv (by ring)
  rw [hd.deriv]

/-- Trigonometric moment expansion of the effective drift in terms of `alpha1` and `alpha2`. -/
theorem effectiveDrift_eq_trig (c φ : ℝ) {ρ : ℝ → ℝ}
    (hρ : IntervalIntegrable ρ volume 0 (2 * π)) (θ' : ℝ) :
    effectiveDrift c φ ρ θ' =
      2 * c * (alpha1 ρ * Real.sin (θ' - φ) - alpha2 ρ * Real.cos (θ' - φ)) := by
  rw [effectiveDrift_apply, alpha1_apply, alpha2_apply]
  have h1 := hρ.mul_continuousOn Real.continuous_cos.continuousOn
  have h2 := hρ.mul_continuousOn Real.continuous_sin.continuousOn
  have hid : (fun θ ↦ 2 * c * Real.sin (θ - θ' + φ) * ρ θ) =
      fun θ ↦ (2 * c * Real.cos (θ' - φ)) * (ρ θ * Real.sin θ) -
        (2 * c * Real.sin (θ' - φ)) * (ρ θ * Real.cos θ) := by
    ext θ; rw [show θ - θ' + φ = θ - (θ' - φ) by ring, Real.sin_sub]; ring
  rw [hid, intervalIntegral.integral_sub (h2.const_mul _) (h1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- Phase-shifted trigonometric moment reduction of the effective drift in terms of `alpha1Phi`
and `alpha2Phi`. -/
theorem effectiveDrift_eq_phi_moments (c φ : ℝ) {ρ : ℝ → ℝ}
    (hρ : IntervalIntegrable ρ volume 0 (2 * π)) (θ' : ℝ) :
    effectiveDrift c φ ρ θ' =
      -2 * c * (alpha2Phi φ ρ * Real.cos θ' - alpha1Phi φ ρ * Real.sin θ') := by
  rw [effectiveDrift_apply, alpha1Phi_apply, alpha2Phi_apply]
  have h1 := hρ.continuousOn_mul (by fun_prop : ContinuousOn (fun θ ↦ Real.cos (θ + φ)) _)
  have h2 := hρ.continuousOn_mul (by fun_prop : ContinuousOn (fun θ ↦ Real.sin (θ + φ)) _)
  have hid : (fun θ ↦ 2 * c * Real.sin (θ - θ' + φ) * ρ θ) =
      fun θ ↦ (2 * c * Real.cos θ') * (Real.sin (θ + φ) * ρ θ) -
        (2 * c * Real.sin θ') * (Real.cos (θ + φ) * ρ θ) := by
    ext θ; rw [show θ - θ' + φ = (θ + φ) - θ' by ring, Real.sin_sub]; ring
  rw [hid, intervalIntegral.integral_sub (h2.const_mul _) (h1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- The effective drift `effectiveDrift c φ ρ` is `2π`-periodic for any profile `ρ`. -/
theorem effectiveDrift_periodic (c φ : ℝ) (ρ : ℝ → ℝ) :
    Function.Periodic (effectiveDrift c φ ρ) (2 * π) := by
  intro θ'; simp only [effectiveDrift_apply]; congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [show θ - (θ' + 2 * π) + φ = θ - θ' + φ - 2 * π by ring, Real.sin_sub_two_pi]

/-- When `ρ` is integrable on `[0, 2π]`, the effective drift `effectiveDrift c φ ρ` is smooth. -/
theorem effectiveDrift_smooth (c φ : ℝ) {ρ : ℝ → ℝ}
    (hρ : IntervalIntegrable ρ volume 0 (2 * π)) :
    ContDiff ℝ ⊤ (effectiveDrift c φ ρ) := by
  rw [show effectiveDrift c φ ρ =
      fun θ' ↦ 2 * c * (alpha1 ρ * Real.sin (θ' - φ) - alpha2 ρ * Real.cos (θ' - φ)) from
    funext (effectiveDrift_eq_trig c φ hρ)]
  have hs : ContDiff ℝ ⊤ (fun θ' : ℝ ↦ Real.sin (θ' - φ)) :=
    Real.contDiff_sin.comp (contDiff_id.sub contDiff_const)
  have hc : ContDiff ℝ ⊤ (fun θ' : ℝ ↦ Real.cos (θ' - φ)) :=
    Real.contDiff_cos.comp (contDiff_id.sub contDiff_const)
  exact contDiff_const.mul ((contDiff_const.mul hs).sub (contDiff_const.mul hc))

/-- The effective drift has zero integral over `[0, 2π]`. -/
theorem integral_effectiveDrift_eq_zero (c φ : ℝ) {ρ : ℝ → ℝ}
    (hρ : IntervalIntegrable ρ volume 0 (2 * π)) :
    ∫ θ in (0 : ℝ)..(2 * π), effectiveDrift c φ ρ θ = 0 := by
  simp_rw [effectiveDrift_eq_trig c φ hρ]
  have hsin : IntervalIntegrable (fun θ ↦ Real.sin (θ - φ)) volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * π)
  have hcos : IntervalIntegrable (fun θ ↦ Real.cos (θ - φ)) volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * π)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hsin.const_mul _) (hcos.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right Real.sin φ,
    intervalIntegral.integral_comp_sub_right Real.cos φ, integral_sin, integral_cos,
    show Real.cos (2 * π - φ) = Real.cos (0 - φ) by simp [sub_eq_add_neg, add_comm],
    show Real.sin (2 * π - φ) = Real.sin (0 - φ) by simp [sub_eq_add_neg, add_comm]]
  ring

/-- Evaluating `measureDrift` on `empiricalOccupation X t` recovers the time-averaged pathwise
interaction drift. -/
theorem measureDrift_empiricalOccupation_eq (c φ : ℝ) {X : ℝ → ℝ} {t : ℝ}
    (hX : AEMeasurable X (volume.restrict (Ioc 0 t))) (ht : 0 < t) (θ' : ℝ) :
    measureDrift c φ (empiricalOccupation X t) θ' =
      -(1 / t) * ∫ s in (0 : ℝ)..t, 2 * c * Real.sin (X s - θ' + φ) := by
  rw [measureDrift_apply, empiricalOccupation_of_pos X ht]
  have hg : Continuous fun x : ℝ ↦ 2 * c * Real.sin (x - θ' + φ) := by fun_prop
  rw [integral_smul_measure, integral_map hX hg.stronglyMeasurable.aestronglyMeasurable,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal ht.le, ← one_div, smul_eq_mul,
    intervalIntegral.integral_of_le ht.le]
  ring

/-- Phase-shifted cosine moment of the empirical occupation measure `ρ_t` equals the time
average `(1 / t) ∫_0^t cos(X_u + φ) du` (Appendix A, Eq. (97)). -/
theorem integral_cos_add_empiricalOccupation {X : ℝ → ℝ} {t : ℝ}
    (hX : AEMeasurable X (volume.restrict (Ioc 0 t))) (ht : 0 < t) (φ : ℝ) :
    ∫ x, Real.cos (x + φ) ∂(empiricalOccupation X t) =
      (1 / t) * ∫ u in (0 : ℝ)..t, Real.cos (X u + φ) := by
  rw [empiricalOccupation_of_pos X ht]
  have hg : Continuous fun x : ℝ ↦ Real.cos (x + φ) := by fun_prop
  rw [integral_smul_measure, integral_map hX hg.stronglyMeasurable.aestronglyMeasurable,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal ht.le, ← one_div, smul_eq_mul,
    intervalIntegral.integral_of_le ht.le]

/-- Phase-shifted sine moment of the empirical occupation measure `ρ_t` equals the time
average `(1 / t) ∫_0^t sin(X_u + φ) du` (Appendix A, Eq. (97)). -/
theorem integral_sin_add_empiricalOccupation {X : ℝ → ℝ} {t : ℝ}
    (hX : AEMeasurable X (volume.restrict (Ioc 0 t))) (ht : 0 < t) (φ : ℝ) :
    ∫ x, Real.sin (x + φ) ∂(empiricalOccupation X t) =
      (1 / t) * ∫ u in (0 : ℝ)..t, Real.sin (X u + φ) := by
  rw [empiricalOccupation_of_pos X ht]
  have hg : Continuous fun x : ℝ ↦ Real.sin (x + φ) := by fun_prop
  rw [integral_smul_measure, integral_map hX hg.stronglyMeasurable.aestronglyMeasurable,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal ht.le, ← one_div, smul_eq_mul,
    intervalIntegral.integral_of_le ht.le]

private lemma intervalIntegrable_cos_add_of_aemeasurable {X : ℝ → ℝ} {t : ℝ}
    (hX : AEMeasurable X (volume.restrict (Ioc 0 t))) (ht : 0 < t) (φ : ℝ) :
    IntervalIntegrable (fun u ↦ Real.cos (X u + φ)) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
  refine (integrableOn_const (C := 1) (hs := measure_Ioc_lt_top.ne)).mono'
    (Real.continuous_cos.measurable.comp_aemeasurable (hX.add_const φ)).aestronglyMeasurable ?_
  exact Eventually.of_forall fun u ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _

private lemma intervalIntegrable_sin_add_of_aemeasurable {X : ℝ → ℝ} {t : ℝ}
    (hX : AEMeasurable X (volume.restrict (Ioc 0 t))) (ht : 0 < t) (φ : ℝ) :
    IntervalIntegrable (fun u ↦ Real.sin (X u + φ)) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
  refine (integrableOn_const (C := 1) (hs := measure_Ioc_lt_top.ne)).mono'
    (Real.continuous_sin.measurable.comp_aemeasurable (hX.add_const φ)).aestronglyMeasurable ?_
  exact Eventually.of_forall fun u ↦ by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _

/-- Phase-shifted trigonometric moment expansion of the empirical-occupation drift
`F_{ρ_t}(θ')` (Appendix A, Eq. (96)). -/
theorem measureDrift_empiricalOccupation_eq_phi_moments (c φ : ℝ) {X : ℝ → ℝ} {t : ℝ}
    (hX : AEMeasurable X (volume.restrict (Ioc 0 t))) (ht : 0 < t) (θ' : ℝ) :
    measureDrift c φ (empiricalOccupation X t) θ' =
      -2 * c * (((1 / t) * ∫ u in (0 : ℝ)..t, Real.sin (X u + φ)) * Real.cos θ' -
        ((1 / t) * ∫ u in (0 : ℝ)..t, Real.cos (X u + φ)) * Real.sin θ') := by
  rw [measureDrift_empiricalOccupation_eq c φ hX ht θ']
  have hsin := intervalIntegrable_sin_add_of_aemeasurable hX ht φ
  have hcos := intervalIntegrable_cos_add_of_aemeasurable hX ht φ
  have hid : (fun u ↦ 2 * c * Real.sin (X u - θ' + φ)) =
      fun u ↦ (2 * c * Real.cos θ') * Real.sin (X u + φ) -
        (2 * c * Real.sin θ') * Real.cos (X u + φ) := by
    ext u
    rw [show X u - θ' + φ = (X u + φ) - θ' by ring, Real.sin_sub]
    ring
  rw [hid, intervalIntegral.integral_sub (hsin.const_mul _) (hcos.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- At `φ = π`, the empirical-occupation drift equals `(1 / t) ∫_0^t 2 c sin(X_u - θ') du`
(Eq. (9)). -/
theorem measureDrift_empiricalOccupation_pi_eq_sine (c : ℝ) {X : ℝ → ℝ} {t : ℝ}
    (hX : AEMeasurable X (volume.restrict (Ioc 0 t))) (ht : 0 < t) (θ' : ℝ) :
    measureDrift c π (empiricalOccupation X t) θ' =
      (1 / t) * ∫ u in (0 : ℝ)..t, 2 * c * Real.sin (X u - θ') := by
  rw [measureDrift_empiricalOccupation_eq c π hX ht θ', neg_mul, ← mul_neg,
    ← intervalIntegral.integral_neg]
  congr 1
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [show X u - θ' + π = (X u - θ') + π by ring, Real.sin_add_pi]
  ring

/-! ### Stationary Fokker–Planck equation and first integral -/

/-- The first cosine moment of the uniform ring density vanishes. -/
theorem alpha1_uniform : alpha1 (fun _ : ℝ ↦ (2 * π)⁻¹) = 0 := by
  rw [alpha1_apply, intervalIntegral.integral_const_mul, integral_cos, Real.sin_two_pi,
    Real.sin_zero, sub_self, mul_zero]

/-- The first sine moment of the uniform ring density vanishes. -/
theorem alpha2_uniform : alpha2 (fun _ : ℝ ↦ (2 * π)⁻¹) = 0 := by
  rw [alpha2_apply, intervalIntegral.integral_const_mul, integral_sin, Real.cos_two_pi,
    Real.cos_zero, sub_self, mul_zero]

/-- The effective drift induced by the uniform ring density vanishes identically. -/
theorem effectiveDrift_uniform (c φ θ : ℝ) :
    effectiveDrift c φ (fun _ : ℝ ↦ (2 * π)⁻¹) θ = 0 := by
  rw [effectiveDrift_eq_trig c φ (continuous_const.intervalIntegrable 0 (2 * π)),
    alpha1_uniform, alpha2_uniform]; ring

/-- The uniform ring density `(2π)⁻¹` solves the stationary Fokker–Planck equation. -/
theorem uniform_solves_fokkerPlanck (c D φ θ : ℝ) :
    ringFPOperator c D φ (fun _ : ℝ ↦ (2 * π)⁻¹) θ = 0 := by
  rw [ringFPOperator_apply,
    show (fun t ↦ effectiveDrift c φ (fun _ : ℝ ↦ (2 * π)⁻¹) t * (2 * π)⁻¹) = fun _ ↦ (0 : ℝ)
      from funext fun t ↦ by rw [effectiveDrift_uniform, zero_mul],
    show deriv (fun _ : ℝ ↦ (2 * π)⁻¹) = fun _ ↦ (0 : ℝ) from funext fun _ ↦ deriv_const _ _]
  simp

/-- For any `C^2` profile, the stationary Fokker–Planck operator equals minus the derivative of
the stationary probability current. -/
theorem ringFPOperator_eq_neg_deriv_ringFPCurrent (c D φ : ℝ) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ 2 ρ) (θ : ℝ) :
    ringFPOperator c D φ ρ θ = - deriv (ringFPCurrent c D φ ρ) θ := by
  rw [ringFPOperator_apply]
  have hρ_int := hρ.continuous.intervalIntegrable (μ := volume) 0 (2 * π)
  have hdrift_diff : DifferentiableAt ℝ (effectiveDrift c φ ρ) θ :=
    (effectiveDrift_smooth c φ hρ_int).differentiable (by decide) θ
  have hsub : HasDerivAt (ringFPCurrent c D φ ρ)
      (deriv (fun t ↦ effectiveDrift c φ ρ t * ρ t) θ - (D / 2) * deriv (deriv ρ) θ) θ := by
    rw [ringFPCurrent_def]
    exact (hdrift_diff.mul ((hρ.differentiable (by decide)) θ)).hasDerivAt.sub
      ((hρ.differentiable_deriv_two θ).hasDerivAt.const_mul (D / 2))
  rw [hsub.deriv]; ring

/-- A `C^2` profile solves the stationary Fokker–Planck equation everywhere if and only if its
stationary probability current is constant. -/
theorem ringFPOperator_eq_zero_iff_current_const (c D φ : ℝ) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ 2 ρ) :
    (∀ θ, ringFPOperator c D φ ρ θ = 0) ↔ ∃ J : ℝ, ∀ θ, ringFPCurrent c D φ ρ θ = J := by
  constructor
  · intro hfp
    have hderiv0 : ∀ θ, deriv (ringFPCurrent c D φ ρ) θ = 0 := fun θ ↦ by
      have h := hfp θ; rw [ringFPOperator_eq_neg_deriv_ringFPCurrent c D φ hρ θ] at h; linarith
    have hρ_int := hρ.continuous.intervalIntegrable (μ := volume) 0 (2 * π)
    have hdiff : Differentiable ℝ (ringFPCurrent c D φ ρ) := by
      rw [ringFPCurrent_def]
      exact ((effectiveDrift_smooth c φ hρ_int).differentiable (by decide) |>.mul
        (hρ.differentiable (by decide))).sub (hρ.differentiable_deriv_two.const_mul (D / 2))
    exact ⟨ringFPCurrent c D φ ρ 0, fun θ ↦ is_const_of_deriv_eq_zero hdiff hderiv0 θ 0⟩
  · rintro ⟨J, hJ⟩ θ
    rw [ringFPOperator_eq_neg_deriv_ringFPCurrent c D φ hρ θ,
      show ringFPCurrent c D φ ρ = fun _ ↦ J from funext hJ, deriv_const, neg_zero]

/-! ### Periodicity current formula, zero-current theorem, and current sign erratum -/

private lemma intervalIntegral_drift_mul_eq (c φ : ℝ) {ρ : ℝ → ℝ}
    (hρ : IntervalIntegrable ρ volume 0 (2 * π)) :
    ∫ θ in (0 : ℝ)..(2 * π), effectiveDrift c φ ρ θ * ρ θ =
      -(2 * c * (alpha1 ρ ^ 2 + alpha2 ρ ^ 2) * Real.sin φ) := by
  have hid : (fun θ ↦ effectiveDrift c φ ρ θ * ρ θ) =
      fun θ ↦ (2 * c * Real.cos φ * alpha1 ρ) * (ρ θ * Real.sin θ) -
        (2 * c * Real.cos φ * alpha2 ρ) * (ρ θ * Real.cos θ) -
        (2 * c * Real.sin φ * alpha1 ρ) * (ρ θ * Real.cos θ) -
        (2 * c * Real.sin φ * alpha2 ρ) * (ρ θ * Real.sin θ) := by
    ext θ; rw [effectiveDrift_eq_trig c φ hρ, Real.sin_sub, Real.cos_sub]; ring
  have h1 := hρ.mul_continuousOn Real.continuous_cos.continuousOn
  have h2 := hρ.mul_continuousOn Real.continuous_sin.continuousOn
  rw [hid, intervalIntegral.integral_sub (((h2.const_mul _).sub (h1.const_mul _)).sub
      (h1.const_mul _)) (h2.const_mul _),
    intervalIntegral.integral_sub ((h2.const_mul _).sub (h1.const_mul _)) (h1.const_mul _),
    intervalIntegral.integral_sub (h2.const_mul _) (h1.const_mul _)]
  simp only [intervalIntegral.integral_const_mul, ← alpha1_apply, ← alpha2_apply]; ring

/-- Period-averaged stationary Fokker–Planck probability current of a `2π`-periodic `C^1`
profile `ρ`. -/
theorem integral_ringFPCurrent_eq (c D φ : ℝ) {ρ : ℝ → ℝ}
    (hper : Function.Periodic ρ (2 * π)) (hρ : ContDiff ℝ 1 ρ) :
    (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ringFPCurrent c D φ ρ θ =
      -(c * (alpha1 ρ ^ 2 + alpha2 ρ ^ 2) * Real.sin φ / π) := by
  have hρ_int := hρ.continuous.intervalIntegrable (μ := volume) 0 (2 * π)
  have hdrift_mul_int :=
    hρ_int.continuousOn_mul (effectiveDrift_smooth c φ hρ_int).continuous.continuousOn
  have hderiv_int := hρ.continuous_deriv_one.intervalIntegrable (μ := volume) 0 (2 * π)
  rw [show (fun θ ↦ ringFPCurrent c D φ ρ θ) =
      fun θ ↦ effectiveDrift c φ ρ θ * ρ θ - (D / 2) * deriv ρ θ from
    funext (ringFPCurrent_apply c D φ ρ),
    intervalIntegral.integral_sub hdrift_mul_int (hderiv_int.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral_drift_mul_eq c φ hρ_int]
  have hftc : ∫ θ in (0 : ℝ)..(2 * π), deriv ρ θ = 0 := by
    rw [intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hρ.differentiable_one x) hderiv_int]
    have hp := hper 0; rw [zero_add] at hp; linarith
  rw [hftc, mul_zero, sub_zero]; field_simp [Real.pi_ne_zero]

/-- If a `2π`-periodic `C^1` profile has constant probability current `J`, then `J` satisfies the
periodicity current formula. -/
theorem current_eq_of_const_periodic (c D φ J : ℝ) {ρ : ℝ → ℝ}
    (hper : Function.Periodic ρ (2 * π)) (hρ : ContDiff ℝ 1 ρ)
    (hJ : ∀ θ, ringFPCurrent c D φ ρ θ = J) :
    J = -(c * (alpha1 ρ ^ 2 + alpha2 ρ ^ 2) * Real.sin φ / π) := by
  have h := integral_ringFPCurrent_eq c D φ hper hρ
  have hconst : ∫ θ in (0 : ℝ)..(2 * π), ringFPCurrent c D φ ρ θ = 2 * π * J := by
    simp_rw [hJ, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [hconst, ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul] at h; exact h

/-- Disproof of the literal `+ c (α₁² + α₂²) sin φ / π` formula for the stationary current:
at `c = 1, D = 1, φ = π / 2` and `ρ(θ) = (2 + cos θ) / (4π)`, the period-averaged current is
negative whereas the literal formula is strictly positive. -/
theorem erratum_statFokkerPlanckCurrent_sign :
    ¬ (∀ (c D φ : ℝ) (ρ : ℝ → ℝ), 0 < c → 0 < D → φ ∈ Ico 0 (2 * π) →
      IsRingDensity ρ → ContDiff ℝ ⊤ ρ →
      (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ringFPCurrent c D φ ρ θ =
        c * (alpha1 ρ ^ 2 + alpha2 ρ ^ 2) * Real.sin φ / π) := by
  intro hall
  let ρ : ℝ → ℝ := fun θ ↦ (2 + Real.cos θ) / (4 * π)
  have hper : Function.Periodic ρ (2 * π) := fun θ ↦ by simp [ρ, Real.cos_add_two_pi]
  have hnorm : ∫ θ in (0 : ℝ)..(2 * π), ρ θ = 1 := by
    rw [show ρ = fun θ ↦ (4 * π)⁻¹ * (2 + Real.cos θ) from funext fun θ ↦ by dsimp [ρ]; ring,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 (2 * π))
        (Continuous.intervalIntegrable (by fun_prop) 0 (2 * π)),
      intervalIntegral.integral_const, integral_cos]
    simp only [sub_zero, smul_eq_mul, Real.sin_two_pi, Real.sin_zero, sub_self, add_zero]
    field_simp [Real.pi_ne_zero]; ring
  have hcd : ContDiff ℝ ⊤ ρ := (contDiff_const.add Real.contDiff_cos).div_const (4 * π)
  have ha1 : alpha1 ρ = 1 / 4 := by
    rw [alpha1_apply, show (fun θ ↦ ρ θ * Real.cos θ) =
        fun θ ↦ (4 * π)⁻¹ * (2 * Real.cos θ + Real.cos θ ^ 2) from
      funext fun θ ↦ by dsimp [ρ]; ring, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 (2 * π))
        (Continuous.intervalIntegrable (by fun_prop) 0 (2 * π)),
      intervalIntegral.integral_const_mul, integral_cos, integral_cos_sq]
    simp only [Real.sin_two_pi, Real.sin_zero, sub_self, mul_zero, zero_add]
    field_simp [Real.pi_ne_zero]; ring
  have hfalse := hall 1 1 (π / 2) ρ zero_lt_one zero_lt_one
    ⟨by positivity, by linarith [Real.pi_pos]⟩ ((isRingDensity_iff ρ).mpr
      ⟨hper, fun θ ↦ div_pos (by linarith [Real.neg_one_le_cos θ]) (by positivity), hnorm⟩) hcd
  rw [integral_ringFPCurrent_eq 1 1 (π / 2) hper (hcd.of_le (by simp)), ha1,
    Real.sin_pi_div_two] at hfalse
  simp only [one_mul, mul_one] at hfalse
  have hsq_pos : 0 < ((1 / 4 : ℝ) ^ 2 + alpha2 ρ ^ 2) / π := div_pos (by positivity) Real.pi_pos
  linarith

private noncomputable def driftPotential (c φ : ℝ) (ρ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  -2 * c * (alpha1 ρ * Real.cos (θ - φ) + alpha2 ρ * Real.sin (θ - φ))

private lemma driftPotential_periodic (c φ : ℝ) (ρ : ℝ → ℝ) :
    Function.Periodic (driftPotential c φ ρ) (2 * π) := fun θ ↦ by
  simp only [driftPotential, add_sub_right_comm, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma hasDerivAt_integratingFactor_mul (c D φ J : ℝ) (hD : D ≠ 0) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ 1 ρ) (hJ : ∀ θ, ringFPCurrent c D φ ρ θ = J) (θ : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (-(2 / D) * driftPotential c φ ρ t) * ρ t)
      (-(2 * J / D) * Real.exp (-(2 / D) * driftPotential c φ ρ θ)) θ := by
  have hρ_int := hρ.continuous.intervalIntegrable (μ := volume) 0 (2 * π)
  have hsub : HasDerivAt (fun t : ℝ ↦ t - φ) 1 θ := by
    simpa using (hasDerivAt_id θ).sub_const φ
  have hΦ : HasDerivAt (driftPotential c φ ρ) (effectiveDrift c φ ρ θ) θ :=
    ((((Real.hasDerivAt_cos (θ - φ)).comp θ hsub).const_mul (alpha1 ρ) |>.fun_add
      (((Real.hasDerivAt_sin (θ - φ)).comp θ hsub).const_mul (alpha2 ρ))).const_mul
      (-2 * c)).congr_deriv (by rw [effectiveDrift_eq_trig c φ hρ_int]; ring)
  have hprod := (hΦ.const_mul (-(2 / D))).exp.mul (hρ.differentiable_one θ).hasDerivAt
  have hcur := hJ θ; rw [ringFPCurrent_apply] at hcur
  refine hprod.congr_deriv ?_
  have halg : -(2 * J / D) = -(2 / D) * (effectiveDrift c φ ρ θ * ρ θ - (D / 2) * deriv ρ θ) := by
    rw [hcur]; field_simp [hD]
  rw [halg]; field_simp [hD]; ring

/-- **Zero-current theorem**: for positive diffusion `0 < D`, any `2π`-periodic `C^1` profile `ρ`
with constant stationary probability current `J` must have `J = 0`. -/
theorem current_eq_zero_of_pos_periodic (c D φ J : ℝ) (hD : 0 < D) {ρ : ℝ → ℝ}
    (hper : Function.Periodic ρ (2 * π)) (hρ : ContDiff ℝ 1 ρ)
    (hJ : ∀ θ, ringFPCurrent c D φ ρ θ = J) :
    J = 0 := by
  let ψ : ℝ → ℝ := fun t ↦ Real.exp (-(2 / D) * driftPotential c φ ρ t) * ρ t
  have hint_pos : 0 < ∫ θ in (0 : ℝ)..(2 * π), Real.exp (-(2 / D) * driftPotential c φ ρ θ) :=
    intervalIntegral.intervalIntegral_pos_of_pos
      (Continuous.intervalIntegrable (by dsimp only [driftPotential]; fun_prop) 0 (2 * π))
      (fun _ ↦ Real.exp_pos _) Real.two_pi_pos
  have hftc : ∫ θ in (0 : ℝ)..(2 * π),
      -(2 * J / D) * Real.exp (-(2 / D) * driftPotential c φ ρ θ) = ψ (2 * π) - ψ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ ↦ hasDerivAt_integratingFactor_mul c D φ J hD.ne' hρ hJ θ)
      (Continuous.intervalIntegrable (by dsimp only [driftPotential]; fun_prop) 0 (2 * π))
  have hψ_diff : ψ (2 * π) - ψ 0 = 0 := by
    have hp : ψ (0 + 2 * π) = ψ 0 := by simp only [ψ, driftPotential_periodic c φ ρ 0, hper 0]
    rw [zero_add] at hp; linarith
  rw [hψ_diff, intervalIntegral.integral_const_mul] at hftc
  have hcoeff : -(2 * J / D) = 0 := (mul_eq_zero.mp hftc).resolve_right hint_pos.ne'
  field_simp [hD.ne'] at hcoeff; linarith

/-! ### Log-derivative, Gibbs solutions, classification, and non-autonomous equilibria -/

/-- Where the stationary probability current vanishes and `ρ(θ) > 0`, the scaled logarithmic
derivative `(D / 2) (d/dθ) log(ρ(θ))` equals `+F_ρ(θ)`. -/
theorem logDeriv_eq_drift_of_current_zero (c D φ : ℝ) {ρ : ℝ → ℝ} {θ : ℝ}
    (hρ_pos : 0 < ρ θ) (hρ_diff : DifferentiableAt ℝ ρ θ)
    (hJ : ringFPCurrent c D φ ρ θ = 0) :
    (D / 2) * deriv (fun t ↦ Real.log (ρ t)) θ = effectiveDrift c φ ρ θ := by
  rw [ringFPCurrent_apply] at hJ; rw [(hρ_diff.hasDerivAt.log hρ_pos.ne').deriv]
  have hEq : (D / 2) * deriv ρ θ = effectiveDrift c φ ρ θ * ρ θ := by linarith
  calc (D / 2) * (deriv ρ θ / ρ θ) = ((D / 2) * deriv ρ θ) / ρ θ := by ring
    _ = (effectiveDrift c φ ρ θ * ρ θ) / ρ θ := by rw [hEq]
    _ = effectiveDrift c φ ρ θ := mul_div_cancel_right₀ _ hρ_pos.ne'

private lemma gibbsDensity_contDiff (c D φ α₁ α₂ : ℝ) :
    ContDiff ℝ ⊤ (gibbsDensity c D φ α₁ α₂) := by
  rw [gibbsDensity_def]
  have hcos : ContDiff ℝ ⊤ (fun θ : ℝ ↦ Real.cos (θ - φ)) :=
    Real.contDiff_cos.comp (contDiff_id.sub contDiff_const)
  have hsin : ContDiff ℝ ⊤ (fun θ : ℝ ↦ Real.sin (θ - φ)) :=
    Real.contDiff_sin.comp (contDiff_id.sub contDiff_const)
  exact (Real.contDiff_exp.comp
    (contDiff_const.mul ((hcos.mul contDiff_const).add (hsin.mul contDiff_const)))).div_const _

/-- Any self-consistent Gibbs density `gibbsDensity c D φ α₁ α₂` (for `0 < D`) has vanishing
probability current and solves the stationary Fokker–Planck equation everywhere. -/
theorem gibbsDensity_solves_fokkerPlanck (c D φ α₁ α₂ : ℝ) (hD : 0 < D)
    (h1 : alpha1 (gibbsDensity c D φ α₁ α₂) = α₁)
    (h2 : alpha2 (gibbsDensity c D φ α₁ α₂) = α₂) :
    (∀ θ, ringFPCurrent c D φ (gibbsDensity c D φ α₁ α₂) θ = 0) ∧
      (∀ θ, ringFPOperator c D φ (gibbsDensity c D φ α₁ α₂) θ = 0) := by
  let ρ := gibbsDensity c D φ α₁ α₂
  have hρ_cd : ContDiff ℝ ⊤ ρ := gibbsDensity_contDiff c D φ α₁ α₂
  have hρ_int := hρ_cd.continuous.intervalIntegrable (μ := volume) 0 (2 * π)
  have hJ : ∀ θ, ringFPCurrent c D φ ρ θ = 0 := fun θ ↦ by
    rw [ringFPCurrent_apply, effectiveDrift_eq_trig c φ hρ_int, h1, h2]
    have hsub : HasDerivAt (fun t : ℝ ↦ t - φ) 1 θ := by
      simpa using (hasDerivAt_id θ).sub_const φ
    have hexp := ((((Real.hasDerivAt_cos (θ - φ)).comp θ hsub).mul_const α₁ |>.fun_add
      (((Real.hasDerivAt_sin (θ - φ)).comp θ hsub).mul_const α₂)).const_mul (-(4 * c / D))).exp
    have hderiv : HasDerivAt ρ
        (ρ θ * (-(4 * c / D) * (-Real.sin (θ - φ) * α₁ + Real.cos (θ - φ) * α₂))) θ := by
      change HasDerivAt (fun θ ↦ gibbsDensity c D φ α₁ α₂ θ) _ θ; simp_rw [gibbsDensity_apply]
      exact (hexp.div_const (gibbsZ c D φ α₁ α₂)).congr_deriv
        (by simp only [Function.comp_apply, ρ, gibbsDensity_apply]; ring)
    rw [hderiv.deriv]; field_simp [hD.ne']; ring
  refine ⟨hJ, fun θ ↦ ?_⟩
  rw [ringFPOperator_eq_neg_deriv_ringFPCurrent c D φ (hρ_cd.of_le (by simp)) θ,
    show ringFPCurrent c D φ ρ = fun _ ↦ (0 : ℝ) from funext hJ, deriv_const, neg_zero]

private lemma alpha1_gibbs_pi_eq_besselIRatio {r : ℝ} (hr : 0 < r) :
    alpha1 (gibbsDensity 1 1 π r 0) = Real.besselIRatio 0 (4 * r) := by
  have hZ : gibbsZ 1 1 π r 0 = 2 * π * Real.besselI 0 (4 * r) := by
    rw [gibbsZ_apply, show (fun θ ↦
        Real.exp (-(4 * 1 / 1) * (Real.cos (θ - π) * r + Real.sin (θ - π) * 0))) =
      fun θ ↦ Real.exp (4 * r * Real.cos θ) from funext fun θ ↦ by
        simp [Real.cos_sub_pi]; ring_nf,
      integral_zero_two_pi_eq_neg_pi_pi _ fun θ ↦ by simp [Real.cos_add_two_pi]]
    simpa using Real.integral_exp_mul_cos_mul_cos (4 * r) 0
  have hnum : ∫ θ in (0 : ℝ)..(2 * π), Real.exp (4 * r * Real.cos θ) * Real.cos θ =
      2 * π * Real.besselI 1 (4 * r) := by
    rw [integral_zero_two_pi_eq_neg_pi_pi _ fun θ ↦ by simp [Real.cos_add_two_pi]]
    simpa using Real.integral_exp_mul_cos_mul_cos (4 * r) 1
  rw [alpha1_apply, show (fun θ ↦ gibbsDensity 1 1 π r 0 θ * Real.cos θ) =
      fun θ ↦ (gibbsZ 1 1 π r 0)⁻¹ * (Real.exp (4 * r * Real.cos θ) * Real.cos θ) from
    funext fun θ ↦ by rw [gibbsDensity_apply]; simp [Real.cos_sub_pi]; ring_nf,
    intervalIntegral.integral_const_mul, hnum, hZ,
    Real.besselIRatio_eq_div 0 (by positivity : (0 : ℝ) < 4 * r)]
  norm_num; field_simp [Real.two_pi_pos.ne']

private lemma alpha2_gibbs_pi_zero (r : ℝ) : alpha2 (gibbsDensity 1 1 π r 0) = 0 := by
  rw [alpha2_apply]
  let f : ℝ → ℝ := fun θ ↦ gibbsDensity 1 1 π r 0 θ * Real.sin θ
  have hneg : ∫ θ in (-π)..π, f θ = - ∫ θ in (-π)..π, f θ := by
    calc ∫ θ in (-π)..π, f θ = ∫ θ in (-π)..π, f (-θ) := by
          rw [intervalIntegral.integral_comp_neg]; simp
      _ = ∫ θ in (-π)..π, -f θ := intervalIntegral.integral_congr fun θ _ ↦ by
          simp [f, gibbsDensity_apply, Real.cos_sub_pi, Real.sin_sub_pi]
      _ = - ∫ θ in (-π)..π, f θ := intervalIntegral.integral_neg
  change ∫ θ in (0 : ℝ)..(2 * π), f θ = 0
  rw [integral_zero_two_pi_eq_neg_pi_pi f fun θ ↦ by
    dsimp only [f]; rw [gibbsDensity_periodic 1 1 π r 0 θ, Real.sin_add_two_pi]]; linarith

private lemma exists_selfConsistent_gibbs_one_one :
    ∃ r ∈ Ioo (0 : ℝ) 1,
      alpha1 (gibbsDensity 1 1 π r 0) = r ∧ alpha2 (gibbsDensity 1 1 π r 0) = 0 := by
  let g : ℝ → ℝ := fun r ↦ Real.besselIRatio 0 (4 * r) - r
  have hg_cont : Continuous g :=
    ((Real.continuous_besselIRatio (by norm_num)).comp (continuous_const.mul continuous_id)).sub
      continuous_id
  have hg_deriv : HasDerivAt g 1 0 := by
    have hd0 : HasDerivAt (Real.besselIRatio 0) (2 * ((0 : ℝ) + 1))⁻¹ (4 * 0) := by
      simpa using Real.hasDerivAt_besselIRatio_zero (ν := (0 : ℝ)) (by norm_num)
    exact ((hd0.comp 0 (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul 4)).fun_sub
      (hasDerivAt_id (0 : ℝ))).congr_deriv (by norm_num)
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) 1 ∧ 0 < g r := by
    filter_upwards [hg_deriv.tendsto_slope_zero_right.eventually (Ioi_mem_nhds zero_lt_one),
      Ioo_mem_nhdsGT zero_lt_one] with r hr hmem
    rw [zero_add, show g 0 = 0 by simp [g, Real.besselIRatio_zero], sub_zero, smul_eq_mul] at hr
    exact ⟨hmem, (mul_pos_iff_of_pos_left (inv_pos.mpr hmem.1)).mp hr⟩
  obtain ⟨r₀, hr₀_mem, hr₀_pos⟩ := hev.exists
  have hg1 : g 1 < 0 := by
    have hlt := Real.besselIRatio_lt_one (ν := (0 : ℝ)) (by norm_num) (4 * 1)
    dsimp [g]; linarith
  obtain ⟨r, hr_Icc, hr_eq⟩ := intermediate_value_Icc' hr₀_mem.2.le hg_cont.continuousOn
    ⟨hg1.le, hr₀_pos.le⟩
  have hr_pos : 0 < r := lt_of_lt_of_le hr₀_mem.1 hr_Icc.1
  refine ⟨r, ⟨hr_pos, hr_Icc.2.lt_or_eq.elim id fun h ↦ by subst h; linarith⟩, ?_,
    alpha2_gibbs_pi_zero r⟩
  rw [alpha1_gibbs_pi_eq_besselIRatio hr_pos]; dsimp [g] at hr_eq; linarith

private lemma gibbsDensity_pi_rot (r θ : ℝ) :
    gibbsDensity 1 1 π 0 r θ = gibbsDensity 1 1 π r 0 (θ - π / 2) := by
  have hZ : gibbsZ 1 1 π 0 r = gibbsZ 1 1 π r 0 := by
    rw [gibbsZ_apply, gibbsZ_apply, integral_zero_two_pi_shift _ (fun θ ↦ by
        simp [add_sub_right_comm, Real.cos_add_two_pi, Real.sin_add_two_pi]) (π / 2)]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [show θ + π / 2 - π = (θ - π) + π / 2 by ring, Real.sin_add_pi_div_two]; ring_nf
  simp only [gibbsDensity_apply, hZ]
  rw [show θ - π / 2 - π = (θ - π) - π / 2 by ring, Real.cos_sub_pi_div_two]; ring_nf

private lemma alpha_gibbs_pi_rot (r : ℝ)
    (h1 : alpha1 (gibbsDensity 1 1 π r 0) = r) (h2 : alpha2 (gibbsDensity 1 1 π r 0) = 0) :
    alpha1 (gibbsDensity 1 1 π 0 r) = 0 ∧ alpha2 (gibbsDensity 1 1 π 0 r) = r := by
  have ha1 : alpha1 (gibbsDensity 1 1 π 0 r) = -alpha2 (gibbsDensity 1 1 π r 0) := by
    rw [alpha1_apply, alpha2_apply, integral_zero_two_pi_shift _ (fun θ ↦ by
        rw [gibbsDensity_periodic 1 1 π 0 r θ, Real.cos_add_two_pi]) (π / 2),
      ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun θ _ ↦ by
      rw [gibbsDensity_pi_rot, add_sub_cancel_right, Real.cos_add_pi_div_two]; ring
  have ha2 : alpha2 (gibbsDensity 1 1 π 0 r) = alpha1 (gibbsDensity 1 1 π r 0) := by
    rw [alpha2_apply, alpha1_apply, integral_zero_two_pi_shift _ (fun θ ↦ by
        rw [gibbsDensity_periodic 1 1 π 0 r θ, Real.sin_add_two_pi]) (π / 2)]
    exact intervalIntegral.integral_congr fun θ _ ↦ by
      rw [gibbsDensity_pi_rot, add_sub_cancel_right, Real.sin_add_pi_div_two]
  rw [ha1, ha2, h1, h2, neg_zero]; exact ⟨rfl, rfl⟩

/-- Disproof of the literal `- F_{ρ_inv}(θ)` sign in the logarithmic-derivative identity: for the
genuine self-consistent stationary solution `gibbsDensity 1 1 π r 0`,
`(D / 2) * deriv (log ∘ ρ) (π / 2) = effectiveDrift 1 π ρ (π / 2) ≠ 0`. -/
theorem erratum_logDeriv_sign :
    ¬ (∀ (c D φ : ℝ) (ρ : ℝ → ℝ) (θ : ℝ), 0 < c → 0 < D → φ ∈ Ico 0 (2 * π) →
      IsRingDensity ρ → ContDiff ℝ 2 ρ → (∀ t, ringFPOperator c D φ ρ t = 0) →
      (D / 2) * deriv (fun t ↦ Real.log (ρ t)) θ = -effectiveDrift c φ ρ θ) := by
  intro hall
  obtain ⟨r, ⟨hr_pos, _⟩, ha1, ha2⟩ := exists_selfConsistent_gibbs_one_one
  let ρ := gibbsDensity 1 1 π r 0
  obtain ⟨hJ, hfp⟩ := gibbsDensity_solves_fokkerPlanck 1 1 π r 0 zero_lt_one ha1 ha2
  have hcd : ContDiff ℝ 2 ρ := (gibbsDensity_contDiff 1 1 π r 0).of_le (by simp)
  have hfalse := hall 1 1 π ρ (π / 2) zero_lt_one zero_lt_one
    ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩ (isRingDensity_gibbsDensity 1 1 π r 0) hcd hfp
  have htrue := logDeriv_eq_drift_of_current_zero 1 1 π (gibbsDensity_pos 1 1 π r 0 (π / 2))
    (hcd.differentiable (by decide) (π / 2)) (hJ (π / 2))
  have hdrift : effectiveDrift 1 π ρ (π / 2) = -(2 * r) := by
    rw [effectiveDrift_eq_trig 1 π (hcd.continuous.intervalIntegrable 0 (2 * π)), ha1, ha2,
      show π / 2 - π = -(π / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]; ring
  linarith

/-- Disproof of the literal `- sin(θ - φ) α₂` ansatz (`paperGibbsDensity`) as a stationary
density family: the genuine stationary solution `gibbsDensity 1 1 π 0 r` with `0 < r` is neither
uniform nor equal to `paperGibbsDensity 1 1 π 0 r`. -/
theorem erratum_paperGibbsDensity_not_stationary :
    ¬ (∀ (c D φ : ℝ) (ρ : ℝ → ℝ), 0 < c → 0 < D → φ ∈ Ico 0 (2 * π) →
      IsRingDensity ρ → ContDiff ℝ 2 ρ → (∀ θ, ringFPOperator c D φ ρ θ = 0) →
      (∀ θ, ρ θ = (2 * π)⁻¹) ∨
        ((φ = 0 ∨ φ = π) ∧ ∀ θ, ρ θ = paperGibbsDensity c D φ (alpha1 ρ) (alpha2 ρ) θ)) := by
  intro hall
  obtain ⟨r, ⟨hr_pos, _⟩, ha1_0, ha2_0⟩ := exists_selfConsistent_gibbs_one_one
  obtain ⟨ha1, ha2⟩ := alpha_gibbs_pi_rot r ha1_0 ha2_0
  let ρ := gibbsDensity 1 1 π 0 r
  obtain ⟨_, hfp⟩ := gibbsDensity_solves_fokkerPlanck 1 1 π 0 r zero_lt_one ha1 ha2
  have hcd : ContDiff ℝ 2 ρ := (gibbsDensity_contDiff 1 1 π 0 r).of_le (by simp)
  rcases hall 1 1 π ρ zero_lt_one zero_lt_one ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
      (isRingDensity_gibbsDensity 1 1 π 0 r) hcd hfp with hunif | ⟨_, hlit⟩
  · have ha2' : alpha2 ρ = r := ha2
    rw [show ρ = fun _ ↦ (2 * π)⁻¹ from funext hunif, alpha2_uniform] at ha2'; linarith
  · have hpi2 := hlit (π / 2); dsimp only [ρ] at hpi2
    rw [ha1, ha2, gibbsDensity_apply, paperGibbsDensity_apply] at hpi2
    have hZeq : paperGibbsZ 1 1 π 0 r = gibbsZ 1 1 π 0 r := by
      have hcomp := intervalIntegral.integral_comp_neg (a := -π) (b := π)
        (fun θ ↦ Real.exp (-(4 * 1 / 1) * (Real.cos (θ - π) * 0 + Real.sin (θ - π) * r)))
      simp only [neg_neg] at hcomp
      rw [paperGibbsZ_apply, gibbsZ_apply,
        integral_zero_two_pi_eq_neg_pi_pi _ fun θ ↦ by
          simp [add_sub_right_comm, Real.cos_add_two_pi, Real.sin_add_two_pi],
        integral_zero_two_pi_eq_neg_pi_pi _ fun θ ↦ by
          simp [add_sub_right_comm, Real.cos_add_two_pi, Real.sin_add_two_pi],
        ← hcomp]
      exact intervalIntegral.integral_congr fun θ _ ↦ by
        simp [Real.cos_sub_pi, Real.sin_sub_pi]
    rw [hZeq] at hpi2
    have hexp := div_left_inj₀ (gibbsZ_pos 1 1 π 0 r).ne' |>.mp hpi2
    simp only [show π / 2 - π = -(π / 2) by ring, Real.sin_neg, Real.sin_pi_div_two] at hexp
    rw [show -(4 * 1 / 1) * (Real.cos (-(π / 2)) * 0 + -1 * r) = 4 * r by ring,
      show -(4 * 1 / 1) * (Real.cos (-(π / 2)) * 0 - -1 * r) = -(4 * r) by ring,
      Real.exp_eq_exp] at hexp
    linarith

/-- For `0 < c`, `0 < D`, `0 < α₂`, and `φ = π`, the literal ansatz `paperGibbsDensity` has
strictly negative second trigonometric moment `alpha2`, so it fails self-consistency. -/
theorem paperGibbsDensity_not_selfConsistent_pi (c D α₂ : ℝ) (hc : 0 < c) (hD : 0 < D)
    (hα₂ : 0 < α₂) :
    alpha2 (paperGibbsDensity c D π 0 α₂) < 0 := by
  let K : ℝ := 4 * c / D * α₂
  have hK : 0 < K := by positivity
  have hZpos : 0 < paperGibbsZ c D π 0 α₂ := by
    rw [paperGibbsZ_apply]
    exact intervalIntegral.intervalIntegral_pos_of_pos
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * π)) (fun _ ↦ Real.exp_pos _)
      Real.two_pi_pos
  have heq : (fun θ ↦ paperGibbsDensity c D π 0 α₂ θ * Real.sin θ) =
      fun θ ↦ (paperGibbsZ c D π 0 α₂)⁻¹ * (Real.exp (-K * Real.sin θ) * Real.sin θ) :=
    funext fun θ ↦ by
      rw [paperGibbsDensity_apply]; simp [Real.cos_sub_pi, Real.sin_sub_pi, K]; ring_nf
  rw [alpha2_apply, heq, intervalIntegral.integral_const_mul,
    integral_zero_two_pi_eq_neg_pi_pi _ fun θ ↦ by simp [Real.sin_add_two_pi]]
  have hint_neg : IntervalIntegrable (fun θ ↦ Real.exp (-K * Real.sin θ) * Real.sin θ) volume
      (-π) 0 := Continuous.intervalIntegrable (by fun_prop) (-π) 0
  have hint_pos : IntervalIntegrable (fun θ ↦ Real.exp (-K * Real.sin θ) * Real.sin θ) volume
      0 π := Continuous.intervalIntegrable (by fun_prop) 0 π
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos]
  have hsym : ∫ θ in (-π)..0, Real.exp (-K * Real.sin θ) * Real.sin θ =
      - ∫ θ in (0 : ℝ)..π, Real.exp (K * Real.sin θ) * Real.sin θ := by
    have h := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := π)
      (f := fun θ ↦ Real.exp (-K * Real.sin θ) * Real.sin θ)).symm
    rw [neg_zero] at h; rw [h, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun θ _ ↦ by simp [Real.sin_neg]
  have hpos_int : 0 < ∫ θ in (0 : ℝ)..π,
      (Real.exp (K * Real.sin θ) - Real.exp (-K * Real.sin θ)) * Real.sin θ :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (Continuous.intervalIntegrable (by fun_prop) 0 π)
      (fun θ hθ ↦ mul_pos (sub_pos.mpr (Real.exp_lt_exp.mpr
        (by nlinarith [Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2])))
        (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)) Real.pi_pos
  have hsub := intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) 0 π :
      IntervalIntegrable (fun θ ↦ Real.exp (K * Real.sin θ) * Real.sin θ) volume 0 π) hint_pos
  have hdiff : (∫ θ in (-π)..0, Real.exp (-K * Real.sin θ) * Real.sin θ) +
      ∫ θ in (0 : ℝ)..π, Real.exp (-K * Real.sin θ) * Real.sin θ < 0 := by
    rw [hsym]
    have hcongr : ∫ θ in (0 : ℝ)..π, (Real.exp (K * Real.sin θ) * Real.sin θ -
        Real.exp (-K * Real.sin θ) * Real.sin θ) = ∫ θ in (0 : ℝ)..π,
        (Real.exp (K * Real.sin θ) - Real.exp (-K * Real.sin θ)) * Real.sin θ :=
      intervalIntegral.integral_congr fun θ _ ↦ by ring
    linarith
  exact mul_neg_of_pos_of_neg (inv_pos.mpr hZpos) hdiff

private lemma current_and_gibbs_of_fokkerPlanck_zero (c D φ : ℝ) (hD : 0 < D) {ρ : ℝ → ℝ}
    (hρ_dens : IsRingDensity ρ) (hρ_cd : ContDiff ℝ 2 ρ)
    (hfp : ∀ θ, ringFPOperator c D φ ρ θ = 0) :
    (∀ θ, ringFPCurrent c D φ ρ θ = 0) ∧
      (∀ θ, ρ θ = gibbsDensity c D φ (alpha1 ρ) (alpha2 ρ) θ) := by
  obtain ⟨hper, _, hnorm⟩ := (isRingDensity_iff ρ).mp hρ_dens
  have hρ_c1 : ContDiff ℝ 1 ρ := hρ_cd.of_le (by simp)
  obtain ⟨J, hJ⟩ := (ringFPOperator_eq_zero_iff_current_const c D φ hρ_cd).mp hfp
  have hJ0 : J = 0 := current_eq_zero_of_pos_periodic c D φ J hD hper hρ_c1 hJ
  subst hJ0
  let ψ : ℝ → ℝ := fun θ ↦ Real.exp (-(2 / D) * driftPotential c φ ρ θ) * ρ θ
  have hψ_const : ∀ θ, ψ θ = ψ 0 := fun θ ↦ is_const_of_deriv_eq_zero
    (fun t ↦ (hasDerivAt_integratingFactor_mul c D φ 0 hD.ne' hρ_c1 hJ t).differentiableAt)
    (fun t ↦ by rw [(hasDerivAt_integratingFactor_mul c D φ 0 hD.ne' hρ_c1 hJ t).deriv]; ring)
    θ 0
  have hρ_form : ∀ θ, ρ θ = ψ 0 * Real.exp (-(4 * c / D) *
      (Real.cos (θ - φ) * alpha1 ρ + Real.sin (θ - φ) * alpha2 ρ)) := fun θ ↦ by
    have hmul : ρ θ * Real.exp (-(2 / D) * driftPotential c φ ρ θ) = ψ 0 := by
      rw [mul_comm]; exact hψ_const θ
    rw [(eq_div_iff (Real.exp_pos _).ne').mpr hmul, div_eq_mul_inv, ← Real.exp_neg]
    congr 1; dsimp only [driftPotential]; ring_nf
  have hnorm_eq : ψ 0 * gibbsZ c D φ (alpha1 ρ) (alpha2 ρ) = 1 := by
    rw [gibbsZ_apply, ← intervalIntegral.integral_const_mul, ← hnorm]
    exact intervalIntegral.integral_congr fun θ _ ↦ (hρ_form θ).symm
  refine ⟨hJ, fun θ ↦ ?_⟩
  rw [hρ_form θ, eq_inv_of_mul_eq_one_left hnorm_eq, gibbsDensity_apply]; ring

/-- **Stationary classification theorem**: every `C^2` positive normalized `2π`-periodic
stationary solution with `0 < c`, `0 < D`, and `φ ∈ [0, 2π)` is either the uniform density
`(2π)⁻¹` (with `α₁ = α₂ = 0`) or a self-consistent Gibbs density `gibbsDensity` with
`φ ∈ {0, π}`. -/
theorem stationary_classification (c D φ : ℝ) (hc : 0 < c) (hD : 0 < D)
    (hφ : φ ∈ Ico 0 (2 * π)) {ρ : ℝ → ℝ} (hρ_dens : IsRingDensity ρ) (hρ_cd : ContDiff ℝ 2 ρ)
    (hfp : ∀ θ, ringFPOperator c D φ ρ θ = 0) :
    (alpha1 ρ = 0 ∧ alpha2 ρ = 0 ∧ ∀ θ, ρ θ = (2 * π)⁻¹) ∨
      ((φ = 0 ∨ φ = π) ∧ ∀ θ, ρ θ = gibbsDensity c D φ (alpha1 ρ) (alpha2 ρ) θ) := by
  obtain ⟨hper, _, _⟩ := (isRingDensity_iff ρ).mp hρ_dens
  obtain ⟨hJ0, hgibbs⟩ := current_and_gibbs_of_fokkerPlanck_zero c D φ hD hρ_dens hρ_cd hfp
  have hcur := current_eq_of_const_periodic c D φ 0 hper (hρ_cd.of_le (by simp)) hJ0
  have hprod0 : (alpha1 ρ ^ 2 + alpha2 ρ ^ 2) * Real.sin φ = 0 := by
    have hmul := congrArg (fun x : ℝ ↦ x * (-π / c)) hcur
    have heq : -(c * (alpha1 ρ ^ 2 + alpha2 ρ ^ 2) * Real.sin φ / π) * (-π / c) =
        (alpha1 ρ ^ 2 + alpha2 ρ ^ 2) * Real.sin φ := by field_simp [hc.ne', Real.pi_ne_zero]
    linarith
  rcases mul_eq_zero.mp hprod0 with hα | hsin
  · have ha1 : alpha1 ρ = 0 := by nlinarith [sq_nonneg (alpha1 ρ), sq_nonneg (alpha2 ρ)]
    have ha2 : alpha2 ρ = 0 := by nlinarith [sq_nonneg (alpha1 ρ), sq_nonneg (alpha2 ρ)]
    refine Or.inl ⟨ha1, ha2, fun θ ↦ ?_⟩
    rw [hgibbs θ, gibbsDensity_apply, ha1, ha2, gibbsZ_apply]
    simp [intervalIntegral.integral_const, smul_eq_mul]
  · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
    have hk_ge : (0 : ℤ) ≤ k := by
      by_contra hlt
      have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (not_le.mp hlt)
      have h0 : 0 ≤ (k : ℝ) * π := hk.symm ▸ hφ.1
      nlinarith [Real.pi_pos]
    have hk_lt : k < 2 := by
      by_contra hge
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast not_lt.mp hge
      have h2pi : (k : ℝ) * π < 2 * π := hk.symm ▸ hφ.2
      nlinarith [Real.pi_pos]
    refine Or.inr ⟨?_, hgibbs⟩
    interval_cases k <;> [left; right] <;> (simp at hk; exact hk.symm)

/-- Necessary and sufficient classification of `C^2` positive normalized `2π`-periodic
stationary Fokker–Planck solutions into the uniform density `(2π)⁻¹` and self-consistent Gibbs
densities at `φ ∈ {0, π}` (Eqs. (17)–(18)). -/
theorem stationary_iff_uniform_or_selfConsistent_gibbs (c D φ : ℝ) (hc : 0 < c) (hD : 0 < D)
    (hφ : φ ∈ Ico 0 (2 * π)) {ρ : ℝ → ℝ} (hρ_dens : IsRingDensity ρ) (hρ_cd : ContDiff ℝ 2 ρ) :
    (∀ θ, ringFPOperator c D φ ρ θ = 0) ↔
      (∀ θ, ρ θ = (2 * π)⁻¹) ∨
        ((φ = 0 ∨ φ = π) ∧
          ∃ α₁ α₂ : ℝ, alpha1 (gibbsDensity c D φ α₁ α₂) = α₁ ∧
            alpha2 (gibbsDensity c D φ α₁ α₂) = α₂ ∧
            ∀ θ, ρ θ = gibbsDensity c D φ α₁ α₂ θ) := by
  constructor
  · intro hfp
    rcases stationary_classification c D φ hc hD hφ hρ_dens hρ_cd hfp with
      ⟨_, _, hunif⟩ | ⟨hφ0pi, hgibbs⟩
    · exact Or.inl hunif
    · have hfun : gibbsDensity c D φ (alpha1 ρ) (alpha2 ρ) = ρ :=
        funext fun θ ↦ (hgibbs θ).symm
      exact Or.inr ⟨hφ0pi, alpha1 ρ, alpha2 ρ, by rw [hfun], by rw [hfun], hgibbs⟩
  · rintro (hunif | ⟨_, α₁, α₂, h1, h2, hgibbs⟩)
    · have hfun : ρ = fun _ ↦ (2 * π)⁻¹ := funext hunif
      intro θ
      rw [hfun]
      exact uniform_solves_fokkerPlanck c D φ θ
    · have hfun : ρ = gibbsDensity c D φ α₁ α₂ := funext hgibbs
      intro θ
      rw [hfun]
      exact (gibbsDensity_solves_fokkerPlanck c D φ α₁ α₂ hD h1 h2).2 θ

/-- Stationary points of the non-autonomous relaxation flow `-ρ + gibbsDensity` coincide with
classical `C^2` positive normalized `2π`-periodic solutions of the stationary Fokker–Planck
equation. -/
theorem nonautonomous_equilibrium_iff (c D φ : ℝ) (hD : 0 < D) {ρ : ℝ → ℝ}
    (hρ_dens : IsRingDensity ρ) (hρ_cd : ContDiff ℝ 2 ρ) :
    (∀ θ, -ρ θ + gibbsDensity c D φ (alpha1 ρ) (alpha2 ρ) θ = 0) ↔
      (∀ θ, ringFPOperator c D φ ρ θ = 0) := by
  constructor
  · intro heq
    have hfun : gibbsDensity c D φ (alpha1 ρ) (alpha2 ρ) = ρ :=
      funext fun θ ↦ by linarith [heq θ]
    have h1 : alpha1 (gibbsDensity c D φ (alpha1 ρ) (alpha2 ρ)) = alpha1 ρ := by rw [hfun]
    have h2 : alpha2 (gibbsDensity c D φ (alpha1 ρ) (alpha2 ρ)) = alpha2 ρ := by rw [hfun]
    simpa only [hfun] using
      (gibbsDensity_solves_fokkerPlanck c D φ (alpha1 ρ) (alpha2 ρ) hD h1 h2).2
  · intro hfp θ
    rw [(current_and_gibbs_of_fokkerPlanck_zero c D φ hD hρ_dens hρ_cd hfp).2 θ]
    ring

/-! ### Physical interpretation at `φ ∈ {0, π}`, integral exponent, and Appendix A (3D FP) -/

/-- At `φ = π`, the effective drift equals `∫ θ in 0..2π, 2 c sin(θ - θ') ρ(θ)`
(Eqs. (9)/(11) at `φ = π`). -/
theorem effectiveDrift_pi_eq_sine (c : ℝ) (ρ : ℝ → ℝ) (θ' : ℝ) :
    effectiveDrift c π ρ θ' = ∫ θ in (0 : ℝ)..(2 * π), 2 * c * Real.sin (θ - θ') * ρ θ := by
  rw [effectiveDrift_apply, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [show θ - θ' + π = (θ - θ') + π by ring, Real.sin_add_pi]; ring

/-- At `φ = 0` and `0 < c`, the potential `V_θ(0)` attains its global maximum at `θ = 0` and
global minimum at `θ = π` (self-repelling). -/
theorem sidPotential_phi_zero_extrema {c : ℝ} (hc : 0 < c) (θ : ℝ) :
    sidPotential c 0 π 0 ≤ sidPotential c 0 θ 0 ∧
      sidPotential c 0 θ 0 ≤ sidPotential c 0 0 0 := by
  simp only [sidPotential_apply, sub_zero, add_zero, Real.cos_pi, Real.cos_zero]
  exact ⟨by nlinarith [Real.neg_one_le_cos θ], by nlinarith [Real.cos_le_one θ]⟩

/-- At `φ = π` and `0 < c`, the potential `V_θ(0)` attains its global minimum at `θ = 0` and
global maximum at `θ = π` (self-attracting). -/
theorem sidPotential_phi_pi_extrema {c : ℝ} (hc : 0 < c) (θ : ℝ) :
    sidPotential c π 0 0 ≤ sidPotential c π θ 0 ∧
      sidPotential c π θ 0 ≤ sidPotential c π π 0 := by
  simp only [sidPotential_apply, sub_zero, zero_add, Real.cos_pi,
    show π + π = 2 * π by ring, Real.cos_two_pi, Real.cos_add_pi]
  exact ⟨by nlinarith [Real.cos_le_one θ], by nlinarith [Real.neg_one_le_cos θ]⟩

private lemma integral_effectiveDrift_eq (c φ : ℝ) {ρ : ℝ → ℝ}
    (hρ_int : IntervalIntegrable ρ volume 0 (2 * π)) (θ : ℝ) :
    ∫ θ' in (0 : ℝ)..θ, effectiveDrift c φ ρ θ' =
      driftPotential c φ ρ θ - driftPotential c φ ρ 0 := by
  have hΦ : ∀ t : ℝ, HasDerivAt (driftPotential c φ ρ) (effectiveDrift c φ ρ t) t := fun t ↦ by
    have hsub : HasDerivAt (fun s : ℝ ↦ s - φ) 1 t := by simpa using (hasDerivAt_id t).sub_const φ
    exact ((((Real.hasDerivAt_cos (t - φ)).comp t hsub).const_mul (alpha1 ρ) |>.fun_add
      (((Real.hasDerivAt_sin (t - φ)).comp t hsub).const_mul (alpha2 ρ))).const_mul
      (-2 * c)).congr_deriv (by rw [effectiveDrift_eq_trig c φ hρ_int]; ring)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hΦ t)
    ((effectiveDrift_smooth c φ hρ_int).continuous.intervalIntegrable (μ := volume) 0 θ)

/-- Repaired integrating-factor integral formula: any self-consistent Gibbs density satisfies
`gibbsDensity c D φ α₁ α₂ θ = exp(+(2/D) ∫_0^θ F_ρ) / ∫_0^{2π} exp(+(2/D) ∫_0^t F_ρ)`
(`+2/D`). -/
theorem gibbsDensity_eq_exp_pos_integral (c D φ α₁ α₂ : ℝ)
    (h1 : alpha1 (gibbsDensity c D φ α₁ α₂) = α₁)
    (h2 : alpha2 (gibbsDensity c D φ α₁ α₂) = α₂) (θ : ℝ) :
    let ρ := gibbsDensity c D φ α₁ α₂
    let Zint := ∫ t in (0 : ℝ)..(2 * π),
      Real.exp ((2 / D) * ∫ θ' in (0 : ℝ)..t, effectiveDrift c φ ρ θ')
    ρ θ = Real.exp ((2 / D) * ∫ θ' in (0 : ℝ)..θ, effectiveDrift c φ ρ θ') / Zint := by
  intro ρ Zint
  have hρ_int := (gibbsDensity_contDiff c D φ α₁ α₂).continuous.intervalIntegrable
    (μ := volume) 0 (2 * π)
  let C : ℝ := Real.exp (-(2 / D) * driftPotential c φ ρ 0)
  have hC : 0 < C := Real.exp_pos _
  have hterm : ∀ t : ℝ, Real.exp ((2 / D) * ∫ θ' in (0 : ℝ)..t, effectiveDrift c φ ρ θ') =
      C * gibbsZ c D φ α₁ α₂ * ρ t := fun t ↦ by
    rw [integral_effectiveDrift_eq c φ hρ_int t]
    dsimp only [ρ]
    rw [gibbsDensity_apply]
    have hZne := (gibbsZ_pos c D φ α₁ α₂).ne'
    have hexp : Real.exp ((2 / D) * (driftPotential c φ (gibbsDensity c D φ α₁ α₂) t -
        driftPotential c φ (gibbsDensity c D φ α₁ α₂) 0)) =
        C * Real.exp (-(4 * c / D) * (Real.cos (t - φ) * α₁ + Real.sin (t - φ) * α₂)) := by
      dsimp only [C, driftPotential]; rw [← Real.exp_add]; congr 1
      change (2 / D) * (-2 * c * (alpha1 ρ * Real.cos (t - φ) + alpha2 ρ * Real.sin (t - φ)) -
        (-2 * c * (alpha1 ρ * Real.cos (0 - φ) + alpha2 ρ * Real.sin (0 - φ)))) =
        -(2 / D) * (-2 * c * (alpha1 ρ * Real.cos (0 - φ) + alpha2 ρ * Real.sin (0 - φ))) +
          -(4 * c / D) * (Real.cos (t - φ) * α₁ + Real.sin (t - φ) * α₂)
      rw [h1, h2]; ring
    rw [hexp, mul_assoc, mul_div_cancel₀ _ hZne]
  have hZint : Zint = C * gibbsZ c D φ α₁ α₂ := by
    dsimp only [Zint]; simp_rw [hterm]
    rw [intervalIntegral.integral_const_mul,
      ((isRingDensity_iff _).mp (isRingDensity_gibbsDensity c D φ α₁ α₂)).2.2, mul_one]
  rw [hterm θ, hZint,
    mul_div_cancel_left₀ _ (mul_pos hC (gibbsZ_pos c D φ α₁ α₂)).ne']

/-- Disproof of the literal `-(2 / D) ∫_0^θ F_ρ` sign in Eq. (17) (`:235`): for the nontrivial
stationary solution `gibbsDensity 1 1 π r 0`, the negative-exponent formula contradicts the
Gibbs ratio `ρ(π) / ρ(0) = exp(-8 r)`. -/
theorem erratum_integralExponent_sign :
    ¬ (∀ (c D φ : ℝ) (ρ : ℝ → ℝ) (θ : ℝ), 0 < c → 0 < D → φ ∈ Ico 0 (2 * π) →
      IsRingDensity ρ → ContDiff ℝ 2 ρ → (∀ t, ringFPOperator c D φ ρ t = 0) →
      ρ θ = Real.exp (-(2 / D) * ∫ θ' in (0 : ℝ)..θ, effectiveDrift c φ ρ θ') /
        ∫ t in (0 : ℝ)..(2 * π),
          Real.exp (-(2 / D) * ∫ θ' in (0 : ℝ)..t, effectiveDrift c φ ρ θ')) := by
  intro hall
  obtain ⟨r, ⟨hr_pos, _⟩, ha1, ha2⟩ := exists_selfConsistent_gibbs_one_one
  let ρ := gibbsDensity 1 1 π r 0
  obtain ⟨_, hfp⟩ := gibbsDensity_solves_fokkerPlanck 1 1 π r 0 zero_lt_one ha1 ha2
  have hcd : ContDiff ℝ 2 ρ := (gibbsDensity_contDiff 1 1 π r 0).of_le (by simp)
  have hρ_int := hcd.continuous.intervalIntegrable (μ := volume) 0 (2 * π)
  have hpi := hall 1 1 π ρ π zero_lt_one zero_lt_one
    ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩ (isRingDensity_gibbsDensity 1 1 π r 0) hcd hfp
  have h0 := hall 1 1 π ρ 0 zero_lt_one zero_lt_one
    ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩ (isRingDensity_gibbsDensity 1 1 π r 0) hcd hfp
  rw [intervalIntegral.integral_same, mul_zero, Real.exp_zero] at h0
  have hint_pi : ∫ θ' in (0 : ℝ)..π, effectiveDrift 1 π ρ θ' = -4 * r := by
    rw [integral_effectiveDrift_eq 1 π hρ_int π, driftPotential, driftPotential, ha1, ha2]
    simp [Real.cos_neg, Real.cos_zero, Real.cos_pi]; ring
  rw [hint_pi] at hpi
  have hdiv : ρ π / ρ 0 = Real.exp (8 * r) := by
    have hZpos : 0 < ∫ t in (0 : ℝ)..(2 * π),
        Real.exp (-(2 / 1) * ∫ θ' in (0 : ℝ)..t, effectiveDrift 1 π ρ θ') :=
      intervalIntegral.intervalIntegral_pos_of_pos
        ((Real.continuous_exp.comp (continuous_const.mul (intervalIntegral.continuous_primitive
          (fun a b ↦ (effectiveDrift_smooth 1 π hρ_int).continuous.intervalIntegrable
            (μ := volume) a b) 0))).intervalIntegrable (μ := volume) 0 (2 * π))
        (fun _ ↦ Real.exp_pos _) Real.two_pi_pos
    rw [hpi, h0, div_div_div_cancel_right₀ hZpos.ne', div_one]; ring_nf
  have htrue : ρ π / ρ 0 = Real.exp (-(8 * r)) := by
    simp only [ρ, gibbsDensity_apply]
    rw [div_div_div_cancel_right₀ (gibbsZ_pos 1 1 π r 0).ne', ← Real.exp_sub]
    congr 1; simp [Real.cos_neg, Real.cos_zero, Real.cos_pi]; ring
  rw [hdiv, Real.exp_eq_exp] at htrue; linarith

/-- Time derivative of the empirical phase-shifted cosine moment
`α_{1,t}^φ = (1 / t) ∫_0^t cos(θ_s + φ) ds` (Appendix A, Eq. (98)). -/
theorem alpha1Phi_timeAvg_hasDerivAt {θ : ℝ → ℝ} (hθ : Continuous θ) (φ : ℝ) {t : ℝ}
    (ht : 0 < t) :
    let a₁ : ℝ → ℝ := fun s ↦ (1 / s) * ∫ u in (0 : ℝ)..s, Real.cos (θ u + φ)
    HasDerivAt a₁ ((Real.cos (θ t + φ) - a₁ t) / t) t := by
  intro a₁
  have hint : Continuous (fun u ↦ Real.cos (θ u + φ)) :=
    Real.continuous_cos.comp (hθ.add continuous_const)
  have hI : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, Real.cos (θ u + φ)) (Real.cos (θ t + φ)) t :=
    intervalIntegral.integral_hasDerivAt_right (hint.intervalIntegrable (μ := volume) 0 t)
      (hint.stronglyMeasurableAtFilter volume (𝓝 t)) hint.continuousAt
  have hinv : HasDerivAt (fun s : ℝ ↦ 1 / s) (-(1 / t ^ 2)) t := by
    simpa [one_div] using hasDerivAt_inv ht.ne'
  refine (hinv.mul hI).congr_deriv ?_
  dsimp only [a₁]; field_simp [ht.ne']; ring

/-- Time derivative of the empirical phase-shifted sine moment
`α_{2,t}^φ = (1 / t) ∫_0^t sin(θ_s + φ) ds` (Appendix A, Eq. (98)). -/
theorem alpha2Phi_timeAvg_hasDerivAt {θ : ℝ → ℝ} (hθ : Continuous θ) (φ : ℝ) {t : ℝ}
    (ht : 0 < t) :
    let a₂ : ℝ → ℝ := fun s ↦ (1 / s) * ∫ u in (0 : ℝ)..s, Real.sin (θ u + φ)
    HasDerivAt a₂ ((Real.sin (θ t + φ) - a₂ t) / t) t := by
  intro a₂
  have hint : Continuous (fun u ↦ Real.sin (θ u + φ)) :=
    Real.continuous_sin.comp (hθ.add continuous_const)
  have hI : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, Real.sin (θ u + φ)) (Real.sin (θ t + φ)) t :=
    intervalIntegral.integral_hasDerivAt_right (hint.intervalIntegrable (μ := volume) 0 t)
      (hint.stronglyMeasurableAtFilter volume (𝓝 t)) hint.continuousAt
  have hinv : HasDerivAt (fun s : ℝ ↦ 1 / s) (-(1 / t ^ 2)) t := by
    simpa [one_div] using hasDerivAt_inv ht.ne'
  refine (hinv.mul hI).congr_deriv ?_
  dsimp only [a₂]; field_simp [ht.ne']; ring

/-- 3D Markovian Fokker–Planck drift vector field `ℱ_t(θ, α₁^φ, α₂^φ)` (Appendix A, Eq. (100)). -/
@[nolint defsWithUnderscore]
def extendedDrift3D (c φ t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then -2 * c * (x 2 * Real.cos (x 0) - x 1 * Real.sin (x 0))
  else if i = 1 then (Real.cos (x 0 + φ) - x 1) / t
  else (Real.sin (x 0 + φ) - x 2) / t

/-- Function-level unfolding of `extendedDrift3D`. -/
theorem extendedDrift3D_def (c φ t : ℝ) (x : Fin 3 → ℝ) :
    extendedDrift3D c φ t x = fun i ↦
      if i = 0 then -2 * c * (x 2 * Real.cos (x 0) - x 1 * Real.sin (x 0))
      else if i = 1 then (Real.cos (x 0 + φ) - x 1) / t
      else (Real.sin (x 0 + φ) - x 2) / t := by rfl

/-- Coordinate evaluation lemmas for `extendedDrift3D`. -/
@[simp] theorem extendedDrift3D_zero (c φ t : ℝ) (x : Fin 3 → ℝ) :
    extendedDrift3D c φ t x 0 =
      -2 * c * (x 2 * Real.cos (x 0) - x 1 * Real.sin (x 0)) := by
  simp [extendedDrift3D]

@[simp] theorem extendedDrift3D_one (c φ t : ℝ) (x : Fin 3 → ℝ) :
    extendedDrift3D c φ t x 1 = (Real.cos (x 0 + φ) - x 1) / t := by
  simp [extendedDrift3D]

@[simp] theorem extendedDrift3D_two (c φ t : ℝ) (x : Fin 3 → ℝ) :
    extendedDrift3D c φ t x 2 = (Real.sin (x 0 + φ) - x 2) / t := by
  simp [extendedDrift3D]

/-- Asymptotic limit `ℱ_∞(θ, α₁^φ, α₂^φ)` of the 3D Markov drift as `t → ∞`. -/
@[nolint defsWithUnderscore]
def extendedDrift3DInf (c : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then -2 * c * (x 2 * Real.cos (x 0) - x 1 * Real.sin (x 0)) else 0

/-- Function-level unfolding of `extendedDrift3DInf`. -/
theorem extendedDrift3DInf_def (c : ℝ) (x : Fin 3 → ℝ) :
    extendedDrift3DInf c x = fun i ↦
      if i = 0 then -2 * c * (x 2 * Real.cos (x 0) - x 1 * Real.sin (x 0)) else 0 := by rfl

/-- Coordinate evaluation lemmas for `extendedDrift3DInf`. -/
@[simp] theorem extendedDrift3DInf_zero (c : ℝ) (x : Fin 3 → ℝ) :
    extendedDrift3DInf c x 0 = -2 * c * (x 2 * Real.cos (x 0) - x 1 * Real.sin (x 0)) := by
  simp [extendedDrift3DInf]

@[simp] theorem extendedDrift3DInf_one (c : ℝ) (x : Fin 3 → ℝ) :
    extendedDrift3DInf c x 1 = 0 := by
  simp [extendedDrift3DInf]

@[simp] theorem extendedDrift3DInf_two (c : ℝ) (x : Fin 3 → ℝ) :
    extendedDrift3DInf c x 2 = 0 := by
  simp [extendedDrift3DInf]

/-- As `t → ∞`, the 3D Markov drift `extendedDrift3D` converges pointwise to
`extendedDrift3DInf`. -/
theorem tendsto_extendedDrift3D_atTop (c φ : ℝ) (x : Fin 3 → ℝ) :
    Tendsto (fun t ↦ extendedDrift3D c φ t x) atTop (𝓝 (extendedDrift3DInf c x)) := by
  rw [tendsto_pi_nhds]; intro i; fin_cases i
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds.div_atTop tendsto_id
  · exact tendsto_const_nhds.div_atTop tendsto_id

/-- Unfolding the 3D extended Fokker–Planck operator `ProbabilityTheory.fokkerPlanckOperator` with
drift `extendedDrift3D` and degenerate diffusion `diag(D, 0, 0)` (Appendix A, Eq. (99)). -/
theorem extendedFPOperator3D_eq (c D φ t : ℝ) (ν : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    ProbabilityTheory.fokkerPlanckOperator (extendedDrift3D c φ t)
        (fun _ ↦ Matrix.diagonal fun i : Fin 3 ↦ if i = 0 then D else 0) ν x =
      -∑ α : Fin 3, ProbabilityTheory.coordPartial α
          (fun y ↦ extendedDrift3D c φ t y α * ν y) x +
        (D / 2) * deriv (deriv (fun s : ℝ ↦ ν (Function.update x 0 s))) (x 0) := by
  rw [ProbabilityTheory.fokkerPlanckOperator_diagonal]
  congr 1
  simp only [Fin.sum_univ_three, Fin.isValue, ↓reduceIte, one_ne_zero, zero_mul]
  have h1 : ProbabilityTheory.coordPartial (1 : Fin 3) (ProbabilityTheory.coordPartial 1
      fun _ ↦ (0 : ℝ)) x = 0 :=
    ProbabilityTheory.coordPartial_eq_zero_of_eqOn_zero (i := 1) (U := univ) isOpen_univ
      (fun y _ ↦ ProbabilityTheory.coordPartial_eq_zero_of_eqOn_zero (i := 1) (U := univ)
        isOpen_univ (fun _ _ ↦ rfl) (mem_univ y)) (mem_univ x)
  have h2 : ProbabilityTheory.coordPartial (2 : Fin 3) (ProbabilityTheory.coordPartial 2
      fun y ↦ (if (2 : Fin 3) = 0 then D else 0) * ν y) x = 0 := by
    simp only [Fin.isValue, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, zero_mul]
    exact ProbabilityTheory.coordPartial_eq_zero_of_eqOn_zero (i := 2) (U := univ) isOpen_univ
      (fun y _ ↦ ProbabilityTheory.coordPartial_eq_zero_of_eqOn_zero (i := 2) (U := univ)
        isOpen_univ (fun _ _ ↦ rfl) (mem_univ y)) (mem_univ x)
  have h0 : ProbabilityTheory.coordPartial (0 : Fin 3)
      (ProbabilityTheory.coordPartial 0 fun y ↦ D * ν y) x =
      D * deriv (deriv (fun s : ℝ ↦ ν (Function.update x 0 s))) (x 0) := by
    rw [ProbabilityTheory.coordPartial_eq_deriv_update]
    have hinner : (fun s : ℝ ↦ ProbabilityTheory.coordPartial (0 : Fin 3) (fun y ↦ D * ν y)
        (Function.update x 0 s)) =
        fun s ↦ D * deriv (fun u ↦ ν (Function.update x 0 u)) s := by
      ext s; rw [ProbabilityTheory.coordPartial_eq_deriv_update, Function.update_self]
      have hf : (fun u : ℝ ↦ D * ν (Function.update (Function.update x 0 s) 0 u)) =
          fun u ↦ D * ν (Function.update x 0 u) := by ext u; simp
      rw [hf, deriv_const_mul_field]
    rw [hinner, deriv_const_mul_field]
  rw [h0, h1, h2]; ring

/-- In the `t → ∞` limit (`extendedDrift3DInf`), whenever `ν` matches `ρ` along fixed moments
`(α₁^φ[ρ], α₂^φ[ρ])`, the 3D Fokker–Planck operator reduces to the 1D `ringFPOperator`. -/
theorem extendedFPOperator3DInf_eq_ringFPOperator (c D φ : ℝ) {ρ : ℝ → ℝ}
    (hρ_int : IntervalIntegrable ρ volume 0 (2 * π)) {ν : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hx1 : x 1 = alpha1Phi φ ρ) (hx2 : x 2 = alpha2Phi φ ρ)
    (hν : ∀ θ : ℝ, ν (Function.update x 0 θ) = ρ θ) :
    ProbabilityTheory.fokkerPlanckOperator (extendedDrift3DInf c)
        (fun _ ↦ Matrix.diagonal fun i : Fin 3 ↦ if i = 0 then D else 0) ν x =
      ringFPOperator c D φ ρ (x 0) := by
  rw [ProbabilityTheory.fokkerPlanckOperator_diagonal, ringFPOperator_apply]
  simp only [Fin.sum_univ_three, Fin.isValue, ↓reduceIte, one_ne_zero, zero_mul]
  have h1 : ProbabilityTheory.coordPartial (1 : Fin 3) (fun y ↦ extendedDrift3DInf c y 1 * ν y)
      x = 0 := by
    simp only [extendedDrift3DInf_one, zero_mul]
    exact ProbabilityTheory.coordPartial_eq_zero_of_eqOn_zero 1 isOpen_univ
      (fun _ _ ↦ rfl) (mem_univ x)
  have h2 : ProbabilityTheory.coordPartial (2 : Fin 3) (fun y ↦ extendedDrift3DInf c y 2 * ν y)
      x = 0 := by
    simp only [extendedDrift3DInf_two, zero_mul]
    exact ProbabilityTheory.coordPartial_eq_zero_of_eqOn_zero 2 isOpen_univ
      (fun _ _ ↦ rfl) (mem_univ x)
  have h0_drift : ProbabilityTheory.coordPartial (0 : Fin 3)
      (fun y ↦ extendedDrift3DInf c y 0 * ν y) x =
      deriv (fun θ ↦ effectiveDrift c φ ρ θ * ρ θ) (x 0) := by
    rw [ProbabilityTheory.coordPartial_eq_deriv_update]
    congr 1; ext θ
    have hu1 : Function.update x 0 θ 1 = alpha1Phi φ ρ := by simp [hx1]
    have hu2 : Function.update x 0 θ 2 = alpha2Phi φ ρ := by simp [hx2]
    have hu0 : Function.update x 0 θ 0 = θ := by simp
    simp only [extendedDrift3DInf_zero, hu0, hu1, hu2, hν θ]
    rw [effectiveDrift_eq_phi_moments c φ hρ_int θ]
  have hd0 : ProbabilityTheory.coordPartial (0 : Fin 3)
      (ProbabilityTheory.coordPartial 0 fun y ↦ D * ν y) x =
      D * deriv (deriv ρ) (x 0) := by
    rw [ProbabilityTheory.coordPartial_eq_deriv_update]
    have hinner : (fun s : ℝ ↦ ProbabilityTheory.coordPartial (0 : Fin 3) (fun y ↦ D * ν y)
        (Function.update x 0 s)) = fun s ↦ D * deriv ρ s := by
      ext s; rw [ProbabilityTheory.coordPartial_eq_deriv_update, Function.update_self]
      have hf : (fun u : ℝ ↦ D * ν (Function.update (Function.update x 0 s) 0 u)) =
          fun u ↦ D * ρ u := by ext u; simp [hν u]
      rw [hf, deriv_const_mul_field]
    rw [hinner, deriv_const_mul_field]
  have hd1 : ProbabilityTheory.coordPartial (1 : Fin 3) (ProbabilityTheory.coordPartial 1
      fun _ ↦ (0 : ℝ)) x = 0 :=
    ProbabilityTheory.coordPartial_eq_zero_of_eqOn_zero 1 isOpen_univ
      (fun y _ ↦ ProbabilityTheory.coordPartial_eq_zero_of_eqOn_zero 1 isOpen_univ
        (fun _ _ ↦ rfl) (mem_univ y)) (mem_univ x)
  have hd2 : ProbabilityTheory.coordPartial (2 : Fin 3) (ProbabilityTheory.coordPartial 2
      fun y ↦ (if (2 : Fin 3) = 0 then D else 0) * ν y) x = 0 := by
    simp only [Fin.isValue, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, zero_mul]
    exact ProbabilityTheory.coordPartial_eq_zero_of_eqOn_zero 2 isOpen_univ
      (fun y _ ↦ ProbabilityTheory.coordPartial_eq_zero_of_eqOn_zero 2 isOpen_univ
        (fun _ _ ↦ rfl) (mem_univ y)) (mem_univ x)
  rw [h0_drift, h1, h2, hd0, hd1, hd2]; ring

/-- Pathwise coupling of a ring SID solution `(θ, W)` to the 3D Markovian drift `extendedDrift3D`
via the empirical phase-shifted moments `(α_{1,t}^φ, α_{2,t}^φ)`: the pathwise integral equation
holds with component `0` of `extendedDrift3D` for all `t ≥ 0`, and for every `t > 0` the
empirical drift matches component `0` while `(a₁, a₂)` satisfy the deterministic ODEs given by
components `1` and `2`. -/
theorem isRingSIDSolution_threeDim_drift {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {θ : ℝ → Ω → ℝ} {c D φ : ℝ}
    (hsol : IsRingSIDSolution ℱ P W θ c D φ) :
    ∀ᵐ ω ∂P,
      let a₁ : ℝ → ℝ := fun s ↦ (1 / s) * ∫ u in (0 : ℝ)..s, Real.cos (θ u ω + φ)
      let a₂ : ℝ → ℝ := fun s ↦ (1 / s) * ∫ u in (0 : ℝ)..s, Real.sin (θ u ω + φ)
      let x : ℝ → Fin 3 → ℝ := fun s i ↦ if i = 0 then θ s ω else if i = 1 then a₁ s else a₂ s
      (∀ (t : ℝ) (ht : 0 ≤ t),
        θ t ω = θ 0 ω + Real.sqrt D * W ⟨t, ht⟩ ω +
          ∫ s in (0 : ℝ)..t, extendedDrift3D c φ s (x s) 0) ∧
      (∀ t : ℝ, 0 < t →
        measureDrift c φ (empiricalOccupation (fun u ↦ θ u ω) t) (θ t ω) =
          extendedDrift3D c φ t (x t) 0 ∧
        HasDerivAt a₁ (extendedDrift3D c φ t (x t) 1) t ∧
        HasDerivAt a₂ (extendedDrift3D c φ t (x t) 2) t) := by
  obtain ⟨_, _, _, _, hcont, hsde⟩ := (isRingSIDSolution_iff ℱ P W θ c D φ).mp hsol
  filter_upwards [hsde, hcont] with ω hω_sde hω
  intro a₁ a₂ x
  have hdrift : ∀ s : ℝ, 0 < s →
      measureDrift c φ (empiricalOccupation (fun u ↦ θ u ω) s) (θ s ω) =
        extendedDrift3D c φ s (x s) 0 := fun s hs ↦ by
    rw [measureDrift_empiricalOccupation_eq_phi_moments c φ hω.aemeasurable hs (θ s ω),
      extendedDrift3D_zero]
    simp [x, a₁, a₂]
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hint : ∫ s in (0 : ℝ)..t,
        measureDrift c φ (empiricalOccupation (fun u ↦ θ u ω) s) (θ s ω) =
        ∫ s in (0 : ℝ)..t, extendedDrift3D c φ s (x s) 0 :=
      intervalIntegral.integral_congr_ae <| ae_of_all _ fun s hs ↦ by
        rw [uIoc_of_le ht] at hs
        exact hdrift s hs.1
    rw [hω_sde t ht, hint]
  · have hx0 : x t 0 = θ t ω := by simp [x]
    have hx1 : x t 1 = a₁ t := by simp [x]
    have hx2 : x t 2 = a₂ t := by simp [x]
    refine ⟨hdrift t ht, ?_, ?_⟩
    · rw [extendedDrift3D_one, hx0, hx1]
      exact alpha1Phi_timeAvg_hasDerivAt hω φ ht
    · rw [extendedDrift3D_two, hx0, hx2]
      exact alpha2Phi_timeAvg_hasDerivAt hω φ ht

/-- Non-vacuity witness for `IsRingSIDSolution`: at zero coupling `c = 0`, any continuous filtered
Brownian motion `(ℱ, W, P)` with `0 < D` supports an explicit pathwise ring SID solution
`θ t ω = √D W_t(ω)`. -/
theorem exists_isRingSIDSolution_zeroCoupling {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hW_cont : ProbabilityTheory.IsBrownianReal W P) {D : ℝ} (hD : 0 < D) (φ : ℝ) :
    ∃ θ : ℝ → Ω → ℝ, IsRingSIDSolution ℱ P W θ 0 D φ := by
  let θ : ℝ → Ω → ℝ := fun t ω ↦ Real.sqrt D * W t.toNNReal ω
  have hadapt : MeasureTheory.Adapted ℱ (fun t : ℝ≥0 ↦ θ (t : ℝ)) := fun t ↦ by
    simpa only [θ, Real.toNNReal_coe] using (hW.adapted t).const_mul (Real.sqrt D)
  have hcont : ∀ᵐ ω ∂P, Continuous fun t : ℝ ↦ θ t ω := by
    filter_upwards [hW_cont.cont] with ω hω
    exact continuous_const.mul (hω.comp continuous_real_toNNReal)
  refine ⟨θ, (isRingSIDSolution_iff ℱ P W _ 0 D φ).mpr ⟨hD, hW, hW_cont, hadapt, hcont, ?_⟩⟩
  filter_upwards [hW.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hW0 t ht
  have hdrift : ∫ s in (0 : ℝ)..t,
      measureDrift 0 φ
        (empiricalOccupation (fun u ↦ θ u ω) s) (θ s ω) = 0 := by
    simp [measureDrift_apply]
  have h0 : θ 0 ω = 0 := by simp [θ, Real.toNNReal_zero, hW0]
  have h1 : θ t ω = Real.sqrt D * W ⟨t, ht⟩ ω :=
    congrArg (fun x : ℝ≥0 ↦ Real.sqrt D * W x ω) (Subtype.ext (Real.coe_toNNReal t ht))
  rw [hdrift, h0, h1, zero_add, add_zero]

/-- Spatial average of the effective drift weighted by `ρ`:
`∫_0^{2π} F_ρ(θ) ρ(θ) dθ = -2 c (α₁[ρ]² + α₂[ρ]²) sin φ`, which vanishes whenever `φ ∈ {0, π}` or
`α₁[ρ] = α₂[ρ] = 0` (`:345–346`). -/
theorem spatial_avg_effectiveDrift_eq (c φ : ℝ) {ρ : ℝ → ℝ}
    (hρ : IntervalIntegrable ρ volume 0 (2 * π)) :
    ∫ θ in (0 : ℝ)..(2 * π), effectiveDrift c φ ρ θ * ρ θ =
      -2 * c * (alpha1 ρ ^ 2 + alpha2 ρ ^ 2) * Real.sin φ := by
  have heq : (fun θ : ℝ ↦ effectiveDrift c φ ρ θ * ρ θ) = fun θ ↦
      (((2 * c * alpha1 ρ * Real.cos φ) * (ρ θ * Real.sin θ) -
        (2 * c * alpha1 ρ * Real.sin φ) * (ρ θ * Real.cos θ)) -
        (2 * c * alpha2 ρ * Real.cos φ) * (ρ θ * Real.cos θ)) -
      (2 * c * alpha2 ρ * Real.sin φ) * (ρ θ * Real.sin θ) := by
    ext θ
    rw [effectiveDrift_eq_trig c φ hρ θ, Real.sin_sub, Real.cos_sub]
    ring
  have hcos : IntervalIntegrable (fun θ ↦ ρ θ * Real.cos θ) volume 0 (2 * π) :=
    hρ.mul_continuousOn Real.continuous_cos.continuousOn
  have hsin : IntervalIntegrable (fun θ ↦ ρ θ * Real.sin θ) volume 0 (2 * π) :=
    hρ.mul_continuousOn Real.continuous_sin.continuousOn
  rw [heq,
    intervalIntegral.integral_sub
      (((hsin.const_mul _).sub (hcos.const_mul _)).sub (hcos.const_mul _))
      (hsin.const_mul _),
    intervalIntegral.integral_sub
      ((hsin.const_mul _).sub (hcos.const_mul _)) (hcos.const_mul _),
    intervalIntegral.integral_sub (hsin.const_mul _) (hcos.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← alpha1_apply, ← alpha2_apply]
  ring

/-- Concentration of the ring SID current observable `Ω_t → 0` (Eq. (30), `:348`):
for any solution of `IsRingSIDSolution`, along any path where `W_t / t → 0` and the time-averaged
empirical drift `(1 / t) ∫_0^t F_{ρ_s}(θ_s) ds → 0`, `currentObservable θ t → 0` as `t → ∞`. -/
theorem isRingSIDSolution_currentObservable_tendsto_zero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {θ : ℝ → Ω → ℝ} {c D φ : ℝ}
    (hsol : IsRingSIDSolution ℱ P W θ c D φ) :
    ∀ᵐ ω ∂P,
      Tendsto (fun t : ℝ ↦ W ⟨max t 0, le_max_right t 0⟩ ω / t) atTop (𝓝 0) →
      Tendsto (fun t : ℝ ↦
        (1 / t) * ∫ s in (0 : ℝ)..t,
          measureDrift c φ (empiricalOccupation (fun u ↦ θ u ω) s) (θ s ω)) atTop (𝓝 0) →
      Tendsto (currentObservable (fun s ↦ θ s ω)) atTop (𝓝 0) := by
  obtain ⟨_, _, _, _, _, hsde⟩ := (isRingSIDSolution_iff ℱ P W θ c D φ).mp hsol
  filter_upwards [hsde] with ω hω hW_lim hdrift_lim
  have hlim : Tendsto (fun t : ℝ ↦
      Real.sqrt D * (W ⟨max t 0, le_max_right t 0⟩ ω / t) +
        (1 / t) * ∫ s in (0 : ℝ)..t,
          measureDrift c φ (empiricalOccupation (fun u ↦ θ u ω) s) (θ s ω)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hW_lim.const_mul (Real.sqrt D)).add hdrift_lim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hmax : (⟨max t 0, le_max_right t 0⟩ : ℝ≥0) = ⟨t, ht.le⟩ := Subtype.ext (max_eq_left ht.le)
  rw [currentObservable_apply, hω t ht.le, hmax]
  ring

end Papers.arxiv_2406_15561
