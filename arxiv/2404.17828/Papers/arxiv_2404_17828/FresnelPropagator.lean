module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Colombo, Elodie Pozzi, Irene
   Sabadini, Brett D. Wick, "Aharonov-Bohm effect and superoscillations", arXiv:2404.17828,
   https://arxiv.org/abs/2404.17828, DOI: https://doi.org/10.1063/5.0276713. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BesselSeriesBound
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Contour.SectorIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fresnel Integral Representation of the Aharonov–Bohm Propagator

This module develops (inside `namespace Papers.arxiv_2404_17828`, for `arXiv:2404.17828`) the
polar two-dimensional Aharonov–Bohm Schrödinger propagator `abPropagator`, its shifted
Bessel–Fourier series kernel `abSeriesKernel`, quantitative linear-exponential bounds and
regularity of the kernel, the rotated Fresnel integral solution `abFresnelSol` for plane-wave
initial data, compiling errata disproofs of the unregularized radial and circular-arc integrals at
positive radius, and the sharp Abel/Fresnel-regularized contour-rotation theorem recovering
`abFresnelSol` in the zero-damping limit `ε → 0⁺`.

## Main declarations

* `abSeriesKernel`, `abSeriesKernel_def`, `abSeriesKernel_eq_tsum_besselJ`,
  `abSeriesKernel_eq_tsum_besselI`, `abSeriesKernel_zero_flux`, `abSeriesKernel_zero_radius`,
  `abSeriesKernel_zero_right`: the series kernel `F_ξ` and its expansions.
* `abPropagator`, `abPropagator_def`, `abPropagator_eq_tsum_besselJ`,
  `abPropagator_eq_tsum_besselI`: the polar Aharonov–Bohm Green's function `K`.
* `norm_abSeriesKernel_le`, `lemma_EFFEXI`, `continuousOn_abSeriesKernel_re_nonneg`,
  `continuousOn_abSeriesKernel_prod_re_nonneg`, `differentiableOn_abSeriesKernel_slitPlane`:
  growth bounds, right-half-plane continuity, and slit-plane holomorphy.
* `fresnelIntegrand`, `fresnelIntegrand_def`, `abFresnelSol`, `abFresnelSol_def`,
  `exists_gaussian_bound_abSeriesKernel_rotated`, `integrableOn_fresnelIntegrand`,
  `integrableOn_fresnelIntegrand_prod`, `continuous_integral_fresnelIntegrand`: Fresnel integral
  solution, uniform Gaussian majorant, integrability, and angular continuity.
* `not_integrableOn_unregularized_radialIntegrand`, `not_tendsto_unregularized_abRadialIntegral`,
  `not_tendsto_unregularized_radialIntegral_pos_radius`,
  `not_tendsto_unregularized_arcIntegral_pos_radius`,
  `not_tendsto_unregularized_doubleIntegral_pos_radius`: unregularized divergence disproofs.
* `abDampedOscSol`, `abDampedOscSol_def`, `integrableOn_abDampedOscIntegrand`,
  `abDampedOscSol_eq_rotated`, `tendsto_abDampedOscSol_eq_abFresnelSol`,
  `abFresnelSol_zero_flux_resonant`: Abel-regularized contour rotation, `ε → 0⁺` limit, and
  closed-form zero-flux evaluation.

## Source correspondence

In `main.tex`:

* `\label{PROPAB}`: `abPropagator`, `abPropagator_def`, `abPropagator_eq_tsum_besselJ`,
  `abPropagator_eq_tsum_besselI`.
* `\label{def:FFunction}`: `abSeriesKernel`, `abSeriesKernel_def`, `abSeriesKernel_eq_tsum_besselJ`,
  `abSeriesKernel_eq_tsum_besselI`, `abSeriesKernel_zero_flux`, `abSeriesKernel_zero_radius`,
  `abSeriesKernel_zero_right`.
* `\label{EFFEXI}`: `norm_abSeriesKernel_le`, `lemma_EFFEXI`,
  `continuousOn_abSeriesKernel_re_nonneg`, `continuousOn_abSeriesKernel_prod_re_nonneg`,
  `differentiableOn_abSeriesKernel_slitPlane`.
* `\label{solutFRESNEL}`: `fresnelIntegrand`, `fresnelIntegrand_def`, `abFresnelSol`,
  `abFresnelSol_def`, `exists_gaussian_bound_abSeriesKernel_rotated`,
  `integrableOn_fresnelIntegrand`, `integrableOn_fresnelIntegrand_prod`,
  `continuous_integral_fresnelIntegrand`.
* `\label{PropPsiA}`: `not_integrableOn_unregularized_radialIntegrand`,
  `not_tendsto_unregularized_abRadialIntegral`,
  `not_tendsto_unregularized_radialIntegral_pos_radius`,
  `not_tendsto_unregularized_arcIntegral_pos_radius`,
  `not_tendsto_unregularized_doubleIntegral_pos_radius`, `abDampedOscSol`, `abDampedOscSol_def`,
  `integrableOn_abDampedOscIntegrand`, `abDampedOscSol_eq_rotated`,
  `tendsto_abDampedOscSol_eq_abFresnelSol`, `abFresnelSol_zero_flux_resonant`.

## Formalization Notes

* In the proof of `\label{EFFEXI}` (`main.tex`, lines 544 and 578), the Bessel argument carries an
  extraneous factor `1 / 2` and `Γ(k + 1 + ξ_f) ≥ Γ(k + 1)` is asserted at `k = 0` despite
  `Γ(3 / 2) < Γ(1)`. The statement of `\label{EFFEXI}` holds verbatim for `\label{def:FFunction}`
  and is proved in `lemma_EFFEXI` via `Complex.norm_besselShiftSeries_le`.
* In `\label{PropPsiA}` (`main.tex`, lines 626–636 and 693–696), the unregularized radial integral
  carries polar Jacobian factor `ρ` (`|integrand| = ρ` at `ξ = 0`), and the arc bound on
  `[0, π / 4]` replaces `exp(-(M / (2 ℏ t)) R² sin(2α))` by `exp(-(M / (2 ℏ t)) R²)`; thus the
  unregularized radial integral diverges and the arc integral fails to vanish even for `r > 0`.
  Introducing the physical Fresnel/Abel Gaussian regulator `exp(-ε ρ²)` (`ε > 0`) makes the `π / 4`
  sector rotation exact (`abDampedOscSol_eq_rotated`) and recovers `\label{solutFRESNEL}` as
  `ε → 0⁺` (`tendsto_abDampedOscSol_eq_abFresnelSol`). See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_17828

open Filter MeasureTheory Set
open scoped Interval Topology

/-! ### Aharonov–Bohm Series Kernel and Green's Function -/

/-- The Aharonov–Bohm shifted Bessel–Fourier series kernel
`F_ξ(r, φ, θ, t, ρ) = ∑_{n ∈ ℤ} exp(i n (φ - θ)) i^{-|n - ξ|} J_{|n - ξ|}((M r / (ℏ t)) ρ)`,
defined for all complex `ρ : ℂ` via `Complex.besselShiftSeries`. -/
def abSeriesKernel (M hbar ξ r φ θ t : ℝ) (ρ : ℂ) : ℂ :=
  Complex.besselShiftSeries ξ (φ - θ) (((M * r / (hbar * t) : ℝ) : ℂ) * ρ)

/-- Unfolds `abSeriesKernel` to `Complex.besselShiftSeries`. -/
theorem abSeriesKernel_def (M hbar ξ r φ θ t : ℝ) (ρ : ℂ) :
    abSeriesKernel M hbar ξ r φ θ t ρ =
      Complex.besselShiftSeries ξ (φ - θ) (((M * r / (hbar * t) : ℝ) : ℂ) * ρ) := by rfl

/-- Explicit two-sided `Complex.besselJ` series representation of `abSeriesKernel`. -/
theorem abSeriesKernel_eq_tsum_besselJ (M hbar ξ r φ θ t : ℝ) (ρ : ℂ) :
    abSeriesKernel M hbar ξ r φ θ t ρ =
      ∑' n : ℤ, Complex.exp (Complex.I * (n : ℂ) * ((φ : ℂ) - (θ : ℂ))) *
        Complex.I ^ (-((|(n : ℝ) - ξ| : ℝ) : ℂ)) *
        Complex.besselJ ((|(n : ℝ) - ξ| : ℝ) : ℂ) (((M * r / (hbar * t) : ℝ) : ℂ) * ρ) := by
  rw [abSeriesKernel_def, Complex.besselShiftSeries_def, Complex.ofReal_sub]

/-- Modified-Bessel (`Complex.besselI`) series representation of `abSeriesKernel` valid whenever
`0 < M`, `0 < hbar`, `0 < r`, `0 < t`, and `-(π / 2) < ρ.arg`. -/
theorem abSeriesKernel_eq_tsum_besselI {M hbar r t : ℝ} (hM : 0 < M) (hhbar : 0 < hbar)
    (hr : 0 < r) (ht : 0 < t) (ξ φ θ : ℝ) {ρ : ℂ} (hρ : -(Real.pi / 2) < ρ.arg) :
    abSeriesKernel M hbar ξ r φ θ t ρ =
      ∑' n : ℤ, Complex.exp (Complex.I * (n : ℂ) * ((φ : ℂ) - (θ : ℂ))) *
        Complex.besselI ((|(n : ℝ) - ξ| : ℝ) : ℂ)
          ((((M * r / (hbar * t) : ℝ) : ℂ) * ρ) / Complex.I) := by
  have hc : 0 < M * r / (hbar * t) := by positivity
  have harg : (((M * r / (hbar * t) : ℝ) : ℂ) * ρ).arg = ρ.arg := by
    rw [mul_comm]; exact Complex.arg_mul_real hc ρ
  rw [abSeriesKernel_def, Complex.besselShiftSeries_eq_tsum_besselI _ _ (harg ▸ hρ),
    Complex.ofReal_sub]

@[simp, grind =]
theorem abSeriesKernel_zero_flux (M hbar r φ θ t : ℝ) (ρ : ℂ) :
    abSeriesKernel M hbar 0 r φ θ t ρ =
      Complex.exp (-Complex.I * (((M * r / (hbar * t) : ℝ) : ℂ) * ρ) * (Real.cos (φ - θ) : ℂ)) := by
  rw [abSeriesKernel_def, Complex.besselShiftSeries_zero]

@[simp, grind =]
theorem abSeriesKernel_zero_radius (M hbar ξ φ θ t : ℝ) (ρ : ℂ) :
    abSeriesKernel M hbar ξ 0 φ θ t ρ = Complex.besselShiftSeries ξ (φ - θ) 0 := by
  simp [abSeriesKernel_def]

@[simp, grind =]
theorem abSeriesKernel_zero_right (M hbar ξ r φ θ t : ℝ) :
    abSeriesKernel M hbar ξ r φ θ t 0 = Complex.besselShiftSeries ξ (φ - θ) 0 := by
  simp [abSeriesKernel_def]

/-- The polar two-dimensional Aharonov–Bohm Schrödinger Green's function
`K(r, φ; ρ, θ, t) = (M / (2 π ℏ t)) exp((i M / (2 ℏ t)) (ρ² + r²)) F_ξ(r, φ, θ, t, ρ)`. -/
def abPropagator (M hbar ξ r φ ρ θ t : ℝ) : ℂ :=
  ((M / (2 * Real.pi * hbar * t) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) * ((ρ : ℂ) ^ 2 + (r : ℂ) ^ 2)) *
    abSeriesKernel M hbar ξ r φ θ t (ρ : ℂ)

/-- Unfolds `abPropagator` in terms of `abSeriesKernel`. -/
theorem abPropagator_def (M hbar ξ r φ ρ θ t : ℝ) :
    abPropagator M hbar ξ r φ ρ θ t = ((M / (2 * Real.pi * hbar * t) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) * ((ρ : ℂ) ^ 2 + (r : ℂ) ^ 2)) *
      abSeriesKernel M hbar ξ r φ θ t (ρ : ℂ) := by rfl

/-- Explicit `Complex.besselJ` series representation of `abPropagator`. -/
theorem abPropagator_eq_tsum_besselJ (M hbar ξ r φ ρ θ t : ℝ) :
    abPropagator M hbar ξ r φ ρ θ t = ((M / (2 * Real.pi * hbar * t) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) * ((ρ : ℂ) ^ 2 + (r : ℂ) ^ 2)) *
      ∑' n : ℤ, Complex.exp (Complex.I * (n : ℂ) * ((φ : ℂ) - (θ : ℂ))) *
        Complex.I ^ (-((|(n : ℝ) - ξ| : ℝ) : ℂ)) *
        Complex.besselJ ((|(n : ℝ) - ξ| : ℝ) : ℂ) (((M * r / (hbar * t) : ℝ) : ℂ) * (ρ : ℂ)) := by
  rw [abPropagator_def, abSeriesKernel_eq_tsum_besselJ]

/-- Explicit `Complex.besselI` series representation of `abPropagator` for `0 < M`, `0 < hbar`,
`0 < r`, `0 < t`, and `0 ≤ ρ`. -/
theorem abPropagator_eq_tsum_besselI {M hbar r ρ t : ℝ} (hM : 0 < M) (hhbar : 0 < hbar)
    (hr : 0 < r) (ht : 0 < t) (hρ : 0 ≤ ρ) (ξ φ θ : ℝ) :
    abPropagator M hbar ξ r φ ρ θ t = ((M / (2 * Real.pi * hbar * t) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) * ((ρ : ℂ) ^ 2 + (r : ℂ) ^ 2)) *
      ∑' n : ℤ, Complex.exp (Complex.I * (n : ℂ) * ((φ : ℂ) - (θ : ℂ))) *
        Complex.besselI ((|(n : ℝ) - ξ| : ℝ) : ℂ)
          ((((M * r / (hbar * t) : ℝ) : ℂ) * (ρ : ℂ)) / Complex.I) := by
  have harg : -(Real.pi / 2) < (ρ : ℂ).arg := by
    rw [Complex.arg_ofReal_of_nonneg hρ]; linarith [Real.pi_pos]
  rw [abPropagator_def, abSeriesKernel_eq_tsum_besselI hM hhbar hr ht ξ φ θ harg]

/-! ### Quantitative Growth Bounds and Regularity of `abSeriesKernel` -/

private lemma norm_exp_I_pi_div_four : ‖Complex.exp (Complex.I * (Real.pi / 4))‖ = 1 := by
  rw [show Complex.I * ((Real.pi : ℂ) / 4) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- Quantitative linear-times-exponential bound on `abSeriesKernel` valid for all `z : ℂ`. -/
theorem norm_abSeriesKernel_le {M hbar r t : ℝ} (hM : 0 < M) (hhbar : 0 < hbar)
    (hr : 0 ≤ r) (ht : 0 < t) (ξ φ θ : ℝ) (z : ℂ) :
    ‖abSeriesKernel M hbar ξ r φ θ t z‖ ≤
      4 * (1 + (M * r / (2 * hbar * t)) * ‖z‖) *
        Real.exp ((3 * M * r / (2 * hbar * t)) * ‖z‖) := by
  rw [abSeriesKernel_def]
  refine (Complex.norm_besselShiftSeries_le ξ (φ - θ) _).trans_eq ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ M * r / (hbar * t))]
  congr 2 <;> field_simp [hhbar.ne', ht.ne']

/-- Polynomial-times-exponential estimate on `abSeriesKernel` along `[0, ∞)` and `ρ exp(i π / 4)`:
there exist a real polynomial `q` (independent of `φ, θ`) and `c > 0` bounding both norms by
`q(ρ) exp(c ρ)` for all `φ, θ : ℝ` and `ρ ≥ 0`. -/
theorem lemma_EFFEXI {M hbar r t : ℝ} (hM : 0 < M) (hhbar : 0 < hbar)
    (hr : 0 ≤ r) (ht : 0 < t) (ξ : ℝ) :
    ∃ (q : Polynomial ℝ) (c : ℝ), 0 < c ∧ ∀ (φ θ ρ : ℝ), 0 ≤ ρ →
      ‖abSeriesKernel M hbar ξ r φ θ t (ρ : ℂ)‖ ≤ q.eval ρ * Real.exp (c * ρ) ∧
      ‖abSeriesKernel M hbar ξ r φ θ t ((ρ : ℂ) * Complex.exp (Complex.I * (Real.pi / 4)))‖ ≤
        q.eval ρ * Real.exp (c * ρ) := by
  refine ⟨Polynomial.C 4 + Polynomial.C (2 * M * r / (hbar * t)) * Polynomial.X,
    3 * M * r / (2 * hbar * t) + 1, by positivity, fun φ θ ρ hρ ↦ ?_⟩
  have hq : (Polynomial.C 4 + Polynomial.C (2 * M * r / (hbar * t)) * Polynomial.X).eval ρ =
      4 * (1 + (M * r / (2 * hbar * t)) * ρ) := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    field_simp [hhbar.ne', ht.ne']; ring
  have hexp_le : Real.exp ((3 * M * r / (2 * hbar * t)) * ρ) ≤
      Real.exp ((3 * M * r / (2 * hbar * t) + 1) * ρ) := Real.exp_le_exp.mpr (by nlinarith)
  have hnorm_real : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_of_nonneg hρ]
  rw [hq]
  refine ⟨(norm_abSeriesKernel_le hM hhbar hr ht ξ φ θ (ρ : ℂ)).trans ?_,
    (norm_abSeriesKernel_le hM hhbar hr ht ξ φ θ
      ((ρ : ℂ) * Complex.exp (Complex.I * (Real.pi / 4)))).trans ?_⟩
  · rw [hnorm_real]; exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
  · rw [norm_mul, hnorm_real, norm_exp_I_pi_div_four, mul_one]
    exact mul_le_mul_of_nonneg_left hexp_le (by positivity)

/-- Continuity of `z ↦ abSeriesKernel M hbar ξ r φ θ t z` on `{z : ℂ | 0 ≤ z.re}`. -/
theorem continuousOn_abSeriesKernel_re_nonneg {M hbar r t : ℝ} (hM : 0 < M) (hhbar : 0 < hbar)
    (hr : 0 ≤ r) (ht : 0 < t) (ξ φ θ : ℝ) :
    ContinuousOn (abSeriesKernel M hbar ξ r φ θ t) {z : ℂ | 0 ≤ z.re} := by
  refine (Complex.continuousOn_besselShiftSeries_re_nonneg ξ (φ - θ)).comp (by fun_prop)
    fun z (hz : 0 ≤ z.re) ↦ ?_
  change 0 ≤ (((M * r / (hbar * t) : ℝ) : ℂ) * z).re
  rw [Complex.re_ofReal_mul]; exact mul_nonneg (by positivity) hz

/-- Joint continuity of `(θ, z) ↦ abSeriesKernel M hbar ξ r φ θ t z` on `ℝ × {z | 0 ≤ z.re}`. -/
theorem continuousOn_abSeriesKernel_prod_re_nonneg {M hbar r t : ℝ} (hM : 0 < M)
    (hhbar : 0 < hbar) (hr : 0 ≤ r) (ht : 0 < t) (ξ φ : ℝ) :
    ContinuousOn (fun p : ℝ × ℂ ↦ abSeriesKernel M hbar ξ r φ p.1 t p.2)
      (univ ×ˢ {z : ℂ | 0 ≤ z.re}) := by
  refine (Complex.continuousOn_besselShiftSeries_prod_re_nonneg ξ).comp
    (Continuous.continuousOn (by
      fun_prop : Continuous fun p : ℝ × ℂ ↦ (φ - p.1, (((M * r / (hbar * t) : ℝ) : ℂ) * p.2)))) ?_
  rintro ⟨θ, z⟩ ⟨_, hz : 0 ≤ z.re⟩
  refine ⟨trivial, ?_⟩
  change 0 ≤ (((M * r / (hbar * t) : ℝ) : ℂ) * z).re
  rw [Complex.re_ofReal_mul]; exact mul_nonneg (by positivity) hz

/-- Complex differentiability of `z ↦ abSeriesKernel M hbar ξ r φ θ t z` on `Complex.slitPlane`. -/
theorem differentiableOn_abSeriesKernel_slitPlane {M hbar r t : ℝ} (hM : 0 < M)
    (hhbar : 0 < hbar) (hr : 0 ≤ r) (ht : 0 < t) (ξ φ θ : ℝ) :
    DifferentiableOn ℂ (abSeriesKernel M hbar ξ r φ θ t) Complex.slitPlane := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · rw [show abSeriesKernel M hbar ξ 0 φ θ t = fun _ ↦ Complex.besselShiftSeries ξ (φ - θ) 0 from
      funext (abSeriesKernel_zero_radius M hbar ξ φ θ t)]
    exact differentiableOn_const _
  · have hc : 0 < M * r / (hbar * t) := by positivity
    refine (Complex.differentiableOn_besselShiftSeries ξ (φ - θ)).comp
      ((by fun_prop :
        Differentiable ℂ fun z : ℂ ↦ (((M * r / (hbar * t) : ℝ) : ℂ) * z)).differentiableOn)
      fun z hz ↦ ?_
    rw [Complex.mem_slitPlane_iff] at hz ⊢; rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    exact hz.imp (mul_pos hc) (mul_ne_zero hc.ne')

/-! ### Fresnel Integrand and Fresnel Integral Solution -/

/-- The rotated Fresnel integrand for the Aharonov–Bohm propagator with complex plane-wave
parameters `(a, b)`. -/
def fresnelIntegrand (M hbar ξ r φ t : ℝ) (a b : ℂ) (θ u : ℝ) : ℂ :=
  abSeriesKernel M hbar ξ r φ θ t ((u : ℂ) * Complex.exp (Complex.I * (Real.pi / 4))) *
    Complex.exp (-((M / (2 * hbar * t) : ℝ) : ℂ) * (u : ℂ) ^ 2) *
    Complex.exp (Complex.I * ((u : ℂ) * Complex.exp (Complex.I * (Real.pi / 4))) *
      (a * (Real.cos θ : ℂ) + b * (Real.sin θ : ℂ))) * (u : ℂ)

/-- Unfolds `fresnelIntegrand`. -/
theorem fresnelIntegrand_def (M hbar ξ r φ t : ℝ) (a b : ℂ) (θ u : ℝ) :
    fresnelIntegrand M hbar ξ r φ t a b θ u =
      abSeriesKernel M hbar ξ r φ θ t ((u : ℂ) * Complex.exp (Complex.I * (Real.pi / 4))) *
        Complex.exp (-((M / (2 * hbar * t) : ℝ) : ℂ) * (u : ℂ) ^ 2) *
        Complex.exp (Complex.I * ((u : ℂ) * Complex.exp (Complex.I * (Real.pi / 4))) *
          (a * (Real.cos θ : ℂ) + b * (Real.sin θ : ℂ))) * (u : ℂ) := by rfl

/-- The Fresnel integral representation `ψ_{a, b}(r, φ, t)` of the Aharonov–Bohm Schrödinger
evolution of the plane-wave datum `exp(i a x + i b y)`. -/
def abFresnelSol (M hbar ξ r φ t : ℝ) (a b : ℂ) : ℂ :=
  Complex.I * ((M / (2 * Real.pi * hbar * t) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) * (r : ℂ) ^ 2) *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ u in Ioi (0 : ℝ), fresnelIntegrand M hbar ξ r φ t a b θ u

/-- Unfolds `abFresnelSol`. -/
theorem abFresnelSol_def (M hbar ξ r φ t : ℝ) (a b : ℂ) :
    abFresnelSol M hbar ξ r φ t a b = Complex.I * ((M / (2 * Real.pi * hbar * t) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) * (r : ℂ) ^ 2) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ u in Ioi (0 : ℝ), fresnelIntegrand M hbar ξ r φ t a b θ u := by rfl

private lemma re_mul_exp_I_pi_div_four_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ ((u : ℂ) * Complex.exp (Complex.I * (Real.pi / 4))).re := by
  rw [show Complex.I * ((Real.pi : ℂ) / 4) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  exact mul_nonneg hu
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)

private lemma norm_linear_phase_exp_le (z a b : ℂ) (θ : ℝ) :
    ‖Complex.exp (Complex.I * z * (a * (Real.cos θ : ℂ) + b * (Real.sin θ : ℂ)))‖ ≤
      Real.exp ((‖a‖ + ‖b‖) * ‖z‖) := by
  rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, mul_comm ‖z‖]
  refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (norm_nonneg z)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [Real.abs_cos_le_one θ, Real.abs_sin_le_one θ, norm_nonneg a, norm_nonneg b]

private lemma linear_exp_neg_sq_le_gaussian {δ : ℝ} (hδ : 0 < δ) (α c : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : ℝ, 0 ≤ u →
      (4 * (1 + α * u) * Real.exp (3 * α * u)) * Real.exp (-δ * u ^ 2 + c * u) * u ≤
        K * Real.exp (-(δ / 2) * u ^ 2) := by
  set C₁ : ℝ := 4 * α + c + 1
  refine ⟨4 * Real.exp (C₁ ^ 2 / (2 * δ)), by positivity, fun u hu ↦ ?_⟩
  have hpoly : (1 + α * u) * u ≤ Real.exp ((α + 1) * u) := by
    calc (1 + α * u) * u ≤ Real.exp (α * u) * Real.exp u :=
          mul_le_mul (by linarith [Real.add_one_le_exp (α * u)])
            (by linarith [Real.add_one_le_exp u]) hu (by positivity)
      _ = Real.exp ((α + 1) * u) := by rw [← Real.exp_add]; ring_nf
  have hsq : -δ * u ^ 2 + C₁ * u ≤ -(δ / 2) * u ^ 2 + C₁ ^ 2 / (2 * δ) := by
    have hnonneg : 0 ≤ (δ * u - C₁) ^ 2 / (2 * δ) := div_nonneg (sq_nonneg _) (by positivity)
    have hid : (δ * u - C₁) ^ 2 / (2 * δ) = (δ / 2) * u ^ 2 - C₁ * u + C₁ ^ 2 / (2 * δ) := by
      field_simp [hδ.ne']; ring
    linarith
  calc (4 * (1 + α * u) * Real.exp (3 * α * u)) * Real.exp (-δ * u ^ 2 + c * u) * u
      = 4 * ((1 + α * u) * u) * (Real.exp (3 * α * u) * Real.exp (-δ * u ^ 2 + c * u)) := by ring
    _ ≤ 4 * Real.exp ((α + 1) * u) *
          (Real.exp (3 * α * u) * Real.exp (-δ * u ^ 2 + c * u)) := by gcongr
    _ = 4 * Real.exp (-δ * u ^ 2 + C₁ * u) := by
        rw [← Real.exp_add, mul_assoc, ← Real.exp_add]; congr 2; simp only [C₁]; ring
    _ ≤ 4 * Real.exp (-(δ / 2) * u ^ 2 + C₁ ^ 2 / (2 * δ)) := by gcongr
    _ = 4 * Real.exp (C₁ ^ 2 / (2 * δ)) * Real.exp (-(δ / 2) * u ^ 2) := by rw [Real.exp_add]; ring

/-- Uniform Gaussian majorant for `abSeriesKernel` along the rotated Fresnel ray: for every `c : ℝ`,
there exists `K > 0` independent of `ξ, φ, θ, u` bounding
`‖abSeriesKernel M hbar ξ r φ θ t (u exp(i π / 4))‖ * exp(-(M / (2 ℏ t)) u² + c u) * u`
by `K * exp(-(M / (4 ℏ t)) u²)` for all `u ≥ 0`. -/
theorem exists_gaussian_bound_abSeriesKernel_rotated {M hbar r t : ℝ} (hM : 0 < M)
    (hhbar : 0 < hbar) (hr : 0 ≤ r) (ht : 0 < t) (c : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (ξ φ θ u : ℝ), 0 ≤ u →
      ‖abSeriesKernel M hbar ξ r φ θ t ((u : ℂ) * Complex.exp (Complex.I * (Real.pi / 4)))‖ *
          Real.exp (-(M / (2 * hbar * t)) * u ^ 2 + c * u) * u ≤
        K * Real.exp (-(M / (4 * hbar * t)) * u ^ 2) := by
  obtain ⟨K, hK, hbd⟩ := linear_exp_neg_sq_le_gaussian
    (by positivity : 0 < M / (2 * hbar * t)) (M * r / (2 * hbar * t)) c
  refine ⟨K, hK, fun ξ φ θ u hu ↦ ?_⟩
  have hF := norm_abSeriesKernel_le hM hhbar hr ht ξ φ θ
    ((u : ℂ) * Complex.exp (Complex.I * (Real.pi / 4)))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu, norm_exp_I_pi_div_four, mul_one,
    show 3 * M * r / (2 * hbar * t) = 3 * (M * r / (2 * hbar * t)) by ring] at hF
  have hγ2 : -(M / (2 * hbar * t) / 2) = -(M / (4 * hbar * t)) := by
    field_simp [hhbar.ne', ht.ne']; ring
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hF (Real.exp_pos _).le) hu).trans
      (by simpa only [hγ2] using hbd u hu)

private lemma continuousOn_fresnelIntegrand_prod {M hbar r t : ℝ} (hM : 0 < M) (hhbar : 0 < hbar)
    (hr : 0 ≤ r) (ht : 0 < t) (ξ φ : ℝ) (a b : ℂ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ fresnelIntegrand M hbar ξ r φ t a b p.1 p.2)
      (univ ×ˢ Ici (0 : ℝ)) := by
  let ψ : ℝ × ℝ → ℝ × ℂ := fun p ↦ (p.1, (p.2 : ℂ) * Complex.exp (Complex.I * (Real.pi / 4)))
  have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ abSeriesKernel M hbar ξ r φ p.1 t
      ((p.2 : ℂ) * Complex.exp (Complex.I * (Real.pi / 4)))) (univ ×ˢ Ici (0 : ℝ)) :=
    (continuousOn_abSeriesKernel_prod_re_nonneg hM hhbar hr ht ξ φ).comp
      (Continuous.continuousOn (by fun_prop : Continuous ψ))
      fun p hp ↦ ⟨trivial, re_mul_exp_I_pi_div_four_nonneg hp.2⟩
  have h2 : ContinuousOn (fun p : ℝ × ℝ ↦
      Complex.exp (-((M / (2 * hbar * t) : ℝ) : ℂ) * (p.2 : ℂ) ^ 2) *
        Complex.exp (Complex.I * ((p.2 : ℂ) * Complex.exp (Complex.I * (Real.pi / 4))) *
          (a * (Real.cos p.1 : ℂ) + b * (Real.sin p.1 : ℂ))) * (p.2 : ℂ))
      (univ ×ˢ Ici (0 : ℝ)) := Continuous.continuousOn (by fun_prop)
  exact (h1.mul h2).congr fun p _ ↦ by dsimp only [Pi.mul_apply]; rw [fresnelIntegrand_def]; ring

private lemma norm_fresnelIntegrand_le_gaussian {M hbar r t : ℝ} (hM : 0 < M) (hhbar : 0 < hbar)
    (hr : 0 ≤ r) (ht : 0 < t) (a b : ℂ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (ξ φ θ u : ℝ), 0 ≤ u →
      ‖fresnelIntegrand M hbar ξ r φ t a b θ u‖ ≤ K * Real.exp (-(M / (4 * hbar * t)) * u ^ 2) := by
  obtain ⟨K, hK, hbd⟩ := exists_gaussian_bound_abSeriesKernel_rotated hM hhbar hr ht (‖a‖ + ‖b‖)
  refine ⟨K, hK, fun ξ φ θ u hu ↦ ?_⟩
  set z : ℂ := (u : ℂ) * Complex.exp (Complex.I * (Real.pi / 4))
  have hquad : ‖Complex.exp (-((M / (2 * hbar * t) : ℝ) : ℂ) * (u : ℂ) ^ 2)‖ =
      Real.exp (-(M / (2 * hbar * t)) * u ^ 2) := by
    rw [show -((M / (2 * hbar * t) : ℝ) : ℂ) * (u : ℂ) ^ 2 =
      ((-(M / (2 * hbar * t)) * u ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hlin := norm_linear_phase_exp_le z a b θ
  rw [show ‖z‖ = u by dsimp only [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu,
    norm_exp_I_pi_div_four, mul_one] ] at hlin
  rw [fresnelIntegrand_def, norm_mul, norm_mul, norm_mul, hquad, Complex.norm_real,
    Real.norm_of_nonneg hu]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlin (by positivity)) hu).trans ?_
  simpa only [Real.exp_add, mul_assoc] using hbd ξ φ θ u hu

/-- Radial integrability of `fresnelIntegrand M hbar ξ r φ t a b θ` on `(0, ∞)`. -/
theorem integrableOn_fresnelIntegrand {M hbar r t : ℝ} (hM : 0 < M) (hhbar : 0 < hbar)
    (hr : 0 ≤ r) (ht : 0 < t) (ξ φ : ℝ) (a b : ℂ) (θ : ℝ) :
    IntegrableOn (fresnelIntegrand M hbar ξ r φ t a b θ) (Ioi (0 : ℝ)) := by
  obtain ⟨K, _, hbd⟩ := norm_fresnelIntegrand_le_gaussian hM hhbar hr ht a b
  have hcont : ContinuousOn (fresnelIntegrand M hbar ξ r φ t a b θ) (Ioi (0 : ℝ)) :=
    (continuousOn_fresnelIntegrand_prod hM hhbar hr ht ξ φ a b).comp
      (Continuous.continuousOn (by fun_prop : Continuous fun u : ℝ ↦ (θ, u)))
      fun u (hu : 0 < u) ↦ ⟨trivial, hu.le⟩
  refine (((integrable_exp_neg_mul_sq (by positivity : 0 < M / (4 * hbar * t))).const_mul K)
    |>.integrableOn).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u); exact hbd ξ φ θ u hu.le

/-- Joint integrability of `(θ, u) ↦ fresnelIntegrand M hbar ξ r φ t a b θ u` on
`(0, 2 π] × (0, ∞)`. -/
theorem integrableOn_fresnelIntegrand_prod {M hbar r t : ℝ} (hM : 0 < M) (hhbar : 0 < hbar)
    (hr : 0 ≤ r) (ht : 0 < t) (ξ φ : ℝ) (a b : ℂ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ fresnelIntegrand M hbar ξ r φ t a b p.1 p.2)
      (Ioc 0 (2 * Real.pi) ×ˢ Ioi (0 : ℝ)) := by
  obtain ⟨K, _, hbd⟩ := norm_fresnelIntegrand_le_gaussian hM hhbar hr ht a b
  have hpm := Integrable.mul_prod
    (integrableOn_const (μ := volume) (s := Ioc 0 (2 * Real.pi)) (C := (1 : ℝ))
      (hs := measure_Ioc_lt_top.ne))
    (((integrable_exp_neg_mul_sq (by positivity : 0 < M / (4 * hbar * t))).const_mul K)
      |>.integrableOn (s := Ioi (0 : ℝ)))
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hpm
  have hcont := (continuousOn_fresnelIntegrand_prod hM hhbar hr ht ξ φ a b).mono
    (prod_mono (subset_univ (Ioc 0 (2 * Real.pi))) Ioi_subset_Ici_self)
  refine hpm.mono' (hcont.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioi)) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with ⟨θ, u⟩ ⟨_, hu0⟩
  simpa only [one_mul] using hbd ξ φ θ u (le_of_lt hu0)

private lemma norm_exp_neg_I_mul_sq (ε u : ℝ) :
    ‖Complex.exp (-Complex.I * (ε : ℂ) * (u : ℂ) ^ 2)‖ = 1 := by
  rw [show -Complex.I * (ε : ℂ) * (u : ℂ) ^ 2 = ((-(ε * u ^ 2) : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma continuous_integral_modulated_fresnelIntegrand {M hbar r t : ℝ} (hM : 0 < M)
    (hhbar : 0 < hbar) (hr : 0 ≤ r) (ht : 0 < t) (ξ φ ε : ℝ) (a b : ℂ) :
    Continuous fun θ : ℝ ↦ ∫ u in Ioi (0 : ℝ),
      Complex.exp (-Complex.I * (ε : ℂ) * (u : ℂ) ^ 2) *
        fresnelIntegrand M hbar ξ r φ t a b θ u := by
  obtain ⟨K, _, hbd⟩ := norm_fresnelIntegrand_le_gaussian hM hhbar hr ht a b
  have hprod_cont := continuousOn_fresnelIntegrand_prod hM hhbar hr ht ξ φ a b
  refine continuous_of_dominated
    (bound := fun u : ℝ ↦ K * Real.exp (-(M / (4 * hbar * t)) * u ^ 2)) (fun θ ↦ ?_) (fun θ ↦ ?_)
    (((integrable_exp_neg_mul_sq (by positivity : 0 < M / (4 * hbar * t))).const_mul K)
      |>.integrableOn) ?_
  · have hcont : ContinuousOn (fun u : ℝ ↦ Complex.exp (-Complex.I * (ε : ℂ) * (u : ℂ) ^ 2) *
        fresnelIntegrand M hbar ξ r φ t a b θ u) (Ioi (0 : ℝ)) :=
      (Continuous.continuousOn (by fun_prop)).mul
        (hprod_cont.comp (Continuous.continuousOn (by fun_prop : Continuous fun u : ℝ ↦ (θ, u)))
          fun u (hu : 0 < u) ↦ ⟨trivial, hu.le⟩)
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    rw [norm_mul, norm_exp_neg_I_mul_sq, one_mul]; exact hbd ξ φ θ u hu.le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    refine continuous_const.mul (continuous_iff_continuousAt.mpr fun θ ↦ ?_)
    have hmem : univ ×ˢ Ici (0 : ℝ) ∈ 𝓝 (θ, u) :=
      Filter.mem_of_superset (prod_mem_nhds univ_mem (Ioi_mem_nhds hu))
        (prod_mono Subset.rfl Ioi_subset_Ici_self)
    exact ContinuousAt.comp (f := fun θ' : ℝ ↦ (θ', u)) (hprod_cont.continuousAt hmem)
      ((by fun_prop : Continuous fun θ' : ℝ ↦ (θ', u)).continuousAt)

/-- Continuity of the inner radial Fresnel integral
`θ ↦ ∫ u in Ioi 0, fresnelIntegrand M hbar ξ r φ t a b θ u` on all of `ℝ`. -/
theorem continuous_integral_fresnelIntegrand {M hbar r t : ℝ} (hM : 0 < M) (hhbar : 0 < hbar)
    (hr : 0 ≤ r) (ht : 0 < t) (ξ φ : ℝ) (a b : ℂ) :
    Continuous fun θ : ℝ ↦ ∫ u in Ioi (0 : ℝ), fresnelIntegrand M hbar ξ r φ t a b θ u := by
  simpa using continuous_integral_modulated_fresnelIntegrand hM hhbar hr ht ξ φ 0 a b

/-! ### Disproofs of the Unregularized Radial and Circular Arc Integrals -/

/-- At zero magnetic flux `ξ = 0`, for any real parameters `M, hbar, r, t, φ, θ, a, b : ℝ`, the
unregularized radial propagator integrand has norm identically `ρ` on `(0, ∞)` and is therefore not
Lebesgue integrable on `(0, ∞)`. -/
theorem not_integrableOn_unregularized_radialIntegrand (M hbar r φ θ t a b : ℝ) :
    ¬ IntegrableOn (fun ρ : ℝ ↦
        Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) * ((ρ : ℂ) ^ 2 + (r : ℂ) ^ 2)) *
          abSeriesKernel M hbar 0 r φ θ t (ρ : ℂ) *
          Complex.exp (Complex.I * (ρ : ℂ) *
            ((a : ℂ) * (Real.cos θ : ℂ) + (b : ℂ) * (Real.sin θ : ℂ))) * (ρ : ℂ))
      (Ioi (0 : ℝ)) := by
  intro hint
  have hnorm_int : IntegrableOn (fun ρ : ℝ ↦ ρ) (Ioi (0 : ℝ)) := by
    refine IntegrableOn.congr_fun hint.norm (fun ρ (hρ : 0 < ρ) ↦ ?_) measurableSet_Ioi
    change ‖Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) *
        ((ρ : ℂ) ^ 2 + (r : ℂ) ^ 2)) * abSeriesKernel M hbar 0 r φ θ t (ρ : ℂ) *
        Complex.exp (Complex.I * (ρ : ℂ) *
          ((a : ℂ) * (Real.cos θ : ℂ) + (b : ℂ) * (Real.sin θ : ℂ))) * (ρ : ℂ)‖ = ρ
    rw [abSeriesKernel_zero_flux, norm_mul, norm_mul, norm_mul,
      show Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) * ((ρ : ℂ) ^ 2 + (r : ℂ) ^ 2) =
        (((M / (2 * hbar * t)) * (ρ ^ 2 + r ^ 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show -Complex.I * (((M * r / (hbar * t) : ℝ) : ℂ) * (ρ : ℂ)) * (Real.cos (φ - θ) : ℂ) =
        ((-(M * r / (hbar * t) * ρ * Real.cos (φ - θ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show Complex.I * (ρ : ℂ) * ((a : ℂ) * (Real.cos θ : ℂ) + (b : ℂ) * (Real.sin θ : ℂ)) =
        ((ρ * (a * Real.cos θ + b * Real.sin θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
      one_mul, one_mul, one_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have hsub : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi (1 : ℝ)) := by
    refine (hnorm_int.mono_set (Ioi_subset_Ioi zero_le_one)).mono'
      (continuousOn_const.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ (hρ : 1 < ρ)
    rw [Real.norm_of_nonneg zero_le_one]; exact hρ.le
  rw [integrableOn_const_iff] at hsub
  simp [Real.volume_Ioi] at hsub

/-- At `ξ = 0`, `r = 0`, `a = 0`, `b = 0`, for any `0 < M`, `0 < hbar`, `0 < t`, and `φ, θ : ℝ`,
the unregularized improper radial integral `R ↦ ∫ ρ in 0..R, ...` fails to converge as `R → ∞`. -/
theorem not_tendsto_unregularized_abRadialIntegral {M hbar t : ℝ} (hM : 0 < M) (hhbar : 0 < hbar)
    (ht : 0 < t) (φ θ : ℝ) :
    ¬ ∃ L : ℂ, Tendsto (fun R : ℝ ↦ ∫ ρ in (0 : ℝ)..R,
        Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) * (ρ : ℂ) ^ 2) *
          abSeriesKernel M hbar 0 0 φ θ t (ρ : ℂ) *
          Complex.exp (Complex.I * (ρ : ℂ) *
            ((0 : ℂ) * (Real.cos θ : ℂ) + (0 : ℂ) * (Real.sin θ : ℂ))) * (ρ : ℂ))
      atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  refine Complex.not_tendsto_integral_mul_exp_I_mul_sq (by positivity : 0 < M / (2 * hbar * t))
    ⟨L, hL.congr fun R ↦ intervalIntegral.integral_congr fun ρ _ ↦ ?_⟩
  simp only [abSeriesKernel_zero_flux, mul_zero, zero_div, Complex.ofReal_zero, zero_mul, add_zero,
    Complex.exp_zero, mul_one]; ring

/-- Arbitrary-radius improper-integral disproof: for any `0 < M`, `0 < hbar`, `0 < t`, and `r, θ`,
at `ξ = 0`, `φ = θ + π / 2`, `a = 0`, `b = 0`, the unregularized inner radial integral diverges. -/
theorem not_tendsto_unregularized_radialIntegral_pos_radius {M hbar t : ℝ} (hM : 0 < M)
    (hhbar : 0 < hbar) (ht : 0 < t) (r θ : ℝ) :
    ¬ ∃ L : ℂ, Tendsto (fun R : ℝ ↦ ∫ ρ in (0 : ℝ)..R,
        Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) * ((ρ : ℂ) ^ 2 + (r : ℂ) ^ 2)) *
          abSeriesKernel M hbar 0 r (θ + Real.pi / 2) θ t (ρ : ℂ) *
          Complex.exp (Complex.I * (ρ : ℂ) *
            ((0 : ℂ) * (Real.cos θ : ℂ) + (0 : ℂ) * (Real.sin θ : ℂ))) * (ρ : ℂ))
      atTop (𝓝 L) := by
  set c_r : ℂ := Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) * (r : ℂ) ^ 2)
  have hc_ne : c_r ≠ 0 := Complex.exp_ne_zero _
  rintro ⟨L, hL⟩
  refine Complex.not_tendsto_integral_mul_exp_I_mul_sq (by positivity : 0 < M / (2 * hbar * t))
    ⟨c_r⁻¹ * L, ((tendsto_const_nhds (x := c_r⁻¹)).mul hL).congr fun R ↦ ?_⟩
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun ρ _ ↦ ?_
  have hexp_split : Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) *
      ((ρ : ℂ) ^ 2 + (r : ℂ) ^ 2)) =
      c_r * Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) * (ρ : ℂ) ^ 2) := by
    dsimp only [c_r]; rw [← Complex.exp_add]; congr 1; ring
  rw [abSeriesKernel_zero_flux, show θ + Real.pi / 2 - θ = Real.pi / 2 by ring,
    Real.cos_pi_div_two, hexp_split]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero, Complex.exp_zero, mul_one]
  linear_combination (ρ : ℂ) *
    Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) * (ρ : ℂ) ^ 2) * inv_mul_cancel₀ hc_ne

/-- Arbitrary-radius circular-arc disproof: for any `0 < M`, `0 < hbar`, `0 < t`, and `r, θ : ℝ`,
at `ξ = 0`, `φ = θ + π / 2`, `a = 0`, `b = 0`, the `[0, π / 4]` arc integral fails to vanish. -/
theorem not_tendsto_unregularized_arcIntegral_pos_radius {M hbar t : ℝ} (hM : 0 < M)
    (hhbar : 0 < hbar) (ht : 0 < t) (r θ : ℝ) :
    ¬ Tendsto (fun R : ℝ ↦ ∫ α in (0 : ℝ)..(Real.pi / 4),
        (Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) *
            ((R : ℂ) * Complex.exp (Complex.I * (α : ℂ))) ^ 2) *
          abSeriesKernel M hbar 0 r (θ + Real.pi / 2) θ t
            ((R : ℂ) * Complex.exp (Complex.I * (α : ℂ))) *
          Complex.exp (Complex.I * ((R : ℂ) * Complex.exp (Complex.I * (α : ℂ))) *
            ((0 : ℂ) * (Real.cos θ : ℂ) + (0 : ℂ) * (Real.sin θ : ℂ))) *
          ((R : ℂ) * Complex.exp (Complex.I * (α : ℂ)))) *
        (Complex.I * (R : ℂ) * Complex.exp (Complex.I * (α : ℂ)))) atTop (𝓝 0) := by
  intro harc
  refine Complex.not_tendsto_arc_mul_exp_I_mul_sq_zero (by positivity : 0 < M / (2 * hbar * t))
    (harc.congr fun R ↦ intervalIntegral.integral_congr fun α _ ↦ ?_)
  rw [abSeriesKernel_zero_flux, show θ + Real.pi / 2 - θ = Real.pi / 2 by ring, Real.cos_pi_div_two]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero, Complex.exp_zero, mul_one]; ring

private lemma zero_flux_resonant_cancel (M hbar r φ θ t : ℝ) (z : ℂ) :
    abSeriesKernel M hbar 0 r φ θ t z * Complex.exp (Complex.I * z *
      ((((M * r / (hbar * t)) * Real.cos φ : ℝ) : ℂ) * (Real.cos θ : ℂ) +
        (((M * r / (hbar * t)) * Real.sin φ : ℝ) : ℂ) * (Real.sin θ : ℂ))) = 1 := by
  rw [abSeriesKernel_zero_flux, ← Complex.exp_add, show
    -Complex.I * (((M * r / (hbar * t) : ℝ) : ℂ) * z) * (Real.cos (φ - θ) : ℂ) + Complex.I * z *
      ((((M * r / (hbar * t)) * Real.cos φ : ℝ) : ℂ) * (Real.cos θ : ℂ) +
        (((M * r / (hbar * t)) * Real.sin φ : ℝ) : ℂ) * (Real.sin θ : ℂ)) = 0 by
    rw [Real.cos_sub]; push_cast; ring, Complex.exp_zero]

/-- Full `[0, 2 π]`-integrated improper-integral disproof: for any `0 < M`, `0 < hbar`, `0 < t`,
and `r, φ : ℝ`, at `ξ = 0` with `a = (M r / (ℏ t)) cos φ` and `b = (M r / (ℏ t)) sin φ`, even the
angularly integrated improper radial propagator integral diverges as `R → ∞`. -/
theorem not_tendsto_unregularized_doubleIntegral_pos_radius {M hbar t : ℝ} (hM : 0 < M)
    (hhbar : 0 < hbar) (ht : 0 < t) (r φ : ℝ) :
    let a : ℝ := (M * r / (hbar * t)) * Real.cos φ
    let b : ℝ := (M * r / (hbar * t)) * Real.sin φ
    ¬ ∃ L : ℂ, Tendsto (fun R : ℝ ↦ ((M / (2 * Real.pi * hbar * t) : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ ρ in (0 : ℝ)..R,
          Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) * ((ρ : ℂ) ^ 2 + (r : ℂ) ^ 2)) *
            abSeriesKernel M hbar 0 r φ θ t (ρ : ℂ) *
            Complex.exp (Complex.I * (ρ : ℂ) *
              ((a : ℂ) * (Real.cos θ : ℂ) + (b : ℂ) * (Real.sin θ : ℂ))) * (ρ : ℂ))
      atTop (𝓝 L) := by
  intro a b ⟨L, hL⟩
  set pref : ℂ := ((M / (2 * Real.pi * hbar * t) : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) * (r : ℂ) ^ 2)
  have hpref_ne : pref ≠ 0 := mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
    (Complex.ofReal_ne_zero.mpr (by positivity))) (Complex.exp_ne_zero _)
  refine Complex.not_tendsto_integral_mul_exp_I_mul_sq (by positivity : 0 < M / (2 * hbar * t))
    ⟨pref⁻¹ * L, ((tendsto_const_nhds (x := pref⁻¹)).mul hL).congr fun R ↦ ?_⟩
  have hinner : ∀ θ : ℝ, (∫ ρ in (0 : ℝ)..R,
      Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) * ((ρ : ℂ) ^ 2 + (r : ℂ) ^ 2)) *
        abSeriesKernel M hbar 0 r φ θ t (ρ : ℂ) *
        Complex.exp (Complex.I * (ρ : ℂ) *
          ((a : ℂ) * (Real.cos θ : ℂ) + (b : ℂ) * (Real.sin θ : ℂ))) * (ρ : ℂ)) =
      Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) * (r : ℂ) ^ 2) *
        ∫ ρ in (0 : ℝ)..R,
          (ρ : ℂ) * Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) * (ρ : ℂ) ^ 2) := by
    intro θ
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ρ _ ↦ ?_
    rw [show Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) *
        ((ρ : ℂ) ^ 2 + (r : ℂ) ^ 2)) =
      Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) * (r : ℂ) ^ 2) *
        Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) * (ρ : ℂ) ^ 2) by
      rw [← Complex.exp_add]; congr 1; ring]
    linear_combination Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) * (r : ℂ) ^ 2) *
      Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) * (ρ : ℂ) ^ 2) * (ρ : ℂ) *
      zero_flux_resonant_cancel M hbar r φ θ t (ρ : ℂ)
  simp_rw [hinner]; rw [intervalIntegral.integral_const]
  simp only [sub_zero, Complex.real_smul, pref]
  linear_combination (∫ ρ in (0 : ℝ)..R,
    (ρ : ℂ) * Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) * (ρ : ℂ) ^ 2)) *
      inv_mul_cancel₀ hpref_ne

/-! ### Abel/Fresnel-Regularized Propagator and Repaired Contour Rotation -/

/-- The Abel-regularized (`exp(-ε ρ²)`, `ε > 0`) polar oscillatory Aharonov–Bohm propagator
integral for complex plane-wave parameters `(a, b)`. -/
def abDampedOscSol (M hbar ξ r φ t ε : ℝ) (a b : ℂ) : ℂ :=
  ((M / (2 * Real.pi * hbar * t) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) * (r : ℂ) ^ 2) *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ ρ in Ioi (0 : ℝ),
      Complex.exp (((-(ε : ℂ) + Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ))) * (ρ : ℂ) ^ 2) *
        abSeriesKernel M hbar ξ r φ θ t (ρ : ℂ) *
        Complex.exp (Complex.I * (ρ : ℂ) * (a * (Real.cos θ : ℂ) + b * (Real.sin θ : ℂ))) * (ρ : ℂ)

/-- Unfolds `abDampedOscSol`. -/
theorem abDampedOscSol_def (M hbar ξ r φ t ε : ℝ) (a b : ℂ) :
    abDampedOscSol M hbar ξ r φ t ε a b =
      ((M / (2 * Real.pi * hbar * t) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) * (r : ℂ) ^ 2) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ ρ in Ioi (0 : ℝ),
          Complex.exp (((-(ε : ℂ) + Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ))) * (ρ : ℂ) ^ 2) *
            abSeriesKernel M hbar ξ r φ θ t (ρ : ℂ) *
            Complex.exp (Complex.I * (ρ : ℂ) *
              (a * (Real.cos θ : ℂ) + b * (Real.sin θ : ℂ))) * (ρ : ℂ) := by rfl

private lemma closedInfiniteSector_pi_div_four_subset_re_nonneg :
    Complex.closedInfiniteSector 0 (Real.pi / 4) ⊆ {z : ℂ | 0 ≤ z.re} := by
  intro z hz
  rcases Complex.mem_closedInfiniteSector.mp hz with ⟨R, hR, α, hα, rfl⟩
  change 0 ≤ ((R : ℂ) * Complex.exp (Complex.I * (α : ℂ))).re
  rw [mul_comm Complex.I (α : ℂ), Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  exact mul_nonneg hR
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα.1, Real.pi_pos], by linarith [hα.2, Real.pi_pos]⟩)

private lemma openInfiniteSector_pi_div_four_subset_slitPlane :
    Complex.openInfiniteSector 0 (Real.pi / 4) ⊆ Complex.slitPlane := by
  intro z hz
  rcases Complex.mem_openInfiniteSector.mp hz with ⟨R, hR, α, hα, rfl⟩
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  rw [mul_comm Complex.I (α : ℂ), Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  exact mul_pos hR
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], by linarith [hα.2, Real.pi_pos]⟩)

private lemma damped_polar_sq_re (ε γ R α : ℝ) :
    (((-(ε : ℂ) + Complex.I * (γ : ℂ)) * ((R : ℂ) * Complex.exp (Complex.I * (α : ℂ))) ^ 2)).re =
      -ε * R ^ 2 * Real.cos (2 * α) - γ * R ^ 2 * Real.sin (2 * α) := by
  rw [mul_pow, show Complex.exp (Complex.I * (α : ℂ)) ^ 2 =
      Complex.exp (((2 * α : ℝ) : ℂ) * Complex.I) by rw [← Complex.exp_nat_mul]; push_cast; ring_nf,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, pow_two]; ring

/-- Radial integrability of the Abel-regularized oscillatory integrand on `(0, ∞)` for `ε > 0`. -/
theorem integrableOn_abDampedOscIntegrand {M hbar r t ε : ℝ} (hM : 0 < M) (hhbar : 0 < hbar)
    (hr : 0 ≤ r) (ht : 0 < t) (hε : 0 < ε) (ξ φ : ℝ) (a b : ℂ) (θ : ℝ) :
    IntegrableOn (fun ρ : ℝ ↦
        Complex.exp (((-(ε : ℂ) + Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ))) * (ρ : ℂ) ^ 2) *
          abSeriesKernel M hbar ξ r φ θ t (ρ : ℂ) *
          Complex.exp (Complex.I * (ρ : ℂ) * (a * (Real.cos θ : ℂ) + b * (Real.sin θ : ℂ))) *
          (ρ : ℂ)) (Ioi (0 : ℝ)) := by
  obtain ⟨K, _, hbd⟩ := linear_exp_neg_sq_le_gaussian hε (M * r / (2 * hbar * t)) (‖a‖ + ‖b‖)
  have hcont_F : ContinuousOn (fun ρ : ℝ ↦ abSeriesKernel M hbar ξ r φ θ t (ρ : ℂ)) (Ioi 0) :=
    (continuousOn_abSeriesKernel_re_nonneg hM hhbar hr ht ξ φ θ).comp
      (Continuous.continuousOn (by fun_prop)) fun ρ (hρ : 0 < ρ) ↦ by simpa using hρ.le
  have hcont : ContinuousOn (fun ρ : ℝ ↦
      Complex.exp (((-(ε : ℂ) + Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ))) * (ρ : ℂ) ^ 2) *
        abSeriesKernel M hbar ξ r φ θ t (ρ : ℂ) *
        Complex.exp (Complex.I * (ρ : ℂ) * (a * (Real.cos θ : ℂ) + b * (Real.sin θ : ℂ))) *
        (ρ : ℂ)) (Ioi 0) := (((Continuous.continuousOn (by fun_prop)).mul hcont_F).mul
    (Continuous.continuousOn (by fun_prop))).mul (Continuous.continuousOn (by fun_prop))
  refine (((integrable_exp_neg_mul_sq (by positivity : 0 < ε / 2)).const_mul K).integrableOn).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ (hρ : 0 < ρ)
  have hre := damped_polar_sq_re ε (M / (2 * hbar * t)) ρ 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, Real.cos_zero,
    Real.sin_zero, sub_zero] at hre
  have hF := norm_abSeriesKernel_le hM hhbar hr ht ξ φ θ (ρ : ℂ)
  rw [Complex.norm_real, Real.norm_of_nonneg hρ.le,
    show 3 * M * r / (2 * hbar * t) = 3 * (M * r / (2 * hbar * t)) by ring] at hF
  have hlin := norm_linear_phase_exp_le (ρ : ℂ) a b θ
  rw [Complex.norm_real, Real.norm_of_nonneg hρ.le] at hlin
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp, hre, Complex.norm_real,
    Real.norm_of_nonneg hρ.le]
  calc Real.exp (-ε * ρ ^ 2) * ‖abSeriesKernel M hbar ξ r φ θ t (ρ : ℂ)‖ *
          ‖Complex.exp (Complex.I * (ρ : ℂ) * (a * (Real.cos θ : ℂ) + b * (Real.sin θ : ℂ)))‖ * ρ
      ≤ Real.exp (-ε * ρ ^ 2) *
          (4 * (1 + (M * r / (2 * hbar * t)) * ρ) * Real.exp (3 * (M * r / (2 * hbar * t)) * ρ)) *
          Real.exp ((‖a‖ + ‖b‖) * ρ) * ρ := by gcongr
    _ = (4 * (1 + (M * r / (2 * hbar * t)) * ρ) * Real.exp (3 * (M * r / (2 * hbar * t)) * ρ)) *
          (Real.exp (-ε * ρ ^ 2) * Real.exp ((‖a‖ + ‖b‖) * ρ)) * ρ := by ring
    _ ≤ K * Real.exp (-(ε / 2) * ρ ^ 2) := by rw [← Real.exp_add]; exact hbd ρ hρ.le

private lemma exp_I_pi_div_four_mul_self :
    Complex.exp (Complex.I * (Real.pi / 4)) * Complex.exp (Complex.I * (Real.pi / 4)) =
      Complex.I := by
  rw [← Complex.exp_add, show Complex.I * ((Real.pi : ℂ) / 4) + Complex.I * ((Real.pi : ℂ) / 4) =
    (Real.pi : ℂ) / 2 * Complex.I by ring, Complex.exp_pi_div_two_mul_I]

/-- **Exact sector contour rotation for the Abel-regularized propagator**: for every fixed `ε > 0`,
rotating the radial ray from `[0, ∞)` to `exp(i π / 4) [0, ∞)` identifies `abDampedOscSol` with the
`exp(-i ε u²)`-modulated Fresnel integral. -/
theorem abDampedOscSol_eq_rotated {M hbar r t ε : ℝ} (hM : 0 < M) (hhbar : 0 < hbar)
    (hr : 0 ≤ r) (ht : 0 < t) (hε : 0 < ε) (ξ φ : ℝ) (a b : ℂ) :
    abDampedOscSol M hbar ξ r φ t ε a b =
      Complex.I * ((M / (2 * Real.pi * hbar * t) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) * (r : ℂ) ^ 2) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ u in Ioi (0 : ℝ),
          Complex.exp (-Complex.I * (ε : ℂ) * (u : ℂ) ^ 2) *
            fresnelIntegrand M hbar ξ r φ t a b θ u := by
  set γ : ℝ := M / (2 * hbar * t)
  have hγ : 0 < γ := by positivity
  have hpi4 : Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (Real.pi / 4)) := by push_cast; rfl
  have hinner : ∀ θ : ℝ, (∫ ρ in Ioi (0 : ℝ),
      Complex.exp (((-(ε : ℂ) + Complex.I * (γ : ℂ))) * (ρ : ℂ) ^ 2) *
        abSeriesKernel M hbar ξ r φ θ t (ρ : ℂ) *
        Complex.exp (Complex.I * (ρ : ℂ) * (a * (Real.cos θ : ℂ) + b * (Real.sin θ : ℂ))) *
        (ρ : ℂ)) = Complex.I * ∫ u in Ioi (0 : ℝ),
      Complex.exp (-Complex.I * (ε : ℂ) * (u : ℂ) ^ 2) *
        fresnelIntegrand M hbar ξ r φ t a b θ u := by
    intro θ
    let g : ℂ → ℂ := fun z ↦ Complex.exp (((-(ε : ℂ) + Complex.I * (γ : ℂ))) * z ^ 2) *
      abSeriesKernel M hbar ξ r φ θ t z *
      Complex.exp (Complex.I * z * (a * (Real.cos θ : ℂ) + b * (Real.sin θ : ℂ))) * z
    have hc : ContinuousOn g (Complex.closedInfiniteSector 0 (Real.pi / 4)) :=
      (((Continuous.continuousOn (by fun_prop)).mul
        ((continuousOn_abSeriesKernel_re_nonneg hM hhbar hr ht ξ φ θ).mono
          closedInfiniteSector_pi_div_four_subset_re_nonneg)).mul
        (Continuous.continuousOn (by fun_prop))).mul (Continuous.continuousOn (by fun_prop))
    have hd : DifferentiableOn ℂ g (Complex.openInfiniteSector 0 (Real.pi / 4)) :=
      (((Differentiable.differentiableOn (by fun_prop)).mul
        ((differentiableOn_abSeriesKernel_slitPlane hM hhbar hr ht ξ φ θ).mono
          openInfiniteSector_pi_div_four_subset_slitPlane)).mul
        (Differentiable.differentiableOn (by fun_prop))).mul
          (Differentiable.differentiableOn (by fun_prop))
    have hbound : ∀ R : ℝ, 1 ≤ R → ∀ α ∈ Icc (0 : ℝ) (Real.pi / 4),
        ‖g ((R : ℂ) * Complex.exp (Complex.I * (α : ℂ)))‖ ≤
          (4 * (1 + M * r / (2 * hbar * t))) * (1 + R) ^ 2 *
            Real.exp (-ε * R ^ 2 * Real.cos (2 * α) - γ * R ^ 2 * Real.sin (2 * α) +
              (3 * M * r / (2 * hbar * t) + ‖a‖ + ‖b‖) * R) := by
      intro R hR α _
      set z : ℂ := (R : ℂ) * Complex.exp (Complex.I * (α : ℂ))
      have hz_norm : ‖z‖ = R := by
        dsimp only [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          Complex.norm_exp_I_mul_ofReal, mul_one]
      have h2 := norm_abSeriesKernel_le hM hhbar hr ht ξ φ θ z; rw [hz_norm] at h2
      have h2_full := h2.trans (mul_le_mul_of_nonneg_right
        (show 4 * (1 + (M * r / (2 * hbar * t)) * R) ≤
          4 * (1 + M * r / (2 * hbar * t)) * (1 + R) by
          nlinarith [show 0 ≤ M * r / (2 * hbar * t) by positivity]) (Real.exp_pos _).le)
      have h3 := norm_linear_phase_exp_le z a b θ; rw [hz_norm] at h3
      have hR1 : R ≤ 1 + R := by linarith
      dsimp only [g]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp, damped_polar_sq_re, hz_norm]
      calc Real.exp (-ε * R ^ 2 * Real.cos (2 * α) - γ * R ^ 2 * Real.sin (2 * α)) *
              ‖abSeriesKernel M hbar ξ r φ θ t z‖ *
              ‖Complex.exp (Complex.I * z * (a * (Real.cos θ : ℂ) + b * (Real.sin θ : ℂ)))‖ * R
          ≤ Real.exp (-ε * R ^ 2 * Real.cos (2 * α) - γ * R ^ 2 * Real.sin (2 * α)) *
              ((4 * (1 + M * r / (2 * hbar * t)) * (1 + R)) *
                Real.exp ((3 * M * r / (2 * hbar * t)) * R)) *
              Real.exp ((‖a‖ + ‖b‖) * R) * (1 + R) := by gcongr
        _ = (4 * (1 + M * r / (2 * hbar * t))) * (1 + R) ^ 2 *
              (Real.exp (-ε * R ^ 2 * Real.cos (2 * α) - γ * R ^ 2 * Real.sin (2 * α)) *
                (Real.exp ((3 * M * r / (2 * hbar * t)) * R) *
                  Real.exp ((‖a‖ + ‖b‖) * R))) := by ring
        _ = (4 * (1 + M * r / (2 * hbar * t))) * (1 + R) ^ 2 *
              Real.exp (-ε * R ^ 2 * Real.cos (2 * α) - γ * R ^ 2 * Real.sin (2 * α) +
                (3 * M * r / (2 * hbar * t) + ‖a‖ + ‖b‖) * R) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
    have heq_int := tendsto_nhds_unique
      (intervalIntegral_tendsto_integral_Ioi 0
        (integrableOn_abDampedOscIntegrand hM hhbar hr ht hε ξ φ a b θ) tendsto_id)
      (Complex.tendsto_integral_ray_eq_rotated_damped hε hγ hc hd hbound)
    rw [heq_int, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    dsimp only [g]; rw [hpi4, fresnelIntegrand_def]
    set w : ℂ := Complex.exp (Complex.I * (Real.pi / 4))
    have hw2 : w * w = Complex.I := exp_I_pi_div_four_mul_self
    have hexp_split : Complex.exp (((-(ε : ℂ) + Complex.I * (γ : ℂ))) * ((u : ℂ) * w) ^ 2) =
        Complex.exp (-Complex.I * (ε : ℂ) * (u : ℂ) ^ 2) *
          Complex.exp (-(γ : ℂ) * (u : ℂ) ^ 2) := by
      rw [show ((u : ℂ) * w) ^ 2 = Complex.I * (u : ℂ) ^ 2 by linear_combination (u : ℂ) ^ 2 * hw2,
        ← Complex.exp_add]; congr 1
      linear_combination (γ : ℂ) * (u : ℂ) ^ 2 * Complex.I_mul_I
    rw [hexp_split]
    linear_combination (Complex.exp (-Complex.I * (ε : ℂ) * (u : ℂ) ^ 2) *
      (abSeriesKernel M hbar ξ r φ θ t ((u : ℂ) * w) * Complex.exp (-(γ : ℂ) * (u : ℂ) ^ 2) *
        Complex.exp (Complex.I * ((u : ℂ) * w) * (a * (Real.cos θ : ℂ) + b * (Real.sin θ : ℂ))) *
        (u : ℂ))) * hw2
  rw [abDampedOscSol_def]
  simp_rw [show ((M / (2 * hbar * t) : ℝ) : ℂ) = (γ : ℂ) from rfl, hinner,
    intervalIntegral.integral_const_mul]; ring

/-- **Repaired Fresnel representation of the Aharonov–Bohm propagator**: for all `0 < M`,
`0 < hbar`, `0 ≤ r`, `0 < t`, `ξ, φ : ℝ`, and `a, b : ℂ`, `abDampedOscSol M hbar ξ r φ t ε a b`
converges as `ε → 0⁺` to `abFresnelSol M hbar ξ r φ t a b`. -/
theorem tendsto_abDampedOscSol_eq_abFresnelSol {M hbar r t : ℝ} (hM : 0 < M) (hhbar : 0 < hbar)
    (hr : 0 ≤ r) (ht : 0 < t) (ξ φ : ℝ) (a b : ℂ) :
    Tendsto (fun ε : ℝ ↦ abDampedOscSol M hbar ξ r φ t ε a b)
      (𝓝[>] 0) (𝓝 (abFresnelSol M hbar ξ r φ t a b)) := by
  obtain ⟨K, _, hbd⟩ := norm_fresnelIntegrand_le_gaussian hM hhbar hr ht a b
  have hgauss_int : IntegrableOn (fun u : ℝ ↦ K * Real.exp (-(M / (4 * hbar * t)) * u ^ 2))
      (Ioi (0 : ℝ)) :=
    ((integrable_exp_neg_mul_sq (by positivity : 0 < M / (4 * hbar * t))).const_mul K).integrableOn
  set G : ℝ → ℝ → ℂ := fun ε θ ↦ ∫ u in Ioi (0 : ℝ),
    Complex.exp (-Complex.I * (ε : ℂ) * (u : ℂ) ^ 2) * fresnelIntegrand M hbar ξ r φ t a b θ u
  have hG_tendsto : ∀ θ : ℝ, Tendsto (fun ε : ℝ ↦ G ε θ) (𝓝[>] 0)
      (𝓝 (∫ u in Ioi (0 : ℝ), fresnelIntegrand M hbar ξ r φ t a b θ u)) := by
    intro θ
    have hint := integrableOn_fresnelIntegrand hM hhbar hr ht ξ φ a b θ
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun u : ℝ ↦ ‖fresnelIntegrand M hbar ξ r φ t a b θ u‖)
      (Eventually.of_forall fun ε ↦
        ((Continuous.continuousOn (by fun_prop)).aestronglyMeasurable measurableSet_Ioi).mul
          hint.aestronglyMeasurable)
      (Eventually.of_forall fun ε ↦ Eventually.of_forall fun u ↦ by
        rw [norm_mul, norm_exp_neg_I_mul_sq, one_mul])
      hint.norm (Eventually.of_forall fun u ↦ ?_)
    have hc : Continuous fun ε : ℝ ↦ Complex.exp (-Complex.I * (ε : ℂ) * (u : ℂ) ^ 2) *
        fresnelIntegrand M hbar ξ r φ t a b θ u := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  set C_dom : ℝ := ∫ u in Ioi (0 : ℝ), K * Real.exp (-(M / (4 * hbar * t)) * u ^ 2)
  have houter : Tendsto (fun ε : ℝ ↦ ∫ θ in Ioc 0 (2 * Real.pi), G ε θ) (𝓝[>] 0)
      (𝓝 (∫ θ in Ioc 0 (2 * Real.pi),
        ∫ u in Ioi (0 : ℝ), fresnelIntegrand M hbar ξ r φ t a b θ u)) := by
    refine tendsto_integral_filter_of_dominated_convergence (bound := fun _ : ℝ ↦ C_dom)
      (Eventually.of_forall fun ε ↦
        (continuous_integral_modulated_fresnelIntegrand hM hhbar hr ht ξ φ ε a b)
          |>.aestronglyMeasurable)
      (Eventually.of_forall fun ε ↦ Eventually.of_forall fun θ ↦ ?_)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (Eventually.of_forall hG_tendsto)
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae ?_ hgauss_int ?_)
    · refine IntegrableOn.congr_fun
        (integrableOn_fresnelIntegrand hM hhbar hr ht ξ φ a b θ).norm (fun u _ ↦ ?_)
        measurableSet_Ioi
      change ‖fresnelIntegrand M hbar ξ r φ t a b θ u‖ =
        ‖Complex.exp (-Complex.I * (ε : ℂ) * (u : ℂ) ^ 2) * fresnelIntegrand M hbar ξ r φ t a b θ u‖
      rw [norm_mul, norm_exp_neg_I_mul_sq, one_mul]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      rw [norm_mul, norm_exp_neg_I_mul_sq, one_mul]; exact hbd ξ φ θ u hu.le
  have houter_ivl : Tendsto (fun ε : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), G ε θ) (𝓝[>] 0)
      (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ u in Ioi (0 : ℝ), fresnelIntegrand M hbar ξ r φ t a b θ u)) := by
    simpa only [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      using houter
  have hfull := (tendsto_const_nhds (x :=
    Complex.I * ((M / (2 * Real.pi * hbar * t) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) * (r : ℂ) ^ 2))).mul houter_ivl
  rw [← abFresnelSol_def] at hfull
  refine hfull.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (abDampedOscSol_eq_rotated hM hhbar hr ht hε ξ φ a b).symm

/-- Non-vacuity and benchmark evaluation at arbitrary radius: at zero flux `ξ = 0` with resonant
frequencies `a = (M r / (ℏ t)) cos φ`, `b = (M r / (ℏ t)) sin φ`, `abFresnelSol` equals
`i exp((i M / (2 ℏ t)) r²)` (unit modulus, hence nonzero for every positive radius `r > 0`). -/
theorem abFresnelSol_zero_flux_resonant {M hbar t : ℝ} (hM : 0 < M) (hhbar : 0 < hbar)
    (ht : 0 < t) (r φ : ℝ) :
    abFresnelSol M hbar 0 r φ t ((((M * r / (hbar * t)) * Real.cos φ : ℝ) : ℂ))
        ((((M * r / (hbar * t)) * Real.sin φ : ℝ) : ℂ)) =
      Complex.I * Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) * (r : ℂ) ^ 2) := by
  set γ : ℝ := M / (2 * hbar * t)
  have hγ : 0 < γ := by positivity
  have hinner : ∀ θ : ℝ, (∫ u in Ioi (0 : ℝ), fresnelIntegrand M hbar 0 r φ t
      ((((M * r / (hbar * t)) * Real.cos φ : ℝ) : ℂ))
      ((((M * r / (hbar * t)) * Real.sin φ : ℝ) : ℂ)) θ u) = (2 * (γ : ℂ))⁻¹ := fun θ ↦ by
    have hcongr : ∀ u : ℝ, fresnelIntegrand M hbar 0 r φ t
        ((((M * r / (hbar * t)) * Real.cos φ : ℝ) : ℂ))
        ((((M * r / (hbar * t)) * Real.sin φ : ℝ) : ℂ)) θ u =
        (u : ℂ) * Complex.exp (-(γ : ℂ) * (u : ℂ) ^ 2) := fun u ↦ by
      rw [fresnelIntegrand_def]
      linear_combination ((u : ℂ) * Complex.exp (-(γ : ℂ) * (u : ℂ) ^ 2)) *
        zero_flux_resonant_cancel M hbar r φ θ t ((u : ℂ) * Complex.exp (Complex.I * (Real.pi / 4)))
    simp_rw [hcongr]; exact integral_mul_cexp_neg_mul_sq (by simp [hγ])
  rw [abFresnelSol_def]; simp_rw [hinner]; rw [intervalIntegral.integral_const]
  simp only [sub_zero, Complex.real_smul, γ]; push_cast
  field_simp [hM.ne', hhbar.ne', ht.ne', Real.pi_ne_zero]

end Papers.arxiv_2404_17828

end
