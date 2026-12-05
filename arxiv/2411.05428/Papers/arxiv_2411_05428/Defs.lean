module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Kogelbauer, Ilya Karlin, "Exact
   Non-Local Hydrodynamics Predict Rarefaction Effects", arXiv:2411.05428 (v1),
   https://arxiv.org/abs/2411.05428. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Core Definitions for Non-Local Hydrodynamics with Kinetic Boundary Conditions

This module defines the basic mathematical objects of Kogelbauer and Karlin,
*Exact Non-Local Hydrodynamics Predict Rarefaction Effects* (`arXiv:2411.05428v1`):

- The normalized 1D global Maxwellian `maxwellian` and its half-space Gaussian moments.
- Maxwell's reflective-diffusive kinetic boundary conditions `SatisfiesKineticBC` (eq. (5)).
- The half-space flux Fourier multiplier `halfSpaceFluxMultiplier` (eq. (11)), its conjugate
  symmetry under `f(v, -k) = star (f(v, k))` (eqs. (12)–(13)), and boundary moments
  `boundaryFlux` (eq. (14)).
- The 2×2 boundary-value linear system `boundaryMatrix` (eq. (15)), its explicit solution
  `meanFlowSol` / `stressSol` for `α ≠ 0` (eq. (17)), and non-uniqueness for purely reflective
  boundaries `α = 0`.
- The incomplete and full plasma dispersion functions `incompletePlasmaDispersion` (eq. (20)) and
  `plasmaDispersion`.
- Critical wave number `bgkCriticalWaveNumber` (eq. (21)), Knudsen number `knudsenNumber`
  (eq. (22)), and wall data for planar Couette flow (eq. (24)) and thermal creep (eqs. (28)–(29)).
-/

public section

namespace Papers.arxiv_2411_05428

open scoped Real Matrix
open MeasureTheory Set Filter Topology

/-! ### Global Maxwellian and Gaussian Half-Space Moments -/

/-- The one-dimensional global Maxwellian distribution `f^{eq}(v) = (1/√(2π)) exp(-v²/2)`
in units where thermal speed `v_T = 1` (main.tex, line 115). -/
noncomputable def maxwellian (v : ℝ) : ℝ :=
  (√(2 * π))⁻¹ * Real.exp (-(v ^ 2 / 2))

theorem maxwellian_def (v : ℝ) :
    maxwellian v = (√(2 * π))⁻¹ * Real.exp (-(v ^ 2 / 2)) := by rfl

@[simp]
theorem maxwellian_neg (v : ℝ) : maxwellian (-v) = maxwellian v := by
  simp [maxwellian]

theorem maxwellian_pos (v : ℝ) : 0 < maxwellian v := by
  unfold maxwellian
  positivity

theorem continuous_maxwellian : Continuous maxwellian := by
  unfold maxwellian
  fun_prop

theorem integrable_maxwellian : Integrable maxwellian := by
  have h : Integrable (fun v : ℝ => Real.exp (-(2⁻¹ : ℝ) * v ^ 2)) :=
    integrable_exp_neg_mul_sq (by positivity)
  have heq : maxwellian = fun v => (√(2 * π))⁻¹ * Real.exp (-(2⁻¹ : ℝ) * v ^ 2) := by
    ext v; simp only [maxwellian]; ring_nf
  rw [heq]
  exact h.const_mul _

theorem integral_maxwellian : ∫ v : ℝ, maxwellian v = 1 := by
  have heq : maxwellian = fun v => (√(2 * π))⁻¹ * Real.exp (-(2⁻¹ : ℝ) * v ^ 2) := by
    ext v; simp only [maxwellian]; ring_nf
  rw [heq, integral_const_mul, integral_gaussian]
  have hpi : 0 < √(2 * π) := by positivity
  rw [show π / (2⁻¹ : ℝ) = 2 * π by ring]
  exact inv_mul_cancel₀ hpi.ne'

theorem integral_Ioi_maxwellian : ∫ v in Ioi (0 : ℝ), maxwellian v = 1 / 2 := by
  have heq : maxwellian = fun v => (√(2 * π))⁻¹ * Real.exp (-(2⁻¹ : ℝ) * v ^ 2) := by
    ext v; simp only [maxwellian]; ring_nf
  rw [heq, integral_const_mul, integral_gaussian_Ioi]
  have hpi : 0 < √(2 * π) := by positivity
  rw [show π / (2⁻¹ : ℝ) = 2 * π by ring]
  field_simp [hpi.ne']

private theorem integrableOn_Ioi_pow_mul_exp_neg_half_sq (n : ℕ) :
    IntegrableOn (fun v : ℝ => v ^ n * Real.exp (-(v ^ 2 / 2))) (Ioi 0) := by
  have hs : (-1 : ℝ) < (n : ℝ) := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have h : IntegrableOn (fun v : ℝ => v ^ (n : ℝ) * Real.exp (-(2⁻¹ : ℝ) * v ^ 2)) (Ioi 0) :=
    (integrable_rpow_mul_exp_neg_mul_sq (b := (2⁻¹ : ℝ)) (by positivity) hs).integrableOn
  refine h.congr_fun (fun v _ => ?_) measurableSet_Ioi
  dsimp only
  rw [Real.rpow_natCast]
  ring_nf

theorem integrableOn_Ioi_pow_mul_maxwellian (n : ℕ) :
    IntegrableOn (fun v : ℝ => v ^ n * maxwellian v) (Ioi 0) := by
  have h : IntegrableOn (fun v : ℝ => (√(2 * π))⁻¹ * (v ^ n * Real.exp (-(v ^ 2 / 2)))) (Ioi 0) :=
    (integrableOn_Ioi_pow_mul_exp_neg_half_sq n).const_mul (√(2 * π))⁻¹
  refine h.congr_fun (fun v _ => ?_) measurableSet_Ioi
  simp only [maxwellian]; ring

private theorem integral_Ioi_mul_exp_neg_half_sq :
    ∫ v in Ioi (0 : ℝ), v * Real.exp (-(v ^ 2 / 2)) = 1 := by
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun v : ℝ => -Real.exp (-(v ^ 2 / 2)))
        (x * Real.exp (-(x ^ 2 / 2))) x := by
    intro x _
    have h1 : HasDerivAt (fun v : ℝ => -(v ^ 2 / 2)) (-x) x := by
      have := ((hasDerivAt_pow 2 x).div_const 2).neg
      convert this using 1
      ring
    convert h1.exp.neg using 1
    ring
  have htend : Tendsto (fun v : ℝ => -Real.exp (-(v ^ 2 / 2))) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = -0 by ring]
    refine Tendsto.neg ?_
    refine Real.tendsto_exp_atBot.comp ?_
    have hsq : Tendsto (fun v : ℝ => v ^ 2 / 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 2)
    exact tendsto_neg_atTop_atBot.comp hsq
  have hint : IntegrableOn (fun v : ℝ => v * Real.exp (-(v ^ 2 / 2))) (Ioi 0) := by
    simpa using integrableOn_Ioi_pow_mul_exp_neg_half_sq 1
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simpa using hftc

theorem integral_Ioi_mul_maxwellian :
    ∫ v in Ioi (0 : ℝ), v * maxwellian v = (√(2 * π))⁻¹ := by
  have heq : (fun v : ℝ => v * maxwellian v) =
      fun v => (√(2 * π))⁻¹ * (v * Real.exp (-(v ^ 2 / 2))) := by
    ext v; simp only [maxwellian]; ring
  rw [heq, integral_const_mul, integral_Ioi_mul_exp_neg_half_sq, mul_one]

private theorem integral_Ioi_sq_mul_exp_neg_half_sq :
    ∫ v in Ioi (0 : ℝ), v ^ 2 * Real.exp (-(v ^ 2 / 2)) = √(2 * π) / 2 := by
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun v : ℝ => -v * Real.exp (-(v ^ 2 / 2)))
        ((x ^ 2 - 1) * Real.exp (-(x ^ 2 / 2))) x := by
    intro x _
    have h1 : HasDerivAt (fun v : ℝ => -(v ^ 2 / 2)) (-x) x := by
      have := ((hasDerivAt_pow 2 x).div_const 2).neg
      convert this using 1; ring
    have h2 : HasDerivAt (fun v : ℝ => -v) (-1) x := (hasDerivAt_id x).neg
    convert h2.mul h1.exp using 1; ring
  have htend : Tendsto (fun v : ℝ => -v * Real.exp (-(v ^ 2 / 2))) atTop (𝓝 0) := by
    have hbound : ∀ᶠ v : ℝ in atTop, ‖-v * Real.exp (-(v ^ 2 / 2))‖ ≤
        v * Real.exp (-(v / 2)) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with v hv
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by linarith),
        abs_of_pos (Real.exp_pos _)]
      gcongr
      nlinarith
    refine squeeze_zero_norm' hbound ?_
    have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hcomp : Tendsto (fun v : ℝ => (v / 2) ^ 1 * Real.exp (-(v / 2))) atTop (𝓝 0) :=
      h0.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    have h2 := hcomp.const_mul 2
    simpa [mul_zero] using h2.congr (fun v => by ring)
  have hint1 : IntegrableOn (fun v : ℝ => v ^ 2 * Real.exp (-(v ^ 2 / 2))) (Ioi 0) :=
    integrableOn_Ioi_pow_mul_exp_neg_half_sq 2
  have hint0 : IntegrableOn (fun v : ℝ => Real.exp (-(v ^ 2 / 2))) (Ioi 0) := by
    simpa using integrableOn_Ioi_pow_mul_exp_neg_half_sq 0
  have hint : IntegrableOn (fun v : ℝ => (v ^ 2 - 1) * Real.exp (-(v ^ 2 / 2))) (Ioi 0) := by
    have hsub := hint1.sub hint0
    refine hsub.congr_fun (fun v _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  have hsplit : ∫ v in Ioi (0 : ℝ), (v ^ 2 - 1) * Real.exp (-(v ^ 2 / 2)) =
      (∫ v in Ioi (0 : ℝ), v ^ 2 * Real.exp (-(v ^ 2 / 2))) -
        ∫ v in Ioi (0 : ℝ), Real.exp (-(v ^ 2 / 2)) := by
    rw [← integral_sub hint1 hint0]
    congr 1; ext v; ring
  have hgauss : ∫ v in Ioi (0 : ℝ), Real.exp (-(v ^ 2 / 2)) = √(2 * π) / 2 := by
    have heq : (fun v : ℝ => Real.exp (-(v ^ 2 / 2))) =
        fun v => Real.exp (-(2⁻¹ : ℝ) * v ^ 2) := by
      ext v; ring_nf
    rw [heq, integral_gaussian_Ioi]
    rw [show π / (2⁻¹ : ℝ) = 2 * π by ring]
  simp only [neg_zero, zero_mul, sub_zero] at hftc
  linarith

theorem integral_Ioi_sq_mul_maxwellian :
    ∫ v in Ioi (0 : ℝ), v ^ 2 * maxwellian v = 1 / 2 := by
  have heq : (fun v : ℝ => v ^ 2 * maxwellian v) =
      fun v => (√(2 * π))⁻¹ * (v ^ 2 * Real.exp (-(v ^ 2 / 2))) := by
    ext v; simp only [maxwellian]; ring
  rw [heq, integral_const_mul, integral_Ioi_sq_mul_exp_neg_half_sq]
  have hpi : 0 < √(2 * π) := by positivity
  field_simp [hpi.ne']

private theorem integral_Ioi_cube_mul_exp_neg_half_sq :
    ∫ v in Ioi (0 : ℝ), v ^ 3 * Real.exp (-(v ^ 2 / 2)) = 2 := by
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun v : ℝ => -(v ^ 2 + 2) * Real.exp (-(v ^ 2 / 2)))
        (x ^ 3 * Real.exp (-(x ^ 2 / 2))) x := by
    intro x _
    have h1 : HasDerivAt (fun v : ℝ => -(v ^ 2 / 2)) (-x) x := by
      have := ((hasDerivAt_pow 2 x).div_const 2).neg
      convert this using 1; ring
    have h2 : HasDerivAt (fun v : ℝ => -(v ^ 2 + 2)) (-(2 * x)) x := by
      have := ((hasDerivAt_pow 2 x).add_const 2).neg
      convert this using 1; ring
    convert h2.mul h1.exp using 1; ring
  have htend : Tendsto (fun v : ℝ => -(v ^ 2 + 2) * Real.exp (-(v ^ 2 / 2))) atTop (𝓝 0) := by
    have hbound : ∀ᶠ v : ℝ in atTop,
        ‖-(v ^ 2 + 2) * Real.exp (-(v ^ 2 / 2))‖ ≤ 3 * (v ^ 2 * Real.exp (-(v / 2))) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with v hv
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity),
        abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-(v ^ 2 / 2)) ≤ Real.exp (-(v / 2)) := by
        gcongr; nlinarith
      have hpoly : v ^ 2 + 2 ≤ 3 * v ^ 2 := by nlinarith
      calc (v ^ 2 + 2) * Real.exp (-(v ^ 2 / 2))
          ≤ (3 * v ^ 2) * Real.exp (-(v / 2)) := by gcongr
        _ = 3 * (v ^ 2 * Real.exp (-(v / 2))) := by ring
    refine squeeze_zero_norm' hbound ?_
    have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have hcomp : Tendsto (fun v : ℝ => (v / 2) ^ 2 * Real.exp (-(v / 2))) atTop (𝓝 0) :=
      h0.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    have h12 := hcomp.const_mul 12
    simpa [mul_zero] using h12.congr (fun v => by ring)
  have hint := integrableOn_Ioi_pow_mul_exp_neg_half_sq 3
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  norm_num at hftc
  exact hftc

theorem integral_Ioi_cube_mul_maxwellian :
    ∫ v in Ioi (0 : ℝ), v ^ 3 * maxwellian v = 2 / √(2 * π) := by
  have heq : (fun v : ℝ => v ^ 3 * maxwellian v) =
      fun v => (√(2 * π))⁻¹ * (v ^ 3 * Real.exp (-(v ^ 2 / 2))) := by
    ext v; simp only [maxwellian]; ring
  rw [heq, integral_const_mul, integral_Ioi_cube_mul_exp_neg_half_sq]
  ring

private theorem integral_Ioi_pow_four_mul_exp_neg_half_sq :
    ∫ v in Ioi (0 : ℝ), v ^ 4 * Real.exp (-(v ^ 2 / 2)) = 3 * (√(2 * π) / 2) := by
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun v : ℝ => -v ^ 3 * Real.exp (-(v ^ 2 / 2)))
        ((x ^ 4 - 3 * x ^ 2) * Real.exp (-(x ^ 2 / 2))) x := by
    intro x _
    have h1 : HasDerivAt (fun v : ℝ => -(v ^ 2 / 2)) (-x) x := by
      have := ((hasDerivAt_pow 2 x).div_const 2).neg
      convert this using 1; ring
    have h2 : HasDerivAt (fun v : ℝ => -v ^ 3) (-(3 * x ^ 2)) x := by
      convert (hasDerivAt_pow 3 x).neg using 1
    convert h2.mul h1.exp using 1; ring
  have htend : Tendsto (fun v : ℝ => -v ^ 3 * Real.exp (-(v ^ 2 / 2))) atTop (𝓝 0) := by
    have hbound : ∀ᶠ v : ℝ in atTop,
        ‖-v ^ 3 * Real.exp (-(v ^ 2 / 2))‖ ≤ v ^ 3 * Real.exp (-(v / 2)) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with v hv
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity),
        abs_of_pos (Real.exp_pos _)]
      gcongr; nlinarith
    refine squeeze_zero_norm' hbound ?_
    have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3
    have hcomp : Tendsto (fun v : ℝ => (v / 2) ^ 3 * Real.exp (-(v / 2))) atTop (𝓝 0) :=
      h0.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    have h8 := hcomp.const_mul 8
    simpa [mul_zero] using h8.congr (fun v => by ring)
  have hint4 := integrableOn_Ioi_pow_mul_exp_neg_half_sq 4
  have hint2 := integrableOn_Ioi_pow_mul_exp_neg_half_sq 2
  have hint : IntegrableOn (fun v : ℝ => (v ^ 4 - 3 * v ^ 2) * Real.exp (-(v ^ 2 / 2)))
      (Ioi 0) := by
    have hsub := hint4.sub (hint2.const_mul 3)
    refine hsub.congr_fun (fun v _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  have hsplit : ∫ v in Ioi (0 : ℝ), (v ^ 4 - 3 * v ^ 2) * Real.exp (-(v ^ 2 / 2)) =
      (∫ v in Ioi (0 : ℝ), v ^ 4 * Real.exp (-(v ^ 2 / 2))) -
        3 * ∫ v in Ioi (0 : ℝ), v ^ 2 * Real.exp (-(v ^ 2 / 2)) := by
    rw [← integral_const_mul, ← integral_sub hint4 (hint2.const_mul 3)]
    congr 1; ext v; ring
  norm_num at hftc
  rw [hsplit, integral_Ioi_sq_mul_exp_neg_half_sq] at hftc
  linarith

theorem integral_Ioi_pow_four_mul_maxwellian :
    ∫ v in Ioi (0 : ℝ), v ^ 4 * maxwellian v = 3 / 2 := by
  have heq : (fun v : ℝ => v ^ 4 * maxwellian v) =
      fun v => (√(2 * π))⁻¹ * (v ^ 4 * Real.exp (-(v ^ 2 / 2))) := by
    ext v; simp only [maxwellian]; ring
  rw [heq, integral_const_mul, integral_Ioi_pow_four_mul_exp_neg_half_sq]
  have hpi : 0 < √(2 * π) := by positivity
  field_simp [hpi.ne']

/-! ### Kinetic Boundary Conditions and Half-Space Flux Multiplier -/

/-- Maxwell's general reflective-diffusive kinetic boundary conditions on a plane channel
of width `L` with accommodation coefficient `α` (eq. (5), main.tex lines 117–122). -/
def SatisfiesKineticBC (L α : ℝ) (φ₀ φL : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℂ) : Prop :=
  (∀ v : ℝ, 0 < v → f 0 v - ((1 - α : ℝ) : ℂ) * f 0 (-v) = (φ₀ v α : ℂ)) ∧
  (∀ v : ℝ, 0 < v → f L (-v) - ((1 - α : ℝ) : ℂ) * f L v = (φL v α : ℂ))

theorem satisfiesKineticBC_iff (L α : ℝ) (φ₀ φL : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℂ) :
    SatisfiesKineticBC L α φ₀ φL f ↔
      (∀ v : ℝ, 0 < v → f 0 v - ((1 - α : ℝ) : ℂ) * f 0 (-v) = (φ₀ v α : ℂ)) ∧
      (∀ v : ℝ, 0 < v → f L (-v) - ((1 - α : ℝ) : ℂ) * f L v = (φL v α : ℂ)) := by rfl

/-- The half-space flux Fourier multiplier `ŝ(k) = (1/√(2π)) ∫₀^∞ e^{-v²/2} v f̂_λ(v, k) dv`
(eq. (11), main.tex line 177). -/
noncomputable def halfSpaceFluxMultiplier (f_hat : ℝ → ℝ → ℂ) (k : ℝ) : ℂ :=
  ∫ v in Ioi (0 : ℝ), ((v * maxwellian v : ℝ) : ℂ) * f_hat v k

theorem halfSpaceFluxMultiplier_def (f_hat : ℝ → ℝ → ℂ) (k : ℝ) :
    halfSpaceFluxMultiplier f_hat k =
      ∫ v in Ioi (0 : ℝ), ((v * maxwellian v : ℝ) : ℂ) * f_hat v k := by rfl

/-- Conjugate symmetry `ŝ(-k) = ŝ(k)*` induced by the eigenvector symmetry
`f̂_λ(v, -k) = f̂_λ(v, k)*` (eqs. (12)–(13), main.tex lines 181–186). -/
theorem halfSpaceFluxMultiplier_neg {f_hat : ℝ → ℝ → ℂ} {k : ℝ}
    (hsym : ∀ v : ℝ, 0 < v → f_hat v (-k) = star (f_hat v k)) :
    halfSpaceFluxMultiplier f_hat (-k) = star (halfSpaceFluxMultiplier f_hat k) := by
  unfold halfSpaceFluxMultiplier
  change ∫ v in Ioi (0 : ℝ), ((v * maxwellian v : ℝ) : ℂ) * f_hat v (-k) =
      starRingEnd ℂ (∫ v in Ioi (0 : ℝ), ((v * maxwellian v : ℝ) : ℂ) * f_hat v k)
  rw [← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  rw [hsym v hv]
  change ((v * maxwellian v : ℝ) : ℂ) * starRingEnd ℂ (f_hat v k) =
      starRingEnd ℂ (((v * maxwellian v : ℝ) : ℂ) * f_hat v k)
  simp [map_mul, Complex.conj_ofReal]

/-- Half-space boundary flux moment `σ_{0,L}(α) = (1/√(2π)) ∫₀^∞ e^{-v²/2} v φ_{0,L}(v, α) dv`
(eq. (14), main.tex line 190). -/
noncomputable def boundaryFlux (φ : ℝ → ℝ → ℝ) (α : ℝ) : ℝ :=
  ∫ v in Ioi (0 : ℝ), v * maxwellian v * φ v α

theorem boundaryFlux_def (φ : ℝ → ℝ → ℝ) (α : ℝ) :
    boundaryFlux φ α = ∫ v in Ioi (0 : ℝ), v * maxwellian v * φ v α := by rfl

/-- Multiplying Maxwell's kinetic boundary conditions eq. (5) by `v f^{eq}(v)` and integrating
over `v > 0` yields the half-space flux balance equations against `boundaryFlux` eq. (14)
(main.tex lines 167–191). -/
theorem SatisfiesKineticBC.halfSpaceFlux_balance {L α : ℝ} {φ₀ φL : ℝ → ℝ → ℝ} {f : ℝ → ℝ → ℂ}
    (hbc : SatisfiesKineticBC L α φ₀ φL f)
    (hf0p : IntegrableOn (fun v : ℝ => ((v * maxwellian v : ℝ) : ℂ) * f 0 v) (Ioi 0))
    (hf0m : IntegrableOn (fun v : ℝ => ((v * maxwellian v : ℝ) : ℂ) * f 0 (-v)) (Ioi 0))
    (hfLp : IntegrableOn (fun v : ℝ => ((v * maxwellian v : ℝ) : ℂ) * f L v) (Ioi 0))
    (hfLm : IntegrableOn (fun v : ℝ => ((v * maxwellian v : ℝ) : ℂ) * f L (-v)) (Ioi 0)) :
    ((∫ v in Ioi (0 : ℝ), ((v * maxwellian v : ℝ) : ℂ) * f 0 v) -
        ((1 - α : ℝ) : ℂ) * (∫ v in Ioi (0 : ℝ), ((v * maxwellian v : ℝ) : ℂ) * f 0 (-v)) =
      (boundaryFlux φ₀ α : ℂ)) ∧
    ((∫ v in Ioi (0 : ℝ), ((v * maxwellian v : ℝ) : ℂ) * f L (-v)) -
        ((1 - α : ℝ) : ℂ) * (∫ v in Ioi (0 : ℝ), ((v * maxwellian v : ℝ) : ℂ) * f L v) =
      (boundaryFlux φL α : ℂ)) := by
  constructor
  · have hsub : IntegrableOn (fun v : ℝ =>
        ((v * maxwellian v : ℝ) : ℂ) * f 0 v -
          ((1 - α : ℝ) : ℂ) * (((v * maxwellian v : ℝ) : ℂ) * f 0 (-v))) (Ioi 0) :=
      hf0p.sub (hf0m.const_mul _)
    have hcongr : ∀ v ∈ Ioi (0 : ℝ),
        ((v * maxwellian v : ℝ) : ℂ) * f 0 v -
          ((1 - α : ℝ) : ℂ) * (((v * maxwellian v : ℝ) : ℂ) * f 0 (-v)) =
        ((v * maxwellian v * φ₀ v α : ℝ) : ℂ) := fun v hv => by
      have h := hbc.1 v hv
      calc ((v * maxwellian v : ℝ) : ℂ) * f 0 v -
              ((1 - α : ℝ) : ℂ) * (((v * maxwellian v : ℝ) : ℂ) * f 0 (-v))
          = ((v * maxwellian v : ℝ) : ℂ) * (f 0 v - ((1 - α : ℝ) : ℂ) * f 0 (-v)) := by ring
        _ = ((v * maxwellian v : ℝ) : ℂ) * (φ₀ v α : ℂ) := by rw [h]
        _ = ((v * maxwellian v * φ₀ v α : ℝ) : ℂ) := by push_cast; ring
    have hint_real : IntegrableOn (fun v : ℝ => v * maxwellian v * φ₀ v α) (Ioi 0) := by
      have hre : IntegrableOn (fun v : ℝ =>
          (((v * maxwellian v : ℝ) : ℂ) * f 0 v -
            ((1 - α : ℝ) : ℂ) * (((v * maxwellian v : ℝ) : ℂ) * f 0 (-v))).re) (Ioi 0) :=
        Complex.reCLM.integrable_comp hsub
      exact hre.congr_fun (fun v hv => by dsimp only; rw [hcongr v hv, Complex.ofReal_re])
        measurableSet_Ioi
    rw [← integral_const_mul, ← integral_sub hf0p (hf0m.const_mul _),
      setIntegral_congr_fun measurableSet_Ioi hcongr, boundaryFlux_def]
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint_real
  · have hsub : IntegrableOn (fun v : ℝ =>
        ((v * maxwellian v : ℝ) : ℂ) * f L (-v) -
          ((1 - α : ℝ) : ℂ) * (((v * maxwellian v : ℝ) : ℂ) * f L v)) (Ioi 0) :=
      hfLm.sub (hfLp.const_mul _)
    have hcongr : ∀ v ∈ Ioi (0 : ℝ),
        ((v * maxwellian v : ℝ) : ℂ) * f L (-v) -
          ((1 - α : ℝ) : ℂ) * (((v * maxwellian v : ℝ) : ℂ) * f L v) =
        ((v * maxwellian v * φL v α : ℝ) : ℂ) := fun v hv => by
      have h := hbc.2 v hv
      calc ((v * maxwellian v : ℝ) : ℂ) * f L (-v) -
              ((1 - α : ℝ) : ℂ) * (((v * maxwellian v : ℝ) : ℂ) * f L v)
          = ((v * maxwellian v : ℝ) : ℂ) * (f L (-v) - ((1 - α : ℝ) : ℂ) * f L v) := by ring
        _ = ((v * maxwellian v : ℝ) : ℂ) * (φL v α : ℂ) := by rw [h]
        _ = ((v * maxwellian v * φL v α : ℝ) : ℂ) := by push_cast; ring
    have hint_real : IntegrableOn (fun v : ℝ => v * maxwellian v * φL v α) (Ioi 0) := by
      have hre : IntegrableOn (fun v : ℝ =>
          (((v * maxwellian v : ℝ) : ℂ) * f L (-v) -
            ((1 - α : ℝ) : ℂ) * (((v * maxwellian v : ℝ) : ℂ) * f L v)).re) (Ioi 0) :=
        Complex.reCLM.integrable_comp hsub
      exact hre.congr_fun (fun v hv => by dsimp only; rw [hcongr v hv, Complex.ofReal_re])
        measurableSet_Ioi
    rw [← integral_const_mul, ← integral_sub hfLm (hfLp.const_mul _),
      setIntegral_congr_fun measurableSet_Ioi hcongr, boundaryFlux_def]
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint_real

/-! ### 2×2 Linear System for Mean Flow and Stress -/

/-- The 2×2 linear-system coefficient matrix `[[α, η(L)], [α, -η(-L)]]`
(eq. (15), main.tex lines 193–205). -/
def boundaryMatrix (α ηL ηNegL : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![α, ηL; α, -ηNegL]

theorem boundaryMatrix_def (α ηL ηNegL : ℝ) :
    boundaryMatrix α ηL ηNegL = !![α, ηL; α, -ηNegL] := by rfl

theorem boundaryMatrix_det (α ηL ηNegL : ℝ) :
    (boundaryMatrix α ηL ηNegL).det = -α * (ηNegL + ηL) := by
  simp [boundaryMatrix, Matrix.det_fin_two]
  ring

/-- Explicit mean-flow solution `ū = (σ₀ η(-L) + σ_L η(L)) / (α (η(-L) + η(L)))`
(eq. (17), main.tex line 217). -/
noncomputable def meanFlowSol (α ηL ηNegL σ₀ σL : ℝ) : ℝ :=
  (σ₀ * ηNegL + σL * ηL) / (α * (ηNegL + ηL))

theorem meanFlowSol_def (α ηL ηNegL σ₀ σL : ℝ) :
    meanFlowSol α ηL ηNegL σ₀ σL = (σ₀ * ηNegL + σL * ηL) / (α * (ηNegL + ηL)) := by rfl

/-- Explicit constant-stress solution `σ̄ = (σ₀ - σ_L) / (η(-L) + η(L))`
(eq. (17), main.tex line 217). -/
noncomputable def stressSol (ηL ηNegL σ₀ σL : ℝ) : ℝ :=
  (σ₀ - σL) / (ηNegL + ηL)

theorem stressSol_def (ηL ηNegL σ₀ σL : ℝ) :
    stressSol ηL ηNegL σ₀ σL = (σ₀ - σL) / (ηNegL + ηL) := by rfl

theorem boundaryMatrix_mulVec_iff {α ηL ηNegL σ₀ σL u_bar σ_bar : ℝ}
    (hα : α ≠ 0) (hη : ηNegL + ηL ≠ 0) :
    boundaryMatrix α ηL ηNegL *ᵥ ![u_bar, σ_bar] = ![σ₀, σL] ↔
      u_bar = meanFlowSol α ηL ηNegL σ₀ σL ∧ σ_bar = stressSol ηL ηNegL σ₀ σL := by
  have hmul : boundaryMatrix α ηL ηNegL *ᵥ ![u_bar, σ_bar] = ![σ₀, σL] ↔
      α * u_bar + ηL * σ_bar = σ₀ ∧ α * u_bar - ηNegL * σ_bar = σL := by
    constructor
    · intro h
      have h0 := congr_fun h 0
      have h1 := congr_fun h 1
      simp only [boundaryMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at h0 h1
      constructor <;> linarith
    · rintro ⟨h0, h1⟩
      ext i
      fin_cases i <;>
        simp [boundaryMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> linarith
  rw [hmul]
  unfold meanFlowSol stressSol
  constructor
  · rintro ⟨h0, h1⟩
    have hσ : σ_bar = (σ₀ - σL) / (ηNegL + ηL) := by
      rw [eq_div_iff hη]; linarith
    have hu : u_bar = (σ₀ * ηNegL + σL * ηL) / (α * (ηNegL + ηL)) := by
      rw [eq_div_iff (mul_ne_zero hα hη)]
      linear_combination ηNegL * h0 + ηL * h1
    exact ⟨hu, hσ⟩
  · rintro ⟨rfl, rfl⟩
    constructor
    · field_simp [hα, hη]; ring
    · field_simp [hα, hη]; ring

/-- For purely reflective boundaries (`α = 0`), the 2×2 boundary system is singular and any shift
of the mean flow `ū ↦ ū + c` preserves solutions (main.tex lines 212–214). -/
theorem boundaryMatrix_reflective_nonunique (ηL ηNegL σ₀ σL u_bar σ_bar c : ℝ)
    (hsol : boundaryMatrix 0 ηL ηNegL *ᵥ ![u_bar, σ_bar] = ![σ₀, σL]) :
    boundaryMatrix 0 ηL ηNegL *ᵥ ![u_bar + c, σ_bar] = ![σ₀, σL] := by
  ext i
  have hi := congr_fun hsol i
  fin_cases i <;>
    simp [boundaryMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hi ⊢ <;> linarith

/-! ### Plasma Dispersion Functions and Dimensionless Parameters -/

/-- The incomplete plasma dispersion function
`Z^+(ζ) = (1/√(2π)) ∫₀^∞ e^{-v²/2} / (v - ζ) dv` (eq. (20), main.tex line 232). -/
noncomputable def incompletePlasmaDispersion (ζ : ℂ) : ℂ :=
  ∫ v in Ioi (0 : ℝ), (maxwellian v : ℂ) / ((v : ℂ) - ζ)

theorem incompletePlasmaDispersion_def (ζ : ℂ) :
    incompletePlasmaDispersion ζ =
      ∫ v in Ioi (0 : ℝ), (maxwellian v : ℂ) / ((v : ℂ) - ζ) := by rfl

/-- The plasma dispersion function `Z(ζ) = Z^+(ζ) - Z^+(-ζ)` (main.tex line 230). -/
noncomputable def plasmaDispersion (ζ : ℂ) : ℂ :=
  incompletePlasmaDispersion ζ - incompletePlasmaDispersion (-ζ)

theorem plasmaDispersion_def (ζ : ℂ) :
    plasmaDispersion ζ = incompletePlasmaDispersion ζ - incompletePlasmaDispersion (-ζ) := by rfl

/-- Critical wave number of the BGK shear mode `k_crit = √(π/2) / τ`
(eq. (21), main.tex line 236). -/
noncomputable def bgkCriticalWaveNumber (τ : ℝ) : ℝ :=
  √(π / 2) / τ

theorem bgkCriticalWaveNumber_def (τ : ℝ) :
    bgkCriticalWaveNumber τ = √(π / 2) / τ := by rfl

theorem bgkCriticalWaveNumber_pos {τ : ℝ} (hτ : 0 < τ) : 0 < bgkCriticalWaveNumber τ := by
  unfold bgkCriticalWaveNumber; positivity

/-- Knudsen number `Kn = τ / L` in units with `v_T = 1` (eq. (22), main.tex line 240). -/
noncomputable def knudsenNumber (τ L : ℝ) : ℝ := τ / L

theorem knudsenNumber_def (τ L : ℝ) : knudsenNumber τ L = τ / L := by rfl

/-! ### Wall Boundary Data for Planar Couette Flow and Thermal Creep -/

/-- Left-wall boundary datum `φ₀(v, α) = α` for planar Couette flow
(eq. (24), main.tex line 259). -/
def couettePhi0 (_v α : ℝ) : ℝ := α

theorem couettePhi0_def (v α : ℝ) : couettePhi0 v α = α := by rfl

/-- Right-wall boundary datum `φ_L(v, α) = -α` for planar Couette flow
(eq. (24), main.tex line 259). -/
def couettePhiL (_v α : ℝ) : ℝ := -α

theorem couettePhiL_def (v α : ℝ) : couettePhiL v α = -α := by rfl

/-- Wall boundary datum `φ₀(v, α) = φ_L(v, α) = (α/2)(v² - 1/2)` for thermal creep flow
(eq. (28), main.tex line 287). -/
noncomputable def thermalCreepPhi (v α : ℝ) : ℝ :=
  (α / 2) * (v ^ 2 - 1 / 2)

theorem thermalCreepPhi_def (v α : ℝ) :
    thermalCreepPhi v α = (α / 2) * (v ^ 2 - 1 / 2) := by rfl

/-- Normalized flow rate `Q_T(L) = -(2τ / L²) ∫₀^L u(x) dx` for thermal creep flow
(eq. (29), main.tex line 291). -/
noncomputable def thermalCreepFlowRate (τ L : ℝ) (u : ℝ → ℝ) : ℝ :=
  -(2 * τ / L ^ 2) * ∫ x in (0 : ℝ)..L, u x

theorem thermalCreepFlowRate_def (τ L : ℝ) (u : ℝ → ℝ) :
    thermalCreepFlowRate τ L u = -(2 * τ / L ^ 2) * ∫ x in (0 : ℝ)..L, u x := by rfl

end Papers.arxiv_2411_05428
