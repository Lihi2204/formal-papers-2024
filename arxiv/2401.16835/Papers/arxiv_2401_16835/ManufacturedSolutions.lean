module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agissilaos Athanassoulis, Theodoros
   Katsaounis, Irene Kyza, "Efficient numerical approximations for a non-conservative Nonlinear
   Schrodinger equation appearing in wind-forced ocean waves", arXiv:2401.16835,
   https://arxiv.org/abs/2401.16835. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Manufactured Exact Solutions and Bright Solitons for the Non-Conservative NLS

This module formalizes the exponential gauge transformation and manufactured exact bright soliton
solutions for the non-conservative nonlinear Schrödinger equation (NCNLS)
$$
  \mathrm{i} u_t + p_0 \Delta u + q(t) |u|^2 u + \mathrm{i} r(t) u = 0,
$$
developed in Section 5.3 of Athanassoulis, Katsaounis, and Kyza (`arXiv:2401.16835`).

## Main Results

- `ncnlsGaugeWave`, `ncnlsGaugeWaveNd`, and `ncnlsGaugeNonlinearity`: the exponential gauge
  rescaling $u(x,t) = w(x,t) \exp\bigl(-\int_0^t r(s)\,ds\bigr)$ and transformed nonlinearity
  coefficient $q(t) = \theta_0 \exp\bigl(2 \int_0^t r(s)\,ds\bigr)$.
- `ncnlsGaugeTransform_solves_1d` and `ncnlsGaugeTransform_solves_nd`: verification that if $w$
  solves the classical constant-coefficient cubic NLS $\mathrm{i} w_t + p_0 \Delta w + \theta_0
  |w|^2 w = 0$ in $1$ or $d$ spatial dimensions and $r$ is continuous, then the gauge-transformed
  wavefunction $u$ solves the NCNLS with $q(t) = \theta_0 \exp\bigl(2\int_0^t r(s)\,ds\bigr)$.
- `realSech` and `classicalNLSSoliton1D`: the hyperbolic secant profile and classical 1D focusing
  cubic NLS bright soliton
  $w(x,t) = \mathrm{i}\exp\bigl(\mathrm{i}(2\omega x + (1 - 4\omega^2)t)\bigr)
  \mathrm{sech}(x - 4\omega t)$, together with `classicalNLSSoliton1D_norm_sq` and
  `classicalNLSSoliton1D_solves_nls`.
- `ncnlsSoliton1D`, `ncnlsSoliton1D_solves_ncnls`, and `ncnlsSoliton1D_norm_sq_scaling`: the
  manufactured exact 1D bright soliton solution of the NCNLS and its exponential mass-density
  scaling law.

## Formalization Notes

In `arXiv:2401.16835` (`main.tex`, display equation `\eqref{exact}`), the printed formula for the
manufactured NCNLS soliton writes $\exp\bigl(\int_0^t r(s)\,ds\bigr)$ with a positive exponent
instead of $\exp\bigl(-\int_0^t r(s)\,ds\bigr)$ as specified in the gauge transformation two lines
earlier. With the negative sign from the gauge transformation, $|u(x,t)|^2 = |w(x,t)|^2
\exp\bigl(-2\int_0^t r(s)\,ds\bigr)$ cancels the exponential growth factor in
$q(t) = 2\exp\bigl(2\int_0^t r(s)\,ds\bigr)$, the time derivative cancels
$\mathrm{i} r(t) u$, and the $L^2$ mass scales by $\exp\bigl(-2\int_0^t r(s)\,ds\bigr)$ in
accordance with the continuous mass balance law.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2401_16835

open scoped InnerProductSpace Laplacian Topology

/-! ### Exponential Gauge Transformation -/

/-- Exponential gauge transformation in one spatial dimension mapping a classical NLS wavefunction
`w` to a non-conservative NLS wavefunction `u(x, t) = w(x, t) * exp(-∫ s in 0..t, r s)`. -/
@[expose] noncomputable def ncnlsGaugeWave (r : ℝ → ℝ) (w : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  w x t * Complex.exp ((-∫ s in (0 : ℝ)..t, r s : ℝ) : ℂ)

theorem ncnlsGaugeWave_def (r : ℝ → ℝ) (w : ℝ → ℝ → ℂ) :
    ncnlsGaugeWave r w = fun x t ↦ w x t * Complex.exp ((-∫ s in (0 : ℝ)..t, r s : ℝ) : ℂ) :=
  rfl

@[simp]
theorem ncnlsGaugeWave_apply (r : ℝ → ℝ) (w : ℝ → ℝ → ℂ) (x t : ℝ) :
    ncnlsGaugeWave r w x t = w x t * Complex.exp ((-∫ s in (0 : ℝ)..t, r s : ℝ) : ℂ) :=
  rfl

/-- Exponential gauge transformation in `d` spatial dimensions on `EuclideanSpace ℝ (Fin d)`
mapping `w` to `u(x, t) = w(x, t) * exp(-∫ s in 0..t, r s)`. -/
@[expose] noncomputable def ncnlsGaugeWaveNd {d : ℕ} (r : ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℂ :=
  w x t * Complex.exp ((-∫ s in (0 : ℝ)..t, r s : ℝ) : ℂ)

theorem ncnlsGaugeWaveNd_def {d : ℕ} (r : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) :
    ncnlsGaugeWaveNd r w =
      fun x t ↦ w x t * Complex.exp ((-∫ s in (0 : ℝ)..t, r s : ℝ) : ℂ) :=
  rfl

@[simp]
theorem ncnlsGaugeWaveNd_apply {d : ℕ} (r : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ncnlsGaugeWaveNd r w x t = w x t * Complex.exp ((-∫ s in (0 : ℝ)..t, r s : ℝ) : ℂ) :=
  rfl

/-- Time-dependent nonlinearity coefficient `q(t) = θ₀ * exp(2 * ∫ s in 0..t, r s)` induced by the
exponential gauge transformation. -/
@[expose] noncomputable def ncnlsGaugeNonlinearity (θ₀ : ℝ) (r : ℝ → ℝ) (t : ℝ) : ℝ :=
  θ₀ * Real.exp (2 * ∫ s in (0 : ℝ)..t, r s)

theorem ncnlsGaugeNonlinearity_def (θ₀ : ℝ) (r : ℝ → ℝ) :
    ncnlsGaugeNonlinearity θ₀ r = fun t ↦ θ₀ * Real.exp (2 * ∫ s in (0 : ℝ)..t, r s) :=
  rfl

@[simp]
theorem ncnlsGaugeNonlinearity_apply (θ₀ : ℝ) (r : ℝ → ℝ) (t : ℝ) :
    ncnlsGaugeNonlinearity θ₀ r t = θ₀ * Real.exp (2 * ∫ s in (0 : ℝ)..t, r s) :=
  rfl

private theorem hasDerivAt_gaugeFactor {r : ℝ → ℝ} (hr : Continuous r) (t : ℝ) :
    HasDerivAt (fun s ↦ Complex.exp ((-∫ τ in (0 : ℝ)..s, r τ : ℝ) : ℂ))
      (-(r t : ℂ) * Complex.exp ((-∫ τ in (0 : ℝ)..t, r τ : ℝ) : ℂ)) t := by
  have hint : IntervalIntegrable r MeasureTheory.volume 0 t := hr.intervalIntegrable 0 t
  have hmeas : StronglyMeasurableAtFilter r (𝓝 t) MeasureTheory.volume :=
    hr.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 t)
  have hftc : HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, r τ) (r t) t :=
    intervalIntegral.integral_hasDerivAt_right hint hmeas hr.continuousAt
  have hneg : HasDerivAt (fun s ↦ -∫ τ in (0 : ℝ)..s, r τ) (-r t) t := hftc.neg
  have hofReal :
      HasDerivAt (fun s ↦ ((-∫ τ in (0 : ℝ)..s, r τ : ℝ) : ℂ)) ((-r t : ℝ) : ℂ) t :=
    hneg.ofReal_comp
  have hexp := (Complex.hasDerivAt_exp ((-∫ τ in (0 : ℝ)..t, r τ : ℝ) : ℂ)).comp t hofReal
  exact hexp.congr_deriv (by push_cast; ring)

private theorem gaugeFactor_norm_sq (r : ℝ → ℝ) (t : ℝ) :
    ‖Complex.exp ((-∫ τ in (0 : ℝ)..t, r τ : ℝ) : ℂ)‖ ^ 2 =
      Real.exp (-2 * ∫ τ in (0 : ℝ)..t, r τ) := by
  rw [Complex.norm_exp, Complex.ofReal_re, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem gaugeNonlinearity_mul_norm_sq (θ₀ : ℝ) (r : ℝ → ℝ) (z : ℂ) (t : ℝ) :
    ncnlsGaugeNonlinearity θ₀ r t *
        ‖z * Complex.exp ((-∫ τ in (0 : ℝ)..t, r τ : ℝ) : ℂ)‖ ^ 2 =
      θ₀ * ‖z‖ ^ 2 := by
  rw [ncnlsGaugeNonlinearity_apply, norm_mul, mul_pow, gaugeFactor_norm_sq]
  have hexp :
      Real.exp (2 * ∫ τ in (0 : ℝ)..t, r τ) * Real.exp (-2 * ∫ τ in (0 : ℝ)..t, r τ) = 1 := by
    rw [← Real.exp_add]
    have hzero : (2 * ∫ τ in (0 : ℝ)..t, r τ) + (-2 * ∫ τ in (0 : ℝ)..t, r τ) = 0 := by ring
    rw [hzero, Real.exp_zero]
  calc
    θ₀ * Real.exp (2 * ∫ τ in (0 : ℝ)..t, r τ) *
        (‖z‖ ^ 2 * Real.exp (-2 * ∫ τ in (0 : ℝ)..t, r τ))
      = θ₀ * ‖z‖ ^ 2 *
          (Real.exp (2 * ∫ τ in (0 : ℝ)..t, r τ) * Real.exp (-2 * ∫ τ in (0 : ℝ)..t, r τ)) := by
          ring
    _ = θ₀ * ‖z‖ ^ 2 * 1 := by rw [hexp]
    _ = θ₀ * ‖z‖ ^ 2 := mul_one _

private theorem ncnlsGaugeTransform_solves_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℝ → ℝ} (hr : Continuous r) {w : E → ℝ → ℂ} {p₀ θ₀ : ℝ} {x : E} {t : ℝ} {w_t : ℂ}
    (hw_t : HasDerivAt (fun s ↦ w x s) w_t t)
    (hw_xx : ContDiffAt ℝ 2 (fun y ↦ w y t) x)
    (hpde : Complex.I * w_t + (p₀ : ℂ) * Δ (fun y ↦ w y t) x +
      (θ₀ : ℂ) * ((‖w x t‖ ^ 2 : ℝ) : ℂ) * w x t = 0) :
    ∃ u_t : ℂ,
      HasDerivAt (fun s ↦ w x s * Complex.exp ((-∫ τ in (0 : ℝ)..s, r τ : ℝ) : ℂ)) u_t t ∧
      Complex.I * u_t +
        (p₀ : ℂ) *
          Δ (fun y ↦ w y t * Complex.exp ((-∫ τ in (0 : ℝ)..t, r τ : ℝ) : ℂ)) x +
        (ncnlsGaugeNonlinearity θ₀ r t : ℂ) *
          ((‖w x t * Complex.exp ((-∫ τ in (0 : ℝ)..t, r τ : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ) *
          (w x t * Complex.exp ((-∫ τ in (0 : ℝ)..t, r τ : ℝ) : ℂ)) +
        Complex.I * (r t : ℂ) *
          (w x t * Complex.exp ((-∫ τ in (0 : ℝ)..t, r τ : ℝ) : ℂ)) = 0 := by
  set E₀ : ℂ := Complex.exp ((-∫ τ in (0 : ℝ)..t, r τ : ℝ) : ℂ)
  refine ⟨w_t * E₀ + w x t * (-(r t : ℂ) * E₀), hw_t.mul (hasDerivAt_gaugeFactor hr t), ?_⟩
  have hlap :
      Δ (fun y ↦ w y t * E₀) x = Δ (fun y ↦ w y t) x * E₀ := by
    have hsmul : (fun y ↦ w y t * E₀) = E₀ • (fun y ↦ w y t) := by
      ext y
      simp [smul_eq_mul, mul_comm]
    rw [hsmul, InnerProductSpace.laplacian_smul E₀ hw_xx, smul_eq_mul, mul_comm]
  have hnonlin :
      ((ncnlsGaugeNonlinearity θ₀ r t *
          ‖w x t * E₀‖ ^ 2 : ℝ) : ℂ) =
        ((θ₀ * ‖w x t‖ ^ 2 : ℝ) : ℂ) := by
    rw [gaugeNonlinearity_mul_norm_sq]
  rw [hlap]
  have hnonlin' :
      (ncnlsGaugeNonlinearity θ₀ r t : ℂ) * ((‖w x t * E₀‖ ^ 2 : ℝ) : ℂ) =
        (θ₀ : ℂ) * ((‖w x t‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast hnonlin
  rw [hnonlin']
  calc
    Complex.I * (w_t * E₀ + w x t * (-(r t : ℂ) * E₀)) +
        (p₀ : ℂ) * (Δ (fun y ↦ w y t) x * E₀) +
        (θ₀ : ℂ) * ((‖w x t‖ ^ 2 : ℝ) : ℂ) * (w x t * E₀) +
        Complex.I * (r t : ℂ) * (w x t * E₀)
      = (Complex.I * w_t + (p₀ : ℂ) * Δ (fun y ↦ w y t) x +
          (θ₀ : ℂ) * ((‖w x t‖ ^ 2 : ℝ) : ℂ) * w x t) * E₀ := by ring
    _ = 0 * E₀ := by rw [hpde]
    _ = 0 := zero_mul E₀

/-- Exponential gauge invariance in one spatial dimension: if `r` is continuous and `w` solves
the classical constant-coefficient cubic NLS `i w_t + p₀ Δ w + θ₀ |w|^2 w = 0`, then
`u = ncnlsGaugeWave r w` solves the non-conservative NLS
`i u_t + p₀ Δ u + q(t) |u|^2 u + i r(t) u = 0` with
`q(t) = ncnlsGaugeNonlinearity θ₀ r t`. -/
theorem ncnlsGaugeTransform_solves_1d {r : ℝ → ℝ} (hr : Continuous r)
    {w : ℝ → ℝ → ℂ} {p₀ θ₀ x t : ℝ} {w_t : ℂ}
    (hw_t : HasDerivAt (fun s ↦ w x s) w_t t)
    (hw_xx : ContDiffAt ℝ 2 (fun y ↦ w y t) x)
    (hpde : Complex.I * w_t + (p₀ : ℂ) * Δ (fun y ↦ w y t) x +
      (θ₀ : ℂ) * ((‖w x t‖ ^ 2 : ℝ) : ℂ) * w x t = 0) :
    ∃ u_t : ℂ,
      HasDerivAt (fun s ↦ ncnlsGaugeWave r w x s) u_t t ∧
      Complex.I * u_t + (p₀ : ℂ) * Δ (fun y ↦ ncnlsGaugeWave r w y t) x +
        (ncnlsGaugeNonlinearity θ₀ r t : ℂ) *
          ((‖ncnlsGaugeWave r w x t‖ ^ 2 : ℝ) : ℂ) * ncnlsGaugeWave r w x t +
        Complex.I * (r t : ℂ) * ncnlsGaugeWave r w x t = 0 :=
  ncnlsGaugeTransform_solves_inner hr hw_t hw_xx hpde

/-- Exponential gauge invariance in `d` spatial dimensions on `EuclideanSpace ℝ (Fin d)`: if `r`
is continuous and `w` solves the classical constant-coefficient cubic NLS
`i w_t + p₀ Δ w + θ₀ |w|^2 w = 0`, then `u = ncnlsGaugeWaveNd r w` solves the non-conservative
NLS `i u_t + p₀ Δ u + q(t) |u|^2 u + i r(t) u = 0` with
`q(t) = ncnlsGaugeNonlinearity θ₀ r t`. -/
theorem ncnlsGaugeTransform_solves_nd {d : ℕ} {r : ℝ → ℝ} (hr : Continuous r)
    {w : EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    {p₀ θ₀ : ℝ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ} {w_t : ℂ}
    (hw_t : HasDerivAt (fun s ↦ w x s) w_t t)
    (hw_xx : ContDiffAt ℝ 2 (fun y ↦ w y t) x)
    (hpde : Complex.I * w_t + (p₀ : ℂ) * Δ (fun y ↦ w y t) x +
      (θ₀ : ℂ) * ((‖w x t‖ ^ 2 : ℝ) : ℂ) * w x t = 0) :
    ∃ u_t : ℂ,
      HasDerivAt (fun s ↦ ncnlsGaugeWaveNd r w x s) u_t t ∧
      Complex.I * u_t + (p₀ : ℂ) * Δ (fun y ↦ ncnlsGaugeWaveNd r w y t) x +
        (ncnlsGaugeNonlinearity θ₀ r t : ℂ) *
          ((‖ncnlsGaugeWaveNd r w x t‖ ^ 2 : ℝ) : ℂ) * ncnlsGaugeWaveNd r w x t +
        Complex.I * (r t : ℂ) * ncnlsGaugeWaveNd r w x t = 0 :=
  ncnlsGaugeTransform_solves_inner hr hw_t hw_xx hpde

/-! ### Exact 1D Bright Soliton Solution of the Classical Cubic NLS -/

/-- The real hyperbolic secant function `realSech ξ = (Real.cosh ξ)⁻¹`. -/
@[expose] noncomputable def realSech (ξ : ℝ) : ℝ :=
  (Real.cosh ξ)⁻¹

theorem realSech_def : realSech = fun ξ ↦ (Real.cosh ξ)⁻¹ :=
  rfl

@[simp]
theorem realSech_apply (ξ : ℝ) : realSech ξ = (Real.cosh ξ)⁻¹ :=
  rfl

theorem realSech_pos (ξ : ℝ) : 0 < realSech ξ :=
  inv_pos.mpr (Real.cosh_pos ξ)

theorem realSech_ne_zero (ξ : ℝ) : realSech ξ ≠ 0 :=
  (realSech_pos ξ).ne'

theorem realSech_zero : realSech 0 = 1 := by
  simp [realSech]

theorem realSech_neg (ξ : ℝ) : realSech (-ξ) = realSech ξ := by
  simp [realSech]

theorem hasDerivAt_realSech (ξ : ℝ) :
    HasDerivAt realSech (-realSech ξ * Real.tanh ξ) ξ :=
  (Real.hasDerivAt_inv_cosh ξ).congr_deriv (by simp only [realSech_apply]; ring)

theorem realSech_second_deriv (ξ : ℝ) :
    HasDerivAt (fun y ↦ -realSech y * Real.tanh y) (realSech ξ - 2 * realSech ξ ^ 3) ξ := by
  have h1 : HasDerivAt (fun y ↦ -realSech y) (-(-realSech ξ * Real.tanh ξ)) ξ :=
    (hasDerivAt_realSech ξ).neg
  have h2 : HasDerivAt Real.tanh (1 / Real.cosh ξ ^ 2) ξ := Real.hasDerivAt_tanh ξ
  have hsq : Real.tanh ξ ^ 2 = 1 - realSech ξ ^ 2 := by
    have h := Real.one_sub_tanh_sq ξ
    rw [one_div] at h
    simp only [realSech_apply, inv_pow]
    linarith
  refine (h1.mul h2).congr_deriv ?_
  calc
    -(-realSech ξ * Real.tanh ξ) * Real.tanh ξ + -realSech ξ * (1 / Real.cosh ξ ^ 2)
      = realSech ξ * Real.tanh ξ ^ 2 - realSech ξ ^ 3 := by
          simp only [realSech_apply, one_div, inv_pow]
          ring
    _ = realSech ξ * (1 - realSech ξ ^ 2) - realSech ξ ^ 3 := by rw [hsq]
    _ = realSech ξ - 2 * realSech ξ ^ 3 := by ring

/-- Exact traveling bright soliton solution
`w(x, t) = i exp(i (2 ω x + (1 - 4 ω^2) t)) sech(x - 4 ω t)` of the 1D focusing cubic NLS
`i w_t + w_xx + 2 |w|^2 w = 0`. -/
@[expose] noncomputable def classicalNLSSoliton1D (ω x t : ℝ) : ℂ :=
  Complex.I * Complex.exp (Complex.I * ((2 * ω * x + (1 - 4 * ω ^ 2) * t : ℝ) : ℂ)) *
    (realSech (x - 4 * ω * t) : ℂ)

theorem classicalNLSSoliton1D_def (ω : ℝ) :
    classicalNLSSoliton1D ω = fun x t ↦
      Complex.I * Complex.exp (Complex.I * ((2 * ω * x + (1 - 4 * ω ^ 2) * t : ℝ) : ℂ)) *
        (realSech (x - 4 * ω * t) : ℂ) :=
  rfl

@[simp]
theorem classicalNLSSoliton1D_apply (ω x t : ℝ) :
    classicalNLSSoliton1D ω x t =
      Complex.I * Complex.exp (Complex.I * ((2 * ω * x + (1 - 4 * ω ^ 2) * t : ℝ) : ℂ)) *
        (realSech (x - 4 * ω * t) : ℂ) :=
  rfl

/-- Pointwise squared modulus `‖classicalNLSSoliton1D ω x t‖ ^ 2 = realSech (x - 4 * ω * t) ^ 2`. -/
theorem classicalNLSSoliton1D_norm_sq (ω x t : ℝ) :
    ‖classicalNLSSoliton1D ω x t‖ ^ 2 = realSech (x - 4 * ω * t) ^ 2 := by
  rw [classicalNLSSoliton1D_apply, norm_mul, norm_mul, Complex.norm_I, one_mul]
  have hexp_norm :
      ‖Complex.exp (Complex.I * ((2 * ω * x + (1 - 4 * ω ^ 2) * t : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm Complex.I]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hexp_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg (realSech_pos _).le]

private noncomputable def solitonCarrier (ω x t : ℝ) : ℂ :=
  Complex.I * Complex.exp (Complex.I * ((2 * ω * x + (1 - 4 * ω ^ 2) * t : ℝ) : ℂ))

private theorem hasDerivAt_solitonCarrier_time (ω x t : ℝ) :
    HasDerivAt (fun s ↦ solitonCarrier ω x s)
      (Complex.I * ((1 - 4 * ω ^ 2 : ℝ) : ℂ) * solitonCarrier ω x t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * ω * x + (1 - 4 * ω ^ 2) * s) (1 - 4 * ω ^ 2) t := by
    simpa using ((hasDerivAt_id t).const_mul (1 - 4 * ω ^ 2)).const_add (2 * ω * x)
  have harg :
      HasDerivAt (fun s : ℝ ↦ Complex.I * ((2 * ω * x + (1 - 4 * ω ^ 2) * s : ℝ) : ℂ))
        (Complex.I * ((1 - 4 * ω ^ 2 : ℝ) : ℂ)) t :=
    hlin.ofReal_comp.const_mul Complex.I
  exact ((Complex.hasDerivAt_exp _).comp t harg).const_mul Complex.I |>.congr_deriv
    (by simp only [solitonCarrier]; ring)

private theorem hasDerivAt_solitonCarrier_space (ω x t : ℝ) :
    HasDerivAt (fun y ↦ solitonCarrier ω y t)
      (Complex.I * ((2 * ω : ℝ) : ℂ) * solitonCarrier ω x t) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ 2 * ω * y + (1 - 4 * ω ^ 2) * t) (2 * ω) x := by
    simpa using ((hasDerivAt_id x).const_mul (2 * ω)).add_const ((1 - 4 * ω ^ 2) * t)
  have harg :
      HasDerivAt (fun y : ℝ ↦ Complex.I * ((2 * ω * y + (1 - 4 * ω ^ 2) * t : ℝ) : ℂ))
        (Complex.I * ((2 * ω : ℝ) : ℂ)) x :=
    hlin.ofReal_comp.const_mul Complex.I
  exact ((Complex.hasDerivAt_exp _).comp x harg).const_mul Complex.I |>.congr_deriv
    (by simp only [solitonCarrier]; ring)

private theorem hasDerivAt_solitonEnvelope_time (ω x t : ℝ) :
    HasDerivAt (fun s ↦ (realSech (x - 4 * ω * s) : ℂ))
      ((4 * ω * realSech (x - 4 * ω * t) * Real.tanh (x - 4 * ω * t) : ℝ) : ℂ) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ x - 4 * ω * s) (-(4 * ω)) t := by
    simpa using ((hasDerivAt_id t).const_mul (4 * ω)).const_sub x
  refine ((hasDerivAt_realSech (x - 4 * ω * t)).comp t hlin).ofReal_comp.congr_deriv ?_
  congr 1; ring

private theorem hasDerivAt_solitonEnvelope_space (ω x t : ℝ) :
    HasDerivAt (fun y ↦ (realSech (y - 4 * ω * t) : ℂ))
      ((-realSech (x - 4 * ω * t) * Real.tanh (x - 4 * ω * t) : ℝ) : ℂ) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ y - 4 * ω * t) 1 x := by
    simpa using (hasDerivAt_id x).sub_const (4 * ω * t)
  refine ((hasDerivAt_realSech (x - 4 * ω * t)).comp x hlin).ofReal_comp.congr_deriv ?_
  congr 1; ring

private theorem hasDerivAt_solitonEnvelopeDeriv_space (ω x t : ℝ) :
    HasDerivAt (fun y ↦ ((-realSech (y - 4 * ω * t) * Real.tanh (y - 4 * ω * t) : ℝ) : ℂ))
      ((realSech (x - 4 * ω * t) - 2 * realSech (x - 4 * ω * t) ^ 3 : ℝ) : ℂ) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ y - 4 * ω * t) 1 x := by
    simpa using (hasDerivAt_id x).sub_const (4 * ω * t)
  refine ((realSech_second_deriv (x - 4 * ω * t)).comp x hlin).ofReal_comp.congr_deriv ?_
  congr 1; ring

private noncomputable def classicalNLSSoliton1D_spaceDeriv (ω x t : ℝ) : ℂ :=
  solitonCarrier ω x t *
    (Complex.I * ((2 * ω : ℝ) : ℂ) * (realSech (x - 4 * ω * t) : ℂ) +
      ((-realSech (x - 4 * ω * t) * Real.tanh (x - 4 * ω * t) : ℝ) : ℂ))

private theorem hasDerivAt_classicalNLSSoliton1D_space (ω x t : ℝ) :
    HasDerivAt (fun y ↦ classicalNLSSoliton1D ω y t)
      (classicalNLSSoliton1D_spaceDeriv ω x t) x := by
  exact ((hasDerivAt_solitonCarrier_space ω x t).mul
    (hasDerivAt_solitonEnvelope_space ω x t)).congr_deriv
    (by simp only [classicalNLSSoliton1D_spaceDeriv]; ring)

private theorem hasDerivAt_classicalNLSSoliton1D_space_second (ω x t : ℝ) :
    HasDerivAt (fun y ↦ classicalNLSSoliton1D_spaceDeriv ω y t)
      (solitonCarrier ω x t *
        (((1 - 4 * ω ^ 2 : ℝ) : ℂ) * (realSech (x - 4 * ω * t) : ℂ) -
          (4 : ℂ) * Complex.I * (ω : ℂ) *
            ((realSech (x - 4 * ω * t) * Real.tanh (x - 4 * ω * t) : ℝ) : ℂ) -
          (2 : ℂ) * ((realSech (x - 4 * ω * t) ^ 3 : ℝ) : ℂ))) x := by
  set a : ℂ := Complex.I * ((2 * ω : ℝ) : ℂ)
  have hf :
      HasDerivAt
        (fun y ↦ a * (realSech (y - 4 * ω * t) : ℂ) +
          ((-realSech (y - 4 * ω * t) * Real.tanh (y - 4 * ω * t) : ℝ) : ℂ))
        (a * ((-realSech (x - 4 * ω * t) * Real.tanh (x - 4 * ω * t) : ℝ) : ℂ) +
          ((realSech (x - 4 * ω * t) - 2 * realSech (x - 4 * ω * t) ^ 3 : ℝ) : ℂ)) x :=
    ((hasDerivAt_solitonEnvelope_space ω x t).const_mul a).add
      (hasDerivAt_solitonEnvelopeDeriv_space ω x t)
  refine ((hasDerivAt_solitonCarrier_space ω x t).mul hf).congr_deriv ?_
  simp only [a]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The bright soliton `classicalNLSSoliton1D ω` is an exact classical solution of the 1D focusing
cubic NLS `i w_t + w_xx + 2 |w|^2 w = 0` for all `ω x t : ℝ`. -/
theorem classicalNLSSoliton1D_solves_nls (ω x t : ℝ) :
    ∃ w_t w_xx : ℂ,
      HasDerivAt (fun s ↦ classicalNLSSoliton1D ω x s) w_t t ∧
      HasDerivAt (fun y ↦ deriv (fun z ↦ classicalNLSSoliton1D ω z t) y) w_xx x ∧
      Complex.I * w_t + w_xx +
        (2 : ℂ) * ((‖classicalNLSSoliton1D ω x t‖ ^ 2 : ℝ) : ℂ) *
          classicalNLSSoliton1D ω x t = 0 := by
  have hderiv_eq :
      (fun y ↦ deriv (fun z ↦ classicalNLSSoliton1D ω z t) y) =
        fun y ↦ classicalNLSSoliton1D_spaceDeriv ω y t := by
    ext y
    exact (hasDerivAt_classicalNLSSoliton1D_space ω y t).deriv
  refine ⟨_, _, (hasDerivAt_solitonCarrier_time ω x t).mul
      (hasDerivAt_solitonEnvelope_time ω x t),
    hderiv_eq ▸ hasDerivAt_classicalNLSSoliton1D_space_second ω x t, ?_⟩
  · rw [classicalNLSSoliton1D_norm_sq, classicalNLSSoliton1D_apply]
    change
      Complex.I *
          (Complex.I * ((1 - 4 * ω ^ 2 : ℝ) : ℂ) * solitonCarrier ω x t *
              (realSech (x - 4 * ω * t) : ℂ) +
            solitonCarrier ω x t *
              ((4 * ω * realSech (x - 4 * ω * t) * Real.tanh (x - 4 * ω * t) : ℝ) : ℂ)) +
        solitonCarrier ω x t *
          (((1 - 4 * ω ^ 2 : ℝ) : ℂ) * (realSech (x - 4 * ω * t) : ℂ) -
            (4 : ℂ) * Complex.I * (ω : ℂ) *
              ((realSech (x - 4 * ω * t) * Real.tanh (x - 4 * ω * t) : ℝ) : ℂ) -
            (2 : ℂ) * ((realSech (x - 4 * ω * t) ^ 3 : ℝ) : ℂ)) +
        (2 : ℂ) * ((realSech (x - 4 * ω * t) ^ 2 : ℝ) : ℂ) *
          (solitonCarrier ω x t * (realSech (x - 4 * ω * t) : ℂ)) = 0
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring

/-! ### Exact 1D Bright Soliton Solution of the Non-Conservative NLS -/

/-- Exact manufactured bright soliton solution
`u(x, t) = classicalNLSSoliton1D ω x t * exp(-∫ s in 0..t, r s)` of the 1D non-conservative
cubic NLS `i u_t + u_xx + q(t) |u|^2 u + i r(t) u = 0` with
`q(t) = 2 exp(2 ∫ s in 0..t, r s)`. -/
@[expose] noncomputable def ncnlsSoliton1D (ω : ℝ) (r : ℝ → ℝ) (x t : ℝ) : ℂ :=
  classicalNLSSoliton1D ω x t * Complex.exp ((-∫ s in (0 : ℝ)..t, r s : ℝ) : ℂ)

theorem ncnlsSoliton1D_def (ω : ℝ) (r : ℝ → ℝ) :
    ncnlsSoliton1D ω r =
      fun x t ↦ classicalNLSSoliton1D ω x t * Complex.exp ((-∫ s in (0 : ℝ)..t, r s : ℝ) : ℂ) :=
  rfl

@[simp]
theorem ncnlsSoliton1D_apply (ω : ℝ) (r : ℝ → ℝ) (x t : ℝ) :
    ncnlsSoliton1D ω r x t =
      classicalNLSSoliton1D ω x t * Complex.exp ((-∫ s in (0 : ℝ)..t, r s : ℝ) : ℂ) :=
  rfl

theorem ncnlsSoliton1D_eq_ncnlsGaugeWave (ω : ℝ) (r : ℝ → ℝ) (x t : ℝ) :
    ncnlsSoliton1D ω r x t = ncnlsGaugeWave r (classicalNLSSoliton1D ω) x t :=
  rfl

/-- Pointwise squared-modulus scaling law for the manufactured NCNLS soliton:
`‖ncnlsSoliton1D ω r x t‖ ^ 2 = ‖classicalNLSSoliton1D ω x t‖ ^ 2 * exp(-2 ∫ s in 0..t, r s)`. -/
theorem ncnlsSoliton1D_norm_sq_scaling (ω : ℝ) (r : ℝ → ℝ) (x t : ℝ) :
    ‖ncnlsSoliton1D ω r x t‖ ^ 2 =
      ‖classicalNLSSoliton1D ω x t‖ ^ 2 * Real.exp (-2 * ∫ s in (0 : ℝ)..t, r s) := by
  rw [ncnlsSoliton1D_apply, norm_mul, mul_pow, gaugeFactor_norm_sq]

/-- Explicit squared modulus of the manufactured NCNLS bright soliton:
`‖ncnlsSoliton1D ω r x t‖ ^ 2 = realSech (x - 4 * ω * t) ^ 2 * exp(-2 ∫ s in 0..t, r s)`. -/
theorem ncnlsSoliton1D_norm_sq (ω : ℝ) (r : ℝ → ℝ) (x t : ℝ) :
    ‖ncnlsSoliton1D ω r x t‖ ^ 2 =
      realSech (x - 4 * ω * t) ^ 2 * Real.exp (-2 * ∫ s in (0 : ℝ)..t, r s) := by
  rw [ncnlsSoliton1D_norm_sq_scaling, classicalNLSSoliton1D_norm_sq]

/-- At `t = 0`, the manufactured NCNLS soliton has initial squared modulus `realSech x ^ 2`. -/
theorem ncnlsSoliton1D_norm_sq_zero (ω : ℝ) (r : ℝ → ℝ) (x : ℝ) :
    ‖ncnlsSoliton1D ω r x 0‖ ^ 2 = realSech x ^ 2 := by
  rw [ncnlsSoliton1D_norm_sq]
  simp

/-- For every `ω : ℝ` and continuous `r : ℝ → ℝ`, `ncnlsSoliton1D ω r` is an exact solution of
the 1D non-conservative NLS `i u_t + u_xx + q(t) |u|^2 u + i r(t) u = 0` with
`q(t) = ncnlsGaugeNonlinearity 2 r t`. -/
theorem ncnlsSoliton1D_solves_ncnls {r : ℝ → ℝ} (hr : Continuous r) (ω x t : ℝ) :
    ∃ u_t u_xx : ℂ,
      HasDerivAt (fun s ↦ ncnlsSoliton1D ω r x s) u_t t ∧
      HasDerivAt (fun y ↦ deriv (fun z ↦ ncnlsSoliton1D ω r z t) y) u_xx x ∧
      Complex.I * u_t + u_xx +
        (ncnlsGaugeNonlinearity 2 r t : ℂ) *
          ((‖ncnlsSoliton1D ω r x t‖ ^ 2 : ℝ) : ℂ) * ncnlsSoliton1D ω r x t +
        Complex.I * (r t : ℂ) * ncnlsSoliton1D ω r x t = 0 := by
  obtain ⟨w_t, w_xx, hw_t, hw_xx, hpde⟩ := classicalNLSSoliton1D_solves_nls ω x t
  set E₀ : ℂ := Complex.exp ((-∫ τ in (0 : ℝ)..t, r τ : ℝ) : ℂ)
  have hu_t :
      HasDerivAt (fun s ↦ ncnlsSoliton1D ω r x s)
        (w_t * E₀ + classicalNLSSoliton1D ω x t * (-(r t : ℂ) * E₀)) t :=
    hw_t.mul (hasDerivAt_gaugeFactor hr t)
  have hderiv1 :
      (fun y ↦ deriv (fun z ↦ ncnlsSoliton1D ω r z t) y) =
        fun y ↦ deriv (fun z ↦ classicalNLSSoliton1D ω z t) y * E₀ := by
    ext y
    have hy :
        HasDerivAt (fun z ↦ classicalNLSSoliton1D ω z t)
          (deriv (fun z ↦ classicalNLSSoliton1D ω z t) y) y :=
      (hasDerivAt_classicalNLSSoliton1D_space ω y t).differentiableAt.hasDerivAt
    exact (hy.mul_const E₀).deriv
  have hu_xx :
      HasDerivAt (fun y ↦ deriv (fun z ↦ ncnlsSoliton1D ω r z t) y) (w_xx * E₀) x := by
    rw [hderiv1]
    exact hw_xx.mul_const E₀
  refine ⟨_, _, hu_t, hu_xx, ?_⟩
  have hnonlin :
      ((ncnlsGaugeNonlinearity 2 r t *
          ‖classicalNLSSoliton1D ω x t * E₀‖ ^ 2 : ℝ) : ℂ) =
        ((2 * ‖classicalNLSSoliton1D ω x t‖ ^ 2 : ℝ) : ℂ) := by
    rw [gaugeNonlinearity_mul_norm_sq]
  have hnonlin' :
      (ncnlsGaugeNonlinearity 2 r t : ℂ) *
          ((‖classicalNLSSoliton1D ω x t * E₀‖ ^ 2 : ℝ) : ℂ) =
        (2 : ℂ) * ((‖classicalNLSSoliton1D ω x t‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast hnonlin
  rw [ncnlsSoliton1D_apply, hnonlin']
  calc
    Complex.I * (w_t * E₀ + classicalNLSSoliton1D ω x t * (-(r t : ℂ) * E₀)) +
        w_xx * E₀ +
        (2 : ℂ) * ((‖classicalNLSSoliton1D ω x t‖ ^ 2 : ℝ) : ℂ) *
          (classicalNLSSoliton1D ω x t * E₀) +
        Complex.I * (r t : ℂ) * (classicalNLSSoliton1D ω x t * E₀)
      = (Complex.I * w_t + w_xx +
          (2 : ℂ) * ((‖classicalNLSSoliton1D ω x t‖ ^ 2 : ℝ) : ℂ) *
            classicalNLSSoliton1D ω x t) * E₀ := by ring
    _ = 0 * E₀ := by rw [hpde]
    _ = 0 := zero_mul E₀

end Papers.arxiv_2401_16835
