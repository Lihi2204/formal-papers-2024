module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubert Woszczek, Agnieszka Wylomanska,
   Aleksei Chechkin, "Riemann-Liouville fractional Brownian motion with random Hurst exponent",
   arXiv:2410.11546, https://arxiv.org/abs/2410.11546. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.AnalyticContinuation
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import TauCeti.Probability.Process.TimeMeasure

/-!
# Core Definitions and Analytic Kernels for `arXiv:2410.11546`

This module defines the shared stochastic-process observables, normalization constants, integral
kernels, and two-point Hurst exponent laws studied across Sections II–V and Appendix A of
Woszczek, Wyłomańska, and Chechkin (`arXiv:2410.11546v1`).

## Main declarations

* `Papers.arxiv_2410_11546.halfLineMeasure`: Lebesgue measure on `ℝ≥0` induced from `ℝ`, whose
  restriction to `Set.Ioc 0 T` agrees with `TauCeti.Probability.timeMeasure T`.
* `Papers.arxiv_2410_11546.processIncrement`, `Papers.arxiv_2410_11546.unitIncrementSeq`:
  continuous-time increment process `b^τ(t) = X(t + τ) - X(t)` and discrete-time unit-lag increment
  sequence `n ↦ X(n + 1) - X(n)`.
* `Papers.arxiv_2410_11546.tamsd`: time-averaged mean squared displacement (TAMSD) `δ(τ)` on
  `[0, T - τ]`.
* `Papers.arxiv_2410_11546.momentGenFun`, `Papers.arxiv_2410_11546.absMomentConst`,
  `Papers.arxiv_2410_11546.mvnNormConst`, `Papers.arxiv_2410_11546.rlAsymptoticConst`:
  moment-generating function `M_H(s)`, Gaussian absolute-moment factor `c_q`, Mandelbrot–van Ness
  prefactor `A_H`, and Riemann–Liouville long-time asymptotic factor
  `2 H Γ(H + 1/2)^2 / (Γ(1 + 2H) sin(π H))`.
* `Papers.arxiv_2410_11546.rlIncrementIntegral`: the Riemann–Liouville increment integral
  `I(t, τ; H) = ∫ u in 0..(t / τ), ((1 + u)^(H - 1/2) - u^(H - 1/2))^2`.
* `Papers.arxiv_2410_11546.rlFbmKernel`, `Papers.arxiv_2410_11546.mvnPosKernel`,
  `Papers.arxiv_2410_11546.mvnNegKernel`: deterministic Wiener-integral kernels on `ℝ≥0` for
  Riemann–Liouville fractional Brownian motion and Mandelbrot–van Ness fractional Brownian motion.
* `Papers.arxiv_2410_11546.gaussianDensity`, `Papers.arxiv_2410_11546.twoPointLaw`:
  centered Gaussian marginal density `(2 π t^(2h))^(-1/2) exp(-x^2 / (2 t^(2h)))` and the
  two-point Hurst exponent probability measure `p • δ_{H₁} + (1 - p) • δ_{H₂}`.

## Source correspondence

* `main.tex` (`arXiv:2410.11546v1`):
  - `\label{fbmiidef}` (`main.tex:186-192`): `rlFbmKernel`.
  - `\label{pdf_FBM}` (`main.tex:203-205`): `gaussianDensity`.
  - `\label{inc_FBMII}` (`main.tex:220`): `processIncrement`, `unitIncrementSeq`.
  - `\label{tamsd}` (`main.tex:266-269`): `tamsd`.
  - `\label{II}` (`main.tex:298`): `rlIncrementIntegral`.
  - `\label{fbmredef11}`, `\label{fbmredef}` (`main.tex:333-352`):
    `momentGenFun`, `mvnNormConst`, `mvnPosKernel`, `mvnNegKernel`.
  - `\label{q-momentfbmre}` (`main.tex:367-370`): `absMomentConst`.
  - `\label{tppdf}` (`main.tex:540-547`): `twoPointLaw`.
  - `\label{Isampt}` (`main.tex:715-724`): `rlAsymptoticConst`.

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_11546

/-- Lebesgue measure on `ℝ≥0` pulled back from `ℝ` along coercion `(↑) : ℝ≥0 → ℝ`. Its restriction
to `Set.Ioc 0 T` coincides with `TauCeti.Probability.timeMeasure T`. -/
noncomputable def halfLineMeasure : Measure ℝ≥0 :=
  Measure.comap ((↑) : ℝ≥0 → ℝ) volume

/-- Definitional expansion of `halfLineMeasure`. -/
theorem halfLineMeasure_def : halfLineMeasure = Measure.comap ((↑) : ℝ≥0 → ℝ) volume := by rfl

/-- Restricting `halfLineMeasure` to `(0, T]` recovers `TauCeti.Probability.timeMeasure T`. -/
theorem halfLineMeasure_restrict_Ioc (T : ℝ≥0) :
    halfLineMeasure.restrict (Set.Ioc 0 T) = TauCeti.Probability.timeMeasure T := by
  exact (TauCeti.Probability.timeMeasure_def T).symm

/-- Increment process `b^τ(t)(ω) = X(t + τ)(ω) - X(t)(ω)` of a real-valued stochastic process
`X : ℝ≥0 → Ω → ℝ` at lag `τ : ℝ≥0` and time `t : ℝ≥0`. -/
def processIncrement {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (τ t : ℝ≥0) (ω : Ω) : ℝ :=
  X (t + τ) ω - X t ω

/-- Definitional expansion of `processIncrement`. -/
theorem processIncrement_def {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (τ t : ℝ≥0) :
    processIncrement X τ t = fun ω ↦ X (t + τ) ω - X t ω := by rfl

@[simp]
theorem processIncrement_apply {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (τ t : ℝ≥0) (ω : Ω) :
    processIncrement X τ t ω = X (t + τ) ω - X t ω := by rfl

/-- Discrete-time unit-lag increment sequence `n ↦ X(n + 1)(ω) - X(n)(ω)` (`n : ℕ`) of a
continuous-time process `X : ℝ≥0 → Ω → ℝ`. -/
def unitIncrementSeq {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  X ((n : ℝ≥0) + 1) ω - X (n : ℝ≥0) ω

/-- Definitional expansion of `unitIncrementSeq` via `processIncrement`. -/
theorem unitIncrementSeq_def {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (n : ℕ) :
    unitIncrementSeq X n = processIncrement X 1 (n : ℝ≥0) := by rfl

@[simp]
theorem unitIncrementSeq_apply {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) :
    unitIncrementSeq X n ω = X ((n : ℝ≥0) + 1) ω - X (n : ℝ≥0) ω := by rfl

/-- Time-averaged mean squared displacement (TAMSD)
`δ(τ)(ω) = (1 / (T - τ)) * ∫ t in 0..(T - τ), (X(t + τ)(ω) - X(t)(ω))^2`
for horizon `T : ℝ` and lag `τ : ℝ`. -/
noncomputable def tamsd {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (T τ : ℝ) (ω : Ω) : ℝ :=
  (1 / (T - τ)) *
    ∫ t in (0 : ℝ)..(T - τ), (X (Real.toNNReal (t + τ)) ω - X (Real.toNNReal t) ω) ^ 2

/-- Definitional expansion of `tamsd`. -/
theorem tamsd_def {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (T τ : ℝ) :
    tamsd X T τ = fun ω ↦
      (1 / (T - τ)) *
        ∫ t in (0 : ℝ)..(T - τ), (X (Real.toNNReal (t + τ)) ω - X (Real.toNNReal t) ω) ^ 2 := by
  rfl

@[simp]
theorem tamsd_apply {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (T τ : ℝ) (ω : Ω) :
    tamsd X T τ ω =
      (1 / (T - τ)) *
        ∫ t in (0 : ℝ)..(T - τ), (X (Real.toNNReal (t + τ)) ω - X (Real.toNNReal t) ω) ^ 2 := by
  rfl

/-- Moment-generating function `M_H(s) = ∫ ω, exp(s * H(ω)) ∂P` of a real-valued random variable
`H : Ω → ℝ` under measure `P`. -/
noncomputable def momentGenFun {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (H : Ω → ℝ)
    (s : ℝ) : ℝ :=
  ∫ ω, Real.exp (s * H ω) ∂P

/-- Definitional expansion of `momentGenFun`. -/
theorem momentGenFun_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (H : Ω → ℝ) :
    momentGenFun P H = fun s ↦ ∫ ω, Real.exp (s * H ω) ∂P := by rfl

@[simp]
theorem momentGenFun_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (H : Ω → ℝ) (s : ℝ) :
    momentGenFun P H s = ∫ ω, Real.exp (s * H ω) ∂P := by rfl

/-- Standard normal absolute `q`-th moment constant
`c_q = 2 ^ (q / 2) * Γ((q + 1) / 2) / √π`. -/
noncomputable def absMomentConst (q : ℝ) : ℝ :=
  (2 : ℝ) ^ (q / 2) * Real.Gamma ((q + 1) / 2) / Real.sqrt Real.pi

/-- Definitional expansion of `absMomentConst`. -/
theorem absMomentConst_def :
    absMomentConst = fun q ↦ (2 : ℝ) ^ (q / 2) * Real.Gamma ((q + 1) / 2) / Real.sqrt Real.pi := by
  rfl

@[simp]
theorem absMomentConst_apply (q : ℝ) :
    absMomentConst q = (2 : ℝ) ^ (q / 2) * Real.Gamma ((q + 1) / 2) / Real.sqrt Real.pi := by rfl

/-- Mandelbrot–van Ness normalization constant
`A_H = √(Γ(2 H + 1) * sin(π H)) / Γ(H + 1 / 2)`. -/
noncomputable def mvnNormConst (H : ℝ) : ℝ :=
  Real.sqrt (Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H)) / Real.Gamma (H + 1 / 2)

/-- Definitional expansion of `mvnNormConst`. -/
theorem mvnNormConst_def :
    mvnNormConst = fun H ↦
      Real.sqrt (Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H)) / Real.Gamma (H + 1 / 2) := by
  rfl

@[simp]
theorem mvnNormConst_apply (H : ℝ) :
    mvnNormConst H =
      Real.sqrt (Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H)) / Real.Gamma (H + 1 / 2) := by
  rfl

/-- Riemann–Liouville long-time asymptotic prefactor
`2 * H * Γ(H + 1 / 2) ^ 2 / (Γ(1 + 2 * H) * sin(π * H))`. -/
noncomputable def rlAsymptoticConst (H : ℝ) : ℝ :=
  2 * H * Real.Gamma (H + 1 / 2) ^ 2 / (Real.Gamma (1 + 2 * H) * Real.sin (Real.pi * H))

/-- Definitional expansion of `rlAsymptoticConst`. -/
theorem rlAsymptoticConst_def :
    rlAsymptoticConst = fun H ↦
      2 * H * Real.Gamma (H + 1 / 2) ^ 2 / (Real.Gamma (1 + 2 * H) * Real.sin (Real.pi * H)) := by
  rfl

@[simp]
theorem rlAsymptoticConst_apply (H : ℝ) :
    rlAsymptoticConst H =
      2 * H * Real.Gamma (H + 1 / 2) ^ 2 / (Real.Gamma (1 + 2 * H) * Real.sin (Real.pi * H)) := by
  rfl

/-- Auxiliary integral `I(t, τ; H) = ∫ u in 0..(t / τ), ((1 + u)^(H - 1/2) - u^(H - 1/2))^2`
appearing in the second moment of increments of Riemann–Liouville fractional Brownian motion. -/
noncomputable def rlIncrementIntegral (t τ H : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..(t / τ), ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2

/-- Definitional expansion of `rlIncrementIntegral`. -/
theorem rlIncrementIntegral_def (t τ H : ℝ) :
    rlIncrementIntegral t τ H =
      ∫ u in (0 : ℝ)..(t / τ), ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2 := by rfl

@[simp]
theorem rlIncrementIntegral_apply (t τ H : ℝ) :
    rlIncrementIntegral t τ H =
      ∫ u in (0 : ℝ)..(t / τ), ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2 := by rfl

/-- Deterministic Volterra kernel on `ℝ≥0` for Riemann–Liouville fractional Brownian motion:
`s ↦ √(2 H) * (t - s) ^ (H - 1 / 2)` for `s < t` and `0` otherwise. -/
noncomputable def rlFbmKernel (H : ℝ) (t s : ℝ≥0) : ℝ :=
  if (s : ℝ) < (t : ℝ) then Real.sqrt (2 * H) * ((t : ℝ) - (s : ℝ)) ^ (H - 1 / 2) else 0

/-- Definitional expansion of `rlFbmKernel`. -/
theorem rlFbmKernel_def (H : ℝ) (t : ℝ≥0) :
    rlFbmKernel H t = fun s : ℝ≥0 ↦
      if (s : ℝ) < (t : ℝ) then Real.sqrt (2 * H) * ((t : ℝ) - (s : ℝ)) ^ (H - 1 / 2) else 0 := by
  rfl

@[simp]
theorem rlFbmKernel_apply (H : ℝ) (t s : ℝ≥0) :
    rlFbmKernel H t s =
      if (s : ℝ) < (t : ℝ) then Real.sqrt (2 * H) * ((t : ℝ) - (s : ℝ)) ^ (H - 1 / 2) else 0 := by
  rfl

/-- Positive-time Volterra kernel on `ℝ≥0` in the Mandelbrot–van Ness representation of fractional
Brownian motion: `u ↦ A_H * (t - u) ^ (H - 1 / 2)` for `u < t` and `0` otherwise. -/
noncomputable def mvnPosKernel (H : ℝ) (t u : ℝ≥0) : ℝ :=
  if (u : ℝ) < (t : ℝ) then mvnNormConst H * ((t : ℝ) - (u : ℝ)) ^ (H - 1 / 2) else 0

/-- Definitional expansion of `mvnPosKernel`. -/
theorem mvnPosKernel_def (H : ℝ) (t : ℝ≥0) :
    mvnPosKernel H t = fun u : ℝ≥0 ↦
      if (u : ℝ) < (t : ℝ) then mvnNormConst H * ((t : ℝ) - (u : ℝ)) ^ (H - 1 / 2) else 0 := by
  rfl

@[simp]
theorem mvnPosKernel_apply (H : ℝ) (t u : ℝ≥0) :
    mvnPosKernel H t u =
      if (u : ℝ) < (t : ℝ) then mvnNormConst H * ((t : ℝ) - (u : ℝ)) ^ (H - 1 / 2) else 0 := by
  rfl

/-- Negative-time kernel (reflected to `v = -u ∈ ℝ≥0`) in the Mandelbrot–van Ness representation
of fractional Brownian motion:
`v ↦ A_H * ((t + v) ^ (H - 1 / 2) - v ^ (H - 1 / 2))` for `0 < v` and `0` at `v = 0`. -/
noncomputable def mvnNegKernel (H : ℝ) (t v : ℝ≥0) : ℝ :=
  if (0 : ℝ) < (v : ℝ) then
    mvnNormConst H * (((t : ℝ) + (v : ℝ)) ^ (H - 1 / 2) - (v : ℝ) ^ (H - 1 / 2))
  else 0

/-- Definitional expansion of `mvnNegKernel`. -/
theorem mvnNegKernel_def (H : ℝ) (t : ℝ≥0) :
    mvnNegKernel H t = fun v : ℝ≥0 ↦
      if (0 : ℝ) < (v : ℝ) then
        mvnNormConst H * (((t : ℝ) + (v : ℝ)) ^ (H - 1 / 2) - (v : ℝ) ^ (H - 1 / 2))
      else 0 := by rfl

@[simp]
theorem mvnNegKernel_apply (H : ℝ) (t v : ℝ≥0) :
    mvnNegKernel H t v =
      if (0 : ℝ) < (v : ℝ) then
        mvnNormConst H * (((t : ℝ) + (v : ℝ)) ^ (H - 1 / 2) - (v : ℝ) ^ (H - 1 / 2))
      else 0 := by rfl

/-- Centered Gaussian density `p(x, t; h) = (2 π t^(2h))^(-1/2) * exp(-x^2 / (2 t^(2h)))`
governing the marginal density at time `t > 0` for Hurst exponent `h`. -/
noncomputable def gaussianDensity (h t x : ℝ) : ℝ :=
  1 / Real.sqrt (2 * Real.pi * t ^ (2 * h)) * Real.exp (-x ^ 2 / (2 * t ^ (2 * h)))

/-- Definitional expansion of `gaussianDensity`. -/
theorem gaussianDensity_def (h t x : ℝ) :
    gaussianDensity h t x =
      1 / Real.sqrt (2 * Real.pi * t ^ (2 * h)) * Real.exp (-x ^ 2 / (2 * t ^ (2 * h))) := by
  rfl

@[simp]
theorem gaussianDensity_apply (h t x : ℝ) :
    gaussianDensity h t x =
      1 / Real.sqrt (2 * Real.pi * t ^ (2 * h)) * Real.exp (-x ^ 2 / (2 * t ^ (2 * h))) := by
  rfl

/-- Two-point mixture probability measure `p • δ_{H₁} + (1 - p) • δ_{H₂}` on `ℝ` for the Hurst
exponent concentrated at `H₁, H₂ ∈ (0, 1)` with weight `p ∈ (0, 1)`. -/
noncomputable def twoPointLaw (H₁ H₂ p : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac H₁ + ENNReal.ofReal (1 - p) • Measure.dirac H₂

/-- Definitional expansion of `twoPointLaw`. -/
theorem twoPointLaw_def (H₁ H₂ p : ℝ) :
    twoPointLaw H₁ H₂ p =
      ENNReal.ofReal p • Measure.dirac H₁ + ENNReal.ofReal (1 - p) • Measure.dirac H₂ := by rfl

end Papers.arxiv_2410_11546
