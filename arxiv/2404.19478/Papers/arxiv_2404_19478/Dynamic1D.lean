module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Shah, R. K. Shishir, Manjaree, Shreya
   Pithva, T. Y. Booritth Balaji, Rahul Agarwal Singh, "Non Gaussian statistics in static and
   dynamic Galton boards", arXiv:2404.19478 (v2), https://arxiv.org/abs/2404.19478. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.BesselZero
public import PaperLib.Probability.Moments.Cumulant
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Dynamic Galton Board: 1D Sinusoidal Forcing and Non-Gaussian Static Base Laws

This module formalizes Section 4.1 (`\label{Sine}`), Section 4.2, and Appendix A
(`\label{appendix:A}`) of `arXiv:2404.19478v2` (*Non-Gaussian statistics in static and dynamic
Galton Boards*). Section 4.3 (multi-mode periodic and non-periodic Fourier forcing) is formalized
in `Papers.«arxiv-2404.19478».PeriodicForcing`.

## Main declarations

- `Papers.«arxiv-2404.19478».singleBallDrift1D`,
  `Papers.«arxiv-2404.19478».hasDerivAt_singleBallDrift1D`,
  `Papers.«arxiv-2404.19478».singleBallProcess1D`,
  `Papers.«arxiv-2404.19478».hasLaw_singleBallProcess1D`,
  `Papers.«arxiv-2404.19478».integral_singleBallProcess1D`,
  `Papers.«arxiv-2404.19478».covariance_singleBallProcess1D`,
  `Papers.«arxiv-2404.19478».singleBallLaw1D`,
  `Papers.«arxiv-2404.19478».singleBallLaw1D_eq_withDensity`, and
  `Papers.«arxiv-2404.19478».charFun_singleBallLaw1D`: deterministic drift
  $x_{\mathrm{det}}(t; \phi) = \frac{\gamma f_0}{\omega}(\cos \phi - \cos(\omega t + \phi))$,
  Brownian-motion trajectory $x_\phi(t) = \sqrt{2D}\,W(t) + x_{\mathrm{det}}(t; \phi)$ on any
  `ProbabilityTheory.IsPreBrownianReal` process, Gaussian marginal law, explicit Gaussian density,
  two-time covariance $2 D \min(s, t)$, and characteristic function.
- `Papers.«arxiv-2404.19478».phaseAvgCharFun1D` and
  `Papers.«arxiv-2404.19478».phaseAvgCharFun1D_eq_besselJ0`: phase-averaged 1D characteristic
  function $\widetilde{\mathbb{P}}(k, t) = J_0(2 k (\gamma f_0 / \omega) \sin(\omega t / 2))
  e^{-D k^2 t}$ via the zero-order Jacobi–Anger integral.
- `Papers.«arxiv-2404.19478».shiftedStaticLaw`,
  `Papers.«arxiv-2404.19478».charFun_shiftedStaticLaw`,
  `Papers.«arxiv-2404.19478».phaseAvgForcedCharFun1D`,
  `Papers.«arxiv-2404.19478».phaseAvgForcedCharFun1D_eq`,
  `Papers.«arxiv-2404.19478».log_phaseAvgForcedCharFun1D`,
  `Papers.«arxiv-2404.19478».forcedStaticRV`,
  `Papers.«arxiv-2404.19478».charFun_map_forcedStaticRV`,
  `Papers.«arxiv-2404.19478».log_charFun_map_forcedStaticRV`, and
  `Papers.«arxiv-2404.19478».cumulant_forcedStaticRV`: shifted conditional law, factorized
  characteristic function, additive complex Fourier CGF (`Complex.log`) shift $+\ln J_0(2 v k)$
  preserving imaginary parts for asymmetric static laws, and scatterer-independent additive
  contribution to every cumulant $\kappa_n$ when sinusoidal forcing acts on an arbitrary static
  probability measure $\mu_{\mathrm{static}}$.
- `Papers.«arxiv-2404.19478».uniformPhaseMeasure`,
  `Papers.«arxiv-2404.19478».dynamicBoard1DMeasure`,
  `Papers.«arxiv-2404.19478».dynamicBoard1DTrajectoryRV`,
  `Papers.«arxiv-2404.19478».charFun_map_dynamicBoard1DTrajectoryRV`,
  `Papers.«arxiv-2404.19478».identDistrib_dynamicBoard1DTrajectoryRV`,
  `Papers.«arxiv-2404.19478».cumulant_dynamicBoard1DTrajectoryRV_one`,
  `Papers.«arxiv-2404.19478».cumulant_dynamicBoard1DTrajectoryRV_two`,
  `Papers.«arxiv-2404.19478».cumulant_dynamicBoard1DTrajectoryRV_three`,
  `Papers.«arxiv-2404.19478».cumulant_dynamicBoard1DTrajectoryRV_four`,
  `Papers.«arxiv-2404.19478».cumulant_dynamicBoard1DTrajectoryRV_four_ne_paper`, and
  `Papers.«arxiv-2404.19478».prominence_length_scale_iff`: unified product probability space
  $\mathcal{N}(0, 2Dt) \otimes \mathrm{Unif}(-\pi, \pi]$, identity of its characteristic function
  with `phaseAvgCharFun1D`, exact cumulants $\kappa_1 = 0$, $\kappa_2 = 2Dt + 2v^2$,
  $\kappa_3 = 0$, $\kappa_4 = -6v^4$, disproof of $+6v^4$ for all $v \ne 0$, and the prominence
  length-scale equivalence $\gamma f_0 / \omega \ge \sqrt{2Dt} \iff \gamma f_0 \ge \omega\sqrt{lH}$.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real
open Complex (I)
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2404_19478

/-! ### 1. 1D Sinusoidal Forcing Drift, Brownian Trajectory, and Single-Ball Gaussian Law -/

/-- Deterministic horizontal drift $x_{\mathrm{det}}(t; \phi) =
\frac{\gamma f_0}{\omega}(\cos \phi - \cos(\omega t + \phi))$ of a ball released at phase $\phi$
under sinusoidal forcing $\gamma f_0 \sin(\omega t + \phi)$ (Eq. (9)). -/
noncomputable def singleBallDrift1D (γ f₀ ω φ t : ℝ) : ℝ :=
  (γ * f₀ / ω) * (Real.cos φ - Real.cos (ω * t + φ))

/-- Unfolds `singleBallDrift1D` to its trigonometric definition. -/
theorem singleBallDrift1D_def (γ f₀ ω φ t : ℝ) :
    singleBallDrift1D γ f₀ ω φ t = (γ * f₀ / ω) * (Real.cos φ - Real.cos (ω * t + φ)) := rfl

/-- At $t = 0$, the deterministic single-ball drift vanishes. -/
@[simp]
theorem singleBallDrift1D_zero (γ f₀ ω φ : ℝ) :
    singleBallDrift1D γ f₀ ω φ 0 = 0 := by
  simp [singleBallDrift1D_def]

/-- Time derivative $\frac{\mathrm{d}}{\mathrm{d}t} x_{\mathrm{det}}(t; \phi) =
\gamma f_0 \sin(\omega t + \phi)$ for $\omega \ne 0$. -/
theorem hasDerivAt_singleBallDrift1D (γ f₀ ω φ t : ℝ) (hω : ω ≠ 0) :
    HasDerivAt (singleBallDrift1D γ f₀ ω φ) (γ * f₀ * Real.sin (ω * t + φ)) t := by
  have harg : HasDerivAt (fun s ↦ ω * s + φ) ω t := by
    simpa using (hasDerivAt_id t |>.const_mul ω).add_const φ
  have hdiff : HasDerivAt (fun s ↦ Real.cos φ - Real.cos (ω * s + φ))
      (0 - -Real.sin (ω * t + φ) * ω) t :=
    (hasDerivAt_const t (Real.cos φ)).sub harg.cos
  convert hdiff.const_mul (γ * f₀ / ω) using 1
  · ext s; exact (singleBallDrift1D_def γ f₀ ω φ s).symm
  · field_simp [hω]; ring

/-- Half-angle sum-to-product identity
$\cos \phi - \cos(\omega t + \phi) = 2 \sin(\phi + \omega t / 2) \sin(\omega t / 2)$. -/
theorem cos_sub_cos_add_eq (ω φ t : ℝ) :
    Real.cos φ - Real.cos (ω * t + φ) = 2 * Real.sin (φ + ω * t / 2) * Real.sin (ω * t / 2) := by
  have h1 : φ = (φ + ω * t / 2) - ω * t / 2 := by ring
  have h2 : ω * t + φ = (φ + ω * t / 2) + ω * t / 2 := by ring
  calc
    Real.cos φ - Real.cos (ω * t + φ)
        = Real.cos ((φ + ω * t / 2) - ω * t / 2) -
            Real.cos ((φ + ω * t / 2) + ω * t / 2) := by
          congr 1
          · exact congrArg Real.cos h1
          · exact congrArg Real.cos h2
    _ = 2 * Real.sin (φ + ω * t / 2) * Real.sin (ω * t / 2) := by
          rw [Real.cos_sub (φ + ω * t / 2) (ω * t / 2),
            Real.cos_add (φ + ω * t / 2) (ω * t / 2)]
          ring

/-- Product-of-sines form of the 1D deterministic single-ball drift. -/
theorem singleBallDrift1D_eq_two_mul_sin (γ f₀ ω φ t : ℝ) :
    singleBallDrift1D γ f₀ ω φ t =
      2 * ((γ * f₀ / ω) * Real.sin (ω * t / 2)) * Real.sin (φ + ω * t / 2) := by
  rw [singleBallDrift1D_def, cos_sub_cos_add_eq]
  ring

/-- Single-ball Gaussian position law at time $t$ and initial phase $\phi$. -/
noncomputable def singleBallLaw1D (D γ f₀ ω φ t : ℝ) : Measure ℝ :=
  gaussianReal (singleBallDrift1D γ f₀ ω φ t) (Real.toNNReal (2 * D * t))

/-- Unfolds `singleBallLaw1D` to `ProbabilityTheory.gaussianReal`. -/
theorem singleBallLaw1D_def (D γ f₀ ω φ t : ℝ) :
    singleBallLaw1D D γ f₀ ω φ t =
      gaussianReal (singleBallDrift1D γ f₀ ω φ t) (Real.toNNReal (2 * D * t)) := rfl

scoped instance isProbabilityMeasure_singleBallLaw1D (D γ f₀ ω φ t : ℝ) :
    IsProbabilityMeasure (singleBallLaw1D D γ f₀ ω φ t) := by
  rw [singleBallLaw1D_def]
  infer_instance

/-- Explicit Gaussian Lebesgue density representation of `singleBallLaw1D` when $D > 0$ and $t > 0$
(Appendix A, Eq. (A.1)–(A.2), `main.tex:375,382`). -/
theorem singleBallLaw1D_eq_withDensity {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (γ f₀ ω φ : ℝ) :
    singleBallLaw1D D γ f₀ ω φ t =
      volume.withDensity
        (fun x ↦ ENNReal.ofReal
          ((Real.sqrt (4 * Real.pi * D * t))⁻¹ *
            Real.exp (-(x - singleBallDrift1D γ f₀ ω φ t) ^ 2 / (4 * D * t)))) := by
  have hv_pos : 0 < 2 * D * t := by positivity
  have hv_ne : Real.toNNReal (2 * D * t) ≠ 0 :=
    ne_of_gt (Real.toNNReal_pos.mpr hv_pos)
  rw [singleBallLaw1D_def, gaussianReal_of_var_ne_zero _ hv_ne]
  congr 1
  ext x
  rw [gaussianPDF_def, gaussianPDFReal_def, Real.coe_toNNReal _ hv_pos.le]
  have h4 : 2 * Real.pi * (2 * D * t) = 4 * Real.pi * D * t := by ring
  have h4' : 2 * (2 * D * t) = 4 * D * t := by ring
  rw [h4, h4']

/-- Characteristic function $\mathbb{E}[e^{i k x_\phi(t)}] =
\exp(i k \, x_{\mathrm{det}}(t; \phi) - D k^2 t)$ of a single ball for $2 D t \ge 0$. -/
theorem charFun_singleBallLaw1D (D γ f₀ ω φ t k : ℝ) (hDt : 0 ≤ 2 * D * t) :
    charFun (singleBallLaw1D D γ f₀ ω φ t) k =
      Complex.exp (I * (k : ℂ) * (singleBallDrift1D γ f₀ ω φ t : ℂ) -
        (D : ℂ) * (k : ℂ) ^ 2 * (t : ℂ)) := by
  rw [singleBallLaw1D_def, charFun_gaussianReal, Real.coe_toNNReal _ hDt]
  push_cast
  congr 1
  ring

/-- Single-ball stochastic trajectory $x_\phi(t)(\omega_s) = \sqrt{2D}\,W_t(\omega_s) +
x_{\mathrm{det}}(t; \phi)$ driven by a real Brownian motion $W$ (Eq. (9), `main.tex:167,368`). -/
noncomputable def singleBallProcess1D {Ω : Type*} (D γ f₀ ω φ : ℝ)
    (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω_s : Ω) : ℝ :=
  Real.sqrt (2 * D) * W t ω_s + singleBallDrift1D γ f₀ ω φ t

theorem singleBallProcess1D_def {Ω : Type*} (D γ f₀ ω φ : ℝ)
    (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω_s : Ω) :
    singleBallProcess1D D γ f₀ ω φ W t ω_s =
      Real.sqrt (2 * D) * W t ω_s + singleBallDrift1D γ f₀ ω φ t := rfl

/-- On any measurable space carrying a pre-Brownian motion `IsPreBrownianReal W P`, the
single-ball trajectory `singleBallProcess1D` at time $t \ge 0$ has Gaussian law `singleBallLaw1D`
($D \ge 0$). -/
theorem hasLaw_singleBallProcess1D {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    {D : ℝ} (hD : 0 ≤ D) (γ f₀ ω φ : ℝ) (t : ℝ≥0) :
    HasLaw (singleBallProcess1D D γ f₀ ω φ W t) (singleBallLaw1D D γ f₀ ω φ t) P := by
  let a : ℝ := singleBallDrift1D γ f₀ ω φ t
  let b : ℝ := Real.sqrt (2 * D)
  have hcomp : singleBallProcess1D D γ f₀ ω φ W t = (fun x : ℝ ↦ a + b * x) ∘ W t := by
    ext ω_s
    dsimp only [Function.comp_apply, a, b]
    rw [singleBallProcess1D_def]
    ring
  have hlawW : HasLaw (W t) (gaussianReal 0 t) P := hW.hasLaw_eval t
  have hae : AEMeasurable (singleBallProcess1D D γ f₀ ω φ W t) P := by
    rw [hcomp]
    exact (continuous_const.add (continuous_const.mul continuous_id)).measurable.comp_aemeasurable
      hlawW.aemeasurable
  refine ⟨hae, ?_⟩
  have hlin_ae : AEMeasurable (fun x : ℝ ↦ a + b * x) (P.map (W t)) :=
    (by fun_prop : Measurable fun x : ℝ ↦ a + b * x).aemeasurable
  have hmap_comp : P.map ((fun x : ℝ ↦ a + b * x) ∘ W t) =
      (P.map (W t)).map (fun x : ℝ ↦ a + b * x) :=
    (AEMeasurable.map_map_of_aemeasurable hlin_ae (hW.aemeasurable t)).symm
  rw [hcomp, hmap_comp, hlawW.map_eq,
    TauCeti.Probability.gaussianReal_map_const_add_const_mul, mul_zero, add_zero,
    singleBallLaw1D_def]
  congr 1
  ext
  simp only [NNReal.coe_mul, NNReal.coe_mk]
  dsimp only [b]
  rw [Real.sq_sqrt (by positivity),
    Real.coe_toNNReal (2 * D * (t : ℝ)) (mul_nonneg (by positivity) t.2)]

/-- Expectation $\mathbb{E}[x_\phi(t)] = x_{\mathrm{det}}(t; \phi)$ of the Brownian single-ball
trajectory (Appendix A, `main.tex:368–369`). -/
theorem integral_singleBallProcess1D {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (D γ f₀ ω φ : ℝ) (t : ℝ≥0) :
    P[singleBallProcess1D D γ f₀ ω φ W t] = singleBallDrift1D γ f₀ ω φ t := by
  have hint : Integrable (fun ω_s ↦ Real.sqrt (2 * D) * W t ω_s) P :=
    (hW.integrable_eval t).const_mul (Real.sqrt (2 * D))
  have h1 : P[singleBallProcess1D D γ f₀ ω φ W t] =
      P[fun ω_s ↦ Real.sqrt (2 * D) * W t ω_s] + P[fun _ : Ω ↦ singleBallDrift1D γ f₀ ω φ t] :=
    integral_add hint (integrable_const _)
  rw [h1, integral_const_mul, hW.integral_eval t, mul_zero, zero_add, integral_const,
    probReal_univ, one_smul]

/-- Two-time covariance $\mathrm{Cov}(x_\phi(s), x_\phi(t)) = 2 D \min(s, t)$ of the Brownian
single-ball trajectory for $D \ge 0$ (Appendix A, `main.tex:370`). -/
theorem covariance_singleBallProcess1D {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    {D : ℝ} (hD : 0 ≤ D) (γ f₀ ω φ : ℝ) (s t : ℝ≥0) :
    cov[singleBallProcess1D D γ f₀ ω φ W s, singleBallProcess1D D γ f₀ ω φ W t; P] =
      2 * D * (min (s : ℝ) (t : ℝ)) := by
  have hs : Integrable (fun ω_s ↦ Real.sqrt (2 * D) * W s ω_s) P :=
    (hW.integrable_eval s).const_mul (Real.sqrt (2 * D))
  have ht : Integrable (fun ω_s ↦ Real.sqrt (2 * D) * W t ω_s) P :=
    (hW.integrable_eval t).const_mul (Real.sqrt (2 * D))
  change cov[fun ω_s ↦ Real.sqrt (2 * D) * W s ω_s + singleBallDrift1D γ f₀ ω φ s,
    fun ω_s ↦ Real.sqrt (2 * D) * W t ω_s + singleBallDrift1D γ f₀ ω φ t; P] = _
  rw [covariance_add_const_left hs, covariance_add_const_right ht,
    covariance_const_mul_left, covariance_const_mul_right, hW.covariance_eval s t]
  have hsq : Real.sqrt (2 * D) * Real.sqrt (2 * D) = 2 * D :=
    Real.mul_self_sqrt (by positivity)
  rw [← mul_assoc, hsq, NNReal.coe_min]

/-! ### 2. Phase-Averaged 1D Characteristic Function -/

/-- Phase-averaged 1D characteristic function
$\widetilde{\mathbb{P}}(k, t) = \frac{1}{2\pi} \int_{-\pi}^{\pi}
\exp(i k \, x_{\mathrm{det}}(t; \phi) - D k^2 t)\,\mathrm{d}\phi$ (Eq. (10)). -/
noncomputable def phaseAvgCharFun1D (D γ f₀ ω t k : ℝ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) *
    ∫ φ in (-Real.pi)..Real.pi,
      Complex.exp (I * (k : ℂ) * (singleBallDrift1D γ f₀ ω φ t : ℂ) -
        (D : ℂ) * (k : ℂ) ^ 2 * (t : ℂ))

/-- Unfolds `phaseAvgCharFun1D` to its defining interval integral. -/
theorem phaseAvgCharFun1D_def (D γ f₀ ω t k : ℝ) :
    phaseAvgCharFun1D D γ f₀ ω t k =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ φ in (-Real.pi)..Real.pi,
          Complex.exp (I * (k : ℂ) * (singleBallDrift1D γ f₀ ω φ t : ℂ) -
            (D : ℂ) * (k : ℂ) ^ 2 * (t : ℂ)) := rfl

/-- Expresses `phaseAvgCharFun1D` as the uniform phase average of single-ball Gaussian
characteristic functions when $2 D t \ge 0$. -/
theorem phaseAvgCharFun1D_eq_integral_charFun (D γ f₀ ω t k : ℝ) (hDt : 0 ≤ 2 * D * t) :
    phaseAvgCharFun1D D γ f₀ ω t k =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ φ in (-Real.pi)..Real.pi, charFun (singleBallLaw1D D γ f₀ ω φ t) k := by
  rw [phaseAvgCharFun1D_def]
  congr 1
  exact intervalIntegral.integral_congr fun φ _ ↦ (charFun_singleBallLaw1D D γ f₀ ω φ t k hDt).symm

/-- Zero-order Jacobi–Anger integral on $[-\pi, \pi]$ with arbitrary phase shift $\phi_0$:
$\int_{-\pi}^\pi e^{i x \cos(\phi - \phi_0)}\,\mathrm{d}\phi = 2\pi J_0(x)$. -/
theorem integral_exp_I_mul_cos_sub_neg_pi_to_pi (x ϕ : ℝ) :
    ∫ φ in (-Real.pi)..Real.pi, Complex.exp (I * (x : ℂ) * (Real.cos (φ - ϕ) : ℂ)) =
      2 * (Real.pi : ℂ) * (Real.besselJ 0 x : ℂ) := by
  let g : ℝ → ℂ := fun φ ↦ Complex.exp (I * (x : ℂ) * (Real.cos (φ - ϕ) : ℂ))
  have hper : Function.Periodic g (2 * Real.pi) := fun φ ↦ by
    dsimp only [g]
    have hcos : Real.cos (φ + 2 * Real.pi - ϕ) = Real.cos (φ - ϕ) := by
      rw [show φ + 2 * Real.pi - ϕ = (φ - ϕ) + 2 * Real.pi by ring, Real.cos_add_two_pi]
    rw [hcos]
  have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
  exact hshift.trans (Real.integral_exp_I_mul_cos_sub x ϕ)

/-- Closed-form Bessel evaluation of the phase-averaged 1D characteristic function (Eq. (10)):
$\widetilde{\mathbb{P}}(k, t) = J_0\!\left(2 k \frac{\gamma f_0}{\omega}
\sin\left(\frac{\omega t}{2}\right)\right) e^{-D k^2 t}$. -/
theorem phaseAvgCharFun1D_eq_besselJ0 (D γ f₀ ω t k : ℝ) (_hω : ω ≠ 0) :
    phaseAvgCharFun1D D γ f₀ ω t k =
      (Real.besselJ 0 (2 * k * ((γ * f₀ / ω) * Real.sin (ω * t / 2))) : ℂ) *
        Complex.exp (-(D : ℂ) * (k : ℂ) ^ 2 * (t : ℂ)) := by
  let v : ℝ := (γ * f₀ / ω) * Real.sin (ω * t / 2)
  let x : ℝ := 2 * k * v
  let ϕ : ℝ := Real.pi / 2 - ω * t / 2
  have hcongr : (∫ φ in (-Real.pi)..Real.pi,
      Complex.exp (I * (k : ℂ) * (singleBallDrift1D γ f₀ ω φ t : ℂ) -
        (D : ℂ) * (k : ℂ) ^ 2 * (t : ℂ))) =
      (∫ φ in (-Real.pi)..Real.pi, Complex.exp (I * (x : ℂ) * (Real.cos (φ - ϕ) : ℂ))) *
        Complex.exp (-(D : ℂ) * (k : ℂ) ^ 2 * (t : ℂ)) := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    have hdrift : singleBallDrift1D γ f₀ ω φ t = 2 * v * Real.cos (φ - ϕ) := by
      rw [singleBallDrift1D_eq_two_mul_sin]
      have harg : φ - ϕ = -(Real.pi / 2 - (φ + ω * t / 2)) := by dsimp only [ϕ]; ring
      rw [harg, Real.cos_neg, Real.cos_pi_div_two_sub]
    rw [hdrift, ← Complex.exp_add]
    congr 1; dsimp only [x]; push_cast; ring
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [phaseAvgCharFun1D_def, hcongr, integral_exp_I_mul_cos_sub_neg_pi_to_pi]
  dsimp only [x, v]; field_simp [hpi]

/-! ### 3. Sinusoidal Forcing on an Already Non-Gaussian Static Distribution (Section 4.2) -/

/-- Shifted conditional single-phase probability law
$p(\cdot, t \mid \phi_0) = (\cdot + x_{\mathrm{det}}(t; \phi_0))_\# \mu_{\mathrm{static}}$
when sinusoidal forcing acts on a static distribution $\mu_{\mathrm{static}}$ (Eq. (14),
`main.tex:207`). -/
noncomputable def shiftedStaticLaw (μStatic : Measure ℝ) (γ f₀ ω φ₀ t : ℝ) : Measure ℝ :=
  μStatic.map (fun x ↦ x + singleBallDrift1D γ f₀ ω φ₀ t)

theorem shiftedStaticLaw_def (μStatic : Measure ℝ) (γ f₀ ω φ₀ t : ℝ) :
    shiftedStaticLaw μStatic γ f₀ ω φ₀ t =
      μStatic.map (fun x ↦ x + singleBallDrift1D γ f₀ ω φ₀ t) := rfl

/-- Characteristic function of `shiftedStaticLaw` (`main.tex:209`):
$\widetilde{p}(k, t \mid \phi_0) = \widetilde{Q}(k, t) \exp(i k \, x_{\mathrm{det}}(t; \phi_0))$. -/
theorem charFun_shiftedStaticLaw (μStatic : Measure ℝ) (γ f₀ ω φ₀ t k : ℝ) :
    charFun (shiftedStaticLaw μStatic γ f₀ ω φ₀ t) k =
      charFun μStatic k * Complex.exp (I * (k : ℂ) * (singleBallDrift1D γ f₀ ω φ₀ t : ℂ)) := by
  rw [shiftedStaticLaw_def, charFun_map_add_const]
  congr 2
  simp
  ring

/-- Phase-averaged characteristic function obtained by superimposing 1D sinusoidal forcing onto a
static distribution $\mu_{\mathrm{static}}$ (Section 4.2). -/
noncomputable def phaseAvgForcedCharFun1D (μStatic : Measure ℝ) (γ f₀ ω t k : ℝ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) *
    ∫ φ in (-Real.pi)..Real.pi,
      charFun μStatic k * Complex.exp (I * (k : ℂ) * (singleBallDrift1D γ f₀ ω φ t : ℂ))

/-- Unfolds `phaseAvgForcedCharFun1D` to its defining integral. -/
theorem phaseAvgForcedCharFun1D_def (μStatic : Measure ℝ) (γ f₀ ω t k : ℝ) :
    phaseAvgForcedCharFun1D μStatic γ f₀ ω t k =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ φ in (-Real.pi)..Real.pi,
          charFun μStatic k *
            Complex.exp (I * (k : ℂ) * (singleBallDrift1D γ f₀ ω φ t : ℂ)) := rfl

/-- Factorization of the phase-averaged forced characteristic function into the static
characteristic function times $J_0(2 k v)$ (Section 4.2). -/
theorem phaseAvgForcedCharFun1D_eq (μStatic : Measure ℝ) (γ f₀ ω t k : ℝ) (hω : ω ≠ 0) :
    phaseAvgForcedCharFun1D μStatic γ f₀ ω t k =
      charFun μStatic k *
        (Real.besselJ 0 (2 * k * ((γ * f₀ / ω) * Real.sin (ω * t / 2))) : ℂ) := by
  have h0 := phaseAvgCharFun1D_eq_besselJ0 0 γ f₀ ω t k hω
  have hphase : phaseAvgCharFun1D 0 γ f₀ ω t k =
      (Real.besselJ 0 (2 * k * ((γ * f₀ / ω) * Real.sin (ω * t / 2))) : ℂ) := by
    simpa [phaseAvgCharFun1D_def] using h0
  rw [phaseAvgForcedCharFun1D_def, intervalIntegral.integral_const_mul]
  have hlin : (1 / (2 * (Real.pi : ℂ))) *
      (charFun μStatic k * ∫ φ in (-Real.pi)..Real.pi,
        Complex.exp (I * (k : ℂ) * (singleBallDrift1D γ f₀ ω φ t : ℂ))) =
      charFun μStatic k * phaseAvgCharFun1D 0 γ f₀ ω t k := by
    simp only [phaseAvgCharFun1D_def, Complex.ofReal_zero, zero_mul, sub_zero]; ring
  rw [hlin, hphase]

/-- Additive decomposition of the complex Fourier cumulant-generating function
$\ln \widetilde{P}_{\mathrm{forced}}(k, t) =
\ln \widetilde{Q}(k) + \ln J_0(2 v k)$ when $\widetilde{Q}(k) \ne 0$ and $J_0(2 v k) > 0$,
preserving the imaginary part for asymmetric static distributions (Eq. (15), `main.tex:213`). -/
theorem log_phaseAvgForcedCharFun1D (μStatic : Measure ℝ)
    (γ f₀ ω t k : ℝ) (hω : ω ≠ 0)
    (hStatic : charFun μStatic k ≠ 0)
    (hBessel : 0 < Real.besselJ 0 (2 * k * ((γ * f₀ / ω) * Real.sin (ω * t / 2)))) :
    Complex.log (phaseAvgForcedCharFun1D μStatic γ f₀ ω t k) =
      Complex.log (charFun μStatic k) +
        (Real.log (Real.besselJ 0 (2 * k * ((γ * f₀ / ω) * Real.sin (ω * t / 2)))) : ℂ) := by
  rw [phaseAvgForcedCharFun1D_eq μStatic γ f₀ ω t k hω,
    Complex.log_mul_ofReal _ hBessel _ hStatic, add_comm]

example :
    Complex.log (phaseAvgForcedCharFun1D (Measure.dirac 1) 1 1 1 0 1) = I ∧
      ∀ t : ℝ, 0 < Real.besselJ 0 (2 * 1 * ((1 * 1 / 1) * Real.sin (1 * t / 2))) →
        Complex.log (phaseAvgForcedCharFun1D (Measure.dirac 1) 1 1 1 t 1) =
          I + (Real.log (Real.besselJ 0 (2 * Real.sin (t / 2))) : ℂ) := by
  have hchar : charFun (Measure.dirac (1 : ℝ)) 1 = Complex.exp I := by
    rw [charFun_dirac]
    simp
  have hne : charFun (Measure.dirac (1 : ℝ)) 1 ≠ 0 := by
    rw [hchar]
    exact Complex.exp_ne_zero I
  have hlog : Complex.log (charFun (Measure.dirac (1 : ℝ)) 1) = I := by
    rw [hchar]
    exact Complex.log_exp
      (by simp only [Complex.I_im]; linarith [Real.two_le_pi])
      (by simp only [Complex.I_im]; linarith [Real.two_le_pi])
  refine ⟨?_, fun t ht ↦ ?_⟩
  · rw [log_phaseAvgForcedCharFun1D (Measure.dirac 1) 1 1 1 0 1 one_ne_zero hne (by simp), hlog]
    simp
  · rw [log_phaseAvgForcedCharFun1D (Measure.dirac 1) 1 1 1 t 1 one_ne_zero hne ht, hlog]
    simp only [mul_one, div_one, one_mul]

/-! ### 4. Product Probability Space, Exact Cumulants, and Fourth-Cumulant Sign Disproof -/

/-- Uniform probability measure on $(-\pi, \pi]$ modeling the ball release phase $\phi$. -/
noncomputable def uniformPhaseMeasure : Measure ℝ :=
  (Real.toNNReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc (-Real.pi) Real.pi)

/-- Unfolds `uniformPhaseMeasure`. -/
theorem uniformPhaseMeasure_def :
    uniformPhaseMeasure =
      (Real.toNNReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc (-Real.pi) Real.pi) := rfl

scoped instance isProbabilityMeasure_uniformPhaseMeasure :
    IsProbabilityMeasure uniformPhaseMeasure where
  measure_univ := by
    rw [uniformPhaseMeasure_def, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc,
      show Real.pi - -Real.pi = 2 * Real.pi by ring, ENNReal.smul_def, smul_eq_mul,
      ENNReal.coe_inv (ne_of_gt (Real.toNNReal_pos.mpr Real.two_pi_pos))]
    exact ENNReal.inv_mul_cancel
      (ENNReal.coe_ne_zero.mpr (ne_of_gt (Real.toNNReal_pos.mpr Real.two_pi_pos)))
      ENNReal.coe_ne_top

/-- Real Bochner integral against `uniformPhaseMeasure` as
$(2\pi)^{-1} \int_{-\pi}^{\pi} f(\phi)\,\mathrm{d}\phi$. -/
theorem integral_uniformPhaseMeasure (f : ℝ → ℝ) :
    ∫ φ, f φ ∂uniformPhaseMeasure = (2 * Real.pi)⁻¹ * ∫ φ in (-Real.pi)..Real.pi, f φ := by
  rw [uniformPhaseMeasure_def, integral_smul_nnreal_measure,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    NNReal.smul_def, smul_eq_mul, NNReal.coe_inv, Real.coe_toNNReal _ Real.two_pi_pos.le]

/-- Complex Bochner integral against `uniformPhaseMeasure` as
$(2\pi)^{-1} \int_{-\pi}^{\pi} f(\phi)\,\mathrm{d}\phi$. -/
theorem integral_complex_uniformPhaseMeasure (f : ℝ → ℂ) :
    ∫ φ, f φ ∂uniformPhaseMeasure =
      (1 / (2 * Real.pi : ℂ)) * ∫ φ in (-Real.pi)..Real.pi, f φ := by
  rw [uniformPhaseMeasure_def, integral_smul_nnreal_measure,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    NNReal.smul_def, NNReal.coe_inv, Real.coe_toNNReal _ Real.two_pi_pos.le,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat, one_div]

/-- Any bounded a.e.-measurable real random variable on a finite measure space has global MGF
domain (`0 ∈ interior (integrableExpSet X μ)`). -/
theorem zero_mem_interior_integrableExpSet_of_bounded {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ) {C : ℝ}
    (hC : ∀ ω, |X ω| ≤ C) :
    0 ∈ interior (integrableExpSet X μ) := by
  have huniv : integrableExpSet X μ = Set.univ := by
    ext t
    simp only [Set.mem_univ, iff_true]
    refine Integrable.mono' (integrable_const (Real.exp (|t| * max C 0)))
      ((Real.measurable_exp.comp
        (measurable_const.mul measurable_id)).comp_aemeasurable hX).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    calc
      t * X ω ≤ |t * X ω| := le_abs_self _
      _ = |t| * |X ω| := abs_mul t (X ω)
      _ ≤ |t| * max C 0 := mul_le_mul_of_nonneg_left ((hC ω).trans (le_max_left C 0)) (abs_nonneg t)
  rw [huniv, interior_univ]; trivial

/-- `0` lies in the interior of `integrableExpSet Real.sin uniformPhaseMeasure`. -/
theorem zero_mem_interior_integrableExpSet_sin_uniform :
    0 ∈ interior (integrableExpSet Real.sin uniformPhaseMeasure) :=
  zero_mem_interior_integrableExpSet_of_bounded Real.measurable_sin.aemeasurable
    (fun φ ↦ Real.abs_sin_le_one φ)

private lemma moment_sin_uniform_one : moment Real.sin 1 uniformPhaseMeasure = 0 := by
  simp [moment_def, integral_uniformPhaseMeasure, integral_sin]

private lemma moment_sin_uniform_two : moment Real.sin 2 uniformPhaseMeasure = 1 / 2 := by
  simp only [moment_def, Pi.pow_apply]
  rw [integral_uniformPhaseMeasure, integral_sin_sq, Real.sin_neg, Real.sin_pi]
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  field_simp [hpi]; ring

private lemma moment_sin_uniform_three : moment Real.sin 3 uniformPhaseMeasure = 0 := by
  simp only [moment_def, Pi.pow_apply]
  rw [integral_uniformPhaseMeasure, integral_sin_pow_three, Real.cos_neg]
  ring

private lemma moment_sin_uniform_four : moment Real.sin 4 uniformPhaseMeasure = 3 / 8 := by
  simp only [moment_def, Pi.pow_apply]
  rw [integral_uniformPhaseMeasure, integral_sin_pow, Real.sin_neg, Real.sin_pi, integral_sin_sq,
    Real.sin_neg, Real.sin_pi]
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  field_simp [hpi]; ring

/-- First cumulant of $\sin\phi$ under `uniformPhaseMeasure`: $\kappa_1 = 0$. -/
theorem cumulant_sin_uniform_one : cumulant Real.sin 1 uniformPhaseMeasure = 0 := by
  rw [cumulant_one_eq_moment zero_mem_interior_integrableExpSet_sin_uniform, moment_sin_uniform_one]

/-- Second cumulant of $\sin\phi$ under `uniformPhaseMeasure`: $\kappa_2 = 1/2$. -/
theorem cumulant_sin_uniform_two : cumulant Real.sin 2 uniformPhaseMeasure = 1 / 2 := by
  rw [cumulant_two_eq_moment zero_mem_interior_integrableExpSet_sin_uniform,
    moment_sin_uniform_two, moment_sin_uniform_one]
  ring

/-- Third cumulant of $\sin\phi$ under `uniformPhaseMeasure`: $\kappa_3 = 0$. -/
theorem cumulant_sin_uniform_three : cumulant Real.sin 3 uniformPhaseMeasure = 0 := by
  rw [cumulant_three_eq_moment zero_mem_interior_integrableExpSet_sin_uniform,
    moment_sin_uniform_three, moment_sin_uniform_two, moment_sin_uniform_one]
  ring

/-- Fourth cumulant of $\sin\phi$ under `uniformPhaseMeasure`: $\kappa_4 = -3/8$. -/
theorem cumulant_sin_uniform_four : cumulant Real.sin 4 uniformPhaseMeasure = -3 / 8 := by
  rw [cumulant_four_eq_centralMoment zero_mem_interior_integrableExpSet_sin_uniform,
    ← cumulant_two_eq_centralMoment zero_mem_interior_integrableExpSet_sin_uniform,
    cumulant_sin_uniform_two, centralMoment]
  have hmean : uniformPhaseMeasure[Real.sin] = 0 := by
    simpa [moment_def] using moment_sin_uniform_one
  have h4 : uniformPhaseMeasure[fun φ ↦ Real.sin φ ^ 4] = 3 / 8 := by
    simpa [moment_def] using moment_sin_uniform_four
  simp only [Pi.sub_apply, Pi.pow_apply, hmean, sub_zero, h4]
  ring

/-- Shift invariance of uniform-phase harmonics: $\phi \mapsto \sin(\phi + c)$ has the same law
under `uniformPhaseMeasure` as $\sin\phi$. -/
theorem identDistrib_sin_add_uniform (c : ℝ) :
    IdentDistrib (fun φ : ℝ ↦ Real.sin (φ + c)) Real.sin
      uniformPhaseMeasure uniformPhaseMeasure := by
  refine
    { aemeasurable_fst := (Real.measurable_sin.comp (measurable_id.add_const c)).aemeasurable
      aemeasurable_snd := Real.measurable_sin.aemeasurable
      map_eq := ?_ }
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply (by fun_prop) hs, Measure.map_apply Real.measurable_sin hs]
  have hind (g : ℝ → ℝ) (hg : Measurable g) :
      uniformPhaseMeasure (g ⁻¹' s) =
        (Real.toNNReal (2 * Real.pi))⁻¹ *
          ENNReal.ofReal (∫ φ in (-Real.pi)..Real.pi, s.indicator 1 (g φ)) := by
    rw [uniformPhaseMeasure_def, smul_apply, ENNReal.smul_def, smul_eq_mul,
      ← ENNReal.ofReal_toReal (measure_ne_top (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) _),
      ← Measure.real_def,
      ← integral_indicator_one (μ := volume.restrict (Set.Ioc (-Real.pi) Real.pi))
        (hs.preimage hg),
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    rfl
  rw [hind (fun φ ↦ Real.sin (φ + c)) (by fun_prop), hind Real.sin Real.measurable_sin]
  congr 2
  let h : ℝ → ℝ := fun φ ↦ s.indicator 1 (Real.sin φ)
  have hper : Function.Periodic h (2 * Real.pi) := fun φ ↦ by
    dsimp only [h]; rw [Real.sin_add_two_pi]
  have hcomp : (∫ φ in (-Real.pi)..Real.pi, s.indicator 1 (Real.sin (φ + c))) =
      ∫ u in (-Real.pi + c)..(Real.pi + c), h u :=
    intervalIntegral.integral_comp_add_right h c
  have hsh := hper.intervalIntegral_add_eq (-Real.pi + c) (-Real.pi)
  rw [show -Real.pi + c + 2 * Real.pi = Real.pi + c by ring,
    show -Real.pi + 2 * Real.pi = Real.pi by ring] at hsh
  exact hcomp.trans hsh

/-- Every cumulant of $\phi \mapsto \cos(\phi - \alpha)$ under `uniformPhaseMeasure` agrees with
the corresponding cumulant of $\sin\phi$. -/
theorem cumulant_cos_shift_uniform (α : ℝ) (n : ℕ) :
    cumulant (fun φ : ℝ ↦ Real.cos (φ - α)) n uniformPhaseMeasure =
      cumulant Real.sin n uniformPhaseMeasure := by
  have hshift : (fun φ : ℝ ↦ Real.cos (φ - α)) =
      fun φ : ℝ ↦ Real.sin (φ + (Real.pi / 2 - α)) := by
    ext φ
    rw [show φ - α = -(Real.pi / 2 - (φ + (Real.pi / 2 - α))) by ring,
      Real.cos_neg, Real.cos_pi_div_two_sub]
  rw [hshift]
  exact cumulant_congr_identDistrib (identDistrib_sin_add_uniform (Real.pi / 2 - α)) n

/-- Joint product probability measure $\mathcal{N}(0, 2Dt) \otimes \mathrm{Unif}(-\pi, \pi]$ on
$\mathbb{R} \times \mathbb{R}$ for diffusive displacement and initial phase. -/
noncomputable def dynamicBoard1DMeasure (D t : ℝ) : Measure (ℝ × ℝ) :=
  (gaussianReal 0 (Real.toNNReal (2 * D * t))).prod uniformPhaseMeasure

/-- Unfolds `dynamicBoard1DMeasure`. -/
theorem dynamicBoard1DMeasure_def (D t : ℝ) :
    dynamicBoard1DMeasure D t =
      (gaussianReal 0 (Real.toNNReal (2 * D * t))).prod uniformPhaseMeasure := rfl

scoped instance isProbabilityMeasure_dynamicBoard1DMeasure (D t : ℝ) :
    IsProbabilityMeasure (dynamicBoard1DMeasure D t) := by
  rw [dynamicBoard1DMeasure_def]; infer_instance

/-- Oscillatory drift amplitude $v = \frac{\gamma f_0}{\omega} \sin(\omega t / 2)$. -/
noncomputable def dynamicBoard1DAmplitude (γ f₀ ω t : ℝ) : ℝ :=
  (γ * f₀ / ω) * Real.sin (ω * t / 2)

/-- Unfolds `dynamicBoard1DAmplitude`. -/
theorem dynamicBoard1DAmplitude_def (γ f₀ ω t : ℝ) :
    dynamicBoard1DAmplitude γ f₀ ω t = (γ * f₀ / ω) * Real.sin (ω * t / 2) := rfl

/-- Reduced horizontal displacement random variable $X(w, \phi) = w + 2 v \sin \phi$ on
$\mathbb{R} \times \mathbb{R}$. -/
noncomputable def dynamicBoard1DRV (v : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 + 2 * v * Real.sin p.2

/-- Unfolds `dynamicBoard1DRV`. -/
theorem dynamicBoard1DRV_def (v : ℝ) (p : ℝ × ℝ) :
    dynamicBoard1DRV v p = p.1 + 2 * v * Real.sin p.2 := rfl

/-- Exact trajectory random variable $X(w, \phi) = w + x_{\mathrm{det}}(t; \phi)$ on
$\mathbb{R} \times \mathbb{R}$ directly implementing Eq. (9) (`main.tex:167`). -/
noncomputable def dynamicBoard1DTrajectoryRV (γ f₀ ω t : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 + singleBallDrift1D γ f₀ ω p.2 t

/-- Unfolds `dynamicBoard1DTrajectoryRV`. -/
theorem dynamicBoard1DTrajectoryRV_def (γ f₀ ω t : ℝ) (p : ℝ × ℝ) :
    dynamicBoard1DTrajectoryRV γ f₀ ω t p = p.1 + singleBallDrift1D γ f₀ ω p.2 t := rfl

/-- General forced static random variable $(x, \phi) \mapsto x + x_{\mathrm{det}}(t; \phi)$ on
$\mu_{\mathrm{static}} \otimes \mathrm{Unif}(-\pi, \pi]$ (Section 4.2, `main.tex:203–217`). -/
noncomputable def forcedStaticRV (γ f₀ ω t : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 + singleBallDrift1D γ f₀ ω p.2 t

theorem forcedStaticRV_def (γ f₀ ω t : ℝ) (p : ℝ × ℝ) :
    forcedStaticRV γ f₀ ω t p = p.1 + singleBallDrift1D γ f₀ ω p.2 t := rfl

/-- The characteristic function of the pushforward law of `forcedStaticRV` under
$\mu_{\mathrm{static}} \otimes \mathrm{Unif}(-\pi, \pi]$ equals `phaseAvgForcedCharFun1D`
(Section 4.2). -/
theorem charFun_map_forcedStaticRV (μStatic : Measure ℝ) [IsFiniteMeasure μStatic]
    (γ f₀ ω t k : ℝ) :
    charFun ((μStatic.prod uniformPhaseMeasure).map (forcedStaticRV γ f₀ ω t)) k =
      phaseAvgForcedCharFun1D μStatic γ f₀ ω t k := by
  have hm : Measurable (forcedStaticRV γ f₀ ω t) := by
    unfold forcedStaticRV singleBallDrift1D
    fun_prop
  rw [charFun_apply_real,
    integral_map hm.aemeasurable (by fun_prop)]
  have hsplit : (fun p : ℝ × ℝ ↦ Complex.exp ((k : ℂ) * (forcedStaticRV γ f₀ ω t p : ℂ) * I)) =
      fun p : ℝ × ℝ ↦ Complex.exp ((k : ℂ) * (p.1 : ℂ) * I) *
        Complex.exp (I * (k : ℂ) * (singleBallDrift1D γ f₀ ω p.2 t : ℂ)) := by
    ext p
    rw [forcedStaticRV_def, Complex.ofReal_add, ← Complex.exp_add]
    congr 1
    ring
  rw [hsplit,
    MeasureTheory.integral_prod_mul (μ := μStatic) (ν := uniformPhaseMeasure)
      (fun x : ℝ ↦ Complex.exp ((k : ℂ) * (x : ℂ) * I))
      (fun φ : ℝ ↦ Complex.exp (I * (k : ℂ) * (singleBallDrift1D γ f₀ ω φ t : ℂ))),
    ← charFun_apply_real, integral_complex_uniformPhaseMeasure,
    phaseAvgForcedCharFun1D_def, intervalIntegral.integral_const_mul]
  ring

/-- Additive decomposition of the complex Fourier cumulant-generating function of the pushforward
law of `forcedStaticRV` under $\mu_{\mathrm{static}} \otimes \mathrm{Unif}(-\pi, \pi]$
(Eq. (15), `main.tex:213`). -/
theorem log_charFun_map_forcedStaticRV (μStatic : Measure ℝ) [IsFiniteMeasure μStatic]
    (γ f₀ ω t k : ℝ) (hω : ω ≠ 0) (hStatic : charFun μStatic k ≠ 0)
    (hBessel : 0 < Real.besselJ 0 (2 * k * ((γ * f₀ / ω) * Real.sin (ω * t / 2)))) :
    Complex.log (charFun ((μStatic.prod uniformPhaseMeasure).map (forcedStaticRV γ f₀ ω t)) k) =
      Complex.log (charFun μStatic k) +
        (Real.log (Real.besselJ 0 (2 * k * ((γ * f₀ / ω) * Real.sin (ω * t / 2)))) : ℂ) := by
  rw [charFun_map_forcedStaticRV,
    log_phaseAvgForcedCharFun1D μStatic γ f₀ ω t k hω hStatic hBessel]

/-- The characteristic function of the pushforward law of `dynamicBoard1DTrajectoryRV` under
`dynamicBoard1DMeasure D t` equals `phaseAvgCharFun1D D γ f₀ ω t k` for $2 D t \ge 0$
(Appendix A, Eq. (A.2)–(A.3)). -/
theorem charFun_map_dynamicBoard1DTrajectoryRV (D γ f₀ ω t k : ℝ) (hDt : 0 ≤ 2 * D * t) :
    charFun ((dynamicBoard1DMeasure D t).map (dynamicBoard1DTrajectoryRV γ f₀ ω t)) k =
      phaseAvgCharFun1D D γ f₀ ω t k := by
  have heq : dynamicBoard1DTrajectoryRV γ f₀ ω t = forcedStaticRV γ f₀ ω t := rfl
  rw [dynamicBoard1DMeasure_def, heq, charFun_map_forcedStaticRV,
    phaseAvgForcedCharFun1D_def, phaseAvgCharFun1D_def, charFun_gaussianReal,
    Real.coe_toNNReal _ hDt]
  congr 1
  refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

/-- Under `dynamicBoard1DMeasure D t`, `dynamicBoard1DTrajectoryRV γ f₀ ω t` has the same
probability law as `dynamicBoard1DRV (dynamicBoard1DAmplitude γ f₀ ω t)`. -/
theorem identDistrib_dynamicBoard1DTrajectoryRV (D γ f₀ ω t : ℝ) :
    IdentDistrib (dynamicBoard1DTrajectoryRV γ f₀ ω t)
      (dynamicBoard1DRV (dynamicBoard1DAmplitude γ f₀ ω t))
      (dynamicBoard1DMeasure D t) (dynamicBoard1DMeasure D t) := by
  let v := dynamicBoard1DAmplitude γ f₀ ω t
  have hm1 : Measurable (dynamicBoard1DTrajectoryRV γ f₀ ω t) := by
    unfold dynamicBoard1DTrajectoryRV singleBallDrift1D
    fun_prop
  have hm2 : Measurable (dynamicBoard1DRV v) := by
    unfold dynamicBoard1DRV
    fun_prop
  refine ⟨hm1.aemeasurable, hm2.aemeasurable, ?_⟩
  have hm_sin_shift : Measurable (fun φ : ℝ ↦ Real.sin (φ + ω * t / 2)) := by fun_prop
  have hshift_prod :
      (dynamicBoard1DMeasure D t).map
        (Prod.map (id : ℝ → ℝ) (fun φ : ℝ ↦ Real.sin (φ + ω * t / 2))) =
        (dynamicBoard1DMeasure D t).map (Prod.map (id : ℝ → ℝ) Real.sin) := by
    rw [dynamicBoard1DMeasure_def,
      ← Measure.map_prod_map (gaussianReal 0 (Real.toNNReal (2 * D * t))) uniformPhaseMeasure
        measurable_id hm_sin_shift,
      ← Measure.map_prod_map (gaussianReal 0 (Real.toNNReal (2 * D * t))) uniformPhaseMeasure
        measurable_id Real.measurable_sin,
      (identDistrib_sin_add_uniform (ω * t / 2)).map_eq]
  have hcomp1 : dynamicBoard1DTrajectoryRV γ f₀ ω t =
      (fun q : ℝ × ℝ ↦ q.1 + 2 * v * q.2) ∘
        Prod.map (id : ℝ → ℝ) (fun φ : ℝ ↦ Real.sin (φ + ω * t / 2)) := by
    ext p
    simp [v, dynamicBoard1DTrajectoryRV_def, singleBallDrift1D_eq_two_mul_sin,
      dynamicBoard1DAmplitude_def]
  have hcomp2 : dynamicBoard1DRV v =
      (fun q : ℝ × ℝ ↦ q.1 + 2 * v * q.2) ∘ Prod.map (id : ℝ → ℝ) Real.sin := rfl
  have hm_lin : Measurable (fun q : ℝ × ℝ ↦ q.1 + 2 * v * q.2) := by fun_prop
  rw [hcomp1, hcomp2,
    ← Measure.map_map hm_lin (by fun_prop),
    ← Measure.map_map hm_lin (by fun_prop),
    hshift_prod]

private lemma hasLaw_fst_dynamicBoard1DMeasure (D t : ℝ) :
    HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 (Real.toNNReal (2 * D * t)))
      (dynamicBoard1DMeasure D t) where
  aemeasurable := measurable_fst.aemeasurable
  map_eq := by rw [dynamicBoard1DMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]

private lemma zero_mem_interior_integrableExpSet_fst (D t : ℝ) :
    0 ∈ interior (integrableExpSet (Prod.fst : ℝ × ℝ → ℝ) (dynamicBoard1DMeasure D t)) := by
  have hmgf : mgf (Prod.fst : ℝ × ℝ → ℝ) (dynamicBoard1DMeasure D t) =
      mgf id (gaussianReal 0 (Real.toNNReal (2 * D * t))) := by
    ext s
    rw [← mgf_id_map measurable_fst.aemeasurable, (hasLaw_fst_dynamicBoard1DMeasure D t).map_eq]
  rw [integrableExpSet_eq_of_mgf hmgf, integrableExpSet_id_gaussianReal, interior_univ]; trivial

private lemma zero_mem_interior_integrableExpSet_snd_sin (μ : Measure ℝ) [IsFiniteMeasure μ]
    (v : ℝ) :
    0 ∈ interior (integrableExpSet (fun p : ℝ × ℝ ↦ 2 * v * Real.sin p.2)
      (μ.prod uniformPhaseMeasure)) := by
  refine zero_mem_interior_integrableExpSet_of_bounded
    ((measurable_const.mul Real.measurable_sin).comp measurable_snd).aemeasurable
    (C := 2 * |v|) fun p ↦ ?_
  calc
    |2 * v * Real.sin p.2| = 2 * |v| * |Real.sin p.2| := by
      rw [abs_mul, abs_mul, Nat.abs_ofNat]
    _ ≤ 2 * |v| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one p.2)
      (mul_nonneg zero_le_two (abs_nonneg v))
    _ = 2 * |v| := mul_one _

/-- Scatterer-independent cumulant additivity under 1D sinusoidal forcing (Section 4.2,
`main.tex:217`): for any static probability measure $\mu_{\mathrm{static}}$ whose MGF is finite in
a neighborhood of $0$, the $n$-th cumulant of `forcedStaticRV` splits additively into the static
cumulant plus the universal Bessel-forcing cumulant $(2v)^n \kappa_n(\sin\phi)$. -/
theorem cumulant_forcedStaticRV (μStatic : Measure ℝ) [IsProbabilityMeasure μStatic]
    (hStatic : 0 ∈ interior (integrableExpSet (id : ℝ → ℝ) μStatic))
    (γ f₀ ω t : ℝ) (n : ℕ) :
    cumulant (forcedStaticRV γ f₀ ω t) n (μStatic.prod uniformPhaseMeasure) =
      cumulant id n μStatic +
        (2 * dynamicBoard1DAmplitude γ f₀ ω t) ^ n *
          cumulant Real.sin n uniformPhaseMeasure := by
  let v := dynamicBoard1DAmplitude γ f₀ ω t
  have hindep : IndepFun (Prod.fst : ℝ × ℝ → ℝ)
      (fun p : ℝ × ℝ ↦ singleBallDrift1D γ f₀ ω p.2 t) (μStatic.prod uniformPhaseMeasure) := by
    refine indepFun_prod (μ := μStatic) (ν := uniformPhaseMeasure) (X := (id : ℝ → ℝ))
      (Y := fun φ : ℝ ↦ singleBallDrift1D γ f₀ ω φ t) measurable_id ?_
    unfold singleBallDrift1D
    fun_prop
  have hid_fst : IdentDistrib (Prod.fst : ℝ × ℝ → ℝ) id
      (μStatic.prod uniformPhaseMeasure) μStatic :=
    { aemeasurable_fst := measurable_fst.aemeasurable
      aemeasurable_snd := aemeasurable_id
      map_eq := by rw [Measure.map_fst_prod, measure_univ, one_smul, Measure.map_id] }
  have hint_fst : 0 ∈ interior
      (integrableExpSet (Prod.fst : ℝ × ℝ → ℝ) (μStatic.prod uniformPhaseMeasure)) := by
    have hmgf : mgf (Prod.fst : ℝ × ℝ → ℝ) (μStatic.prod uniformPhaseMeasure) =
        mgf id μStatic := by
      ext s
      rw [← mgf_id_map measurable_fst.aemeasurable, hid_fst.map_eq, Measure.map_id]
    rw [integrableExpSet_eq_of_mgf hmgf]
    exact hStatic
  have hid_snd : IdentDistrib (Prod.snd : ℝ × ℝ → ℝ) id
      (μStatic.prod uniformPhaseMeasure) uniformPhaseMeasure :=
    { aemeasurable_fst := measurable_snd.aemeasurable
      aemeasurable_snd := aemeasurable_id
      map_eq := by rw [Measure.map_snd_prod, measure_univ, one_smul, Measure.map_id] }
  have hid_drift : IdentDistrib (fun p : ℝ × ℝ ↦ singleBallDrift1D γ f₀ ω p.2 t)
      (fun φ : ℝ ↦ 2 * v * Real.sin φ)
      (μStatic.prod uniformPhaseMeasure) uniformPhaseMeasure := by
    have hid1 := hid_snd.comp (u := fun φ : ℝ ↦ singleBallDrift1D γ f₀ ω φ t)
      (by unfold singleBallDrift1D; fun_prop)
    have hid2 : IdentDistrib (fun φ : ℝ ↦ singleBallDrift1D γ f₀ ω φ t)
        (fun φ : ℝ ↦ 2 * v * Real.sin φ) uniformPhaseMeasure uniformPhaseMeasure := by
      have heq : (fun φ : ℝ ↦ singleBallDrift1D γ f₀ ω φ t) =
          (fun u : ℝ ↦ 2 * v * u) ∘ (fun φ : ℝ ↦ Real.sin (φ + ω * t / 2)) := by
        ext φ
        dsimp only [Function.comp_apply, v]
        rw [singleBallDrift1D_eq_two_mul_sin, dynamicBoard1DAmplitude_def]
      rw [heq]
      exact (identDistrib_sin_add_uniform (ω * t / 2)).comp (u := fun u : ℝ ↦ 2 * v * u)
        (by fun_prop)
    exact hid1.trans hid2
  have hint_drift : 0 ∈ interior
      (integrableExpSet (fun p : ℝ × ℝ ↦ singleBallDrift1D γ f₀ ω p.2 t)
        (μStatic.prod uniformPhaseMeasure)) := by
    refine zero_mem_interior_integrableExpSet_of_bounded
      (by unfold singleBallDrift1D; fun_prop) (C := 2 * |v|) fun p ↦ ?_
    rw [singleBallDrift1D_eq_two_mul_sin, ← dynamicBoard1DAmplitude_def]
    calc
      |2 * v * Real.sin (p.2 + ω * t / 2)| = 2 * |v| * |Real.sin (p.2 + ω * t / 2)| := by
        rw [abs_mul, abs_mul, Nat.abs_ofNat]
      _ ≤ 2 * |v| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
        (mul_nonneg zero_le_two (abs_nonneg v))
      _ = 2 * |v| := mul_one _
  have hfun : forcedStaticRV γ f₀ ω t =
      (Prod.fst : ℝ × ℝ → ℝ) + (fun p : ℝ × ℝ ↦ singleBallDrift1D γ f₀ ω p.2 t) := rfl
  rw [hfun, hindep.cumulant_add hint_fst hint_drift n,
    cumulant_congr_identDistrib hid_fst n,
    cumulant_congr_identDistrib hid_drift n,
    cumulant_const_mul zero_mem_interior_integrableExpSet_sin_uniform]

private lemma cumulant_dynamicBoard1DRV_split (D t v : ℝ) (n : ℕ) :
    cumulant (dynamicBoard1DRV v) n (dynamicBoard1DMeasure D t) =
      cumulant (Prod.fst : ℝ × ℝ → ℝ) n (dynamicBoard1DMeasure D t) +
        (2 * v) ^ n * cumulant Real.sin n uniformPhaseMeasure := by
  have hindep : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (fun p : ℝ × ℝ ↦ 2 * v * Real.sin p.2)
      (dynamicBoard1DMeasure D t) := by
    rw [dynamicBoard1DMeasure_def]
    exact indepFun_prod (μ := gaussianReal 0 (Real.toNNReal (2 * D * t)))
      (ν := uniformPhaseMeasure) (X := (id : ℝ → ℝ))
      (Y := fun φ : ℝ ↦ 2 * v * Real.sin φ)
      measurable_id (measurable_const.mul Real.measurable_sin)
  have hid_snd : IdentDistrib (Prod.snd : ℝ × ℝ → ℝ) id
      (dynamicBoard1DMeasure D t) uniformPhaseMeasure :=
    { aemeasurable_fst := measurable_snd.aemeasurable
      aemeasurable_snd := aemeasurable_id
      map_eq := by
        rw [dynamicBoard1DMeasure_def, Measure.map_snd_prod, measure_univ, one_smul,
          Measure.map_id] }
  have hid : IdentDistrib (fun p : ℝ × ℝ ↦ 2 * v * Real.sin p.2)
      (fun φ : ℝ ↦ 2 * v * Real.sin φ)
      (dynamicBoard1DMeasure D t) uniformPhaseMeasure :=
    hid_snd.comp (u := fun φ : ℝ ↦ 2 * v * Real.sin φ) (by fun_prop)
  have hfun : dynamicBoard1DRV v =
      (Prod.fst : ℝ × ℝ → ℝ) + (fun p : ℝ × ℝ ↦ 2 * v * Real.sin p.2) := by ext p; rfl
  rw [hfun, hindep.cumulant_add (zero_mem_interior_integrableExpSet_fst D t)
    (by rw [dynamicBoard1DMeasure_def]; exact zero_mem_interior_integrableExpSet_snd_sin _ v) n,
    cumulant_congr_identDistrib hid n,
    cumulant_const_mul zero_mem_interior_integrableExpSet_sin_uniform]

/-- First cumulant (mean) $\langle x \rangle = 0$ of the 1D sinusoidally forced Galton board
(Eq. (11)). -/
theorem cumulant_dynamicBoard1DRV_one (D t v : ℝ) :
    cumulant (dynamicBoard1DRV v) 1 (dynamicBoard1DMeasure D t) = 0 := by
  rw [cumulant_dynamicBoard1DRV_split,
    cumulant_gaussianReal_one (hasLaw_fst_dynamicBoard1DMeasure D t),
    cumulant_sin_uniform_one]
  ring

/-- Second cumulant (variance) $\langle x^2 \rangle_c = 2Dt + 2v^2$ of the 1D sinusoidally forced
Galton board for $2 D t \ge 0$ (Eq. (11)). -/
theorem cumulant_dynamicBoard1DRV_two (D t v : ℝ) (hDt : 0 ≤ 2 * D * t) :
    cumulant (dynamicBoard1DRV v) 2 (dynamicBoard1DMeasure D t) = 2 * D * t + 2 * v ^ 2 := by
  rw [cumulant_dynamicBoard1DRV_split,
    cumulant_gaussianReal_two (hasLaw_fst_dynamicBoard1DMeasure D t),
    Real.coe_toNNReal _ hDt, cumulant_sin_uniform_two]
  ring

/-- Third cumulant $\langle x^3 \rangle_c = 0$ of the 1D sinusoidally forced Galton board
(Eq. (11)). -/
theorem cumulant_dynamicBoard1DRV_three (D t v : ℝ) :
    cumulant (dynamicBoard1DRV v) 3 (dynamicBoard1DMeasure D t) = 0 := by
  rw [cumulant_dynamicBoard1DRV_split,
    cumulant_gaussianReal_of_three_le (hasLaw_fst_dynamicBoard1DMeasure D t) (by decide),
    cumulant_sin_uniform_three]
  ring

/-- Fourth cumulant $\langle x^4 \rangle_c = -6 v^4$ of the 1D sinusoidally forced Galton board
(correcting the sign in Eq. (11), where $+6 v^4$ is the fourth moment of $2v\sin\phi$). -/
theorem cumulant_dynamicBoard1DRV_four (D t v : ℝ) :
    cumulant (dynamicBoard1DRV v) 4 (dynamicBoard1DMeasure D t) = -6 * v ^ 4 := by
  rw [cumulant_dynamicBoard1DRV_split,
    cumulant_gaussianReal_of_three_le (hasLaw_fst_dynamicBoard1DMeasure D t) (by decide),
    cumulant_sin_uniform_four]
  ring

/-- First cumulant $\langle x \rangle = 0$ of the exact trajectory random variable
`dynamicBoard1DTrajectoryRV` (Eq. (11)). -/
theorem cumulant_dynamicBoard1DTrajectoryRV_one (D γ f₀ ω t : ℝ) :
    cumulant (dynamicBoard1DTrajectoryRV γ f₀ ω t) 1 (dynamicBoard1DMeasure D t) = 0 := by
  rw [cumulant_congr_identDistrib (identDistrib_dynamicBoard1DTrajectoryRV D γ f₀ ω t) 1,
    cumulant_dynamicBoard1DRV_one]

/-- Second cumulant $\langle x^2 \rangle_c = 2 D t + 2 v^2$ of `dynamicBoard1DTrajectoryRV`
for $2 D t \ge 0$ (Eq. (11)). -/
theorem cumulant_dynamicBoard1DTrajectoryRV_two (D γ f₀ ω t : ℝ) (hDt : 0 ≤ 2 * D * t) :
    cumulant (dynamicBoard1DTrajectoryRV γ f₀ ω t) 2 (dynamicBoard1DMeasure D t) =
      2 * D * t + 2 * dynamicBoard1DAmplitude γ f₀ ω t ^ 2 := by
  rw [cumulant_congr_identDistrib (identDistrib_dynamicBoard1DTrajectoryRV D γ f₀ ω t) 2,
    cumulant_dynamicBoard1DRV_two D t _ hDt]

/-- Third cumulant $\langle x^3 \rangle_c = 0$ of `dynamicBoard1DTrajectoryRV` (Eq. (11)). -/
theorem cumulant_dynamicBoard1DTrajectoryRV_three (D γ f₀ ω t : ℝ) :
    cumulant (dynamicBoard1DTrajectoryRV γ f₀ ω t) 3 (dynamicBoard1DMeasure D t) = 0 := by
  rw [cumulant_congr_identDistrib (identDistrib_dynamicBoard1DTrajectoryRV D γ f₀ ω t) 3,
    cumulant_dynamicBoard1DRV_three]

/-- Fourth cumulant $\langle x^4 \rangle_c = -6 v^4$ of `dynamicBoard1DTrajectoryRV` (Eq. (11)). -/
theorem cumulant_dynamicBoard1DTrajectoryRV_four (D γ f₀ ω t : ℝ) :
    cumulant (dynamicBoard1DTrajectoryRV γ f₀ ω t) 4 (dynamicBoard1DMeasure D t) =
      -6 * dynamicBoard1DAmplitude γ f₀ ω t ^ 4 := by
  rw [cumulant_congr_identDistrib (identDistrib_dynamicBoard1DTrajectoryRV D γ f₀ ω t) 4,
    cumulant_dynamicBoard1DRV_four]

/-- Non-Gaussianity of the 1D dynamic Galton board (`main.tex:186`): whenever the oscillatory drift
amplitude $v = (\gamma f_0 / \omega)\sin(\omega t / 2) \ne 0$, $\langle x^4 \rangle_c < 0$. -/
theorem cumulant_dynamicBoard1DTrajectoryRV_four_neg (D γ f₀ ω t : ℝ)
    (hv : dynamicBoard1DAmplitude γ f₀ ω t ≠ 0) :
    cumulant (dynamicBoard1DTrajectoryRV γ f₀ ω t) 4 (dynamicBoard1DMeasure D t) < 0 := by
  rw [cumulant_dynamicBoard1DTrajectoryRV_four]
  have hp : 0 < dynamicBoard1DAmplitude γ f₀ ω t ^ 4 := Even.pow_pos (by decide) hv
  linarith

/-- Universal disproof of the $+6 v^4$ sign printed in Eq. (11) (`main.tex:182`) across all
parameters $(D, \gamma, f_0, \omega, t)$ with $v = (\gamma f_0 / \omega)\sin(\omega t / 2) \ne 0$.
-/
theorem cumulant_dynamicBoard1DTrajectoryRV_four_ne_paper (D γ f₀ ω t : ℝ)
    (hv : dynamicBoard1DAmplitude γ f₀ ω t ≠ 0) :
    cumulant (dynamicBoard1DTrajectoryRV γ f₀ ω t) 4 (dynamicBoard1DMeasure D t) ≠
      6 * dynamicBoard1DAmplitude γ f₀ ω t ^ 4 := by
  rw [cumulant_dynamicBoard1DTrajectoryRV_four]
  have hp : 0 < dynamicBoard1DAmplitude γ f₀ ω t ^ 4 := Even.pow_pos (by decide) hv
  linarith

/-- Concrete counterexample at $D = 1, t = \pi, \gamma = 1, f_0 = 1, \omega = 1$ (satisfying all
positivity hypotheses $D > 0, t > 0, \gamma > 0, f_0 > 0, \omega > 0$) refuting $+6 v^4$. -/
theorem cumulant_dynamicBoard1DRV_four_ne_paper :
    cumulant (dynamicBoard1DRV 1) 4 (dynamicBoard1DMeasure 1 1) ≠ 6 * (1 : ℝ) ^ 4 := by
  rw [cumulant_dynamicBoard1DRV_four]
  norm_num

/-- Prominence length-scale condition (Section 4.1, lines 189–191): when $D = l^2 / (2\tau)$ and
$t / \tau = H / l$ with $\omega, l, \tau, H > 0$, the non-Gaussian prominence inequality
$\gamma f_0 / \omega \ge \sqrt{2 D t}$ is equivalent to $\gamma f_0 \ge \omega \sqrt{l H}$. -/
theorem prominence_length_scale_iff (D γ f₀ ω t l τ H : ℝ)
    (hω : 0 < ω) (hl : 0 < l) (hτ : 0 < τ) (_hH : 0 < H)
    (hD : D = l ^ 2 / (2 * τ)) (ht : t / τ = H / l) :
    γ * f₀ / ω ≥ Real.sqrt (2 * D * t) ↔ γ * f₀ ≥ ω * Real.sqrt (l * H) := by
  have ht_eq : t = H / l * τ := (div_eq_iff hτ.ne').mp ht
  have h2Dt : 2 * D * t = l * H := by
    rw [hD, ht_eq]
    field_simp [hτ.ne', hl.ne']
  rw [h2Dt, ge_iff_le, ge_iff_le, le_div_iff₀ hω, mul_comm]

end Papers.arxiv_2404_19478
