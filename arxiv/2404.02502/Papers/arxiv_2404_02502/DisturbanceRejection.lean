module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Ruderman, "Nonlinear integral
   extension of PID control with improved convergence of perturbed second-order dynamic
   systems", arXiv:2404.02502 (v3), https://arxiv.org/abs/2404.02502. Original paper copyright
   (c) 2025 Michael Ruderman, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02502.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Disturbance Rejection, Unit-Step Transient Response, and Actuator Dynamics Extension

This module formalizes Section 3.2 (including the Numerical Example), Section 3.4 (Extension by an
actuator dynamics), and the Table 1 parameter verification in Section 4 of Michael Ruderman,
*Nonlinear integral extension of PID control with improved convergence of perturbed second-order
dynamic systems* (`arXiv:2404.02502v3`).

## Main declarations

- **Frozen-gain disturbance transfer functions** (Section 3.2, eqs. (14)–(17)):
  `doubleIntegratorTF`, `frozenPidTF`, `disturbanceOutputTF`, `disturbanceOutputTF_eq_feedback`,
  `tendsto_disturbanceOutputTF_zero`, `disturbanceFreqMag`, `norm_disturbanceOutputTF_imag`,
  `disturbanceFreqMag_anti_lowFreq`, `disturbanceFreqMag_resonant`,
  `disturbanceFreqMag_resonant_strictMono`.
- **Unit-step transient response** (Section 3.2, eqs. (18)–(21)):
  `cubic_factor_double_pole`, `stepTransientResp`, `stepTransientRespOmega`,
  `stepTransientRespOmega_eq_stepTransientResp`, `stepTransientResp_zero`,
  `deriv_stepTransientResp_zero`, `deriv2_stepTransientResp_zero`, `stepTransientResp_ode`,
  `stepTransientResp_eq_integral`, `stepTransientResp_pos`, `stepTransientRespOmega_strictAnti`.
- **Numerical example and Section 4 Table 1 checks** (Section 3.2 & Section 4 Table 1):
  `numExample_hurwitz`, `numExample_poles_2c`, `numExample_circleCond_d_le_three`,
  `table1_nlPid_hurwitz`, `table1_nlPid_circleCond_subcrit`,
  `table1_nlPid_unscaled_circleCond_violated`.
- **Actuator dynamics extension** (Section 3.4, eqs. (22)–(24)):
  `actuatorExtendedPlantTF`, `actuatorLoopTF_exact`, `actuatorLoopTF_eq_feedback`,
  `mul_actuatorLoopTF_exact_one`, `firstOrderActuatorTF`, `actuatorLoopTF_exact_firstOrder`.

## Source correspondence

- `ADJ_paper_ACCEPTED_for_Arxiv.tex` Section 3.2, eqs. (14)–(21):
  `doubleIntegratorTF`, `frozenPidTF`, `disturbanceOutputTF`, `disturbanceFreqMag`,
  `stepTransientResp`, `stepTransientRespOmega`, `stepTransientRespOmega_strictAnti`.
- `ADJ_paper_ACCEPTED_for_Arxiv.tex` Section 3.2, Numerical example:
  `numExample_hurwitz`, `numExample_poles_2c`, `numExample_circleCond_d_le_three`.
- `ADJ_paper_ACCEPTED_for_Arxiv.tex` Section 3.4 ("Extension by an actuator dynamics"),
  eqs. (22)–(24):
  `actuatorExtendedPlantTF`, `actuatorLoopTF_exact`, `actuatorLoopTF_eq_feedback`,
  `firstOrderActuatorTF`.
- `ADJ_paper_ACCEPTED_for_Arxiv.tex` Section 4, Table 1:
  `table1_nlPid_hurwitz`, `table1_nlPid_circleCond_subcrit`,
  `table1_nlPid_unscaled_circleCond_violated`.
  (In Section 4 Table 1, $(a^*, b^*, c^*, d^*) = (10, 1000, 5000, 1)$ are gains normalized by
  the actuator gain $\kappa$ for the voice-coil plant with first-order actuator dynamics
  $F(s) = \kappa (\mu s + 1)^{-1}$; without actuator scaling/dynamics, the unscaled 3rd-order
  circle condition holds for $0 \le d \le 97 / 100$ and fails at $d = 1$ near $\omega = 781 / 25$.)
-/

public section

namespace Papers.arxiv_2404_02502

open Filter MeasureTheory Polynomial Topology

noncomputable section

/-! ### 1. Frozen-Gain Disturbance-to-Output Transfer Functions -/

section DisturbanceTransferFunctions

/-- Double-integrator plant transfer function $G(s) = 1 / s^2$ (eq. (3.2.1)). -/
def doubleIntegratorTF (s : ℂ) : ℂ := 1 / s ^ 2

/-- Definitional expansion of `doubleIntegratorTF`. -/
theorem doubleIntegratorTF_def (s : ℂ) : doubleIntegratorTF s = 1 / s ^ 2 := by
  delta doubleIntegratorTF; rfl

/-- Frozen-gain PID / nl-PID controller transfer function
$C(s) = (a s^2 + b s + \Omega) / s$ (eq. (3.2.2)). -/
def frozenPidTF (a b Ω : ℝ) (s : ℂ) : ℂ :=
  ((a : ℂ) * s ^ 2 + (b : ℂ) * s + (Ω : ℂ)) / s

/-- Definitional expansion of `frozenPidTF`. -/
theorem frozenPidTF_def (a b Ω : ℝ) (s : ℂ) :
    frozenPidTF a b Ω s = ((a : ℂ) * s ^ 2 + (b : ℂ) * s + (Ω : ℂ)) / s := by
  delta frozenPidTF; rfl

/-- Closed-loop perturbation-to-output transfer function
$S_{\sigma y}(s) = s / (s^3 + a s^2 + b s + \Omega)$ (eq. (3.2.3)). -/
def disturbanceOutputTF (a b Ω : ℝ) (s : ℂ) : ℂ :=
  s / (s ^ 3 + (a : ℂ) * s ^ 2 + (b : ℂ) * s + (Ω : ℂ))

/-- Definitional expansion of `disturbanceOutputTF`. -/
theorem disturbanceOutputTF_def (a b Ω : ℝ) (s : ℂ) :
    disturbanceOutputTF a b Ω s =
      s / (s ^ 3 + (a : ℂ) * s ^ 2 + (b : ℂ) * s + (Ω : ℂ)) := by
  delta disturbanceOutputTF; rfl

/-- Feedback identity $G(s) / (1 + C(s) G(s)) = S_{\sigma y}(s)$ for $s \neq 0$ (eq. (3.2.3)). -/
theorem disturbanceOutputTF_eq_feedback (a b Ω : ℝ) {s : ℂ} (hs : s ≠ 0) :
    doubleIntegratorTF s / (1 + frozenPidTF a b Ω s * doubleIntegratorTF s) =
      disturbanceOutputTF a b Ω s := by
  rw [doubleIntegratorTF_def, frozenPidTF_def, disturbanceOutputTF_def]
  have h1 : 1 + ((a : ℂ) * s ^ 2 + (b : ℂ) * s + (Ω : ℂ)) / s * (1 / s ^ 2) =
      (s ^ 3 + (a : ℂ) * s ^ 2 + (b : ℂ) * s + (Ω : ℂ)) / s ^ 3 := by
    field_simp [hs]; ring
  rw [h1]; field_simp [hs]

/-- Zero DC disturbance gain $S_{\sigma y}(0) = 0$. -/
@[simp]
theorem disturbanceOutputTF_zero (a b Ω : ℝ) : disturbanceOutputTF a b Ω 0 = 0 := by
  simp [disturbanceOutputTF_def]

/-- Steady-state disturbance rejection limit $S_{\sigma y}(s) \to 0$ as $s \to 0$ whenever
$\Omega \neq 0$ (Section 3.2, lines 522–527). -/
theorem tendsto_disturbanceOutputTF_zero (a b : ℝ) {Ω : ℝ} (hΩ : Ω ≠ 0) :
    Tendsto (disturbanceOutputTF a b Ω) (𝓝 0) (𝓝 0) := by
  have hfun : disturbanceOutputTF a b Ω =
      fun s : ℂ ↦ s / (s ^ 3 + (a : ℂ) * s ^ 2 + (b : ℂ) * s + (Ω : ℂ)) :=
    funext (disturbanceOutputTF_def a b Ω)
  have hden_cont : Continuous fun s : ℂ ↦
      s ^ 3 + (a : ℂ) * s ^ 2 + (b : ℂ) * s + (Ω : ℂ) := by fun_prop
  have hden0 : (0 : ℂ) ^ 3 + (a : ℂ) * (0 : ℂ) ^ 2 + (b : ℂ) * (0 : ℂ) + (Ω : ℂ) ≠ 0 := by
    simpa using Complex.ofReal_ne_zero.mpr hΩ
  have hcont : ContinuousAt
      (fun s : ℂ ↦ s / (s ^ 3 + (a : ℂ) * s ^ 2 + (b : ℂ) * s + (Ω : ℂ))) 0 :=
    continuousAt_id.div hden_cont.continuousAt hden0
  rw [hfun]; simpa using hcont.tendsto

/-- Frequency-response magnitude
$|S_{\sigma y}(j\omega)| = |\omega| / \sqrt{(b\omega - \omega^3)^2 + (\Omega - a\omega^2)^2}$
(eq. (3.2.4)). -/
def disturbanceFreqMag (a b Ω ω : ℝ) : ℝ :=
  |ω| / Real.sqrt ((b * ω - ω ^ 3) ^ 2 + (Ω - a * ω ^ 2) ^ 2)

/-- Definitional expansion of `disturbanceFreqMag`. -/
theorem disturbanceFreqMag_def (a b Ω ω : ℝ) :
    disturbanceFreqMag a b Ω ω =
      |ω| / Real.sqrt ((b * ω - ω ^ 3) ^ 2 + (Ω - a * ω ^ 2) ^ 2) := by
  delta disturbanceFreqMag; rfl

/-- Nonnegativity of `disturbanceFreqMag`. -/
theorem disturbanceFreqMag_nonneg (a b Ω ω : ℝ) : 0 ≤ disturbanceFreqMag a b Ω ω := by
  rw [disturbanceFreqMag_def]; positivity

/-- Norm of $S_{\sigma y}(j\omega)$ equals `disturbanceFreqMag a b Ω ω` for all
$a, b, \Omega, \omega \in \mathbb{R}$ (eq. (3.2.4)). -/
theorem norm_disturbanceOutputTF_imag (a b Ω ω : ℝ) :
    ‖disturbanceOutputTF a b Ω (Complex.I * (ω : ℂ))‖ = disturbanceFreqMag a b Ω ω := by
  rw [disturbanceOutputTF_def, norm_div]
  have hnum : ‖Complex.I * (ω : ℂ)‖ = |ω| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hpoly : (Complex.I * (ω : ℂ)) ^ 3 + (a : ℂ) * (Complex.I * (ω : ℂ)) ^ 2 +
      (b : ℂ) * (Complex.I * (ω : ℂ)) + (Ω : ℂ) =
      ((Ω - a * ω ^ 2 : ℝ) : ℂ) + Complex.I * ((b * ω - ω ^ 3 : ℝ) : ℂ) := by
    calc (Complex.I * (ω : ℂ)) ^ 3 + (a : ℂ) * (Complex.I * (ω : ℂ)) ^ 2 +
          (b : ℂ) * (Complex.I * (ω : ℂ)) + (Ω : ℂ)
        = (Complex.I ^ 2) * Complex.I * (ω : ℂ) ^ 3 + (a : ℂ) * ((Complex.I ^ 2) * (ω : ℂ) ^ 2) +
            (b : ℂ) * Complex.I * (ω : ℂ) + (Ω : ℂ) := by ring
      _ = (-1 : ℂ) * Complex.I * (ω : ℂ) ^ 3 + (a : ℂ) * ((-1 : ℂ) * (ω : ℂ) ^ 2) +
            (b : ℂ) * Complex.I * (ω : ℂ) + (Ω : ℂ) := by rw [Complex.I_sq]
      _ = ((Ω - a * ω ^ 2 : ℝ) : ℂ) + Complex.I * ((b * ω - ω ^ 3 : ℝ) : ℂ) := by
          push_cast; ring
  have hre : (((Ω - a * ω ^ 2 : ℝ) : ℂ) + Complex.I * ((b * ω - ω ^ 3 : ℝ) : ℂ)).re =
      Ω - a * ω ^ 2 := by
    rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  have him : (((Ω - a * ω ^ 2 : ℝ) : ℂ) + Complex.I * ((b * ω - ω ^ 3 : ℝ) : ℂ)).im =
      b * ω - ω ^ 3 := by
    rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  have hden_norm : ‖(Complex.I * (ω : ℂ)) ^ 3 + (a : ℂ) * (Complex.I * (ω : ℂ)) ^ 2 +
      (b : ℂ) * (Complex.I * (ω : ℂ)) + (Ω : ℂ)‖ =
      Real.sqrt ((b * ω - ω ^ 3) ^ 2 + (Ω - a * ω ^ 2) ^ 2) := by
    rw [hpoly, Complex.norm_def, Complex.normSq_apply, hre, him]; congr 1; ring
  rw [hnum, hden_norm, disturbanceFreqMag_def]

/-- **Low-frequency disturbance attenuation monotonicity (Section 3.2, lines 547–551)**:
for $\Omega_1 < \Omega_2$ with $\Omega_1 < a b$ and $\omega > 0$ below $a\omega^2 \le \Omega_1$,
increasing $\Omega$ strictly reduces $|S_{\sigma y}(j\omega)|$. -/
theorem disturbanceFreqMag_anti_lowFreq {a b Ω₁ Ω₂ ω : ℝ} (hΩ₁₂ : Ω₁ < Ω₂)
    (habΩ₁ : Ω₁ < a * b) (hω : 0 < ω) (hle : a * ω ^ 2 ≤ Ω₁) :
    disturbanceFreqMag a b Ω₂ ω < disturbanceFreqMag a b Ω₁ ω := by
  rw [disturbanceFreqMag_def, disturbanceFreqMag_def]
  have hD₁_pos : 0 < (b * ω - ω ^ 3) ^ 2 + (Ω₁ - a * ω ^ 2) ^ 2 := by
    by_contra hle0; push Not at hle0
    have hsq1 : (b * ω - ω ^ 3) ^ 2 = 0 := by nlinarith [sq_nonneg (Ω₁ - a * ω ^ 2)]
    have hsq2 : (Ω₁ - a * ω ^ 2) ^ 2 = 0 := by nlinarith [sq_nonneg (b * ω - ω ^ 3)]
    have h1 : ω * (b - ω ^ 2) = 0 := by
      have := sq_eq_zero_iff.mp hsq1
      linarith [show b * ω - ω ^ 3 = ω * (b - ω ^ 2) by ring]
    have h2 : Ω₁ = a * ω ^ 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq2)
    have hbω : b = ω ^ 2 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hω.ne')
    have : Ω₁ = a * b := by rw [h2, hbω]
    linarith
  have hsq_lt : (Ω₁ - a * ω ^ 2) ^ 2 < (Ω₂ - a * ω ^ 2) ^ 2 := by nlinarith
  have hD_lt : (b * ω - ω ^ 3) ^ 2 + (Ω₁ - a * ω ^ 2) ^ 2 <
      (b * ω - ω ^ 3) ^ 2 + (Ω₂ - a * ω ^ 2) ^ 2 := by linarith
  exact div_lt_div_of_pos_left (abs_pos.mpr hω.ne') (Real.sqrt_pos.mpr hD₁_pos)
    (Real.sqrt_lt_sqrt hD₁_pos.le hD_lt)

/-- Resonant evaluation $|S_{\sigma y}(j\sqrt{\Omega / a})| = a / (a b - \Omega)$
(Section 3.2, lines 535–538). -/
theorem disturbanceFreqMag_resonant {a b Ω : ℝ} (ha : 0 < a) (hΩ : 0 < Ω) (habΩ : Ω < a * b) :
    disturbanceFreqMag a b Ω (Real.sqrt (Ω / a)) = a / (a * b - Ω) := by
  rw [disturbanceFreqMag_def]
  set ω : ℝ := Real.sqrt (Ω / a)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (div_pos hΩ ha)
  have hω_sq : ω ^ 2 = Ω / a := Real.sq_sqrt (div_nonneg hΩ.le ha.le)
  have hquad : Ω - a * ω ^ 2 = 0 := by rw [hω_sq, mul_div_cancel₀ _ ha.ne', sub_self]
  have hcub : b * ω - ω ^ 3 = ω * ((a * b - Ω) / a) := by
    calc b * ω - ω ^ 3 = ω * (b - ω ^ 2) := by ring
      _ = ω * (b - Ω / a) := by rw [hω_sq]
      _ = ω * ((a * b - Ω) / a) := by field_simp [ha.ne']
  have hcub_pos : 0 < b * ω - ω ^ 3 := by
    rw [hcub]; exact mul_pos hω_pos (div_pos (sub_pos.mpr habΩ) ha)
  rw [hquad, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hcub_pos.le,
    abs_of_pos hω_pos, hcub]
  have habΩ_ne : a * b - Ω ≠ 0 := (sub_pos.mpr habΩ).ne'
  field_simp [hω_pos.ne', ha.ne', habΩ_ne]

/-- Strict monotonicity of $|S_{\sigma y}(j\sqrt{\Omega / a})|$ in $\Omega \in (0, a b)$
(Section 3.2, lines 535–538). -/
theorem disturbanceFreqMag_resonant_strictMono {a b Ω₁ Ω₂ : ℝ} (ha : 0 < a) (hΩ₁ : 0 < Ω₁)
    (hΩ₁₂ : Ω₁ < Ω₂) (habΩ₂ : Ω₂ < a * b) :
    disturbanceFreqMag a b Ω₁ (Real.sqrt (Ω₁ / a)) <
      disturbanceFreqMag a b Ω₂ (Real.sqrt (Ω₂ / a)) := by
  rw [disturbanceFreqMag_resonant ha hΩ₁ (hΩ₁₂.trans habΩ₂),
    disturbanceFreqMag_resonant ha (hΩ₁.trans hΩ₁₂) habΩ₂]
  exact div_lt_div_of_pos_left ha (sub_pos.mpr habΩ₂) (sub_lt_sub_left hΩ₁₂ (a * b))

end DisturbanceTransferFunctions

/-! ### 2. Time-Domain Unit-Step Transient Response -/

section StepTransientResponse

/-- Cubic characteristic polynomial factorization $(s + \lambda_1)^2 (s + \lambda_2) =
s^3 + (2\lambda_1 + \lambda_2)s^2 + (\lambda_1^2 + 2\lambda_1\lambda_2)s +
\lambda_1^2\lambda_2$ (eq. (3.2.6)). -/
theorem cubic_factor_double_pole (lam₁ lam₂ : ℝ) :
    (Polynomial.X + Polynomial.C lam₁) ^ 2 * (Polynomial.X + Polynomial.C lam₂) =
      Polynomial.X ^ 3 + Polynomial.C (2 * lam₁ + lam₂) * Polynomial.X ^ 2 +
        Polynomial.C (lam₁ ^ 2 + 2 * lam₁ * lam₂) * Polynomial.X +
        Polynomial.C (lam₁ ^ 2 * lam₂) := by
  simp only [map_add, map_mul, map_pow, map_ofNat]; ring

/-- Unit-step disturbance transient response $y(t)$ parametrized by $(\lambda_1, \lambda_2)$
(eq. (3.2.7)). -/
def stepTransientResp (lam₁ lam₂ t : ℝ) : ℝ :=
  (lam₁ - lam₂)⁻¹ ^ 2 *
    (Real.exp (-lam₂ * t) - (1 - (lam₂ - lam₁) * t) * Real.exp (-lam₁ * t))

/-- Definitional expansion of `stepTransientResp`. -/
theorem stepTransientResp_def (lam₁ lam₂ t : ℝ) :
    stepTransientResp lam₁ lam₂ t =
      (lam₁ - lam₂)⁻¹ ^ 2 *
        (Real.exp (-lam₂ * t) - (1 - (lam₂ - lam₁) * t) * Real.exp (-lam₁ * t)) := by
  delta stepTransientResp; rfl

/-- Unit-step disturbance transient response $y(t)$ parametrized by $(\lambda_1, \Omega)$
(eq. (3.2.8)). -/
def stepTransientRespOmega (lam₁ Ω t : ℝ) : ℝ :=
  (lam₁ ^ 4 / (lam₁ ^ 3 - Ω) ^ 2) *
    (Real.exp (-(Ω / lam₁ ^ 2) * t) -
      (1 - ((Ω - lam₁ ^ 3) / lam₁ ^ 2) * t) * Real.exp (-lam₁ * t))

/-- Definitional expansion of `stepTransientRespOmega`. -/
theorem stepTransientRespOmega_def (lam₁ Ω t : ℝ) :
    stepTransientRespOmega lam₁ Ω t =
      (lam₁ ^ 4 / (lam₁ ^ 3 - Ω) ^ 2) *
        (Real.exp (-(Ω / lam₁ ^ 2) * t) -
          (1 - ((Ω - lam₁ ^ 3) / lam₁ ^ 2) * t) * Real.exp (-lam₁ * t)) := by
  delta stepTransientRespOmega; rfl

/-- Equivalence between `stepTransientRespOmega` and `stepTransientResp` when $\lambda_1 \neq 0$
and $\Omega = \lambda_1^2 \lambda_2$ (eqs. (3.2.7)–(3.2.8)). -/
theorem stepTransientRespOmega_eq_stepTransientResp {lam₁ lam₂ Ω t : ℝ} (hlam₁ : lam₁ ≠ 0)
    (hΩ : Ω = lam₁ ^ 2 * lam₂) :
    stepTransientRespOmega lam₁ Ω t = stepTransientResp lam₁ lam₂ t := by
  rw [stepTransientRespOmega_def, stepTransientResp_def, hΩ]
  have h1 : lam₁ ^ 4 / (lam₁ ^ 3 - lam₁ ^ 2 * lam₂) ^ 2 = (lam₁ - lam₂)⁻¹ ^ 2 := by
    have hfac : lam₁ ^ 3 - lam₁ ^ 2 * lam₂ = lam₁ ^ 2 * (lam₁ - lam₂) := by ring
    rw [hfac, mul_pow, inv_pow, ← pow_mul]; field_simp [hlam₁]
  have h2 : -(lam₁ ^ 2 * lam₂ / lam₁ ^ 2) * t = -lam₂ * t := by field_simp [hlam₁]
  have h3 : (lam₁ ^ 2 * lam₂ - lam₁ ^ 3) / lam₁ ^ 2 = lam₂ - lam₁ := by field_simp [hlam₁]
  rw [h1, h2, h3]

/-- Zero initial displacement $y(0) = 0$. -/
@[simp]
theorem stepTransientResp_zero (lam₁ lam₂ : ℝ) : stepTransientResp lam₁ lam₂ 0 = 0 := by
  simp [stepTransientResp_def]

/-- First time derivative of `stepTransientResp lam₁ lam₂`. -/
theorem hasDerivAt_stepTransientResp (lam₁ lam₂ t : ℝ) :
    HasDerivAt (stepTransientResp lam₁ lam₂)
      ((lam₁ - lam₂)⁻¹ ^ 2 *
        (-lam₂ * Real.exp (-lam₂ * t) +
          (lam₂ - lam₁ * (lam₂ - lam₁) * t) * Real.exp (-lam₁ * t))) t := by
  unfold stepTransientResp
  have hd2 : HasDerivAt (fun s ↦ Real.exp (-lam₂ * s)) (Real.exp (-lam₂ * t) * (-lam₂)) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-lam₂)).exp
  have hd1 : HasDerivAt (fun s ↦ Real.exp (-lam₁ * s)) (Real.exp (-lam₁ * t) * (-lam₁)) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-lam₁)).exp
  have hlin : HasDerivAt (fun s ↦ 1 - (lam₂ - lam₁) * s) (-(lam₂ - lam₁)) t := by
    simpa only [sub_eq_add_neg, neg_mul, mul_one, zero_add] using
      ((hasDerivAt_id' t).const_mul (-(lam₂ - lam₁))).const_add (1 : ℝ)
  exact ((hd2.sub (hlin.mul hd1)).const_mul ((lam₁ - lam₂)⁻¹ ^ 2)).congr_deriv (by ring)

private theorem deriv_stepTransientResp_eq (lam₁ lam₂ t : ℝ) :
    deriv (stepTransientResp lam₁ lam₂) t =
      (lam₁ - lam₂)⁻¹ ^ 2 *
        (-lam₂ * Real.exp (-lam₂ * t) +
          (lam₂ - lam₁ * (lam₂ - lam₁) * t) * Real.exp (-lam₁ * t)) :=
  (hasDerivAt_stepTransientResp lam₁ lam₂ t).deriv

/-- Zero initial velocity $y'(0) = 0$. -/
@[simp]
theorem deriv_stepTransientResp_zero (lam₁ lam₂ : ℝ) :
    deriv (stepTransientResp lam₁ lam₂) 0 = 0 := by
  rw [deriv_stepTransientResp_eq]
  simp only [mul_zero, Real.exp_zero, mul_one, sub_zero, neg_add_cancel]

/-- Second time derivative of `stepTransientResp lam₁ lam₂`. -/
theorem hasDerivAt_deriv_stepTransientResp (lam₁ lam₂ t : ℝ) :
    HasDerivAt (deriv (stepTransientResp lam₁ lam₂))
      ((lam₁ - lam₂)⁻¹ ^ 2 *
        (lam₂ ^ 2 * Real.exp (-lam₂ * t) +
          (-lam₁ * (2 * lam₂ - lam₁) + lam₁ ^ 2 * (lam₂ - lam₁) * t) *
            Real.exp (-lam₁ * t))) t := by
  rw [show deriv (stepTransientResp lam₁ lam₂) = fun s ↦ (lam₁ - lam₂)⁻¹ ^ 2 *
      (-lam₂ * Real.exp (-lam₂ * s) + (lam₂ - lam₁ * (lam₂ - lam₁) * s) * Real.exp (-lam₁ * s))
    from funext (deriv_stepTransientResp_eq lam₁ lam₂)]
  have hd2 : HasDerivAt (fun s ↦ Real.exp (-lam₂ * s)) (Real.exp (-lam₂ * t) * (-lam₂)) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-lam₂)).exp
  have hd1 : HasDerivAt (fun s ↦ Real.exp (-lam₁ * s)) (Real.exp (-lam₁ * t) * (-lam₁)) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-lam₁)).exp
  have hlin : HasDerivAt (fun s ↦ lam₂ - lam₁ * (lam₂ - lam₁) * s)
      (-(lam₁ * (lam₂ - lam₁))) t := by
    simpa only [sub_eq_add_neg, neg_mul, mul_one, zero_add] using
      ((hasDerivAt_id' t).const_mul (-(lam₁ * (lam₂ - lam₁)))).const_add lam₂
  exact (((hd2.const_mul (-lam₂)).add (hlin.mul hd1)).const_mul
    ((lam₁ - lam₂)⁻¹ ^ 2)).congr_deriv (by ring)

private theorem deriv2_stepTransientResp_eq (lam₁ lam₂ t : ℝ) :
    deriv (deriv (stepTransientResp lam₁ lam₂)) t =
      (lam₁ - lam₂)⁻¹ ^ 2 *
        (lam₂ ^ 2 * Real.exp (-lam₂ * t) +
          (-lam₁ * (2 * lam₂ - lam₁) + lam₁ ^ 2 * (lam₂ - lam₁) * t) *
            Real.exp (-lam₁ * t)) :=
  (hasDerivAt_deriv_stepTransientResp lam₁ lam₂ t).deriv

/-- Unit initial acceleration $y''(0) = 1$ whenever $\lambda_1 \neq \lambda_2$. -/
theorem deriv2_stepTransientResp_zero {lam₁ lam₂ : ℝ} (hne : lam₁ ≠ lam₂) :
    deriv (deriv (stepTransientResp lam₁ lam₂)) 0 = 1 := by
  rw [deriv2_stepTransientResp_eq]
  simp only [mul_zero, Real.exp_zero, mul_one, add_zero]
  have hsub : lam₁ - lam₂ ≠ 0 := sub_ne_zero.mpr hne
  have hsq : lam₂ ^ 2 + -lam₁ * (2 * lam₂ - lam₁) = (lam₁ - lam₂) ^ 2 := by ring
  rw [hsq]; field_simp [hsub]

private theorem deriv3_stepTransientResp_eq (lam₁ lam₂ t : ℝ) :
    deriv (deriv (deriv (stepTransientResp lam₁ lam₂))) t =
      (lam₁ - lam₂)⁻¹ ^ 2 *
        (-lam₂ ^ 3 * Real.exp (-lam₂ * t) +
          (lam₁ ^ 2 * (3 * lam₂ - 2 * lam₁) - lam₁ ^ 3 * (lam₂ - lam₁) * t) *
            Real.exp (-lam₁ * t)) := by
  rw [show deriv (deriv (stepTransientResp lam₁ lam₂)) = fun s ↦ (lam₁ - lam₂)⁻¹ ^ 2 *
      (lam₂ ^ 2 * Real.exp (-lam₂ * s) +
        (-lam₁ * (2 * lam₂ - lam₁) + lam₁ ^ 2 * (lam₂ - lam₁) * s) * Real.exp (-lam₁ * s))
    from funext (deriv2_stepTransientResp_eq lam₁ lam₂)]
  have hd2 : HasDerivAt (fun s ↦ Real.exp (-lam₂ * s)) (Real.exp (-lam₂ * t) * (-lam₂)) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-lam₂)).exp
  have hd1 : HasDerivAt (fun s ↦ Real.exp (-lam₁ * s)) (Real.exp (-lam₁ * t) * (-lam₁)) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-lam₁)).exp
  have hlin : HasDerivAt (fun s ↦ -lam₁ * (2 * lam₂ - lam₁) + lam₁ ^ 2 * (lam₂ - lam₁) * s)
      (lam₁ ^ 2 * (lam₂ - lam₁)) t := by
    simpa only [mul_one, zero_add] using
      ((hasDerivAt_id' t).const_mul (lam₁ ^ 2 * (lam₂ - lam₁))).const_add
        (-lam₁ * (2 * lam₂ - lam₁))
  exact (((hd2.const_mul (lam₂ ^ 2)).add (hlin.mul hd1)).const_mul
    ((lam₁ - lam₂)⁻¹ ^ 2)).congr_deriv (by ring) |>.deriv

/-- Third-order homogeneous ODE satisfied by `stepTransientResp lam₁ lam₂`:
$y'''(t) + (2\lambda_1 + \lambda_2) y''(t) + (\lambda_1^2 + 2\lambda_1\lambda_2) y'(t) +
(\lambda_1^2 \lambda_2) y(t) = 0$. -/
theorem stepTransientResp_ode (lam₁ lam₂ t : ℝ) :
    deriv (deriv (deriv (stepTransientResp lam₁ lam₂))) t +
      (2 * lam₁ + lam₂) * deriv (deriv (stepTransientResp lam₁ lam₂)) t +
      (lam₁ ^ 2 + 2 * lam₁ * lam₂) * deriv (stepTransientResp lam₁ lam₂) t +
      (lam₁ ^ 2 * lam₂) * stepTransientResp lam₁ lam₂ t = 0 := by
  rw [deriv3_stepTransientResp_eq, deriv2_stepTransientResp_eq, deriv_stepTransientResp_eq,
    stepTransientResp_def]; ring

/-- Convolution integral $y(t) = \int_0^t \tau e^{-\lambda_1 \tau}
e^{-\lambda_2 (t - \tau)} \, d\tau$ for $\lambda_1 \neq \lambda_2$. -/
theorem stepTransientResp_eq_integral {lam₁ lam₂ : ℝ} (hne : lam₁ ≠ lam₂) (t : ℝ) :
    stepTransientResp lam₁ lam₂ t =
      ∫ τ in (0 : ℝ)..t, τ * Real.exp (-lam₁ * τ) * Real.exp (-lam₂ * (t - τ)) := by
  set δ : ℝ := lam₂ - lam₁
  have hδ : δ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hrew : (fun τ : ℝ ↦ τ * Real.exp (-lam₁ * τ) * Real.exp (-lam₂ * (t - τ))) =
      fun τ : ℝ ↦ Real.exp (-lam₂ * t) * (τ * Real.exp (δ * τ)) := by
    funext τ
    have hexp : Real.exp (-lam₁ * τ) * Real.exp (-lam₂ * (t - τ)) =
        Real.exp (-lam₂ * t) * Real.exp (δ * τ) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [δ]; ring
    calc τ * Real.exp (-lam₁ * τ) * Real.exp (-lam₂ * (t - τ))
        = τ * (Real.exp (-lam₁ * τ) * Real.exp (-lam₂ * (t - τ))) := by ring
      _ = τ * (Real.exp (-lam₂ * t) * Real.exp (δ * τ)) := by rw [hexp]
      _ = Real.exp (-lam₂ * t) * (τ * Real.exp (δ * τ)) := by ring
  rw [hrew, intervalIntegral.integral_const_mul]
  let F : ℝ → ℝ := fun τ ↦ (δ⁻¹ * τ - δ⁻¹ ^ 2) * Real.exp (δ * τ)
  have hF_deriv : ∀ τ ∈ Set.uIcc (0 : ℝ) t, HasDerivAt F (τ * Real.exp (δ * τ)) τ := by
    intro τ _
    have hexp : HasDerivAt (fun s ↦ Real.exp (δ * s)) (Real.exp (δ * τ) * δ) τ := by
      simpa only [mul_one] using ((hasDerivAt_id' τ).const_mul δ).exp
    have hlin : HasDerivAt (fun s ↦ δ⁻¹ * s - δ⁻¹ ^ 2) δ⁻¹ τ := by
      simpa only [sub_eq_add_neg, add_comm, mul_one, zero_add] using
        ((hasDerivAt_id' τ).const_mul δ⁻¹).const_add (-(δ⁻¹ ^ 2))
    refine (hlin.mul hexp).congr_deriv ?_
    have : δ⁻¹ * δ = 1 := inv_mul_cancel₀ hδ
    calc δ⁻¹ * Real.exp (δ * τ) + (δ⁻¹ * τ - δ⁻¹ ^ 2) * (Real.exp (δ * τ) * δ)
        = (δ⁻¹ + (δ⁻¹ * δ) * τ - δ⁻¹ * (δ⁻¹ * δ)) * Real.exp (δ * τ) := by ring
      _ = τ * Real.exp (δ * τ) := by rw [this]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (Continuous.intervalIntegrable (by fun_prop) 0 t)]
  dsimp only [F]
  simp only [mul_zero, zero_sub, Real.exp_zero, mul_one, sub_neg_eq_add]
  rw [stepTransientResp_def, mul_add, ← mul_assoc, mul_right_comm (Real.exp (-lam₂ * t)),
    ← Real.exp_add]
  have hexp_arg : -lam₂ * t + δ * t = -lam₁ * t := by dsimp only [δ]; ring
  have hinv_sq : (lam₁ - lam₂)⁻¹ ^ 2 = δ⁻¹ ^ 2 := by
    rw [show lam₁ - lam₂ = -δ by dsimp only [δ]; ring, inv_neg, neg_sq]
  rw [hexp_arg, hinv_sq]; dsimp only [δ]; field_simp [hδ]; ring

/-- Strict positivity $y(t) > 0$ for all $t > 0$ when $\lambda_1 \neq \lambda_2$. -/
theorem stepTransientResp_pos {lam₁ lam₂ t : ℝ} (hne : lam₁ ≠ lam₂) (ht : 0 < t) :
    0 < stepTransientResp lam₁ lam₂ t := by
  rw [stepTransientResp_eq_integral hne t]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (Continuous.intervalIntegrable (by fun_prop) 0 t) (fun τ hτ ↦ ?_) ht
  exact mul_pos (mul_pos hτ.1 (Real.exp_pos _)) (Real.exp_pos _)

/-- **Transient reduction in $\Omega$ (Section 3.2, lines 599–602)**: for fixed $\lambda_1 > 0$
and $\Omega_1 < \Omega_2$ (distinct from $\lambda_1^3$), increasing $\Omega$ strictly decreases
$y(t)$ at every $t > 0$. -/
theorem stepTransientRespOmega_strictAnti {lam₁ Ω₁ Ω₂ t : ℝ} (hlam₁ : 0 < lam₁)
    (hΩ₁₂ : Ω₁ < Ω₂) (hne₁ : Ω₁ ≠ lam₁ ^ 3) (hne₂ : Ω₂ ≠ lam₁ ^ 3) (ht : 0 < t) :
    stepTransientRespOmega lam₁ Ω₂ t < stepTransientRespOmega lam₁ Ω₁ t := by
  set lam₂₁ : ℝ := Ω₁ / lam₁ ^ 2
  set lam₂₂ : ℝ := Ω₂ / lam₁ ^ 2
  have hΩ₁_eq : Ω₁ = lam₁ ^ 2 * lam₂₁ := by dsimp only [lam₂₁]; field_simp [hlam₁.ne']
  have hΩ₂_eq : Ω₂ = lam₁ ^ 2 * lam₂₂ := by dsimp only [lam₂₂]; field_simp [hlam₁.ne']
  have hne₂₁ : lam₁ ≠ lam₂₁ := fun h ↦ hne₁ (by rw [hΩ₁_eq, ← h]; ring)
  have hne₂₂ : lam₁ ≠ lam₂₂ := fun h ↦ hne₂ (by rw [hΩ₂_eq, ← h]; ring)
  have hlam₂_lt : lam₂₁ < lam₂₂ := div_lt_div_of_pos_right hΩ₁₂ (sq_pos_of_pos hlam₁)
  rw [stepTransientRespOmega_eq_stepTransientResp hlam₁.ne' hΩ₁_eq,
    stepTransientRespOmega_eq_stepTransientResp hlam₁.ne' hΩ₂_eq,
    stepTransientResp_eq_integral hne₂₁ t, stepTransientResp_eq_integral hne₂₂ t]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt ht
    (by fun_prop : Continuous fun τ : ℝ ↦
      τ * Real.exp (-lam₁ * τ) * Real.exp (-lam₂₂ * (t - τ))).continuousOn
    (by fun_prop : Continuous fun τ : ℝ ↦
      τ * Real.exp (-lam₁ * τ) * Real.exp (-lam₂₁ * (t - τ))).continuousOn
    (fun τ hτ ↦ mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [sub_nonneg.mpr hτ.2]))
      (mul_nonneg hτ.1.le (Real.exp_pos _).le))
    ⟨t / 2, ⟨by linarith, by linarith⟩,
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith [half_pos ht]))
        (mul_pos (half_pos ht) (Real.exp_pos _))⟩

end StepTransientResponse

/-! ### 3. Numerical Example and Section 4 Table 1 Parameter Verification -/

section NumericalAndExperimentalVerification

/-- Hurwitz stability of `pidMatrix 60 1100 3000` (Section 3.2, line 618). -/
theorem numExample_hurwitz : (pidMatrix 60 1100 3000).IsHurwitzStable := by
  rw [isHurwitzStable_pidMatrix_iff (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- Pole placement $\lambda^* \in \{-10, -20, -30\}$ at $2c = 6000$ (Section 3.2, line 623). -/
theorem numExample_poles_2c :
    (Polynomial.X + Polynomial.C (10 : ℝ)) * (Polynomial.X + Polynomial.C 20) *
        (Polynomial.X + Polynomial.C 30) =
      Polynomial.X ^ 3 + Polynomial.C 60 * Polynomial.X ^ 2 +
        Polynomial.C 1100 * Polynomial.X + Polynomial.C 6000 := by
  simp only [map_ofNat]; ring

/-- Circle-criterion frequency inequality (eq. (3.1.3)) for $(a, b, c) = (60, 1100, 3000)$
across $0 \le d \le 3$ (Section 3.2, lines 627–630). -/
theorem numExample_circleCond_d_le_three {d : ℝ} (hd0 : 0 ≤ d) (hd3 : d ≤ 3) :
    ∀ ω : ℝ, -1 < (3000 ^ 2 * d - 60 * 3000 * d * ω ^ 2) /
      ((1100 * ω - ω ^ 3) ^ 2 + (3000 - 60 * ω ^ 2) ^ 2) := by
  intro ω
  have hD_pos : 0 < (1100 * ω - ω ^ 3) ^ 2 + (3000 - 60 * ω ^ 2) ^ 2 := by
    rw [show (1100 * ω - ω ^ 3) ^ 2 + (3000 - 60 * ω ^ 2) ^ 2 =
      (ω ^ 3) ^ 2 + 1400 * (ω ^ 2) ^ 2 + 850000 * ω ^ 2 + 9000000 by ring]
    nlinarith [sq_nonneg ω, sq_nonneg (ω ^ 2), sq_nonneg (ω ^ 3)]
  rw [lt_div_iff₀ hD_pos]
  have hpos : 0 < ((1100 * ω - ω ^ 3) ^ 2 + (3000 - 60 * ω ^ 2) ^ 2) +
      (3000 ^ 2 * d - 60 * 3000 * d * ω ^ 2) := by
    rw [show ((1100 * ω - ω ^ 3) ^ 2 + (3000 - 60 * ω ^ 2) ^ 2) +
        (3000 ^ 2 * d - 60 * 3000 * d * ω ^ 2) =
        (ω ^ 3) ^ 2 + 1400 * (ω ^ 2) ^ 2 + (850000 - 180000 * d) * ω ^ 2 +
          (9000000 + 9000000 * d) by ring]
    nlinarith [sq_nonneg ω, sq_nonneg (ω ^ 2), sq_nonneg (ω ^ 3)]
  linarith

/-- Hurwitz stability of Table 1 normalized PID gains $(a^*, b^*, c^*) = (10, 1000, 5000)$
(Section 4, Table 1, lines 737–739). -/
theorem table1_nlPid_hurwitz : (pidMatrix 10 1000 5000).IsHurwitzStable := by
  rw [isHurwitzStable_pidMatrix_iff (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- Subcritical 3rd-order circle-criterion verification for $(a, b, c) = (10, 1000, 5000)$ and
$0 \le d \le 97 / 100$. -/
theorem table1_nlPid_circleCond_subcrit {d : ℝ} (hd0 : 0 ≤ d) (hd97 : d ≤ 97 / 100) :
    ∀ ω : ℝ, -1 < (5000 ^ 2 * d - 10 * 5000 * d * ω ^ 2) /
      ((1000 * ω - ω ^ 3) ^ 2 + (5000 - 10 * ω ^ 2) ^ 2) := by
  intro ω
  have hD_pos : 0 < (1000 * ω - ω ^ 3) ^ 2 + (5000 - 10 * ω ^ 2) ^ 2 := by
    rw [show (1000 * ω - ω ^ 3) ^ 2 + (5000 - 10 * ω ^ 2) ^ 2 =
      ω ^ 2 * (1000 - ω ^ 2) ^ 2 + (5000 - 10 * ω ^ 2) ^ 2 by ring]
    by_contra hle; push Not at hle
    have h1 : 0 ≤ ω ^ 2 * (1000 - ω ^ 2) ^ 2 := by positivity
    have h2 : 0 ≤ (5000 - 10 * ω ^ 2) ^ 2 := sq_nonneg _
    have h2z : 5000 - 10 * ω ^ 2 = 0 := sq_eq_zero_iff.mp (by linarith)
    have h1z : ω ^ 2 * (1000 - ω ^ 2) ^ 2 = 0 := by linarith
    rw [show ω ^ 2 = 500 by linarith] at h1z; norm_num at h1z
  rw [lt_div_iff₀ hD_pos]
  rcases le_or_gt (ω ^ 2) 500 with hle | hgt
  · have : 0 ≤ 5000 ^ 2 * d - 10 * 5000 * d * ω ^ 2 := by
      rw [show 5000 ^ 2 * d - 10 * 5000 * d * ω ^ 2 = 50000 * d * (500 - ω ^ 2) by ring]
      nlinarith
    linarith
  · have h97 : 0 < ((1000 * ω - ω ^ 3) ^ 2 + (5000 - 10 * ω ^ 2) ^ 2) +
        (5000 ^ 2 * (97 / 100 : ℝ) - 10 * 5000 * (97 / 100 : ℝ) * ω ^ 2) := by
      rw [show ((1000 * ω - ω ^ 3) ^ 2 + (5000 - 10 * ω ^ 2) ^ 2) +
          (5000 ^ 2 * (97 / 100 : ℝ) - 10 * 5000 * (97 / 100 : ℝ) * ω ^ 2) =
          ω ^ 2 * (ω ^ 2 - 976) ^ 2 + 52 * (ω ^ 2 - 972) ^ 2 + 12 * ω ^ 2 + 121232 by ring]
      nlinarith [sq_nonneg ω, sq_nonneg (ω ^ 2 - 976), sq_nonneg (ω ^ 2 - 972)]
    have hsum : 0 < ((1000 * ω - ω ^ 3) ^ 2 + (5000 - 10 * ω ^ 2) ^ 2) +
        (5000 ^ 2 * d - 10 * 5000 * d * ω ^ 2) := by
      rw [show ((1000 * ω - ω ^ 3) ^ 2 + (5000 - 10 * ω ^ 2) ^ 2) +
          (5000 ^ 2 * d - 10 * 5000 * d * ω ^ 2) =
          (((1000 * ω - ω ^ 3) ^ 2 + (5000 - 10 * ω ^ 2) ^ 2) +
            (5000 ^ 2 * (97 / 100 : ℝ) - 10 * 5000 * (97 / 100 : ℝ) * ω ^ 2)) +
          50000 * (97 / 100 - d) * (ω ^ 2 - 500) by ring]
      nlinarith
    linarith

/-- Violation of the unscaled 3rd-order circle inequality at $(a, b, c, d) = (10, 1000, 5000, 1)$
near resonance ($\omega = 781 / 25$). -/
theorem table1_nlPid_unscaled_circleCond_violated :
    ∃ ω : ℝ, (5000 ^ 2 * 1 - 10 * 5000 * 1 * ω ^ 2) /
      ((1000 * ω - ω ^ 3) ^ 2 + (5000 - 10 * ω ^ 2) ^ 2) < -1 :=
  ⟨781 / 25, by norm_num⟩

end NumericalAndExperimentalVerification

/-! ### 4. Extension by Actuator Dynamics -/

section ActuatorDynamicsExtension

/-- Extended plant transfer function $G_{\mathrm{ext}}(s) = F(s) / s^2$ (eqs. (3.3.1)–(3.3.2)). -/
def actuatorExtendedPlantTF (F : ℂ → ℂ) (s : ℂ) : ℂ := F s / s ^ 2

/-- Definitional expansion of `actuatorExtendedPlantTF`. -/
theorem actuatorExtendedPlantTF_def (F : ℂ → ℂ) (s : ℂ) :
    actuatorExtendedPlantTF F s = F s / s ^ 2 := by
  delta actuatorExtendedPlantTF; rfl

/-- Exact closed-loop input-to-integral-output transfer function
$F(s) / \bigl(s^3 + F(s)(a s^2 + b s + c)\bigr)$ of the actuator-extended plant
(Section 3.3, eqs. (3.3.1)–(3.3.3)). -/
def actuatorLoopTF_exact (F : ℂ → ℂ) (a b c : ℝ) (s : ℂ) : ℂ :=
  F s / (s ^ 3 + F s * ((a : ℂ) * s ^ 2 + (b : ℂ) * s + (c : ℂ)))

/-- Definitional expansion of `actuatorLoopTF_exact`. -/
theorem actuatorLoopTF_exact_def (F : ℂ → ℂ) (a b c : ℝ) (s : ℂ) :
    actuatorLoopTF_exact F a b c s =
      F s / (s ^ 3 + F s * ((a : ℂ) * s ^ 2 + (b : ℂ) * s + (c : ℂ))) := by
  delta actuatorLoopTF_exact; rfl

/-- Feedback interconnection identity $(G_{\mathrm{ext}}(s) / s) / (1 + C(s) G_{\mathrm{ext}}(s)) =
F(s) / \bigl(s^3 + F(s)(a s^2 + b s + c)\bigr)$ away from $s = 0$. -/
theorem actuatorLoopTF_eq_feedback (F : ℂ → ℂ) (a b c : ℝ) {s : ℂ} (hs : s ≠ 0) :
    (actuatorExtendedPlantTF F s / s) /
        (1 + frozenPidTF a b c s * actuatorExtendedPlantTF F s) =
      actuatorLoopTF_exact F a b c s := by
  rw [actuatorExtendedPlantTF_def, frozenPidTF_def, actuatorLoopTF_exact_def]
  have h1 : 1 + ((a : ℂ) * s ^ 2 + (b : ℂ) * s + (c : ℂ)) / s * (F s / s ^ 2) =
      (s ^ 3 + F s * ((a : ℂ) * s ^ 2 + (b : ℂ) * s + (c : ℂ))) / s ^ 3 := by
    field_simp [hs]
  rw [h1]; field_simp [hs]

/-- Ideal unit-gain actuator $F(s) = 1$ satisfies $s \cdot H(s) = S_{\sigma y}(s)$. -/
theorem mul_actuatorLoopTF_exact_one (a b c : ℝ) (s : ℂ) :
    s * actuatorLoopTF_exact (fun _ ↦ 1) a b c s = disturbanceOutputTF a b c s := by
  simp only [actuatorLoopTF_exact_def, disturbanceOutputTF_def, mul_one_div, one_mul, add_assoc]

/-- First-order actuator transfer function $F(s) = \kappa / (\mu s + 1)$ (Section 3.3,
line 703). -/
def firstOrderActuatorTF (κ μ : ℝ) (s : ℂ) : ℂ :=
  (κ : ℂ) / ((μ : ℂ) * s + 1)

/-- Definitional expansion of `firstOrderActuatorTF`. -/
theorem firstOrderActuatorTF_def (κ μ : ℝ) (s : ℂ) :
    firstOrderActuatorTF κ μ s = (κ : ℂ) / ((μ : ℂ) * s + 1) := by
  delta firstOrderActuatorTF; rfl

/-- Steady-state DC gain $F(0) = \kappa$ of the first-order actuator (Section 3.3, lines 673,
703). -/
@[simp]
theorem firstOrderActuatorTF_zero (κ μ : ℝ) : firstOrderActuatorTF κ μ 0 = (κ : ℂ) := by
  simp [firstOrderActuatorTF_def]

/-- Fourth-order closed-loop transfer function for $F(s) = \kappa / (\mu s + 1)$ when
$\mu s + 1 \neq 0$. -/
theorem actuatorLoopTF_exact_firstOrder {κ μ a b c : ℝ} {s : ℂ} (hact : (μ : ℂ) * s + 1 ≠ 0) :
    actuatorLoopTF_exact (firstOrderActuatorTF κ μ) a b c s =
      (κ : ℂ) / (((μ : ℂ) * s + 1) * s ^ 3 +
        (κ : ℂ) * ((a : ℂ) * s ^ 2 + (b : ℂ) * s + (c : ℂ))) := by
  rw [actuatorLoopTF_exact_def, firstOrderActuatorTF_def]
  field_simp [hact]

end ActuatorDynamicsExtension

end

end Papers.arxiv_2404_02502
