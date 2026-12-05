module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ticao Zhang, Dennis Hui, Mehrnaz Afshang,
   Mohammad Mozaffari, "Towards Green Communication: Soft Decoding Scheme for OOK Signals in
   Zero-Energy Devices", arXiv:2405.01785 (v1), https://arxiv.org/abs/2405.01785v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2405_01785.SystemModel
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Phase-Marginalized Likelihoods and Exact LLR Computation (Section II-B)

This module formalizes Section II-B (`\subsection{LLR Computation}`, Equations (1)–(5), and
Theorem 1 `\label{Thm_LLR_exact}`) of
Ticao Zhang, Dennis Hui, Mehrnaz Afshang, and Mohammad Mozaffari,
*Towards Green Communication: Soft Decoding Scheme for OOK Signals in Zero-Energy Devices*,
`arXiv:2405.01785v1`.

## Mathematical overview

1. **Single-sample phase-marginalized planar likelihoods (Equations (2)–(3))**:
   - Under uniformly distributed transmitter and receiver phases $\theta, \phi \in [0, 2\pi]$ with
     density $f(\theta) = f(\phi) = \frac{1}{2\pi}$ (`uniformPhaseDensity`) and complex Gaussian
     noise variance $\sigma^2 > 0$, the single-sample phase-marginalized complex-plane density
     `sampleAmplitudeLikelihood σ h a r` satisfies the factored Equation (2) at
     $a = 1$ (`sampleAmplitudeLikelihood_one_eq_factored`) and closed-form Equation (3) at $a =
     0$ (`sampleAmplitudeLikelihood_zero_eq`). As established in
     `Papers/arxiv_2405_01785/ChannelLaw.lean`, Equations (2)–(3) give the 2D complex-plane density
     (omitting the polar Jacobian $2\pi\|r\|$ of the 1D Rician/Rayleigh amplitude PDF), while the
     identical $2\pi\|r\|$ factors cancel in the Manchester likelihood ratio so Theorem 1 holds
     verbatim.
   - Substituting $u = \theta + \alpha - \phi$ ($\alpha = \arg h$) evaluates the inner phase
     integral to $2\pi I_0\left(\frac{2\|r\|\|h\|}{\sigma^2}\right)$ (`integral_exp_mul_cos_sub`)
     on the canonical modified Bessel carrier `Real.besselI 0`, and the double phase integral to
     $I_0\left(\frac{2\|r\|\|h\|}{\sigma^2}\right)$ (`doubleIntegral_phaseInteractionKernel`).

2. **Joint Manchester bit-period likelihoods and Theorem 1**:
   - Over all $2T$ samples of a Manchester bit period, the joint conditional likelihood
     `bitPeriodLikelihood` factors into first-half and second-half products for $b_i = 1$
     (`bitPeriodLikelihood_true_eq`) and $b_i = 0$ (`bitPeriodLikelihood_false_eq`).
   - Under equal priors $P(b_i = 1) = P(b_i = 0) = 1/2$, the balanced Manchester transitions cancel
     both the baseline noise factors $\frac{1}{\pi\sigma^2}\exp(-\|r_i(t)\|^2/\sigma^2)$ and the
     fading energy factors $\exp(-T\|h_i\|^2/\sigma^2)$, proving Theorem 1
     (`posteriorLLR_half_eq_exactLLR`, `log_bitPeriodLikelihood_ratio_eq_exactLLR`).

## Main declarations

* `Papers.arxiv_2405_01785.uniformPhaseDensity`,
  `Papers.arxiv_2405_01785.phaseInteractionKernel`,
  `Papers.arxiv_2405_01785.norm_polar_sub_sq`,
  `Papers.arxiv_2405_01785.sampleAmplitudeLikelihood`,
  `Papers.arxiv_2405_01785.sampleAmplitudeLikelihood_one_eq_factored`,
  `Papers.arxiv_2405_01785.sampleAmplitudeLikelihood_zero_eq`,
  `Papers.arxiv_2405_01785.integral_exp_mul_cos_sub`,
  `Papers.arxiv_2405_01785.doubleIntegral_phaseInteractionKernel`,
  `Papers.arxiv_2405_01785.sampleAmplitudeLikelihood_one_eq_besselI`: Equations (2) and (3) and
  the phase-integral Bessel evaluation.
* `Papers.arxiv_2405_01785.bitPeriodLikelihood`,
  `Papers.arxiv_2405_01785.bitPeriodLikelihood_true_eq`,
  `Papers.arxiv_2405_01785.bitPeriodLikelihood_false_eq`,
  `Papers.arxiv_2405_01785.bitPosterior`,
  `Papers.arxiv_2405_01785.posteriorLLR`,
  `Papers.arxiv_2405_01785.exactLLR`,
  `Papers.arxiv_2405_01785.posteriorLLR_half_eq_log_doubleIntegral`,
  `Papers.arxiv_2405_01785.posteriorLLR_half_eq_exactLLR`,
  `Papers.arxiv_2405_01785.log_bitPeriodLikelihood_ratio_eq_exactLLR`: Bayes posterior LLR,
  joint Manchester bit-period likelihood factorizations, and Theorem 1.

## Source correspondence

* `main.tex` (`arXiv:2405.01785v1`):
  - Section II-B, Equation (1), lines 183–218: `bitPosterior`, `posteriorLLR`,
    `bitPeriodLikelihood`, `bitPeriodLikelihood_true_eq`, `bitPeriodLikelihood_false_eq`.
  - Section II-B, Equation (2), lines 223–230: `phaseInteractionKernel`,
    `sampleAmplitudeLikelihood_one_eq_factored`, `sampleAmplitudeLikelihood_one_eq_besselI`.
  - Section II-B, Equation (3), lines 233–238:
    `sampleAmplitudeLikelihood_zero_eq`.
  - Section II-B, Theorem 1, Equation (4),
    Equation (5), lines 242–270: `exactLLR`, `integral_exp_mul_cos_sub`,
    `doubleIntegral_phaseInteractionKernel`, `posteriorLLR_half_eq_log_doubleIntegral`,
    `posteriorLLR_half_eq_exactLLR`, `log_bitPeriodLikelihood_ratio_eq_exactLLR`.

## Formalization notes

Equations (2)–(3) (`main.tex:221-238`) omit the polar-coordinate Jacobian factor $2\pi\|r\|$ when
described as 1D amplitude PDFs; see `Papers/arxiv_2405_01785/ChannelLaw.lean` and
`Papers/arxiv_2405_01785/README.md` (`## Formalization Notes`) for the exact 1D Rician/Rayleigh
density repair and Radon–Nikodym proof of Theorem 1.
-/

@[expose] public section

namespace Papers.arxiv_2405_01785

open MeasureTheory Complex

noncomputable section

/-! ### Phase-Marginalized Single-Sample Likelihoods and Bessel Integral Evaluation -/

/-- Uniform phase density value $f(\theta) = \frac{1}{2\pi}$ on $[0, 2\pi]$
(Section II-B, line 221). -/
def uniformPhaseDensity : ℝ :=
  1 / (2 * Real.pi)

theorem uniformPhaseDensity_def :
    uniformPhaseDensity = 1 / (2 * Real.pi) := rfl

/-- The uniform phase density integrates to `1` over $[0, 2\pi]$. -/
theorem integral_uniformPhaseDensity :
    ∫ _ in (0 : ℝ)..(2 * Real.pi), uniformPhaseDensity = 1 := by
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, uniformPhaseDensity_def]
  exact mul_one_div_cancel (by positivity)

/-- Phase-interaction kernel
$g(\theta, \phi) = \exp\left(\frac{2 \|r\| \|h\| \cos(\phi - \theta - \alpha)}{\sigma^2}\right)$
from Equation (2) (`\label{eq:p1}`, line 229). -/
def phaseInteractionKernel (σ : ℝ) (r h : ℂ) (α θ φ : ℝ) : ℝ :=
  Real.exp (2 * ‖r‖ * ‖h‖ * Real.cos (φ - θ - α) / σ ^ 2)

/-- Polar norm-squared expansion for the difference of two complex numbers in polar form:
$\|R e^{j\phi} - a h e^{j\theta}\|^2
= R^2 + a^2 \|h\|^2 - 2 a R \|h\| \cos(\phi - \theta - \arg h)$. -/
theorem norm_polar_sub_sq (R a : ℝ) (h : ℂ) (φ θ : ℝ) :
    ‖(R : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) -
        h * (a : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 =
      R ^ 2 + a ^ 2 * ‖h‖ ^ 2 - 2 * a * R * ‖h‖ * Real.cos (φ - θ - h.arg) := by
  let α : ℝ := h.arg
  have hh : h = (‖h‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I h).symm
  have hw : h * (a : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) =
      ((a * ‖h‖ : ℝ) : ℂ) * Complex.exp (((θ + α : ℝ) : ℂ) * Complex.I) := by
    nth_rw 1 [hh]
    push_cast
    rw [show (‖h‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) * (a : ℂ) *
          Complex.exp ((θ : ℂ) * Complex.I) =
        (a : ℂ) * (‖h‖ : ℂ) *
          (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((α : ℂ) * Complex.I)) by ring,
      ← Complex.exp_add]
    ring_nf
  rw [hw, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hcos : Real.cos (φ - θ - α) =
      Real.cos φ * Real.cos (θ + α) + Real.sin φ * Real.sin (θ + α) := by
    rw [show φ - θ - α = φ - (θ + α) by ring, Real.cos_sub]
  have h1 : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have h2 : Real.cos (θ + α) ^ 2 + Real.sin (θ + α) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ + α)
  rw [hcos]
  linear_combination (R ^ 2) * h1 + (a ^ 2 * ‖h‖ ^ 2) * h2

/-- Single-sample conditional amplitude likelihood $P(|r_i(t)| \mid \bar{x} = a, h_i)$ obtained by
marginalizing the complex Gaussian channel density over uniformly distributed receiver and
transmitter phases $\phi, \theta \in [0, 2\pi]$ (Section II-B, Equations (2)–(3), lines 223–238). -/
def sampleAmplitudeLikelihood (σ : ℝ) (h : ℂ) (a : ℝ) (r : ℂ) : ℝ :=
  ∫ φ in (0 : ℝ)..(2 * Real.pi),
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (1 / (Real.pi * σ ^ 2)) *
        Real.exp (-‖(‖r‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) -
            h * (a : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 / σ ^ 2) *
        uniformPhaseDensity * uniformPhaseDensity

/-- Factored form of the active-chip ($a = 1$) conditional amplitude likelihood from Equation (2)
(`\label{eq:p1}`, lines 224–227):
$P(|r| \mid \bar{x} = 1, h) =
\frac{1}{\pi\sigma^2} \exp\left(-\frac{\|r\|^2 + \|h\|^2}{\sigma^2}\right)
\int_0^{2\pi}\int_0^{2\pi} g(\theta, \phi) f(\phi) f(\theta) \, d\theta \, d\phi$. -/
theorem sampleAmplitudeLikelihood_one_eq_factored (σ : ℝ) (h r : ℂ) :
    sampleAmplitudeLikelihood σ h 1 r =
      (1 / (Real.pi * σ ^ 2)) * Real.exp (-(‖r‖ ^ 2 + ‖h‖ ^ 2) / σ ^ 2) *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            phaseInteractionKernel σ r h h.arg θ φ *
              uniformPhaseDensity * uniformPhaseDensity := by
  unfold sampleAmplitudeLikelihood
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hnorm := norm_polar_sub_sq ‖r‖ 1 h φ θ
  rw [one_pow, one_mul, mul_one] at hnorm
  have hexp :
      -‖(‖r‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) -
          h * ((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 / σ ^ 2 =
        -(‖r‖ ^ 2 + ‖h‖ ^ 2) / σ ^ 2 +
          2 * ‖r‖ * ‖h‖ * Real.cos (φ - θ - h.arg) / σ ^ 2 := by
    rw [hnorm]
    ring
  rw [hexp, Real.exp_add]
  unfold phaseInteractionKernel
  ring

/-- Closed-form evaluation of the inactive-chip ($a = 0$) conditional amplitude likelihood from
Equation (3) (`\label{eq:p0}`, lines 234–238):
$P(|r| \mid \bar{x} = 0, h) = \frac{1}{\pi\sigma^2} \exp\left(-\frac{\|r\|^2}{\sigma^2}\right)$. -/
theorem sampleAmplitudeLikelihood_zero_eq (σ : ℝ) (h r : ℂ) :
    sampleAmplitudeLikelihood σ h 0 r =
      (1 / (Real.pi * σ ^ 2)) * Real.exp (-‖r‖ ^ 2 / σ ^ 2) := by
  unfold sampleAmplitudeLikelihood
  have hinner : ∀ φ : ℝ,
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (1 / (Real.pi * σ ^ 2)) *
          Real.exp (-‖(‖r‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) -
              h * ((0 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 / σ ^ 2) *
          uniformPhaseDensity * uniformPhaseDensity) =
      (1 / (Real.pi * σ ^ 2)) * Real.exp (-‖r‖ ^ 2 / σ ^ 2) * uniformPhaseDensity := by
    intro φ
    have hcongr : ∀ θ : ℝ,
        (1 / (Real.pi * σ ^ 2)) *
          Real.exp (-‖(‖r‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) -
              h * ((0 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 / σ ^ 2) *
          uniformPhaseDensity * uniformPhaseDensity =
        ((1 / (Real.pi * σ ^ 2)) * Real.exp (-‖r‖ ^ 2 / σ ^ 2) * uniformPhaseDensity) *
          uniformPhaseDensity := by
      intro θ
      have hnorm := norm_polar_sub_sq ‖r‖ 0 h φ θ
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero,
        mul_zero, sub_zero] at hnorm
      rw [hnorm]
    simp_rw [hcongr]
    rw [intervalIntegral.integral_const_mul, integral_uniformPhaseDensity, mul_one]
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul, integral_uniformPhaseDensity, mul_one]

/-- Periodic phase-substitution integral from the proof of Theorem 1 (line 267): for any real
argument $x$ and phase shift $\alpha - \phi$,
$\int_0^{2\pi} e^{x \cos(\phi - \theta - \alpha)} \, d\theta
= \int_{\alpha - \phi}^{2\pi + \alpha - \phi} e^{x \cos u} \, du = 2\pi I_0(x)$. -/
theorem integral_exp_mul_cos_sub (x α φ : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (x * Real.cos (φ - θ - α))) =
      (∫ u in (α - φ)..(2 * Real.pi + (α - φ)), Real.exp (x * Real.cos u)) ∧
    (∫ u in (α - φ)..(2 * Real.pi + (α - φ)), Real.exp (x * Real.cos u)) =
      2 * Real.pi * Real.besselI 0 x := by
  have hcos : ∀ θ : ℝ, Real.cos (φ - θ - α) = Real.cos (θ + (α - φ)) := fun θ ↦ by
    rw [← Real.cos_neg (φ - θ - α)]
    congr 1
    ring
  have hsub : (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (x * Real.cos (φ - θ - α))) =
      ∫ u in (α - φ)..(2 * Real.pi + (α - φ)), Real.exp (x * Real.cos u) := by
    simp_rw [hcos]
    have hcomp :=
      intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := 2 * Real.pi)
        (fun u : ℝ ↦ Real.exp (x * Real.cos u)) (α - φ)
    rwa [zero_add] at hcomp
  refine ⟨hsub, ?_⟩
  let g : ℝ → ℝ := fun u ↦ Real.exp (x * Real.cos u)
  have hper : Function.Periodic g (2 * Real.pi) := fun u ↦ by
    dsimp [g]
    rw [Real.cos_add_two_pi]
  have hshift := hper.intervalIntegral_add_eq (α - φ) (-Real.pi)
  have h1 : α - φ + 2 * Real.pi = 2 * Real.pi + (α - φ) := by ring
  have h2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [h1, h2] at hshift
  rw [hshift]
  have hbessel := Real.integral_exp_mul_cos_mul_cos x 0
  simpa [g] using hbessel

/-- Double phase integral of the interaction kernel $g(\theta, \phi)$ against the uniform phase
densities $f(\phi)$ and $f(\theta)$ on $[0, 2\pi]^2$:
$\int_0^{2\pi}\int_0^{2\pi} g(\theta, \phi) f(\phi) f(\theta) \, d\theta \, d\phi
= I_0\left(\frac{2\|r\|\|h\|}{\sigma^2}\right)$ (proof of Theorem 1, lines 259–268). -/
theorem doubleIntegral_phaseInteractionKernel (σ : ℝ) (r h : ℂ) (α : ℝ) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        phaseInteractionKernel σ r h α θ φ *
          uniformPhaseDensity * uniformPhaseDensity) =
      Real.besselI 0 (2 * ‖r‖ * ‖h‖ / σ ^ 2) := by
  let x : ℝ := 2 * ‖r‖ * ‖h‖ / σ ^ 2
  have hinner : ∀ φ : ℝ,
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        phaseInteractionKernel σ r h α θ φ *
          uniformPhaseDensity * uniformPhaseDensity) =
      Real.besselI 0 x * uniformPhaseDensity := by
    intro φ
    have hrewrite : ∀ θ : ℝ,
        phaseInteractionKernel σ r h α θ φ *
          uniformPhaseDensity * uniformPhaseDensity =
        (uniformPhaseDensity * (1 / (2 * Real.pi))) *
          Real.exp (x * Real.cos (φ - θ - α)) := fun θ ↦ by
      dsimp [phaseInteractionKernel, x]
      rw [show 2 * ‖r‖ * ‖h‖ * Real.cos (φ - θ - α) / σ ^ 2 =
            2 * ‖r‖ * ‖h‖ / σ ^ 2 * Real.cos (φ - θ - α) by ring,
        uniformPhaseDensity_def]
      ring
    simp_rw [hrewrite]
    rw [intervalIntegral.integral_const_mul]
    have hint := (integral_exp_mul_cos_sub x α φ).1.trans (integral_exp_mul_cos_sub x α φ).2
    rw [hint]
    have h2pi : 2 * Real.pi ≠ 0 := by positivity
    field_simp [h2pi]
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul, integral_uniformPhaseDensity, mul_one]

/-- Closed-form evaluation of the active-chip ($a = 1$) conditional amplitude likelihood in terms
of `Real.besselI 0`:
$P(|r| \mid \bar{x} = 1, h) =
\frac{1}{\pi\sigma^2} \exp\left(-\frac{\|r\|^2 + \|h\|^2}{\sigma^2}\right)
I_0\left(\frac{2\|r\|\|h\|}{\sigma^2}\right)$. -/
theorem sampleAmplitudeLikelihood_one_eq_besselI (σ : ℝ) (h r : ℂ) :
    sampleAmplitudeLikelihood σ h 1 r =
      (1 / (Real.pi * σ ^ 2)) * Real.exp (-(‖r‖ ^ 2 + ‖h‖ ^ 2) / σ ^ 2) *
        Real.besselI 0 (2 * ‖r‖ * ‖h‖ / σ ^ 2) := by
  rw [sampleAmplitudeLikelihood_one_eq_factored, doubleIntegral_phaseInteractionKernel]

/-- Strict positivity of `sampleAmplitudeLikelihood σ h 1 r` for $\sigma \ne 0$. -/
theorem sampleAmplitudeLikelihood_one_pos {σ : ℝ} (hσ : σ ≠ 0) (h r : ℂ) :
    0 < sampleAmplitudeLikelihood σ h 1 r := by
  rw [sampleAmplitudeLikelihood_one_eq_besselI]
  have := Real.besselI_zero_left_pos (2 * ‖r‖ * ‖h‖ / σ ^ 2)
  positivity

/-- Strict positivity of `sampleAmplitudeLikelihood σ h 0 r` for $\sigma \ne 0$. -/
theorem sampleAmplitudeLikelihood_zero_pos {σ : ℝ} (hσ : σ ≠ 0) (h r : ℂ) :
    0 < sampleAmplitudeLikelihood σ h 0 r := by
  rw [sampleAmplitudeLikelihood_zero_eq]
  positivity

/-- Single-sample chip likelihood ratio between $\bar{x} = 1$ and $\bar{x} = 0$:
$\frac{P(|r| \mid \bar{x} = 1, h)}{P(|r| \mid \bar{x} = 0, h)}
= \exp\left(-\frac{\|h\|^2}{\sigma^2}\right) I_0\left(\frac{2\|r\|\|h\|}{\sigma^2}\right)$. -/
theorem sampleAmplitudeLikelihood_one_div_zero {σ : ℝ} (hσ : σ ≠ 0) (h r : ℂ) :
    sampleAmplitudeLikelihood σ h 1 r / sampleAmplitudeLikelihood σ h 0 r =
      Real.exp (-‖h‖ ^ 2 / σ ^ 2) * Real.besselI 0 (2 * ‖r‖ * ‖h‖ / σ ^ 2) := by
  rw [sampleAmplitudeLikelihood_one_eq_besselI, sampleAmplitudeLikelihood_zero_eq]
  have hsplit : -(‖r‖ ^ 2 + ‖h‖ ^ 2) / σ ^ 2 = -‖r‖ ^ 2 / σ ^ 2 + (-‖h‖ ^ 2 / σ ^ 2) := by ring
  rw [hsplit, Real.exp_add]
  have hpref : (1 / (Real.pi * σ ^ 2)) * Real.exp (-‖r‖ ^ 2 / σ ^ 2) ≠ 0 := by positivity
  calc (1 / (Real.pi * σ ^ 2)) *
        (Real.exp (-‖r‖ ^ 2 / σ ^ 2) * Real.exp (-‖h‖ ^ 2 / σ ^ 2)) *
        Real.besselI 0 (2 * ‖r‖ * ‖h‖ / σ ^ 2) /
        ((1 / (Real.pi * σ ^ 2)) * Real.exp (-‖r‖ ^ 2 / σ ^ 2))
      = ((1 / (Real.pi * σ ^ 2)) * Real.exp (-‖r‖ ^ 2 / σ ^ 2)) *
          (Real.exp (-‖h‖ ^ 2 / σ ^ 2) * Real.besselI 0 (2 * ‖r‖ * ‖h‖ / σ ^ 2)) /
          ((1 / (Real.pi * σ ^ 2)) * Real.exp (-‖r‖ ^ 2 / σ ^ 2)) := by ring
    _ = Real.exp (-‖h‖ ^ 2 / σ ^ 2) * Real.besselI 0 (2 * ‖r‖ * ‖h‖ / σ ^ 2) :=
        mul_div_cancel_left₀ _ hpref

/-! ### Joint Manchester Bit-Period Likelihoods, Bayes Posterior Ratio, and Theorem 1 -/

/-- Joint conditional likelihood $P(\{|r_i(t)|\}_{t=1}^{2T} \mid b_i = b, h_i)$ over all $2T$
samples of a Manchester bit period (Section II-B, lines 210–218). -/
def bitPeriodLikelihood {T : ℕ} (σ : ℝ) (h : ℂ) (b : Bool) (r : Fin (2 * T) → ℂ) : ℝ :=
  ∏ s : Fin (2 * T), sampleAmplitudeLikelihood σ h (manchesterBitWaveform b s) (r s)

/-- Manchester factorization of the bit-period likelihood conditioned on $b_i = \mathrm{true}$
(bit ``1'', $1 \to 0$ transition, lines 211–213):
$P(\{|r_i(t)|\}_{t=1}^{2T} \mid b_i = 1, h_i)
= \prod_{t=1}^T P(|r_i(t)| \mid \bar{x}_{2i-1} = 1, h_i) \cdot
\prod_{t=T+1}^{2T} P(|r_i(t)| \mid \bar{x}_{2i} = 0, h_i)$. -/
theorem bitPeriodLikelihood_true_eq {T : ℕ} (σ : ℝ) (h : ℂ) (r : Fin (2 * T) → ℂ) :
    bitPeriodLikelihood σ h true r =
      (∏ t : Fin T, sampleAmplitudeLikelihood σ h 1 (r (firstHalfIdx t))) *
        (∏ t : Fin T, sampleAmplitudeLikelihood σ h 0 (r (secondHalfIdx t))) := by
  unfold bitPeriodLikelihood
  rw [prod_bitPeriod]
  simp

/-- Manchester factorization of the bit-period likelihood conditioned on $b_i = \mathrm{false}$
(bit ``0'', $0 \to 1$ transition, lines 216–218):
$P(\{|r_i(t)|\}_{t=1}^{2T} \mid b_i = 0, h_i)
= \prod_{t=1}^T P(|r_i(t)| \mid \bar{x}_{2i-1} = 0, h_i) \cdot
\prod_{t=T+1}^{2T} P(|r_i(t)| \mid \bar{x}_{2i} = 1, h_i)$. -/
theorem bitPeriodLikelihood_false_eq {T : ℕ} (σ : ℝ) (h : ℂ) (r : Fin (2 * T) → ℂ) :
    bitPeriodLikelihood σ h false r =
      (∏ t : Fin T, sampleAmplitudeLikelihood σ h 0 (r (firstHalfIdx t))) *
        (∏ t : Fin T, sampleAmplitudeLikelihood σ h 1 (r (secondHalfIdx t))) := by
  unfold bitPeriodLikelihood
  rw [prod_bitPeriod]
  simp

/-- Strict positivity of `bitPeriodLikelihood σ h b r` for $\sigma \ne 0$. -/
theorem bitPeriodLikelihood_pos {T : ℕ} {σ : ℝ} (hσ : σ ≠ 0) (h : ℂ) (b : Bool)
    (r : Fin (2 * T) → ℂ) :
    0 < bitPeriodLikelihood σ h b r := by
  cases b
  · rw [bitPeriodLikelihood_false_eq]
    exact mul_pos
      (Finset.prod_pos fun t _ ↦ sampleAmplitudeLikelihood_zero_pos hσ h _)
      (Finset.prod_pos fun t _ ↦ sampleAmplitudeLikelihood_one_pos hσ h _)
  · rw [bitPeriodLikelihood_true_eq]
    exact mul_pos
      (Finset.prod_pos fun t _ ↦ sampleAmplitudeLikelihood_one_pos hσ h _)
      (Finset.prod_pos fun t _ ↦ sampleAmplitudeLikelihood_zero_pos hσ h _)

/-- Bayes posterior probability $P(b_i = b \mid \{|r_i(t)|\}_{t=1}^{2T}, h_i)$ given prior
probability $p_1 = P(b_i = 1)$ (Section II-B, lines 191–206). -/
def bitPosterior {T : ℕ} (p₁ σ : ℝ) (h : ℂ) (b : Bool) (r : Fin (2 * T) → ℂ) : ℝ :=
  ((if b then p₁ else 1 - p₁) * bitPeriodLikelihood σ h b r) /
    (p₁ * bitPeriodLikelihood σ h true r + (1 - p₁) * bitPeriodLikelihood σ h false r)

/-- Posterior log-likelihood ratio
$\mathrm{LLR}_i =
\log \frac{P(b_i = 1 \mid \{|r_i(t)|\}, h_i)}{P(b_i = 0 \mid \{|r_i(t)|\}, h_i)}$
from Equation (1) (`\label{eq:LLR}`, lines 184–187 and 256). -/
def posteriorLLR {T : ℕ} (p₁ σ : ℝ) (h : ℂ) (r : Fin (2 * T) → ℂ) : ℝ :=
  Real.log (bitPosterior p₁ σ h true r / bitPosterior p₁ σ h false r)

/-- Exact closed-form log-likelihood ratio for Manchester-encoded OOK from Theorem 1
(`\label{Thm_LLR_exact}`, Equation (4) `\label{eq:LLR_exact}`, line 245):
$\mathrm{LLR}_i = \sum_{t=1}^T \log I_0\left(\frac{2\|r_i(t)\|\|h_i\|}{\sigma^2}\right)
- \sum_{t=T+1}^{2T} \log I_0\left(\frac{2\|r_i(t)\|\|h_i\|}{\sigma^2}\right)$. -/
def exactLLR {T : ℕ} (σ : ℝ) (h : ℂ) (r : Fin (2 * T) → ℂ) : ℝ :=
  (∑ t : Fin T, Real.log (Real.besselI 0 (2 * ‖r (firstHalfIdx t)‖ * ‖h‖ / σ ^ 2))) -
    (∑ t : Fin T, Real.log (Real.besselI 0 (2 * ‖r (secondHalfIdx t)‖ * ‖h‖ / σ ^ 2)))

theorem exactLLR_def {T : ℕ} (σ : ℝ) (h : ℂ) (r : Fin (2 * T) → ℂ) :
    exactLLR σ h r =
      (∑ t : Fin T, Real.log (Real.besselI 0 (2 * ‖r (firstHalfIdx t)‖ * ‖h‖ / σ ^ 2))) -
        (∑ t : Fin T, Real.log (Real.besselI 0 (2 * ‖r (secondHalfIdx t)‖ * ‖h‖ / σ ^ 2))) :=
  rfl

/-- Under equal priors $P(b_i = 1) = P(b_i = 0) = 1/2$ and $\sigma \ne 0$, the Bayes posterior ratio
equals the bit-period likelihood ratio (first step of Equation (5) `\label{eq:LLR_ex}`,
lines 256–257). -/
theorem bitPosterior_half_ratio_eq_likelihood_ratio {T : ℕ} {σ : ℝ} (hσ : σ ≠ 0) (h : ℂ)
    (r : Fin (2 * T) → ℂ) :
    bitPosterior (1 / 2) σ h true r / bitPosterior (1 / 2) σ h false r =
      bitPeriodLikelihood σ h true r / bitPeriodLikelihood σ h false r := by
  unfold bitPosterior
  have hL1 : 0 < bitPeriodLikelihood σ h true r := bitPeriodLikelihood_pos hσ h true r
  have hL0 : 0 < bitPeriodLikelihood σ h false r := bitPeriodLikelihood_pos hσ h false r
  have hZ : 1 / 2 * bitPeriodLikelihood σ h true r +
      (1 - 1 / 2) * bitPeriodLikelihood σ h false r ≠ 0 := by positivity
  simp only [↓reduceIte, Bool.false_eq_true, div_div_div_cancel_right₀ hZ]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    mul_div_mul_left _ _ (by norm_num : (1 / 2 : ℝ) ≠ 0)]

/-- Exact cancellation of the fading energy factors $\exp(-T\|h\|^2/\sigma^2)$ and baseline noise
factors in the Manchester bit-period likelihood ratio:
$\frac{P(\{|r_i(t)|\}_{t=1}^{2T} \mid b_i = 1, h_i)}{P(\{|r_i(t)|\}_{t=1}^{2T} \mid b_i = 0, h_i)}
= \frac{\prod_{t=1}^T I_0(2\|r_i(t)\|\|h_i\|/\sigma^2)}{\prod_{t=T+1}^{2T}
I_0(2\|r_i(t)\|\|h_i\|/\sigma^2)}$. -/
theorem bitPeriodLikelihood_ratio_eq_prod_besselI {T : ℕ} {σ : ℝ} (hσ : σ ≠ 0) (h : ℂ)
    (r : Fin (2 * T) → ℂ) :
    bitPeriodLikelihood σ h true r / bitPeriodLikelihood σ h false r =
      (∏ t : Fin T, Real.besselI 0 (2 * ‖r (firstHalfIdx t)‖ * ‖h‖ / σ ^ 2)) /
        (∏ t : Fin T, Real.besselI 0 (2 * ‖r (secondHalfIdx t)‖ * ‖h‖ / σ ^ 2)) := by
  rw [bitPeriodLikelihood_true_eq, bitPeriodLikelihood_false_eq, mul_div_mul_comm,
    ← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
  have hfirst :
      (∏ t : Fin T,
        sampleAmplitudeLikelihood σ h 1 (r (firstHalfIdx t)) /
          sampleAmplitudeLikelihood σ h 0 (r (firstHalfIdx t))) =
      Real.exp (-‖h‖ ^ 2 / σ ^ 2) ^ T *
        ∏ t : Fin T, Real.besselI 0 (2 * ‖r (firstHalfIdx t)‖ * ‖h‖ / σ ^ 2) := by
    simp_rw [sampleAmplitudeLikelihood_one_div_zero hσ]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsecond :
      (∏ t : Fin T,
        sampleAmplitudeLikelihood σ h 0 (r (secondHalfIdx t)) /
          sampleAmplitudeLikelihood σ h 1 (r (secondHalfIdx t))) =
      (Real.exp (-‖h‖ ^ 2 / σ ^ 2) ^ T *
        ∏ t : Fin T, Real.besselI 0 (2 * ‖r (secondHalfIdx t)‖ * ‖h‖ / σ ^ 2))⁻¹ := by
    have hinv : ∀ t : Fin T,
        sampleAmplitudeLikelihood σ h 0 (r (secondHalfIdx t)) /
          sampleAmplitudeLikelihood σ h 1 (r (secondHalfIdx t)) =
        (Real.exp (-‖h‖ ^ 2 / σ ^ 2) *
          Real.besselI 0 (2 * ‖r (secondHalfIdx t)‖ * ‖h‖ / σ ^ 2))⁻¹ := fun t ↦ by
      rw [← inv_div, sampleAmplitudeLikelihood_one_div_zero hσ]
    simp_rw [hinv]
    rw [Finset.prod_inv_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [hfirst, hsecond, ← div_eq_mul_inv,
    mul_div_mul_left _ _ (pow_ne_zero T (Real.exp_ne_zero _))]

/-- Log-likelihood ratio representation in terms of the double phase integrals of $g(\theta, \phi)$,
formalizing Equation (5) (`\label{eq:LLR_ex}`, lines 256–260). -/
theorem posteriorLLR_half_eq_log_doubleIntegral {T : ℕ} {σ : ℝ} (hσ : σ ≠ 0) (h : ℂ)
    (r : Fin (2 * T) → ℂ) :
    posteriorLLR (1 / 2) σ h r =
      (∑ t : Fin T,
        Real.log
          (∫ φ in (0 : ℝ)..(2 * Real.pi),
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              phaseInteractionKernel σ (r (firstHalfIdx t)) h h.arg θ φ *
                uniformPhaseDensity * uniformPhaseDensity)) -
      (∑ t : Fin T,
        Real.log
          (∫ φ in (0 : ℝ)..(2 * Real.pi),
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              phaseInteractionKernel σ (r (secondHalfIdx t)) h h.arg θ φ *
                uniformPhaseDensity * uniformPhaseDensity)) := by
  unfold posteriorLLR
  rw [bitPosterior_half_ratio_eq_likelihood_ratio hσ, bitPeriodLikelihood_ratio_eq_prod_besselI hσ,
    Real.log_div
      (Finset.prod_ne_zero_iff.mpr fun t _ ↦ (Real.besselI_zero_left_pos _).ne')
      (Finset.prod_ne_zero_iff.mpr fun t _ ↦ (Real.besselI_zero_left_pos _).ne'),
    Real.log_prod fun t _ ↦ (Real.besselI_zero_left_pos _).ne',
    Real.log_prod fun t _ ↦ (Real.besselI_zero_left_pos _).ne']
  simp_rw [doubleIntegral_phaseInteractionKernel]

/-- **Exact Closed-Form LLR for Non-Coherent Manchester-Coded OOK** (`\label{Thm_LLR_exact}`,
Equation (4) `\label{eq:LLR_exact}`, lines 242–249): under equal bit priors
$P(b_i = 1) = P(b_i = 0) = 1/2$ and noise standard deviation $\sigma \ne 0$, the posterior
log-likelihood ratio equals `exactLLR σ h r`:
$$\mathrm{LLR}_i = \sum_{t=1}^T \log I_0\left(\frac{2\|r_i(t)\|\|h_i\|}{\sigma^2}\right)
- \sum_{t=T+1}^{2T} \log I_0\left(\frac{2\|r_i(t)\|\|h_i\|}{\sigma^2}\right),$$
where $I_0(x) = \frac{1}{\pi} \int_0^\pi e^{x \cos z} \, dz$ (`Real.besselI 0 x`). -/
theorem posteriorLLR_half_eq_exactLLR {T : ℕ} {σ : ℝ} (hσ : σ ≠ 0) (h : ℂ)
    (r : Fin (2 * T) → ℂ) :
    posteriorLLR (1 / 2) σ h r = exactLLR σ h r := by
  rw [posteriorLLR_half_eq_log_doubleIntegral hσ]
  unfold exactLLR
  simp_rw [doubleIntegral_phaseInteractionKernel]

/-- Log-likelihood ratio formulation of Theorem 1 directly in terms of
the joint Manchester bit-period likelihoods `bitPeriodLikelihood σ h true r` and
`bitPeriodLikelihood σ h false r`. -/
theorem log_bitPeriodLikelihood_ratio_eq_exactLLR {T : ℕ} {σ : ℝ} (hσ : σ ≠ 0) (h : ℂ)
    (r : Fin (2 * T) → ℂ) :
    Real.log (bitPeriodLikelihood σ h true r / bitPeriodLikelihood σ h false r) =
      exactLLR σ h r := by
  rw [← bitPosterior_half_ratio_eq_likelihood_ratio hσ]
  exact posteriorLLR_half_eq_exactLLR hσ h r

/-- Integral characterization of the modified zero-order Bessel function $I_0(x)$ appearing in
Theorem 1 (`\label{Thm_LLR_exact}`, line 248):
$I_0(x) = \frac{1}{\pi} \int_0^\pi e^{x \cos z} \, dz$. -/
theorem besselI_zero_eq_paper_integral (x : ℝ) :
    Real.besselI 0 x = (1 / Real.pi) * ∫ z in (0 : ℝ)..Real.pi, Real.exp (x * Real.cos z) :=
  Real.besselI_zero_eq_integral x

end

end Papers.arxiv_2405_01785
