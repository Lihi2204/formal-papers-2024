module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zander W. Blasingame, Chen Liu,
   "AdjointDEIS: Efficient Gradients for Diffusion Models", arXiv:2405.15020 (v1),
   https://arxiv.org/abs/2405.15020v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Adjoint Diffusion ODEs and Exact Variation-of-Constants Formulation

This module formalizes the continuous adjoint equations for the empirical probability flow ODE
of variance-preserving (VP) diffusion models, the closed-form drift and diffusion coefficients
for general and linear VP noise schedules, the AdjointDPM inverse schedule formula, the
integrating-factor reduction, and the exact variation-of-constants solution in both the time
domain and the half log-signal-to-noise-ratio (half log-SNR) domain.

## Main declarations

* `Papers.arxiv_2405_15020.halfLogSNR`: the half log-SNR schedule
  $\lambda_t = \log(\alpha_t / \sigma_t)$ and its exponential and derivative identities.
* `Papers.arxiv_2405_15020.vpDrift` and `Papers.arxiv_2405_15020.vpDiffusionSq`: the VP drift
  coefficient $f(t) = \frac{\mathrm{d}\log\alpha_t}{\mathrm{d}t}$ and squared diffusion coefficient
  $g^2(t) = \frac{\mathrm{d}\sigma_t^2}{\mathrm{d}t} - 2 f(t)\sigma_t^2$, together with the
  log-derivative identity $g^2(t) = -2\sigma_t^2 \frac{\mathrm{d}\lambda_t}{\mathrm{d}t}$ and
  integrating-factor integrals.
* `Papers.arxiv_2405_15020.linearVPLogAlpha`, `Papers.arxiv_2405_15020.linearVPAlpha`,
  `Papers.arxiv_2405_15020.linearVPSigmaSq`, `Papers.arxiv_2405_15020.linearVPSigma`: the
  linear VP noise schedule, its analytic derivatives, the repaired closed-form diffusion
  coefficient $g^2(t) = (\beta_1 - \beta_0)t + \beta_0$, the counterexample
  `Papers.arxiv_2405_15020.deriv_linearVPSigmaSq_ne_paper_typo`, and the AdjointDPM inverse
  schedule `Papers.arxiv_2405_15020.adjointDPMGammaInv`.
* `Papers.arxiv_2405_15020.pfVectorField`: the parameterized empirical probability flow vector
  field $\boldsymbol{f}_\theta(\boldsymbol{x}_t, \boldsymbol{z}, t) =
  f(t)\boldsymbol{x}_t + \frac{g^2(t)}{2\sigma_t}\boldsymbol{\epsilon}_\theta(\boldsymbol{x}_t,
  \boldsymbol{z}, t)$ over arbitrary real normed spaces and its Fréchet derivatives with respect
  to $\boldsymbol{x}_t$, $\boldsymbol{z}$, and $\theta$.
* `Papers.arxiv_2405_15020.hasDerivAt_exp_smul_adjoint_x`,
  `Papers.arxiv_2405_15020.adjoint_x_exact_time_if`,
  `Papers.arxiv_2405_15020.adjoint_x_exact_time_vp`,
  `Papers.arxiv_2405_15020.adjoint_z_exact_time_vp`, and
  `Papers.arxiv_2405_15020.adjoint_theta_exact_time_vp`: the integrating-factor derivative
  identities and time-domain variation-of-constants solutions.
* `Papers.arxiv_2405_15020.adjoint_x_exact_logSNR`,
  `Papers.arxiv_2405_15020.adjoint_z_exact_logSNR`,
  `Papers.arxiv_2405_15020.adjoint_theta_exact_logSNR`, and
  `Papers.arxiv_2405_15020.adjoint_ode_exact_logSNR`: the exact solution of the adjoint
  diffusion ODE system in the half log-SNR domain.
* `Papers.arxiv_2405_15020.benchmark_adjoint_ode_exact_logSNR`: a concrete non-vacuity benchmark
  on `EuclideanSpace ℝ (Fin 2)` with the linear VP schedule $(\beta_0 = 1/10, \beta_1 = 20)$ and a
  non-degenerate noise prediction network verifying all hypotheses of the exact log-SNR solution.

## Source correspondence

* Section 1.2, Eq. (1.4) and Eq. (1.5):
  `pfVectorField`, `vpDrift`, `vpDiffusionSq`.
* Section 2, Eq. (2.2), Eq. (2.3),
  Eq. (2.4), Eq. (2.5), Eq. (2.6),
  Eq. (2.7):
  `hasFDerivAt_pfVectorField_x`, `hasFDerivAt_pfVectorField_z`, `hasFDerivAt_pfVectorField_theta`,
  `hasDerivAt_exp_smul_adjoint_x`, `adjoint_x_exact_time_if`, `adjoint_x_exact_time_vp`.
* Section 2.1, Proposition 2.1 and Appendix B.1, Proposition B.1:
  `adjoint_x_exact_logSNR`, `adjoint_z_exact_logSNR`, `adjoint_theta_exact_logSNR`,
  `adjoint_ode_exact_logSNR`, `pfAdjoint_ode_exact_logSNR`.
* Appendix A.2, Eqs. (A.23)–(A.24) (lines 934–942):
  `adjointDPMGamma`, `adjointDPMGammaInv`, `adjointDPMGammaInv_eq_time`.
* Appendix I (`\label{appendix:calc_coeff}`, lines 1798–1819), Eqs. (I.1)–(I.4):
  `linearVPLogAlpha`, `vpDrift_linearVPAlpha`, `hasDerivAt_linearVPSigmaSq`,
  `deriv_linearVPSigmaSq_ne_paper_typo`, `vpDiffusionSq_linearVP`,
  `not_differentiableWithinAt_linearVPSigma_zero`.

## Formalization notes

* In Appendix I (`\label{appendix:calc_coeff}`, lines 1811–1818), the formula for
  $\frac{\mathrm{d}\sigma_t^2}{\mathrm{d}t}$ and the first term of $g^2(t)$ writes the exponent as
  $-\frac{\beta_1 - \beta_0}{2}t^2 - 2\beta_0 t$ when squaring
  $\alpha_t = \exp\left(-\frac{\beta_1 - \beta_0}{4}t^2 - \frac{\beta_0}{2}t\right)$. Because
  $2 \cdot \left(-\frac{\beta_0}{2}t\right) = -\beta_0 t$, the linear term in the exponent is
  $-\beta_0 t$ rather than $-2\beta_0 t$ (`hasDerivAt_linearVPSigmaSq`, refuted for the printed
  exponent at $\beta_0 = 1/10, \beta_1 = 20, t = 1$ by `deriv_linearVPSigmaSq_ne_paper_typo`).
  With the repaired exponent, the two exponential terms in $g^2(t)$ cancel identically to yield
  $g^2(t) = (\beta_1 - \beta_0)t + \beta_0$ (`vpDiffusionSq_linearVP`).
-/

public section

namespace Papers.arxiv_2405_15020

open Set Filter MeasureTheory intervalIntegral

/-! ### 1. VP Noise Schedule, Half Log-SNR, Drift, and Diffusion Coefficients -/

/-- Half of the log-signal-to-noise ratio (half log-SNR) $\lambda_t = \log(\alpha_t / \sigma_t)$
associated with a noise schedule $(\alpha, \sigma)$. -/
@[expose] noncomputable def halfLogSNR (α σ : ℝ → ℝ) (t : ℝ) : ℝ := Real.log (α t / σ t)

/-- Definitional unfolding of `halfLogSNR`. -/
theorem halfLogSNR_def (α σ : ℝ → ℝ) (t : ℝ) : halfLogSNR α σ t = Real.log (α t / σ t) := rfl

/-- When $\alpha_t > 0$ and $\sigma_t > 0$, $\lambda_t = \log\alpha_t - \log\sigma_t$. -/
theorem halfLogSNR_eq_log_sub_log {α σ : ℝ → ℝ} {t : ℝ} (hα : 0 < α t) (hσ : 0 < σ t) :
    halfLogSNR α σ t = Real.log (α t) - Real.log (σ t) := by
  rw [halfLogSNR_def, Real.log_div hα.ne' hσ.ne']

/-- Exponential of the half log-SNR: $\exp(\lambda_t) = \alpha_t / \sigma_t$ for
$\alpha_t, \sigma_t > 0$. -/
theorem exp_halfLogSNR {α σ : ℝ → ℝ} {t : ℝ} (hα : 0 < α t) (hσ : 0 < σ t) :
    Real.exp (halfLogSNR α σ t) = α t / σ t := by
  rw [halfLogSNR_def, Real.exp_log (div_pos hα hσ)]

/-- Exponential of the negated half log-SNR: $\exp(-\lambda_t) = \sigma_t / \alpha_t$ for
$\alpha_t, \sigma_t > 0$. -/
theorem exp_neg_halfLogSNR {α σ : ℝ → ℝ} {t : ℝ} (hα : 0 < α t) (hσ : 0 < σ t) :
    Real.exp (-halfLogSNR α σ t) = σ t / α t := by
  rw [Real.exp_neg, exp_halfLogSNR hα hσ, inv_div]

/-- Algebraic identity $\alpha_t \exp(-\lambda_t) = \sigma_t$ for $\alpha_t, \sigma_t > 0$. -/
theorem mul_exp_neg_halfLogSNR {α σ : ℝ → ℝ} {t : ℝ} (hα : 0 < α t) (hσ : 0 < σ t) :
    α t * Real.exp (-halfLogSNR α σ t) = σ t := by
  rw [exp_neg_halfLogSNR hα hσ, mul_div_cancel₀ _ hα.ne']

/-- Algebraic identity $\alpha_t^2 \exp(-\lambda_t) = \alpha_t \sigma_t$ for
$\alpha_t, \sigma_t > 0$. -/
theorem sq_mul_exp_neg_halfLogSNR {α σ : ℝ → ℝ} {t : ℝ} (hα : 0 < α t) (hσ : 0 < σ t) :
    α t ^ 2 * Real.exp (-halfLogSNR α σ t) = α t * σ t := by
  rw [sq, mul_assoc, mul_exp_neg_halfLogSNR hα hσ]

/-- Derivative of the half log-SNR $\lambda_t = \log(\alpha_t / \sigma_t)$:
$\frac{\mathrm{d}\lambda_t}{\mathrm{d}t} = \frac{\alpha_t'}{\alpha_t} -
\frac{\sigma_t'}{\sigma_t}$. -/
theorem hasDerivAt_halfLogSNR {α σ : ℝ → ℝ} {α' σ' t : ℝ}
    (hα : HasDerivAt α α' t) (hσ : HasDerivAt σ σ' t) (hα0 : α t ≠ 0) (hσ0 : σ t ≠ 0) :
    HasDerivAt (halfLogSNR α σ) (α' / α t - σ' / σ t) t := by
  unfold halfLogSNR
  have hdiv : HasDerivAt (fun s ↦ α s / σ s) ((α' * σ t - α t * σ') / σ t ^ 2) t :=
    hα.div hσ hσ0
  convert hdiv.log (div_ne_zero hα0 hσ0) using 1
  field_simp

/-- Value of `deriv (halfLogSNR α σ) t` when $\alpha$ and $\sigma$ are differentiable and nonzero
at $t$. -/
theorem deriv_halfLogSNR {α σ : ℝ → ℝ} {t : ℝ}
    (hα : DifferentiableAt ℝ α t) (hσ : DifferentiableAt ℝ σ t)
    (hα0 : α t ≠ 0) (hσ0 : σ t ≠ 0) :
    deriv (halfLogSNR α σ) t = deriv α t / α t - deriv σ t / σ t :=
  (hasDerivAt_halfLogSNR hα.hasDerivAt hσ.hasDerivAt hα0 hσ0).deriv

/-- Log-derivative form of `deriv (halfLogSNR α σ) t`. -/
theorem deriv_halfLogSNR_eq_sub_deriv_log {α σ : ℝ → ℝ} {t : ℝ}
    (hα : DifferentiableAt ℝ α t) (hσ : DifferentiableAt ℝ σ t)
    (hα0 : α t ≠ 0) (hσ0 : σ t ≠ 0) :
    deriv (halfLogSNR α σ) t =
      deriv (fun s ↦ Real.log (α s)) t - deriv (fun s ↦ Real.log (σ s)) t := by
  rw [deriv_halfLogSNR hα hσ hα0 hσ0, (hα.hasDerivAt.log hα0).deriv,
    (hσ.hasDerivAt.log hσ0).deriv]

/-- Derivative of the noise-to-signal ratio $\sigma_t / \alpha_t = \exp(-\lambda_t)$ in terms of
$\lambda_t'$. -/
theorem hasDerivAt_sigma_div_alpha {α σ : ℝ → ℝ} {t : ℝ}
    (hα : DifferentiableAt ℝ α t) (hσ : DifferentiableAt ℝ σ t)
    (hα0 : α t ≠ 0) (hσ0 : σ t ≠ 0) :
    HasDerivAt (fun s ↦ σ s / α s) (-(σ t / α t) * deriv (halfLogSNR α σ) t) t := by
  rw [deriv_halfLogSNR hα hσ hα0 hσ0]
  convert hσ.hasDerivAt.div hα.hasDerivAt hα0 using 1
  field_simp; ring

/-- The variance-preserving (VP) drift coefficient
$f(t) = \frac{\mathrm{d}\log\alpha_t}{\mathrm{d}t}$. -/
@[expose] noncomputable def vpDrift (α : ℝ → ℝ) (t : ℝ) : ℝ := deriv (fun s ↦ Real.log (α s)) t

/-- Definitional unfolding of `vpDrift`. -/
theorem vpDrift_def (α : ℝ → ℝ) (t : ℝ) : vpDrift α t = deriv (fun s ↦ Real.log (α s)) t := rfl

/-- Derivative of $\log \alpha_t$ is `vpDrift α t` when $\alpha$ is differentiable and nonzero at
$t$. -/
theorem hasDerivAt_log_alpha {α : ℝ → ℝ} {t : ℝ}
    (hα : DifferentiableAt ℝ α t) (hα0 : α t ≠ 0) :
    HasDerivAt (fun s ↦ Real.log (α s)) (vpDrift α t) t := by
  rw [vpDrift_def]; exact (hα.hasDerivAt.log hα0).deriv ▸ (hα.hasDerivAt.log hα0)

/-- Quotient form of the VP drift coefficient: $f(t) = \alpha_t' / \alpha_t$. -/
theorem vpDrift_eq_deriv_div {α : ℝ → ℝ} {t : ℝ}
    (hα : DifferentiableAt ℝ α t) (hα0 : α t ≠ 0) :
    vpDrift α t = deriv α t / α t :=
  (hα.hasDerivAt.log hα0).deriv

/-- The variance-preserving (VP) squared diffusion coefficient
$g^2(t) = \frac{\mathrm{d}\sigma_t^2}{\mathrm{d}t} -
2 \frac{\mathrm{d}\log\alpha_t}{\mathrm{d}t}\sigma_t^2$. -/
@[expose] noncomputable def vpDiffusionSq (α σ : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (fun s ↦ σ s ^ 2) t - 2 * vpDrift α t * σ t ^ 2

/-- Definitional unfolding of `vpDiffusionSq`. -/
theorem vpDiffusionSq_def (α σ : ℝ → ℝ) (t : ℝ) :
    vpDiffusionSq α σ t = deriv (fun s ↦ σ s ^ 2) t - 2 * vpDrift α t * σ t ^ 2 := rfl

/-- Log-derivative representation of the VP squared diffusion coefficient:
$g^2(t) = 2\sigma_t^2\left(\frac{\mathrm{d}\log\sigma_t}{\mathrm{d}t} -
\frac{\mathrm{d}\log\alpha_t}{\mathrm{d}t}\right)$. -/
theorem vpDiffusionSq_eq_log_deriv_sub {α σ : ℝ → ℝ} {t : ℝ}
    (hσ : DifferentiableAt ℝ σ t) (hσ0 : σ t ≠ 0) :
    vpDiffusionSq α σ t =
      2 * σ t ^ 2 *
        (deriv (fun s ↦ Real.log (σ s)) t - deriv (fun s ↦ Real.log (α s)) t) := by
  rw [vpDiffusionSq_def, vpDrift_def]
  have hsq : deriv (fun s ↦ σ s ^ 2) t = 2 * σ t * deriv σ t := by
    have h : HasDerivAt (fun s ↦ σ s ^ 2) (2 * σ t ^ (2 - 1) * deriv σ t) t :=
      hσ.hasDerivAt.pow 2
    rw [h.deriv]; ring
  rw [hsq, (hσ.hasDerivAt.log hσ0).deriv]
  field_simp

/-- Expression of the VP squared diffusion coefficient in terms of the derivative of the half
log-SNR: $g^2(t) = -2\sigma_t^2 \frac{\mathrm{d}\lambda_t}{\mathrm{d}t}$. -/
theorem vpDiffusionSq_eq_neg_two_sq_mul_deriv_halfLogSNR {α σ : ℝ → ℝ} {t : ℝ}
    (hα : DifferentiableAt ℝ α t) (hσ : DifferentiableAt ℝ σ t)
    (hα0 : α t ≠ 0) (hσ0 : σ t ≠ 0) :
    vpDiffusionSq α σ t = -2 * σ t ^ 2 * deriv (halfLogSNR α σ) t := by
  rw [vpDiffusionSq_eq_log_deriv_sub hσ hσ0, deriv_halfLogSNR_eq_sub_deriv_log hα hσ hα0 hσ0]
  ring

/-- Simplification of the probability-flow score weight $-\frac{g^2(t)}{2\sigma_t} =
\sigma_t \frac{\mathrm{d}\lambda_t}{\mathrm{d}t}$. -/
theorem neg_vpDiffusionSq_div_two_sigma {α σ : ℝ → ℝ} {t : ℝ}
    (hα : DifferentiableAt ℝ α t) (hσ : DifferentiableAt ℝ σ t)
    (hα0 : α t ≠ 0) (hσ0 : σ t ≠ 0) :
    -(vpDiffusionSq α σ t / (2 * σ t)) = σ t * deriv (halfLogSNR α σ) t := by
  rw [vpDiffusionSq_eq_neg_two_sq_mul_deriv_halfLogSNR hα hσ hα0 hσ0]
  field_simp

/-- Exponentially weighted form of the probability-flow score weight:
$-\frac{g^2(t)}{2\sigma_t} = \alpha_t e^{-\lambda_t} \frac{\mathrm{d}\lambda_t}{\mathrm{d}t}$
for $\alpha_t, \sigma_t > 0$. -/
theorem neg_vpDiffusionSq_div_two_sigma_eq_exp {α σ : ℝ → ℝ} {t : ℝ}
    (hα : DifferentiableAt ℝ α t) (hσ : DifferentiableAt ℝ σ t)
    (hα0 : 0 < α t) (hσ0 : 0 < σ t) :
    -(vpDiffusionSq α σ t / (2 * σ t)) =
      α t * Real.exp (-halfLogSNR α σ t) * deriv (halfLogSNR α σ) t := by
  rw [neg_vpDiffusionSq_div_two_sigma hα hσ hα0.ne' hσ0.ne', mul_exp_neg_halfLogSNR hα0 hσ0]

/-- Scaled probability-flow score weight for the state adjoint equation:
$-\alpha_t \frac{g^2(t)}{2\sigma_t} =
\alpha_t \sigma_t \frac{\mathrm{d}\lambda_t}{\mathrm{d}t}$. -/
theorem neg_alpha_mul_vpDiffusionSq_div_two_sigma {α σ : ℝ → ℝ} {t : ℝ}
    (hα : DifferentiableAt ℝ α t) (hσ : DifferentiableAt ℝ σ t)
    (hα0 : α t ≠ 0) (hσ0 : σ t ≠ 0) :
    -(α t * (vpDiffusionSq α σ t / (2 * σ t))) = α t * σ t * deriv (halfLogSNR α σ) t := by
  linarith [congrArg (α t * ·) (neg_vpDiffusionSq_div_two_sigma hα hσ hα0 hσ0)]

/-- Exponentially weighted form of the scaled probability-flow score weight:
$-\alpha_t \frac{g^2(t)}{2\sigma_t} =
\alpha_t^2 e^{-\lambda_t} \frac{\mathrm{d}\lambda_t}{\mathrm{d}t}$ for
$\alpha_t, \sigma_t > 0$. -/
theorem neg_alpha_mul_vpDiffusionSq_div_two_sigma_eq_exp {α σ : ℝ → ℝ} {t : ℝ}
    (hα : DifferentiableAt ℝ α t) (hσ : DifferentiableAt ℝ σ t)
    (hα0 : 0 < α t) (hσ0 : 0 < σ t) :
    -(α t * (vpDiffusionSq α σ t / (2 * σ t))) =
      α t ^ 2 * Real.exp (-halfLogSNR α σ t) * deriv (halfLogSNR α σ) t := by
  rw [neg_alpha_mul_vpDiffusionSq_div_two_sigma hα hσ hα0.ne' hσ0.ne',
    sq_mul_exp_neg_halfLogSNR hα0 hσ0]

/-- Definite integral of the VP drift coefficient over $[s, t]$:
$\int_s^t f(\tau)\,\mathrm{d}\tau = \log\alpha_t - \log\alpha_s$. -/
theorem integral_vpDrift {α : ℝ → ℝ} {s t : ℝ}
    (hα : ∀ u ∈ uIcc s t, DifferentiableAt ℝ α u)
    (hα0 : ∀ u ∈ uIcc s t, α u ≠ 0)
    (hint : IntervalIntegrable (vpDrift α) volume s t) :
    (∫ τ in s..t, vpDrift α τ) = Real.log (α t) - Real.log (α s) :=
  integral_eq_sub_of_hasDerivAt (fun u hu ↦ hasDerivAt_log_alpha (hα u hu) (hα0 u hu)) hint

/-- Closed-form integrating factor for the VP drift coefficient:
$\exp\left(\int_s^t f(\tau)\,\mathrm{d}\tau\right) = \alpha_t / \alpha_s$ when
$\alpha_s, \alpha_t > 0$. -/
theorem exp_integral_vpDrift {α : ℝ → ℝ} {s t : ℝ}
    (hα : ∀ u ∈ uIcc s t, DifferentiableAt ℝ α u)
    (hα_pos : ∀ u ∈ uIcc s t, 0 < α u)
    (hint : IntervalIntegrable (vpDrift α) volume s t) :
    Real.exp (∫ τ in s..t, vpDrift α τ) = α t / α s := by
  rw [integral_vpDrift hα (fun u hu ↦ (hα_pos u hu).ne') hint, Real.exp_sub,
    Real.exp_log (hα_pos t right_mem_uIcc), Real.exp_log (hα_pos s left_mem_uIcc)]

/-! ### 2. Linear VP Noise Schedule and AdjointDPM Inverse Schedule -/

/-- Logarithmic scale schedule $\log \alpha_t = -\frac{\beta_1 - \beta_0}{4}t^2 -
\frac{\beta_0}{2}t$ for a linear VP noise schedule with endpoint rates $\beta_0, \beta_1$. -/
@[expose] noncomputable def linearVPLogAlpha (β₀ β₁ t : ℝ) : ℝ :=
  -((β₁ - β₀) / 4) * t ^ 2 - (β₀ / 2) * t

/-- Definitional unfolding of `linearVPLogAlpha`. -/
theorem linearVPLogAlpha_def (β₀ β₁ t : ℝ) :
    linearVPLogAlpha β₀ β₁ t = -((β₁ - β₀) / 4) * t ^ 2 - (β₀ / 2) * t := rfl

/-- Scale schedule $\alpha_t = \exp\left(-\frac{\beta_1 - \beta_0}{4}t^2 -
\frac{\beta_0}{2}t\right)$ for a linear VP noise schedule. -/
@[expose] noncomputable def linearVPAlpha (β₀ β₁ t : ℝ) : ℝ := Real.exp (linearVPLogAlpha β₀ β₁ t)

/-- Definitional unfolding of `linearVPAlpha`. -/
theorem linearVPAlpha_def (β₀ β₁ t : ℝ) :
    linearVPAlpha β₀ β₁ t = Real.exp (linearVPLogAlpha β₀ β₁ t) := rfl

/-- The linear VP scale factor $\alpha_t$ is strictly positive for all $t \in \mathbb{R}$. -/
theorem linearVPAlpha_pos (β₀ β₁ t : ℝ) : 0 < linearVPAlpha β₀ β₁ t := Real.exp_pos _

/-- Logarithm of `linearVPAlpha` recovers `linearVPLogAlpha`. -/
theorem log_linearVPAlpha (β₀ β₁ t : ℝ) :
    Real.log (linearVPAlpha β₀ β₁ t) = linearVPLogAlpha β₀ β₁ t := Real.log_exp _

/-- Square of the linear VP scale schedule:
$\alpha_t^2 = \exp\left(-\frac{\beta_1 - \beta_0}{2}t^2 - \beta_0 t\right)$. -/
theorem linearVPAlpha_sq (β₀ β₁ t : ℝ) :
    linearVPAlpha β₀ β₁ t ^ 2 = Real.exp (-((β₁ - β₀) / 2) * t ^ 2 - β₀ * t) := by
  rw [linearVPAlpha_def, sq, ← Real.exp_add, linearVPLogAlpha_def]; congr 1; ring

/-- Squared standard deviation schedule $\sigma_t^2 = 1 - \alpha_t^2$ for a linear VP noise
schedule. -/
@[expose] noncomputable def linearVPSigmaSq (β₀ β₁ t : ℝ) : ℝ := 1 - linearVPAlpha β₀ β₁ t ^ 2

/-- Definitional unfolding of `linearVPSigmaSq`. -/
theorem linearVPSigmaSq_def (β₀ β₁ t : ℝ) :
    linearVPSigmaSq β₀ β₁ t = 1 - linearVPAlpha β₀ β₁ t ^ 2 := rfl

/-- Standard deviation schedule $\sigma_t = \sqrt{1 - \alpha_t^2}$ for a linear VP noise
schedule. -/
@[expose] noncomputable def linearVPSigma (β₀ β₁ t : ℝ) : ℝ := Real.sqrt (linearVPSigmaSq β₀ β₁ t)

/-- Definitional unfolding of `linearVPSigma`. -/
theorem linearVPSigma_def (β₀ β₁ t : ℝ) :
    linearVPSigma β₀ β₁ t = Real.sqrt (linearVPSigmaSq β₀ β₁ t) := rfl

/-- For $\beta_0 > 0$, $\beta_0 \le \beta_1$, and $t > 0$, `linearVPLogAlpha β₀ β₁ t < 0`. -/
theorem linearVPLogAlpha_neg {β₀ β₁ t : ℝ} (hβ₀ : 0 < β₀) (hβ : β₀ ≤ β₁) (ht : 0 < t) :
    linearVPLogAlpha β₀ β₁ t < 0 := by
  rw [linearVPLogAlpha_def]
  have h1 : 0 ≤ (β₁ - β₀) / 4 * t ^ 2 := by positivity
  have h2 : 0 < (β₀ / 2) * t := by positivity
  linarith

/-- For $\beta_0 > 0$, $\beta_0 \le \beta_1$, and $t > 0$, `linearVPSigmaSq β₀ β₁ t > 0`. -/
theorem linearVPSigmaSq_pos {β₀ β₁ t : ℝ} (hβ₀ : 0 < β₀) (hβ : β₀ ≤ β₁) (ht : 0 < t) :
    0 < linearVPSigmaSq β₀ β₁ t := by
  rw [linearVPSigmaSq_def, linearVPAlpha_sq, sub_pos, Real.exp_lt_one_iff]
  have hlog := linearVPLogAlpha_neg hβ₀ hβ ht
  rw [linearVPLogAlpha_def] at hlog; linarith

/-- For $\beta_0 > 0$, $\beta_0 \le \beta_1$, and $t > 0$, `linearVPSigma β₀ β₁ t > 0`. -/
theorem linearVPSigma_pos {β₀ β₁ t : ℝ} (hβ₀ : 0 < β₀) (hβ : β₀ ≤ β₁) (ht : 0 < t) :
    0 < linearVPSigma β₀ β₁ t :=
  Real.sqrt_pos.mpr (linearVPSigmaSq_pos hβ₀ hβ ht)

/-- Derivative of `linearVPLogAlpha β₀ β₁`:
$\frac{\mathrm{d}\log\alpha_t}{\mathrm{d}t} = -\frac{\beta_1 - \beta_0}{2}t -
\frac{\beta_0}{2}$. -/
theorem hasDerivAt_linearVPLogAlpha (β₀ β₁ t : ℝ) :
    HasDerivAt (linearVPLogAlpha β₀ β₁) (-((β₁ - β₀) / 2) * t - β₀ / 2) t := by
  unfold linearVPLogAlpha
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t ^ (2 - 1) * 1) t := (hasDerivAt_id t).pow 2
  have h2 := h1.const_mul (-((β₁ - β₀) / 4))
  have h3 := (hasDerivAt_id t).const_mul (β₀ / 2)
  have hsub : HasDerivAt (fun s : ℝ ↦ -((β₁ - β₀) / 4) * s ^ 2 - (β₀ / 2) * s)
      (-((β₁ - β₀) / 4) * (2 * t ^ (2 - 1) * 1) - (β₀ / 2) * 1) t := h2.sub h3
  convert hsub using 1; ring

/-- Derivative of `linearVPAlpha β₀ β₁`. -/
theorem hasDerivAt_linearVPAlpha (β₀ β₁ t : ℝ) :
    HasDerivAt (linearVPAlpha β₀ β₁)
      (linearVPAlpha β₀ β₁ t * (-((β₁ - β₀) / 2) * t - β₀ / 2)) t :=
  (hasDerivAt_linearVPLogAlpha β₀ β₁ t).exp

/-- Analytic formula for the VP drift coefficient of a linear noise schedule:
$f(t) = -\frac{\beta_1 - \beta_0}{2}t - \frac{\beta_0}{2}$. -/
theorem vpDrift_linearVPAlpha (β₀ β₁ t : ℝ) :
    vpDrift (linearVPAlpha β₀ β₁) t = -((β₁ - β₀) / 2) * t - β₀ / 2 := by
  unfold vpDrift
  have h : (fun s ↦ Real.log (linearVPAlpha β₀ β₁ s)) = linearVPLogAlpha β₀ β₁ :=
    funext (log_linearVPAlpha β₀ β₁)
  rw [h]; exact (hasDerivAt_linearVPLogAlpha β₀ β₁ t).deriv

/-- Repaired derivative of the squared standard deviation schedule $\sigma_t^2 = 1 - \alpha_t^2$
for the linear VP noise schedule:
$\frac{\mathrm{d}\sigma_t^2}{\mathrm{d}t} = ((\beta_1 - \beta_0)t + \beta_0)
\exp\left(-\frac{\beta_1 - \beta_0}{2}t^2 - \beta_0 t\right)$. -/
theorem hasDerivAt_linearVPSigmaSq (β₀ β₁ t : ℝ) :
    HasDerivAt (linearVPSigmaSq β₀ β₁)
      (((β₁ - β₀) * t + β₀) * Real.exp (-((β₁ - β₀) / 2) * t ^ 2 - β₀ * t)) t := by
  have heq : linearVPSigmaSq β₀ β₁ =
      fun s ↦ 1 - Real.exp (-((β₁ - β₀) / 2) * s ^ 2 - β₀ * s) := by
    ext s; rw [linearVPSigmaSq_def, linearVPAlpha_sq]
  rw [heq]
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t ^ (2 - 1) * 1) t := (hasDerivAt_id t).pow 2
  have h2 := h1.const_mul (-((β₁ - β₀) / 2))
  have h3 := (hasDerivAt_id t).const_mul β₀
  have hsub : HasDerivAt (fun s : ℝ ↦ -((β₁ - β₀) / 2) * s ^ 2 - β₀ * s)
      (-((β₁ - β₀) / 2) * (2 * t ^ (2 - 1) * 1) - β₀ * 1) t := h2.sub h3
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-((β₁ - β₀) / 2) * s ^ 2 - β₀ * s))
      (Real.exp (-((β₁ - β₀) / 2) * t ^ 2 - β₀ * t) *
        (-((β₁ - β₀) / 2) * (2 * t ^ (2 - 1) * 1) - β₀ * 1)) t := hsub.exp
  have hfinal : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-((β₁ - β₀) / 2) * s ^ 2 - β₀ * s))
      (0 - Real.exp (-((β₁ - β₀) / 2) * t ^ 2 - β₀ * t) *
        (-((β₁ - β₀) / 2) * (2 * t ^ (2 - 1) * 1) - β₀ * 1)) t :=
    (hasDerivAt_const t (1 : ℝ)).sub hexp
  convert hfinal using 1; ring

/-- Value of `deriv (linearVPSigmaSq β₀ β₁) t`. -/
theorem deriv_linearVPSigmaSq (β₀ β₁ t : ℝ) :
    deriv (linearVPSigmaSq β₀ β₁) t =
      ((β₁ - β₀) * t + β₀) * Real.exp (-((β₁ - β₀) / 2) * t ^ 2 - β₀ * t) :=
  (hasDerivAt_linearVPSigmaSq β₀ β₁ t).deriv

/-- Counterexample refuting the printed exponent $-\frac{\beta_1 - \beta_0}{2}t^2 - 2\beta_0 t$
for the linear VP schedule parameters $\beta_0 = 1/10$, $\beta_1 = 20$ at $t = 1 \in [0, 1]$. -/
theorem deriv_linearVPSigmaSq_ne_paper_typo :
    deriv (linearVPSigmaSq (1 / 10) 20) 1 ≠
      ((20 - 1 / 10) * 1 + 1 / 10) *
        Real.exp (-((20 - 1 / 10) / 2) * 1 ^ 2 - 2 * (1 / 10) * 1) := by
  rw [deriv_linearVPSigmaSq]
  intro h
  have h20 : ((20 : ℝ) - 1 / 10) * 1 + 1 / 10 ≠ 0 := by norm_num
  have hinj := Real.exp_injective (mul_left_cancel₀ h20 h)
  linarith

/-- Derivative of `linearVPSigma β₀ β₁` at any time $t$ where `0 < linearVPSigmaSq β₀ β₁ t`. -/
theorem hasDerivAt_linearVPSigma {β₀ β₁ t : ℝ} (hpos : 0 < linearVPSigmaSq β₀ β₁ t) :
    HasDerivAt (linearVPSigma β₀ β₁)
      ((((β₁ - β₀) * t + β₀) * Real.exp (-((β₁ - β₀) / 2) * t ^ 2 - β₀ * t)) /
        (2 * linearVPSigma β₀ β₁ t)) t :=
  (hasDerivAt_linearVPSigmaSq β₀ β₁ t).sqrt hpos.ne'

/-- At $t = 0$, $\sigma_0 = 0$ while $\frac{\mathrm{d}\sigma_t^2}{\mathrm{d}t}\big|_{t=0} =
\beta_0 > 0$, so `linearVPSigma β₀ β₁` has no finite right derivative on $[0, \infty)$ at
$t = 0$. -/
theorem not_differentiableWithinAt_linearVPSigma_zero {β₀ β₁ : ℝ} (hβ₀ : 0 < β₀) :
    ¬ DifferentiableWithinAt ℝ (linearVPSigma β₀ β₁) (Ici 0) 0 := by
  intro hdiff
  have hsq := hdiff.hasDerivWithinAt.pow 2
  have h0_sq : linearVPSigmaSq β₀ β₁ 0 = 0 := by
    rw [linearVPSigmaSq_def, linearVPAlpha_def, linearVPLogAlpha_def]; norm_num
  have h0 : linearVPSigma β₀ β₁ 0 = 0 := by
    rw [linearVPSigma_def, h0_sq, Real.sqrt_zero]
  have h1 : HasDerivWithinAt (linearVPSigmaSq β₀ β₁) β₀ (Ici 0) 0 := by
    simpa using (hasDerivAt_linearVPSigmaSq β₀ β₁ 0).hasDerivWithinAt
  let δ : ℝ := β₀ / (|β₁ - β₀| + 1)
  have hδ : 0 < δ := div_pos hβ₀ (by positivity)
  have hev_eq : (linearVPSigma β₀ β₁ ^ 2) =ᶠ[nhdsWithin 0 (Ici 0)]
      linearVPSigmaSq β₀ β₁ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ)] with t
      (ht : 0 ≤ t) ht_ball
    change linearVPSigma β₀ β₁ t ^ 2 = linearVPSigmaSq β₀ β₁ t
    rcases eq_or_lt_of_le ht with rfl | hpos_t
    · rw [h0, h0_sq]; norm_num
    · have ht_lt : t < δ := by
        simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hpos_t] using ht_ball
      have hmul : |β₁ - β₀| * t < β₀ := by
        have hlt := (mul_lt_mul_of_pos_left ht_lt (by positivity : 0 < |β₁ - β₀| + 1))
        have hcancel : (|β₁ - β₀| + 1) * δ = β₀ := mul_div_cancel₀ β₀ (by positivity)
        linarith [mul_pos (by positivity : (0 : ℝ) < 1) hpos_t]
      have hexp_neg : -((β₁ - β₀) / 2) * t ^ 2 - β₀ * t < 0 := by
        have hbound : -((β₁ - β₀) * t) ≤ |β₁ - β₀| * t := by
          simpa [abs_mul, abs_of_pos hpos_t] using neg_le_abs ((β₁ - β₀) * t)
        nlinarith
      have hpos_sq : 0 < linearVPSigmaSq β₀ β₁ t := by
        rw [linearVPSigmaSq_def, linearVPAlpha_sq, sub_pos, Real.exp_lt_one_iff]
        exact hexp_neg
      exact Real.sq_sqrt hpos_sq.le
  have hsq0 : HasDerivWithinAt (linearVPSigma β₀ β₁ ^ 2) 0 (Ici 0) 0 := by
    convert hsq using 1
    rw [h0]; ring
  have h2 : HasDerivWithinAt (linearVPSigmaSq β₀ β₁) 0 (Ici 0) 0 :=
    hsq0.congr_of_eventuallyEq hev_eq.symm (by rw [Pi.pow_apply, h0, h0_sq]; norm_num)
  have hd1 := h1.derivWithin (uniqueDiffWithinAt_Ici 0)
  have hd2 := h2.derivWithin (uniqueDiffWithinAt_Ici 0)
  linarith

/-- Exact closed-form simplification of the VP squared diffusion expression
$\frac{\mathrm{d}\sigma_t^2}{\mathrm{d}t} - 2 f(t)\sigma_t^2 = (\beta_1 - \beta_0)t + \beta_0$
for the linear VP noise schedule. -/
theorem deriv_linearVPSigmaSq_sub_two_vpDrift_mul (β₀ β₁ t : ℝ) :
    deriv (linearVPSigmaSq β₀ β₁) t -
        2 * vpDrift (linearVPAlpha β₀ β₁) t * linearVPSigmaSq β₀ β₁ t =
      (β₁ - β₀) * t + β₀ := by
  rw [deriv_linearVPSigmaSq, vpDrift_linearVPAlpha, linearVPSigmaSq_def, linearVPAlpha_sq]
  ring

/-- Repaired closed-form identity for `vpDiffusionSq` under the linear VP schedule
$(\alpha_t, \sigma_t)$ at any time $t$ with $\sigma_t^2 > 0$:
$g^2(t) = (\beta_1 - \beta_0)t + \beta_0$. -/
theorem vpDiffusionSq_linearVP {β₀ β₁ t : ℝ} (hpos : 0 < linearVPSigmaSq β₀ β₁ t) :
    vpDiffusionSq (linearVPAlpha β₀ β₁) (linearVPSigma β₀ β₁) t = (β₁ - β₀) * t + β₀ := by
  rw [vpDiffusionSq_def]
  have hcont : Continuous (linearVPSigmaSq β₀ β₁) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_linearVPSigmaSq β₀ β₁ s).continuousAt
  have hopen : IsOpen {s : ℝ | 0 < linearVPSigmaSq β₀ β₁ s} := isOpen_lt continuous_const hcont
  have hev : (fun s ↦ linearVPSigma β₀ β₁ s ^ 2) =ᶠ[nhds t] linearVPSigmaSq β₀ β₁ := by
    filter_upwards [hopen.mem_nhds hpos] with s hs using Real.sq_sqrt (le_of_lt hs)
  rw [hev.deriv_eq, linearVPSigma_def, Real.sq_sqrt hpos.le]
  exact deriv_linearVPSigmaSq_sub_two_vpDrift_mul β₀ β₁ t

/-- Forward AdjointDPM reparameterization schedule
$\gamma(t) = \sqrt{\exp(-2\log\alpha_t) - 1}$ for the linear VP schedule with initial conditions
$\alpha_0 = 1, \sigma_0 = 0$. -/
@[expose] noncomputable def adjointDPMGamma (β₀ β₁ t : ℝ) : ℝ :=
  Real.sqrt (Real.exp (-2 * linearVPLogAlpha β₀ β₁ t) - 1)

/-- Definitional unfolding of `adjointDPMGamma`. -/
theorem adjointDPMGamma_def (β₀ β₁ t : ℝ) :
    adjointDPMGamma β₀ β₁ t = Real.sqrt (Real.exp (-2 * linearVPLogAlpha β₀ β₁ t) - 1) := rfl

/-- Closed-form AdjointDPM inverse schedule $\gamma^{-1}(\rho)$ from Appendix A.2:
$$\gamma^{-1}(\rho) = \frac{\beta_0 - \sqrt{\beta_0^2 +
4 \log\frac{1}{\sqrt{\frac{1}{\alpha_0^2}(\rho + \sigma_0)^2 + 1}}(\beta_0 - \beta_1)}}
{\beta_0 - \beta_1}.$$ -/
@[expose] noncomputable def adjointDPMGammaInv (β₀ β₁ α₀ σ₀ ρ : ℝ) : ℝ :=
  (β₀ - Real.sqrt (β₀ ^ 2 +
    4 * Real.log (1 / Real.sqrt ((1 / α₀ ^ 2) * (ρ + σ₀) ^ 2 + 1)) * (β₀ - β₁))) /
    (β₀ - β₁)

/-- Definitional unfolding of `adjointDPMGammaInv`. -/
theorem adjointDPMGammaInv_def (β₀ β₁ α₀ σ₀ ρ : ℝ) :
    adjointDPMGammaInv β₀ β₁ α₀ σ₀ ρ =
      (β₀ - Real.sqrt (β₀ ^ 2 +
        4 * Real.log (1 / Real.sqrt ((1 / α₀ ^ 2) * (ρ + σ₀) ^ 2 + 1)) * (β₀ - β₁))) /
        (β₀ - β₁) := rfl

/-- The AdjointDPM inverse schedule $\gamma^{-1}(\rho)$ with standard initial conditions
$\alpha_0 = 1, \sigma_0 = 0$ recovers the time $t \in [0, 1]$ from
$\rho = \sqrt{\exp(-2\log\alpha_t) - 1}$ for any linear VP schedule with $0 < \beta_0 < \beta_1$. -/
theorem adjointDPMGammaInv_eq_time {β₀ β₁ t ρ : ℝ}
    (hβ₀ : 0 < β₀) (hβ : β₀ < β₁) (ht : t ∈ Icc (0 : ℝ) 1)
    (hρ : ρ = Real.sqrt (Real.exp (-2 * linearVPLogAlpha β₀ β₁ t) - 1)) :
    adjointDPMGammaInv β₀ β₁ 1 0 ρ = t := by
  rcases ht with ⟨ht0, _ht1⟩
  have hβ_sub : 0 ≤ β₁ - β₀ := le_of_lt (sub_pos.mpr hβ)
  have hlog_nonpos : linearVPLogAlpha β₀ β₁ t ≤ 0 := by
    rw [linearVPLogAlpha_def]
    have h1 : 0 ≤ ((β₁ - β₀) / 4) * t ^ 2 := by positivity
    have h2 : 0 ≤ (β₀ / 2) * t := by positivity
    linarith
  have hexp_ge_one : 1 ≤ Real.exp (-2 * linearVPLogAlpha β₀ β₁ t) := by
    rw [Real.one_le_exp_iff]; linarith
  have hsq : ρ ^ 2 + 1 = Real.exp (-2 * linearVPLogAlpha β₀ β₁ t) := by
    rw [hρ, Real.sq_sqrt (sub_nonneg.mpr hexp_ge_one), sub_add_cancel]
  have hsqrt_exp :
      Real.sqrt (Real.exp (-2 * linearVPLogAlpha β₀ β₁ t)) =
        Real.exp (-linearVPLogAlpha β₀ β₁ t) := by
    have : Real.exp (-2 * linearVPLogAlpha β₀ β₁ t) =
        (Real.exp (-linearVPLogAlpha β₀ β₁ t)) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [this, Real.sqrt_sq (Real.exp_pos _).le]
  have hlog_term :
      Real.log (1 / Real.sqrt ((1 / (1 : ℝ) ^ 2) * (ρ + 0) ^ 2 + 1)) =
        linearVPLogAlpha β₀ β₁ t := by
    have hinner : (1 / (1 : ℝ) ^ 2) * (ρ + 0) ^ 2 + 1 = ρ ^ 2 + 1 := by ring
    rw [hinner, hsq, hsqrt_exp, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  rw [adjointDPMGammaInv_def, hlog_term]
  have hdisc :
      β₀ ^ 2 + 4 * linearVPLogAlpha β₀ β₁ t * (β₀ - β₁) = ((β₁ - β₀) * t + β₀) ^ 2 := by
    rw [linearVPLogAlpha_def]; ring
  have hlin_pos : 0 ≤ (β₁ - β₀) * t + β₀ := by positivity
  rw [hdisc, Real.sqrt_sq hlin_pos]
  have hne : β₀ - β₁ ≠ 0 := sub_ne_zero.mpr hβ.ne
  field_simp; ring

/-! ### 3. Parameterized Probability Flow Vector Field and Adjoint Diffusion ODE System -/

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The parameterized empirical probability flow vector field
$\boldsymbol{f}_\theta(\boldsymbol{x}, \boldsymbol{z}, t) =
f(t)\boldsymbol{x} + \frac{g(t)^2}{2\sigma_t}\boldsymbol{\epsilon}_\theta(\boldsymbol{x},
\boldsymbol{z}, t)$. -/
@[expose] noncomputable def pfVectorField (f g σ : ℝ → ℝ) (ε : Θ → X → Z → ℝ → X)
    (θ : Θ) (x : X) (z : Z) (t : ℝ) : X :=
  f t • x + (g t ^ 2 / (2 * σ t)) • ε θ x z t

/-- Definitional unfolding of `pfVectorField`. -/
theorem pfVectorField_def (f g σ : ℝ → ℝ) (ε : Θ → X → Z → ℝ → X)
    (θ : Θ) (x : X) (z : Z) (t : ℝ) :
    pfVectorField f g σ ε θ x z t = f t • x + (g t ^ 2 / (2 * σ t)) • ε θ x z t := rfl

/-- Fréchet derivative of the probability flow vector field $\boldsymbol{f}_\theta$ with respect to
the state variable $\boldsymbol{x}$. -/
theorem hasFDerivAt_pfVectorField_x {f g σ : ℝ → ℝ} {ε : Θ → X → Z → ℝ → X}
    {θ : Θ} {x : X} {z : Z} {t : ℝ} {Jx : X →L[ℝ] X}
    (hε : HasFDerivAt (fun x' ↦ ε θ x' z t) Jx x) :
    HasFDerivAt (fun x' ↦ pfVectorField f g σ ε θ x' z t)
      (f t • ContinuousLinearMap.id ℝ X + (g t ^ 2 / (2 * σ t)) • Jx) x :=
  ((hasFDerivAt_id x).const_smul (f t)).add (hε.const_smul (g t ^ 2 / (2 * σ t)))

/-- Adjoint vector-Jacobian product expansion for the state covector
$\boldsymbol{a}_{\boldsymbol{x}}$:
$-\boldsymbol{a}_{\boldsymbol{x}} \circ_L
\frac{\partial \boldsymbol{f}_\theta}{\partial \boldsymbol{x}} =
-f(t)\boldsymbol{a}_{\boldsymbol{x}} -
\frac{g(t)^2}{2\sigma_t}(\boldsymbol{a}_{\boldsymbol{x}} \circ_L J_x)$. -/
theorem adjoint_rhs_pfVectorField_x (f g σ : ℝ → ℝ) (t : ℝ)
    (a_x : X →L[ℝ] ℝ) (Jx : X →L[ℝ] X) :
    -a_x.comp (f t • ContinuousLinearMap.id ℝ X + (g t ^ 2 / (2 * σ t)) • Jx) =
      -(f t • a_x) - (g t ^ 2 / (2 * σ t)) • a_x.comp Jx := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    FunLike.coe_neg, FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul,
    Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, map_add, map_smul, smul_eq_mul]
  ring

/-- Fréchet derivative of the probability flow vector field $\boldsymbol{f}_\theta$ with respect to
the conditioning variable $\boldsymbol{z}$. -/
theorem hasFDerivAt_pfVectorField_z [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f g σ : ℝ → ℝ} {ε : Θ → X → Z → ℝ → X}
    {θ : Θ} {x : X} {z : Z} {t : ℝ} {Jz : Z →L[ℝ] X}
    (hε : HasFDerivAt (fun z' ↦ ε θ x z' t) Jz z) :
    HasFDerivAt (fun z' ↦ pfVectorField f g σ ε θ x z' t)
      ((g t ^ 2 / (2 * σ t)) • Jz) z :=
  (hε.const_smul (g t ^ 2 / (2 * σ t))).const_add (f t • x)

/-- Adjoint vector-Jacobian product expansion for the conditioning covector
$\boldsymbol{a}_{\boldsymbol{z}}$:
$-\boldsymbol{a}_{\boldsymbol{x}} \circ_L
\frac{\partial \boldsymbol{f}_\theta}{\partial \boldsymbol{z}} =
-\frac{g(t)^2}{2\sigma_t}(\boldsymbol{a}_{\boldsymbol{x}} \circ_L J_z)$. -/
theorem adjoint_rhs_pfVectorField_z [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (g σ : ℝ → ℝ) (t : ℝ) (a_x : X →L[ℝ] ℝ) (Jz : Z →L[ℝ] X) :
    -a_x.comp ((g t ^ 2 / (2 * σ t)) • Jz) = -((g t ^ 2 / (2 * σ t)) • a_x.comp Jz) := by
  ext v; simp

/-- Fréchet derivative of the probability flow vector field $\boldsymbol{f}_\theta$ with respect to
the model parameters $\theta$. -/
theorem hasFDerivAt_pfVectorField_theta [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {f g σ : ℝ → ℝ} {ε : Θ → X → Z → ℝ → X}
    {θ : Θ} {x : X} {z : Z} {t : ℝ} {Jθ : Θ →L[ℝ] X}
    (hε : HasFDerivAt (fun θ' ↦ ε θ' x z t) Jθ θ) :
    HasFDerivAt (fun θ' ↦ pfVectorField f g σ ε θ' x z t)
      ((g t ^ 2 / (2 * σ t)) • Jθ) θ :=
  (hε.const_smul (g t ^ 2 / (2 * σ t))).const_add (f t • x)

/-- Adjoint vector-Jacobian product expansion for the parameter covector $\boldsymbol{a}_\theta$:
$-\boldsymbol{a}_{\boldsymbol{x}} \circ_L \frac{\partial \boldsymbol{f}_\theta}{\partial \theta} =
-\frac{g(t)^2}{2\sigma_t}(\boldsymbol{a}_{\boldsymbol{x}} \circ_L J_\theta)$. -/
theorem adjoint_rhs_pfVectorField_theta [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (g σ : ℝ → ℝ) (t : ℝ) (a_x : X →L[ℝ] ℝ) (Jθ : Θ →L[ℝ] X) :
    -a_x.comp ((g t ^ 2 / (2 * σ t)) • Jθ) = -((g t ^ 2 / (2 * σ t)) • a_x.comp Jθ) := by
  ext v; simp

/-! ### 4. Integrating Factor Reduction and Time-Domain Exact Solutions -/

/-- Integrating-factor product rule for the empirical adjoint probability flow ODE:
if $F'(t) = f(t)$ and
$\frac{\mathrm{d}\boldsymbol{a}_{\boldsymbol{x}}}{\mathrm{d}t}(t) =
-f(t)\boldsymbol{a}_{\boldsymbol{x}}(t) -
\frac{g(t)^2}{2\sigma_t}(\boldsymbol{a}_{\boldsymbol{x}}(t) \circ_L J_x(t))$, then
$$\frac{\mathrm{d}}{\mathrm{d}t}\left[e^{F(t)}\boldsymbol{a}_{\boldsymbol{x}}(t)\right] =
-e^{F(t)}\frac{g(t)^2}{2\sigma_t}(\boldsymbol{a}_{\boldsymbol{x}}(t) \circ_L J_x(t)).$$ -/
theorem hasDerivAt_exp_smul_adjoint_x {F f g σ : ℝ → ℝ}
    {a_x : ℝ → X →L[ℝ] ℝ} {Jx : ℝ → X →L[ℝ] X} {t : ℝ}
    (hF : HasDerivAt F (f t) t)
    (ha : HasDerivAt a_x (-(f t • a_x t) - (g t ^ 2 / (2 * σ t)) • (a_x t).comp (Jx t)) t) :
    HasDerivAt (fun u ↦ Real.exp (F u) • a_x u)
      (-(Real.exp (F t) * (g t ^ 2 / (2 * σ t))) • (a_x t).comp (Jx t)) t := by
  convert hF.exp.smul ha using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, FunLike.coe_add, FunLike.coe_sub,
    FunLike.coe_neg, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
  ring

/-- Scale-factor product rule for the empirical adjoint probability flow ODE under a VP drift
$f(t) = \alpha'(t)/\alpha(t)$:
$$\frac{\mathrm{d}}{\mathrm{d}t}\left[\alpha(t)\boldsymbol{a}_{\boldsymbol{x}}(t)\right] =
-\alpha(t)\frac{g(t)^2}{2\sigma_t}(\boldsymbol{a}_{\boldsymbol{x}}(t) \circ_L J_x(t)).$$ -/
theorem hasDerivAt_alpha_smul_adjoint_x {α f g σ : ℝ → ℝ}
    {a_x : ℝ → X →L[ℝ] ℝ} {Jx : ℝ → X →L[ℝ] X} {α' t : ℝ}
    (hα : HasDerivAt α α' t) (hα0 : α t ≠ 0) (hf : f t = α' / α t)
    (ha : HasDerivAt a_x (-(f t • a_x t) - (g t ^ 2 / (2 * σ t)) • (a_x t).comp (Jx t)) t) :
    HasDerivAt (fun u ↦ α u • a_x u)
      (-(α t * (g t ^ 2 / (2 * σ t))) • (a_x t).comp (Jx t)) t := by
  convert hα.smul ha using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, FunLike.coe_add, FunLike.coe_sub,
    FunLike.coe_neg, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul, hf]
  field_simp; ring

/-- VP scale-factor derivative identity in terms of the half log-SNR derivative:
$$\frac{\mathrm{d}}{\mathrm{d}t}\left[\alpha_t \boldsymbol{a}_{\boldsymbol{x}}(t)\right] =
\left(\alpha_t \sigma_t \frac{\mathrm{d}\lambda_t}{\mathrm{d}t}\right) \cdot
(\boldsymbol{a}_{\boldsymbol{x}}(t) \circ_L J_x(t)).$$ -/
theorem hasDerivAt_alpha_smul_adjoint_x_vp {α σ : ℝ → ℝ}
    {a_x : ℝ → X →L[ℝ] ℝ} {Jx : ℝ → X →L[ℝ] X} {t : ℝ}
    (hα : DifferentiableAt ℝ α t) (hσ : DifferentiableAt ℝ σ t)
    (hα0 : α t ≠ 0) (hσ0 : σ t ≠ 0)
    (ha : HasDerivAt a_x
      (-(vpDrift α t • a_x t) - (vpDiffusionSq α σ t / (2 * σ t)) • (a_x t).comp (Jx t)) t) :
    HasDerivAt (fun u ↦ α u • a_x u)
      ((α t * σ t * deriv (halfLogSNR α σ) t) • (a_x t).comp (Jx t)) t := by
  convert hα.hasDerivAt.smul ha using 1
  have hvp := neg_alpha_mul_vpDiffusionSq_div_two_sigma hα hσ hα0 hσ0
  have hdr := vpDrift_eq_deriv_div hα hα0
  ext v
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, FunLike.coe_add, FunLike.coe_sub,
    FunLike.coe_neg, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul, hdr]
  have h1 : α t * (-(deriv α t / α t * a_x t v)) + deriv α t * a_x t v = 0 := by field_simp; ring
  linarith [congrArg (· * a_x t (Jx t v)) hvp]

/-- Time-domain derivative identity for the conditioning covector $\boldsymbol{a}_{\boldsymbol{z}}$
under a VP noise schedule:
$\frac{\mathrm{d}\boldsymbol{a}_{\boldsymbol{z}}}{\mathrm{d}t}(t) =
\left(\sigma_t \frac{\mathrm{d}\lambda_t}{\mathrm{d}t}\right) \cdot
(\boldsymbol{a}_{\boldsymbol{x}}(t) \circ_L J_z(t))$. -/
theorem hasDerivAt_adjoint_z_vp [NormedAddCommGroup Z] [NormedSpace ℝ Z] {α σ : ℝ → ℝ}
    {a_x : ℝ → X →L[ℝ] ℝ} {a_z : ℝ → Z →L[ℝ] ℝ} {Jz : ℝ → Z →L[ℝ] X} {t : ℝ}
    (hα : DifferentiableAt ℝ α t) (hσ : DifferentiableAt ℝ σ t)
    (hα0 : α t ≠ 0) (hσ0 : σ t ≠ 0)
    (ha_z : HasDerivAt a_z (-((vpDiffusionSq α σ t / (2 * σ t)) • (a_x t).comp (Jz t))) t) :
    HasDerivAt a_z ((σ t * deriv (halfLogSNR α σ) t) • (a_x t).comp (Jz t)) t := by
  rwa [← neg_vpDiffusionSq_div_two_sigma hα hσ hα0 hσ0, neg_smul]

/-- Time-domain derivative identity for the parameter covector $\boldsymbol{a}_\theta$ under a VP
noise schedule:
$\frac{\mathrm{d}\boldsymbol{a}_\theta}{\mathrm{d}t}(t) =
\left(\sigma_t \frac{\mathrm{d}\lambda_t}{\mathrm{d}t}\right) \cdot
(\boldsymbol{a}_{\boldsymbol{x}}(t) \circ_L J_\theta(t))$. -/
theorem hasDerivAt_adjoint_theta_vp [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {α σ : ℝ → ℝ}
    {a_x : ℝ → X →L[ℝ] ℝ} {a_θ : ℝ → Θ →L[ℝ] ℝ} {Jθ : ℝ → Θ →L[ℝ] X} {t : ℝ}
    (hα : DifferentiableAt ℝ α t) (hσ : DifferentiableAt ℝ σ t)
    (hα0 : α t ≠ 0) (hσ0 : σ t ≠ 0)
    (ha_θ : HasDerivAt a_θ (-((vpDiffusionSq α σ t / (2 * σ t)) • (a_x t).comp (Jθ t))) t) :
    HasDerivAt a_θ ((σ t * deriv (halfLogSNR α σ) t) • (a_x t).comp (Jθ t)) t := by
  rwa [← neg_vpDiffusionSq_div_two_sigma hα hσ hα0 hσ0, neg_smul]

/-- Exact variation-of-constants solution of the empirical adjoint probability flow ODE in the time
domain using an integrating factor $F$ with $F'(u) = f(u)$:
$$\boldsymbol{a}_{\boldsymbol{x}}(s) =
e^{-(F(s) - F(t))}\boldsymbol{a}_{\boldsymbol{x}}(t) -
\int_t^s e^{-(F(s) - F(u))}\frac{g(u)^2}{2\sigma_u}
(\boldsymbol{a}_{\boldsymbol{x}}(u) \circ_L J_x(u))\,\mathrm{d}u.$$ -/
theorem adjoint_x_exact_time_if {F f g σ : ℝ → ℝ}
    {a_x : ℝ → X →L[ℝ] ℝ} {Jx : ℝ → X →L[ℝ] X} {t s : ℝ}
    (hF : ∀ u ∈ uIcc t s, HasDerivAt F (f u) u)
    (ha : ∀ u ∈ uIcc t s,
      HasDerivAt a_x (-(f u • a_x u) - (g u ^ 2 / (2 * σ u)) • (a_x u).comp (Jx u)) u)
    (hint : IntervalIntegrable
      (fun u ↦ (Real.exp (F u) * (g u ^ 2 / (2 * σ u))) • (a_x u).comp (Jx u)) volume t s) :
    a_x s = Real.exp (-(F s - F t)) • a_x t -
      ∫ u in t..s,
        (Real.exp (-(F s - F u)) * (g u ^ 2 / (2 * σ u))) • (a_x u).comp (Jx u) := by
  have hderiv : ∀ u ∈ uIcc t s,
      HasDerivAt (fun τ ↦ Real.exp (F τ) • a_x τ)
        (-(Real.exp (F u) * (g u ^ 2 / (2 * σ u))) • (a_x u).comp (Jx u)) u :=
    fun u hu ↦ hasDerivAt_exp_smul_adjoint_x (hF u hu) (ha u hu)
  have hint_neg : IntervalIntegrable
      (fun u ↦ -(Real.exp (F u) * (g u ^ 2 / (2 * σ u))) • (a_x u).comp (Jx u)) volume t s := by
    convert hint.neg using 1; ext u v; simp
  have hftc := integral_eq_sub_of_hasDerivAt hderiv hint_neg
  have hpull :
      (∫ u in t..s,
        (Real.exp (-(F s - F u)) * (g u ^ 2 / (2 * σ u))) • (a_x u).comp (Jx u)) =
      Real.exp (-F s) •
        (∫ u in t..s, (Real.exp (F u) * (g u ^ 2 / (2 * σ u))) • (a_x u).comp (Jx u)) := by
    rw [← intervalIntegral.integral_smul]
    refine integral_congr fun u _ ↦ ?_
    rw [smul_smul, ← mul_assoc, ← Real.exp_add]
    have hexp_u : -(F s - F u) = -F s + F u := by ring
    rw [hexp_u]
  have hftc' :
      -(∫ u in t..s, (Real.exp (F u) * (g u ^ 2 / (2 * σ u))) • (a_x u).comp (Jx u)) =
      Real.exp (F s) • a_x s - Real.exp (F t) • a_x t := by
    rw [← intervalIntegral.integral_neg]; convert hftc using 2; ext u v; simp
  rw [hpull]
  have hmul := congrArg (Real.exp (-F s) • ·) hftc'
  simp only [smul_neg, smul_sub, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    one_smul] at hmul
  ext v
  have hv := congrArg (fun L : X →L[ℝ] ℝ ↦ L v) hmul
  simp only [FunLike.coe_neg, FunLike.coe_smul, FunLike.coe_sub, Pi.neg_apply, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul] at hv ⊢
  have hexp : -F s + F t = -(F s - F t) := by ring
  rw [hexp] at hv; linarith

/-- Exact variation-of-constants solution for the state adjoint $\boldsymbol{a}_{\boldsymbol{x}}$
in the time domain under a VP noise schedule $(\alpha, \sigma)$:
$$\boldsymbol{a}_{\boldsymbol{x}}(s) =
\frac{\alpha_t}{\alpha_s}\boldsymbol{a}_{\boldsymbol{x}}(t) +
\frac{1}{\alpha_s}\int_t^s \left(\alpha_u \sigma_u \frac{\mathrm{d}\lambda_u}{\mathrm{d}u}\right)
\cdot (\boldsymbol{a}_{\boldsymbol{x}}(u) \circ_L J_x(u))\,\mathrm{d}u.$$ -/
theorem adjoint_x_exact_time_vp {α σ : ℝ → ℝ}
    {a_x : ℝ → X →L[ℝ] ℝ} {Jx : ℝ → X →L[ℝ] X} {t s : ℝ}
    (hα : ∀ u ∈ uIcc t s, DifferentiableAt ℝ α u)
    (hσ : ∀ u ∈ uIcc t s, DifferentiableAt ℝ σ u)
    (hα0 : ∀ u ∈ uIcc t s, α u ≠ 0)
    (hσ0 : ∀ u ∈ uIcc t s, σ u ≠ 0)
    (ha : ∀ u ∈ uIcc t s, HasDerivAt a_x
      (-(vpDrift α u • a_x u) - (vpDiffusionSq α σ u / (2 * σ u)) • (a_x u).comp (Jx u)) u)
    (hint : IntervalIntegrable
      (fun u ↦ (α u * σ u * deriv (halfLogSNR α σ) u) • (a_x u).comp (Jx u)) volume t s) :
    a_x s = (α t / α s) • a_x t +
      (1 / α s) • ∫ u in t..s,
        (α u * σ u * deriv (halfLogSNR α σ) u) • (a_x u).comp (Jx u) := by
  have hderiv : ∀ u ∈ uIcc t s,
      HasDerivAt (fun τ ↦ α τ • a_x τ)
        ((α u * σ u * deriv (halfLogSNR α σ) u) • (a_x u).comp (Jx u)) u :=
    fun u hu ↦ hasDerivAt_alpha_smul_adjoint_x_vp (hα u hu) (hσ u hu) (hα0 u hu) (hσ0 u hu)
      (ha u hu)
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  have hαs : α s ≠ 0 := hα0 s right_mem_uIcc
  ext v
  simp only [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sub, Pi.add_apply, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul]
  field_simp; ring

/-- Exact solution for the conditioning adjoint $\boldsymbol{a}_{\boldsymbol{z}}$ in the time
domain under a VP noise schedule $(\alpha, \sigma)$:
$$\boldsymbol{a}_{\boldsymbol{z}}(s) =
\boldsymbol{a}_{\boldsymbol{z}}(t) +
\int_t^s \left(\sigma_u \frac{\mathrm{d}\lambda_u}{\mathrm{d}u}\right) \cdot
(\boldsymbol{a}_{\boldsymbol{x}}(u) \circ_L J_z(u))\,\mathrm{d}u.$$ -/
theorem adjoint_z_exact_time_vp [NormedAddCommGroup Z] [NormedSpace ℝ Z] {α σ : ℝ → ℝ}
    {a_x : ℝ → X →L[ℝ] ℝ} {a_z : ℝ → Z →L[ℝ] ℝ} {Jz : ℝ → Z →L[ℝ] X} {t s : ℝ}
    (hα : ∀ u ∈ uIcc t s, DifferentiableAt ℝ α u)
    (hσ : ∀ u ∈ uIcc t s, DifferentiableAt ℝ σ u)
    (hα0 : ∀ u ∈ uIcc t s, α u ≠ 0)
    (hσ0 : ∀ u ∈ uIcc t s, σ u ≠ 0)
    (ha_z : ∀ u ∈ uIcc t s, HasDerivAt a_z
      (-((vpDiffusionSq α σ u / (2 * σ u)) • (a_x u).comp (Jz u))) u)
    (hint : IntervalIntegrable
      (fun u ↦ (σ u * deriv (halfLogSNR α σ) u) • (a_x u).comp (Jz u)) volume t s) :
    a_z s = a_z t +
      ∫ u in t..s, (σ u * deriv (halfLogSNR α σ) u) • (a_x u).comp (Jz u) := by
  have hderiv : ∀ u ∈ uIcc t s,
      HasDerivAt a_z ((σ u * deriv (halfLogSNR α σ) u) • (a_x u).comp (Jz u)) u :=
    fun u hu ↦ hasDerivAt_adjoint_z_vp (hα u hu) (hσ u hu) (hα0 u hu) (hσ0 u hu) (ha_z u hu)
  rw [integral_eq_sub_of_hasDerivAt hderiv hint, add_sub_cancel]

/-- Exact solution for the parameter adjoint $\boldsymbol{a}_\theta$ in the time domain under a VP
noise schedule $(\alpha, \sigma)$:
$$\boldsymbol{a}_\theta(s) =
\boldsymbol{a}_\theta(t) +
\int_t^s \left(\sigma_u \frac{\mathrm{d}\lambda_u}{\mathrm{d}u}\right) \cdot
(\boldsymbol{a}_{\boldsymbol{x}}(u) \circ_L J_\theta(u))\,\mathrm{d}u.$$ -/
theorem adjoint_theta_exact_time_vp [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {α σ : ℝ → ℝ}
    {a_x : ℝ → X →L[ℝ] ℝ} {a_θ : ℝ → Θ →L[ℝ] ℝ} {Jθ : ℝ → Θ →L[ℝ] X} {t s : ℝ}
    (hα : ∀ u ∈ uIcc t s, DifferentiableAt ℝ α u)
    (hσ : ∀ u ∈ uIcc t s, DifferentiableAt ℝ σ u)
    (hα0 : ∀ u ∈ uIcc t s, α u ≠ 0)
    (hσ0 : ∀ u ∈ uIcc t s, σ u ≠ 0)
    (ha_θ : ∀ u ∈ uIcc t s, HasDerivAt a_θ
      (-((vpDiffusionSq α σ u / (2 * σ u)) • (a_x u).comp (Jθ u))) u)
    (hint : IntervalIntegrable
      (fun u ↦ (σ u * deriv (halfLogSNR α σ) u) • (a_x u).comp (Jθ u)) volume t s) :
    a_θ s = a_θ t +
      ∫ u in t..s, (σ u * deriv (halfLogSNR α σ) u) • (a_x u).comp (Jθ u) := by
  have hderiv : ∀ u ∈ uIcc t s,
      HasDerivAt a_θ ((σ u * deriv (halfLogSNR α σ) u) • (a_x u).comp (Jθ u)) u :=
    fun u hu ↦ hasDerivAt_adjoint_theta_vp (hα u hu) (hσ u hu) (hα0 u hu) (hσ0 u hu) (ha_θ u hu)
  rw [integral_eq_sub_of_hasDerivAt hderiv hint, add_sub_cancel]

/-! ### 5. Exact Solution of Adjoint Diffusion ODEs in the Half Log-SNR Domain -/

private theorem hasDerivAt_halfLogSNR_on {α σ : ℝ → ℝ} {t s : ℝ}
    (hα : ∀ u ∈ uIcc t s, DifferentiableAt ℝ α u)
    (hσ : ∀ u ∈ uIcc t s, DifferentiableAt ℝ σ u)
    (hα_pos : ∀ u ∈ uIcc t s, 0 < α u)
    (hσ_pos : ∀ u ∈ uIcc t s, 0 < σ u) :
    ∀ u ∈ uIcc t s, HasDerivAt (halfLogSNR α σ) (deriv (halfLogSNR α σ) u) u := by
  intro u hu
  have h := hasDerivAt_halfLogSNR (hα u hu).hasDerivAt (hσ u hu).hasDerivAt
    (hα_pos u hu).ne' (hσ_pos u hu).ne'
  rwa [h.deriv]

/-- Exact solution for the state adjoint covector $\boldsymbol{a}_{\boldsymbol{x}}(s)$ in the half
log-SNR domain:
$$\boldsymbol{a}_{\boldsymbol{x}}(s) =
\frac{\alpha_t}{\alpha_s}\boldsymbol{a}_{\boldsymbol{x}}(t) +
\frac{1}{\alpha_s}\int_{\lambda_t}^{\lambda_s} \alpha(t_\lambda(\lambda))^2 e^{-\lambda}
(\boldsymbol{a}_{\boldsymbol{x}}(t_\lambda(\lambda)) \circ_L J_x(t_\lambda(\lambda)))
\,\mathrm{d}\lambda.$$ -/
theorem adjoint_x_exact_logSNR {α σ t_lam : ℝ → ℝ}
    {a_x : ℝ → X →L[ℝ] ℝ} {Jx : ℝ → X →L[ℝ] X} {t s : ℝ}
    (hα : ∀ u ∈ uIcc t s, DifferentiableAt ℝ α u)
    (hσ : ∀ u ∈ uIcc t s, DifferentiableAt ℝ σ u)
    (hα_pos : ∀ u ∈ uIcc t s, 0 < α u)
    (hσ_pos : ∀ u ∈ uIcc t s, 0 < σ u)
    (hlam'_cont : ContinuousOn (deriv (halfLogSNR α σ)) (uIcc t s))
    (ht_inv : ∀ u ∈ uIcc t s, t_lam (halfLogSNR α σ u) = u)
    (ht_cont : ContinuousOn t_lam (halfLogSNR α σ '' uIcc t s))
    (hJx_cont : ContinuousOn Jx (uIcc t s))
    (ha : ∀ u ∈ uIcc t s, HasDerivAt a_x
      (-(vpDrift α u • a_x u) - (vpDiffusionSq α σ u / (2 * σ u)) • (a_x u).comp (Jx u)) u) :
    a_x s = (α t / α s) • a_x t +
      (1 / α s) • ∫ l in halfLogSNR α σ t..halfLogSNR α σ s,
        (α (t_lam l) ^ 2 * Real.exp (-l)) • (a_x (t_lam l)).comp (Jx (t_lam l)) := by
  let g : ℝ → X →L[ℝ] ℝ :=
    fun l ↦ (α (t_lam l) ^ 2 * Real.exp (-l)) • (a_x (t_lam l)).comp (Jx (t_lam l))
  have hmaps : MapsTo t_lam (halfLogSNR α σ '' uIcc t s) (uIcc t s) := by
    rintro _ ⟨u, hu, rfl⟩; rw [ht_inv u hu]; exact hu
  have hα_cont : ContinuousOn α (uIcc t s) :=
    fun u hu ↦ (hα u hu).continuousAt.continuousWithinAt
  have ha_cont : ContinuousOn a_x (uIcc t s) :=
    fun u hu ↦ (ha u hu).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn g (halfLogSNR α σ '' uIcc t s) :=
    (((hα_cont.comp ht_cont hmaps).pow 2).mul
      (Real.continuous_exp.comp continuous_neg).continuousOn).smul
      ((ha_cont.comp ht_cont hmaps).clm_comp (hJx_cont.comp ht_cont hmaps))
  have hsub := integral_deriv_smul_comp' (hasDerivAt_halfLogSNR_on hα hσ hα_pos hσ_pos)
    hlam'_cont hg_cont
  have hcongr :
      (∫ u in t..s, (α u * σ u * deriv (halfLogSNR α σ) u) • (a_x u).comp (Jx u)) =
      (∫ u in t..s, deriv (halfLogSNR α σ) u • (g ∘ halfLogSNR α σ) u) := by
    refine integral_congr fun u hu ↦ ?_
    simp only [g, Function.comp_apply, ht_inv u hu,
      sq_mul_exp_neg_halfLogSNR (hα_pos u hu) (hσ_pos u hu), smul_smul, mul_comm]
  have hint_time : IntervalIntegrable
      (fun u ↦ (α u * σ u * deriv (halfLogSNR α σ) u) • (a_x u).comp (Jx u)) volume t s := by
    have hσ_cont : ContinuousOn σ (uIcc t s) :=
      fun u hu ↦ (hσ u hu).continuousAt.continuousWithinAt
    exact (((hα_cont.mul hσ_cont).mul hlam'_cont).smul
      (ha_cont.clm_comp hJx_cont)).intervalIntegrable
  rw [adjoint_x_exact_time_vp hα hσ (fun u hu ↦ (hα_pos u hu).ne')
    (fun u hu ↦ (hσ_pos u hu).ne') ha hint_time, hcongr, hsub]

/-- Exact solution for the conditioning adjoint covector $\boldsymbol{a}_{\boldsymbol{z}}(s)$ in
the half log-SNR domain:
$$\boldsymbol{a}_{\boldsymbol{z}}(s) =
\boldsymbol{a}_{\boldsymbol{z}}(t) +
\int_{\lambda_t}^{\lambda_s} \alpha(t_\lambda(\lambda)) e^{-\lambda}
(\boldsymbol{a}_{\boldsymbol{x}}(t_\lambda(\lambda)) \circ_L J_z(t_\lambda(\lambda)))
\,\mathrm{d}\lambda.$$ -/
theorem adjoint_z_exact_logSNR [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {α σ t_lam : ℝ → ℝ}
    {a_x : ℝ → X →L[ℝ] ℝ} {a_z : ℝ → Z →L[ℝ] ℝ} {Jz : ℝ → Z →L[ℝ] X} {t s : ℝ}
    (hα : ∀ u ∈ uIcc t s, DifferentiableAt ℝ α u)
    (hσ : ∀ u ∈ uIcc t s, DifferentiableAt ℝ σ u)
    (hα_pos : ∀ u ∈ uIcc t s, 0 < α u)
    (hσ_pos : ∀ u ∈ uIcc t s, 0 < σ u)
    (hlam'_cont : ContinuousOn (deriv (halfLogSNR α σ)) (uIcc t s))
    (ht_inv : ∀ u ∈ uIcc t s, t_lam (halfLogSNR α σ u) = u)
    (ht_cont : ContinuousOn t_lam (halfLogSNR α σ '' uIcc t s))
    (ha_x_cont : ContinuousOn a_x (uIcc t s))
    (hJz_cont : ContinuousOn Jz (uIcc t s))
    (ha_z : ∀ u ∈ uIcc t s, HasDerivAt a_z
      (-((vpDiffusionSq α σ u / (2 * σ u)) • (a_x u).comp (Jz u))) u) :
    a_z s = a_z t +
      ∫ l in halfLogSNR α σ t..halfLogSNR α σ s,
        (α (t_lam l) * Real.exp (-l)) • (a_x (t_lam l)).comp (Jz (t_lam l)) := by
  let g : ℝ → Z →L[ℝ] ℝ :=
    fun l ↦ (α (t_lam l) * Real.exp (-l)) • (a_x (t_lam l)).comp (Jz (t_lam l))
  have hmaps : MapsTo t_lam (halfLogSNR α σ '' uIcc t s) (uIcc t s) := by
    rintro _ ⟨u, hu, rfl⟩; rw [ht_inv u hu]; exact hu
  have hα_cont : ContinuousOn α (uIcc t s) :=
    fun u hu ↦ (hα u hu).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn g (halfLogSNR α σ '' uIcc t s) :=
    ((hα_cont.comp ht_cont hmaps).mul
      (Real.continuous_exp.comp continuous_neg).continuousOn).smul
      ((ha_x_cont.comp ht_cont hmaps).clm_comp (hJz_cont.comp ht_cont hmaps))
  have hsub := integral_deriv_smul_comp' (hasDerivAt_halfLogSNR_on hα hσ hα_pos hσ_pos)
    hlam'_cont hg_cont
  have hcongr :
      (∫ u in t..s, (σ u * deriv (halfLogSNR α σ) u) • (a_x u).comp (Jz u)) =
      (∫ u in t..s, deriv (halfLogSNR α σ) u • (g ∘ halfLogSNR α σ) u) := by
    refine integral_congr fun u hu ↦ ?_
    simp only [g, Function.comp_apply, ht_inv u hu,
      mul_exp_neg_halfLogSNR (hα_pos u hu) (hσ_pos u hu), smul_smul, mul_comm]
  have hint_time : IntervalIntegrable
      (fun u ↦ (σ u * deriv (halfLogSNR α σ) u) • (a_x u).comp (Jz u)) volume t s := by
    have hσ_cont : ContinuousOn σ (uIcc t s) :=
      fun u hu ↦ (hσ u hu).continuousAt.continuousWithinAt
    exact ((hσ_cont.mul hlam'_cont).smul (ha_x_cont.clm_comp hJz_cont)).intervalIntegrable
  rw [adjoint_z_exact_time_vp hα hσ (fun u hu ↦ (hα_pos u hu).ne')
    (fun u hu ↦ (hσ_pos u hu).ne') ha_z hint_time, hcongr, hsub]

/-- Exact solution for the parameter adjoint covector $\boldsymbol{a}_\theta(s)$ in the half
log-SNR domain:
$$\boldsymbol{a}_\theta(s) =
\boldsymbol{a}_\theta(t) +
\int_{\lambda_t}^{\lambda_s} \alpha(t_\lambda(\lambda)) e^{-\lambda}
(\boldsymbol{a}_{\boldsymbol{x}}(t_\lambda(\lambda)) \circ_L J_\theta(t_\lambda(\lambda)))
\,\mathrm{d}\lambda.$$ -/
theorem adjoint_theta_exact_logSNR [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {α σ t_lam : ℝ → ℝ}
    {a_x : ℝ → X →L[ℝ] ℝ} {a_θ : ℝ → Θ →L[ℝ] ℝ} {Jθ : ℝ → Θ →L[ℝ] X} {t s : ℝ}
    (hα : ∀ u ∈ uIcc t s, DifferentiableAt ℝ α u)
    (hσ : ∀ u ∈ uIcc t s, DifferentiableAt ℝ σ u)
    (hα_pos : ∀ u ∈ uIcc t s, 0 < α u)
    (hσ_pos : ∀ u ∈ uIcc t s, 0 < σ u)
    (hlam'_cont : ContinuousOn (deriv (halfLogSNR α σ)) (uIcc t s))
    (ht_inv : ∀ u ∈ uIcc t s, t_lam (halfLogSNR α σ u) = u)
    (ht_cont : ContinuousOn t_lam (halfLogSNR α σ '' uIcc t s))
    (ha_x_cont : ContinuousOn a_x (uIcc t s))
    (hJθ_cont : ContinuousOn Jθ (uIcc t s))
    (ha_θ : ∀ u ∈ uIcc t s, HasDerivAt a_θ
      (-((vpDiffusionSq α σ u / (2 * σ u)) • (a_x u).comp (Jθ u))) u) :
    a_θ s = a_θ t +
      ∫ l in halfLogSNR α σ t..halfLogSNR α σ s,
        (α (t_lam l) * Real.exp (-l)) • (a_x (t_lam l)).comp (Jθ (t_lam l)) :=
  adjoint_z_exact_logSNR hα hσ hα_pos hσ_pos hlam'_cont ht_inv ht_cont ha_x_cont hJθ_cont ha_θ

/-- Combined exact solution of the empirical adjoint probability flow ODE system
$(\boldsymbol{a}_{\boldsymbol{x}}, \boldsymbol{a}_{\boldsymbol{z}}, \boldsymbol{a}_\theta)$ in the
half log-SNR domain. -/
theorem adjoint_ode_exact_logSNR
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {α σ t_lam : ℝ → ℝ}
    {a_x : ℝ → X →L[ℝ] ℝ} {a_z : ℝ → Z →L[ℝ] ℝ} {a_θ : ℝ → Θ →L[ℝ] ℝ}
    {Jx : ℝ → X →L[ℝ] X} {Jz : ℝ → Z →L[ℝ] X} {Jθ : ℝ → Θ →L[ℝ] X} {t s : ℝ}
    (hα : ∀ u ∈ uIcc t s, DifferentiableAt ℝ α u)
    (hσ : ∀ u ∈ uIcc t s, DifferentiableAt ℝ σ u)
    (hα_pos : ∀ u ∈ uIcc t s, 0 < α u)
    (hσ_pos : ∀ u ∈ uIcc t s, 0 < σ u)
    (hlam'_cont : ContinuousOn (deriv (halfLogSNR α σ)) (uIcc t s))
    (ht_inv : ∀ u ∈ uIcc t s, t_lam (halfLogSNR α σ u) = u)
    (ht_cont : ContinuousOn t_lam (halfLogSNR α σ '' uIcc t s))
    (hJx_cont : ContinuousOn Jx (uIcc t s))
    (hJz_cont : ContinuousOn Jz (uIcc t s))
    (hJθ_cont : ContinuousOn Jθ (uIcc t s))
    (ha_x : ∀ u ∈ uIcc t s, HasDerivAt a_x
      (-(vpDrift α u • a_x u) - (vpDiffusionSq α σ u / (2 * σ u)) • (a_x u).comp (Jx u)) u)
    (ha_z : ∀ u ∈ uIcc t s, HasDerivAt a_z
      (-((vpDiffusionSq α σ u / (2 * σ u)) • (a_x u).comp (Jz u))) u)
    (ha_θ : ∀ u ∈ uIcc t s, HasDerivAt a_θ
      (-((vpDiffusionSq α σ u / (2 * σ u)) • (a_x u).comp (Jθ u))) u) :
    (a_x s = (α t / α s) • a_x t +
      (1 / α s) • ∫ l in halfLogSNR α σ t..halfLogSNR α σ s,
        (α (t_lam l) ^ 2 * Real.exp (-l)) • (a_x (t_lam l)).comp (Jx (t_lam l))) ∧
    (a_z s = a_z t +
      ∫ l in halfLogSNR α σ t..halfLogSNR α σ s,
        (α (t_lam l) * Real.exp (-l)) • (a_x (t_lam l)).comp (Jz (t_lam l))) ∧
    (a_θ s = a_θ t +
      ∫ l in halfLogSNR α σ t..halfLogSNR α σ s,
        (α (t_lam l) * Real.exp (-l)) • (a_x (t_lam l)).comp (Jθ (t_lam l))) := by
  have ha_x_cont : ContinuousOn a_x (uIcc t s) :=
    fun u hu ↦ (ha_x u hu).continuousAt.continuousWithinAt
  exact ⟨adjoint_x_exact_logSNR hα hσ hα_pos hσ_pos hlam'_cont ht_inv ht_cont hJx_cont ha_x,
    adjoint_z_exact_logSNR hα hσ hα_pos hσ_pos hlam'_cont ht_inv ht_cont ha_x_cont hJz_cont ha_z,
    adjoint_theta_exact_logSNR hα hσ hα_pos hσ_pos hlam'_cont ht_inv ht_cont ha_x_cont hJθ_cont
      ha_θ⟩

/-- Exact solution of the continuous adjoint ODE system of the parameterized probability flow
vector field `pfVectorField (vpDrift α) g σ ε` in the half log-SNR domain, stated directly in
terms of the Fréchet derivatives of the noise prediction network $\boldsymbol{\epsilon}_\theta$
with respect to $\boldsymbol{x}_t$, $\boldsymbol{z}$, and $\theta$. -/
theorem pfAdjoint_ode_exact_logSNR
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {α σ g t_lam : ℝ → ℝ} {ε : Θ → X → Z → ℝ → X}
    {x : ℝ → X} {z : Z} {θ : Θ}
    {a_x : ℝ → X →L[ℝ] ℝ} {a_z : ℝ → Z →L[ℝ] ℝ} {a_θ : ℝ → Θ →L[ℝ] ℝ} {t s : ℝ}
    (hα : ∀ u ∈ uIcc t s, DifferentiableAt ℝ α u)
    (hσ : ∀ u ∈ uIcc t s, DifferentiableAt ℝ σ u)
    (hα_pos : ∀ u ∈ uIcc t s, 0 < α u)
    (hσ_pos : ∀ u ∈ uIcc t s, 0 < σ u)
    (hg_sq : ∀ u ∈ uIcc t s, g u ^ 2 = vpDiffusionSq α σ u)
    (hlam'_cont : ContinuousOn (deriv (halfLogSNR α σ)) (uIcc t s))
    (ht_inv : ∀ u ∈ uIcc t s, t_lam (halfLogSNR α σ u) = u)
    (ht_cont : ContinuousOn t_lam (halfLogSNR α σ '' uIcc t s))
    (hε_x : ∀ u ∈ uIcc t s, DifferentiableAt ℝ (fun x' ↦ ε θ x' z u) (x u))
    (hε_z : ∀ u ∈ uIcc t s, DifferentiableAt ℝ (fun z' ↦ ε θ (x u) z' u) z)
    (hε_θ : ∀ u ∈ uIcc t s, DifferentiableAt ℝ (fun θ' ↦ ε θ' (x u) z u) θ)
    (hJx_cont : ContinuousOn (fun u ↦ fderiv ℝ (fun x' ↦ ε θ x' z u) (x u)) (uIcc t s))
    (hJz_cont : ContinuousOn (fun u ↦ fderiv ℝ (fun z' ↦ ε θ (x u) z' u) z) (uIcc t s))
    (hJθ_cont : ContinuousOn (fun u ↦ fderiv ℝ (fun θ' ↦ ε θ' (x u) z u) θ) (uIcc t s))
    (ha_x : ∀ u ∈ uIcc t s, HasDerivAt a_x
      (-(a_x u).comp
        (fderiv ℝ (fun x' ↦ pfVectorField (vpDrift α) g σ ε θ x' z u) (x u))) u)
    (ha_z : ∀ u ∈ uIcc t s, HasDerivAt a_z
      (-(a_x u).comp
        (fderiv ℝ (fun z' ↦ pfVectorField (vpDrift α) g σ ε θ (x u) z' u) z)) u)
    (ha_θ : ∀ u ∈ uIcc t s, HasDerivAt a_θ
      (-(a_x u).comp
        (fderiv ℝ (fun θ' ↦ pfVectorField (vpDrift α) g σ ε θ' (x u) z u) θ)) u) :
    (a_x s = (α t / α s) • a_x t +
      (1 / α s) • ∫ l in halfLogSNR α σ t..halfLogSNR α σ s,
        (α (t_lam l) ^ 2 * Real.exp (-l)) •
          (a_x (t_lam l)).comp (fderiv ℝ (fun x' ↦ ε θ x' z (t_lam l)) (x (t_lam l)))) ∧
    (a_z s = a_z t +
      ∫ l in halfLogSNR α σ t..halfLogSNR α σ s,
        (α (t_lam l) * Real.exp (-l)) •
          (a_x (t_lam l)).comp (fderiv ℝ (fun z' ↦ ε θ (x (t_lam l)) z' (t_lam l)) z)) ∧
    (a_θ s = a_θ t +
      ∫ l in halfLogSNR α σ t..halfLogSNR α σ s,
        (α (t_lam l) * Real.exp (-l)) •
          (a_x (t_lam l)).comp (fderiv ℝ (fun θ' ↦ ε θ' (x (t_lam l)) z (t_lam l)) θ)) := by
  refine adjoint_ode_exact_logSNR
    (Jx := fun u ↦ fderiv ℝ (fun x' ↦ ε θ x' z u) (x u))
    (Jz := fun u ↦ fderiv ℝ (fun z' ↦ ε θ (x u) z' u) z)
    (Jθ := fun u ↦ fderiv ℝ (fun θ' ↦ ε θ' (x u) z u) θ)
    hα hσ hα_pos hσ_pos hlam'_cont ht_inv ht_cont
    hJx_cont hJz_cont hJθ_cont (fun u hu ↦ ?_) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
  · have hfd := (hasFDerivAt_pfVectorField_x (f := vpDrift α) (g := g) (σ := σ)
      (hε_x u hu).hasFDerivAt).fderiv
    have hrhs := adjoint_rhs_pfVectorField_x (vpDrift α) g σ u (a_x u)
      (fderiv ℝ (fun x' ↦ ε θ x' z u) (x u))
    have h := ha_x u hu
    rw [hfd, hrhs, hg_sq u hu] at h
    exact h
  · have hfd := (hasFDerivAt_pfVectorField_z (f := vpDrift α) (g := g) (σ := σ)
      (hε_z u hu).hasFDerivAt).fderiv
    have hrhs := adjoint_rhs_pfVectorField_z g σ u (a_x u)
      (fderiv ℝ (fun z' ↦ ε θ (x u) z' u) z)
    have h := ha_z u hu
    rw [hfd, hrhs, hg_sq u hu] at h
    exact h
  · have hfd := (hasFDerivAt_pfVectorField_theta (f := vpDrift α) (g := g) (σ := σ)
      (hε_θ u hu).hasFDerivAt).fderiv
    have hrhs := adjoint_rhs_pfVectorField_theta g σ u (a_x u)
      (fderiv ℝ (fun θ' ↦ ε θ' (x u) z u) θ)
    have h := ha_θ u hu
    rw [hfd, hrhs, hg_sq u hu] at h
    exact h

/-! ### 6. Concrete Non-Vacuity Benchmark on `EuclideanSpace ℝ (Fin 2)` -/

/-- Analytic inverse $t_\lambda(\lambda)$ of the half log-SNR schedule
$\lambda_t = \log(\alpha_t / \sigma_t)$ for the linear VP noise schedule:
$$t_\lambda(\lambda) = \frac{-\beta_0 + \sqrt{\beta_0^2 +
2(\beta_1 - \beta_0)\log(1 + e^{-2\lambda})}}{\beta_1 - \beta_0}.$$ -/
@[expose] noncomputable def linearVPInvHalfLogSNR (β₀ β₁ l : ℝ) : ℝ :=
  (-β₀ + Real.sqrt (β₀ ^ 2 + 2 * (β₁ - β₀) * Real.log (1 + Real.exp (-2 * l)))) / (β₁ - β₀)

/-- Definitional unfolding of `linearVPInvHalfLogSNR`. -/
theorem linearVPInvHalfLogSNR_def (β₀ β₁ l : ℝ) :
    linearVPInvHalfLogSNR β₀ β₁ l =
      (-β₀ + Real.sqrt (β₀ ^ 2 + 2 * (β₁ - β₀) * Real.log (1 + Real.exp (-2 * l)))) /
        (β₁ - β₀) := rfl

/-- Continuity of `linearVPInvHalfLogSNR β₀ β₁` across $\mathbb{R}$. -/
theorem continuous_linearVPInvHalfLogSNR (β₀ β₁ : ℝ) :
    Continuous (linearVPInvHalfLogSNR β₀ β₁) := by
  unfold linearVPInvHalfLogSNR
  have hpos : ∀ l : ℝ, 1 + Real.exp (-2 * l) ≠ 0 := fun l ↦ by linarith [Real.exp_pos (-2 * l)]
  have hlog : Continuous (fun l : ℝ ↦ Real.log (1 + Real.exp (-2 * l))) :=
    (continuous_const.add (Real.continuous_exp.comp (continuous_const.mul continuous_id))).log hpos
  exact (continuous_const.add (Real.continuous_sqrt.comp
    (continuous_const.add (continuous_const.mul hlog)))).div_const _

/-- For $0 < \beta_0 < \beta_1$ and $u > 0$, `linearVPInvHalfLogSNR` is a left inverse of
`halfLogSNR (linearVPAlpha β₀ β₁) (linearVPSigma β₀ β₁)`. -/
theorem linearVPInvHalfLogSNR_halfLogSNR {β₀ β₁ u : ℝ}
    (hβ₀ : 0 < β₀) (hβ : β₀ < β₁) (hu : 0 < u) :
    linearVPInvHalfLogSNR β₀ β₁
      (halfLogSNR (linearVPAlpha β₀ β₁) (linearVPSigma β₀ β₁) u) = u := by
  set α := linearVPAlpha β₀ β₁
  set σ := linearVPSigma β₀ β₁
  have hα_pos : 0 < α u := linearVPAlpha_pos β₀ β₁ u
  have hσ_pos : 0 < σ u := linearVPSigma_pos hβ₀ hβ.le hu
  have hexp2 : Real.exp (-2 * halfLogSNR α σ u) = σ u ^ 2 / α u ^ 2 := by
    have h1 : -2 * halfLogSNR α σ u = 2 * (-halfLogSNR α σ u) := by ring
    rw [h1, mul_comm, Real.exp_mul, Real.rpow_two, exp_neg_halfLogSNR hα_pos hσ_pos, div_pow]
  have hσ_sq : σ u ^ 2 = 1 - α u ^ 2 := Real.sq_sqrt (linearVPSigmaSq_pos hβ₀ hβ.le hu).le
  have h1_add : 1 + Real.exp (-2 * halfLogSNR α σ u) =
      Real.exp (-2 * linearVPLogAlpha β₀ β₁ u) := by
    rw [hexp2, hσ_sq]
    have hα_ne : α u ^ 2 ≠ 0 := pow_ne_zero 2 hα_pos.ne'
    have halg : 1 + (1 - α u ^ 2) / α u ^ 2 = (α u ^ 2)⁻¹ := by field_simp; ring
    rw [halg, linearVPAlpha_sq, ← Real.exp_neg]; congr 1; rw [linearVPLogAlpha_def]; ring
  rw [linearVPInvHalfLogSNR, h1_add, Real.log_exp]
  have hdisc : β₀ ^ 2 + 2 * (β₁ - β₀) * (-2 * linearVPLogAlpha β₀ β₁ u) =
      ((β₁ - β₀) * u + β₀) ^ 2 := by rw [linearVPLogAlpha_def]; ring
  have hlin_pos : 0 ≤ (β₁ - β₀) * u + β₀ := by
    have : 0 ≤ β₁ - β₀ := (sub_pos.mpr hβ).le
    positivity
  rw [hdisc, Real.sqrt_sq hlin_pos]
  have hne : β₁ - β₀ ≠ 0 := sub_ne_zero.mpr hβ.ne'
  field_simp; ring

/-- First coordinate linear functional $(v_0, v_1) \mapsto v_0$ on
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def benchmarkCovector0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj (0 : Fin 2)

/-- Second coordinate linear functional $(v_0, v_1) \mapsto v_1$ on
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def benchmarkCovector1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj (1 : Fin 2)

/-- Nilpotent shift operator $N(v_0, v_1) = (0, v_0)$ on `EuclideanSpace ℝ (Fin 2)`, defined as the
rank-one operator $v \mapsto v_0 e_1$. -/
@[expose] noncomputable def benchmarkShiftOp :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  benchmarkCovector0.smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

/-- The shift operator `benchmarkShiftOp` is non-zero. -/
theorem benchmarkShiftOp_ne_zero : benchmarkShiftOp ≠ 0 := by
  intro h
  have hv := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
    benchmarkCovector1 (L (EuclideanSpace.single 0 1))) h
  simp [benchmarkShiftOp, benchmarkCovector0, benchmarkCovector1] at hv

/-- Composition of `benchmarkCovector1` with `benchmarkShiftOp` yields `benchmarkCovector0`. -/
@[simp]
theorem benchmarkCovector1_comp_shiftOp :
    benchmarkCovector1.comp benchmarkShiftOp = benchmarkCovector0 := by
  ext v; simp [benchmarkShiftOp, benchmarkCovector0, benchmarkCovector1]

/-- Composition of `benchmarkCovector0` with `benchmarkShiftOp` vanishes ($N^2 = 0$). -/
@[simp]
theorem benchmarkCovector0_comp_shiftOp :
    benchmarkCovector0.comp benchmarkShiftOp = 0 := by
  ext v; simp [benchmarkShiftOp, benchmarkCovector0]

/-- Concrete parameterized noise prediction network
$\boldsymbol{\epsilon}_\theta(\boldsymbol{x}, \boldsymbol{z}, u) =
\frac{1}{\alpha_u} N \boldsymbol{x} + \boldsymbol{z} + \theta$ on `EuclideanSpace ℝ (Fin 2)` for
the linear VP schedule with $\beta_0 = 1/10, \beta_1 = 20$. -/
@[expose] noncomputable def benchmarkNoiseNet
    (θ x z : EuclideanSpace ℝ (Fin 2)) (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (1 / linearVPAlpha (1 / 10) 20 u) • benchmarkShiftOp x + z + θ

/-- Exact closed-form state adjoint trajectory $\boldsymbol{a}_{\boldsymbol{x}}(u)$ on
`EuclideanSpace ℝ (Fin 2)` for `benchmarkNoiseNet`:
$$\boldsymbol{a}_{\boldsymbol{x}}(u) =
\frac{1}{\alpha_u}\left(e_1^* - \frac{\sigma_u}{\alpha_u} e_0^*\right).$$ -/
@[expose] noncomputable def benchmarkAdjointX (u : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (1 / linearVPAlpha (1 / 10) 20 u) •
    (benchmarkCovector1 -
      (linearVPSigma (1 / 10) 20 u / linearVPAlpha (1 / 10) 20 u) • benchmarkCovector0)

/-- Exact closed-form conditioning and parameter adjoint trajectory
$\boldsymbol{a}_{\boldsymbol{z}}(u) = \boldsymbol{a}_\theta(u)$ on `EuclideanSpace ℝ (Fin 2)` for
`benchmarkNoiseNet`:
$$\boldsymbol{a}_{\boldsymbol{z}}(u) =
-\frac{\sigma_u}{\alpha_u} e_1^* +
\frac{1}{2}\left(\frac{\sigma_u}{\alpha_u}\right)^2 e_0^*.$$ -/
@[expose] noncomputable def benchmarkAdjointZ (u : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  -(linearVPSigma (1 / 10) 20 u / linearVPAlpha (1 / 10) 20 u) • benchmarkCovector1 +
    ((1 / 2 : ℝ) * (linearVPSigma (1 / 10) 20 u / linearVPAlpha (1 / 10) 20 u) ^ 2) •
      benchmarkCovector0

/-- Concrete non-vacuity verification on `EuclideanSpace ℝ (Fin 2)`: the linear VP schedule with
$\beta_0 = 1/10, \beta_1 = 20$ on $[1/4, 3/4]$ and the non-degenerate noise network
`benchmarkNoiseNet` jointly satisfy every hypothesis of `adjoint_ode_exact_logSNR` and satisfy its
exact log-SNR integral equations. -/
theorem benchmark_adjoint_ode_exact_logSNR :
    let α := linearVPAlpha (1 / 10) 20
    let σ := linearVPSigma (1 / 10) 20
    let t_lam := linearVPInvHalfLogSNR (1 / 10) 20
    let Jx := fun u : ℝ ↦ (1 / α u) • benchmarkShiftOp
    let Jz := fun _ : ℝ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let Jθ := fun _ : ℝ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    (∀ θ x z u, HasFDerivAt (fun x' ↦ benchmarkNoiseNet θ x' z u) (Jx u) x) ∧
    (∀ θ x z u, HasFDerivAt (fun z' ↦ benchmarkNoiseNet θ x z' u) (Jz u) z) ∧
    (∀ θ x z u, HasFDerivAt (fun θ' ↦ benchmarkNoiseNet θ' x z u) (Jθ u) θ) ∧
    (Jx (1 / 4) ≠ 0 ∧ Jz (1 / 4) ≠ 0 ∧ Jθ (1 / 4) ≠ 0) ∧
    (benchmarkAdjointX (3 / 4) =
      (α (1 / 4) / α (3 / 4)) • benchmarkAdjointX (1 / 4) +
      (1 / α (3 / 4)) • ∫ l in halfLogSNR α σ (1 / 4)..halfLogSNR α σ (3 / 4),
        (α (t_lam l) ^ 2 * Real.exp (-l)) • (benchmarkAdjointX (t_lam l)).comp (Jx (t_lam l))) ∧
    (benchmarkAdjointZ (3 / 4) =
      benchmarkAdjointZ (1 / 4) +
      ∫ l in halfLogSNR α σ (1 / 4)..halfLogSNR α σ (3 / 4),
        (α (t_lam l) * Real.exp (-l)) • (benchmarkAdjointX (t_lam l)).comp (Jz (t_lam l))) ∧
    (benchmarkAdjointZ (3 / 4) =
      benchmarkAdjointZ (1 / 4) +
      ∫ l in halfLogSNR α σ (1 / 4)..halfLogSNR α σ (3 / 4),
        (α (t_lam l) * Real.exp (-l)) • (benchmarkAdjointX (t_lam l)).comp (Jθ (t_lam l))) := by
  intro α σ t_lam Jx Jz Jθ
  have hβ₀ : (0 : ℝ) < 1 / 10 := by norm_num
  have hβ : (1 / 10 : ℝ) < 20 := by norm_num
  have hle : (1 / 4 : ℝ) ≤ 3 / 4 := by norm_num
  have hu_pos : ∀ u ∈ uIcc (1 / 4 : ℝ) (3 / 4), 0 < u := by
    intro u hu; rw [uIcc_of_le hle] at hu; linarith [hu.1]
  have hα_pos : ∀ u ∈ uIcc (1 / 4 : ℝ) (3 / 4), 0 < α u :=
    fun u _ ↦ linearVPAlpha_pos (1 / 10) 20 u
  have hσSq_pos : ∀ u ∈ uIcc (1 / 4 : ℝ) (3 / 4), 0 < linearVPSigmaSq (1 / 10) 20 u :=
    fun u hu ↦ linearVPSigmaSq_pos hβ₀ hβ.le (hu_pos u hu)
  have hσ_pos : ∀ u ∈ uIcc (1 / 4 : ℝ) (3 / 4), 0 < σ u :=
    fun u hu ↦ linearVPSigma_pos hβ₀ hβ.le (hu_pos u hu)
  have hα_diff : ∀ u ∈ uIcc (1 / 4 : ℝ) (3 / 4), DifferentiableAt ℝ α u :=
    fun u _ ↦ (hasDerivAt_linearVPAlpha (1 / 10) 20 u).differentiableAt
  have hσ_diff : ∀ u ∈ uIcc (1 / 4 : ℝ) (3 / 4), DifferentiableAt ℝ σ u :=
    fun u hu ↦ (hasDerivAt_linearVPSigma (hσSq_pos u hu)).differentiableAt
  have hlam'_cont : ContinuousOn (deriv (halfLogSNR α σ)) (uIcc (1 / 4 : ℝ) (3 / 4)) := by
    have hcongr : EqOn (deriv (halfLogSNR α σ))
        (fun u ↦ (-((20 - 1 / 10) / 2) * u - (1 / 10) / 2) -
          (((20 - 1 / 10) * u + 1 / 10) *
            Real.exp (-((20 - 1 / 10) / 2) * u ^ 2 - (1 / 10) * u)) /
            (2 * linearVPSigmaSq (1 / 10) 20 u))
        (uIcc (1 / 4 : ℝ) (3 / 4)) := by
      intro u hu
      rw [deriv_halfLogSNR (hα_diff u hu) (hσ_diff u hu) (hα_pos u hu).ne' (hσ_pos u hu).ne']
      have h1 : deriv α u / α u = -((20 - 1 / 10) / 2) * u - (1 / 10) / 2 := by
        rw [← vpDrift_eq_deriv_div (hα_diff u hu) (hα_pos u hu).ne', vpDrift_linearVPAlpha]
      have h2 : deriv σ u / σ u =
          (((20 - 1 / 10) * u + 1 / 10) *
            Real.exp (-((20 - 1 / 10) / 2) * u ^ 2 - (1 / 10) * u)) /
            (2 * linearVPSigmaSq (1 / 10) 20 u) := by
        rw [(hasDerivAt_linearVPSigma (hσSq_pos u hu)).deriv, div_div, mul_assoc, ← sq,
          linearVPSigma_def, Real.sq_sqrt (hσSq_pos u hu).le]
      rw [h1, h2]
    refine ContinuousOn.congr ?_ hcongr
    have hnum1 : ContinuousOn (fun u : ℝ ↦ -((20 - 1 / 10) / 2) * u - (1 / 10) / 2)
        (uIcc (1 / 4 : ℝ) (3 / 4)) :=
      ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
    have hnum2 : ContinuousOn
        (fun u : ℝ ↦ ((20 - 1 / 10) * u + 1 / 10) *
          Real.exp (-((20 - 1 / 10) / 2) * u ^ 2 - (1 / 10) * u))
        (uIcc (1 / 4 : ℝ) (3 / 4)) :=
      (((continuous_const.mul continuous_id).add continuous_const).mul
        (Real.continuous_exp.comp
          (((continuous_const.mul (continuous_id.pow 2)).sub
            (continuous_const.mul continuous_id))))).continuousOn
    have hden : ContinuousOn (fun u : ℝ ↦ 2 * linearVPSigmaSq (1 / 10) 20 u)
        (uIcc (1 / 4 : ℝ) (3 / 4)) :=
      continuous_const.continuousOn.mul
        (fun u _ ↦ (hasDerivAt_linearVPSigmaSq (1 / 10) 20 u).continuousAt.continuousWithinAt)
    exact hnum1.sub (hnum2.div hden fun u hu ↦ by linarith [hσSq_pos u hu])
  have ht_inv : ∀ u ∈ uIcc (1 / 4 : ℝ) (3 / 4), t_lam (halfLogSNR α σ u) = u :=
    fun u hu ↦ linearVPInvHalfLogSNR_halfLogSNR hβ₀ hβ (hu_pos u hu)
  have ht_cont : ContinuousOn t_lam (halfLogSNR α σ '' uIcc (1 / 4 : ℝ) (3 / 4)) :=
    (continuous_linearVPInvHalfLogSNR (1 / 10) 20).continuousOn
  have hJx_cont : ContinuousOn Jx (uIcc (1 / 4 : ℝ) (3 / 4)) := by
    have hα_cont : ContinuousOn α (uIcc (1 / 4 : ℝ) (3 / 4)) :=
      fun u hu ↦ (hα_diff u hu).continuousAt.continuousWithinAt
    exact (continuousOn_const.div hα_cont fun u hu ↦ (hα_pos u hu).ne').smul continuousOn_const
  have hJz_cont : ContinuousOn Jz (uIcc (1 / 4 : ℝ) (3 / 4)) := continuousOn_const
  have hJθ_cont : ContinuousOn Jθ (uIcc (1 / 4 : ℝ) (3 / 4)) := continuousOn_const
  have hcomp_Jx : ∀ u : ℝ, (benchmarkAdjointX u).comp (Jx u) =
      (1 / α u ^ 2) • benchmarkCovector0 := by
    intro u
    simp only [benchmarkAdjointX, Jx, α, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.sub_comp,
      benchmarkCovector1_comp_shiftOp, benchmarkCovector0_comp_shiftOp,
      smul_zero, sub_zero, smul_smul]
    congr 1; ring
  have ha_x : ∀ u ∈ uIcc (1 / 4 : ℝ) (3 / 4), HasDerivAt benchmarkAdjointX
      (-(vpDrift α u • benchmarkAdjointX u) -
        (vpDiffusionSq α σ u / (2 * σ u)) • (benchmarkAdjointX u).comp (Jx u)) u := by
    intro u hu
    have hαu := hα_diff u hu
    have hσu := hσ_diff u hu
    have hα0 := (hα_pos u hu).ne'
    have hσ0 := (hσ_pos u hu).ne'
    have hratio := hasDerivAt_sigma_div_alpha hαu hσu hα0 hσ0
    have hinv_α : HasDerivAt (fun s ↦ 1 / α s) (-(vpDrift α u) * (1 / α u)) u := by
      rw [vpDrift_eq_deriv_div hαu hα0]
      convert (hasDerivAt_const u (1 : ℝ)).div hαu.hasDerivAt hα0 using 1
      field_simp; ring
    have hinter : HasDerivAt
        (fun s ↦ benchmarkCovector1 - (σ s / α s) • benchmarkCovector0)
        (((σ u / α u) * deriv (halfLogSNR α σ) u) • benchmarkCovector0) u := by
      have hsmul : HasDerivAt (fun s ↦ (σ s / α s) • benchmarkCovector0)
          ((-(σ u / α u) * deriv (halfLogSNR α σ) u) • benchmarkCovector0) u :=
        hratio.smul_const benchmarkCovector0
      have hsub : HasDerivAt (fun s ↦ benchmarkCovector1 - (σ s / α s) • benchmarkCovector0)
          (0 - (-(σ u / α u) * deriv (halfLogSNR α σ) u) • benchmarkCovector0) u :=
        (hasDerivAt_const u benchmarkCovector1).sub hsmul
      convert hsub using 1; ext v; simp
    have hprod : HasDerivAt benchmarkAdjointX
        ((1 / α u) • (((σ u / α u) * deriv (halfLogSNR α σ) u) • benchmarkCovector0) +
          (-(vpDrift α u) * (1 / α u)) •
            (benchmarkCovector1 - (σ u / α u) • benchmarkCovector0)) u :=
      hinv_α.smul hinter
    convert hprod using 1
    rw [hcomp_Jx u]
    have hvp := neg_vpDiffusionSq_div_two_sigma hαu hσu hα0 hσ0
    ext v
    simp only [benchmarkAdjointX, FunLike.coe_sub, FunLike.coe_neg, FunLike.coe_smul,
      FunLike.coe_add, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have hvp' : -(vpDiffusionSq α σ u / (2 * σ u)) * (1 / α u ^ 2) =
        1 / α u * (σ u / α u * deriv (halfLogSNR α σ) u) := by rw [hvp]; field_simp
    change -(vpDrift α u * (1 / α u * (benchmarkCovector1 v - σ u / α u * benchmarkCovector0 v))) -
        vpDiffusionSq α σ u / (2 * σ u) * (1 / α u ^ 2 * benchmarkCovector0 v) =
      1 / α u * (σ u / α u * deriv (halfLogSNR α σ) u * benchmarkCovector0 v) +
        -vpDrift α u * (1 / α u) * (benchmarkCovector1 v - σ u / α u * benchmarkCovector0 v)
    linarith [congrArg (· * benchmarkCovector0 v) hvp']
  have ha_z : ∀ u ∈ uIcc (1 / 4 : ℝ) (3 / 4), HasDerivAt benchmarkAdjointZ
      (-((vpDiffusionSq α σ u / (2 * σ u)) • (benchmarkAdjointX u).comp (Jz u))) u := by
    intro u hu
    have hαu := hα_diff u hu
    have hσu := hσ_diff u hu
    have hα0 := (hα_pos u hu).ne'
    have hσ0 := (hσ_pos u hu).ne'
    have hratio := hasDerivAt_sigma_div_alpha hαu hσu hα0 hσ0
    have hneg_ratio : HasDerivAt (fun s ↦ -(σ s / α s))
        (-(-(σ u / α u) * deriv (halfLogSNR α σ) u)) u := hratio.neg
    have hterm1 : HasDerivAt (fun s ↦ -(σ s / α s) • benchmarkCovector1)
        ((-(-(σ u / α u) * deriv (halfLogSNR α σ) u)) • benchmarkCovector1) u := by
      simpa [neg_smul] using hneg_ratio.smul_const benchmarkCovector1
    have hpow_ratio : HasDerivAt (fun s ↦ (σ s / α s) ^ 2)
        (2 * (σ u / α u) ^ (2 - 1) * (-(σ u / α u) * deriv (halfLogSNR α σ) u)) u :=
      hratio.pow 2
    have hterm2 : HasDerivAt
        (fun s ↦ ((1 / 2 : ℝ) * (σ s / α s) ^ 2) • benchmarkCovector0)
        (((1 / 2 : ℝ) * (2 * (σ u / α u) ^ (2 - 1) *
          (-(σ u / α u) * deriv (halfLogSNR α σ) u))) • benchmarkCovector0) u :=
      (hpow_ratio.const_mul (1 / 2 : ℝ)).smul_const benchmarkCovector0
    have hsum : HasDerivAt benchmarkAdjointZ
        ((-(-(σ u / α u) * deriv (halfLogSNR α σ) u)) • benchmarkCovector1 +
          ((1 / 2 : ℝ) * (2 * (σ u / α u) ^ (2 - 1) *
            (-(σ u / α u) * deriv (halfLogSNR α σ) u))) • benchmarkCovector0) u :=
      hterm1.add hterm2
    convert hsum using 1
    have hvp := neg_vpDiffusionSq_div_two_sigma hαu hσu hα0 hσ0
    ext v
    change -(vpDiffusionSq α σ u / (2 * σ u) *
        (1 / α u * (benchmarkCovector1 v - σ u / α u * benchmarkCovector0 v))) =
      -(-(σ u / α u) * deriv (halfLogSNR α σ) u) * benchmarkCovector1 v +
        1 / 2 * (2 * (σ u / α u) ^ (2 - 1) * (-(σ u / α u) * deriv (halfLogSNR α σ) u)) *
          benchmarkCovector0 v
    rw [← neg_mul, hvp]; ring
  have hmain := adjoint_ode_exact_logSNR hα_diff hσ_diff hα_pos hσ_pos hlam'_cont ht_inv ht_cont
    hJx_cont hJz_cont hJθ_cont ha_x ha_z ha_z
  refine ⟨?_, ?_, ?_, ?_, hmain.1, hmain.2.1, hmain.2.2⟩
  · intro θ x z u
    unfold benchmarkNoiseNet
    have h1 : HasFDerivAt (fun x' ↦ (1 / α u) • benchmarkShiftOp x') (Jx u) x :=
      benchmarkShiftOp.hasFDerivAt.const_smul (1 / α u)
    exact (h1.add_const z).add_const θ
  · intro θ x z u
    unfold benchmarkNoiseNet
    exact ((hasFDerivAt_id z).const_add ((1 / α u) • benchmarkShiftOp x)).add_const θ
  · intro θ x z u
    unfold benchmarkNoiseNet
    exact (hasFDerivAt_id θ).const_add ((1 / α u) • benchmarkShiftOp x + z)
  · refine ⟨?_, ?_, ?_⟩
    · exact smul_ne_zero (one_div_ne_zero (linearVPAlpha_pos (1 / 10) 20 (1 / 4)).ne')
        benchmarkShiftOp_ne_zero
    · intro h
      have hv := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
        benchmarkCovector0 (L (EuclideanSpace.single 0 1))) h
      simp [Jz, benchmarkCovector0] at hv
    · intro h
      have hv := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
        benchmarkCovector0 (L (EuclideanSpace.single 0 1))) h
      simp [Jθ, benchmarkCovector0] at hv

end Papers.arxiv_2405_15020
