module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Burhan Wafai, Sarbani Ghose, Chinmoy Kundu, Ankit Dubey, and Mark F. Flanagan, "Opportunistic
User Scheduling for Secure RIS-aided Wireless Communications", arXiv:2403.02963 (v1),
https://arxiv.org/abs/2403.02963. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Improper Gaussian-Tail Integrals, 3-Exponential Q-Approximation, and Multinomial Simplex

This module provides the analytic integration primitives, the 3-term exponential approximation of
the Gaussian $Q$-function, and the 3-dimensional multinomial simplex combinatorics required for the
closed-form secrecy outage probability derivations in `arXiv:2403.02963v1`.

## Main declarations

- **Improper Gaussian-tail and exponential integrals**:
  - `Papers.«arxiv-2403.02963».risTailIntegrand`, `Papers.«arxiv-2403.02963».expDensity`,
    `Papers.«arxiv-2403.02963».risTailIntegral`, `Papers.«arxiv-2403.02963».risTailIntegral_def`,
    `Papers.«arxiv-2403.02963».risTailIntegral_eq_paper_form`: closed-form evaluation of
    $\int_{x_0}^{\infty} \frac{1}{2} \exp\!\left(-\frac{(\sqrt{c + \alpha x} - \mu)^2}{2 v}\right)
    \frac{1}{l} \exp\!\left(-\frac{x}{l}\right) dx$ via the Fundamental Theorem of Calculus
    (`MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg`).
  - `Papers.«arxiv-2403.02963».integrableOn_risTailIntegrand`,
    `Papers.«arxiv-2403.02963».integral_Ioi_risTailIntegrand`:
    integrability and improper integral identity unifying Appendices A–D.
  - `Papers.«arxiv-2403.02963».integrableOn_Ioi_expDensity`,
    `Papers.«arxiv-2403.02963».integral_Ioc_expDensity`,
    `Papers.«arxiv-2403.02963».integral_Ioi_exp_mul_expDensity`:
    exact exponential density integrals on $(0, \infty)$ and $(0, b]$.
- **Three-exponential $Q$-function approximation**:
  - `Papers.«arxiv-2403.02963».qApproxWeight`, `Papers.«arxiv-2403.02963».qApproxRate`,
    `Papers.«arxiv-2403.02963».qApproxSum`, `Papers.«arxiv-2403.02963».qApprox3`: 3-exponential
    approximation to $Q(z)$ on $\mathbb{R}$, with `Papers.«arxiv-2403.02963».qApprox3_nonneg`,
    `Papers.«arxiv-2403.02963».qApprox3_le_one`, and
    `Papers.«arxiv-2403.02963».measurable_qApprox3`.
- **Simplex $\mathcal{S}_m$ (`Finset.piAntidiag Finset.univ m`) and multinomial expansion**:
  - `Papers.«arxiv-2403.02963».simplexWeightedRate`, `Papers.«arxiv-2403.02963».simplexCoeff`, and
    `Papers.«arxiv-2403.02963».pow_qApproxSum_eq` built on Mathlib's canonical
    `Finset.piAntidiag` and `Nat.multinomial`.

## Source correspondence

- `\eqref{eq_Q_func_sum_3exp1}`–`\eqref{eq_Q_func_sum_3exp2}`: `Papers.«arxiv-2403.02963».qApprox3`.
- `\eqref{eq_SS_J1}`, `\eqref{eq_SS_I1}`, and $\mathcal{S}_m$:
  `Finset.piAntidiag`, `Nat.multinomial`, `Papers.«arxiv-2403.02963».simplexWeightedRate`,
  `Papers.«arxiv-2403.02963».simplexCoeff`, `Papers.«arxiv-2403.02963».pow_qApproxSum_eq`.
- Appendices A–D (`\eqref{eq_I1_prime_subopt_ext}`, `\eqref{eq_SS_I1_appendix2}`,
  `\eqref{eq_Jplus_approx}`, `\eqref{eq_Iplus_high_SNR}`):
  `Papers.«arxiv-2403.02963».integral_Ioi_risTailIntegrand`.

## Formalization notes

- In `\eqref{eq_SS_I1_appendix2}` and `\eqref{eq_Iplus_high_SNR}` of `arXiv:2403.02963v1`, the
  integrand omits the factor $\frac{1}{2}$ that appears in the intermediate steps
  `\eqref{eq_I1_lemma1_2}`, `\eqref{eq_def_I1_3}`, `\eqref{eq_SS_I_new_asym_lemma8}` and in the
  closed-form evaluations `\eqref{eq_SS_I_new}`, `\eqref{eq_Iplus_high_SNR_closed}`. The repaired
  integrand with $\frac{1}{2}$ matches the closed forms identically.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped BigOperators Nat Topology

namespace Papers.arxiv_2403_02963

/-! ### 1. Improper Gaussian-Tail and Exponential Integrals -/

/-- Closed-form antiderivative evaluation for the improper integral
$\int_{x_0}^{\infty} \frac{1}{2} \exp\!\left(-\frac{(\sqrt{c + \alpha x} - \mu)^2}{2 v}\right)
\frac{1}{l} \exp\!\left(-\frac{x}{l}\right) dx$
with $\Upsilon = \frac{1}{2 v} + \frac{1}{\alpha l}$ and $s_0 = \sqrt{c + \alpha x_0}$. -/
def risTailIntegral (α v l c μ x₀ : ℝ) : ℝ :=
  let upsilon := 1 / (2 * v) + 1 / (α * l)
  let s₀ := Real.sqrt (c + α * x₀)
  (1 / (2 * α * l * upsilon)) *
    (Real.exp (-(s₀ - μ) ^ 2 / (2 * v) - x₀ / l) +
      (μ * Real.sqrt Real.pi / (v * Real.sqrt upsilon)) *
        Real.exp (c / (α * l) - μ ^ 2 / (2 * v * α * l * upsilon)) *
        gaussianQ (Real.sqrt (2 * upsilon) * (s₀ - μ / (2 * v * upsilon))))

/-- Definitional expansion of `Papers.«arxiv-2403.02963».risTailIntegral`. -/
theorem risTailIntegral_def (α v l c μ x₀ : ℝ) :
    risTailIntegral α v l c μ x₀ =
      let upsilon := 1 / (2 * v) + 1 / (α * l)
      let s₀ := Real.sqrt (c + α * x₀)
      (1 / (2 * α * l * upsilon)) *
        (Real.exp (-(s₀ - μ) ^ 2 / (2 * v) - x₀ / l) +
          (μ * Real.sqrt Real.pi / (v * Real.sqrt upsilon)) *
            Real.exp (c / (α * l) - μ ^ 2 / (2 * v * α * l * upsilon)) *
            gaussianQ (Real.sqrt (2 * upsilon) * (s₀ - μ / (2 * v * upsilon)))) := rfl

private noncomputable def risTailAntideriv (α v l c μ x : ℝ) : ℝ :=
  let upsilon := 1 / (2 * v) + 1 / (α * l)
  let tau := μ / (2 * v * upsilon)
  let scale := (1 / (α * l)) * Real.exp (c / (α * l) - μ ^ 2 / (2 * v * α * l * upsilon))
  let u := Real.sqrt (c + α * x) - tau
  (-scale) * ((1 / (2 * upsilon)) * Real.exp (-upsilon * u ^ 2) +
    tau * Real.sqrt (Real.pi / upsilon) * gaussianQ (Real.sqrt (2 * upsilon) * u))

private lemma risTailAntideriv_neg_at (α v l c μ x₀ : ℝ) (hα : 0 < α) (hv : 0 < v)
    (hl : 0 < l) (hx₀ : 0 ≤ c + α * x₀) :
    -risTailAntideriv α v l c μ x₀ = risTailIntegral α v l c μ x₀ := by
  dsimp only [risTailAntideriv, risTailIntegral]
  set upsilon := 1 / (2 * v) + 1 / (α * l)
  have hupsilon : 0 < upsilon := by positivity
  set tau := μ / (2 * v * upsilon)
  set s₀ := Real.sqrt (c + α * x₀)
  set u := s₀ - tau
  have hs₀ : s₀ ^ 2 = c + α * x₀ := Real.sq_sqrt hx₀
  have hexp_eq :
      (1 / (α * l)) * Real.exp (c / (α * l) - μ ^ 2 / (2 * v * α * l * upsilon)) *
        Real.exp (-upsilon * u ^ 2) =
      (1 / (α * l)) * Real.exp (-(s₀ - μ) ^ 2 / (2 * v) - x₀ / l) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    have hc : c = s₀ ^ 2 - α * x₀ := by linarith
    rw [hc]
    dsimp only [u, tau, upsilon]
    field_simp
    ring
  have hsqrt_eq : Real.sqrt (Real.pi / upsilon) = 1 / Real.sqrt upsilon * Real.sqrt Real.pi := by
    rw [Real.sqrt_div Real.pi_pos.le, one_div_mul_eq_div]
  rw [neg_mul, neg_neg, mul_add, ← mul_assoc, ← mul_assoc]
  rw [show (1 / (α * l)) * Real.exp (c / (α * l) - μ ^ 2 / (2 * v * α * l * upsilon)) *
      (1 / (2 * upsilon)) * Real.exp (-upsilon * u ^ 2) =
      (1 / (2 * upsilon)) * ((1 / (α * l)) *
        Real.exp (c / (α * l) - μ ^ 2 / (2 * v * α * l * upsilon)) *
        Real.exp (-upsilon * u ^ 2)) by ring,
    hexp_eq, hsqrt_eq]
  dsimp only [tau]
  field_simp

private lemma hasDerivAt_risTailAntideriv {α v l c μ x : ℝ} (hα : 0 < α) (hv : 0 < v)
    (hl : 0 < l) (hx : 0 < c + α * x) :
    HasDerivAt (risTailAntideriv α v l c μ)
      ((1 / 2) * Real.exp (-(Real.sqrt (c + α * x) - μ) ^ 2 / (2 * v)) *
        ((1 / l) * Real.exp (-x / l))) x := by
  set upsilon := 1 / (2 * v) + 1 / (α * l)
  have hupsilon : 0 < upsilon := by positivity
  set tau := μ / (2 * v * upsilon)
  set scale := (1 / (α * l)) * Real.exp (c / (α * l) - μ ^ 2 / (2 * v * α * l * upsilon))
  set s := Real.sqrt (c + α * x)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hx
  have hs_deriv : HasDerivAt (fun t : ℝ ↦ Real.sqrt (c + α * t)) (α / (2 * s)) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ c + α * t) α x := by
      simpa using ((hasDerivAt_id x).const_mul α).const_add c
    refine ((Real.hasDerivAt_sqrt hx.ne').comp x hlin).congr_deriv ?_
    dsimp only [s]
    ring
  have hu_deriv : HasDerivAt (fun t : ℝ ↦ Real.sqrt (c + α * t) - tau) (α / (2 * s)) x :=
    hs_deriv.sub_const tau
  set u := s - tau
  have hexp_d : HasDerivAt (fun t : ℝ ↦ (1 / (2 * upsilon)) *
      Real.exp (-upsilon * (Real.sqrt (c + α * t) - tau) ^ 2))
      (-(u * Real.exp (-upsilon * u ^ 2)) * (α / (2 * s))) x := by
    have hsq : HasDerivAt (fun t : ℝ ↦ -upsilon * (Real.sqrt (c + α * t) - tau) ^ 2)
        (-upsilon * (2 * u * (α / (2 * s)))) x := by
      convert (hu_deriv.pow 2).const_mul (-upsilon) using 1
      dsimp only [u]
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    have hu_eq : Real.sqrt (c + α * x) - tau = u := rfl
    convert hsq.exp.const_mul (1 / (2 * upsilon)) using 1
    rw [hu_eq]
    field_simp
  have hq_d : HasDerivAt (fun t : ℝ ↦ tau * Real.sqrt (Real.pi / upsilon) *
      gaussianQ (Real.sqrt (2 * upsilon) * (Real.sqrt (c + α * t) - tau)))
      (-(tau * Real.exp (-upsilon * u ^ 2)) * (α / (2 * s))) x := by
    have harg : HasDerivAt (fun t : ℝ ↦ Real.sqrt (2 * upsilon) * (Real.sqrt (c + α * t) - tau))
        (Real.sqrt (2 * upsilon) * (α / (2 * s))) x :=
      hu_deriv.const_mul (Real.sqrt (2 * upsilon))
    have hcomp : HasDerivAt (fun t : ℝ ↦
        gaussianQ (Real.sqrt (2 * upsilon) * (Real.sqrt (c + α * t) - tau)))
        (-gaussianPDFReal 0 1 (Real.sqrt (2 * upsilon) * u) *
          (Real.sqrt (2 * upsilon) * (α / (2 * s)))) x :=
      (hasDerivAt_gaussianQ (Real.sqrt (2 * upsilon) * u)).comp x harg
    convert hcomp.const_mul (tau * Real.sqrt (Real.pi / upsilon)) using 1
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    have harg_sq : -((Real.sqrt (2 * upsilon) * u) ^ 2 / 2) = -upsilon * u ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    have hsqrt_cancel :
        -(tau * Real.exp (-upsilon * u ^ 2)) * (α / (2 * s)) =
        tau * Real.sqrt (Real.pi / upsilon) *
          (-((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-upsilon * u ^ 2)) *
            (Real.sqrt (2 * upsilon) * (α / (2 * s)))) := by
      have h2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
        Real.sqrt_mul zero_le_two Real.pi
      have h2ups : Real.sqrt (2 * upsilon) = Real.sqrt 2 * Real.sqrt upsilon :=
        Real.sqrt_mul zero_le_two upsilon
      have hpiu : Real.sqrt (Real.pi / upsilon) = Real.sqrt Real.pi / Real.sqrt upsilon :=
        Real.sqrt_div Real.pi_pos.le upsilon
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hsups : Real.sqrt upsilon ≠ 0 := (Real.sqrt_pos.mpr hupsilon).ne'
      rw [h2pi, h2ups, hpiu]
      field_simp
    rw [harg_sq]
    exact hsqrt_cancel
  refine ((hexp_d.add hq_d).const_mul (-scale)).congr_deriv ?_
  have hus : u + tau = s := sub_add_cancel s tau
  have hcomb : -scale * (-(u * Real.exp (-upsilon * u ^ 2)) * (α / (2 * s)) +
      -(tau * Real.exp (-upsilon * u ^ 2)) * (α / (2 * s))) =
      scale * (u + tau) * (α / (2 * s)) * Real.exp (-upsilon * u ^ 2) := by ring
  rw [hcomb, hus, mul_assoc scale s (α / (2 * s)),
    show s * (α / (2 * s)) = (s / s) * (α / 2) by ring, div_self hs_pos.ne', one_mul]
  dsimp only [scale]
  rw [show (1 / (α * l)) * Real.exp (c / (α * l) - μ ^ 2 / (2 * v * α * l * upsilon)) *
      (α / 2) * Real.exp (-upsilon * u ^ 2) =
      (1 / (2 * l)) * (Real.exp (c / (α * l) - μ ^ 2 / (2 * v * α * l * upsilon)) *
        Real.exp (-upsilon * u ^ 2)) by field_simp, ← Real.exp_add]
  have hexp_arg : c / (α * l) - μ ^ 2 / (2 * v * α * l * upsilon) + -upsilon * u ^ 2 =
      -(s - μ) ^ 2 / (2 * v) + -x / l := by
    have hs2 : s ^ 2 = c + α * x := Real.sq_sqrt hx.le
    dsimp only [u, tau, upsilon]
    have hmain : (c / (α * l) - μ ^ 2 / (2 * v * α * l * (1 / (2 * v) + 1 / (α * l))) +
        -(1 / (2 * v) + 1 / (α * l)) * (s - μ / (2 * v * (1 / (2 * v) + 1 / (α * l)))) ^ 2) -
        (-(s - μ) ^ 2 / (2 * v) + -x / l) =
        (c + α * x - s ^ 2) / (α * l) := by
      field_simp
      ring
    exact sub_eq_zero.mp (by rw [hmain, hs2, sub_self, zero_div])
  rw [hexp_arg, Real.exp_add]
  ring

private lemma tendsto_risTailAntideriv_atTop {α v l c μ : ℝ} (hα : 0 < α) (hv : 0 < v)
    (hl : 0 < l) :
    Tendsto (risTailAntideriv α v l c μ) atTop (𝓝 0) := by
  set upsilon := 1 / (2 * v) + 1 / (α * l)
  have hupsilon : 0 < upsilon := by positivity
  set tau := μ / (2 * v * upsilon)
  set scale := (1 / (α * l)) * Real.exp (c / (α * l) - μ ^ 2 / (2 * v * α * l * upsilon))
  have hu_top : Tendsto (fun x : ℝ ↦ Real.sqrt (c + α * x) - tau) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨((max (b + tau) 0) ^ 2 - c) / α, fun x hx ↦ ?_⟩
    have h1 : (max (b + tau) 0) ^ 2 ≤ c + α * x := by
      have hmul := (div_le_iff₀ hα).mp hx
      linarith
    have h2 : max (b + tau) 0 ≤ Real.sqrt (c + α * x) := Real.le_sqrt_of_sq_le h1
    linarith [le_max_left (b + tau) 0]
  have hexp_lim : Tendsto (fun x : ℝ ↦ (1 / (2 * upsilon)) *
      Real.exp (-upsilon * (Real.sqrt (c + α * x) - tau) ^ 2)) atTop (𝓝 0) := by
    have hsq_top : Tendsto (fun x : ℝ ↦ (Real.sqrt (c + α * x) - tau) ^ 2) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp hu_top (max b 1)
      refine ⟨M, fun x hx ↦ ?_⟩
      have hux : max b 1 ≤ Real.sqrt (c + α * x) - tau := hM x hx
      have h1 : 1 ≤ Real.sqrt (c + α * x) - tau := (le_max_right b 1).trans hux
      have hb : b ≤ Real.sqrt (c + α * x) - tau := (le_max_left b 1).trans hux
      nlinarith
    have hbot : Tendsto (fun x : ℝ ↦ -upsilon * (Real.sqrt (c + α * x) - tau) ^ 2)
        atTop atBot := by
      rw [show (fun x : ℝ ↦ -upsilon * (Real.sqrt (c + α * x) - tau) ^ 2) =
        fun x : ℝ ↦ -(upsilon * (Real.sqrt (c + α * x) - tau) ^ 2) by funext x; ring]
      exact tendsto_neg_atTop_atBot.comp (hsq_top.const_mul_atTop hupsilon)
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp hbot).const_mul (1 / (2 * upsilon))
  have hq_lim : Tendsto (fun x : ℝ ↦ tau * Real.sqrt (Real.pi / upsilon) *
      gaussianQ (Real.sqrt (2 * upsilon) * (Real.sqrt (c + α * x) - tau))) atTop (𝓝 0) := by
    have harg_top : Tendsto (fun x : ℝ ↦ Real.sqrt (2 * upsilon) *
        (Real.sqrt (c + α * x) - tau)) atTop atTop :=
      hu_top.const_mul_atTop (Real.sqrt_pos.mpr (by positivity))
    simpa only [Function.comp_def, mul_zero] using
      (tendsto_gaussianQ_atTop.comp harg_top).const_mul (tau * Real.sqrt (Real.pi / upsilon))
  have hsum := hexp_lim.add hq_lim
  rw [add_zero] at hsum
  change Tendsto (fun x ↦ -scale * ((1 / (2 * upsilon)) *
      Real.exp (-upsilon * (Real.sqrt (c + α * x) - tau) ^ 2) +
    tau * Real.sqrt (Real.pi / upsilon) *
      gaussianQ (Real.sqrt (2 * upsilon) * (Real.sqrt (c + α * x) - tau)))) atTop (𝓝 0)
  simpa only [mul_zero] using hsum.const_mul (-scale)

private lemma continuous_risTailAntideriv (α v l c μ : ℝ) :
    Continuous (risTailAntideriv α v l c μ) := by
  refine Continuous.mul continuous_const (Continuous.add ?_ ?_)
  · exact Continuous.mul continuous_const
      (Real.continuous_exp.comp (Continuous.mul continuous_const
        (((Continuous.sqrt (by fun_prop)).sub continuous_const).pow 2)))
  · exact Continuous.mul continuous_const
      (continuous_gaussianQ.comp (Continuous.mul continuous_const
        ((Continuous.sqrt (by fun_prop)).sub continuous_const)))

/-- Exponential channel SNR density $\hat{f}_{\lambda}(x) = \frac{1}{\lambda} \exp(-x / \lambda)$
appearing across Section II (`\eqref{eq_pdf_E}`), Section III, Section V, and Section VI. -/
def expDensity (l x : ℝ) : ℝ :=
  (1 / l) * Real.exp (-x / l)

/-- Definitional expansion of `Papers.«arxiv-2403.02963».expDensity`. -/
theorem expDensity_def (l x : ℝ) : expDensity l x = (1 / l) * Real.exp (-x / l) := rfl

/-- Gaussian-tail exponential product integrand
$\frac{1}{2} \exp\!\left(-\frac{(\sqrt{c + \alpha x} - \mu)^2}{2 v}\right) \frac{1}{l}
\exp\!\left(-\frac{x}{l}\right)$ unifying Appendices A–D. -/
def risTailIntegrand (α v l c μ x : ℝ) : ℝ :=
  (1 / 2) * Real.exp (-(Real.sqrt (c + α * x) - μ) ^ 2 / (2 * v)) * expDensity l x

/-- Definitional expansion of `Papers.«arxiv-2403.02963».risTailIntegrand`. -/
theorem risTailIntegrand_def (α v l c μ x : ℝ) :
    risTailIntegrand α v l c μ x =
      (1 / 2) * Real.exp (-(Real.sqrt (c + α * x) - μ) ^ 2 / (2 * v)) *
        ((1 / l) * Real.exp (-x / l)) := rfl

/-- Integrability of `risTailIntegrand` on `(x₀, ∞)` whenever `0 < α`, `0 < v`, `0 < l`, and
`0 ≤ c + α * x₀`. -/
theorem integrableOn_risTailIntegrand {α v l c μ x₀ : ℝ} (hα : 0 < α) (hv : 0 < v)
    (hl : 0 < l) (hx₀ : 0 ≤ c + α * x₀) :
    IntegrableOn (risTailIntegrand α v l c μ) (Set.Ioi x₀) volume := by
  refine integrableOn_Ioi_deriv_of_nonneg
    (continuous_risTailAntideriv α v l c μ).continuousWithinAt
    (fun x hx ↦ hasDerivAt_risTailAntideriv hα hv hl (by nlinarith [mem_Ioi.mp hx]))
    (fun x _ ↦ by rw [risTailIntegrand_def]; positivity) (tendsto_risTailAntideriv_atTop hα hv hl)

/-- Closed-form improper integral evaluation over `(x₀, ∞)` for `risTailIntegrand` when `0 < α`,
`0 < v`, `0 < l`, and `0 ≤ c + α * x₀`. -/
theorem integral_Ioi_risTailIntegrand {α v l c μ x₀ : ℝ} (hα : 0 < α) (hv : 0 < v)
    (hl : 0 < l) (hx₀ : 0 ≤ c + α * x₀) :
    ∫ x in Set.Ioi x₀, risTailIntegrand α v l c μ x = risTailIntegral α v l c μ x₀ := by
  simp_rw [risTailIntegrand_def]
  rw [integral_Ioi_of_hasDerivAt_of_nonneg
    (continuous_risTailAntideriv α v l c μ).continuousWithinAt
    (fun x hx ↦ hasDerivAt_risTailAntideriv hα hv hl (by nlinarith [mem_Ioi.mp hx]))
    (fun x _ ↦ by positivity) (tendsto_risTailAntideriv_atTop hα hv hl), zero_sub]
  exact risTailAntideriv_neg_at α v l c μ x₀ hα hv hl hx₀

/-- Rewrites `Papers.«arxiv-2403.02963».risTailIntegral` into the paper's SNR-parametrized form with
`α = ρ / snrU` and explicit `2 * μ * √π / (2 * v * √Υ)` prefactor. -/
theorem risTailIntegral_eq_paper_form {snrU ρ v l c μ x₀ : ℝ} (hsnr : 0 < snrU) (hρ : 0 < ρ)
    (hv : 0 < v) (hl : 0 < l) :
    let upsilon := 1 / (2 * v) + snrU / (ρ * l)
    let s₀ := Real.sqrt (c + (ρ / snrU) * x₀)
    risTailIntegral (ρ / snrU) v l c μ x₀ =
      (snrU / (2 * ρ * l * upsilon)) *
        (Real.exp (-(s₀ - μ) ^ 2 / (2 * v) - x₀ / l) +
          (2 * μ * Real.sqrt Real.pi / (2 * v * Real.sqrt upsilon)) *
            Real.exp (c * snrU / (ρ * l) - μ ^ 2 * snrU / (2 * v * ρ * l * upsilon)) *
            gaussianQ (Real.sqrt (2 * upsilon) * (s₀ - μ / (2 * v * upsilon)))) := by
  dsimp only
  rw [risTailIntegral_def]
  have hups_eq : 1 / (2 * v) + 1 / ((ρ / snrU) * l) = 1 / (2 * v) + snrU / (ρ * l) := by
    field_simp
  set upsilon := 1 / (2 * v) + snrU / (ρ * l)
  have hupsilon : 0 < upsilon := by positivity
  rw [hups_eq]
  field_simp

private lemma hasDerivAt_neg_exp_expDensity (l x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -Real.exp (-t / l)) (expDensity l x) x := by
  rw [expDensity_def]
  have hlin : HasDerivAt (fun t : ℝ ↦ -t / l) (-1 / l) x := by
    convert (hasDerivAt_neg x).div_const l using 1
  convert hlin.exp.neg using 1
  ring

private lemma tendsto_neg_div_atBot {l : ℝ} (hl : 0 < l) :
    Tendsto (fun t : ℝ ↦ -t / l) atTop atBot := by
  rw [show (fun t : ℝ ↦ -t / l) = fun t : ℝ ↦ -(1 / l * t) by funext t; ring]
  exact tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by positivity))

/-- Integrability of `expDensity l` on `(0, ∞)` for `0 < l`. -/
theorem integrableOn_Ioi_expDensity {l : ℝ} (hl : 0 < l) :
    IntegrableOn (expDensity l) (Set.Ioi 0) volume := by
  exact integrableOn_Ioi_deriv_of_nonneg (by fun_prop)
    (fun x _ ↦ hasDerivAt_neg_exp_expDensity l x)
    (fun _ _ ↦ by rw [expDensity_def]; positivity)
    (by simpa only [Function.comp_def, neg_zero] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_div_atBot hl)).neg)

private lemma integral_Ioi_expDensity {l : ℝ} (hl : 0 < l) :
    ∫ x in Set.Ioi (0 : ℝ), expDensity l x = 1 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg (by fun_prop)
    (fun x _ ↦ hasDerivAt_neg_exp_expDensity l x)
    (fun _ _ ↦ by rw [expDensity_def]; positivity)
    (by simpa only [Function.comp_def, neg_zero] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_div_atBot hl)).neg)]
  simp

/-- Integral of `expDensity l` over `(0, b]` equals `1 - exp (-b / l)` for `0 ≤ b`. -/
theorem integral_Ioc_expDensity {l b : ℝ} (hb : 0 ≤ b) :
    ∫ x in Set.Ioc (0 : ℝ) b, expDensity l x = 1 - Real.exp (-b / l) := by
  rw [← intervalIntegral.integral_of_le hb]
  have hcont : Continuous (expDensity l) := by
    rw [show expDensity l = fun x : ℝ ↦ (1 / l) * Real.exp (-x / l) from funext (expDensity_def l)]
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_neg_exp_expDensity l x)
    (hcont.intervalIntegrable 0 b)]
  simp only [neg_zero, zero_div, Real.exp_zero]
  ring

/-- Improper integral of a shifted exponential against `expDensity l` on `(0, ∞)`. -/
theorem integral_Ioi_exp_mul_expDensity {a l c : ℝ} (ha : 0 < a) (hl : 0 < l) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * (c + x)) * expDensity l x =
      Real.exp (-a * c) / (l * (a + 1 / l)) := by
  have hr : 0 < a + 1 / l := by positivity
  have hfun : (fun x : ℝ ↦ Real.exp (-a * (c + x)) * expDensity l x) =
      fun x : ℝ ↦ (Real.exp (-a * c) / (l * (a + 1 / l))) *
        expDensity (a + 1 / l)⁻¹ x := by
    funext x
    rw [expDensity_def, expDensity_def, show -a * (c + x) = -a * c + -a * x by ring, Real.exp_add]
    have hexp : Real.exp (-a * x) * Real.exp (-x / l) = Real.exp (-x / (a + 1 / l)⁻¹) := by
      rw [← Real.exp_add, div_inv_eq_mul]
      congr 1
      ring
    rw [show Real.exp (-a * c) * Real.exp (-a * x) * ((1 / l) * Real.exp (-x / l)) =
      (Real.exp (-a * c) / l) * (Real.exp (-a * x) * Real.exp (-x / l)) by ring, hexp]
    have hrl : l * (a + 1 / l) ≠ 0 := by positivity
    field_simp
  rw [hfun, integral_const_mul, integral_Ioi_expDensity (inv_pos.mpr hr), mul_one]

/-! ### 2. Three-Exponential Approximation of the Gaussian Q-Function -/

/-- Weights `w = (1/6, 1/3, 1/3)` in the 3-exponential Gaussian $Q$-function approximation
`\eqref{eq_Q_func_sum_3exp1}`–`\eqref{eq_Q_func_sum_3exp2}`. -/
def qApproxWeight (i : Fin 3) : ℝ :=
  ![1 / 6, 1 / 3, 1 / 3] i

@[simp]
theorem qApproxWeight_zero : qApproxWeight 0 = 1 / 6 := rfl

@[simp]
theorem qApproxWeight_one : qApproxWeight 1 = 1 / 3 := rfl

@[simp]
theorem qApproxWeight_two : qApproxWeight 2 = 1 / 3 := rfl

/-- Strictly positive exponential rates `p = (1, 4, 4/3)` in the 3-exponential Gaussian
$Q$-function approximation `\eqref{eq_Q_func_sum_3exp1}`–`\eqref{eq_Q_func_sum_3exp2}`. -/
def qApproxRate (i : Fin 3) : ℝ :=
  ![1, 4, 4 / 3] i

@[simp]
theorem qApproxRate_zero : qApproxRate 0 = 1 := rfl

@[simp]
theorem qApproxRate_one : qApproxRate 1 = 4 := rfl

@[simp]
theorem qApproxRate_two : qApproxRate 2 = 4 / 3 := rfl

/-- Positivity of every weight `qApproxWeight i`. -/
theorem qApproxWeight_pos (i : Fin 3) : 0 < qApproxWeight i := by
  fin_cases i <;> norm_num

/-- Positivity of every rate `qApproxRate i`. -/
theorem qApproxRate_pos (i : Fin 3) : 0 < qApproxRate i := by
  fin_cases i <;> norm_num

/-- Three-exponential tail sum $\sum_{i=1}^3 \frac{w_i}{2} \exp(-p_i z^2 / 2)$. -/
def qApproxSum (z : ℝ) : ℝ :=
  ∑ i : Fin 3, (qApproxWeight i / 2) * Real.exp (-qApproxRate i * z ^ 2 / 2)

/-- Definitional expansion of `Papers.«arxiv-2403.02963».qApproxSum`. -/
theorem qApproxSum_def (z : ℝ) :
    qApproxSum z =
      ∑ i : Fin 3, (qApproxWeight i / 2) * Real.exp (-qApproxRate i * z ^ 2 / 2) := rfl

/-- Strict positivity of `qApproxSum z` for all `z : ℝ`. -/
theorem qApproxSum_pos (z : ℝ) : 0 < qApproxSum z := by
  rw [qApproxSum_def]
  exact Finset.sum_pos (fun i _ ↦
    mul_pos (half_pos (qApproxWeight_pos i)) (Real.exp_pos _)) Finset.univ_nonempty

/-- Upper bound `qApproxSum z ≤ 5 / 12` (and hence `< 1 / 2`) for all `z : ℝ`. -/
theorem qApproxSum_le_five_twelfths (z : ℝ) : qApproxSum z ≤ 5 / 12 := by
  rw [qApproxSum_def, Fin.sum_univ_three]
  simp only [qApproxWeight_zero, qApproxWeight_one, qApproxWeight_two,
    qApproxRate_zero, qApproxRate_one, qApproxRate_two]
  have h0 : Real.exp (-1 * z ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z])
  have h1 : Real.exp (-4 * z ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z])
  have h2 : Real.exp (-(4 / 3) * z ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z])
  linarith

/-- Piecewise 3-exponential approximation to the Gaussian $Q$-function on $\mathbb{R}$
(`\eqref{eq_Q_func_sum_3exp1}`–`\eqref{eq_Q_func_sum_3exp2}`). -/
def qApprox3 (z : ℝ) : ℝ :=
  if 0 ≤ z then qApproxSum z else 1 - qApproxSum z

/-- Definitional expansion of `Papers.«arxiv-2403.02963».qApprox3`. -/
theorem qApprox3_def (z : ℝ) :
    qApprox3 z = if 0 ≤ z then qApproxSum z else 1 - qApproxSum z := rfl

/-- Evaluation of `qApprox3` on `[0, ∞)`. -/
theorem qApprox3_of_nonneg {z : ℝ} (hz : 0 ≤ z) : qApprox3 z = qApproxSum z := by
  rw [qApprox3_def]
  split_ifs
  rfl

/-- Evaluation of `qApprox3` on `(-∞, 0)`. -/
theorem qApprox3_of_neg {z : ℝ} (hz : z < 0) : qApprox3 z = 1 - qApproxSum z := by
  rw [qApprox3_def]
  split_ifs with h
  · exact absurd hz (not_lt.mpr h)
  · rfl

/-- Nonnegativity of `qApprox3 z` across all `z : ℝ`. -/
theorem qApprox3_nonneg (z : ℝ) : 0 ≤ qApprox3 z := by
  by_cases hz : 0 ≤ z
  · rw [qApprox3_of_nonneg hz]
    exact (qApproxSum_pos z).le
  · rw [qApprox3_of_neg (not_le.mp hz)]
    linarith [qApproxSum_le_five_twelfths z]

/-- Unit upper bound `qApprox3 z ≤ 1` across all `z : ℝ`. -/
theorem qApprox3_le_one (z : ℝ) : qApprox3 z ≤ 1 := by
  by_cases hz : 0 ≤ z
  · rw [qApprox3_of_nonneg hz]
    linarith [qApproxSum_le_five_twelfths z]
  · rw [qApprox3_of_neg (not_le.mp hz)]
    linarith [qApproxSum_pos z]

/-- Borel measurability of `qApprox3`. -/
@[fun_prop]
theorem measurable_qApprox3 : Measurable qApprox3 := by
  rw [show qApprox3 = fun z ↦ if 0 ≤ z then qApproxSum z else 1 - qApproxSum z from
    funext qApprox3_def]
  have hcont : Continuous qApproxSum := by
    rw [show qApproxSum = fun z ↦ ∑ i : Fin 3, (qApproxWeight i / 2) *
        Real.exp (-qApproxRate i * z ^ 2 / 2) from funext qApproxSum_def]
    fun_prop
  exact Measurable.ite measurableSet_Ici hcont.measurable (continuous_const.sub hcont).measurable

/-! ### 3. Simplex $\mathcal{S}_m$ (`Finset.piAntidiag`) and Multinomial Expansion -/

/-- Weighted rate sum $\sum_{i=1}^3 k_i p_i$ associated with a multi-index
$k \in \mathcal{S}_m = \mathrm{Finset.piAntidiag}\;\mathrm{Finset.univ}\;m$. -/
def simplexWeightedRate (k : Fin 3 → ℕ) : ℝ :=
  ∑ i : Fin 3, (k i : ℝ) * qApproxRate i

/-- Definitional expansion of `Papers.«arxiv-2403.02963».simplexWeightedRate`. -/
theorem simplexWeightedRate_def (k : Fin 3 → ℕ) :
    simplexWeightedRate k = ∑ i : Fin 3, (k i : ℝ) * qApproxRate i := rfl

/-- Positivity of `simplexWeightedRate k` for every
`k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m` when `1 ≤ m`. -/
theorem simplexWeightedRate_pos {m : ℕ} (hm : 1 ≤ m) {k : Fin 3 → ℕ}
    (hk : k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m) :
    0 < simplexWeightedRate k := by
  have hk_sum : ∑ i : Fin 3, k i = m := (Finset.mem_piAntidiag.mp hk).1
  rw [Fin.sum_univ_three] at hk_sum
  rw [simplexWeightedRate_def, Fin.sum_univ_three]
  simp only [qApproxRate_zero, qApproxRate_one, qApproxRate_two]
  have hk0 : (0 : ℝ) ≤ k 0 := Nat.cast_nonneg _
  have hk1 : (0 : ℝ) ≤ k 1 := Nat.cast_nonneg _
  have hk2 : (0 : ℝ) ≤ k 2 := Nat.cast_nonneg _
  have hsum : (1 : ℝ) ≤ (k 0 : ℝ) + (k 1 : ℝ) + (k 2 : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ k 0 + k 1 + k 2)
  linarith

/-- Multinomial coefficient factor $\binom{m}{\boldsymbol{k}}
\frac{w_1^{k_1} w_2^{k_2} w_3^{k_3}}{2^{k_1 + k_2 + k_3 - 1}}$ in `\eqref{eq_SS_J1}` and
`\eqref{eq_SS_I1}`, defined via Mathlib's `Nat.multinomial`. -/
def simplexCoeff (k : Fin 3 → ℕ) : ℝ :=
  (Nat.multinomial (Finset.univ : Finset (Fin 3)) k : ℝ) * (∏ i : Fin 3, qApproxWeight i ^ k i) /
    (2 : ℝ) ^ ((∑ i : Fin 3, k i) - 1)

/-- Definitional expansion of `Papers.«arxiv-2403.02963».simplexCoeff`. -/
theorem simplexCoeff_def (k : Fin 3 → ℕ) :
    simplexCoeff k =
      (Nat.multinomial (Finset.univ : Finset (Fin 3)) k : ℝ) *
        (∏ i : Fin 3, qApproxWeight i ^ k i) /
        (2 : ℝ) ^ ((∑ i : Fin 3, k i) - 1) := rfl

/-- Strict positivity of `simplexCoeff k` for every multi-index `k : Fin 3 → ℕ`. -/
theorem simplexCoeff_pos (k : Fin 3 → ℕ) : 0 < simplexCoeff k := by
  rw [simplexCoeff_def]
  have hm : (0 : ℝ) < Nat.multinomial (Finset.univ : Finset (Fin 3)) k :=
    Nat.cast_pos.mpr (Nat.multinomial_pos (Finset.univ : Finset (Fin 3)) k)
  have hprod : 0 < ∏ i : Fin 3, qApproxWeight i ^ k i :=
    Finset.prod_pos fun i _ ↦ pow_pos (qApproxWeight_pos i) (k i)
  positivity

/-- Multinomial expansion of `(qApproxSum z) ^ m` for `1 ≤ m` over
`Finset.piAntidiag Finset.univ m` matching `\eqref{eq_SS_J1}` and `\eqref{eq_SS_I1}`, derived
from Mathlib's `Finset.sum_pow_eq_sum_piAntidiag`. -/
theorem pow_qApproxSum_eq {m : ℕ} (hm : 1 ≤ m) (z : ℝ) :
    qApproxSum z ^ m =
      ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m,
        simplexCoeff k * ((1 / 2) * Real.exp (-simplexWeightedRate k * z ^ 2 / 2)) := by
  rw [qApproxSum_def, Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_sum : ∑ i : Fin 3, k i = m := (Finset.mem_piAntidiag.mp hk).1
  rw [simplexCoeff_def, simplexWeightedRate_def, hk_sum]
  have hpow : (2 : ℝ) ^ (m - 1) * 2 = (2 : ℝ) ^ m := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  have hprod :
      (∏ i : Fin 3, ((qApproxWeight i / 2) * Real.exp (-qApproxRate i * z ^ 2 / 2)) ^ k i) =
        ((∏ i : Fin 3, qApproxWeight i ^ k i) / (2 : ℝ) ^ m) *
          Real.exp (-(∑ i : Fin 3, (k i : ℝ) * qApproxRate i) * z ^ 2 / 2) := by
    rw [← hk_sum, Fin.prod_univ_three, Fin.prod_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    rw [mul_pow, mul_pow, mul_pow, div_pow, div_pow, div_pow,
      ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have hexp :
        Real.exp ((k 0 : ℝ) * (-qApproxRate 0 * z ^ 2 / 2)) *
          Real.exp ((k 1 : ℝ) * (-qApproxRate 1 * z ^ 2 / 2)) *
          Real.exp ((k 2 : ℝ) * (-qApproxRate 2 * z ^ 2 / 2)) =
        Real.exp (-((k 0 : ℝ) * qApproxRate 0 + (k 1 : ℝ) * qApproxRate 1 +
          (k 2 : ℝ) * qApproxRate 2) * z ^ 2 / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [pow_add, pow_add]
    calc qApproxWeight 0 ^ k 0 / 2 ^ k 0 * Real.exp ((k 0 : ℝ) * (-qApproxRate 0 * z ^ 2 / 2)) *
            (qApproxWeight 1 ^ k 1 / 2 ^ k 1 *
              Real.exp ((k 1 : ℝ) * (-qApproxRate 1 * z ^ 2 / 2))) *
            (qApproxWeight 2 ^ k 2 / 2 ^ k 2 *
              Real.exp ((k 2 : ℝ) * (-qApproxRate 2 * z ^ 2 / 2)))
        = (qApproxWeight 0 ^ k 0 * qApproxWeight 1 ^ k 1 * qApproxWeight 2 ^ k 2 /
            (2 ^ k 0 * 2 ^ k 1 * 2 ^ k 2)) *
          (Real.exp ((k 0 : ℝ) * (-qApproxRate 0 * z ^ 2 / 2)) *
            Real.exp ((k 1 : ℝ) * (-qApproxRate 1 * z ^ 2 / 2)) *
            Real.exp ((k 2 : ℝ) * (-qApproxRate 2 * z ^ 2 / 2))) := by ring
      _ = _ := by rw [hexp]
  rw [hprod, ← hpow]
  ring

end Papers.arxiv_2403_02963
