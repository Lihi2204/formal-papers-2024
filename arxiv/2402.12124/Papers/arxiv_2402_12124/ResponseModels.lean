module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex V. Plyukhin, "Brownian oscillator with
   time-dependent strength: a delta function protocol", arXiv:2402.12124 (v1),
   https://arxiv.org/abs/2402.12124v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12124.Defs

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Response Functions and Exactly Solvable Bath Models (`arXiv:2402.12124v1`)

Formalization of Section 7 (Eqs. 76–84) of Alex V. Plyukhin, *Brownian oscillator with
time-dependent strength: A delta function protocol* (`arXiv:2402.12124v1`):

## Main declarations

- `responseFunction_zero_eq_one`, `deriv_responseFunction_zero`, `two_stage_quench_meanWork`:
  initial value $\varphi(0) = 1$, initial slope $\dot\varphi(0) = -2\alpha\omega_0$, and
  two-stage delta-plus-quench mean work $\varphi(t_*)\langle W\rangle$ (Eqs. 76–77).
- `overdampedRate1_add_rate2`, `overdampedRate1_mul_rate2`, `overdampedRate2_sub_rate1`,
  `overdampedRate1_pos`, `overdampedRate2_pos`, `overdampedRate1_lt_rate2`,
  `overdampedG0_zero`, `deriv_overdampedG0_eq_R0`, `overdampedR0_zero`, `deriv_overdampedG0_zero`,
  `overdampedS0_zero`, `deriv_overdampedS0_eq`, `deriv_overdampedS0_zero`, `overdampedR0_ode`,
  `overdampedS0_ode`, `overdampedG0_pos`, `overdampedS0_pos`,
  `tendsto_overdampedResponse_atTop`, `overdampedResponse_gt_one_of_neg`,
  `exists_Ioo_overdampedResponse_lt_one`, `overdampedResponse_lt_one_of_pos_le`,
  `exists_pos_overdampedResponse_gt_one`:
  Markovian overdamped oscillator relaxation functions, ODEs, long-time limit, and
  $\alpha$-regime dichotomy (Eqs. 78–80, Fig. 2).
- `rubinKernel_eq_besselJ_one_div`, `integral_besselJ_zero_add_two_mul_besselJ_one`,
  `rubin_relaxationSystem`, `rubinResponse_eq_responseFunction`,
  `abs_rubinResponse_sub_one_le`: Rubin semi-infinite harmonic chain kernel,
  Gegenbauer–Neumann convolution identity, `RelaxationSystem` verification, closed-form response
  $\varphi(t)$, and uniform bound (Eqs. 81–84, Fig. 3).

## Source correspondence

- Section 7 (`main.tex` lines 755–878, `figure2.eps`, `figure3.eps`): Eqs. (`response_def`),
  (`response`), (`K_delta`), (`green1`), (`K`), (`omega`), (`green2`), and (`response_explicit`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2402_12124

open Filter MeasureTheory Set Topology
open scoped Nat

public section

/-! ### General Response Function $\varphi(t)$ (Eqs. 76–77) -/

/-- Initial value $\varphi(0) = 1$ of the dimensionless response function for any relaxation
kernel satisfying $G_0(0) = 0$ (Section 7 of `arXiv:2402.12124v1`). -/
theorem responseFunction_zero_eq_one (α ω₀ : ℝ) {S₀ G₀ : ℝ → ℝ} (hG₀ : G₀ 0 = 0) :
    responseFunction α ω₀ S₀ G₀ 0 = 1 := by
  simp [responseFunction_def, hG₀]

private lemma hasDerivAt_responseFunction {K : ℝ → ℝ} {ω₀ : ℝ} {S₀ G₀ R₀ : ℝ → ℝ}
    (h : RelaxationSystem K ω₀ S₀ G₀ R₀) (α t : ℝ) :
    HasDerivAt (responseFunction α ω₀ S₀ G₀)
      (-2 * α * ((-ω₀ ^ 2 * G₀ t) * (ω₀ * G₀ t) + S₀ t * (ω₀ * R₀ t)) +
        α ^ 2 * (2 * (ω₀ * G₀ t) ^ (2 - 1) * (ω₀ * R₀ t))) t := by
  have hG : HasDerivAt G₀ (R₀ t) t := by
    have hd := (h.hG₀_smooth.differentiable (by decide) t).hasDerivAt
    rwa [h.hG₀_deriv t] at hd
  have hS : HasDerivAt S₀ (-ω₀ ^ 2 * G₀ t) t := by
    have hd := (h.hS₀_smooth.differentiable (by decide) t).hasDerivAt
    rwa [h.hS₀_deriv t] at hd
  have hωG : HasDerivAt (fun u ↦ ω₀ * G₀ u) (ω₀ * R₀ t) t := hG.const_mul ω₀
  have h1 : HasDerivAt (fun u ↦ 2 * α * S₀ u * (ω₀ * G₀ u))
      ((2 * α * (-ω₀ ^ 2 * G₀ t)) * (ω₀ * G₀ t) + (2 * α * S₀ t) * (ω₀ * R₀ t)) t :=
    (hS.const_mul (2 * α)).mul hωG
  have h2 : HasDerivAt (fun u ↦ α ^ 2 * (ω₀ * G₀ u) ^ 2)
      (α ^ 2 * (2 * (ω₀ * G₀ t) ^ (2 - 1) * (ω₀ * R₀ t))) t :=
    (hωG.pow 2).const_mul (α ^ 2)
  have hsub := ((hasDerivAt_const t (1 : ℝ)).sub h1).add h2
  refine hsub.congr_deriv ?_
  ring

/-- Initial derivative $\dot\varphi(0) = -2\alpha\omega_0$ of the response function for any
generalized Langevin relaxation system (Eq. 77 of `arXiv:2402.12124v1`). -/
theorem deriv_responseFunction_zero {K : ℝ → ℝ} {ω₀ : ℝ} {S₀ G₀ R₀ : ℝ → ℝ}
    (h : RelaxationSystem K ω₀ S₀ G₀ R₀) (α : ℝ) :
    deriv (responseFunction α ω₀ S₀ G₀) 0 = -2 * α * ω₀ := by
  rw [(hasDerivAt_responseFunction h α 0).deriv, h.hG₀_zero, h.hS₀_zero, h.hR₀_zero]
  ring

/-- Mean work $\frac{1}{2}(k_1 - k_0)\langle q^2(t_*)\rangle = \varphi(t_*)\langle W\rangle$
for a delta pulse at $t = 0$ followed by an instantaneous stiffness quench $k_0 \to k_1$ at time
$t_*$ (Section 7, lines 873–877 of `arXiv:2402.12124v1`). -/
theorem two_stage_quench_meanWork (p : QuenchProtocolParams) (α : ℝ) (S₀ G₀ : ℝ → ℝ) (t : ℝ) :
    (p.k₁ - p.k₀) / 2 * (responseFunction α p.ω₀ S₀ G₀ t * (p.T / p.k₀)) =
      responseFunction α p.ω₀ S₀ G₀ t * quenchMeanWork p := by
  rw [quenchMeanWork_def]
  ring

/-! ### Model 1: Markovian Overdamped Oscillator (Eqs. 78–80) -/

private lemma overdamped_disc_pos {β : ℝ} (hβ : 2 < β) : 0 < β ^ 2 - 4 := by
  nlinarith

private lemma overdamped_sqrt_pos {β : ℝ} (hβ : 2 < β) : 0 < Real.sqrt (β ^ 2 - 4) :=
  Real.sqrt_pos.mpr (overdamped_disc_pos hβ)

private lemma overdamped_sqrt_sq {β : ℝ} (hβ : 2 < β) :
    Real.sqrt (β ^ 2 - 4) ^ 2 = β ^ 2 - 4 :=
  Real.sq_sqrt (overdamped_disc_pos hβ).le

/-- Sum $s_1 + s_2 = \beta$ of the overdamped relaxation rates (Eq. 80 of `arXiv:2402.12124v1`). -/
theorem overdampedRate1_add_rate2 (β : ℝ) :
    overdampedRate1 β + overdampedRate2 β = β := by
  rw [overdampedRate1_def, overdampedRate2_def]
  ring

/-- Product $s_1 s_2 = 1$ of the overdamped relaxation rates for $\beta > 2$
(Eq. 80 of `arXiv:2402.12124v1`). -/
theorem overdampedRate1_mul_rate2 {β : ℝ} (hβ : 2 < β) :
    overdampedRate1 β * overdampedRate2 β = 1 := by
  rw [overdampedRate1_def, overdampedRate2_def]
  have hsq := overdamped_sqrt_sq hβ
  linear_combination -hsq / 4

/-- Difference $s_2 - s_1 = \sqrt{\beta^2 - 4}$ of the overdamped relaxation rates
(Eq. 80 of `arXiv:2402.12124v1`). -/
theorem overdampedRate2_sub_rate1 (β : ℝ) :
    overdampedRate2 β - overdampedRate1 β = Real.sqrt (β ^ 2 - 4) := by
  rw [overdampedRate1_def, overdampedRate2_def]
  ring

/-- Positivity $s_2 > 0$ of the larger overdamped relaxation rate for $\beta > 2$. -/
theorem overdampedRate2_pos {β : ℝ} (hβ : 2 < β) :
    0 < overdampedRate2 β := by
  rw [overdampedRate2_def]
  have hD := overdamped_sqrt_pos hβ
  linarith

/-- Positivity $s_1 > 0$ of the smaller overdamped relaxation rate for $\beta > 2$. -/
theorem overdampedRate1_pos {β : ℝ} (hβ : 2 < β) :
    0 < overdampedRate1 β := by
  have hprod := overdampedRate1_mul_rate2 hβ
  have hs2 := overdampedRate2_pos hβ
  nlinarith

/-- Strict ordering $s_1 < s_2$ of the overdamped relaxation rates for $\beta > 2$. -/
theorem overdampedRate1_lt_rate2 {β : ℝ} (hβ : 2 < β) :
    overdampedRate1 β < overdampedRate2 β := by
  have hsub := overdampedRate2_sub_rate1 β
  have hD := overdamped_sqrt_pos hβ
  linarith

/-- Characteristic quadratic $s_1^2 - \beta s_1 + 1 = 0$ for the lower overdamped rate $s_1$. -/
theorem overdampedRate1_sq {β : ℝ} (hβ : 2 < β) :
    overdampedRate1 β ^ 2 - β * overdampedRate1 β + 1 = 0 := by
  have hadd := overdampedRate1_add_rate2 β
  have hmul := overdampedRate1_mul_rate2 hβ
  linear_combination overdampedRate1 β * hadd - hmul

/-- Characteristic quadratic $s_2^2 - \beta s_2 + 1 = 0$ for the upper overdamped rate $s_2$. -/
theorem overdampedRate2_sq {β : ℝ} (hβ : 2 < β) :
    overdampedRate2 β ^ 2 - β * overdampedRate2 β + 1 = 0 := by
  have hadd := overdampedRate1_add_rate2 β
  have hmul := overdampedRate1_mul_rate2 hβ
  linear_combination overdampedRate2 β * hadd - hmul

/-- Initial value $G_0(0) = 0$ for the Markovian overdamped oscillator for $\omega_0 > 0,
$\beta > 2$ (Eq. 79). -/
theorem overdampedG0_zero {ω₀ β : ℝ} (hω₀ : 0 < ω₀) (hβ : 2 < β) :
    overdampedG0 ω₀ β 0 = 0 := by
  have hden : ω₀ * Real.sqrt (β ^ 2 - 4) ≠ 0 := (mul_pos hω₀ (overdamped_sqrt_pos hβ)).ne'
  rw [overdampedG0_def]
  field_simp [hden]
  simp

private lemma hasDerivAt_overdampedExp (s ω₀ t : ℝ) :
    HasDerivAt (fun u ↦ Real.exp (-s * (ω₀ * u))) (-s * ω₀ * Real.exp (-s * (ω₀ * t))) t := by
  have h1 : HasDerivAt (fun u ↦ -s * (ω₀ * u)) (-s * ω₀) t := by
    simpa using ((hasDerivAt_id t).const_mul ω₀).const_mul (-s)
  simpa [mul_comm] using h1.exp

private lemma hasDerivAt_overdampedG0 {ω₀ β : ℝ} (hω₀ : 0 < ω₀) (hβ : 2 < β) (t : ℝ) :
    HasDerivAt (overdampedG0 ω₀ β) (overdampedR0 ω₀ β t) t := by
  have hd : HasDerivAt (overdampedG0 ω₀ β)
      ((1 / (ω₀ * Real.sqrt (β ^ 2 - 4))) *
        (-overdampedRate1 β * ω₀ * Real.exp (-overdampedRate1 β * (ω₀ * t)) -
          -overdampedRate2 β * ω₀ * Real.exp (-overdampedRate2 β * (ω₀ * t)))) t := by
    have hfun : overdampedG0 ω₀ β = fun u ↦
        (1 / (ω₀ * Real.sqrt (β ^ 2 - 4))) *
          (Real.exp (-overdampedRate1 β * (ω₀ * u)) -
            Real.exp (-overdampedRate2 β * (ω₀ * u))) :=
      funext fun u ↦ overdampedG0_def ω₀ β u
    rw [hfun]
    exact ((hasDerivAt_overdampedExp (overdampedRate1 β) ω₀ t).sub
      (hasDerivAt_overdampedExp (overdampedRate2 β) ω₀ t)).const_mul _
  refine hd.congr_deriv ?_
  rw [overdampedR0_def]
  have hω₀_ne : ω₀ ≠ 0 := hω₀.ne'
  have hD : Real.sqrt (β ^ 2 - 4) ≠ 0 := (overdamped_sqrt_pos hβ).ne'
  field_simp [hω₀_ne, hD]
  ring

/-- First derivative $\dot G_0(t) = R_0(t)$ for the Markovian overdamped oscillator for
$\omega_0 > 0, \beta > 2$. -/
theorem deriv_overdampedG0_eq_R0 {ω₀ β : ℝ} (hω₀ : 0 < ω₀) (hβ : 2 < β) (t : ℝ) :
    deriv (overdampedG0 ω₀ β) t = overdampedR0 ω₀ β t :=
  (hasDerivAt_overdampedG0 hω₀ hβ t).deriv

/-- Initial value $R_0(0) = 1$ for the Markovian overdamped oscillator for $\beta > 2$. -/
theorem overdampedR0_zero {β : ℝ} (hβ : 2 < β) (ω₀ : ℝ) :
    overdampedR0 ω₀ β 0 = 1 := by
  rw [overdampedR0_def]
  simp only [mul_zero, Real.exp_zero, mul_one]
  rw [overdampedRate2_sub_rate1]
  exact one_div_mul_cancel (overdamped_sqrt_pos hβ).ne'

/-- Initial derivative $\dot G_0(0) = 1$ for the Markovian overdamped oscillator (Eq. 79). -/
theorem deriv_overdampedG0_zero {ω₀ β : ℝ} (hω₀ : 0 < ω₀) (hβ : 2 < β) :
    deriv (overdampedG0 ω₀ β) 0 = 1 := by
  rw [deriv_overdampedG0_eq_R0 hω₀ hβ, overdampedR0_zero hβ]

/-- Initial value $S_0(0) = 1$ for the Markovian overdamped oscillator (Eq. 79). -/
theorem overdampedS0_zero {β : ℝ} (hβ : 2 < β) (ω₀ : ℝ) :
    overdampedS0 ω₀ β 0 = 1 := by
  rw [overdampedS0_def]
  simp only [mul_zero, Real.exp_zero, mul_one]
  have hs1 : overdampedRate1 β ≠ 0 := (overdampedRate1_pos hβ).ne'
  have hs2 : overdampedRate2 β ≠ 0 := (overdampedRate2_pos hβ).ne'
  have hD : Real.sqrt (β ^ 2 - 4) ≠ 0 := (overdamped_sqrt_pos hβ).ne'
  have hmul := overdampedRate1_mul_rate2 hβ
  have hsub := overdampedRate2_sub_rate1 β
  field_simp [hs1, hs2, hD]
  linear_combination hsub - Real.sqrt (β ^ 2 - 4) * hmul

private lemma hasDerivAt_overdampedS0 {ω₀ β : ℝ} (hω₀ : 0 < ω₀) (hβ : 2 < β) (t : ℝ) :
    HasDerivAt (overdampedS0 ω₀ β) (-ω₀ ^ 2 * overdampedG0 ω₀ β t) t := by
  have hd : HasDerivAt (overdampedS0 ω₀ β)
      ((1 / Real.sqrt (β ^ 2 - 4)) *
        ((1 / overdampedRate1 β) *
            (-overdampedRate1 β * ω₀ * Real.exp (-overdampedRate1 β * (ω₀ * t))) -
          (1 / overdampedRate2 β) *
            (-overdampedRate2 β * ω₀ * Real.exp (-overdampedRate2 β * (ω₀ * t))))) t := by
    have hfun : overdampedS0 ω₀ β = fun u ↦
        (1 / Real.sqrt (β ^ 2 - 4)) *
          ((1 / overdampedRate1 β) * Real.exp (-overdampedRate1 β * (ω₀ * u)) -
            (1 / overdampedRate2 β) * Real.exp (-overdampedRate2 β * (ω₀ * u))) :=
      funext fun u ↦ overdampedS0_def ω₀ β u
    rw [hfun]
    exact (((hasDerivAt_overdampedExp (overdampedRate1 β) ω₀ t).const_mul _).sub
      ((hasDerivAt_overdampedExp (overdampedRate2 β) ω₀ t).const_mul _)).const_mul _
  refine hd.congr_deriv ?_
  rw [overdampedG0_def]
  have hs1 : overdampedRate1 β ≠ 0 := (overdampedRate1_pos hβ).ne'
  have hs2 : overdampedRate2 β ≠ 0 := (overdampedRate2_pos hβ).ne'
  have hω₀_ne : ω₀ ≠ 0 := hω₀.ne'
  field_simp [hs1, hs2, hω₀_ne]
  ring

/-- First derivative $\dot S_0(t) = -\omega_0^2 G_0(t)$ for the Markovian overdamped oscillator. -/
theorem deriv_overdampedS0_eq {ω₀ β : ℝ} (hω₀ : 0 < ω₀) (hβ : 2 < β) (t : ℝ) :
    deriv (overdampedS0 ω₀ β) t = -ω₀ ^ 2 * overdampedG0 ω₀ β t :=
  (hasDerivAt_overdampedS0 hω₀ hβ t).deriv

/-- Initial derivative $\dot S_0(0) = 0$ for the Markovian overdamped oscillator (Eq. 79). -/
theorem deriv_overdampedS0_zero {ω₀ β : ℝ} (hω₀ : 0 < ω₀) (hβ : 2 < β) :
    deriv (overdampedS0 ω₀ β) 0 = 0 := by
  rw [deriv_overdampedS0_eq hω₀ hβ, overdampedG0_zero hω₀ hβ, mul_zero]

private lemma hasDerivAt_overdampedR0 (ω₀ β t : ℝ) :
    HasDerivAt (overdampedR0 ω₀ β)
      ((ω₀ / Real.sqrt (β ^ 2 - 4)) *
        (overdampedRate1 β ^ 2 * Real.exp (-overdampedRate1 β * (ω₀ * t)) -
          overdampedRate2 β ^ 2 * Real.exp (-overdampedRate2 β * (ω₀ * t)))) t := by
  have hd : HasDerivAt (overdampedR0 ω₀ β)
      ((1 / Real.sqrt (β ^ 2 - 4)) *
        (overdampedRate2 β *
            (-overdampedRate2 β * ω₀ * Real.exp (-overdampedRate2 β * (ω₀ * t))) -
          overdampedRate1 β *
            (-overdampedRate1 β * ω₀ * Real.exp (-overdampedRate1 β * (ω₀ * t))))) t := by
    have hfun : overdampedR0 ω₀ β = fun u ↦
        (1 / Real.sqrt (β ^ 2 - 4)) *
          (overdampedRate2 β * Real.exp (-overdampedRate2 β * (ω₀ * u)) -
            overdampedRate1 β * Real.exp (-overdampedRate1 β * (ω₀ * u))) :=
      funext fun u ↦ overdampedR0_def ω₀ β u
    rw [hfun]
    exact (((hasDerivAt_overdampedExp (overdampedRate2 β) ω₀ t).const_mul _).sub
      ((hasDerivAt_overdampedExp (overdampedRate1 β) ω₀ t).const_mul _)).const_mul _
  refine hd.congr_deriv ?_
  ring

/-- Initial derivative $\dot R_0(0^+) = -\beta\omega_0 = -\gamma$ for the Markovian overdamped
oscillator. -/
theorem deriv_overdampedR0_zero {β : ℝ} (hβ : 2 < β) (ω₀ : ℝ) :
    deriv (overdampedR0 ω₀ β) 0 = -β * ω₀ := by
  rw [(hasDerivAt_overdampedR0 ω₀ β 0).deriv]
  simp only [mul_zero, Real.exp_zero, mul_one]
  have hD : Real.sqrt (β ^ 2 - 4) ≠ 0 := (overdamped_sqrt_pos hβ).ne'
  have hadd := overdampedRate1_add_rate2 β
  have hsub := overdampedRate2_sub_rate1 β
  have hsq : overdampedRate1 β ^ 2 - overdampedRate2 β ^ 2 = -β * Real.sqrt (β ^ 2 - 4) := by
    linear_combination (overdampedRate1 β - overdampedRate2 β) * hadd - β * hsub
  rw [hsq]
  field_simp [hD]

/-- Second-order damped harmonic oscillator ODE
$\dot R_0(t) + \gamma R_0(t) + \omega_0^2 G_0(t) = 0$ (with $\gamma = \beta \omega_0$) for the
Markovian overdamped oscillator (Eq. 78). -/
theorem overdampedR0_ode {ω₀ β : ℝ} (hω₀ : 0 < ω₀) (hβ : 2 < β) (t : ℝ) :
    deriv (overdampedR0 ω₀ β) t + (β * ω₀) * overdampedR0 ω₀ β t +
      ω₀ ^ 2 * overdampedG0 ω₀ β t = 0 := by
  rw [(hasDerivAt_overdampedR0 ω₀ β t).deriv, overdampedR0_def, overdampedG0_def]
  have hω₀_ne : ω₀ ≠ 0 := hω₀.ne'
  have hD : Real.sqrt (β ^ 2 - 4) ≠ 0 := (overdamped_sqrt_pos hβ).ne'
  have h1 := overdampedRate1_sq hβ
  have h2 := overdampedRate2_sq hβ
  set e₁ := Real.exp (-overdampedRate1 β * (ω₀ * t))
  set e₂ := Real.exp (-overdampedRate2 β * (ω₀ * t))
  field_simp [hω₀_ne, hD]
  linear_combination ω₀ * e₁ * h1 - ω₀ * e₂ * h2

/-- Second-order damped harmonic oscillator ODE $\ddot S_0(t) + \gamma \dot S_0(t) +
\omega_0^2 S_0(t) = 0$ (with $\gamma = \beta \omega_0$) for the Markovian overdamped oscillator
(Eq. 78). -/
theorem overdampedS0_ode {ω₀ β : ℝ} (hω₀ : 0 < ω₀) (hβ : 2 < β) (t : ℝ) :
    deriv (deriv (overdampedS0 ω₀ β)) t + (β * ω₀) * deriv (overdampedS0 ω₀ β) t +
      ω₀ ^ 2 * overdampedS0 ω₀ β t = 0 := by
  have hfun : deriv (overdampedS0 ω₀ β) = fun u ↦ -ω₀ ^ 2 * overdampedG0 ω₀ β u :=
    funext fun u ↦ deriv_overdampedS0_eq hω₀ hβ u
  rw [hfun, ((hasDerivAt_overdampedG0 hω₀ hβ t).const_mul (-ω₀ ^ 2)).deriv]
  dsimp only
  rw [overdampedR0_def, overdampedG0_def, overdampedS0_def]
  have hω₀_ne : ω₀ ≠ 0 := hω₀.ne'
  have hs1 : overdampedRate1 β ≠ 0 := (overdampedRate1_pos hβ).ne'
  have hs2 : overdampedRate2 β ≠ 0 := (overdampedRate2_pos hβ).ne'
  have hD : Real.sqrt (β ^ 2 - 4) ≠ 0 := (overdamped_sqrt_pos hβ).ne'
  have h1 := overdampedRate1_sq hβ
  have h2 := overdampedRate2_sq hβ
  set e₁ := Real.exp (-overdampedRate1 β * (ω₀ * t))
  set e₂ := Real.exp (-overdampedRate2 β * (ω₀ * t))
  field_simp [hω₀_ne, hs1, hs2, hD]
  linear_combination ω₀ ^ 2 * overdampedRate2 β * e₁ * h1 -
    ω₀ ^ 2 * overdampedRate1 β * e₂ * h2

/-- Strict positivity $G_0(t) > 0$ for $t > 0$ in the Markovian overdamped regime. -/
theorem overdampedG0_pos {ω₀ β t : ℝ} (hω₀ : 0 < ω₀) (hβ : 2 < β) (ht : 0 < t) :
    0 < overdampedG0 ω₀ β t := by
  rw [overdampedG0_def]
  have hD := overdamped_sqrt_pos hβ
  have hs := overdampedRate1_lt_rate2 hβ
  have hexp : Real.exp (-overdampedRate2 β * (ω₀ * t)) <
      Real.exp (-overdampedRate1 β * (ω₀ * t)) :=
    Real.exp_lt_exp.mpr (by nlinarith [mul_pos hω₀ ht])
  exact mul_pos (by positivity) (sub_pos.mpr hexp)

/-- Strict positivity $S_0(t) > 0$ for $t > 0$ in the Markovian overdamped regime. -/
theorem overdampedS0_pos {ω₀ β t : ℝ} (hω₀ : 0 < ω₀) (hβ : 2 < β) (ht : 0 < t) :
    0 < overdampedS0 ω₀ β t := by
  rw [overdampedS0_def]
  have hD := overdamped_sqrt_pos hβ
  have hs1 := overdampedRate1_pos hβ
  have hs2 := overdampedRate2_pos hβ
  have hs := overdampedRate1_lt_rate2 hβ
  have hinv : 1 / overdampedRate2 β < 1 / overdampedRate1 β :=
    one_div_lt_one_div_of_lt hs1 hs
  have hexp : Real.exp (-overdampedRate2 β * (ω₀ * t)) <
      Real.exp (-overdampedRate1 β * (ω₀ * t)) :=
    Real.exp_lt_exp.mpr (by nlinarith [mul_pos hω₀ ht])
  have hdiff : (1 / overdampedRate2 β) * Real.exp (-overdampedRate2 β * (ω₀ * t)) <
      (1 / overdampedRate1 β) * Real.exp (-overdampedRate1 β * (ω₀ * t)) :=
    mul_lt_mul'' hinv hexp (by positivity) (Real.exp_pos _).le
  exact mul_pos (by positivity) (sub_pos.mpr hdiff)

private lemma tendsto_overdampedExp_atTop {s ω₀ : ℝ} (hs : 0 < s) (hω₀ : 0 < ω₀) :
    Tendsto (fun t ↦ Real.exp (-s * (ω₀ * t))) atTop (nhds 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  have hmul : Tendsto (fun t ↦ (s * ω₀) * t) atTop atTop :=
    tendsto_id.const_mul_atTop (mul_pos hs hω₀)
  exact (tendsto_neg_atTop_atBot.comp hmul).congr fun t ↦ by dsimp [Function.comp_def]; ring

/-- Asymptotic relaxation $\lim_{t \to \infty} \varphi(t) = 1$ of the response function for the
Markovian overdamped oscillator (Section 7, lines 812–815 of `arXiv:2402.12124v1`). -/
theorem tendsto_overdampedResponse_atTop {ω₀ β : ℝ} (hω₀ : 0 < ω₀) (hβ : 2 < β) (α : ℝ) :
    Tendsto (fun t ↦ responseFunction α ω₀ (overdampedS0 ω₀ β) (overdampedG0 ω₀ β) t)
      atTop (nhds 1) := by
  have he1 := tendsto_overdampedExp_atTop (overdampedRate1_pos hβ) hω₀
  have he2 := tendsto_overdampedExp_atTop (overdampedRate2_pos hβ) hω₀
  have hG : Tendsto (overdampedG0 ω₀ β) atTop (nhds 0) := by
    convert (he1.sub he2).const_mul (1 / (ω₀ * Real.sqrt (β ^ 2 - 4))) using 1
    · ext t; simp [overdampedG0_def]
    · simp
  have hS : Tendsto (overdampedS0 ω₀ β) atTop (nhds 0) := by
    convert ((he1.const_mul (1 / overdampedRate1 β)).sub
      (he2.const_mul (1 / overdampedRate2 β))).const_mul (1 / Real.sqrt (β ^ 2 - 4)) using 1
    · ext t; simp [overdampedS0_def]
    · simp
  have hωG : Tendsto (fun t ↦ ω₀ * overdampedG0 ω₀ β t) atTop (nhds 0) := by
    simpa using hG.const_mul ω₀
  have h1 : Tendsto (fun t ↦ 2 * α * overdampedS0 ω₀ β t * (ω₀ * overdampedG0 ω₀ β t))
      atTop (nhds 0) := by
    simpa using ((hS.const_mul (2 * α)).mul hωG)
  have h2 : Tendsto (fun t ↦ α ^ 2 * (ω₀ * overdampedG0 ω₀ β t) ^ 2) atTop (nhds 0) := by
    simpa using (hωG.pow 2).const_mul (α ^ 2)
  simpa [responseFunction_def] using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).add h2

/-- Regime dichotomy (case $\alpha < 0$): for negative perturbation intensity $\alpha < 0$,
$\varphi(t) > 1$ for all $t > 0$ in the Markovian overdamped oscillator (lines 813–815). -/
theorem overdampedResponse_gt_one_of_neg {ω₀ β α t : ℝ} (hω₀ : 0 < ω₀) (hβ : 2 < β)
    (hα : α < 0) (ht : 0 < t) :
    1 < responseFunction α ω₀ (overdampedS0 ω₀ β) (overdampedG0 ω₀ β) t := by
  rw [responseFunction_def]
  have hG := overdampedG0_pos hω₀ hβ ht
  have hS := overdampedS0_pos hω₀ hβ ht
  have h1 : 0 < -2 * α * overdampedS0 ω₀ β t * (ω₀ * overdampedG0 ω₀ β t) := by
    have : 0 < -2 * α := by linarith
    positivity
  have h2 : 0 < α ^ 2 * (ω₀ * overdampedG0 ω₀ β t) ^ 2 := by
    have : α ≠ 0 := hα.ne
    positivity
  linarith

/-- Regime dichotomy (small-$t$ decrease for $\alpha > 0$): for $\alpha > 0$, $\dot\varphi(0) =
-2\alpha\omega_0 < 0$, so $\varphi(t) < 1$ on an initial interval $(0, \delta)$ (line 812). -/
theorem exists_Ioo_overdampedResponse_lt_one {ω₀ β α : ℝ} (hω₀ : 0 < ω₀) (hβ : 2 < β)
    (hα : 0 < α) :
    ∃ δ > 0, ∀ t ∈ Ioo 0 δ,
      responseFunction α ω₀ (overdampedS0 ω₀ β) (overdampedG0 ω₀ β) t < 1 := by
  set resp : ℝ → ℝ := responseFunction α ω₀ (overdampedS0 ω₀ β) (overdampedG0 ω₀ β)
  have hφ0 : resp 0 = 1 := responseFunction_zero_eq_one α ω₀ (overdampedG0_zero hω₀ hβ)
  have hd_val :
      -2 * α * ((-ω₀ ^ 2 * overdampedG0 ω₀ β 0) * (ω₀ * overdampedG0 ω₀ β 0) +
        overdampedS0 ω₀ β 0 * (ω₀ * overdampedR0 ω₀ β 0)) +
      α ^ 2 * (2 * (ω₀ * overdampedG0 ω₀ β 0) ^ (2 - 1) * (ω₀ * overdampedR0 ω₀ β 0)) =
      -2 * α * ω₀ := by
    rw [overdampedG0_zero hω₀ hβ, overdampedS0_zero hβ, overdampedR0_zero hβ]
    ring
  have hd : HasDerivAt resp (-2 * α * ω₀) 0 := by
    have hraw : HasDerivAt resp
        (-2 * α * ((-ω₀ ^ 2 * overdampedG0 ω₀ β 0) * (ω₀ * overdampedG0 ω₀ β 0) +
          overdampedS0 ω₀ β 0 * (ω₀ * overdampedR0 ω₀ β 0)) +
          α ^ 2 * (2 * (ω₀ * overdampedG0 ω₀ β 0) ^ (2 - 1) * (ω₀ * overdampedR0 ω₀ β 0))) 0 := by
      have hG : HasDerivAt (overdampedG0 ω₀ β) (overdampedR0 ω₀ β 0) 0 :=
        hasDerivAt_overdampedG0 hω₀ hβ 0
      have hS : HasDerivAt (overdampedS0 ω₀ β) (-ω₀ ^ 2 * overdampedG0 ω₀ β 0) 0 :=
        hasDerivAt_overdampedS0 hω₀ hβ 0
      have hωG : HasDerivAt (fun u ↦ ω₀ * overdampedG0 ω₀ β u)
          (ω₀ * overdampedR0 ω₀ β 0) 0 := hG.const_mul ω₀
      have h1 : HasDerivAt (fun u ↦ 2 * α * overdampedS0 ω₀ β u * (ω₀ * overdampedG0 ω₀ β u))
          ((2 * α * (-ω₀ ^ 2 * overdampedG0 ω₀ β 0)) * (ω₀ * overdampedG0 ω₀ β 0) +
            (2 * α * overdampedS0 ω₀ β 0) * (ω₀ * overdampedR0 ω₀ β 0)) 0 :=
        (hS.const_mul (2 * α)).mul hωG
      have h2 : HasDerivAt (fun u ↦ α ^ 2 * (ω₀ * overdampedG0 ω₀ β u) ^ 2)
          (α ^ 2 * (2 * (ω₀ * overdampedG0 ω₀ β 0) ^ (2 - 1) * (ω₀ * overdampedR0 ω₀ β 0))) 0 :=
        (hωG.pow 2).const_mul (α ^ 2)
      exact (((hasDerivAt_const 0 (1 : ℝ)).sub h1).add h2).congr_deriv (by ring)
    rwa [hd_val] at hraw
  have hsl : Tendsto (fun t ↦ (resp t - resp 0) / t) (nhdsWithin 0 {0}ᶜ) (nhds (-2 * α * ω₀)) := by
    simpa [div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hd
  have hev : ∀ᶠ t in nhdsWithin 0 {0}ᶜ, (resp t - resp 0) / t < 0 :=
    hsl.eventually (gt_mem_nhds (by nlinarith))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hev
  refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
  have hmem : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht.1]
    exact ht.2
  have hquot : (resp t - 1) / t < 0 := by
    simpa [hφ0] using hδ ⟨hmem, ht.1.ne'⟩
  have hsub : resp t - 1 < 0 := by
    have hmul_neg := mul_neg_of_neg_of_pos hquot ht.1
    rwa [div_mul_cancel₀ _ ht.1.ne'] at hmul_neg
  linarith

private lemma overdamped_lin_eq {ω₀ β : ℝ} (hω₀ : 0 < ω₀) (hβ : 2 < β) (α t : ℝ) :
    α * (ω₀ * overdampedG0 ω₀ β t) - 2 * overdampedS0 ω₀ β t =
      (Real.exp (-overdampedRate1 β * (ω₀ * t)) / Real.sqrt (β ^ 2 - 4)) *
        ((α - 2 * overdampedRate2 β) -
          (α - 2 * overdampedRate1 β) * Real.exp (-Real.sqrt (β ^ 2 - 4) * (ω₀ * t))) := by
  have hs1_pos := overdampedRate1_pos hβ
  have hs2_pos := overdampedRate2_pos hβ
  have hD_pos := overdamped_sqrt_pos hβ
  set D := Real.sqrt (β ^ 2 - 4)
  set s₁ := overdampedRate1 β
  set s₂ := overdampedRate2 β
  have hmul : s₁ * s₂ = 1 := overdampedRate1_mul_rate2 hβ
  have hsub := overdampedRate2_sub_rate1 β
  have hexp_split : Real.exp (-s₂ * (ω₀ * t)) =
      Real.exp (-s₁ * (ω₀ * t)) * Real.exp (-D * (ω₀ * t)) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [D, s₁, s₂] at *
    linear_combination -(ω₀ * t) * hsub
  have hs1_inv : 1 / s₁ = s₂ := by rw [one_div, eq_inv_of_mul_eq_one_right hmul]
  have hs2_inv : 1 / s₂ = s₁ := by rw [one_div, eq_inv_of_mul_eq_one_left hmul]
  rw [overdampedG0_def, overdampedS0_def]
  change α * (ω₀ * ((1 / (ω₀ * D)) *
      (Real.exp (-s₁ * (ω₀ * t)) - Real.exp (-s₂ * (ω₀ * t))))) -
    2 * ((1 / D) * ((1 / s₁) * Real.exp (-s₁ * (ω₀ * t)) -
      (1 / s₂) * Real.exp (-s₂ * (ω₀ * t)))) = _
  rw [hs1_inv, hs2_inv, hexp_split]
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hω₀_ne : ω₀ ≠ 0 := hω₀.ne'
  calc α * (ω₀ * ((1 / (ω₀ * D)) *
          (Real.exp (-s₁ * (ω₀ * t)) - Real.exp (-s₁ * (ω₀ * t)) * Real.exp (-D * (ω₀ * t))))) -
        2 * ((1 / D) * (s₂ * Real.exp (-s₁ * (ω₀ * t)) -
          s₁ * (Real.exp (-s₁ * (ω₀ * t)) * Real.exp (-D * (ω₀ * t)))))
      = α * ((1 / D) *
          (Real.exp (-s₁ * (ω₀ * t)) - Real.exp (-s₁ * (ω₀ * t)) * Real.exp (-D * (ω₀ * t)))) -
        2 * ((1 / D) * (s₂ * Real.exp (-s₁ * (ω₀ * t)) -
          s₁ * (Real.exp (-s₁ * (ω₀ * t)) * Real.exp (-D * (ω₀ * t))))) := by
        field_simp [hω₀_ne, hD_ne]
    _ = (Real.exp (-s₁ * (ω₀ * t)) / D) *
          ((α - 2 * s₂) - (α - 2 * s₁) * Real.exp (-D * (ω₀ * t))) := by ring

/-- Regime dichotomy (sub-threshold stay below $1$): for $0 < \alpha \le 2 s_2$, the response
function satisfies $\varphi(t) < 1$ for all $t > 0$ in the Markovian overdamped oscillator
(line 812). -/
theorem overdampedResponse_lt_one_of_pos_le {ω₀ β α t : ℝ} (hω₀ : 0 < ω₀) (hβ : 2 < β)
    (hα0 : 0 < α) (hα : α ≤ 2 * overdampedRate2 β) (ht : 0 < t) :
    responseFunction α ω₀ (overdampedS0 ω₀ β) (overdampedG0 ω₀ β) t < 1 := by
  have hD_pos := overdamped_sqrt_pos hβ
  have hs_lt := overdampedRate1_lt_rate2 hβ
  have hG_pos := overdampedG0_pos hω₀ hβ ht
  set D := Real.sqrt (β ^ 2 - 4)
  set s₁ := overdampedRate1 β
  set s₂ := overdampedRate2 β
  have hexp_pos : 0 < Real.exp (-D * (ω₀ * t)) := Real.exp_pos _
  have hexp_lt : Real.exp (-D * (ω₀ * t)) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hD_pos (mul_pos hω₀ ht)])
  have hneg_factor : (α - 2 * s₂) - (α - 2 * s₁) * Real.exp (-D * (ω₀ * t)) < 0 := by
    by_cases hle : α ≤ 2 * s₁
    · nlinarith
    · push Not at hle
      nlinarith
  have hlin_neg : α * (ω₀ * overdampedG0 ω₀ β t) - 2 * overdampedS0 ω₀ β t < 0 := by
    rw [overdamped_lin_eq hω₀ hβ α t]
    exact mul_neg_of_pos_of_neg (div_pos (Real.exp_pos _) hD_pos) hneg_factor
  rw [responseFunction_def]
  have hprod : (α * (ω₀ * overdampedG0 ω₀ β t)) *
      (α * (ω₀ * overdampedG0 ω₀ β t) - 2 * overdampedS0 ω₀ β t) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hlin_neg
  linarith

/-- Regime dichotomy (large-$\alpha$ overshoot): for $\alpha > 2 s_2$, the response function
$\varphi(t)$ exceeds $1$ at sufficiently large times before returning to $1$ (line 812). -/
theorem exists_pos_overdampedResponse_gt_one {ω₀ β α : ℝ} (hω₀ : 0 < ω₀) (hβ : 2 < β)
    (hα : 2 * overdampedRate2 β < α) :
    ∃ t > 0, 1 < responseFunction α ω₀ (overdampedS0 ω₀ β) (overdampedG0 ω₀ β) t := by
  have hD_pos := overdamped_sqrt_pos hβ
  set D := Real.sqrt (β ^ 2 - 4)
  set s₁ := overdampedRate1 β
  set s₂ := overdampedRate2 β
  have hlim : Tendsto (fun t ↦ (α - 2 * s₂) - (α - 2 * s₁) * Real.exp (-D * (ω₀ * t)))
      atTop (nhds (α - 2 * s₂)) := by
    have he := (tendsto_overdampedExp_atTop hD_pos hω₀).const_mul (α - 2 * s₁)
    simpa using (tendsto_const_nhds (x := α - 2 * s₂)).sub he
  have hev := (hlim.eventually (lt_mem_nhds (by linarith : 0 < α - 2 * s₂))).and
    (eventually_gt_atTop (0 : ℝ))
  obtain ⟨t, hpos_diff, ht⟩ := hev.exists
  refine ⟨t, ht, ?_⟩
  have hG_pos := overdampedG0_pos hω₀ hβ ht
  have hα_pos : 0 < α := by linarith [overdampedRate2_pos hβ]
  have hlin_pos : 0 < α * (ω₀ * overdampedG0 ω₀ β t) - 2 * overdampedS0 ω₀ β t := by
    rw [overdamped_lin_eq hω₀ hβ α t]
    exact mul_pos (div_pos (Real.exp_pos _) hD_pos) hpos_diff
  rw [responseFunction_def]
  have hprod : 0 < (α * (ω₀ * overdampedG0 ω₀ β t)) *
      (α * (ω₀ * overdampedG0 ω₀ β t) - 2 * overdampedS0 ω₀ β t) :=
    mul_pos (by positivity) hlin_pos
  linarith

/-! ### Model 2: Rubin Semi-Infinite Harmonic Chain Bath (Eqs. 81–84) -/

/-- Bessel recurrence identity $\frac{\omega_*}{2}\frac{J_1(\omega_* t)}{t} =
\frac{\omega_*^2}{4}[J_0(\omega_* t) + J_2(\omega_* t)]$ for $t \ne 0$
(Eq. 81 of `arXiv:2402.12124v1`). -/
theorem rubinKernel_eq_besselJ_one_div (ωStar : ℝ) {t : ℝ} (ht : t ≠ 0) :
    ωStar / 2 * (Real.besselJ 1 (ωStar * t) / t) = rubinKernel ωStar t := by
  by_cases hω : ωStar = 0
  · subst hω; simp [rubinKernel_def]
  rw [rubinKernel_def]
  have hrec := Real.two_mul_self_mul_besselJ 1 (ωStar * t)
  norm_num at hrec
  field_simp [ht, hω] at hrec ⊢
  linear_combination 2 * hrec

private lemma hasSum_real_besselJ_natCast (n : ℕ) (x : ℝ) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * (x / 2) ^ (2 * j + n) /
      ((j.factorial : ℝ) * ((j + n).factorial : ℝ))) (Real.besselJ n x) := by
  have hc := Complex.hasSum_re (Complex.hasSum_besselJ_natCast n (x : ℂ))
  have hre : (Complex.besselJ (n : ℂ) (x : ℂ)).re = Real.besselJ n x := by
    simp [Real.besselJ_eq_re]
  rw [hre] at hc
  refine hc.congr_fun fun j ↦ ?_
  have hterm : (-1 : ℂ) ^ j * ((x : ℂ) / 2) ^ (2 * j + n) /
      ((j.factorial : ℂ) * ((j + n).factorial : ℂ)) =
      (((-1 : ℝ) ^ j * (x / 2) ^ (2 * j + n) /
        ((j.factorial : ℝ) * ((j + n).factorial : ℝ)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hterm, Complex.ofReal_re]

private lemma hasSum_besselJ_zero_add_two_div_two (y : ℝ) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * (y / 2) ^ (2 * k) /
      (2 * (k.factorial : ℝ) * ((k + 1).factorial : ℝ)))
      ((Real.besselJ 0 y + Real.besselJ 2 y) / 2) := by
  have hsum_eq : (Real.besselJ 0 y + Real.besselJ 2 y) / 2 =
      ((Real.besselJ 0 y + Real.besselJ 2 y) / 2 - 1 / 2) +
        ∑ i ∈ Finset.range 1, (-1 : ℝ) ^ i * (y / 2) ^ (2 * i) /
          (2 * (i.factorial : ℝ) * ((i + 1).factorial : ℝ)) := by
    simp
  rw [hsum_eq]
  refine (hasSum_nat_add_iff 1).mp ?_
  have h0_sum : Real.besselJ 0 y = (Real.besselJ 0 y - 1) +
      ∑ i ∈ Finset.range 1, (-1 : ℝ) ^ i * (y / 2) ^ (2 * i + 0) /
        ((i.factorial : ℝ) * ((i + 0).factorial : ℝ)) := by
    simp
  have h0_raw : HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * (y / 2) ^ (2 * j + 0) /
      ((j.factorial : ℝ) * ((j + 0).factorial : ℝ))) (Real.besselJ 0 y) := by
    simpa using hasSum_real_besselJ_natCast 0 y
  rw [h0_sum] at h0_raw
  have h0 := (hasSum_nat_add_iff 1).mpr h0_raw
  have h2 := hasSum_real_besselJ_natCast 2 y
  have hcomb : HasSum (fun k : ℕ ↦
      ((-1 : ℝ) ^ (k + 1) * (y / 2) ^ (2 * (k + 1) + 0) /
          (((k + 1).factorial : ℝ) * ((k + 1 + 0).factorial : ℝ)) +
        (-1 : ℝ) ^ k * (y / 2) ^ (2 * k + 2) /
          ((k.factorial : ℝ) * ((k + 2).factorial : ℝ))) / 2)
      ((Real.besselJ 0 y - 1 + Real.besselJ 2 y) / 2) :=
    (h0.add h2).div_const 2
  have heq : (Real.besselJ 0 y - 1 + Real.besselJ 2 y) / 2 =
      (Real.besselJ 0 y + Real.besselJ 2 y) / 2 - 1 / 2 := by ring
  rw [heq] at hcomb
  refine hcomb.congr_fun fun k ↦ ?_
  have hk1 : ((k + 1).factorial : ℝ) = (k + 1 : ℝ) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hk2 : ((k + 2).factorial : ℝ) = (k + 2 : ℝ) * ((k + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ (k + 1)]; push_cast; ring
  have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
  have hk1_ne : (k + 1 : ℝ) ≠ 0 := by positivity
  have hk2_ne : (k + 2 : ℝ) ≠ 0 := by positivity
  rw [hk2, hk1]
  rw [show 2 * (k + 1) + 0 = 2 * k + 2 by ring, show k + 1 + 0 = k + 1 by ring, pow_succ]
  field_simp [hkf, hk1_ne, hk2_ne]
  ring

private lemma integral_sub_pow_mul_pow :
    ∀ (a b : ℕ) (x : ℝ),
      ∫ u in (0 : ℝ)..x, (x - u) ^ a * u ^ b =
        x ^ (a + b + 1) * ((a.factorial : ℝ) * (b.factorial : ℝ)) /
          ((a + b + 1).factorial : ℝ)
  | 0, b, x => by
    simp only [pow_zero, one_mul, zero_add, Nat.factorial_zero, Nat.cast_one, integral_pow,
      sub_zero, zero_pow (Nat.succ_ne_zero b)]
    have hb1 : ((b + 1).factorial : ℝ) = (b + 1 : ℝ) * (b.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hb1_ne : (b + 1 : ℝ) ≠ 0 := by positivity
    have hbf : (b.factorial : ℝ) ≠ 0 := by positivity
    rw [hb1]
    field_simp [hb1_ne, hbf]
  | a + 1, b, x => by
    have hu : ∀ t ∈ uIcc (0 : ℝ) x,
        HasDerivAt (fun s ↦ (x - s) ^ (a + 1)) (-((a + 1 : ℝ) * (x - t) ^ a)) t := by
      intro t _
      have h1 : HasDerivAt (fun s ↦ x - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub x
      convert (hasDerivAt_pow (a + 1) (x - t)).comp t h1 using 1
      · ext s; simp
      · push_cast; ring
    have hv : ∀ t ∈ uIcc (0 : ℝ) x,
        HasDerivAt (fun s ↦ s ^ (b + 1) / (b + 1 : ℝ)) (t ^ b) t := by
      intro t _
      have hb1 : (b + 1 : ℝ) ≠ 0 := by positivity
      simpa [Nat.add_sub_cancel, hb1] using ((hasDerivAt_pow (b + 1) t).div_const (b + 1 : ℝ))
    have hu_int : IntervalIntegrable (fun t ↦ -((a + 1 : ℝ) * (x - t) ^ a)) volume 0 x :=
      (by fun_prop : Continuous fun t : ℝ ↦ -((a + 1 : ℝ) * (x - t) ^ a)).intervalIntegrable 0 x
    have hv_int : IntervalIntegrable (fun t ↦ t ^ b) volume 0 x :=
      (by fun_prop : Continuous fun t : ℝ ↦ t ^ b).intervalIntegrable 0 x
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu_int hv_int
    simp only [sub_self, zero_pow (Nat.succ_ne_zero a), zero_mul, sub_zero,
      zero_pow (Nat.succ_ne_zero b), zero_div, mul_zero] at hibp
    have hrearr : (∫ t in (0 : ℝ)..x, -((a + 1 : ℝ) * (x - t) ^ a) * (t ^ (b + 1) / (b + 1 : ℝ))) =
        -((a + 1 : ℝ) / (b + 1 : ℝ)) * ∫ t in (0 : ℝ)..x, (x - t) ^ a * t ^ (b + 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      ring
    rw [hrearr] at hibp
    have hstep : ∫ t in (0 : ℝ)..x, (x - t) ^ (a + 1) * t ^ b =
        ((a + 1 : ℝ) / (b + 1 : ℝ)) * ∫ t in (0 : ℝ)..x, (x - t) ^ a * t ^ (b + 1) := by
      linarith
    rw [hstep, integral_sub_pow_mul_pow a (b + 1) x]
    have ha1 : ((a + 1).factorial : ℝ) = (a + 1 : ℝ) * (a.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hb1 : ((b + 1).factorial : ℝ) = (b + 1 : ℝ) * (b.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hb1_ne : (b + 1 : ℝ) ≠ 0 := by positivity
    rw [ha1, hb1, show a + 1 + b + 1 = a + (b + 1) + 1 by ring]
    field_simp [hb1_ne]

private lemma factorial_div_eq_catalan (m : ℕ) :
    ((2 * m).factorial : ℚ) / ((m.factorial : ℚ) * ((m + 1).factorial : ℚ)) = (catalan m : ℚ) := by
  have h1 : (m + 1) * catalan m = (2 * m).choose m := by
    rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose]
  have h2 : (2 * m).choose m * m.factorial * m.factorial = (2 * m).factorial := by
    simpa [two_mul] using Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left m two_pos)
  have h3 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
  have hnat : catalan m * (m.factorial * (m + 1).factorial) = (2 * m).factorial := by
    calc catalan m * (m.factorial * (m + 1).factorial)
        = ((m + 1) * catalan m) * m.factorial * m.factorial := by rw [h3]; ring
      _ = (2 * m).factorial := by rw [h1, h2]
  have hq : (catalan m : ℚ) * ((m.factorial : ℚ) * ((m + 1).factorial : ℚ)) =
      ((2 * m).factorial : ℚ) := by exact_mod_cast hnat
  have hden : (m.factorial : ℚ) * ((m + 1).factorial : ℚ) ≠ 0 := by positivity
  exact div_eq_of_eq_mul hden hq.symm

private lemma odd_factorial_div_eq_catalan (m : ℕ) :
    ((2 * m + 1).factorial : ℚ) / ((m.factorial : ℚ) * ((m + 1).factorial : ℚ)) =
      ((m + 2 : ℚ) / 2) * (catalan (m + 1) : ℚ) := by
  have hcat := factorial_div_eq_catalan (m + 1)
  have hden1 : ((m + 1).factorial : ℚ) * ((m + 2).factorial : ℚ) ≠ 0 := by positivity
  have hden2 : (m.factorial : ℚ) * ((m + 1).factorial : ℚ) ≠ 0 := by positivity
  have hmul := (div_eq_iff hden1).mp hcat
  have hf1 : ((2 * (m + 1)).factorial : ℚ) =
      2 * (m + 1 : ℚ) * ((2 * m + 1).factorial : ℚ) := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Nat.factorial_succ]
    push_cast; ring
  have hf2 : ((m + 1).factorial : ℚ) = (m + 1 : ℚ) * (m.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf3 : ((m + 2).factorial : ℚ) = (m + 2 : ℚ) * ((m + 1).factorial : ℚ) := by
    rw [Nat.factorial_succ (m + 1)]; push_cast; ring
  rw [hf1, hf2, hf3] at hmul
  have hm1_ne : (m + 1 : ℚ) ≠ 0 := by positivity
  have hmul' : 2 * ((2 * m + 1).factorial : ℚ) =
      (catalan (m + 1) : ℚ) * (m.factorial : ℚ) * ((m + 2 : ℚ) * ((m + 1).factorial : ℚ)) := by
    apply mul_left_cancel₀ hm1_ne
    linear_combination hmul
  field_simp [hden2]
  linear_combination hmul'

private lemma catalan_convolution_identity (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1),
      (((2 * k).factorial : ℚ) / ((k.factorial : ℚ) * ((k + 1).factorial : ℚ))) *
        (((2 * (N - k) + 1).factorial : ℚ) /
          (((N - k).factorial : ℚ) * ((N - k + 1).factorial : ℚ))) =
      ((2 * N + 2).factorial : ℚ) / ((N.factorial : ℚ) * ((N + 2).factorial : ℚ)) := by
  have hterm : ∀ k ∈ Finset.range (N + 1),
      (((2 * k).factorial : ℚ) / ((k.factorial : ℚ) * ((k + 1).factorial : ℚ))) *
        (((2 * (N - k) + 1).factorial : ℚ) /
          (((N - k).factorial : ℚ) * ((N - k + 1).factorial : ℚ))) =
      ((N - k + 2 : ℚ) / 2) * (catalan k : ℚ) * (catalan (N - k + 1) : ℚ) := by
    intro k hk
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [factorial_div_eq_catalan, odd_factorial_div_eq_catalan]
    push_cast [hk_le]
    ring
  rw [Finset.sum_congr rfl hterm]
  let f : ℕ → ℚ := fun j ↦ ((j + 1 : ℚ) / 2) * (catalan (N + 1 - j) : ℚ) * (catalan j : ℚ)
  have hrefl : ∑ k ∈ Finset.range (N + 1),
      ((N - k + 2 : ℚ) / 2) * (catalan k : ℚ) * (catalan (N - k + 1) : ℚ) =
      ∑ k ∈ Finset.range (N + 1), f (k + 1) := by
    symm
    rw [← Finset.sum_range_reflect (fun k ↦ f (k + 1)) (N + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show N + 1 - 1 - k = N - k by omega]
    dsimp [f]
    rw [show N + 1 - (N - k + 1) = k by omega]
    push_cast [hk_le]
    ring
  have hsplit : ∑ j ∈ Finset.range (N + 2), f j =
      (∑ k ∈ Finset.range (N + 1), f (k + 1)) + f 0 :=
    Finset.sum_range_succ' f (N + 1)
  have hsym : 2 * ∑ j ∈ Finset.range (N + 2), f j =
      ((N + 3 : ℚ) / 2) * ∑ j ∈ Finset.range (N + 2),
        (catalan (N + 1 - j) : ℚ) * (catalan j : ℚ) := by
    have h1 := Finset.sum_range_reflect f (N + 2)
    rw [show N + 2 - 1 = N + 1 by omega] at h1
    have h2 : (∑ j ∈ Finset.range (N + 2), f j) +
        (∑ j ∈ Finset.range (N + 2), f (N + 1 - j)) =
        ∑ j ∈ Finset.range (N + 2), (f j + f (N + 1 - j)) := Finset.sum_add_distrib.symm
    rw [h1] at h2
    have hsum_term : ∑ j ∈ Finset.range (N + 2), (f j + f (N + 1 - j)) =
        ∑ j ∈ Finset.range (N + 2),
          ((N + 3 : ℚ) / 2) * ((catalan (N + 1 - j) : ℚ) * (catalan j : ℚ)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      dsimp [f]
      rw [Nat.sub_sub_self hj_le]
      push_cast [hj_le]
      ring
    rw [hsum_term, ← Finset.mul_sum] at h2
    linarith
  have hcat_succ : ∑ j ∈ Finset.range (N + 2), (catalan (N + 1 - j) : ℚ) * (catalan j : ℚ) =
      (catalan (N + 2) : ℚ) := by
    have h := catalan_succ (N + 1)
    rw [Fin.sum_univ_eq_sum_range (fun x ↦ catalan x * catalan (N + 1 - x)) (N + 2)] at h
    have hq : (catalan (N + 2) : ℚ) =
        ∑ x ∈ Finset.range (N + 2), (catalan x : ℚ) * (catalan (N + 1 - x) : ℚ) := by
      exact_mod_cast h
    rw [hq, ← Finset.sum_range_reflect
      (fun x ↦ (catalan x : ℚ) * (catalan (N + 1 - x) : ℚ)) (N + 2)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show N + 2 - 1 = N + 1 by omega, Nat.sub_sub_self hj_le]
  have hstep_cat : (N + 3 : ℚ) * (catalan (N + 2) : ℚ) =
      2 * (2 * N + 3 : ℚ) * (catalan (N + 1) : ℚ) := by
    have ha : (N + 3) * catalan (N + 2) = (N + 2).centralBinom :=
      succ_mul_catalan_eq_centralBinom (N + 2)
    have hb : (N + 2) * (N + 2).centralBinom = 2 * (2 * N + 3) * (N + 1).centralBinom := by
      simpa [show 2 * (N + 1) + 1 = 2 * N + 3 by ring] using
        Nat.succ_mul_centralBinom_succ (N + 1)
    have hc : (N + 2) * catalan (N + 1) = (N + 1).centralBinom :=
      succ_mul_catalan_eq_centralBinom (N + 1)
    have hnat : (N + 3) * catalan (N + 2) = 2 * (2 * N + 3) * catalan (N + 1) := by
      have hmul : (N + 2) * ((N + 3) * catalan (N + 2)) =
          (N + 2) * (2 * (2 * N + 3) * catalan (N + 1)) := by
        calc (N + 2) * ((N + 3) * catalan (N + 2))
            = (N + 2) * (N + 2).centralBinom := by rw [ha]
          _ = 2 * (2 * N + 3) * (N + 1).centralBinom := hb
          _ = 2 * (2 * N + 3) * ((N + 2) * catalan (N + 1)) := by rw [hc]
          _ = (N + 2) * (2 * (2 * N + 3) * catalan (N + 1)) := by ring
      exact Nat.mul_left_cancel (by positivity : 0 < N + 2) hmul
    exact_mod_cast hnat
  have hrhs : ((2 * N + 2).factorial : ℚ) / ((N.factorial : ℚ) * ((N + 2).factorial : ℚ)) =
      (N + 1 : ℚ) * (catalan (N + 1) : ℚ) := by
    have hcat := factorial_div_eq_catalan (N + 1)
    have hden1 : ((N + 1).factorial : ℚ) * ((N + 2).factorial : ℚ) ≠ 0 := by positivity
    have hden2 : (N.factorial : ℚ) * ((N + 2).factorial : ℚ) ≠ 0 := by positivity
    have hmul := (div_eq_iff hden1).mp hcat
    have hf : ((N + 1).factorial : ℚ) = (N + 1 : ℚ) * (N.factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hf] at hmul
    field_simp [hden2]
    linear_combination hmul
  rw [hrefl, hrhs]
  have hf0 : f 0 = (1 / 2 : ℚ) * (catalan (N + 1) : ℚ) := by
    simp [f, catalan_zero]
  rw [hcat_succ] at hsym
  linarith

/-- Gegenbauer–Neumann Bessel convolution identity:
$\int_0^x \frac{J_0(x - u) + J_2(x - u)}{2} J_1(u)\,du = J_2(x)$ for all $x \in \mathbb{R}$. -/
theorem integral_besselJ_zero_add_two_mul_besselJ_one (x : ℝ) :
    ∫ u in (0 : ℝ)..x,
      (Real.besselJ 0 (x - u) + Real.besselJ 2 (x - u)) / 2 * Real.besselJ 1 u =
      Real.besselJ 2 x := by
  let a : ℕ → ℝ → ℝ := fun k y ↦
    (-1 : ℝ) ^ k * (y / 2) ^ (2 * k) / (2 * (k.factorial : ℝ) * ((k + 1).factorial : ℝ))
  let b : ℕ → ℝ → ℝ := fun m u ↦
    (-1 : ℝ) ^ m * (u / 2) ^ (2 * m + 1) / ((m.factorial : ℝ) * ((m + 1).factorial : ℝ))
  let M : ℕ × ℕ → ℝ := fun p ↦
    ((|x| / 2) ^ (2 * p.1) / (2 * (p.1.factorial : ℝ) * ((p.1 + 1).factorial : ℝ))) *
      ((|x| / 2) ^ (2 * p.2 + 1) / ((p.2.factorial : ℝ) * ((p.2 + 1).factorial : ℝ)))
  have hsumA : Summable fun k : ℕ ↦ ((|x| / 2) ^ 2) ^ k / (k.factorial : ℝ) :=
    Real.summable_pow_div_factorial ((|x| / 2) ^ 2)
  have hsumB : Summable fun m : ℕ ↦
      (|x| / 2) * (((|x| / 2) ^ 2) ^ m / (m.factorial : ℝ)) :=
    hsumA.mul_left (|x| / 2)
  have hM1 : Summable fun k : ℕ ↦
      (|x| / 2) ^ (2 * k) / (2 * (k.factorial : ℝ) * ((k + 1).factorial : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hsumA
    have hfac : (k.factorial : ℝ) ≤ 2 * (k.factorial : ℝ) * ((k + 1).factorial : ℝ) := by
      have h1 : (1 : ℝ) ≤ 2 * ((k + 1).factorial : ℝ) := by
        have : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
        linarith
      nlinarith [show (0 : ℝ) ≤ (k.factorial : ℝ) by positivity]
    rw [pow_mul]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
  have hM2 : Summable fun m : ℕ ↦
      (|x| / 2) ^ (2 * m + 1) / ((m.factorial : ℝ) * ((m + 1).factorial : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hsumB
    have hfac : (m.factorial : ℝ) ≤ (m.factorial : ℝ) * ((m + 1).factorial : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((m + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (m + 1)
      nlinarith [show (0 : ℝ) ≤ (m.factorial : ℝ) by positivity]
    calc (|x| / 2) ^ (2 * m + 1) / ((m.factorial : ℝ) * ((m + 1).factorial : ℝ))
        ≤ (|x| / 2) ^ (2 * m + 1) / (m.factorial : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
      _ = (|x| / 2) * (((|x| / 2) ^ 2) ^ m / (m.factorial : ℝ)) := by
          rw [pow_add, pow_one, pow_mul]; ring
  have hM_sum : Summable M :=
    Summable.mul_of_nonneg hM1 hM2 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hdom : HasSum (fun p : ℕ × ℕ ↦ ∫ u in (0 : ℝ)..x, a p.1 (x - u) * b p.2 u)
      (∫ u in (0 : ℝ)..x,
        (Real.besselJ 0 (x - u) + Real.besselJ 2 (x - u)) / 2 * Real.besselJ 1 u) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun p _ ↦ M p) (fun p ↦ by dsimp [a, b]; fun_prop)
      (fun p ↦ ae_of_all _ fun u hu ↦ ?_)
      (ae_of_all _ fun _ _ ↦ hM_sum) intervalIntegrable_const
      (ae_of_all _ fun u _ ↦ ?_)
    · have hu_le : |u| ≤ |x| := by
        rcases le_total 0 x with hx | hx
        · rw [uIoc_of_le hx] at hu; rw [abs_of_pos hu.1, abs_of_nonneg hx]; exact hu.2
        · rw [uIoc_of_ge hx] at hu; rw [abs_of_nonpos hu.2, abs_of_nonpos hx]; linarith [hu.1]
      have hxu_le : |x - u| ≤ |x| := by
        rcases le_total 0 x with hx | hx
        · rw [uIoc_of_le hx] at hu
          rw [abs_of_nonneg (by linarith [hu.2]), abs_of_nonneg hx]; linarith [hu.1]
        · rw [uIoc_of_ge hx] at hu
          rw [abs_of_nonpos (by linarith [hu.1]), abs_of_nonpos hx]; linarith [hu.2]
      dsimp [a, b, M]
      simp only [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2), Nat.abs_cast]
      have h1 : (|x - u| / 2) ^ (2 * p.1) ≤ (|x| / 2) ^ (2 * p.1) := by gcongr
      have h2 : (|u| / 2) ^ (2 * p.2 + 1) ≤ (|x| / 2) ^ (2 * p.2 + 1) := by gcongr
      gcongr
    · have ha_sum := hasSum_besselJ_zero_add_two_div_two (x - u)
      have hb_sum : HasSum (fun j ↦ b j u) (Real.besselJ 1 u) := by
        simpa [b] using hasSum_real_besselJ_natCast 1 u
      have ha_norm : Summable fun k : ℕ ↦ ‖a k (x - u)‖ := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
          (Real.summable_pow_div_factorial ((|x - u| / 2) ^ 2))
        dsimp [a]
        simp only [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos (by positivity : (0 : ℝ) < 2), Nat.abs_cast]
        rw [pow_mul]
        have hfac : (k.factorial : ℝ) ≤ 2 * (k.factorial : ℝ) * ((k + 1).factorial : ℝ) := by
          have h1 : (1 : ℝ) ≤ 2 * ((k + 1).factorial : ℝ) := by
            have : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) := by
              exact_mod_cast Nat.factorial_pos (k + 1)
            linarith
          nlinarith [show (0 : ℝ) ≤ (k.factorial : ℝ) by positivity]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
      have hb_norm : Summable fun m : ℕ ↦ ‖b m u‖ := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
          ((Real.summable_pow_div_factorial ((|u| / 2) ^ 2)).mul_left (|u| / 2))
        dsimp [b]
        simp only [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos (by positivity : (0 : ℝ) < 2), Nat.abs_cast]
        have hfac : (m.factorial : ℝ) ≤ (m.factorial : ℝ) * ((m + 1).factorial : ℝ) := by
          have h1 : (1 : ℝ) ≤ ((m + 1).factorial : ℝ) := by
            exact_mod_cast Nat.factorial_pos (m + 1)
          nlinarith [show (0 : ℝ) ≤ (m.factorial : ℝ) by positivity]
        calc (|u| / 2) ^ (2 * m + 1) / ((m.factorial : ℝ) * ((m + 1).factorial : ℝ))
            ≤ (|u| / 2) ^ (2 * m + 1) / (m.factorial : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
          _ = (|u| / 2) * (((|u| / 2) ^ 2) ^ m / (m.factorial : ℝ)) := by
              rw [pow_add, pow_one, pow_mul]; ring
      exact ha_sum.mul hb_sum (summable_mul_of_summable_norm ha_norm hb_norm)
  let fib : ℕ × ℕ → ℕ := fun p ↦ p.1 + p.2
  have hJ2 : HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * (x / 2) ^ (2 * j + 2) /
      ((j.factorial : ℝ) * ((j + 2).factorial : ℝ))) (Real.besselJ 2 x) := by
    simpa using hasSum_real_besselJ_natCast 2 x
  refine (((Equiv.sigmaFiberEquiv fib).hasSum_iff.mpr hdom).sigma
    (g := fun N : ℕ ↦ (-1 : ℝ) ^ N * (x / 2) ^ (2 * N + 2) /
      ((N.factorial : ℝ) * ((N + 2).factorial : ℝ))) fun N ↦ ?_).unique hJ2
  let e : Finset.range (N + 1) ≃ {p : ℕ × ℕ // fib p = N} :=
    { toFun := fun k ↦ ⟨(k.1, N - k.1), by
        have hk := Finset.mem_range.mp k.2; dsimp [fib]; omega⟩
      invFun := fun p ↦ ⟨p.1.1, Finset.mem_range.mpr (by
        have hp : p.1.1 + p.1.2 = N := p.2; omega)⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨k, m⟩, hkm⟩ ↦
        Subtype.ext (Prod.ext rfl (by dsimp only [fib] at hkm ⊢; omega)) }
  rw [← e.hasSum_iff]
  have hfin := (hasSum_fintype (fun k : Finset.range (N + 1) ↦
    ∫ u in (0 : ℝ)..x, a k.1 (x - u) * b (N - k.1) u)).congr_fun fun k ↦ by
      dsimp [Function.comp_def, Equiv.sigmaFiberEquiv, e, fib]
  rw [Finset.sum_coe_sort (Finset.range (N + 1))
    (fun k ↦ ∫ u in (0 : ℝ)..x, a k (x - u) * b (N - k) u)] at hfin
  have hterm : ∀ k ∈ Finset.range (N + 1),
      (∫ u in (0 : ℝ)..x, a k (x - u) * b (N - k) u) =
      ((-1 : ℝ) ^ N * (x / 2) ^ (2 * N + 2) / ((2 * N + 2).factorial : ℝ)) *
        ((((2 * k).factorial : ℚ) / ((k.factorial : ℚ) * ((k + 1).factorial : ℚ))) *
          (((2 * (N - k) + 1).factorial : ℚ) /
            (((N - k).factorial : ℚ) * ((N - k + 1).factorial : ℚ))) : ℚ) := by
    intro k hk
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hint_eq : (∫ u in (0 : ℝ)..x, a k (x - u) * b (N - k) u) =
        ((-1 : ℝ) ^ N / (2 ^ (2 * N + 2) *
          ((k.factorial : ℝ) * ((k + 1).factorial : ℝ) *
            ((N - k).factorial : ℝ) * ((N - k + 1).factorial : ℝ)))) *
          ∫ u in (0 : ℝ)..x, (x - u) ^ (2 * k) * u ^ (2 * (N - k) + 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      dsimp [a, b]
      rw [div_pow, div_pow]
      have hneg1 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (N - k) = (-1 : ℝ) ^ N := by
        rw [← pow_add, show k + (N - k) = N by omega]
      have h2 : (2 : ℝ) ^ (2 * N + 2) =
          (2 : ℝ) * (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (2 * (N - k) + 1) := by
        rw [← pow_succ', ← pow_add]
        congr 1; omega
      rw [h2]
      calc (-1 : ℝ) ^ k * ((x - u) ^ (2 * k) / 2 ^ (2 * k)) / (2 * ↑k ! * ↑(k + 1)!) *
            ((-1 : ℝ) ^ (N - k) * (u ^ (2 * (N - k) + 1) / 2 ^ (2 * (N - k) + 1)) /
              (↑(N - k)! * ↑(N - k + 1)!))
          = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ (N - k)) /
              (2 * (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (2 * (N - k) + 1) *
                (↑k ! * ↑(k + 1)! * ↑(N - k)! * ↑(N - k + 1)!)) *
              ((x - u) ^ (2 * k) * u ^ (2 * (N - k) + 1)) := by ring
        _ = _ := by rw [hneg1]
    rw [hint_eq, integral_sub_pow_mul_pow (2 * k) (2 * (N - k) + 1) x]
    have hidx : 2 * k + (2 * (N - k) + 1) + 1 = 2 * N + 2 := by omega
    rw [hidx]
    push_cast
    rw [div_pow]
    have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
    have hk1f : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
    have hnkf : ((N - k).factorial : ℝ) ≠ 0 := by positivity
    have hnk1f : ((N - k + 1).factorial : ℝ) ≠ 0 := by positivity
    have h2f : ((2 * N + 2).factorial : ℝ) ≠ 0 := by positivity
    have hpow2 : (2 : ℝ) ^ (2 * N + 2) ≠ 0 := by positivity
    field_simp [hkf, hk1f, hnkf, hnk1f, h2f, hpow2]
  have hsum_eq : (∑ k ∈ Finset.range (N + 1), ∫ u in (0 : ℝ)..x, a k (x - u) * b (N - k) u) =
      (-1 : ℝ) ^ N * (x / 2) ^ (2 * N + 2) / ((N.factorial : ℝ) * ((N + 2).factorial : ℝ)) := by
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Rat.cast_sum,
      catalan_convolution_identity N]
    push_cast
    have hNf : (N.factorial : ℝ) ≠ 0 := by positivity
    have hN2f : ((N + 2).factorial : ℝ) ≠ 0 := by positivity
    have h2f : ((2 * N + 2).factorial : ℝ) ≠ 0 := by positivity
    field_simp [hNf, hN2f, h2f]
  rwa [hsum_eq] at hfin

private lemma hasDerivAt_rubinBessel (n : ℤ) (ωStar t : ℝ) :
    HasDerivAt (fun s ↦ Real.besselJ n (ωStar * s))
      (ωStar * ((Real.besselJ ((n : ℝ) - 1) (ωStar * t) -
        Real.besselJ ((n : ℝ) + 1) (ωStar * t)) / 2)) t := by
  have h1 : HasDerivAt (fun s ↦ ωStar * s) ωStar t := by
    simpa using (hasDerivAt_id t).const_mul ωStar
  simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_besselJ_int n (ωStar * t)).comp t h1

private lemma hasDerivAt_integral_besselJ_conv (x : ℝ) :
    HasDerivAt
      (fun s ↦ ∫ u in (0 : ℝ)..s,
        (Real.besselJ 0 (s - u) + Real.besselJ 2 (s - u)) / 2 * Real.besselJ 1 u)
      (∫ u in (0 : ℝ)..x,
        (Real.besselJ 0 (x - u) + Real.besselJ 2 (x - u)) / 2 *
          ((Real.besselJ 0 u - Real.besselJ 2 u) / 2)) x := by
  let K₁ : ℝ → ℝ := fun u ↦ (Real.besselJ 0 u + Real.besselJ 2 u) / 2
  let J₁ : ℝ → ℝ := fun u ↦ Real.besselJ 1 u
  let J₁' : ℝ → ℝ := fun u ↦ (Real.besselJ 0 u - Real.besselJ 2 u) / 2
  have hJ₁ : ∀ u, HasDerivAt J₁ (J₁' u) u := fun u ↦ by
    dsimp [J₁, J₁']
    have hd := Real.hasDerivAt_besselJ_int 1 u
    norm_num at hd
    exact hd
  have hJ₁_cont : Continuous J₁ := by simpa [J₁] using Real.continuous_besselJ_int 1
  have hJ₁'_cont : Continuous J₁' := by
    have h0 : Continuous (fun u ↦ Real.besselJ 0 u) := by
      simpa using Real.continuous_besselJ_int 0
    have h2 : Continuous (fun u ↦ Real.besselJ 2 u) := by
      simpa using Real.continuous_besselJ_int 2
    dsimp [J₁']
    fun_prop
  have hK₁_cont : Continuous K₁ := by
    have h0 : Continuous (fun u ↦ Real.besselJ 0 u) := by
      simpa using Real.continuous_besselJ_int 0
    have h2 : Continuous (fun u ↦ Real.besselJ 2 u) := by
      simpa using Real.continuous_besselJ_int 2
    dsimp [K₁]
    fun_prop
  have hconv : (fun s ↦ ∫ u in (0 : ℝ)..s, K₁ (s - u) * J₁ u) =
      fun s ↦ ∫ u in (0 : ℝ)..s, J₁ (s - u) * K₁ u := by
    ext s
    have h := intervalIntegral.integral_comp_sub_left
      (fun u ↦ K₁ (s - u) * J₁ u) s (a := 0) (b := s)
    simpa [mul_comm] using h.symm
  have hfixed : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..x, J₁ (s - u) * K₁ u)
      (∫ u in (0 : ℝ)..x, J₁' (x - u) * K₁ u) x := by
    have hprod_cont : Continuous (fun p : ℝ × ℝ ↦ J₁' (p.1 - p.2) * K₁ p.2) :=
      (hJ₁'_cont.comp (continuous_fst.sub continuous_snd)).mul (hK₁_cont.comp continuous_snd)
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn
      hprod_cont.continuousOn (s := Icc (x - 1) (x + 1) ×ˢ uIcc 0 x)
    have hp := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s u ↦ J₁ (s - u) * K₁ u) (F' := fun s u ↦ J₁' (s - u) * K₁ u)
      (μ := volume.restrict (uIoc 0 x)) (x₀ := x) (s := Ioo (x - 1) (x + 1))
      (bound := fun _ ↦ max C 0)
      (Ioo_mem_nhds (by linarith) (by linarith))
      (Filter.Eventually.of_forall fun s ↦
        (by fun_prop : Continuous fun u ↦ J₁ (s - u) * K₁ u).aestronglyMeasurable)
      ((by fun_prop : Continuous fun u ↦ J₁ (x - u) * K₁ u).integrableOn_uIoc)
      ((by fun_prop : Continuous fun u ↦ J₁' (x - u) * K₁ u).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_uIoc).mono fun u hu s hs ↦
        (hC (s, u) ⟨Ioo_subset_Icc_self hs, uIoc_subset_uIcc hu⟩).trans (le_max_left C 0))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (Filter.Eventually.of_forall fun u s _ ↦ by
        simpa [Function.comp_def] using
          ((hJ₁ (s - u)).comp s ((hasDerivAt_id s).sub_const u)).mul_const (K₁ u))
    rcases le_total 0 x with hle | hge
    · have hp2 := hp.2; rw [uIoc_of_le hle] at hp2
      simpa only [intervalIntegral.integral_of_le hle] using hp2
    · have hp2 := hp.2.neg
      rw [uIoc_of_ge hge] at hp2
      convert hp2 using 1
      · ext s; simp [intervalIntegral.integral_of_ge hge]
      · simp [intervalIntegral.integral_of_ge hge]
  have htail : HasDerivAt (fun s ↦ ∫ u in x..s, J₁ (s - u) * K₁ u) 0 x := by
    rw [hasDerivAt_iff_tendsto]; refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    set B := 1 + |K₁ x|
    have hB_pos : 0 < B := by positivity
    have hJ₁_zero : J₁ 0 = 0 := by
      simp [J₁, Real.besselJ_eq_re, Complex.besselJ_zero]
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.nhds_basis_ball.mem_iff.mp
      (Metric.tendsto_nhds.mp (hJ₁_cont.continuousAt (x := 0)) (ε / (2 * B)) (by positivity))
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.nhds_basis_ball.mem_iff.mp
      (Metric.tendsto_nhds.mp (hK₁_cont.continuousAt (x := x)) 1 zero_lt_one)
    filter_upwards [Metric.ball_mem_nhds x (lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos))] with s hs
    by_cases hsx : s = x
    · subst hsx; simp [hε]
    · simp only [Metric.mem_ball, lt_min_iff, Real.dist_eq] at hs
      have hbound : ∀ u ∈ uIcc x s, |J₁ (s - u) * K₁ u| ≤ ε / 2 := by
        intro u hu
        have hus : |u - x| ≤ |s - x| := by
          rcases le_total x s with hle | hge
          · rw [uIcc_of_le hle] at hu
            rw [abs_of_nonneg (by linarith [hu.1]), abs_of_nonneg (by linarith)]; linarith [hu.2]
          · rw [uIcc_of_ge hge] at hu
            rw [abs_of_nonpos (by linarith [hu.2]), abs_of_nonpos (by linarith)]; linarith [hu.1]
        have hsu : dist (s - u) 0 < δ₁ := by
          rw [Real.dist_eq, sub_zero]
          calc |s - u| = |(s - x) - (u - x)| := by congr 1; ring
            _ ≤ |s - x| + |u - x| := abs_sub _ _
            _ ≤ |s - x| + |s - x| := by gcongr
            _ < δ₁ := by linarith [hs.1]
        have hux : dist u x < δ₂ := by
          rw [Real.dist_eq]; linarith [hs.2]
        have hJ_le : |J₁ (s - u)| ≤ ε / (2 * B) := by
          have h : dist (J₁ (s - u)) (J₁ 0) < ε / (2 * B) := hδ₁ (Metric.mem_ball.mpr hsu)
          rw [Real.dist_eq, hJ₁_zero, sub_zero] at h
          exact h.le
        have hK_le : |K₁ u| ≤ B := by
          have h : dist (K₁ u) (K₁ x) < 1 := hδ₂ (Metric.mem_ball.mpr hux)
          rw [Real.dist_eq] at h
          linarith [abs_sub_abs_le_abs_sub (K₁ u) (K₁ x)]
        rw [abs_mul]
        calc |J₁ (s - u)| * |K₁ u|
            ≤ (ε / (2 * B)) * B := mul_le_mul hJ_le hK_le (abs_nonneg _) (by positivity)
          _ = ε / 2 := by field_simp [hB_pos.ne']
      have hint_le : |∫ u in x..s, J₁ (s - u) * K₁ u| ≤ (ε / 2) * |s - x| := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2)
          (f := fun u ↦ J₁ (s - u) * K₁ u) (a := x) (b := s) fun u hu ↦ by
            simpa [Real.norm_eq_abs] using hbound u (uIoc_subset_uIcc hu)
        rwa [Real.norm_eq_abs] at h
      simp only [intervalIntegral.integral_same, sub_zero, smul_zero, dist_zero_right,
        Real.norm_eq_abs, abs_mul, abs_inv, abs_abs]
      have hsx_pos : 0 < |s - x| := abs_pos.mpr (sub_ne_zero.mpr hsx)
      calc |s - x|⁻¹ * |∫ u in x..s, J₁ (s - u) * K₁ u|
          ≤ |s - x|⁻¹ * ((ε / 2) * |s - x|) := by gcongr
        _ = ε / 2 := by field_simp [hsx_pos.ne']
        _ < ε := half_lt_self hε
  have hsum : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, J₁ (s - u) * K₁ u)
      (∫ u in (0 : ℝ)..x, J₁' (x - u) * K₁ u) x := by
    have h1 := hfixed.add htail
    rw [add_zero] at h1
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((by fun_prop : Continuous fun u ↦ J₁ (s - u) * K₁ u).intervalIntegrable 0 x)
      ((by fun_prop : Continuous fun u ↦ J₁ (s - u) * K₁ u).intervalIntegrable x s)
    exact hadj.symm
  have hswap_deriv : (∫ u in (0 : ℝ)..x, J₁' (x - u) * K₁ u) =
      ∫ u in (0 : ℝ)..x, K₁ (x - u) * J₁' u := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun u ↦ J₁' (x - u) * K₁ u) x (a := 0) (b := x)
    simpa [mul_comm] using h.symm
  rw [hswap_deriv] at hsum
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ congrFun hconv s)

private lemma integral_besselJ_zero_add_two_mul_sub (x : ℝ) :
    ∫ u in (0 : ℝ)..x,
      (Real.besselJ 0 (x - u) + Real.besselJ 2 (x - u)) / 2 *
        ((Real.besselJ 0 u - Real.besselJ 2 u) / 2) =
      (Real.besselJ 1 x - Real.besselJ 3 x) / 2 := by
  have hd1 := hasDerivAt_integral_besselJ_conv x
  have hd2 : HasDerivAt (fun s ↦ Real.besselJ 2 s)
      ((Real.besselJ 1 x - Real.besselJ 3 x) / 2) x := by
    convert Real.hasDerivAt_besselJ_int 2 x using 1
    norm_num
  have hfun : (fun s ↦ ∫ u in (0 : ℝ)..s,
      (Real.besselJ 0 (s - u) + Real.besselJ 2 (s - u)) / 2 * Real.besselJ 1 u) =
      fun s ↦ Real.besselJ 2 s :=
    funext integral_besselJ_zero_add_two_mul_besselJ_one
  rw [hfun] at hd1
  exact hd1.unique hd2

/-- Relaxation-system verification for the Rubin semi-infinite harmonic chain bath at
$\omega_0 = \omega_* / \sqrt{2}$ (Eqs. 81–83 of `arXiv:2402.12124v1`). -/
theorem rubin_relaxationSystem {ωStar ω₀ : ℝ} (hωStar : 0 < ωStar)
    (hω₀ : ω₀ = ωStar / Real.sqrt 2) :
    RelaxationSystem (rubinKernel ωStar) ω₀
      (rubinS0 ωStar) (rubinG0 ωStar) (rubinR0 ωStar) where
  hG₀_smooth := by
    have hle : (2 : WithTop ℕ∞) ≤ WithTop.some (⊤ : ℕ∞) := by decide
    have hb1 : ContDiff ℝ 2 (Real.besselJ 1) := by
      simpa using (Real.contDiff_besselJ_int 1).of_le hle
    have hfun : rubinG0 ωStar = fun s ↦ 2 / ωStar * Real.besselJ 1 (ωStar * s) :=
      funext (rubinG0_def ωStar)
    rw [hfun]
    exact (hb1.comp (contDiff_const.mul contDiff_id)).const_smul (2 / ωStar)
  hS₀_smooth := by
    have hle : (2 : WithTop ℕ∞) ≤ WithTop.some (⊤ : ℕ∞) := by decide
    have hb0 : ContDiff ℝ 2 (Real.besselJ 0) := by
      simpa using (Real.contDiff_besselJ_int 0).of_le hle
    have hfun : rubinS0 ωStar = fun s ↦ Real.besselJ 0 (ωStar * s) :=
      funext (rubinS0_def ωStar)
    rw [hfun]
    exact hb0.comp (contDiff_const.mul contDiff_id)
  hR₀_smooth := by
    have hle : (1 : WithTop ℕ∞) ≤ WithTop.some (⊤ : ℕ∞) := by decide
    have hb0 : ContDiff ℝ 1 (Real.besselJ 0) := by
      simpa using (Real.contDiff_besselJ_int 0).of_le hle
    have hb2 : ContDiff ℝ 1 (Real.besselJ 2) := by
      simpa using (Real.contDiff_besselJ_int 2).of_le hle
    have hfun : rubinR0 ωStar =
        fun s ↦ Real.besselJ 0 (ωStar * s) - Real.besselJ 2 (ωStar * s) :=
      funext (rubinR0_def ωStar)
    rw [hfun]
    exact (hb0.comp (contDiff_const.mul contDiff_id)).sub
      (hb2.comp (contDiff_const.mul contDiff_id))
  hG₀_zero := by
    simp [rubinG0_def, Real.besselJ_eq_re, Complex.besselJ_zero]
  hG₀_deriv_zero := by
    have hd := (hasDerivAt_rubinBessel 1 ωStar 0).const_mul (2 / ωStar)
    norm_num at hd
    have hω : ωStar ≠ 0 := hωStar.ne'
    change deriv (fun s ↦ 2 / ωStar * Real.besselJ 1 (ωStar * s)) 0 = 1
    rw [hd.deriv]
    field_simp [hω]
  hS₀_zero := by
    simp [rubinS0_def, Real.besselJ_eq_re, Complex.besselJ_zero]
  hS₀_deriv_zero := by
    have hd := hasDerivAt_rubinBessel 0 ωStar 0
    norm_num at hd
    change deriv (fun s ↦ Real.besselJ 0 (ωStar * s)) 0 = 0
    rw [hd.deriv]
  hR₀_zero := by
    simp [rubinR0_def, Real.besselJ_eq_re, Complex.besselJ_zero]
  hR₀_deriv_zero := by
    have hd := (hasDerivAt_rubinBessel 0 ωStar 0).sub (hasDerivAt_rubinBessel 2 ωStar 0)
    norm_num at hd
    change deriv ((fun s ↦ Real.besselJ 0 (ωStar * s)) -
      fun s ↦ Real.besselJ 2 (ωStar * s)) 0 = 0
    rw [hd.deriv]
  hG₀_deriv t := by
    have hd := (hasDerivAt_rubinBessel 1 ωStar t).const_mul (2 / ωStar)
    norm_num at hd
    have hω : ωStar ≠ 0 := hωStar.ne'
    change deriv (fun s ↦ 2 / ωStar * Real.besselJ 1 (ωStar * s)) t = rubinR0 ωStar t
    rw [hd.deriv, rubinR0_def]
    field_simp [hω]
  hS₀_deriv t := by
    have hd := hasDerivAt_rubinBessel 0 ωStar t
    norm_num at hd
    have hneg : Real.besselJ (-1) (ωStar * t) = -Real.besselJ 1 (ωStar * t) := by
      simpa using Real.besselJ_neg_int 1 (ωStar * t)
    have hω : ωStar ≠ 0 := hωStar.ne'
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    change deriv (fun s ↦ Real.besselJ 0 (ωStar * s)) t = -ω₀ ^ 2 * rubinG0 ωStar t
    rw [hd.deriv, hneg, rubinG0_def, hω₀]
    field_simp [hω]
    rw [hsq2]; ring
  hR₀_volterra t := by
    have hd := (hasDerivAt_rubinBessel 0 ωStar t).sub (hasDerivAt_rubinBessel 2 ωStar t)
    norm_num at hd
    have hneg : Real.besselJ (-1) (ωStar * t) = -Real.besselJ 1 (ωStar * t) := by
      simpa using Real.besselJ_neg_int 1 (ωStar * t)
    have hω : ωStar ≠ 0 := hωStar.ne'
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hconv_scale : (∫ τ in (0 : ℝ)..t, rubinKernel ωStar (t - τ) * rubinR0 ωStar τ) =
        (ωStar / 2) * (Real.besselJ 1 (ωStar * t) - Real.besselJ 3 (ωStar * t)) := by
      have hsub := intervalIntegral.integral_comp_mul_left
        (fun u ↦ (Real.besselJ 0 (ωStar * t - u) + Real.besselJ 2 (ωStar * t - u)) / 2 *
          ((Real.besselJ 0 u - Real.besselJ 2 u) / 2)) hω (a := 0) (b := t)
      rw [mul_zero] at hsub
      have hrew : (∫ τ in (0 : ℝ)..t, rubinKernel ωStar (t - τ) * rubinR0 ωStar τ) =
          ωStar ^ 2 * ∫ τ in (0 : ℝ)..t,
            (Real.besselJ 0 (ωStar * t - ωStar * τ) +
              Real.besselJ 2 (ωStar * t - ωStar * τ)) / 2 *
              ((Real.besselJ 0 (ωStar * τ) - Real.besselJ 2 (ωStar * τ)) / 2) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        rw [rubinKernel_def, rubinR0_def]
        have harg : ωStar * (t - τ) = ωStar * t - ωStar * τ := by ring
        rw [harg]
        ring
      rw [hrew, hsub, smul_eq_mul, integral_besselJ_zero_add_two_mul_sub (ωStar * t)]
      field_simp [hω]
    change deriv ((fun s ↦ Real.besselJ 0 (ωStar * s)) -
        fun s ↦ Real.besselJ 2 (ωStar * s)) t +
      (∫ τ in (0 : ℝ)..t, rubinKernel ωStar (t - τ) * rubinR0 ωStar τ) +
      ω₀ ^ 2 * rubinG0 ωStar t = 0
    rw [hd.deriv, hneg, hconv_scale, rubinG0_def, hω₀]
    field_simp [hω]
    linear_combination -2 * ωStar * Real.besselJ 1 (ωStar * t) * hsq2

/-- Explicit closed-form response function $\varphi(t)$ for the Rubin semi-infinite harmonic chain
model at $\omega_0 = \omega_* / \sqrt{2}$ (Eq. 84 of `arXiv:2402.12124v1`). -/
theorem rubinResponse_eq_responseFunction {ω₀ ωStar : ℝ} (hω₀ : 0 < ω₀)
    (hωStar : ωStar = Real.sqrt 2 * ω₀) (α t : ℝ) :
    responseFunction α ω₀ (rubinS0 ωStar) (rubinG0 ωStar) t = rubinResponse α ω₀ t := by
  rw [responseFunction_def, rubinResponse_def, rubinS0_def, rubinG0_def, hωStar]
  have hω₀_ne : ω₀ ≠ 0 := hω₀.ne'
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  field_simp [hω₀_ne, hs2]
  linear_combination
    (2 * α * Real.besselJ 0 (Real.sqrt 2 * ω₀ * t) * Real.besselJ 1 (Real.sqrt 2 * ω₀ * t) *
        Real.sqrt 2 -
      2 * α ^ 2 * Real.besselJ 1 (Real.sqrt 2 * ω₀ * t) ^ 2) * hsq2

/-- Uniform boundedness $|\varphi(t) - 1| \le 2\sqrt{2}|\alpha| + 2\alpha^2$ of the Rubin chain
response function for all $t \in \mathbb{R}$. -/
theorem abs_rubinResponse_sub_one_le (α ω₀ t : ℝ) :
    |rubinResponse α ω₀ t - 1| ≤ 2 * Real.sqrt 2 * |α| + 2 * α ^ 2 := by
  rw [rubinResponse_def]
  set x := Real.sqrt 2 * ω₀ * t
  have hJ0 : |Real.besselJ 0 x| ≤ 1 := by
    simpa using Real.abs_besselJ_int_le_one 0 x
  have hJ1 : |Real.besselJ 1 x| ≤ 1 := by
    simpa using Real.abs_besselJ_int_le_one 1 x
  have hsplit : 1 - 2 * Real.sqrt 2 * α * Real.besselJ 0 x * Real.besselJ 1 x +
      2 * α ^ 2 * Real.besselJ 1 x ^ 2 - 1 =
      -(2 * Real.sqrt 2 * α * Real.besselJ 0 x * Real.besselJ 1 x) +
        2 * α ^ 2 * Real.besselJ 1 x ^ 2 := by ring
  rw [hsplit]
  calc |-(2 * Real.sqrt 2 * α * Real.besselJ 0 x * Real.besselJ 1 x) +
        2 * α ^ 2 * Real.besselJ 1 x ^ 2|
      ≤ |-(2 * Real.sqrt 2 * α * Real.besselJ 0 x * Real.besselJ 1 x)| +
          |2 * α ^ 2 * Real.besselJ 1 x ^ 2| := abs_add_le _ _
    _ = 2 * Real.sqrt 2 * |α| * |Real.besselJ 0 x| * |Real.besselJ 1 x| +
          2 * α ^ 2 * |Real.besselJ 1 x| ^ 2 := by
        rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow,
          abs_of_pos (by positivity : (0 : ℝ) < 2),
          abs_of_pos (Real.sqrt_pos.mpr zero_lt_two),
          abs_of_nonneg (mul_nonneg zero_le_two (sq_nonneg α))]
    _ ≤ 2 * Real.sqrt 2 * |α| * 1 * 1 + 2 * α ^ 2 * 1 ^ 2 := by gcongr
    _ = 2 * Real.sqrt 2 * |α| + 2 * α ^ 2 := by ring

end

end Papers.arxiv_2402_12124
