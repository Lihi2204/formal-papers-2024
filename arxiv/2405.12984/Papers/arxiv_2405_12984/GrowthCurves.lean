module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Rzadkowski, "Approximation of the
   Gompertz function with a multilogistic function", arXiv:2405.12984,
   https://arxiv.org/abs/2405.12984. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Gompertz and Logistic Growth Curves

Formalization of Section 1 of Grzegorz Rządkowski, "Approximation of the Gompertz function with a
multilogistic function" (`arXiv:2405.12984`), covering the Gompertz differential equation and its
explicit solution, the logistic differential equation (for both positive and negative saturation
levels) and its explicit solution, global uniqueness of solutions, monotonicity, asymptotic limits,
and inflection-point characterization via the second derivative.

## Main declarations

* `Papers.arxiv_2405_12984.gompertzFun`,
  `Papers.arxiv_2405_12984.gompertzInflectionTime`,
  `Papers.arxiv_2405_12984.gompertzFun_pos`,
  `Papers.arxiv_2405_12984.gompertzFun_lt_xSat`,
  `Papers.arxiv_2405_12984.gompertzFun_zero_eq`,
  `Papers.arxiv_2405_12984.hasDerivAt_gompertzFun`,
  `Papers.arxiv_2405_12984.gompertzFun_eq_of_hasDerivAt`,
  `Papers.arxiv_2405_12984.strictMono_gompertzFun`,
  `Papers.arxiv_2405_12984.tendsto_gompertzFun_atTop`,
  `Papers.arxiv_2405_12984.tendsto_gompertzFun_atBot`,
  `Papers.arxiv_2405_12984.hasDerivAt_gompertzFun_deriv`,
  `Papers.arxiv_2405_12984.gompertzFun_secondDeriv_eq_zero_iff`,
  `Papers.arxiv_2405_12984.gompertzFun_secondDeriv_pos_of_lt`,
  `Papers.arxiv_2405_12984.gompertzFun_secondDeriv_neg_of_gt`,
  `Papers.arxiv_2405_12984.gompertzFun_inflection_value`.
* `Papers.arxiv_2405_12984.logisticFun`,
  `Papers.arxiv_2405_12984.logisticInflectionTime`,
  `Papers.arxiv_2405_12984.logisticFun_eq_div`,
  `Papers.arxiv_2405_12984.logisticFun_pos_and_lt`,
  `Papers.arxiv_2405_12984.logisticFun_neg_and_gt`,
  `Papers.arxiv_2405_12984.logisticFun_zero_eq`,
  `Papers.arxiv_2405_12984.logisticFun_inflection_eq`,
  `Papers.arxiv_2405_12984.hasDerivAt_logisticFun`,
  `Papers.arxiv_2405_12984.logisticFun_eq_of_hasDerivAt`,
  `Papers.arxiv_2405_12984.hasDerivAt_logisticFun_deriv`,
  `Papers.arxiv_2405_12984.logisticFun_secondDeriv_eq_zero_iff`,
  `Papers.arxiv_2405_12984.strictMono_logisticFun`,
  `Papers.arxiv_2405_12984.strictAnti_logisticFun`,
  `Papers.arxiv_2405_12984.tendsto_logisticFun_atTop`,
  `Papers.arxiv_2405_12984.tendsto_logisticFun_atBot`.

## Source correspondence

From `gomp_logist_arx.tex`, Section 1 (Introduction):
* Eq. (1a): `hasDerivAt_gompertzFun`, `gompertzFun_eq_of_hasDerivAt`.
* Eq. (1b) and inflection-point relation: `gompertzFun`, `gompertzInflectionTime`,
  `gompertzFun_zero_eq`, `hasDerivAt_gompertzFun_deriv`, `gompertzFun_secondDeriv_eq_zero_iff`,
  `gompertzFun_secondDeriv_pos_of_lt`, `gompertzFun_secondDeriv_neg_of_gt`,
  `gompertzFun_inflection_value`.
* Eq. (1c): `hasDerivAt_logisticFun`, `logisticFun_pos_and_lt`, `logisticFun_neg_and_gt`,
  `logisticFun_eq_of_hasDerivAt`.
* Eq. (1d) and inflection-point relation: `logisticFun`, `logisticFun_eq_div`,
  `logisticInflectionTime`, `logisticFun_zero_eq`, `logisticFun_inflection_eq`,
  `hasDerivAt_logisticFun_deriv`, `logisticFun_secondDeriv_eq_zero_iff`.

## Formalization Notes

None.
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2405_12984

/-! ### Gompertz function and ODE -/

/-- The Gompertz function $t \mapsto x_{\mathrm{sat}} \exp(-\exp(-s (t - t_0)))$. -/
@[expose] noncomputable def gompertzFun (xSat s t₀ t : ℝ) : ℝ :=
  xSat * Real.exp (-Real.exp (-s * (t - t₀)))

/-- Function-level unfolding identity for `gompertzFun`. -/
theorem gompertzFun_def (xSat s t₀ : ℝ) :
    gompertzFun xSat s t₀ = fun t ↦ xSat * Real.exp (-Real.exp (-s * (t - t₀))) := rfl

/-- Pointwise evaluation identity for `gompertzFun`. -/
@[simp, grind =]
theorem gompertzFun_apply (xSat s t₀ t : ℝ) :
    gompertzFun xSat s t₀ t = xSat * Real.exp (-Real.exp (-s * (t - t₀))) := rfl

/-- Inflection time $t_0 = \frac{1}{s} \log \log (x_{\mathrm{sat}} / x_0)$ associated with the
initial condition $x(0) = x_0$ of the Gompertz ODE. -/
@[expose] noncomputable def gompertzInflectionTime (xSat x₀ s : ℝ) : ℝ :=
  Real.log (Real.log (xSat / x₀)) / s

/-- Unfolding identity for `gompertzInflectionTime`. -/
theorem gompertzInflectionTime_def (xSat x₀ s : ℝ) :
    gompertzInflectionTime xSat x₀ s = Real.log (Real.log (xSat / x₀)) / s := rfl

/-- For a positive saturation level $x_{\mathrm{sat}} > 0$, the Gompertz function is strictly
positive everywhere. -/
theorem gompertzFun_pos {xSat : ℝ} (hxSat : 0 < xSat) (s t₀ t : ℝ) :
    0 < gompertzFun xSat s t₀ t := by
  rw [gompertzFun_apply]
  exact mul_pos hxSat (Real.exp_pos _)

/-- For a positive saturation level $x_{\mathrm{sat}} > 0$, the Gompertz function stays strictly
below $x_{\mathrm{sat}}$. -/
theorem gompertzFun_lt_xSat {xSat : ℝ} (hxSat : 0 < xSat) (s t₀ t : ℝ) :
    gompertzFun xSat s t₀ t < xSat := by
  rw [gompertzFun_apply]
  have hlt : Real.exp (-Real.exp (-s * (t - t₀))) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos _))
  simpa using mul_lt_mul_of_pos_left hlt hxSat

/-- Initial condition for the Gompertz curve with $t_0 = \mathrm{gompertzInflectionTime}$. -/
theorem gompertzFun_zero_eq {xSat x₀ s : ℝ} (hx₀ : 0 < x₀) (hx₀_lt : x₀ < xSat) (hs : s ≠ 0) :
    gompertzFun xSat s (gompertzInflectionTime xSat x₀ s) 0 = x₀ := by
  rw [gompertzFun_apply, gompertzInflectionTime_def]
  have hratio : 1 < xSat / x₀ := (one_lt_div hx₀).mpr hx₀_lt
  have hlog : 0 < Real.log (xSat / x₀) := Real.log_pos hratio
  have hmul : -s * (0 - Real.log (Real.log (xSat / x₀)) / s) = Real.log (Real.log (xSat / x₀)) := by
    field_simp
    ring
  rw [hmul, Real.exp_log hlog, Real.exp_neg, Real.exp_log (lt_trans zero_lt_one hratio)]
  have hxSat_ne : xSat ≠ 0 := (lt_trans hx₀ hx₀_lt).ne'
  field_simp

/-- Explicit derivative of the Gompertz function for arbitrary real parameters. -/
theorem hasDerivAt_gompertzFun_exp (xSat s t₀ t : ℝ) :
    HasDerivAt (gompertzFun xSat s t₀)
      (s * xSat * Real.exp (-Real.exp (-s * (t - t₀))) * Real.exp (-s * (t - t₀))) t := by
  rw [gompertzFun_def]
  have hlin : HasDerivAt (fun τ ↦ -s * (τ - t₀)) (-s) t := by
    simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (-s)
  have hexp : HasDerivAt (fun τ ↦ xSat * Real.exp (-Real.exp (-s * (τ - t₀))))
      (xSat * (Real.exp (-Real.exp (-s * (t - t₀))) * -(Real.exp (-s * (t - t₀)) * (-s)))) t :=
    hlin.exp.neg.exp.const_mul xSat
  convert hexp using 1
  ring

/-- The Gompertz function satisfies the Gompertz autonomous differential equation. -/
theorem hasDerivAt_gompertzFun {xSat : ℝ} (hxSat : 0 < xSat) (s t₀ t : ℝ) :
    HasDerivAt (gompertzFun xSat s t₀)
      (s * gompertzFun xSat s t₀ t * Real.log (xSat / gompertzFun xSat s t₀ t)) t := by
  convert hasDerivAt_gompertzFun_exp xSat s t₀ t using 1
  rw [gompertzFun_apply]
  have hdiv : xSat / (xSat * Real.exp (-Real.exp (-s * (t - t₀)))) =
      Real.exp (Real.exp (-s * (t - t₀))) := by
    have hxSat_ne : xSat ≠ 0 := hxSat.ne'
    rw [div_mul_eq_div_div, div_self hxSat_ne, one_div, Real.exp_neg, inv_inv]
  rw [hdiv, Real.log_exp]
  ring

/-- Derivative function of `gompertzFun`. -/
theorem deriv_gompertzFun (xSat s t₀ : ℝ) :
    deriv (gompertzFun xSat s t₀) =
      fun t ↦ s * xSat * Real.exp (-Real.exp (-s * (t - t₀))) * Real.exp (-s * (t - t₀)) := by
  ext t
  exact (hasDerivAt_gompertzFun_exp xSat s t₀ t).deriv

/-- Global uniqueness of positive solutions to the Gompertz initial value problem. -/
theorem gompertzFun_eq_of_hasDerivAt {xSat x₀ s : ℝ} {x : ℝ → ℝ}
    (hx₀ : 0 < x₀) (hx₀_lt : x₀ < xSat) (hs : s ≠ 0) (hx_pos : ∀ t, 0 < x t)
    (hx_zero : x 0 = x₀)
    (hx_deriv : ∀ t, HasDerivAt x (s * x t * Real.log (xSat / x t)) t) :
    ∀ t, x t = gompertzFun xSat s (gompertzInflectionTime xSat x₀ s) t := by
  have hxSat_pos : 0 < xSat := lt_trans hx₀ hx₀_lt
  let g : ℝ → ℝ := fun τ ↦ Real.exp (s * τ) * Real.log (xSat / x τ)
  have hg_deriv : ∀ τ, HasDerivAt g 0 τ := by
    intro τ
    have hlog_eq : (fun u ↦ Real.log (xSat / x u)) = fun u ↦ Real.log xSat - Real.log (x u) := by
      ext u
      exact Real.log_div hxSat_pos.ne' (hx_pos u).ne'
    have hlog_deriv : HasDerivAt (fun u ↦ Real.log (xSat / x u))
        (-(s * x τ * Real.log (xSat / x τ) / x τ)) τ := by
      rw [hlog_eq]
      convert (hasDerivAt_const τ (Real.log xSat)).fun_sub
        ((hx_deriv τ).log (hx_pos τ).ne') using 1
      ring
    have hexp_deriv : HasDerivAt (fun u ↦ Real.exp (s * u)) (Real.exp (s * τ) * s) τ := by
      have hlin : HasDerivAt (fun u ↦ s * u) s τ := by
        simpa using (hasDerivAt_id τ).const_mul s
      exact hlin.exp
    convert hexp_deriv.fun_mul hlog_deriv using 1
    have hxτ_ne : x τ ≠ 0 := (hx_pos τ).ne'
    field_simp
    ring
  have hg_diff : Differentiable ℝ g := fun τ ↦ (hg_deriv τ).differentiableAt
  have hg_zero : ∀ τ, deriv g τ = 0 := fun τ ↦ (hg_deriv τ).deriv
  intro t
  have hconst : g t = g 0 := is_const_of_deriv_eq_zero hg_diff hg_zero t 0
  have hg0 : g 0 = Real.log (xSat / x₀) := by simp [g, hx_zero]
  rw [hg0] at hconst
  have hlog_eq : Real.log (xSat / x t) = Real.exp (-s * t) * Real.log (xSat / x₀) := by
    have h := congrArg (fun r ↦ Real.exp (-s * t) * r) hconst
    dsimp only [g] at h
    rw [← mul_assoc, ← Real.exp_add] at h
    simpa [add_neg_cancel] using h
  have hratio₀ : 1 < xSat / x₀ := (one_lt_div hx₀).mpr hx₀_lt
  have hlog₀_pos : 0 < Real.log (xSat / x₀) := Real.log_pos hratio₀
  have hlog₀_eq : Real.log (xSat / x₀) =
      Real.exp (s * gompertzInflectionTime xSat x₀ s) := by
    rw [gompertzInflectionTime_def]
    have hmul : s * (Real.log (Real.log (xSat / x₀)) / s) = Real.log (Real.log (xSat / x₀)) := by
      field_simp
    rw [hmul, Real.exp_log hlog₀_pos]
  rw [hlog₀_eq, ← Real.exp_add] at hlog_eq
  have hexp_eq :
      xSat / x t = Real.exp (Real.exp (-s * (t - gompertzInflectionTime xSat x₀ s))) := by
    calc
      xSat / x t = Real.exp (Real.log (xSat / x t)) :=
        (Real.exp_log (div_pos hxSat_pos (hx_pos t))).symm
      _ = Real.exp (Real.exp (-s * t + s * gompertzInflectionTime xSat x₀ s)) := by
        rw [hlog_eq]
      _ = Real.exp (Real.exp (-s * (t - gompertzInflectionTime xSat x₀ s))) := by
        congr 2
        ring
  rw [gompertzFun_apply, Real.exp_neg]
  have hx_ne : x t ≠ 0 := (hx_pos t).ne'
  have hexp_ne : Real.exp (Real.exp (-s * (t - gompertzInflectionTime xSat x₀ s))) ≠ 0 :=
    Real.exp_ne_zero _
  calc
    x t = xSat / (xSat / x t) := by field_simp
    _ = xSat / Real.exp (Real.exp (-s * (t - gompertzInflectionTime xSat x₀ s))) := by rw [hexp_eq]
    _ = xSat * (Real.exp (Real.exp (-s * (t - gompertzInflectionTime xSat x₀ s))))⁻¹ := by
      rw [div_eq_mul_inv]

/-- For positive parameters $x_{\mathrm{sat}} > 0$ and $s > 0$, the Gompertz function is strictly
increasing. -/
theorem strictMono_gompertzFun {xSat s : ℝ} (hxSat : 0 < xSat) (hs : 0 < s) (t₀ : ℝ) :
    StrictMono (gompertzFun xSat s t₀) := by
  intro t₁ t₂ ht
  simp only [gompertzFun_apply]
  refine mul_lt_mul_of_pos_left ?_ hxSat
  refine Real.exp_lt_exp.mpr (neg_lt_neg (Real.exp_lt_exp.mpr ?_))
  nlinarith

/-- As $t \to +\infty$ with growth rate $s > 0$, `gompertzFun` tends to $x_{\mathrm{sat}}$. -/
theorem tendsto_gompertzFun_atTop (xSat : ℝ) {s : ℝ} (hs : 0 < s) (t₀ : ℝ) :
    Tendsto (gompertzFun xSat s t₀) atTop (𝓝 xSat) := by
  rw [gompertzFun_def]
  have hsub : Tendsto (fun t ↦ t - t₀) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-t₀) tendsto_id
  have hlin : Tendsto (fun t ↦ -s * (t - t₀)) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hs)).mpr hsub
  have hexp1 : Tendsto (fun t ↦ -Real.exp (-s * (t - t₀))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hlin).neg
  have hexp2 : Tendsto (fun t ↦ xSat * Real.exp (-Real.exp (-s * (t - t₀)))) atTop
      (𝓝 (xSat * Real.exp 0)) :=
    (Real.continuous_exp.continuousAt.tendsto.comp hexp1).const_mul xSat
  simpa using hexp2

/-- As $t \to -\infty$ with growth rate $s > 0$, `gompertzFun` tends to $0$. -/
theorem tendsto_gompertzFun_atBot (xSat : ℝ) {s : ℝ} (hs : 0 < s) (t₀ : ℝ) :
    Tendsto (gompertzFun xSat s t₀) atBot (𝓝 0) := by
  rw [gompertzFun_def]
  have hsub : Tendsto (fun t ↦ t - t₀) atBot atBot := by
    simpa [sub_eq_add_neg] using tendsto_atBot_add_const_right atBot (-t₀) tendsto_id
  have hlin : Tendsto (fun t ↦ -s * (t - t₀)) atBot atTop :=
    (tendsto_const_mul_atTop_of_neg (neg_lt_zero.mpr hs)).mpr hsub
  have hexp1 : Tendsto (fun t ↦ -Real.exp (-s * (t - t₀))) atBot atBot :=
    tendsto_neg_atBot_iff.mpr (Real.tendsto_exp_atTop.comp hlin)
  have hexp2 : Tendsto (fun t ↦ xSat * Real.exp (-Real.exp (-s * (t - t₀)))) atBot (𝓝 (xSat * 0)) :=
    (Real.tendsto_exp_atBot.comp hexp1).const_mul xSat
  simpa using hexp2

/-- Explicit formula for the second derivative of the Gompertz function. -/
theorem hasDerivAt_gompertzFun_deriv (xSat s t₀ t : ℝ) :
    HasDerivAt (deriv (gompertzFun xSat s t₀))
      (s ^ 2 * xSat * Real.exp (-Real.exp (-s * (t - t₀))) * Real.exp (-s * (t - t₀)) *
        (Real.exp (-s * (t - t₀)) - 1)) t := by
  rw [deriv_gompertzFun]
  have hlin : HasDerivAt (fun τ ↦ -s * (τ - t₀)) (-s) t := by
    simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (-s)
  have hE : HasDerivAt (fun τ ↦ Real.exp (-s * (τ - t₀)))
      (Real.exp (-s * (t - t₀)) * (-s)) t := hlin.exp
  have hEE : HasDerivAt (fun τ ↦ Real.exp (-Real.exp (-s * (τ - t₀))))
      (Real.exp (-Real.exp (-s * (t - t₀))) * -(Real.exp (-s * (t - t₀)) * (-s))) t :=
    hlin.exp.neg.exp
  convert ((hEE.const_mul (s * xSat)).fun_mul hE) using 1
  ring

/-- Pointwise identity for the second derivative of `gompertzFun`. -/
theorem gompertzFun_secondDeriv_eq (xSat s t₀ t : ℝ) :
    deriv (deriv (gompertzFun xSat s t₀)) t =
      s ^ 2 * xSat * Real.exp (-Real.exp (-s * (t - t₀))) * Real.exp (-s * (t - t₀)) *
        (Real.exp (-s * (t - t₀)) - 1) :=
  (hasDerivAt_gompertzFun_deriv xSat s t₀ t).deriv

/-- When $x_{\mathrm{sat}} > 0$ and $s \neq 0$, the second derivative of `gompertzFun` vanishes
if and only if $t = t_0$. -/
theorem gompertzFun_secondDeriv_eq_zero_iff {xSat s : ℝ} (hxSat : 0 < xSat) (hs : s ≠ 0)
    (t₀ t : ℝ) :
    deriv (deriv (gompertzFun xSat s t₀)) t = 0 ↔ t = t₀ := by
  rw [gompertzFun_secondDeriv_eq]
  have hpos : 0 < s ^ 2 * xSat * Real.exp (-Real.exp (-s * (t - t₀))) *
      Real.exp (-s * (t - t₀)) := by
    positivity
  rw [mul_eq_zero, or_iff_right hpos.ne', sub_eq_zero, Real.exp_eq_one_iff, neg_mul, neg_eq_zero,
    mul_eq_zero, or_iff_right hs, sub_eq_zero]

/-- For $x_{\mathrm{sat}} > 0$ and $s > 0$, the Gompertz function is strictly convex
($x''(t) > 0$) for $t < t_0$. -/
theorem gompertzFun_secondDeriv_pos_of_lt {xSat s t₀ t : ℝ} (hxSat : 0 < xSat) (hs : 0 < s)
    (ht : t < t₀) :
    0 < deriv (deriv (gompertzFun xSat s t₀)) t := by
  rw [gompertzFun_secondDeriv_eq]
  have hlead : 0 < s ^ 2 * xSat * Real.exp (-Real.exp (-s * (t - t₀))) *
      Real.exp (-s * (t - t₀)) := by
    positivity
  have hdiff : 0 < Real.exp (-s * (t - t₀)) - 1 := by
    rw [sub_pos, Real.one_lt_exp_iff]
    nlinarith
  exact mul_pos hlead hdiff

/-- For $x_{\mathrm{sat}} > 0$ and $s > 0$, the Gompertz function is strictly concave
($x''(t) < 0$) for $t > t_0$. -/
theorem gompertzFun_secondDeriv_neg_of_gt {xSat s t₀ t : ℝ} (hxSat : 0 < xSat) (hs : 0 < s)
    (ht : t₀ < t) :
    deriv (deriv (gompertzFun xSat s t₀)) t < 0 := by
  rw [gompertzFun_secondDeriv_eq]
  have hlead : 0 < s ^ 2 * xSat * Real.exp (-Real.exp (-s * (t - t₀))) *
      Real.exp (-s * (t - t₀)) := by
    positivity
  have hdiff : Real.exp (-s * (t - t₀)) - 1 < 0 := by
    rw [sub_neg, Real.exp_lt_one_iff]
    nlinarith
  exact mul_neg_of_pos_of_neg hlead hdiff

/-- Value of the Gompertz function at its inflection point $t_0$. -/
theorem gompertzFun_inflection_value (xSat s t₀ : ℝ) :
    gompertzFun xSat s t₀ t₀ = xSat * Real.exp (-1) := by
  simp [gompertzFun_apply]

/-! ### Logistic function and ODE -/

/-- The logistic function $t \mapsto x_{\mathrm{sat}} \sigma(s (t - t_0))$, where $\sigma$ is the
standard sigmoid function and $x_{\mathrm{sat}}$ may be positive or negative. -/
@[expose] noncomputable def logisticFun (xSat s t₀ t : ℝ) : ℝ :=
  xSat * Real.sigmoid (s * (t - t₀))

/-- Function-level unfolding identity for `logisticFun`. -/
theorem logisticFun_def (xSat s t₀ : ℝ) :
    logisticFun xSat s t₀ = fun t ↦ xSat * Real.sigmoid (s * (t - t₀)) := rfl

/-- Pointwise evaluation identity for `logisticFun`. -/
@[simp, grind =]
theorem logisticFun_apply (xSat s t₀ t : ℝ) :
    logisticFun xSat s t₀ t = xSat * Real.sigmoid (s * (t - t₀)) := rfl

/-- Rational-exponential expression for the logistic function. -/
theorem logisticFun_eq_div (xSat s t₀ t : ℝ) :
    logisticFun xSat s t₀ t = xSat / (1 + Real.exp (-s * (t - t₀))) := by
  rw [logisticFun_apply, Real.sigmoid_def, div_eq_mul_inv, neg_mul]

/-- Inflection time $t_0 = \frac{1}{s} \log \bigl((x_{\mathrm{sat}} - x_0) / x_0\bigr)$ associated
with the initial condition $x(0) = x_0$ of the logistic ODE. -/
@[expose] noncomputable def logisticInflectionTime (xSat x₀ s : ℝ) : ℝ :=
  Real.log ((xSat - x₀) / x₀) / s

/-- Unfolding identity for `logisticInflectionTime`. -/
theorem logisticInflectionTime_def (xSat x₀ s : ℝ) :
    logisticInflectionTime xSat x₀ s = Real.log ((xSat - x₀) / x₀) / s := rfl

/-- For a positive saturation level $x_{\mathrm{sat}} > 0$, the logistic function lies strictly
between $0$ and $x_{\mathrm{sat}}$. -/
theorem logisticFun_pos_and_lt {xSat : ℝ} (hxSat : 0 < xSat) (s t₀ t : ℝ) :
    0 < logisticFun xSat s t₀ t ∧ logisticFun xSat s t₀ t < xSat := by
  rw [logisticFun_apply]
  exact ⟨mul_pos hxSat (Real.sigmoid_pos _),
    by simpa using mul_lt_mul_of_pos_left (Real.sigmoid_lt_one _) hxSat⟩

/-- For a negative saturation level $x_{\mathrm{sat}} < 0$, the logistic function lies strictly
between $x_{\mathrm{sat}}$ and $0$. -/
theorem logisticFun_neg_and_gt {xSat : ℝ} (hxSat : xSat < 0) (s t₀ t : ℝ) :
    xSat < logisticFun xSat s t₀ t ∧ logisticFun xSat s t₀ t < 0 := by
  rw [logisticFun_apply]
  exact ⟨by simpa using mul_lt_mul_of_neg_left (Real.sigmoid_lt_one _) hxSat,
    mul_neg_of_neg_of_pos hxSat (Real.sigmoid_pos _)⟩

/-- Initial condition for the logistic curve with $t_0 = \mathrm{logisticInflectionTime}$. -/
theorem logisticFun_zero_eq {xSat x₀ s : ℝ} (hs : s ≠ 0) (hx₀ : x₀ ≠ 0)
    (hfrac : 0 < (xSat - x₀) / x₀) :
    logisticFun xSat s (logisticInflectionTime xSat x₀ s) 0 = x₀ := by
  rw [logisticFun_eq_div, logisticInflectionTime_def]
  have hmul : -s * (0 - Real.log ((xSat - x₀) / x₀) / s) = Real.log ((xSat - x₀) / x₀) := by
    field_simp
    ring
  rw [hmul, Real.exp_log hfrac]
  have hdenom : 1 + (xSat - x₀) / x₀ = xSat / x₀ := by
    field_simp
    ring
  rw [hdenom]
  have hxSat_ne : xSat ≠ 0 := by
    intro h
    subst h
    have : (0 - x₀) / x₀ = -1 := by simp [hx₀]
    linarith
  field_simp

/-- Value of the logistic function at its inflection point $t_0$. -/
theorem logisticFun_inflection_eq (xSat s t₀ : ℝ) :
    logisticFun xSat s t₀ t₀ = xSat / 2 := by
  simp [logisticFun_apply, div_eq_mul_inv]

/-- Explicit derivative of the logistic function in sigmoid form for arbitrary parameters. -/
theorem hasDerivAt_logisticFun_sigmoid (xSat s t₀ t : ℝ) :
    HasDerivAt (logisticFun xSat s t₀)
      (xSat * s * Real.sigmoid (s * (t - t₀)) * (1 - Real.sigmoid (s * (t - t₀)))) t := by
  rw [logisticFun_def]
  have hlin : HasDerivAt (fun τ ↦ s * (τ - t₀)) s t := by
    simpa using ((hasDerivAt_id t).sub_const t₀).const_mul s
  have hsig : HasDerivAt (Real.sigmoid ∘ fun τ ↦ s * (τ - t₀))
      (Real.sigmoid (s * (t - t₀)) * (1 - Real.sigmoid (s * (t - t₀))) * s) t :=
    (Real.hasDerivAt_sigmoid (s * (t - t₀))).comp t hlin
  change HasDerivAt (fun τ ↦ xSat * (Real.sigmoid ∘ fun u ↦ s * (u - t₀)) τ) _ t
  convert hsig.const_mul xSat using 1
  ring

/-- Derivative function of `logisticFun`. -/
theorem deriv_logisticFun (xSat s t₀ : ℝ) :
    deriv (logisticFun xSat s t₀) =
      fun t ↦ xSat * s * Real.sigmoid (s * (t - t₀)) * (1 - Real.sigmoid (s * (t - t₀))) := by
  ext t
  exact (hasDerivAt_logisticFun_sigmoid xSat s t₀ t).deriv

/-- For any nonzero saturation level $x_{\mathrm{sat}} \neq 0$, the logistic function satisfies the
logistic differential equation. -/
theorem hasDerivAt_logisticFun {xSat : ℝ} (hxSat : xSat ≠ 0) (s t₀ t : ℝ) :
    HasDerivAt (logisticFun xSat s t₀)
      ((s / xSat) * logisticFun xSat s t₀ t * (xSat - logisticFun xSat s t₀ t)) t := by
  convert hasDerivAt_logisticFun_sigmoid xSat s t₀ t using 1
  rw [logisticFun_apply]
  field_simp

/-- Global uniqueness of logistic solutions strictly between $0$ and $x_{\mathrm{sat}}$ for any
nonzero saturation level $x_{\mathrm{sat}} \neq 0$. -/
theorem logisticFun_eq_of_hasDerivAt {xSat x₀ s : ℝ} {x : ℝ → ℝ}
    (hxSat : xSat ≠ 0) (hs : s ≠ 0) (hx₀ : x₀ ≠ 0) (hfrac₀ : 0 < (xSat - x₀) / x₀)
    (hxt : ∀ t, 0 < (xSat - x t) / x t ∧ x t ≠ 0) (hx_zero : x 0 = x₀)
    (hx_deriv : ∀ t, HasDerivAt x ((s / xSat) * x t * (xSat - x t)) t) :
    ∀ t, x t = logisticFun xSat s (logisticInflectionTime xSat x₀ s) t := by
  let t₀ := logisticInflectionTime xSat x₀ s
  let y : ℝ → ℝ := logisticFun xSat s t₀
  have hy_ne : ∀ τ, y τ ≠ 0 := fun τ ↦ by
    dsimp only [y]
    rw [logisticFun_apply]
    exact mul_ne_zero hxSat (Real.sigmoid_pos _).ne'
  have hy_zero : y 0 = x₀ := logisticFun_zero_eq hs hx₀ hfrac₀
  have hy_deriv : ∀ τ, HasDerivAt y ((s / xSat) * y τ * (xSat - y τ)) τ :=
    fun τ ↦ hasDerivAt_logisticFun hxSat s t₀ τ
  have hconst_inv : ∀ (z : ℝ → ℝ), (∀ τ, z τ ≠ 0) →
      (∀ τ, HasDerivAt z ((s / xSat) * z τ * (xSat - z τ)) τ) →
      ∀ t, Real.exp (s * t) * ((xSat - z t) / z t) = (xSat - z 0) / z 0 := by
    intro z hz_ne hz_deriv t
    let g : ℝ → ℝ := fun τ ↦ Real.exp (s * τ) * ((xSat - z τ) / z τ)
    have hg_deriv : ∀ τ, HasDerivAt g 0 τ := by
      intro τ
      have hq_deriv : HasDerivAt (fun u ↦ (xSat - z u) / z u)
          ((-((s / xSat) * z τ * (xSat - z τ)) * z τ -
            (xSat - z τ) * ((s / xSat) * z τ * (xSat - z τ))) / (z τ) ^ 2) τ := by
        convert ((hasDerivAt_const τ xSat).fun_sub (hz_deriv τ)).fun_div
          (hz_deriv τ) (hz_ne τ) using 1
        ring
      have hexp_deriv : HasDerivAt (fun u ↦ Real.exp (s * u)) (Real.exp (s * τ) * s) τ := by
        have hlin : HasDerivAt (fun u ↦ s * u) s τ := by
          simpa using (hasDerivAt_id τ).const_mul s
        exact hlin.exp
      convert hexp_deriv.fun_mul hq_deriv using 1
      have hzτ_ne : z τ ≠ 0 := hz_ne τ
      field_simp
      ring
    have hg_diff : Differentiable ℝ g := fun τ ↦ (hg_deriv τ).differentiableAt
    have hg_zero : ∀ τ, deriv g τ = 0 := fun τ ↦ (hg_deriv τ).deriv
    simpa [g] using is_const_of_deriv_eq_zero hg_diff hg_zero t 0
  intro t
  have hx_inv := hconst_inv x (fun τ ↦ (hxt τ).2) hx_deriv t
  have hy_inv := hconst_inv y hy_ne hy_deriv t
  have h0_eq : (xSat - x 0) / x 0 = (xSat - y 0) / y 0 := by
    rw [hx_zero, hy_zero]
  have hscaled : Real.exp (s * t) * ((xSat - x t) / x t) =
      Real.exp (s * t) * ((xSat - y t) / y t) := by
    rw [hx_inv, hy_inv, h0_eq]
  have hratio_eq : (xSat - x t) / x t = (xSat - y t) / y t :=
    mul_left_cancel₀ (Real.exp_ne_zero (s * t)) hscaled
  have hx_ne : x t ≠ 0 := (hxt t).2
  have hyt_ne : y t ≠ 0 := hy_ne t
  have hdiv_eq : xSat / x t = xSat / y t := by
    calc
      xSat / x t = 1 + (xSat - x t) / x t := by field_simp; ring
      _ = 1 + (xSat - y t) / y t := by rw [hratio_eq]
      _ = xSat / y t := by field_simp; ring
  calc
    x t = xSat / (xSat / x t) := by field_simp
    _ = xSat / (xSat / y t) := by rw [hdiv_eq]
    _ = y t := by field_simp

/-- Explicit formula for the second derivative of the logistic function. -/
theorem hasDerivAt_logisticFun_deriv (xSat s t₀ t : ℝ) :
    HasDerivAt (deriv (logisticFun xSat s t₀))
      (xSat * s ^ 2 * Real.sigmoid (s * (t - t₀)) * (1 - Real.sigmoid (s * (t - t₀))) *
        (1 - 2 * Real.sigmoid (s * (t - t₀)))) t := by
  rw [deriv_logisticFun]
  have hlin : HasDerivAt (fun τ ↦ s * (τ - t₀)) s t := by
    simpa using ((hasDerivAt_id t).sub_const t₀).const_mul s
  have hp : HasDerivAt (Real.sigmoid ∘ fun τ ↦ s * (τ - t₀))
      (Real.sigmoid (s * (t - t₀)) * (1 - Real.sigmoid (s * (t - t₀))) * s) t :=
    (Real.hasDerivAt_sigmoid (s * (t - t₀))).comp t hlin
  change HasDerivAt (fun τ ↦ Real.sigmoid (s * (τ - t₀)))
    (Real.sigmoid (s * (t - t₀)) * (1 - Real.sigmoid (s * (t - t₀))) * s) t at hp
  have h1mp : HasDerivAt (fun τ ↦ 1 - Real.sigmoid (s * (τ - t₀)))
      (-(Real.sigmoid (s * (t - t₀)) * (1 - Real.sigmoid (s * (t - t₀))) * s)) t := by
    convert (hasDerivAt_const t 1).fun_sub hp using 1
    ring
  have hprod : HasDerivAt
      (fun τ ↦ xSat * s * Real.sigmoid (s * (τ - t₀)) * (1 - Real.sigmoid (s * (τ - t₀))))
      (xSat * s * (Real.sigmoid (s * (t - t₀)) * (1 - Real.sigmoid (s * (t - t₀))) * s) *
          (1 - Real.sigmoid (s * (t - t₀))) +
        xSat * s * Real.sigmoid (s * (t - t₀)) *
          (-(Real.sigmoid (s * (t - t₀)) * (1 - Real.sigmoid (s * (t - t₀))) * s))) t :=
    (hp.const_mul (xSat * s)).fun_mul h1mp
  convert hprod using 1
  ring

/-- Pointwise identity for the second derivative of `logisticFun`. -/
theorem logisticFun_secondDeriv_eq (xSat s t₀ t : ℝ) :
    deriv (deriv (logisticFun xSat s t₀)) t =
      xSat * s ^ 2 * Real.sigmoid (s * (t - t₀)) * (1 - Real.sigmoid (s * (t - t₀))) *
        (1 - 2 * Real.sigmoid (s * (t - t₀))) :=
  (hasDerivAt_logisticFun_deriv xSat s t₀ t).deriv

/-- For any $x_{\mathrm{sat}} \neq 0$ and $s \neq 0$, the second derivative of `logisticFun`
vanishes if and only if $t = t_0$. -/
theorem logisticFun_secondDeriv_eq_zero_iff {xSat s : ℝ} (hxSat : xSat ≠ 0) (hs : s ≠ 0)
    (t₀ t : ℝ) :
    deriv (deriv (logisticFun xSat s t₀)) t = 0 ↔ t = t₀ := by
  rw [logisticFun_secondDeriv_eq]
  have hsig_pos : 0 < Real.sigmoid (s * (t - t₀)) := Real.sigmoid_pos _
  have h1m_pos : 0 < 1 - Real.sigmoid (s * (t - t₀)) := sub_pos.mpr (Real.sigmoid_lt_one _)
  have hlead_ne : xSat * s ^ 2 * Real.sigmoid (s * (t - t₀)) *
      (1 - Real.sigmoid (s * (t - t₀))) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hxSat (pow_ne_zero 2 hs)) hsig_pos.ne') h1m_pos.ne'
  rw [mul_eq_zero, or_iff_right hlead_ne, sub_eq_zero]
  constructor
  · intro h
    have hsig : Real.sigmoid (s * (t - t₀)) = Real.sigmoid 0 := by
      rw [Real.sigmoid_zero]
      linarith
    have hmul := Real.sigmoid_inj.mp hsig
    rw [mul_eq_zero, or_iff_right hs, sub_eq_zero] at hmul
    exact hmul
  · intro ht
    subst ht
    simp

/-- For $x_{\mathrm{sat}} > 0$ and $s > 0$, `logisticFun` is strictly increasing. -/
theorem strictMono_logisticFun {xSat s : ℝ} (hxSat : 0 < xSat) (hs : 0 < s) (t₀ : ℝ) :
    StrictMono (logisticFun xSat s t₀) := by
  intro t₁ t₂ ht
  simp only [logisticFun_apply]
  refine mul_lt_mul_of_pos_left (Real.sigmoid_strictMono ?_) hxSat
  nlinarith

/-- For $x_{\mathrm{sat}} < 0$ and $s > 0$, `logisticFun` is strictly decreasing. -/
theorem strictAnti_logisticFun {xSat s : ℝ} (hxSat : xSat < 0) (hs : 0 < s) (t₀ : ℝ) :
    StrictAnti (logisticFun xSat s t₀) := by
  intro t₁ t₂ ht
  simp only [logisticFun_apply]
  refine mul_lt_mul_of_neg_left (Real.sigmoid_strictMono ?_) hxSat
  nlinarith

/-- As $t \to +\infty$ with steepness $s > 0$, `logisticFun` tends to $x_{\mathrm{sat}}$. -/
theorem tendsto_logisticFun_atTop (xSat : ℝ) {s : ℝ} (hs : 0 < s) (t₀ : ℝ) :
    Tendsto (logisticFun xSat s t₀) atTop (𝓝 xSat) := by
  rw [logisticFun_def]
  have hsub : Tendsto (fun t ↦ t - t₀) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-t₀) tendsto_id
  have hlin : Tendsto (fun t ↦ s * (t - t₀)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hs).mpr hsub
  simpa using (Real.tendsto_sigmoid_atTop.comp hlin).const_mul xSat

/-- As $t \to -\infty$ with steepness $s > 0$, `logisticFun` tends to $0$. -/
theorem tendsto_logisticFun_atBot (xSat : ℝ) {s : ℝ} (hs : 0 < s) (t₀ : ℝ) :
    Tendsto (logisticFun xSat s t₀) atBot (𝓝 0) := by
  rw [logisticFun_def]
  have hsub : Tendsto (fun t ↦ t - t₀) atBot atBot := by
    simpa [sub_eq_add_neg] using tendsto_atBot_add_const_right atBot (-t₀) tendsto_id
  have hlin : Tendsto (fun t ↦ s * (t - t₀)) atBot atBot :=
    (tendsto_const_mul_atBot_of_pos hs).mpr hsub
  simpa using (Real.tendsto_sigmoid_atBot.comp hlin).const_mul xSat

end Papers.arxiv_2405_12984
