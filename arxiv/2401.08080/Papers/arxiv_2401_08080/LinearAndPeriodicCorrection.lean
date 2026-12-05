module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Costa, "Approximations of the
   integral of a class of sinusoidal composite functions", arXiv:2401.08080 (v1),
   https://arxiv.org/abs/2401.08080v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.BesselZero
public import Papers.arxiv_2401_08080.CompositeRule

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Linear Slope Correction, Periodic Amplitude Scaling, and First Complete Approximation

This module formalizes the Bessel-function linear slope correction $L(x) = J_0(1) x$, the exact
$\pi$-periodicity and minimal positive period of $C(x) - J_0(1) x$, tight alternating-series
rational enclosures for $\sin(1)$, $\cos(1)$, and $J_0(1)$, the derivative discrepancy analysis
between $\cos(\cos(x))$ and $\tilde{P}'(x) + L'(x)$, the amplitude scaling constants $k_a$, $k_b$,
and $k = (k_a + k_b) / 2$, and the first complete approximation $C_1(x) = P(x) + L(x)$.

## Main declarations

* **Zero-order Bessel cosine integral and linear slope correction**:
  `integral_cos_mul_cos_zero_pi`, `integral_cos_cos_zero_pi`, `exactIntegral_pi`,
  `linear_slope_eq_besselJ_zero_iff`, `periodicPart_add_mul_sub_eq_pi_mul_besselJ_iff`,
  `linearPart`, `linearPart_def`, `linearPart_zero`, `linearPart_neg`, `contDiff_linearPart`,
  `hasDerivAt_linearPart`, `deriv_linearPart`,
  `approxLinearCorrected`, `approxLinearCorrected_def`, `approxLinearCorrected_eq_formula`,
  `approxLinearCorrected_zero`, `approxLinearCorrected_neg`, `contDiff_approxLinearCorrected`,
  `intervalIntegral_cos_cos_add_pi_sub_besselJ`, `periodic_exactIntegral_sub_linearPart`,
  `integral_cos_cos_zero_pi_div_two`, `exactIntegral_sub_linearPart_int_mul_pi_div_two`,
  `exactIntegral_int_mul_pi_div_two`, `isLeast_pos_period_exactIntegral_sub_linearPart`,
  `sInf_pos_period_exactIntegral_sub_linearPart_eq_pi`,
  `sInf_pos_period_exactIntegral_sub_linearPart`.
* **Alternating-series rational enclosures for $\sin(1)$, $\cos(1)$, and $J_0(1)$**:
  `sin_one_gt`, `sin_one_lt`, `cos_one_gt`, `cos_one_lt`,
  `besselJ_zero_one_gt`, `besselJ_zero_one_lt`.
* **Periodic function correction, derivative discrepancy extremals, and $C_1(x)$**:
  `deriv_mul_periodicPart_add_linearPart`, `derivDiscrepancy`, `derivDiscrepancy_def`,
  `derivDiscrepancy_eq`, `contDiff_derivDiscrepancy`, `continuous_derivDiscrepancy`,
  `derivDiscrepancy_neg`, `periodic_derivDiscrepancy_pi`,
  `derivDiscrepancy_zero`, `derivDiscrepancy_int_mul_pi`,
  `derivDiscrepancy_pi_div_two`, `derivDiscrepancy_int_mul_pi_add_pi_div_two`,
  `derivDiscrepancy_zero_neg`, `derivDiscrepancy_pi_div_two_pos`,
  `abs_derivDiscrepancy_zero_lt_pi_div_two`, `abs_derivDiscrepancy_da_lt_db`,
  `abs_derivDiscrepancy_da_ne_db`, `strictMonoOn_derivDiscrepancy_Icc`,
  `derivDiscrepancy_ge_zero`, `derivDiscrepancy_le_pi_div_two`,
  `abs_derivDiscrepancy_le_pi_div_two`, `isLocalMax_abs_derivDiscrepancy_iff`,
  `isMaxOn_abs_derivDiscrepancy_univ_iff`, `mem_D_of_isMaxOn_abs_derivDiscrepancy`,
  `tendsto_cos_mul_sin_cos_sub_sin_one_div_sin_sq`,
  `scaleKa`, `scaleKa_def`, `scaleKb`, `scaleKb_def`, `scaleK`, `scaleK_def`, `scaleK_eq_formula`,
  `periodicCorrected`, `periodicCorrected_def`, `periodicCorrected_zero`,
  `periodicCorrected_neg`, `periodic_periodicCorrected_pi`, `contDiff_periodicCorrected`,
  `approxFirst`, `approxFirst_def`, `approxFirst_eq_scaleK_mul_periodicPart_add_linearPart`,
  `approxFirst_eq_formula`, `approxFirst_zero`, `approxFirst_neg`, `contDiff_approxFirst`,
  `hasDerivAt_approxFirst`, `deriv_approxFirst`,
  `scaleKa_limit_eq_iff`, `deriv_scale_periodicPart_add_linearPart_eq_at_int_mul_pi`,
  `scaleKb_pi_div_two_eq_iff`,
  `deriv_scale_periodicPart_add_linearPart_eq_at_int_mul_pi_add_half`,
  `scaleKa_gt`, `scaleKa_lt`, `scaleKb_gt`, `scaleKb_lt`, `scaleKb_lt_scaleKa`,
  `scaleKa_sub_scaleKb_gt`, `scaleKa_sub_scaleKb_lt`,
  `scaleK_gt`, `scaleK_lt`, `scaleKb_lt_scaleK`, `scaleK_lt_scaleKa`.

## Source correspondence

* Alberto Costa, *"Approximations of the integral of a class of sinusoidal composite functions"*,
  `arXiv:2401.08080v1`, Sections 2.1–2.2 (`\label{sec:l}`, lines 238–350) and
  Section 2.3 (`\label{sec:erran}`, line 379):
  * Zero-order Bessel integral and slope equation (`\label{sec:l}`, lines 241–259):
    `integral_cos_mul_cos_zero_pi`, `integral_cos_cos_zero_pi`, `exactIntegral_pi`,
    `linear_slope_eq_besselJ_zero_iff`, `periodicPart_add_mul_sub_eq_pi_mul_besselJ_iff`,
    `linearPart`, `approxLinearCorrected`, `approxLinearCorrected_eq_formula`.
  * Periodicity and minimal period $\pi$ of $C(x) - J_0(1) x$ (`\label{prop:slope}`,
    lines 261–282):
    `intervalIntegral_cos_cos_add_pi_sub_besselJ`, `periodic_exactIntegral_sub_linearPart`,
    `integral_cos_cos_zero_pi_div_two`, `exactIntegral_int_mul_pi_div_two`,
    `exactIntegral_sub_linearPart_int_mul_pi_div_two`,
    `isLeast_pos_period_exactIntegral_sub_linearPart`,
    `sInf_pos_period_exactIntegral_sub_linearPart_eq_pi`,
    `sInf_pos_period_exactIntegral_sub_linearPart`.
  * Derivative approximation and discrepancy extremals on $D$, $D_a$, and $D_b$
    (`\label{sec:p}`, lines 287–316):
    `deriv_mul_periodicPart_add_linearPart`, `derivDiscrepancy`, `derivDiscrepancy_eq`,
    `derivDiscrepancy_int_mul_pi`, `derivDiscrepancy_int_mul_pi_add_pi_div_two`,
    `abs_derivDiscrepancy_zero_lt_pi_div_two`, `abs_derivDiscrepancy_da_ne_db`,
    `strictMonoOn_derivDiscrepancy_Icc`, `isLocalMax_abs_derivDiscrepancy_iff`,
    `isMaxOn_abs_derivDiscrepancy_univ_iff`, `mem_D_of_isMaxOn_abs_derivDiscrepancy`.
  * Scaling constants $k_a$, $k_b$, $k$, and first complete approximation $C_1(x)$
    (`\label{eq:kaa}`, lines 317–350, and line 379):
    `tendsto_cos_mul_sin_cos_sub_sin_one_div_sin_sq`, `scaleKa`, `scaleKb`, `scaleK`,
    `scaleK_eq_formula`, `periodicCorrected`, `approxFirst`, `approxFirst_eq_formula`,
    `scaleKa_limit_eq_iff`, `deriv_scale_periodicPart_add_linearPart_eq_at_int_mul_pi`,
    `scaleKb_pi_div_two_eq_iff`,
    `deriv_scale_periodicPart_add_linearPart_eq_at_int_mul_pi_add_half`,
    `scaleKa_gt`, `scaleKa_lt`, `scaleKb_gt`, `scaleKb_lt`, `scaleKb_lt_scaleKa`,
    `scaleKa_sub_scaleKb_gt`, `scaleKa_sub_scaleKb_lt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_08080

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Zero-Order Bessel Integral, Linear Function Correction, and Minimal Period $\pi$ -/

/-- Zero-order Bessel cosine integral $\int_0^\pi \cos(z \cos x)\,\mathrm{d}x = \pi J_0(z)$ for
every real argument $z \in \mathbb{R}$. -/
theorem integral_cos_mul_cos_zero_pi (z : ℝ) :
    ∫ x in (0 : ℝ)..Real.pi, Real.cos (z * Real.cos x) = Real.pi * Real.besselJ 0 z := by
  have hexp := congrArg Complex.reCLM (Real.integral_exp_I_mul_cos_sub z 0)
  have hintC : IntervalIntegrable
      (fun θ : ℝ ↦ Complex.exp (Complex.I * (z : ℂ) * Real.cos (θ - 0)))
      volume (0 : ℝ) (2 * Real.pi) :=
    (by fun_prop : Continuous
      (fun θ : ℝ ↦ Complex.exp (Complex.I * (z : ℂ) * Real.cos (θ - 0)))).intervalIntegrable _ _
  rw [← Complex.reCLM.intervalIntegral_comp_comm hintC] at hexp
  have hre_lhs : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (Complex.reCLM (Complex.exp (Complex.I * (z : ℂ) * Real.cos (θ - 0))))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (z * Real.cos θ) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have harg : Complex.I * (z : ℂ) * (Real.cos (θ - 0) : ℂ) =
        ((z * Real.cos θ : ℝ) : ℂ) * Complex.I := by
      rw [sub_zero]
      push_cast
      ring
    rw [Complex.reCLM_apply, harg, Complex.exp_ofReal_mul_I_re]
  have hre_rhs : Complex.reCLM (2 * (Real.pi : ℂ) * (Real.besselJ 0 z : ℂ)) =
      2 * Real.pi * Real.besselJ 0 z := by
    have hcast : 2 * (Real.pi : ℂ) * (Real.besselJ 0 z : ℂ) =
        ((2 * Real.pi * Real.besselJ 0 z : ℝ) : ℂ) := by push_cast; ring
    rw [Complex.reCLM_apply, hcast, Complex.ofReal_re]
  rw [hre_lhs, hre_rhs] at hexp
  let g : ℝ → ℝ := fun x ↦ Real.cos (z * Real.cos x)
  have hg_cont : Continuous g := by fun_prop
  have hper : Function.Periodic g Real.pi := fun x ↦ by
    dsimp only [g]
    rw [Real.cos_add_pi, mul_neg, Real.cos_neg]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) (0 : ℝ) Real.pi)
    (hg_cont.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))
  have hshift := hper.intervalIntegral_add_eq Real.pi 0
  rw [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at hshift
  linarith

/-- Definite integral $\int_0^\pi \cos(\cos(x))\,\mathrm{d}x = \pi J_0(1)$. -/
theorem integral_cos_cos_zero_pi :
    ∫ x in (0 : ℝ)..Real.pi, Real.cos (Real.cos x) = Real.pi * Real.besselJ 0 1 := by
  simpa using integral_cos_mul_cos_zero_pi 1

/-- Value of the canonical antiderivative $C(\pi) = \pi J_0(1)$. -/
theorem exactIntegral_pi : exactIntegral Real.pi = Real.pi * Real.besselJ 0 1 := by
  rw [exactIntegral_def]
  exact integral_cos_cos_zero_pi

/-- Punctured-limit slope determination: if $L_0 = \lim_{x \to 0,\, x \neq 0} \tilde{P}(x)$ and
$L_\pi = \lim_{x \to \pi,\, x \neq \pi} \tilde{P}(x)$, then
$(L_\pi + \alpha \pi) - (L_0 + \alpha \cdot 0) = \pi J_0(1)$ holds if and only if
$\alpha = J_0(1)$. -/
theorem linear_slope_eq_besselJ_zero_iff {α L₀ Lπ : ℝ}
    (h₀ : Tendsto periodicPart (𝓝[≠] 0) (𝓝 L₀))
    (hπ : Tendsto periodicPart (𝓝[≠] Real.pi) (𝓝 Lπ)) :
    (Lπ + α * Real.pi) - (L₀ + α * 0) = Real.pi * Real.besselJ 0 1 ↔ α = Real.besselJ 0 1 := by
  have hL₀ : L₀ = 0 := tendsto_nhds_unique h₀ tendsto_periodicPart_nhdsNE_zero
  have hLπ : Lπ = 0 := tendsto_nhds_unique hπ tendsto_periodicPart_nhdsNE_pi
  rw [hL₀, hLπ, mul_zero, add_zero, sub_zero, zero_add, mul_comm α Real.pi,
    mul_eq_mul_left_iff, or_iff_left Real.pi_pos.ne']

/-- Direct evaluation form of the slope equation $[\tilde{P}(x) + \alpha x]_0^\pi = \pi J_0(1)$,
which holds if and only if $\alpha = J_0(1)$. -/
theorem periodicPart_add_mul_sub_eq_pi_mul_besselJ_iff (α : ℝ) :
    (periodicPart Real.pi + α * Real.pi) - (periodicPart 0 + α * 0) =
      Real.pi * Real.besselJ 0 1 ↔ α = Real.besselJ 0 1 := by
  rw [periodicPart_pi, periodicPart_zero]
  exact linear_slope_eq_besselJ_zero_iff
    tendsto_periodicPart_nhdsNE_zero tendsto_periodicPart_nhdsNE_pi

/-- Corrected linear component $L(x) = J_0(1) x$ of the antiderivative of $\cos(\cos(x))$. -/
noncomputable def linearPart (x : ℝ) : ℝ :=
  Real.besselJ 0 1 * x

theorem linearPart_def (x : ℝ) : linearPart x = Real.besselJ 0 1 * x := rfl

@[simp]
theorem linearPart_zero : linearPart 0 = 0 := by
  rw [linearPart_def, mul_zero]

/-- Oddness of $L(x) = J_0(1) x$. -/
theorem linearPart_neg (x : ℝ) : linearPart (-x) = -linearPart x := by
  rw [linearPart_def, linearPart_def, mul_neg]

/-- Smoothness ($C^\infty$) of $L(x) = J_0(1) x$. -/
theorem contDiff_linearPart : ContDiff ℝ ∞ linearPart := by
  rw [funext linearPart_def]
  exact contDiff_const.mul contDiff_id

/-- Derivative identity $L'(x) = J_0(1)$ for all $x \in \mathbb{R}$. -/
theorem hasDerivAt_linearPart (x : ℝ) : HasDerivAt linearPart (Real.besselJ 0 1) x := by
  rw [funext linearPart_def]
  simpa using (hasDerivAt_id x).const_mul (Real.besselJ 0 1)

/-- Pointwise `deriv` formula $L'(x) = J_0(1)$. -/
theorem deriv_linearPart (x : ℝ) : deriv linearPart x = Real.besselJ 0 1 :=
  (hasDerivAt_linearPart x).deriv

/-- Linear-corrected approximation $\hat{C}(x) = \tilde{P}(x) + L(x)$. -/
noncomputable def approxLinearCorrected (x : ℝ) : ℝ :=
  periodicPart x + linearPart x

theorem approxLinearCorrected_def (x : ℝ) :
    approxLinearCorrected x = periodicPart x + linearPart x := rfl

/-- Explicit closed-form formula
$\hat{C}(x) = -\sin(\cos(x)) / \sin(x) + \sin(1) \cot(x) + J_0(1) x$. -/
theorem approxLinearCorrected_eq_formula (x : ℝ) :
    approxLinearCorrected x =
      -Real.sin (Real.cos x) / Real.sin x + Real.sin 1 * Real.cot x + Real.besselJ 0 1 * x := by
  rw [approxLinearCorrected_def, periodicPart_def, linearPart_def]

@[simp]
theorem approxLinearCorrected_zero : approxLinearCorrected 0 = 0 := by
  rw [approxLinearCorrected_def, periodicPart_zero, linearPart_zero, add_zero]

/-- Oddness of $\hat{C}(x) = \tilde{P}(x) + L(x)$. -/
theorem approxLinearCorrected_neg (x : ℝ) :
    approxLinearCorrected (-x) = -approxLinearCorrected x := by
  rw [approxLinearCorrected_def, approxLinearCorrected_def, periodicPart_neg, linearPart_neg]
  ring

/-- Smoothness ($C^\infty$) of $\hat{C}(x)$ across all of $\mathbb{R}$. -/
theorem contDiff_approxLinearCorrected : ContDiff ℝ ∞ approxLinearCorrected := by
  rw [funext approxLinearCorrected_def]
  exact contDiff_periodicPart.add contDiff_linearPart

/-- Exact vanishing $\int_t^{t + \pi} \cos(\cos(x))\,\mathrm{d}x - J_0(1)\pi = 0$ for every
$t \in \mathbb{R}$. -/
theorem intervalIntegral_cos_cos_add_pi_sub_besselJ (t : ℝ) :
    (∫ x in t..(t + Real.pi), Real.cos (Real.cos x)) - Real.besselJ 0 1 * Real.pi = 0 := by
  have hshift : (∫ x in t..(t + Real.pi), Real.cos (Real.cos x)) =
      ∫ x in (0 : ℝ)..Real.pi, Real.cos (Real.cos x) := by
    simpa only [cosCos_def, zero_add] using periodic_cosCos_pi.intervalIntegral_add_eq t 0
  rw [hshift, integral_cos_cos_zero_pi]
  ring

/-- Exact $\pi$-periodicity of $x \mapsto C(x) - J_0(1) x$. -/
theorem periodic_exactIntegral_sub_linearPart :
    Function.Periodic (fun x ↦ exactIntegral x - linearPart x) Real.pi := fun x ↦ by
  dsimp only
  have hint := intervalIntegral_cos_cos x (x + Real.pi)
  have hzero := intervalIntegral_cos_cos_add_pi_sub_besselJ x
  rw [linearPart_def, linearPart_def]
  linarith

/-- Half-period integral $\int_0^{\pi / 2} \cos(\cos(x))\,\mathrm{d}x = (\pi / 2) J_0(1)$. -/
theorem integral_cos_cos_zero_pi_div_two :
    ∫ x in (0 : ℝ)..(Real.pi / 2), Real.cos (Real.cos x) =
      (Real.pi / 2) * Real.besselJ 0 1 := by
  have hcont : Continuous (fun x : ℝ ↦ Real.cos (Real.cos x)) := by fun_prop
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (0 : ℝ) (Real.pi / 2))
    (hcont.intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi)
  have hrefl : (∫ x in (Real.pi / 2)..Real.pi, Real.cos (Real.cos x)) =
      ∫ x in (0 : ℝ)..(Real.pi / 2), Real.cos (Real.cos x) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ Real.cos (Real.cos u)) Real.pi (a := Real.pi / 2) (b := Real.pi)
    have hcongr : (∫ x in (Real.pi / 2)..Real.pi, Real.cos (Real.cos (Real.pi - x))) =
        ∫ x in (Real.pi / 2)..Real.pi, Real.cos (Real.cos x) :=
      intervalIntegral.integral_congr fun x _ ↦ by rw [Real.cos_pi_sub, Real.cos_neg]
    rw [hcongr, sub_self, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hsub
    exact hsub
  rw [hrefl, integral_cos_cos_zero_pi] at hadj
  linarith

/-- Exact vanishing $C(h \frac{\pi}{2}) - L(h \frac{\pi}{2}) = 0$ at every half-period node
$h \frac{\pi}{2}$ ($h \in \mathbb{Z}$). -/
theorem exactIntegral_sub_linearPart_int_mul_pi_div_two (h : ℤ) :
    exactIntegral (h * (Real.pi / 2)) - linearPart (h * (Real.pi / 2)) = 0 := by
  let g : ℝ → ℝ := fun x ↦ exactIntegral x - linearPart x
  have hper_g : Function.Periodic g Real.pi := periodic_exactIntegral_sub_linearPart
  change g (h * (Real.pi / 2)) = 0
  rcases Int.even_or_odd h with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have harg : ((k + k : ℤ) : ℝ) * (Real.pi / 2) = 0 + k * Real.pi := by push_cast; ring
    rw [harg, hper_g.int_mul k 0]
    simp only [g, exactIntegral_zero, linearPart_zero, sub_self]
  · have harg : ((2 * k + 1 : ℤ) : ℝ) * (Real.pi / 2) = Real.pi / 2 + k * Real.pi := by
      push_cast; ring
    rw [harg, hper_g.int_mul k (Real.pi / 2)]
    dsimp only [g]
    rw [exactIntegral_def, integral_cos_cos_zero_pi_div_two, linearPart_def]
    ring

/-- Exact equality $C(h \frac{\pi}{2}) = L(h \frac{\pi}{2})$ at all half-integer multiples of
$\pi$. -/
theorem exactIntegral_int_mul_pi_div_two (h : ℤ) :
    exactIntegral (h * (Real.pi / 2)) = linearPart (h * (Real.pi / 2)) :=
  sub_eq_zero.mp (exactIntegral_sub_linearPart_int_mul_pi_div_two h)

/-- $\pi$ is the least positive period of $x \mapsto C(x) - J_0(1) x$. -/
theorem isLeast_pos_period_exactIntegral_sub_linearPart :
    IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (fun x ↦ exactIntegral x - linearPart x) p}
      Real.pi := by
  refine ⟨⟨Real.pi_pos, periodic_exactIntegral_sub_linearPart⟩, fun p ⟨hp, hper⟩ ↦ ?_⟩
  let g : ℝ → ℝ := fun x ↦ exactIntegral x - linearPart x
  have hg_deriv : ∀ x, HasDerivAt g (cosCos x - Real.besselJ 0 1) x := fun x ↦ by
    rw [cosCos_def]
    exact (hasDerivAt_exactIntegral x).sub (hasDerivAt_linearPart x)
  have hper_cosCos : Function.Periodic cosCos p := fun x ↦ by
    have hd_shift : HasDerivAt (fun y ↦ g (y + p)) (cosCos (x + p) - Real.besselJ 0 1) x := by
      have hc := (hg_deriv (x + p)).comp x ((hasDerivAt_id x).add_const p)
      exact (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (mul_one _)
    have hd_eq := (hd_shift.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (hper y).symm)).unique (hg_deriv x)
    linarith
  exact isLeast_pos_period_cosCos.2 ⟨hp, hper_cosCos⟩

/-- The infimum of all positive periods of $x \mapsto C(x) - J_0(1) x$ equals $\pi$. -/
theorem sInf_pos_period_exactIntegral_sub_linearPart_eq_pi :
    sInf {p : ℝ | 0 < p ∧ Function.Periodic (fun x ↦ exactIntegral x - linearPart x) p} =
      Real.pi :=
  isLeast_pos_period_exactIntegral_sub_linearPart.csInf_eq

/-- $x \mapsto C(x) - J_0(1) x$ and $\tilde{P}(x)$ have the exact same minimal positive period
($\pi$). -/
theorem sInf_pos_period_exactIntegral_sub_linearPart :
    sInf {p : ℝ | 0 < p ∧ Function.Periodic (fun x ↦ exactIntegral x - linearPart x) p} =
      sInf {p : ℝ | 0 < p ∧ Function.Periodic periodicPart p} := by
  rw [sInf_pos_period_exactIntegral_sub_linearPart_eq_pi, sInf_pos_period_periodicPart]

/-! ### 2. Alternating-Series Rational Enclosures for $\sin(1)$, $\cos(1)$, and $J_0(1)$ -/

private lemma tsum_alternating_pos {d : ℕ → ℝ}
    (hd : Summable (fun k : ℕ ↦ (-1 : ℝ) ^ k * d k))
    (hstrict : ∀ k, d (k + 1) < d k) :
    0 < ∑' k : ℕ, (-1 : ℝ) ^ k * d k := by
  let g : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * d k
  have heven : Summable (fun m : ℕ ↦ g (2 * m)) := hd.comp_injective fun _ _ h ↦ by omega
  have hodd : Summable (fun m : ℕ ↦ g (2 * m + 1)) := hd.comp_injective fun _ _ h ↦ by omega
  have hpair : Summable (fun m : ℕ ↦ g (2 * m) + g (2 * m + 1)) := heven.add hodd
  rw [← tsum_even_add_odd heven hodd, ← heven.tsum_add hodd,
    ← Summable.sum_add_tsum_nat_add 1 hpair, Finset.sum_range_one]
  have h0 : g (2 * 0) + g (2 * 0 + 1) = d 0 - d 1 := by
    simp only [g, mul_zero, zero_add, pow_zero, pow_one, one_mul, neg_one_mul]
    ring
  have htail_nn : 0 ≤ ∑' m : ℕ, (g (2 * (m + 1)) + g (2 * (m + 1) + 1)) := by
    refine tsum_nonneg fun m ↦ ?_
    have he : (-1 : ℝ) ^ (2 * (m + 1)) = 1 := by rw [pow_mul]; norm_num
    have ho : (-1 : ℝ) ^ (2 * (m + 1) + 1) = -1 := by rw [pow_succ, he]; norm_num
    simp only [g, he, ho, one_mul, neg_one_mul]
    linarith [hstrict (2 * (m + 1))]
  linarith [hstrict 0]

private lemma hasSum_alternating_strict_bounds {c : ℕ → ℝ} {S : ℝ}
    (hS : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * c n) S)
    (hstrict : ∀ n, c (n + 1) < c n) :
    ∑ n ∈ Finset.range 6, ((-1 : ℝ) ^ n * c n) < S ∧
      S < ∑ n ∈ Finset.range 5, ((-1 : ℝ) ^ n * c n) := by
  let f : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n * c n
  have hf : Summable f := hS.summable
  rw [← hS.tsum_eq]
  constructor
  · have hsplit := (Summable.sum_add_tsum_nat_add 6 hf).symm
    have hf6 : (fun k : ℕ ↦ f (k + 6)) = fun k ↦ (-1 : ℝ) ^ k * c (k + 6) := funext fun k ↦ by
      dsimp only [f]
      rw [pow_add]
      norm_num
    have hsum6 : Summable (fun k : ℕ ↦ (-1 : ℝ) ^ k * c (k + 6)) :=
      hf6 ▸ (hf.comp_injective fun _ _ h ↦ by omega)
    have hpos6 : 0 < ∑' k : ℕ, f (k + 6) := by
      rw [hf6]
      exact tsum_alternating_pos hsum6 fun k ↦ hstrict (k + 6)
    linarith
  · have hsplit := (Summable.sum_add_tsum_nat_add 5 hf).symm
    have hf5 : (fun k : ℕ ↦ -f (k + 5)) = fun k ↦ (-1 : ℝ) ^ k * c (k + 5) := funext fun k ↦ by
      dsimp only [f]
      rw [pow_add]
      norm_num
    have hsum5 : Summable (fun k : ℕ ↦ (-1 : ℝ) ^ k * c (k + 5)) :=
      hf5 ▸ ((hf.comp_injective fun _ _ h ↦ by omega).neg)
    have hpos5 : 0 < ∑' k : ℕ, (-1 : ℝ) ^ k * c (k + 5) :=
      tsum_alternating_pos hsum5 fun k ↦ hstrict (k + 5)
    have hneg5 : ∑' k : ℕ, f (k + 5) = -(∑' k : ℕ, (-1 : ℝ) ^ k * c (k + 5)) := by
      rw [← hf5, tsum_neg, neg_neg]
    linarith

private lemma factorial_lt_add_two (m : ℕ) : m.factorial < (m + 2).factorial := by
  have hstep : (m + 2).factorial = (m + 2) * (m + 1) * m.factorial := by
    rw [show m + 2 = (m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    ring
  calc m.factorial
      = 1 * m.factorial := (one_mul _).symm
    _ < ((m + 2) * (m + 1)) * m.factorial :=
        Nat.mul_lt_mul_of_pos_right (by nlinarith) (Nat.factorial_pos m)
    _ = (m + 2).factorial := hstep.symm

private lemma sin_one_alternating_bounds :
    (33588829 : ℝ) / 39916800 < Real.sin 1 ∧ Real.sin 1 < (305353 : ℝ) / 362880 := by
  let c : ℕ → ℝ := fun n ↦ 1 / ((2 * n + 1).factorial : ℝ)
  have hS : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * c n) (Real.sin 1) := by
    refine (Real.hasSum_sin 1).congr_fun fun n ↦ ?_
    dsimp only [c]
    rw [one_pow, mul_one, mul_one_div]
  have hstrict : ∀ n, c (n + 1) < c n := fun n ↦ by
    dsimp only [c]
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    have hlt : (2 * n + 1).factorial < (2 * (n + 1) + 1).factorial := by
      simpa only [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega] using
        factorial_lt_add_two (2 * n + 1)
    exact_mod_cast hlt
  obtain ⟨hlo, hhi⟩ := hasSum_alternating_strict_bounds hS hstrict
  have hsum6 : ∑ n ∈ Finset.range 6, ((-1 : ℝ) ^ n * c n) = (33588829 : ℝ) / 39916800 := by
    simp only [c, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  have hsum5 : ∑ n ∈ Finset.range 5, ((-1 : ℝ) ^ n * c n) = (305353 : ℝ) / 362880 := by
    simp only [c, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  exact ⟨hsum6 ▸ hlo, hsum5 ▸ hhi⟩

/-- Strict rational lower bound $33588829 / 39916800 < \sin(1)$. -/
theorem sin_one_gt : (33588829 : ℝ) / 39916800 < Real.sin 1 :=
  sin_one_alternating_bounds.1

/-- Strict rational upper bound $\sin(1) < 305353 / 362880$. -/
theorem sin_one_lt : Real.sin 1 < (305353 : ℝ) / 362880 :=
  sin_one_alternating_bounds.2

private lemma cos_one_alternating_bounds :
    (1960649 : ℝ) / 3628800 < Real.cos 1 ∧ Real.cos 1 < (4357 : ℝ) / 8064 := by
  let c : ℕ → ℝ := fun n ↦ 1 / ((2 * n).factorial : ℝ)
  have hS : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * c n) (Real.cos 1) := by
    refine (Real.hasSum_cos 1).congr_fun fun n ↦ ?_
    dsimp only [c]
    rw [one_pow, mul_one, mul_one_div]
  have hstrict : ∀ n, c (n + 1) < c n := fun n ↦ by
    dsimp only [c]
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    have hlt : (2 * n).factorial < (2 * (n + 1)).factorial := by
      simpa only [Nat.mul_succ] using factorial_lt_add_two (2 * n)
    exact_mod_cast hlt
  obtain ⟨hlo, hhi⟩ := hasSum_alternating_strict_bounds hS hstrict
  have hsum6 : ∑ n ∈ Finset.range 6, ((-1 : ℝ) ^ n * c n) = (1960649 : ℝ) / 3628800 := by
    simp only [c, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  have hsum5 : ∑ n ∈ Finset.range 5, ((-1 : ℝ) ^ n * c n) = (4357 : ℝ) / 8064 := by
    simp only [c, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  exact ⟨hsum6 ▸ hlo, hsum5 ▸ hhi⟩

/-- Strict rational lower bound $1960649 / 3628800 < \cos(1)$. -/
theorem cos_one_gt : (1960649 : ℝ) / 3628800 < Real.cos 1 :=
  cos_one_alternating_bounds.1

/-- Strict rational upper bound $\cos(1) < 4357 / 8064$. -/
theorem cos_one_lt : Real.cos 1 < (4357 : ℝ) / 8064 :=
  cos_one_alternating_bounds.2

private lemma besselJ_zero_one_alternating_bounds :
    (11283299 : ℝ) / 14745600 < Real.besselJ 0 1 ∧ Real.besselJ 0 1 < (12537 : ℝ) / 16384 := by
  let c : ℕ → ℝ := fun n ↦ 1 / (4 ^ n * (n.factorial : ℝ) ^ 2)
  have hS : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * c n) (Real.besselJ 0 1) := by
    have hb := Real.hasSum_besselJ_natCast 0 1
    rw [Nat.cast_zero] at hb
    refine hb.congr_fun fun n ↦ ?_
    dsimp only [c]
    rw [add_zero, add_zero, pow_mul, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, one_div_pow]
    ring
  have hstrict : ∀ n, c (n + 1) < c n := fun n ↦ by
    dsimp only [c]
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    calc 4 ^ n * (n.factorial : ℝ) ^ 2
        < 4 ^ (n + 1) * (n.factorial : ℝ) ^ 2 := by
          rw [pow_succ (4 : ℝ) n]
          linarith [show (0 : ℝ) < 4 ^ n * (n.factorial : ℝ) ^ 2 by positivity]
      _ ≤ 4 ^ (n + 1) * ((n + 1).factorial : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact pow_le_pow_left₀ (by positivity)
            (by exact_mod_cast Nat.factorial_le (Nat.le_succ n)) 2
  obtain ⟨hlo, hhi⟩ := hasSum_alternating_strict_bounds hS hstrict
  have hsum6 : ∑ n ∈ Finset.range 6, ((-1 : ℝ) ^ n * c n) = (11283299 : ℝ) / 14745600 := by
    simp only [c, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  have hsum5 : ∑ n ∈ Finset.range 5, ((-1 : ℝ) ^ n * c n) = (12537 : ℝ) / 16384 := by
    simp only [c, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  exact ⟨hsum6 ▸ hlo, hsum5 ▸ hhi⟩

/-- Strict rational lower bound $11283299 / 14745600 < J_0(1)$. -/
theorem besselJ_zero_one_gt : (11283299 : ℝ) / 14745600 < Real.besselJ 0 1 :=
  besselJ_zero_one_alternating_bounds.1

/-- Strict rational upper bound $J_0(1) < 12537 / 16384$. -/
theorem besselJ_zero_one_lt : Real.besselJ 0 1 < (12537 : ℝ) / 16384 :=
  besselJ_zero_one_alternating_bounds.2

/-! ### 3. Periodic Function Correction, Derivative Discrepancy, and First Approximation $C_1$ -/

/-- Pointwise derivative identity for $t \mapsto k \tilde{P}(t) + L(t)$ away from zeros of
$\sin(x)$:
$(k \tilde{P} + L)'(x) = k (\cos(\cos(x)) + (\cos(x)\sin(\cos(x)) - \sin(1)) / \sin^2(x)) +
J_0(1)$. -/
theorem deriv_mul_periodicPart_add_linearPart (k x : ℝ) (hx : Real.sin x ≠ 0) :
    deriv (fun t ↦ k * periodicPart t + linearPart t) x =
      k * (Real.cos (Real.cos x) +
        (Real.cos x * Real.sin (Real.cos x) - Real.sin 1) / Real.sin x ^ 2) +
        Real.besselJ 0 1 := by
  have hd : HasDerivAt (fun t ↦ k * periodicPart t + linearPart t)
      (k * deriv periodicPart x + Real.besselJ 0 1) x :=
    (((hasDerivAt_periodicPart x).deriv ▸ (hasDerivAt_periodicPart x).const_mul k)).add
      (hasDerivAt_linearPart x)
  rw [hd.deriv, deriv_periodicPart_eq_div_sin_sq hx]

/-- Derivative discrepancy $\Delta(x) = \cos(\cos(x)) - (\tilde{P}'(x) + L'(x))$ between the
target integrand and the derivative of the linear-corrected approximation $\hat{C}(x)$. -/
noncomputable def derivDiscrepancy (x : ℝ) : ℝ :=
  Real.cos (Real.cos x) - (deriv periodicPart x + deriv linearPart x)

theorem derivDiscrepancy_def (x : ℝ) :
    derivDiscrepancy x = Real.cos (Real.cos x) - (deriv periodicPart x + deriv linearPart x) :=
  rfl

/-- Global singularity-free representation
$\Delta(x) = \sin(1) - J_0(1) + \cos^2(x) \Phi(\cos^2(x))$ valid for all $x \in \mathbb{R}$. -/
theorem derivDiscrepancy_eq (x : ℝ) :
    derivDiscrepancy x =
      Real.sin 1 - Real.besselJ 0 1 + Real.cos x ^ 2 * sinResidualKernel (Real.cos x ^ 2) := by
  rw [derivDiscrepancy_def, deriv_periodicPart, deriv_linearPart]
  ring

/-- Smoothness ($C^\infty$) of `derivDiscrepancy` on all of $\mathbb{R}$. -/
theorem contDiff_derivDiscrepancy : ContDiff ℝ ∞ derivDiscrepancy := by
  rw [funext derivDiscrepancy_eq]
  exact contDiff_const.add
    ((Real.contDiff_cos.pow 2).mul (contDiff_sinResidualKernel.comp (Real.contDiff_cos.pow 2)))

/-- Continuity of `derivDiscrepancy` on $\mathbb{R}$. -/
theorem continuous_derivDiscrepancy : Continuous derivDiscrepancy :=
  contDiff_derivDiscrepancy.continuous

/-- Evenness of `derivDiscrepancy`: $\Delta(-x) = \Delta(x)$. -/
theorem derivDiscrepancy_neg (x : ℝ) : derivDiscrepancy (-x) = derivDiscrepancy x := by
  rw [derivDiscrepancy_eq, derivDiscrepancy_eq, Real.cos_neg]

/-- $\pi$-periodicity of `derivDiscrepancy`. -/
theorem periodic_derivDiscrepancy_pi : Function.Periodic derivDiscrepancy Real.pi := fun x ↦ by
  rw [derivDiscrepancy_eq, derivDiscrepancy_eq, Real.cos_add_pi, neg_sq]

/-- Value of the derivative discrepancy at $x = 0$:
$\Delta(0) = (\sin(1) + \cos(1)) / 2 - J_0(1)$. -/
theorem derivDiscrepancy_zero :
    derivDiscrepancy 0 = (Real.sin 1 + Real.cos 1) / 2 - Real.besselJ 0 1 := by
  rw [derivDiscrepancy_eq, Real.cos_zero, one_pow, one_mul, sinResidualKernel_one]
  ring

/-- Value of the derivative discrepancy on $D_a = \{t \pi \mid t \in \mathbb{Z}\}$:
$\Delta(t \pi) = (\sin(1) + \cos(1)) / 2 - J_0(1)$. -/
theorem derivDiscrepancy_int_mul_pi (t : ℤ) :
    derivDiscrepancy (t * Real.pi) = (Real.sin 1 + Real.cos 1) / 2 - Real.besselJ 0 1 := by
  have hshift := periodic_derivDiscrepancy_pi.int_mul t 0
  rw [zero_add] at hshift
  rw [hshift, derivDiscrepancy_zero]

/-- Value of the derivative discrepancy at $x = \pi / 2$:
$\Delta(\pi / 2) = \sin(1) - J_0(1)$. -/
theorem derivDiscrepancy_pi_div_two :
    derivDiscrepancy (Real.pi / 2) = Real.sin 1 - Real.besselJ 0 1 := by
  rw [derivDiscrepancy_eq, Real.cos_pi_div_two]
  ring

/-- Value of the derivative discrepancy on $D_b = \{t \pi + \pi / 2 \mid t \in \mathbb{Z}\}$:
$\Delta(t \pi + \pi / 2) = \sin(1) - J_0(1)$. -/
theorem derivDiscrepancy_int_mul_pi_add_pi_div_two (t : ℤ) :
    derivDiscrepancy (t * Real.pi + Real.pi / 2) = Real.sin 1 - Real.besselJ 0 1 := by
  rw [add_comm, periodic_derivDiscrepancy_pi.int_mul t (Real.pi / 2), derivDiscrepancy_pi_div_two]

/-- Strict negativity $\Delta(0) < 0$ at $x = 0$. -/
theorem derivDiscrepancy_zero_neg : derivDiscrepancy 0 < 0 := by
  rw [derivDiscrepancy_zero]
  linarith [sin_one_lt, cos_one_lt, besselJ_zero_one_gt]

/-- Strict positivity $0 < \Delta(\pi / 2)$ at $x = \pi / 2$. -/
theorem derivDiscrepancy_pi_div_two_pos : 0 < derivDiscrepancy (Real.pi / 2) := by
  rw [derivDiscrepancy_pi_div_two]
  linarith [sin_one_gt, besselJ_zero_one_lt]

/-- Strict magnitude inequality $|\Delta(0)| < |\Delta(\pi / 2)|$ comparing the two extremal
lattices $D_a$ and $D_b$. -/
theorem abs_derivDiscrepancy_zero_lt_pi_div_two :
    |derivDiscrepancy 0| < |derivDiscrepancy (Real.pi / 2)| := by
  rw [abs_of_neg derivDiscrepancy_zero_neg, abs_of_pos derivDiscrepancy_pi_div_two_pos,
    derivDiscrepancy_zero, derivDiscrepancy_pi_div_two]
  linarith [sin_one_gt, cos_one_gt, besselJ_zero_one_lt]

/-- For every $t, s \in \mathbb{Z}$, $|\Delta(t \pi)| < |\Delta(s \pi + \pi / 2)|$. -/
theorem abs_derivDiscrepancy_da_lt_db (t s : ℤ) :
    |derivDiscrepancy (t * Real.pi)| < |derivDiscrepancy (s * Real.pi + Real.pi / 2)| := by
  rw [derivDiscrepancy_int_mul_pi, ← derivDiscrepancy_zero,
    derivDiscrepancy_int_mul_pi_add_pi_div_two, ← derivDiscrepancy_pi_div_two]
  exact abs_derivDiscrepancy_zero_lt_pi_div_two

/-- The absolute derivative discrepancy on $D_a = \{t \pi \mid t \in \mathbb{Z}\}$ is strictly
different from that on $D_b = \{s \pi + \pi / 2 \mid s \in \mathbb{Z}\}$. -/
theorem abs_derivDiscrepancy_da_ne_db (t s : ℤ) :
    |derivDiscrepancy (t * Real.pi)| ≠ |derivDiscrepancy (s * Real.pi + Real.pi / 2)| :=
  (abs_derivDiscrepancy_da_lt_db t s).ne

private lemma cos_sq_mem_Icc (x : ℝ) : Real.cos x ^ 2 ∈ Icc (0 : ℝ) 1 :=
  ⟨sq_nonneg _, by nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x)]⟩

private lemma strictAntiOn_mul_sinResidualKernel :
    StrictAntiOn (fun w : ℝ ↦ w * sinResidualKernel w) (Icc 0 1) :=
  strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    (continuous_id'.mul contDiff_sinResidualKernel.continuous).continuousOn
    (fun _ hw ↦ deriv_mul_sinResidualKernel_neg (interior_subset hw))

/-- Strict monotonicity of `derivDiscrepancy` on $[0, \pi / 2]$. -/
theorem strictMonoOn_derivDiscrepancy_Icc :
    StrictMonoOn derivDiscrepancy (Icc 0 (Real.pi / 2)) := by
  intro x hx y hy hxy
  have hcos_lt : Real.cos y < Real.cos x :=
    Real.strictAntiOn_cos ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩
      ⟨hy.1, by linarith [hy.2, Real.pi_pos]⟩ hxy
  have hcos_y_nn : 0 ≤ Real.cos y :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩
  have hsq_lt : Real.cos y ^ 2 < Real.cos x ^ 2 := by nlinarith
  have hpsi := strictAntiOn_mul_sinResidualKernel (cos_sq_mem_Icc y) (cos_sq_mem_Icc x) hsq_lt
  rw [derivDiscrepancy_eq, derivDiscrepancy_eq]
  linarith

/-- Global lower bound $\Delta(0) \le \Delta(x)$ for every $x \in \mathbb{R}$. -/
theorem derivDiscrepancy_ge_zero (x : ℝ) :
    derivDiscrepancy 0 ≤ derivDiscrepancy x := by
  have hpsi := strictAntiOn_mul_sinResidualKernel.antitoneOn
    (cos_sq_mem_Icc x) ⟨zero_le_one, le_rfl⟩ (cos_sq_mem_Icc x).2
  rw [derivDiscrepancy_eq, derivDiscrepancy_eq, Real.cos_zero, one_pow]
  linarith

/-- Global upper bound $\Delta(x) \le \Delta(\pi / 2)$ for every $x \in \mathbb{R}$. -/
theorem derivDiscrepancy_le_pi_div_two (x : ℝ) :
    derivDiscrepancy x ≤ derivDiscrepancy (Real.pi / 2) := by
  have hpsi := strictAntiOn_mul_sinResidualKernel.antitoneOn
    ⟨le_rfl, zero_le_one⟩ (cos_sq_mem_Icc x) (cos_sq_mem_Icc x).1
  rw [derivDiscrepancy_eq, derivDiscrepancy_eq, Real.cos_pi_div_two]
  linarith

/-- Global magnitude bound $|\Delta(x)| \le |\Delta(\pi / 2)|$ for every $x \in \mathbb{R}$. -/
theorem abs_derivDiscrepancy_le_pi_div_two (x : ℝ) :
    |derivDiscrepancy x| ≤ |derivDiscrepancy (Real.pi / 2)| := by
  have hlo := derivDiscrepancy_ge_zero x
  have hhi := derivDiscrepancy_le_pi_div_two x
  have habs := abs_derivDiscrepancy_zero_lt_pi_div_two
  rw [abs_of_neg derivDiscrepancy_zero_neg, abs_of_pos derivDiscrepancy_pi_div_two_pos] at habs
  rw [abs_of_pos derivDiscrepancy_pi_div_two_pos]
  exact abs_le.mpr ⟨by linarith, hhi⟩

private lemma hasDerivAt_derivDiscrepancy (x : ℝ) :
    HasDerivAt derivDiscrepancy
      (deriv (fun w : ℝ ↦ w * sinResidualKernel w) (Real.cos x ^ 2) *
        (-2 * Real.sin x * Real.cos x)) x := by
  have hcos2 : HasDerivAt (fun y : ℝ ↦ Real.cos y ^ 2) (-2 * Real.sin x * Real.cos x) x :=
    ((hasDerivAt_pow 2 (Real.cos x)).comp x (Real.hasDerivAt_cos x)).congr_deriv
      (by norm_num; ring)
  have hpsi : HasDerivAt (fun w : ℝ ↦ w * sinResidualKernel w)
      (deriv (fun w : ℝ ↦ w * sinResidualKernel w) (Real.cos x ^ 2)) (Real.cos x ^ 2) :=
    (hasDerivAt_mul_sinResidualKernel (Real.cos x ^ 2)).differentiableAt.hasDerivAt
  have hcomp := (hasDerivAt_const x (Real.sin 1 - Real.besselJ 0 1)).add (hpsi.comp x hcos2)
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv (zero_add _)
  dsimp only [Pi.add_apply, Function.comp_apply]
  exact derivDiscrepancy_eq y

private lemma deriv_eq_zero_of_isLocalMax_abs {g : ℝ → ℝ} {x : ℝ}
    (hg : DifferentiableAt ℝ g x) (hmax : IsLocalMax (fun y ↦ |g y|) x) :
    deriv g x = 0 := by
  rcases lt_trichotomy (g x) 0 with hneg | hzero | hpos
  · have hev : (fun y ↦ |g y|) =ᶠ[𝓝 x] fun y ↦ -g y := by
      filter_upwards [hg.continuousAt.eventually (gt_mem_nhds hneg)] with y hy
      exact abs_of_neg hy
    have hd := (hmax.congr hev).deriv_eq_zero
    rw [deriv.fun_neg] at hd
    exact neg_eq_zero.mp hd
  · have hev : g =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hmax] with y hy
      rw [hzero, abs_zero] at hy
      exact abs_nonpos_iff.mp hy
    rw [hev.deriv_eq, deriv_const]
  · have hev : (fun y ↦ |g y|) =ᶠ[𝓝 x] g := by
      filter_upwards [hg.continuousAt.eventually (lt_mem_nhds hpos)] with y hy
      exact abs_of_pos hy
    exact (hmax.congr hev).deriv_eq_zero

private lemma isLocalMax_periodic_int_mul {F : ℝ → ℝ} {a : ℝ}
    (hper : Function.Periodic F Real.pi) (ha : IsLocalMax F a) (k : ℤ) :
    IsLocalMax F (a + k * Real.pi) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp ha
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun y hy ↦ ?_⟩
  have hdist : dist (y - k * Real.pi) a < δ := by
    rw [Real.dist_eq] at hy ⊢
    exact (show |(y - k * Real.pi) - a| = |y - (a + k * Real.pi)| by ring_nf).trans_lt hy
  have hFy : F (y - k * Real.pi) = F y := by
    have hsub : y - k * Real.pi = y + (-k : ℤ) * Real.pi := by push_cast; ring
    rw [hsub, hper.int_mul (-k) y]
  have hFa : F (a + k * Real.pi) = F a := hper.int_mul k a
  rw [← hFy, hFa]
  exact hball hdist

/-- Complete characterization of the local maxima of $|\Delta(x)|$: a point $x \in \mathbb{R}$ is a
local maximum of $y \mapsto |\Delta(y)|$ if and only if $x \in D = \{t \frac{\pi}{2} \mid t \in
\mathbb{Z}\}$. -/
theorem isLocalMax_abs_derivDiscrepancy_iff (x : ℝ) :
    IsLocalMax (fun y ↦ |derivDiscrepancy y|) x ↔ ∃ t : ℤ, x = t * (Real.pi / 2) := by
  let F : ℝ → ℝ := fun y ↦ |derivDiscrepancy y|
  have hperF : Function.Periodic F Real.pi := fun y ↦ by
    dsimp only [F]
    rw [periodic_derivDiscrepancy_pi y]
  constructor
  · intro hmax
    have hd0 := deriv_eq_zero_of_isLocalMax_abs
      (hasDerivAt_derivDiscrepancy x).differentiableAt hmax
    rw [(hasDerivAt_derivDiscrepancy x).deriv] at hd0
    have hpsi_ne : deriv (fun w : ℝ ↦ w * sinResidualKernel w) (Real.cos x ^ 2) ≠ 0 :=
      (deriv_mul_sinResidualKernel_neg (cos_sq_mem_Icc x)).ne
    have hsc0 : -2 * Real.sin x * Real.cos x = 0 := (mul_eq_zero.mp hd0).resolve_left hpsi_ne
    have hsin2 : Real.sin (2 * x) = 0 := by
      rw [Real.sin_two_mul]
      linarith
    obtain ⟨t, ht⟩ := Real.sin_eq_zero_iff.mp hsin2
    exact ⟨t, by linarith⟩
  · rintro ⟨t, rfl⟩
    have hmax0 : IsLocalMax F 0 := by
      filter_upwards [continuous_derivDiscrepancy.continuousAt.eventually
        (gt_mem_nhds derivDiscrepancy_zero_neg)] with y hy
      dsimp only [F]
      rw [abs_of_neg hy, abs_of_neg derivDiscrepancy_zero_neg]
      linarith [derivDiscrepancy_ge_zero y]
    have hmax_half : IsLocalMax F (Real.pi / 2) :=
      Eventually.of_forall abs_derivDiscrepancy_le_pi_div_two
    rcases Int.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have harg : ((k + k : ℤ) : ℝ) * (Real.pi / 2) = 0 + k * Real.pi := by push_cast; ring
      rw [harg]
      exact isLocalMax_periodic_int_mul hperF hmax0 k
    · have harg : ((2 * k + 1 : ℤ) : ℝ) * (Real.pi / 2) = Real.pi / 2 + k * Real.pi := by
        push_cast; ring
      rw [harg]
      exact isLocalMax_periodic_int_mul hperF hmax_half k

/-- Complete characterization of the global maxima of $|\Delta(x)|$ on $\mathbb{R}$: a point
$x \in \mathbb{R}$ maximizes $|\Delta|$ globally if and only if
$x \in D_b = \{t \pi + \frac{\pi}{2} \mid t \in \mathbb{Z}\}$. -/
theorem isMaxOn_abs_derivDiscrepancy_univ_iff (x : ℝ) :
    IsMaxOn (fun y ↦ |derivDiscrepancy y|) univ x ↔
      ∃ t : ℤ, x = t * Real.pi + Real.pi / 2 := by
  constructor
  · intro hmax
    have hge : |derivDiscrepancy (Real.pi / 2)| ≤ |derivDiscrepancy x| :=
      hmax (mem_univ (Real.pi / 2))
    have heq_abs : |derivDiscrepancy x| = |derivDiscrepancy (Real.pi / 2)| :=
      le_antisymm (abs_derivDiscrepancy_le_pi_div_two x) hge
    rw [abs_of_pos derivDiscrepancy_pi_div_two_pos] at heq_abs
    have hdx_pos : 0 ≤ derivDiscrepancy x := by
      by_contra hneg
      push Not at hneg
      have habs_neg : |derivDiscrepancy x| = -derivDiscrepancy x := abs_of_neg hneg
      have hlo := derivDiscrepancy_ge_zero x
      have hlt := abs_derivDiscrepancy_zero_lt_pi_div_two
      rw [abs_of_neg derivDiscrepancy_zero_neg, abs_of_pos derivDiscrepancy_pi_div_two_pos] at hlt
      linarith
    rw [abs_of_nonneg hdx_pos] at heq_abs
    have hpsi_eq : Real.cos x ^ 2 * sinResidualKernel (Real.cos x ^ 2) =
        0 * sinResidualKernel 0 := by
      rw [derivDiscrepancy_eq, derivDiscrepancy_pi_div_two] at heq_abs
      linarith
    have hsq0 : Real.cos x ^ 2 = 0 :=
      strictAntiOn_mul_sinResidualKernel.injOn (cos_sq_mem_Icc x) ⟨le_rfl, zero_le_one⟩ hpsi_eq
    have hcos0 : Real.cos x = 0 := sq_eq_zero_iff.mp hsq0
    obtain ⟨t, ht⟩ := Real.cos_eq_zero_iff.mp hcos0
    exact ⟨t, by linarith⟩
  · rintro ⟨t, rfl⟩ y _
    change |derivDiscrepancy y| ≤ |derivDiscrepancy (t * Real.pi + Real.pi / 2)|
    rw [derivDiscrepancy_int_mul_pi_add_pi_div_two, ← derivDiscrepancy_pi_div_two]
    exact abs_derivDiscrepancy_le_pi_div_two y

/-- Every global maximum point of $|\Delta(x)|$ belongs to the half-period lattice
$D = \{t \frac{\pi}{2} \mid t \in \mathbb{Z}\}$. -/
theorem mem_D_of_isMaxOn_abs_derivDiscrepancy {x : ℝ}
    (hx : IsMaxOn (fun y ↦ |derivDiscrepancy y|) univ x) :
    ∃ t : ℤ, x = t * (Real.pi / 2) := by
  obtain ⟨k, rfl⟩ := (isMaxOn_abs_derivDiscrepancy_univ_iff x).mp hx
  exact ⟨2 * k + 1, by push_cast; ring⟩

/-- Punctured limit $\lim_{x \to 0,\, x \neq 0} \frac{\cos(x)\sin(\cos(x)) - \sin(1)}{\sin^2(x)} =
-(\cos(1) + \sin(1)) / 2$. -/
theorem tendsto_cos_mul_sin_cos_sub_sin_one_div_sin_sq :
    Tendsto (fun x ↦ (Real.cos x * Real.sin (Real.cos x) - Real.sin 1) / Real.sin x ^ 2)
      (𝓝[≠] 0) (𝓝 (-(Real.cos 1 + Real.sin 1) / 2)) := by
  have hcont : Continuous (fun x ↦ deriv periodicPart x - Real.cos (Real.cos x)) := by
    have hd_cont : Continuous (deriv periodicPart) := by
      rw [funext deriv_periodicPart]
      exact (Real.continuous_cos.comp Real.continuous_cos).sub continuous_const |>.sub
        ((Real.continuous_cos.pow 2).mul
          (contDiff_sinResidualKernel.continuous.comp (Real.continuous_cos.pow 2)))
    exact hd_cont.sub (Real.continuous_cos.comp Real.continuous_cos)
  have hval : deriv periodicPart 0 - Real.cos (Real.cos 0) = -(Real.cos 1 + Real.sin 1) / 2 := by
    rw [deriv_periodicPart_zero, Real.cos_zero]
    ring
  have htend : Tendsto (fun x ↦ deriv periodicPart x - Real.cos (Real.cos x))
      (𝓝[≠] 0) (𝓝 (-(Real.cos 1 + Real.sin 1) / 2)) :=
    hval ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine htend.congr' (eventually_nhdsWithin_iff.mpr ?_)
  filter_upwards [Ioo_mem_nhds (show -(Real.pi / 2) < 0 by linarith [Real.pi_pos])
    (half_pos Real.pi_pos)] with x hxIoo hxne
  have hsin_ne : Real.sin x ≠ 0 := by
    intro h0
    have hinj := Real.strictMonoOn_sin.injOn ⟨hxIoo.1.le, hxIoo.2.le⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (h0.trans Real.sin_zero.symm)
    exact hxne hinj
  rw [deriv_periodicPart_eq_div_sin_sq hsin_ne]
  ring

/-- Scaling constant $k_a = \frac{2(\cos(1) - J_0(1))}{\cos(1) - \sin(1)}$ matching derivatives on
$D_a = \{t \pi \mid t \in \mathbb{Z}\}$. -/
noncomputable def scaleKa : ℝ :=
  2 * (Real.cos 1 - Real.besselJ 0 1) / (Real.cos 1 - Real.sin 1)

theorem scaleKa_def :
    scaleKa = 2 * (Real.cos 1 - Real.besselJ 0 1) / (Real.cos 1 - Real.sin 1) := rfl

/-- Scaling constant $k_b = \frac{1 - J_0(1)}{1 - \sin(1)}$ matching derivatives on
$D_b = \{t \pi + \frac{\pi}{2} \mid t \in \mathbb{Z}\}$. -/
noncomputable def scaleKb : ℝ :=
  (1 - Real.besselJ 0 1) / (1 - Real.sin 1)

theorem scaleKb_def : scaleKb = (1 - Real.besselJ 0 1) / (1 - Real.sin 1) := rfl

/-- Averaged periodic scaling constant $k = (k_a + k_b) / 2$. -/
noncomputable def scaleK : ℝ :=
  (scaleKa + scaleKb) / 2

theorem scaleK_def : scaleK = (scaleKa + scaleKb) / 2 := rfl

/-- Explicit closed-form formula
$k = \frac{1}{2}\left(\frac{2(\cos(1) - J_0(1))}{\cos(1) - \sin(1)} +
\frac{1 - J_0(1)}{1 - \sin(1)}\right)$. -/
theorem scaleK_eq_formula :
    scaleK = (1 / 2) * (2 * (Real.cos 1 - Real.besselJ 0 1) / (Real.cos 1 - Real.sin 1) +
      (1 - Real.besselJ 0 1) / (1 - Real.sin 1)) := by
  rw [scaleK_def, scaleKa_def, scaleKb_def]
  ring

/-- Scaled periodic component $P(x) = k \tilde{P}(x)$. -/
noncomputable def periodicCorrected (x : ℝ) : ℝ :=
  scaleK * periodicPart x

theorem periodicCorrected_def (x : ℝ) : periodicCorrected x = scaleK * periodicPart x := rfl

@[simp]
theorem periodicCorrected_zero : periodicCorrected 0 = 0 := by
  rw [periodicCorrected_def, periodicPart_zero, mul_zero]

/-- Oddness of $P(x) = k \tilde{P}(x)$. -/
theorem periodicCorrected_neg (x : ℝ) : periodicCorrected (-x) = -periodicCorrected x := by
  rw [periodicCorrected_def, periodicCorrected_def, periodicPart_neg, mul_neg]

/-- $\pi$-periodicity of $P(x) = k \tilde{P}(x)$. -/
theorem periodic_periodicCorrected_pi : Function.Periodic periodicCorrected Real.pi := fun x ↦ by
  rw [periodicCorrected_def, periodicCorrected_def, periodic_periodicPart_pi x]

/-- Smoothness ($C^\infty$) of $P(x) = k \tilde{P}(x)$ on $\mathbb{R}$. -/
theorem contDiff_periodicCorrected : ContDiff ℝ ∞ periodicCorrected := by
  rw [funext periodicCorrected_def]
  exact contDiff_const.mul contDiff_periodicPart

/-- First complete approximation $C_1(x) = P(x) + L(x) = k \tilde{P}(x) + J_0(1) x$. -/
noncomputable def approxFirst (x : ℝ) : ℝ :=
  periodicCorrected x + linearPart x

theorem approxFirst_def (x : ℝ) : approxFirst x = periodicCorrected x + linearPart x := rfl

/-- Decomposition $C_1(x) = k \tilde{P}(x) + L(x)$. -/
theorem approxFirst_eq_scaleK_mul_periodicPart_add_linearPart (x : ℝ) :
    approxFirst x = scaleK * periodicPart x + linearPart x := by
  rw [approxFirst_def, periodicCorrected_def]

/-- Explicit closed-form formula
$C_1(x) = k (-\sin(\cos(x)) / \sin(x) + \sin(1) \cot(x)) + J_0(1) x$. -/
theorem approxFirst_eq_formula (x : ℝ) :
    approxFirst x =
      scaleK * (-Real.sin (Real.cos x) / Real.sin x + Real.sin 1 * Real.cot x) +
        Real.besselJ 0 1 * x := by
  rw [approxFirst_def, periodicCorrected_def, periodicPart_def, linearPart_def]

@[simp]
theorem approxFirst_zero : approxFirst 0 = 0 := by
  rw [approxFirst_def, periodicCorrected_zero, linearPart_zero, add_zero]

/-- Oddness of $C_1(x)$: $C_1(-x) = -C_1(x)$ for all $x \in \mathbb{R}$. -/
theorem approxFirst_neg (x : ℝ) : approxFirst (-x) = -approxFirst x := by
  rw [approxFirst_def, approxFirst_def, periodicCorrected_neg, linearPart_neg]
  ring

/-- Smoothness ($C^\infty$) of $C_1(x)$ on all of $\mathbb{R}$. -/
theorem contDiff_approxFirst : ContDiff ℝ ∞ approxFirst := by
  rw [funext approxFirst_def]
  exact contDiff_periodicCorrected.add contDiff_linearPart

/-- Global derivative identity $C_1'(x) = k \tilde{P}'(x) + J_0(1)$ for all $x \in \mathbb{R}$. -/
theorem hasDerivAt_approxFirst (x : ℝ) :
    HasDerivAt approxFirst (scaleK * deriv periodicPart x + Real.besselJ 0 1) x := by
  rw [funext approxFirst_eq_scaleK_mul_periodicPart_add_linearPart]
  exact (((hasDerivAt_periodicPart x).deriv ▸ (hasDerivAt_periodicPart x).const_mul scaleK)).add
    (hasDerivAt_linearPart x)

/-- Pointwise `deriv` formula $C_1'(x) = k \tilde{P}'(x) + J_0(1)$. -/
theorem deriv_approxFirst (x : ℝ) :
    deriv approxFirst x = scaleK * deriv periodicPart x + Real.besselJ 0 1 :=
  (hasDerivAt_approxFirst x).deriv

private lemma cos_one_sub_sin_one_neg : Real.cos 1 - Real.sin 1 < 0 := by
  linarith [cos_one_lt, sin_one_gt]

private lemma one_sub_sin_one_pos : 0 < 1 - Real.sin 1 := by
  linarith [sin_one_lt]

/-- Limit-equation characterization of $k_a$ at $x = 0$: if $L$ is the punctured limit of
$(\cos(x)\sin(\cos(x)) - \sin(1)) / \sin^2(x)$ at $0$, then
$\cos(\cos(0)) = k \cos(\cos(0)) + k L + J_0(1)$ holds if and only if $k = k_a$. -/
theorem scaleKa_limit_eq_iff {k L : ℝ}
    (hL : Tendsto (fun x ↦ (Real.cos x * Real.sin (Real.cos x) - Real.sin 1) / Real.sin x ^ 2)
      (𝓝[≠] 0) (𝓝 L)) :
    Real.cos (Real.cos 0) = k * Real.cos (Real.cos 0) + k * L + Real.besselJ 0 1 ↔
      k = scaleKa := by
  have hLeq : L = -(Real.cos 1 + Real.sin 1) / 2 :=
    tendsto_nhds_unique hL tendsto_cos_mul_sin_cos_sub_sin_one_div_sin_sq
  have hden : Real.cos 1 - Real.sin 1 ≠ 0 := cos_one_sub_sin_one_neg.ne
  rw [hLeq, Real.cos_zero, scaleKa_def]
  constructor
  · intro hk
    rw [eq_div_iff hden]
    linarith
  · rintro rfl
    field_simp [hden]
    ring

/-- Derivative-matching characterization of $k_a$ on $D_a = \{t \pi \mid t \in \mathbb{Z}\}$:
$(k \tilde{P} + L)'(t \pi) = \cos(\cos(t \pi))$ holds if and only if $k = k_a$. -/
theorem deriv_scale_periodicPart_add_linearPart_eq_at_int_mul_pi (k : ℝ) (t : ℤ) :
    deriv (fun x ↦ k * periodicPart x + linearPart x) (t * Real.pi) =
      Real.cos (Real.cos (t * Real.pi)) ↔ k = scaleKa := by
  have hd : HasDerivAt (fun x ↦ k * periodicPart x + linearPart x)
      (k * deriv periodicPart (t * Real.pi) + Real.besselJ 0 1) (t * Real.pi) :=
    (((hasDerivAt_periodicPart (t * Real.pi)).deriv ▸
      (hasDerivAt_periodicPart (t * Real.pi)).const_mul k)).add
      (hasDerivAt_linearPart (t * Real.pi))
  have hcos_t : Real.cos (Real.cos (t * Real.pi)) = Real.cos 1 := by
    have hp := periodic_cosCos_pi.int_mul t 0
    rw [zero_add, cosCos_def, cosCos_def, Real.cos_zero] at hp
    exact hp
  have hcos_sq : Real.cos (t * Real.pi) ^ 2 = 1 := by
    have hsq := Real.sin_sq_add_cos_sq (t * Real.pi)
    rw [Real.sin_int_mul_pi] at hsq
    linarith
  have hdp : deriv periodicPart (t * Real.pi) = (Real.cos 1 - Real.sin 1) / 2 := by
    rw [deriv_periodicPart, hcos_t, hcos_sq, one_mul, sinResidualKernel_one]
    ring
  have hden : Real.cos 1 - Real.sin 1 ≠ 0 := cos_one_sub_sin_one_neg.ne
  rw [hd.deriv, hdp, hcos_t, scaleKa_def]
  constructor
  · intro hk
    rw [eq_div_iff hden]
    linarith
  · rintro rfl
    field_simp [hden]
    ring

/-- Explicit evaluation characterization of $k_b$ at $x = \pi / 2 \in D_b$:
$\cos(\cos(\pi / 2)) = k \cos(\cos(\pi / 2)) + k \frac{\cos(\pi / 2)\sin(\cos(\pi / 2)) -
\sin(1)}{\sin^2(\pi / 2)} + J_0(1)$ holds if and only if $k = k_b$. -/
theorem scaleKb_pi_div_two_eq_iff (k : ℝ) :
    Real.cos (Real.cos (Real.pi / 2)) =
      k * Real.cos (Real.cos (Real.pi / 2)) +
        k * ((Real.cos (Real.pi / 2) * Real.sin (Real.cos (Real.pi / 2)) - Real.sin 1) /
          Real.sin (Real.pi / 2) ^ 2) +
        Real.besselJ 0 1 ↔
      k = scaleKb := by
  have hden : 1 - Real.sin 1 ≠ 0 := one_sub_sin_one_pos.ne'
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, scaleKb_def]
  constructor
  · intro hk
    rw [eq_div_iff hden]
    linarith
  · rintro rfl
    field_simp [hden]
    ring

/-- Derivative-matching characterization of $k_b$ on
$D_b = \{t \pi + \frac{\pi}{2} \mid t \in \mathbb{Z}\}$:
$(k \tilde{P} + L)'(t \pi + \pi / 2) = \cos(\cos(t \pi + \pi / 2))$ holds if and only if
$k = k_b$. -/
theorem deriv_scale_periodicPart_add_linearPart_eq_at_int_mul_pi_add_half (k : ℝ) (t : ℤ) :
    deriv (fun x ↦ k * periodicPart x + linearPart x) (t * Real.pi + Real.pi / 2) =
      Real.cos (Real.cos (t * Real.pi + Real.pi / 2)) ↔ k = scaleKb := by
  let x₀ : ℝ := t * Real.pi + Real.pi / 2
  have hd : HasDerivAt (fun x ↦ k * periodicPart x + linearPart x)
      (k * deriv periodicPart x₀ + Real.besselJ 0 1) x₀ :=
    (((hasDerivAt_periodicPart x₀).deriv ▸ (hasDerivAt_periodicPart x₀).const_mul k)).add
      (hasDerivAt_linearPart x₀)
  have hcos0 : Real.cos x₀ = 0 := Real.cos_eq_zero_iff.mpr ⟨t, by dsimp only [x₀]; ring⟩
  have hdp : deriv periodicPart x₀ = 1 - Real.sin 1 := by
    rw [deriv_periodicPart, hcos0, Real.cos_zero]
    ring
  have hden : 1 - Real.sin 1 ≠ 0 := one_sub_sin_one_pos.ne'
  change deriv (fun x ↦ k * periodicPart x + linearPart x) x₀ = Real.cos (Real.cos x₀) ↔ k = scaleKb
  rw [hd.deriv, hdp, hcos0, Real.cos_zero, scaleKb_def]
  constructor
  · intro hk
    rw [eq_div_iff hden]
    linarith
  · rintro rfl
    field_simp [hden]
    ring

/-- Strict rational lower bound $1493482 / 1000000 < k_a$. -/
theorem scaleKa_gt : (1493482 : ℝ) / 1000000 < scaleKa := by
  have hpos : 0 < Real.sin 1 - Real.cos 1 := by linarith [cos_one_sub_sin_one_neg]
  have heq : scaleKa = 2 * (Real.besselJ 0 1 - Real.cos 1) / (Real.sin 1 - Real.cos 1) := by
    rw [scaleKa_def]
    have hden1 : Real.cos 1 - Real.sin 1 ≠ 0 := cos_one_sub_sin_one_neg.ne
    have hden2 : Real.sin 1 - Real.cos 1 ≠ 0 := hpos.ne'
    field_simp [hden1, hden2]
    ring
  rw [heq, lt_div_iff₀ hpos]
  linarith [sin_one_lt, cos_one_lt, besselJ_zero_one_gt]

/-- Strict rational upper bound $k_a < 1493487 / 1000000$. -/
theorem scaleKa_lt : scaleKa < (1493487 : ℝ) / 1000000 := by
  have hpos : 0 < Real.sin 1 - Real.cos 1 := by linarith [cos_one_sub_sin_one_neg]
  have heq : scaleKa = 2 * (Real.besselJ 0 1 - Real.cos 1) / (Real.sin 1 - Real.cos 1) := by
    rw [scaleKa_def]
    have hden1 : Real.cos 1 - Real.sin 1 ≠ 0 := cos_one_sub_sin_one_neg.ne
    have hden2 : Real.sin 1 - Real.cos 1 ≠ 0 := hpos.ne'
    field_simp [hden1, hden2]
    ring
  rw [heq, div_lt_iff₀ hpos]
  linarith [sin_one_gt, cos_one_gt, besselJ_zero_one_lt]

/-- Strict rational lower bound $1481131 / 1000000 < k_b$. -/
theorem scaleKb_gt : (1481131 : ℝ) / 1000000 < scaleKb := by
  rw [scaleKb_def, lt_div_iff₀ one_sub_sin_one_pos]
  linarith [sin_one_gt, besselJ_zero_one_lt]

/-- Strict rational upper bound $k_b < 1481132 / 1000000$. -/
theorem scaleKb_lt : scaleKb < (1481132 : ℝ) / 1000000 := by
  rw [scaleKb_def, div_lt_iff₀ one_sub_sin_one_pos]
  linarith [sin_one_lt, besselJ_zero_one_gt]

/-- Strict ordering $k_b < k_a$ between the extremal scaling constants. -/
theorem scaleKb_lt_scaleKa : scaleKb < scaleKa := by
  linarith [scaleKb_lt, scaleKa_gt]

/-- Strict rational lower bound $1235 / 100000 < k_a - k_b$. -/
theorem scaleKa_sub_scaleKb_gt : (1235 : ℝ) / 100000 < scaleKa - scaleKb := by
  linarith [scaleKa_gt, scaleKb_lt]

/-- Strict rational upper bound $k_a - k_b < 12356 / 1000000$. -/
theorem scaleKa_sub_scaleKb_lt : scaleKa - scaleKb < (12356 : ℝ) / 1000000 := by
  linarith [scaleKa_lt, scaleKb_gt]

/-- Strict rational lower bound $2974613 / 2000000 < k$. -/
theorem scaleK_gt : (2974613 : ℝ) / 2000000 < scaleK := by
  rw [scaleK_def]
  linarith [scaleKa_gt, scaleKb_gt]

/-- Strict rational upper bound $k < 2974619 / 2000000$. -/
theorem scaleK_lt : scaleK < (2974619 : ℝ) / 2000000 := by
  rw [scaleK_def]
  linarith [scaleKa_lt, scaleKb_lt]

/-- Strict ordering $k_b < k$ for the midpoint scaling constant $k = (k_a + k_b) / 2$. -/
theorem scaleKb_lt_scaleK : scaleKb < scaleK := by
  rw [scaleK_def]
  linarith [scaleKb_lt_scaleKa]

/-- Strict ordering $k < k_a$ for the midpoint scaling constant $k = (k_a + k_b) / 2$. -/
theorem scaleK_lt_scaleKa : scaleK < scaleKa := by
  rw [scaleK_def]
  linarith [scaleKb_lt_scaleKa]

end Papers.arxiv_2401_08080
