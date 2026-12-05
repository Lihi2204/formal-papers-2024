module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Chikmagalur, Bassam Bamieh, "An
   Implicit Function Method for Computing the Stability Boundaries of Hill's Equation",
   arXiv:2408.08390, https://arxiv.org/abs/2408.08390v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Karthik Chikmagalur and Bassam Bamieh,
"An Implicit Function Method for Computing the Stability Boundaries of Hill's Equation",
arXiv:2408.08390 (v1), https://arxiv.org/abs/2408.08390v1. Original paper copyright (c) 2024
Karthik Chikmagalur and Bassam Bamieh, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2408_08390/README.md.
-/

public import Papers.arxiv_2408_08390.ContourExistence
public import Papers.arxiv_2408_08390.HillSensitivity

/-!
# Stability Boundary Differential Equations and Non-Degenerate $n = 0$ Boundary

This module formalizes the specialization of `ImplicitContour` and `ContourExistence` to the
monodromy trace map $f(a, \epsilon) = \mathrm{Tr}\{\Theta(2\pi, 0; a, \epsilon)\}$ (Section 3.2,
`\label{sec:hill-equation-stability-details}` and Section 4).

Identifying the coordinate partial derivatives of $f$ with the traces of
$\frac{\partial \Theta}{\partial a}(2\pi, 0; a, \epsilon)$ and
$\frac{\partial \Theta}{\partial \epsilon}(2\pi, 0; a, \epsilon)$ yields the primary boundary
differential equation
$\frac{\mathrm{d}a}{\mathrm{d}\epsilon} =
-\mathrm{Tr}[\frac{\partial \Theta}{\partial \epsilon}(2\pi, 0; a, \epsilon)] /
\mathrm{Tr}[\frac{\partial \Theta}{\partial a}(2\pi, 0; a, \epsilon)]$
and its reciprocal counterpart $\frac{\mathrm{d}\epsilon}{\mathrm{d}a}$. At $(0, 0)$,
$\mathrm{Tr}[\frac{\partial \Theta}{\partial a}(2\pi, 0; 0, 0)] = -4\pi^2 \ne 0$, giving a unique
local $C^1$ stability boundary curve $a(\epsilon)$ through $(0, 0)$ (with zero initial slope when
$p$ has zero mean).

## Main declarations

* `hillTraceMap`, `contDiff_hillTraceMap`, `partialA_hillTraceMap`, `partialEps_hillTraceMap`,
  `hillBoundarySlopeA`, `hillBoundarySlopeEps`, `contourSlopeA_hillTraceMap`,
  `contourSlopeEps_hillTraceMap`, `hillBoundarySlopeA_mul_hillBoundarySlopeEps`: monodromy trace
  map, sensitivity-trace partial derivatives, and primary/reciprocal boundary slope fields.
* `hill_boundary_ode_of_level_curveA`, `hill_boundary_ode_of_level_curveEps`,
  `trace_hillMonodromy_eq_of_boundary_odeA`, `abs_trace_hillMonodromy_eq_two_of_boundary_odeA`,
  `trace_hillMonodromy_eq_of_boundary_odeA_punctured`,
  `abs_trace_hillMonodromy_eq_two_of_boundary_odeA_nat_sq_div_four`,
  `abs_trace_hillMonodromy_eq_two_of_boundary_odeA_zero`,
  `trace_hillMonodromy_eq_of_boundary_odeEps`, `abs_trace_hillMonodromy_eq_two_of_boundary_odeEps`,
  `exists_isOpen_contDiffOn_hillBoundaryA`, `exists_isOpen_contDiffOn_hillBoundaryEps`,
  `trace_hillSensitivityA_eq_zero_of_isLocalExtr_level_curveEps`: implicit ODE characterization,
  $c$-independent trace conservation, local $C^1$ existence, and vanishing of
  $\mathrm{Tr}[\partial_a \Theta(2\pi, 0)]$ at extremal forcing-amplitude points.
* `trace_hillSensitivityA_zero_zero`, `trace_hillSensitivityEps_zero_zero`,
  `exists_isOpen_contDiffOn_hillBoundary_zero`: closed-form sensitivity traces at $(0, 0)$ and
  existence and local uniqueness of the $C^1$ stability boundary through $(0, 0)$.

## Source correspondence

* Source file: `stability_plot_method.tex`.
* `\label{sec:hill-equation-stability-details}`, `\label{fig:solution-algorithm-step}`:
  `hillTraceMap`, `partialA_hillTraceMap`, `partialEps_hillTraceMap`, `hillBoundarySlopeA`,
  `contourSlopeA_hillTraceMap`, `hill_boundary_ode_of_level_curveA`,
  `trace_hillMonodromy_eq_of_boundary_odeA`, `abs_trace_hillMonodromy_eq_two_of_boundary_odeA`,
  `trace_hillMonodromy_eq_of_boundary_odeA_punctured`,
  `abs_trace_hillMonodromy_eq_two_of_boundary_odeA_nat_sq_div_four`,
  `abs_trace_hillMonodromy_eq_two_of_boundary_odeA_zero`,
  `exists_isOpen_contDiffOn_hillBoundaryA`, `trace_hillSensitivityA_zero_zero`,
  `trace_hillSensitivityEps_zero_zero`, `exists_isOpen_contDiffOn_hillBoundary_zero`.
* `\label{fig:plot-boundaries-explanation}` (line 288) and `\label{sec:numerical-considerations}`
  (lines 301–305): `hillBoundarySlopeEps`, `contourSlopeEps_hillTraceMap`,
  `hillBoundarySlopeA_mul_hillBoundarySlopeEps`, `hill_boundary_ode_of_level_curveEps`,
  `trace_hillMonodromy_eq_of_boundary_odeEps`, `exists_isOpen_contDiffOn_hillBoundaryEps`,
  `trace_hillSensitivityA_eq_zero_of_isLocalExtr_level_curveEps`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_08390

open Filter Set intervalIntegral
open scoped ContDiff Matrix Matrix.Norms.Operator Topology

/-! ### 1. Monodromy Trace Map and Sensitivity-Trace Boundary Slope Fields -/

/-- Scalar monodromy trace map $f(a, \epsilon) = \mathrm{Tr}\{\Theta(2\pi, 0; a, \epsilon)\}$ on
the $(a, \epsilon)$ parameter plane whose contours $|f(a, \epsilon)| = 2$ define the stability
boundaries of Hill's equation. -/
noncomputable def hillTraceMap (p : ℝ → ℝ) (q : ℝ × ℝ) : ℝ := (hillMonodromy p q.1 q.2).trace

/-- Unfolded definition of `hillTraceMap` on `q : ℝ × ℝ`. -/
theorem hillTraceMap_def (p : ℝ → ℝ) (q : ℝ × ℝ) :
    hillTraceMap p q = (hillMonodromy p q.1 q.2).trace := by rfl

@[simp, grind =]
theorem hillTraceMap_apply (p : ℝ → ℝ) (a ε : ℝ) :
    hillTraceMap p (a, ε) = (hillMonodromy p a ε).trace := by rfl

/-- Joint $C^1$ regularity of `hillTraceMap p` on $\mathbb{R}^2$ for continuous `p`. -/
theorem contDiff_hillTraceMap {p : ℝ → ℝ} (hp : Continuous p) : ContDiff ℝ 1 (hillTraceMap p) :=
  contDiff_trace_hillMonodromy hp

/-- Differentiability of `hillTraceMap p` at `q : ℝ × ℝ` for continuous `p`. -/
theorem differentiableAt_hillTraceMap {p : ℝ → ℝ} (hp : Continuous p) (q : ℝ × ℝ) :
    DifferentiableAt ℝ (hillTraceMap p) q :=
  ((contDiff_hillTraceMap hp).differentiable one_ne_zero).differentiableAt

/-- Partial derivative of `hillTraceMap p` with respect to $a$ equals the trace of
$\frac{\partial \Theta}{\partial a}(2\pi, 0; a, \epsilon)$. -/
theorem partialA_hillTraceMap {p : ℝ → ℝ} (hp : Continuous p) (a ε : ℝ) :
    partialA (hillTraceMap p) (a, ε) = (hillSensitivityA p (2 * Real.pi) a ε).trace := by
  rw [partialA_apply]; simp only [hillTraceMap_apply]
  exact deriv_trace_hillMonodromy_a hp a ε

/-- Partial derivative of `hillTraceMap p` with respect to $\epsilon$ equals the trace of
$\frac{\partial \Theta}{\partial \epsilon}(2\pi, 0; a, \epsilon)$. -/
theorem partialEps_hillTraceMap {p : ℝ → ℝ} (hp : Continuous p) (a ε : ℝ) :
    partialEps (hillTraceMap p) (a, ε) = (hillSensitivityEps p (2 * Real.pi) a ε).trace := by
  rw [partialEps_apply]; simp only [hillTraceMap_apply]
  exact deriv_trace_hillMonodromy_eps hp a ε

/-- Primary stability-boundary slope field
$-\mathrm{Tr}[\frac{\partial \Theta}{\partial \epsilon}(2\pi, 0; a, \epsilon)] /
\mathrm{Tr}[\frac{\partial \Theta}{\partial a}(2\pi, 0; a, \epsilon)]$ governing curves
$a(\epsilon)$ of constant monodromy trace. -/
noncomputable def hillBoundarySlopeA (p : ℝ → ℝ) (a ε : ℝ) : ℝ :=
  -(hillSensitivityEps p (2 * Real.pi) a ε).trace / (hillSensitivityA p (2 * Real.pi) a ε).trace

/-- Unfolded formula for `hillBoundarySlopeA`. -/
theorem hillBoundarySlopeA_def (p : ℝ → ℝ) (a ε : ℝ) :
    hillBoundarySlopeA p a ε = -(hillSensitivityEps p (2 * Real.pi) a ε).trace /
      (hillSensitivityA p (2 * Real.pi) a ε).trace := by rfl

/-- Reciprocal stability-boundary slope field
$-\mathrm{Tr}[\frac{\partial \Theta}{\partial a}(2\pi, 0; a, \epsilon)] /
\mathrm{Tr}[\frac{\partial \Theta}{\partial \epsilon}(2\pi, 0; a, \epsilon)]$ governing curves
$\epsilon(a)$ where $\mathrm{Tr}[\frac{\partial \Theta}{\partial a}(2\pi, 0; a, \epsilon)]$
vanishes or becomes small. -/
noncomputable def hillBoundarySlopeEps (p : ℝ → ℝ) (a ε : ℝ) : ℝ :=
  -(hillSensitivityA p (2 * Real.pi) a ε).trace / (hillSensitivityEps p (2 * Real.pi) a ε).trace

/-- Unfolded formula for `hillBoundarySlopeEps`. -/
theorem hillBoundarySlopeEps_def (p : ℝ → ℝ) (a ε : ℝ) :
    hillBoundarySlopeEps p a ε = -(hillSensitivityA p (2 * Real.pi) a ε).trace /
      (hillSensitivityEps p (2 * Real.pi) a ε).trace := by rfl

/-- Primary contour slope of `hillTraceMap p` equals `hillBoundarySlopeA p a ε`. -/
theorem contourSlopeA_hillTraceMap {p : ℝ → ℝ} (hp : Continuous p) (a ε : ℝ) :
    contourSlopeA (hillTraceMap p) a ε = hillBoundarySlopeA p a ε := by
  rw [contourSlopeA_def, partialA_hillTraceMap hp, partialEps_hillTraceMap hp,
    hillBoundarySlopeA_def]

/-- Reciprocal contour slope of `hillTraceMap p` equals `hillBoundarySlopeEps p a ε`. -/
theorem contourSlopeEps_hillTraceMap {p : ℝ → ℝ} (hp : Continuous p) (a ε : ℝ) :
    contourSlopeEps (hillTraceMap p) a ε = hillBoundarySlopeEps p a ε := by
  rw [contourSlopeEps_def, partialA_hillTraceMap hp, partialEps_hillTraceMap hp,
    hillBoundarySlopeEps_def]

/-- When both monodromy sensitivity traces are nonzero at `(a, ε)`, the primary and reciprocal
stability-boundary slopes multiply to `1`. -/
theorem hillBoundarySlopeA_mul_hillBoundarySlopeEps {p : ℝ → ℝ} {a ε : ℝ}
    (hpa : (hillSensitivityA p (2 * Real.pi) a ε).trace ≠ 0)
    (hpe : (hillSensitivityEps p (2 * Real.pi) a ε).trace ≠ 0) :
    hillBoundarySlopeA p a ε * hillBoundarySlopeEps p a ε = 1 := by
  rw [hillBoundarySlopeA_def, hillBoundarySlopeEps_def]; field_simp

/-- Multiplicative-inverse relation between `hillBoundarySlopeEps` and `hillBoundarySlopeA`. -/
theorem hillBoundarySlopeEps_eq_inv_hillBoundarySlopeA {p : ℝ → ℝ} {a ε : ℝ}
    (hpa : (hillSensitivityA p (2 * Real.pi) a ε).trace ≠ 0)
    (hpe : (hillSensitivityEps p (2 * Real.pi) a ε).trace ≠ 0) :
    hillBoundarySlopeEps p a ε = (hillBoundarySlopeA p a ε)⁻¹ :=
  eq_inv_of_mul_eq_one_right (hillBoundarySlopeA_mul_hillBoundarySlopeEps hpa hpe)

/-! ### 2. Stability-Boundary ODE Characterization, Level Conservation, and Local $C^1$ Curves -/

/-- Forward stability-boundary ODE along any constant-trace curve `(hillMonodromy p (a s) s).trace
= c` where $\mathrm{Tr}[\frac{\partial \Theta}{\partial a}(2\pi, 0; a(\epsilon), \epsilon)] \ne 0$.
-/
theorem hill_boundary_ode_of_level_curveA {p : ℝ → ℝ} (hp : Continuous p) {a : ℝ → ℝ}
    {ε a' c : ℝ} (hlevel : ∀ᶠ s in 𝓝 ε, (hillMonodromy p (a s) s).trace = c)
    (ha : HasDerivAt a a' ε) (hpa : (hillSensitivityA p (2 * Real.pi) (a ε) ε).trace ≠ 0) :
    a' = hillBoundarySlopeA p (a ε) ε ∧ HasDerivAt a (hillBoundarySlopeA p (a ε) ε) ε := by
  have hlevel' : ∀ᶠ s in 𝓝 ε, hillTraceMap p (a s, s) = c := by
    simpa only [hillTraceMap_apply] using hlevel
  have hpa' : partialA (hillTraceMap p) (a ε, ε) ≠ 0 := by
    rwa [partialA_hillTraceMap hp]
  simpa only [contourSlopeA_hillTraceMap hp] using contour_ode_of_level_curveA
    hlevel' (differentiableAt_hillTraceMap hp (a ε, ε)) ha hpa'

/-- Forward reciprocal stability-boundary ODE along any constant-trace curve
`(hillMonodromy p s (ε s)).trace = c` where
$\mathrm{Tr}[\frac{\partial \Theta}{\partial \epsilon}(2\pi, 0; a, \epsilon(a))] \ne 0$. -/
theorem hill_boundary_ode_of_level_curveEps {p : ℝ → ℝ} (hp : Continuous p) {ε : ℝ → ℝ}
    {a ε' c : ℝ} (hlevel : ∀ᶠ s in 𝓝 a, (hillMonodromy p s (ε s)).trace = c)
    (hε : HasDerivAt ε ε' a) (hpe : (hillSensitivityEps p (2 * Real.pi) a (ε a)).trace ≠ 0) :
    ε' = hillBoundarySlopeEps p a (ε a) ∧ HasDerivAt ε (hillBoundarySlopeEps p a (ε a)) a := by
  have hlevel' : ∀ᶠ s in 𝓝 a, hillTraceMap p (s, ε s) = c := by
    simpa only [hillTraceMap_apply] using hlevel
  have hpe' : partialEps (hillTraceMap p) (a, ε a) ≠ 0 := by
    rwa [partialEps_hillTraceMap hp]
  simpa only [contourSlopeEps_hillTraceMap hp] using contour_ode_of_level_curveEps
    hlevel' (differentiableAt_hillTraceMap hp (a, ε a)) hε hpe'

/-- Converse $c$-independent monodromy-trace conservation along solutions of
`da/dε = hillBoundarySlopeA p (a ε) ε` on an order-connected set `J`. -/
theorem trace_hillMonodromy_eq_of_boundary_odeA {p : ℝ → ℝ} (hp : Continuous p) {J : Set ℝ}
    {a : ℝ → ℝ} {ε₀ : ℝ} (hJ : J.OrdConnected) (hε₀ : ε₀ ∈ J)
    (hpa : ∀ ε ∈ J, (hillSensitivityA p (2 * Real.pi) (a ε) ε).trace ≠ 0)
    (ha : ∀ ε ∈ J, HasDerivWithinAt a (hillBoundarySlopeA p (a ε) ε) J ε) :
    ∀ ε ∈ J, (hillMonodromy p (a ε) ε).trace = (hillMonodromy p (a ε₀) ε₀).trace := by
  intro ε hε
  have hpa' : ∀ s ∈ J, partialA (hillTraceMap p) (a s, s) ≠ 0 := fun s hs ↦ by
    rw [partialA_hillTraceMap hp]; exact hpa s hs
  have ha' : ∀ s ∈ J,
      HasDerivWithinAt a (contourSlopeA (hillTraceMap p) (a s) s) J s :=
    fun s hs ↦ by rw [contourSlopeA_hillTraceMap hp]; exact ha s hs
  simpa only [hillTraceMap_apply] using level_eq_of_contour_odeA hJ hε₀
    (fun s _ ↦ differentiableAt_hillTraceMap hp (a s, s)) hpa' ha' ε hε

/-- Stability-boundary invariance `|(hillMonodromy p (a ε) ε).trace| = 2` for solutions of the
primary boundary ODE starting on the stability boundary at `ε₀ ∈ J`. -/
theorem abs_trace_hillMonodromy_eq_two_of_boundary_odeA {p : ℝ → ℝ} (hp : Continuous p)
    {J : Set ℝ} {a : ℝ → ℝ} {ε₀ : ℝ} (hJ : J.OrdConnected) (hε₀ : ε₀ ∈ J)
    (hinit : |(hillMonodromy p (a ε₀) ε₀).trace| = 2)
    (hpa : ∀ ε ∈ J, (hillSensitivityA p (2 * Real.pi) (a ε) ε).trace ≠ 0)
    (ha : ∀ ε ∈ J, HasDerivWithinAt a (hillBoundarySlopeA p (a ε) ε) J ε) :
    ∀ ε ∈ J, |(hillMonodromy p (a ε) ε).trace| = 2 := fun ε hε ↦ by
  rw [trace_hillMonodromy_eq_of_boundary_odeA hp hJ hε₀ hpa ha ε hε, hinit]

/-- Punctured-basepoint monodromy-trace conservation along solutions of
`da/dε = hillBoundarySlopeA p (a ε) ε`: if `J ⊆ ℝ` is order-connected, `ε₀ ∈ J`, `a` is
continuous within `J` at `ε₀`, and on `J \ {ε₀}` the trace sensitivity
`Tr[∂_a Θ(2π, 0; a ε, ε)]` is nonzero and `a` satisfies `da/dε = hillBoundarySlopeA p (a ε) ε`
within `J`, then `(hillMonodromy p (a ε) ε).trace = (hillMonodromy p (a ε₀) ε₀).trace` for all
`ε ∈ J`. -/
theorem trace_hillMonodromy_eq_of_boundary_odeA_punctured {p : ℝ → ℝ} (hp : Continuous p)
    {J : Set ℝ} {a : ℝ → ℝ} {ε₀ : ℝ} (hJ : J.OrdConnected) (hε₀ : ε₀ ∈ J)
    (ha_cont : ContinuousWithinAt a J ε₀)
    (hpa : ∀ ε ∈ J, ε ≠ ε₀ → (hillSensitivityA p (2 * Real.pi) (a ε) ε).trace ≠ 0)
    (ha : ∀ ε ∈ J, ε ≠ ε₀ → HasDerivWithinAt a (hillBoundarySlopeA p (a ε) ε) J ε) :
    ∀ ε ∈ J, (hillMonodromy p (a ε) ε).trace = (hillMonodromy p (a ε₀) ε₀).trace := by
  intro ε hε
  have hf₀ : ContinuousAt (hillTraceMap p) (a ε₀, ε₀) :=
    (contDiff_hillTraceMap hp).continuous.continuousAt
  have hpa' : ∀ s ∈ J, s ≠ ε₀ → partialA (hillTraceMap p) (a s, s) ≠ 0 := fun s hs hne ↦ by
    rw [partialA_hillTraceMap hp]; exact hpa s hs hne
  have ha' : ∀ s ∈ J, s ≠ ε₀ →
      HasDerivWithinAt a (contourSlopeA (hillTraceMap p) (a s) s) J s :=
    fun s hs hne ↦ by rw [contourSlopeA_hillTraceMap hp]; exact ha s hs hne
  simpa only [hillTraceMap_apply] using level_eq_of_contour_odeA_punctured hJ hε₀ hf₀ ha_cont
    (fun s _ _ ↦ differentiableAt_hillTraceMap hp (a s, s)) hpa' ha' ε hε

/-- Punctured-basepoint stability-boundary invariance for primary boundary-ODE curves anchored at
a resonant spring constant `a 0 = (n : ℝ) ^ 2 / 4` (`0 ∈ J`): if `a` is continuous within `J` at
`0`, `Tr[∂_a Θ(2π, 0; a ε, ε)] ≠ 0`, and `da/dε = hillBoundarySlopeA p (a ε) ε` on `J \ {0}`, then
`(hillMonodromy p (a ε) ε).trace = 2 * (-1) ^ n` and `|(hillMonodromy p (a ε) ε).trace| = 2` for
all `ε ∈ J` (including resonant tongues `n ≥ 1` where the trace derivative vanishes at `ε = 0`).
-/
theorem abs_trace_hillMonodromy_eq_two_of_boundary_odeA_nat_sq_div_four {p : ℝ → ℝ}
    (hp : Continuous p) {J : Set ℝ} {a : ℝ → ℝ} {n : ℕ} (hJ : J.OrdConnected) (h0 : (0 : ℝ) ∈ J)
    (ha0 : a 0 = (n : ℝ) ^ 2 / 4) (ha_cont : ContinuousWithinAt a J 0)
    (hpa : ∀ ε ∈ J, ε ≠ 0 → (hillSensitivityA p (2 * Real.pi) (a ε) ε).trace ≠ 0)
    (ha : ∀ ε ∈ J, ε ≠ 0 → HasDerivWithinAt a (hillBoundarySlopeA p (a ε) ε) J ε) :
    ∀ ε ∈ J, (hillMonodromy p (a ε) ε).trace = 2 * (-1 : ℝ) ^ n ∧
      |(hillMonodromy p (a ε) ε).trace| = 2 := fun ε hε ↦ by
  have htr : (hillMonodromy p (a ε) ε).trace = 2 * (-1 : ℝ) ^ n := by
    rw [trace_hillMonodromy_eq_of_boundary_odeA_punctured hp hJ h0 ha_cont hpa ha ε hε, ha0,
      trace_hillMonodromy_nat_sq_div_four]
  exact ⟨htr, by rw [htr, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]⟩

/-- Unpunctured stability-boundary invariance along the `n = 0` boundary curve anchored at
`a 0 = 0` (`0 ∈ J`). -/
theorem abs_trace_hillMonodromy_eq_two_of_boundary_odeA_zero {p : ℝ → ℝ} (hp : Continuous p)
    {J : Set ℝ} {a : ℝ → ℝ} (hJ : J.OrdConnected) (h0 : (0 : ℝ) ∈ J) (ha0 : a 0 = 0)
    (hpa : ∀ ε ∈ J, (hillSensitivityA p (2 * Real.pi) (a ε) ε).trace ≠ 0)
    (ha : ∀ ε ∈ J, HasDerivWithinAt a (hillBoundarySlopeA p (a ε) ε) J ε) :
    ∀ ε ∈ J, (hillMonodromy p (a ε) ε).trace = 2 ∧ |(hillMonodromy p (a ε) ε).trace| = 2 :=
  fun ε hε ↦ by
    have htr : (hillMonodromy p (a ε) ε).trace = 2 := by
      rw [trace_hillMonodromy_eq_of_boundary_odeA hp hJ h0 hpa ha ε hε, ha0]
      simpa using trace_hillMonodromy_nat_sq_div_four p 0
    exact ⟨htr, by rw [htr, abs_of_pos (by norm_num : (0 : ℝ) < 2)]⟩

/-- Converse $c$-independent monodromy-trace conservation along solutions of the reciprocal
boundary ODE `dε/da = hillBoundarySlopeEps p a (ε a)` on an order-connected set `J`. -/
theorem trace_hillMonodromy_eq_of_boundary_odeEps {p : ℝ → ℝ} (hp : Continuous p) {J : Set ℝ}
    {ε : ℝ → ℝ} {a₀ : ℝ} (hJ : J.OrdConnected) (ha₀ : a₀ ∈ J)
    (hpe : ∀ a ∈ J, (hillSensitivityEps p (2 * Real.pi) a (ε a)).trace ≠ 0)
    (hε : ∀ a ∈ J, HasDerivWithinAt ε (hillBoundarySlopeEps p a (ε a)) J a) :
    ∀ a ∈ J, (hillMonodromy p a (ε a)).trace = (hillMonodromy p a₀ (ε a₀)).trace := by
  intro a ha
  have hpe' : ∀ s ∈ J, partialEps (hillTraceMap p) (s, ε s) ≠ 0 := fun s hs ↦ by
    rw [partialEps_hillTraceMap hp]; exact hpe s hs
  have hε' : ∀ s ∈ J,
      HasDerivWithinAt ε (contourSlopeEps (hillTraceMap p) s (ε s)) J s :=
    fun s hs ↦ by rw [contourSlopeEps_hillTraceMap hp]; exact hε s hs
  simpa only [hillTraceMap_apply] using level_eq_of_contour_odeEps hJ ha₀
    (fun s _ ↦ differentiableAt_hillTraceMap hp (s, ε s)) hpe' hε' a ha

/-- Stability-boundary invariance for solutions of the reciprocal boundary ODE starting at a
boundary point `|(hillMonodromy p a₀ (ε a₀)).trace| = 2`. -/
theorem abs_trace_hillMonodromy_eq_two_of_boundary_odeEps {p : ℝ → ℝ} (hp : Continuous p)
    {J : Set ℝ} {ε : ℝ → ℝ} {a₀ : ℝ} (hJ : J.OrdConnected) (ha₀ : a₀ ∈ J)
    (hinit : |(hillMonodromy p a₀ (ε a₀)).trace| = 2)
    (hpe : ∀ a ∈ J, (hillSensitivityEps p (2 * Real.pi) a (ε a)).trace ≠ 0)
    (hε : ∀ a ∈ J, HasDerivWithinAt ε (hillBoundarySlopeEps p a (ε a)) J a) :
    ∀ a ∈ J, |(hillMonodromy p a (ε a)).trace| = 2 := fun a ha ↦ by
  rw [trace_hillMonodromy_eq_of_boundary_odeEps hp hJ ha₀ hpe hε a ha, hinit]

/-- Local $C^1$ existence and ODE characterization for primary Hill contour curves $a(\epsilon)$
whenever $\mathrm{Tr}[\frac{\partial \Theta}{\partial a}(2\pi, 0; a_0, \epsilon_0)] \ne 0$. -/
theorem exists_isOpen_contDiffOn_hillBoundaryA {p : ℝ → ℝ} (hp : Continuous p) {a₀ ε₀ : ℝ}
    (hpa : (hillSensitivityA p (2 * Real.pi) a₀ ε₀).trace ≠ 0) :
    ∃ (U : Set ℝ) (a : ℝ → ℝ), IsOpen U ∧ ε₀ ∈ U ∧ ContDiffOn ℝ 1 a U ∧ a ε₀ = a₀ ∧
      ∀ ε ∈ U, (hillSensitivityA p (2 * Real.pi) (a ε) ε).trace ≠ 0 ∧
        (hillMonodromy p (a ε) ε).trace = (hillMonodromy p a₀ ε₀).trace ∧
        HasDerivAt a (hillBoundarySlopeA p (a ε) ε) ε := by
  have hpa' : partialA (hillTraceMap p) (a₀, ε₀) ≠ 0 := by
    rwa [partialA_hillTraceMap hp]
  obtain ⟨U, a, hU, hε₀U, haU, ha₀, hprops⟩ := exists_isOpen_contDiffOn_contourA
    isOpen_univ (mem_univ (a₀, ε₀)) one_ne_zero (contDiff_hillTraceMap hp).contDiffOn hpa'
  refine ⟨U, a, hU, hε₀U, haU, ha₀, fun ε hε ↦ ?_⟩
  obtain ⟨_, hpa_ε, hlev_ε, hode_ε⟩ := hprops ε hε
  rw [partialA_hillTraceMap hp] at hpa_ε; rw [hillTraceMap_apply, hillTraceMap_apply] at hlev_ε
  rw [contourSlopeA_hillTraceMap hp] at hode_ε; exact ⟨hpa_ε, hlev_ε, hode_ε⟩

/-- Local $C^1$ existence and ODE characterization for reciprocal Hill contour curves
$\epsilon(a)$ whenever
$\mathrm{Tr}[\frac{\partial \Theta}{\partial \epsilon}(2\pi, 0; a_0, \epsilon_0)] \ne 0$. -/
theorem exists_isOpen_contDiffOn_hillBoundaryEps {p : ℝ → ℝ} (hp : Continuous p) {a₀ ε₀ : ℝ}
    (hpe : (hillSensitivityEps p (2 * Real.pi) a₀ ε₀).trace ≠ 0) :
    ∃ (V : Set ℝ) (ε : ℝ → ℝ), IsOpen V ∧ a₀ ∈ V ∧ ContDiffOn ℝ 1 ε V ∧ ε a₀ = ε₀ ∧
      ∀ a ∈ V, (hillSensitivityEps p (2 * Real.pi) a (ε a)).trace ≠ 0 ∧
        (hillMonodromy p a (ε a)).trace = (hillMonodromy p a₀ ε₀).trace ∧
        HasDerivAt ε (hillBoundarySlopeEps p a (ε a)) a := by
  have hpe' : partialEps (hillTraceMap p) (a₀, ε₀) ≠ 0 := by
    rwa [partialEps_hillTraceMap hp]
  obtain ⟨V, ε, hV, ha₀V, hεV, hε₀, hprops⟩ := exists_isOpen_contDiffOn_contourEps
    isOpen_univ (mem_univ (a₀, ε₀)) one_ne_zero (contDiff_hillTraceMap hp).contDiffOn hpe'
  refine ⟨V, ε, hV, ha₀V, hεV, hε₀, fun a ha ↦ ?_⟩
  obtain ⟨_, hpe_a, hlev_a, hode_a⟩ := hprops a ha
  rw [partialEps_hillTraceMap hp] at hpe_a; rw [hillTraceMap_apply, hillTraceMap_apply] at hlev_a
  rw [contourSlopeEps_hillTraceMap hp] at hode_a; exact ⟨hpe_a, hlev_a, hode_a⟩

/-- At any local extremum $a_0$ of a differentiable stability-boundary branch $a \mapsto
\epsilon(a)$ satisfying $\mathrm{Tr}\{\Theta(2\pi, 0; a, \epsilon(a))\} = c$ near $a_0$, the scalar
trace derivative $\mathrm{Tr}[\frac{\partial \Theta}{\partial a}(2\pi, 0; a_0, \epsilon(a_0))]$
vanishes. -/
theorem trace_hillSensitivityA_eq_zero_of_isLocalExtr_level_curveEps {p : ℝ → ℝ}
    (hp : Continuous p) {ε : ℝ → ℝ} {a₀ ε' c : ℝ}
    (hlevel : ∀ᶠ a in 𝓝 a₀, (hillMonodromy p a (ε a)).trace = c)
    (hε : HasDerivAt ε ε' a₀) (hextr : IsLocalExtr ε a₀) :
    (hillSensitivityA p (2 * Real.pi) a₀ (ε a₀)).trace = 0 := by
  rw [← partialA_hillTraceMap hp]
  have hlevel' : ∀ᶠ a in 𝓝 a₀, hillTraceMap p (a, ε a) = c := by
    simpa only [hillTraceMap_apply] using hlevel
  exact partialA_eq_zero_of_isLocalExtr_level_curveEps hlevel'
    (differentiableAt_hillTraceMap hp (a₀, ε a₀)) hε hextr

/-! ### 3. Explicit Sensitivity Traces at $\epsilon = 0$ and the Non-Degenerate $n = 0$ Boundary -/

private noncomputable def evalEntryCLMBoundary (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖; rw [one_mul, Matrix.linfty_opNorm_def]
      exact_mod_cast (Finset.single_le_sum (f := fun k ↦ ‖M i k‖₊) (fun _ _ ↦ bot_le)
        (Finset.mem_univ j)).trans
        (Finset.le_sup (f := fun r ↦ ∑ k : Fin 2, ‖M r k‖₊) (Finset.mem_univ i))

private noncomputable def traceCLMBoundary : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
  evalEntryCLMBoundary 0 0 + evalEntryCLMBoundary 1 1

private lemma traceCLMBoundary_apply (M : Matrix (Fin 2) (Fin 2) ℝ) :
    traceCLMBoundary M = M.trace :=
  (Matrix.trace_fin_two M).symm

private lemma trace_intervalIntegral_boundary {a b : ℝ} {F : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hF : Continuous F) : (∫ s in a..b, F s).trace = ∫ s in a..b, (F s).trace := by
  simp_rw [← traceCLMBoundary_apply]
  exact (traceCLMBoundary.intervalIntegral_comp_comm
    (hF.intervalIntegrable (μ := MeasureTheory.volume) a b)).symm

private lemma continuous_hillSTM_left_boundary {p : ℝ → ℝ} (hp : Continuous p) (t a ε : ℝ) :
    Continuous (fun s ↦ hillSTM p t s a ε) := by
  simp_rw [hillSTM_def]
  exact (TauCeti.continuous_linearPropagator (continuous_hillGenerator hp a ε)).comp
    (continuous_const.prodMk continuous_id)

private lemma continuous_hillSTM_right_boundary {p : ℝ → ℝ} (hp : Continuous p) (s a ε : ℝ) :
    Continuous (fun t ↦ hillSTM p t s a ε) := by
  simp_rw [hillSTM_def]
  exact (TauCeti.continuous_linearPropagator (continuous_hillGenerator hp a ε)).comp
    (continuous_id.prodMk continuous_const)

private lemma trace_hillSensitivityA_eq_integral_trace {p : ℝ → ℝ} (hp : Continuous p) (a ε : ℝ) :
    (hillSensitivityA p (2 * Real.pi) a ε).trace = ∫ s in (0 : ℝ)..(2 * Real.pi),
      (hillSTM p (2 * Real.pi) s a ε * partialAGenerator * hillSTM p s 0 a ε).trace := by
  rw [hillSensitivityA_eq_integral hp]
  exact trace_intervalIntegral_boundary
    (((continuous_hillSTM_left_boundary hp (2 * Real.pi) a ε).mul continuous_const).mul
      (continuous_hillSTM_right_boundary hp 0 a ε))

private lemma trace_hillSensitivityEps_eq_integral_trace {p : ℝ → ℝ} (hp : Continuous p)
    (a ε : ℝ) : (hillSensitivityEps p (2 * Real.pi) a ε).trace = ∫ s in (0 : ℝ)..(2 * Real.pi),
      (hillSTM p (2 * Real.pi) s a ε * partialEpsGenerator p s * hillSTM p s 0 a ε).trace := by
  rw [hillSensitivityEps_eq_integral hp]
  have hBp : Continuous (partialEpsGenerator p) :=
    (funext fun s ↦ partialEpsGenerator_def p s) ▸ hp.smul continuous_const
  exact trace_intervalIntegral_boundary
    (((continuous_hillSTM_left_boundary hp (2 * Real.pi) a ε).mul hBp).mul
      (continuous_hillSTM_right_boundary hp 0 a ε))

private lemma trace_zero_zero_duhamel_integrand (p : ℝ → ℝ) (s : ℝ) :
    (hillSTM p (2 * Real.pi) s 0 0 * partialAGenerator * hillSTM p s 0 0 0).trace =
      -2 * Real.pi := by
  rw [hillSTM_eps_zero_zero, hillSTM_eps_zero_zero, Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, partialAGenerator_apply,
    Fin.isValue, one_ne_zero, zero_ne_one, and_self, and_false, false_and, ↓reduceIte]; ring

/-- Explicit $a$-sensitivity trace at $(0, 0)$:
$\mathrm{Tr}[\frac{\partial \Theta}{\partial a}(2\pi, 0; 0, 0)] = -4\pi^2$. -/
theorem trace_hillSensitivityA_zero_zero {p : ℝ → ℝ} (hp : Continuous p) :
    (hillSensitivityA p (2 * Real.pi) 0 0).trace = -4 * Real.pi ^ 2 := by
  rw [trace_hillSensitivityA_eq_integral_trace hp,
    intervalIntegral.integral_congr (fun s _ ↦ trace_zero_zero_duhamel_integrand p s),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

/-- Explicit $\epsilon$-sensitivity trace at $(0, 0)$:
$\mathrm{Tr}[\frac{\partial \Theta}{\partial \epsilon}(2\pi, 0; 0, 0)] =
-2\pi \int_0^{2\pi} p(s)\,\mathrm{d}s$. -/
theorem trace_hillSensitivityEps_zero_zero {p : ℝ → ℝ} (hp : Continuous p) :
    (hillSensitivityEps p (2 * Real.pi) 0 0).trace =
      -2 * Real.pi * ∫ s in (0 : ℝ)..(2 * Real.pi), p s := by
  rw [trace_hillSensitivityEps_eq_integral_trace hp]
  have hcongr : (∫ s in (0 : ℝ)..(2 * Real.pi),
      (hillSTM p (2 * Real.pi) s 0 0 * partialEpsGenerator p s * hillSTM p s 0 0 0).trace) =
      ∫ s in (0 : ℝ)..(2 * Real.pi), (-2 * Real.pi) * p s :=
    intervalIntegral.integral_congr fun s _ ↦ by
      rw [partialEpsGenerator_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
        trace_zero_zero_duhamel_integrand, smul_eq_mul]; ring
  rw [hcongr, intervalIntegral.integral_const_mul]

/-- Local existence and uniqueness of the $C^1$ stability-boundary curve through $(0, 0)$
separating the oscillator regime from the Kapitza window: there exist an open neighborhood `U` of
`0`, a radius `r > 0`, and a $C^1$ curve `a : ℝ → ℝ` on `U` with `a 0 = 0` solving the boundary ODE
and uniquely characterizing `(hillMonodromy p a' ε).trace = 2` in `(-r, r)` (with `HasDerivAt a 0 0`
when `p` has zero mean). -/
theorem exists_isOpen_contDiffOn_hillBoundary_zero {p : ℝ → ℝ} (hp : Continuous p) :
    ∃ (U : Set ℝ) (r : ℝ) (a : ℝ → ℝ),
      IsOpen U ∧ (0 : ℝ) ∈ U ∧ 0 < r ∧ ContDiffOn ℝ 1 a U ∧ a 0 = 0 ∧
        (∀ ε ∈ U, a ε ∈ Ioo (-r) r ∧
          (hillSensitivityA p (2 * Real.pi) (a ε) ε).trace ≠ 0 ∧
          (hillMonodromy p (a ε) ε).trace = 2 ∧
          HasDerivAt a (hillBoundarySlopeA p (a ε) ε) ε ∧
          ∀ a' ∈ Ioo (-r) r, (hillMonodromy p a' ε).trace = 2 ↔ a' = a ε) ∧
        ((∫ s in (0 : ℝ)..(2 * Real.pi), p s) = 0 → HasDerivAt a 0 0) := by
  have htr0 : (hillMonodromy p 0 0).trace = 2 := by
    simpa using trace_hillMonodromy_nat_sq_div_four p 0
  have hpa0 : (hillSensitivityA p (2 * Real.pi) 0 0).trace ≠ 0 := by
    rw [trace_hillSensitivityA_zero_zero hp]; linarith [sq_pos_of_pos Real.pi_pos]
  have hcont_pa : Continuous (partialA (hillTraceMap p)) := by
    rw [← continuousOn_univ]
    exact continuousOn_partialA isOpen_univ
      (contDiff_hillTraceMap hp).contDiffOn one_ne_zero
  have hmem0 : ((0 : ℝ), (0 : ℝ)) ∈
      {q : ℝ × ℝ | partialA (hillTraceMap p) q ≠ 0} := by
    change partialA (hillTraceMap p) (0, 0) ≠ 0; rwa [partialA_hillTraceMap hp]
  obtain ⟨r, hr_pos, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_ne_fun hcont_pa continuous_const) (0, 0) hmem0
  obtain ⟨U₀, a, hU₀, h0U₀, haU₀, ha0, hU₀_props⟩ := exists_isOpen_contDiffOn_hillBoundaryA hp hpa0
  let U : Set ℝ := (U₀ ∩ Ioo (-r) r) ∩ a ⁻¹' Ioo (-r) r
  have hU_open : IsOpen U := (haU₀.continuousOn.mono inter_subset_left).isOpen_inter_preimage
    (hU₀.inter isOpen_Ioo) isOpen_Ioo
  have h0U : (0 : ℝ) ∈ U := ⟨⟨h0U₀, neg_lt_zero.mpr hr_pos, hr_pos⟩,
    by rw [mem_preimage, ha0]; exact ⟨neg_lt_zero.mpr hr_pos, hr_pos⟩⟩
  refine ⟨U, r, a, hU_open, h0U, hr_pos,
    haU₀.mono (inter_subset_left.trans inter_subset_left), ha0, fun ε hε ↦ ?_, fun hmean ↦ ?_⟩
  · obtain ⟨hpa_ε, hlev_ε, hode_ε⟩ := hU₀_props ε hε.1.1; rw [htr0] at hlev_ε
    refine ⟨hε.2, hpa_ε, hlev_ε, hode_ε, fun a' ha' ↦ ⟨fun htr' ↦ ?_, fun h ↦ h ▸ hlev_ε⟩⟩
    have hpa_box : ∀ x ∈ Ioo (-r) r, deriv (fun y ↦ hillTraceMap p (y, ε)) x ≠ 0 := fun x hx ↦ by
      rw [← partialA_apply]; refine @hball (x, ε) ?_
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [Real.dist_eq, abs_lt] using hx,
        by simpa [Real.dist_eq, abs_lt] using hε.1.2⟩
    have hdiff_slice : ∀ x : ℝ, DifferentiableAt ℝ (fun y ↦ hillTraceMap p (y, ε)) x := fun x ↦
      (HasFDerivAt.hasDerivAt_fst
        (differentiableAt_hillTraceMap hp (x, ε)).hasFDerivAt).differentiableAt
    have heq_val : hillTraceMap p (a', ε) = hillTraceMap p (a ε, ε) := by
      rw [hillTraceMap_apply, hillTraceMap_apply, htr', hlev_ε]
    rcases lt_trichotomy a' (a ε) with hlt | heq | hgt
    · obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hlt
        (fun x _ ↦ (hdiff_slice x).continuousAt.continuousWithinAt) heq_val
      exact False.elim (hpa_box c ⟨ha'.1.trans hc.1, hc.2.trans hε.2.2⟩ hc0)
    · exact heq
    · obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hgt
        (fun x _ ↦ (hdiff_slice x).continuousAt.continuousWithinAt) heq_val.symm
      exact False.elim (hpa_box c ⟨hε.2.1.trans hc.1, hc.2.trans ha'.2⟩ hc0)
  · have hode0 := (hU₀_props 0 h0U₀).2.2
    rwa [ha0, hillBoundarySlopeA_def, trace_hillSensitivityEps_zero_zero hp, hmean, mul_zero,
      neg_zero, zero_div] at hode0

end Papers.arxiv_2408_08390

end
