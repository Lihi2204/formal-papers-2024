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

public import Papers.arxiv_2408_08390.ImplicitContour
public import Papers.arxiv_2408_08390.ContourExistence
public import Papers.arxiv_2408_08390.HillEquation
public import Papers.arxiv_2408_08390.HillSpectrum
public import Papers.arxiv_2408_08390.HillSensitivity
public import Papers.arxiv_2408_08390.StabilityBoundaries
public import Papers.arxiv_2408_08390.ArnoldTongues
public import Papers.arxiv_2408_08390.DampedHill
public import Papers.arxiv_2408_08390.DampedStability
public import Papers.arxiv_2408_08390.DampedBoundaries

/-!
# An Implicit Function Method for Computing the Stability Boundaries of Hill's Equation

Formalization in Lean 4 (using standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`)
of **Karthik Chikmagalur and Bassam Bamieh**, *"An Implicit Function Method for Computing the
Stability Boundaries of Hill's Equation"*, `arXiv:2408.08390v1` (15 August 2024,
https://arxiv.org/abs/2408.08390v1).

## Scope

All analytical definitions, differential equations, lemmas, theorems, and stability-boundary
derivations in the paper (Sections 2, 3.1, 3.2, 3.3, 4, and Appendix A) are formalized on canonical
calculus, matrix, symplectic-group, and Dyson-propagator carriers inside
`namespace Papers.arxiv_2408_08390`:

* **Section 2 & Section 4 (`ImplicitContour`, `ContourExistence`)**: planar implicit-function
  contour differential equations $\mathrm{d}a/\mathrm{d}\epsilon =
  -(\partial_\epsilon f)/(\partial_a f)$ and $\mathrm{d}\epsilon/\mathrm{d}a =
  -(\partial_a f)/(\partial_\epsilon f)$, $c$-independent level-set conservation on order-connected
  intervals, local $C^n$ existence and uniqueness on open neighborhoods, reciprocal coordinate
  switching, and vanishing of $\partial_a f$ at local extrema of $\epsilon(a)$.
* **Section 3 & Section 3.1 (`HillEquation`, `HillSpectrum`, `HillSensitivity`)**: Hill's equation
  in scalar and companion form, Hamiltonian Lie-algebra structure and $\mathrm{Sp}(2, \mathbb{R})$
  state-transition and monodromy matrices, Liouville's determinant identity, equivalence between
  monodromy spectral radius at most $1$ and $|\mathrm{Tr}\{\Theta(2\pi, 0)\}| \le 2$, Floquet
  boundedness and exponential instability trichotomy, closed-form unforced propagators across
  $a > 0$, $a = 0$, and $a < 0$, characterization of the resonant locus $a = n^2/4$ ($n \in
  \mathbb{N}$), open elliptic stability neighborhoods away from $n^2/4$, and global Cauchy-problem
  characterizations of the parametric sensitivity matrices $\partial_a \Theta$ and
  $\partial_\epsilon \Theta$.
* **Section 3.2 & Section 4 (`StabilityBoundaries`, `ArnoldTongues`)**: specialization of the
  implicit contour ODEs to $f(a, \epsilon) = \mathrm{Tr}\{\Theta(2\pi, 0; a, \epsilon)\}$,
  non-degenerate $C^1$ stability boundary curve through $(0, 0)$ with
  $\mathrm{Tr}[\partial_a \Theta(2\pi, 0; 0, 0)] = -4\pi^2$, gradient vanishing at $(n^2/4, 0)$ for
  $n \ge 1$, exact second-order Duhamel ray expansion along $a = n^2/4 + c\epsilon$, Arnold tongue
  instability and stability cones, and primary tongue instability for Mathieu's equation
  ($p = \cos$, $n = 1$).
* **Section 3.3, Section 4 & Appendix A (`DampedHill`, `DampedStability`, `DampedBoundaries`)**:
  damped Hill's equation, symplectic gauge matrix $K(\kappa)$ and kinematic reduction $z(t) =
  e^{\kappa t} \theta(t)$ to $\ddot{z} + (a - \kappa^2 + \epsilon p(t))z = 0$, symplecticity of
  $e^{2\pi\kappa}\Theta(2\pi, 0)$, instability when $|\mathrm{Tr}[\Phi(2\pi, 0)]| >
  2\cosh(2\pi\kappa)$, exact spectral-radius characterization and repaired damped-trace bound
  $|\mathrm{Tr}[\Theta(2\pi, 0)]| \le 1 + e^{-4\pi\kappa}$ for $\kappa \ge 0$, detachment of
  damped Arnold tongues from the positive $a$-axis when $\kappa \ne 0$, damped boundary ODEs, and
  the extremal tongue-tip trace condition.

Empirical floating-point runtime benchmarks and Runge–Kutta / Marching Squares plot generation
discussed in Sections 3.2 and 4 are outside the scope of analytical formalization; the mathematical
equations and switching criteria underlying those algorithms are formalized in full.

## Module mapping and source correspondence

* Source file: `stability_plot_method.tex` (`arXiv:2408.08390v1`).
* `\label{sec:general-method}`, `\label{eq:ode-for-general-method}`:
  `Papers.arxiv_2408_08390.ImplicitContour`, `Papers.arxiv_2408_08390.ContourExistence`.
* `\label{sec:application-to-hill-ode}`, `\label{eq:ode-d-phi-d-eps}`:
  `Papers.arxiv_2408_08390.HillEquation`, `Papers.arxiv_2408_08390.HillSpectrum`,
  `Papers.arxiv_2408_08390.HillSensitivity`.
* `\label{sec:hill-equation-stability-details}`,
  `\label{sec:numerical-considerations}`:
  `Papers.arxiv_2408_08390.StabilityBoundaries`, `Papers.arxiv_2408_08390.ArnoldTongues`.
* `\label{sec:hill-equation-damped-stability-details}`,
  `\label{tab:damping-transformation-comparison-table}`:
  `Papers.arxiv_2408_08390.DampedHill`, `Papers.arxiv_2408_08390.DampedStability`,
  `Papers.arxiv_2408_08390.DampedBoundaries`, and
  `Papers.arxiv_2408_08390.exists_pos_cos_damped_table1_discrepancy`.

## Formalization Notes

See `README.md#formalization-notes` for three minor formula discrepancies in
`arXiv:2408.08390v1` (Section 3.1 line 148 boundary equality vs. interval inequality, Section 3.3
line 283 omitted $\mathrm{Tr}$ in the tongue-tip derivative condition, and Appendix A, Table A.1,
line 380 damped trace bound $|\mathrm{Tr}[\Theta(2\pi, 0)]| \le 2$ vs. $1 + e^{-4\pi\kappa}$), each
accompanied by a standing-assumption-compliant counterexample and repaired equivalence.
-/

public section

namespace Papers.arxiv_2408_08390

open intervalIntegral
open scoped Matrix

/-- Sinusoidal-forcing positive-spring-constant counterexample ($p = \cos$, continuous,
$2\pi$-periodic, and zero-mean, with $a > 0$, $\epsilon > 0$, and $\kappa > 0$) showing that
$|\mathrm{Tr}[\Theta(2\pi, 0; a, \epsilon, \kappa)]| < 2$ can hold simultaneously with
$|\mathrm{Tr}[\Phi(2\pi, 0; a, \epsilon, \kappa)]| > 2\cosh(2\pi\kappa)$, monodromy spectral radius
strictly greater than $1$, and an unbounded global solution of the damped Hill equation. -/
theorem exists_pos_cos_damped_table1_discrepancy :
    Continuous Real.cos ∧ Function.Periodic Real.cos (2 * Real.pi) ∧
      (∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos t = 0) ∧
      ∃ a > 0, ∃ ε > 0, ∃ κ > 0,
        |(dampedHillMonodromy Real.cos a ε κ).trace| < 2 ∧
        2 * Real.cosh (2 * Real.pi * κ) < |(transformedHillMonodromy Real.cos a ε κ).trace| ∧
        1 < spectralRadius ℂ ((dampedHillMonodromy Real.cos a ε κ).map (algebraMap ℝ ℂ)) ∧
        ∃ θ : ℝ → ℝ, IsDampedHillSolution Real.cos a ε κ θ ∧ ∀ B : ℝ, ∃ t ≥ 0, B < |θ t| := by
  have hper : Function.Periodic Real.cos (2 * Real.pi) := Real.cos_periodic
  have hmean : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos t = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ Real.hasDerivAt_sin t)
      (Real.continuous_cos.intervalIntegrable 0 (2 * Real.pi)), Real.sin_two_pi, Real.sin_zero,
      sub_self]
  obtain ⟨δ, hδ_pos, hmathieu⟩ := exists_mathieu_primary_tongue_instability (c := 0) (by norm_num)
  set ε : ℝ := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  have htr : 2 < |(hillMonodromy Real.cos (1 / 4) ε).trace| := by
    have h := (hmathieu ε (by rw [abs_of_pos hε_pos]; exact hε_pos)
      (by rw [abs_of_pos hε_pos]; exact half_lt_self hδ_pos)).1
    simpa using h
  obtain ⟨a, ha_pos, κ, hκ_pos, hlt2, hcosh, hsr⟩ :=
    exists_pos_kappa_table1_discrepancy_of_two_lt_abs_trace Real.continuous_cos
      (by norm_num : (0 : ℝ) ≤ 1 / 4) htr
  obtain ⟨θ, -, -, hθ_sol, -, hunb⟩ :=
    exists_dampedHill_exp_growth_of_two_mul_cosh_lt Real.continuous_cos hper hcosh
  exact ⟨Real.continuous_cos, hper, hmean, a, ha_pos, ε, hε_pos, κ, hκ_pos, hlt2, hcosh, hsr,
    θ, hθ_sol, hunb⟩

end Papers.arxiv_2408_08390

end
