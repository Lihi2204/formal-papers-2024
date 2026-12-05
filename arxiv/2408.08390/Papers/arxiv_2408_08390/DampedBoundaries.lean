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

public import Papers.arxiv_2408_08390.DampedStability
public import Papers.arxiv_2408_08390.StabilityBoundaries
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo

/-!
# Damped Stability-Boundary Implicit ODE, Tongue-Tip Condition, and Table A.1 Witnesses

This module formalizes periodic and antiperiodic boundary characterizations for the damped Hill
equation, the damped stability-boundary implicit ODE along
$|\mathrm{Tr}[\Phi(2\pi, 0; a, \epsilon, \kappa)]| = 2\cosh(2\pi\kappa)$, the extremal left-most
tongue-tip trace derivative condition
$\partial_a \mathrm{Tr}[\Phi(2\pi, 0; a, \epsilon, \kappa)]|_{(\epsilon_0, a_0)} = 0$ (contrasted
with the universal nonvanishing of the full $2 \times 2$ matrix derivative $\partial_a \Phi$),
and positive-damping counterexamples showing that $|\mathrm{Tr}[\Theta(2\pi, 0)]| < 2$ can occur
simultaneously with $|\mathrm{Tr}[\Phi(2\pi, 0)]| > 2\cosh(2\pi\kappa)$ and unbounded solutions.

## Main declarations

* `trace_transformedHillMonodromy_eq_two_mul_cosh_iff`,
  `trace_transformedHillMonodromy_eq_neg_two_mul_cosh_iff`: periodic and antiperiodic damped
  stability boundary characterizations.
* `transformedHillTrace`, `contDiff_transformedHillTrace`, `partialA_transformedHillTrace`,
  `partialEps_transformedHillTrace`, `damped_boundary_ode_of_level_curveA`,
  `trace_transformedHillMonodromy_eq_of_boundary_odeA`, `exists_isOpen_contDiffOn_damped_boundaryA`,
  `trace_hillSensitivityA_transformed_eq_zero_of_isLocalExtr`,
  `deriv_transformedHillMonodromy_a_ne_zero`, `exists_pos_kappa_table1_discrepancy`,
  `exists_pos_kappa_table1_discrepancy_of_two_lt_abs_trace`,
  `exists_cos_kapitza_table1_counterexample`: boundary ODE, tongue-tip trace condition vs.
  nonzero matrix derivative, and positive-damping discrepancy witnesses.

## Source correspondence

* Source file: `stability_plot_method.tex`.
* `\label{sec:hill-equation-damped-stability-details}`, `\label{sec:numerical-considerations}`
  (Section 3.3, lines 281–289 and Section 4, line 306):
  `damped_boundary_ode_of_level_curveA`, `trace_transformedHillMonodromy_eq_of_boundary_odeA`,
  `exists_isOpen_contDiffOn_damped_boundaryA`,
  `trace_hillSensitivityA_transformed_eq_zero_of_isLocalExtr`,
  `deriv_transformedHillMonodromy_a_ne_zero`.
* `\label{tab:damping-transformation-comparison-table}` (Appendix A, Table A.1, line 380):
  `trace_transformedHillMonodromy_eq_two_mul_cosh_iff`,
  `trace_transformedHillMonodromy_eq_neg_two_mul_cosh_iff`,
  `exists_pos_kappa_table1_discrepancy`,
  `exists_pos_kappa_table1_discrepancy_of_two_lt_abs_trace`,
  `exists_cos_kapitza_table1_counterexample`.

## Formalization Notes

* Section 3.3, line 283 writes $\partial_a [\Phi(2\pi, 0; a, \epsilon)] = 0$ where the scalar trace
  condition $\partial_a \mathrm{Tr}[\Phi(2\pi, 0; a, \epsilon)] = 0$ is intended (lines 288, 306);
  see `trace_hillSensitivityA_transformed_eq_zero_of_isLocalExtr` and
  `deriv_transformedHillMonodromy_a_ne_zero`.
* Appendix A, Table A.1, line 380 lists $|\mathrm{Tr}[\Theta(2\pi, 0)]| \le 2$ as equivalent to
  $|\mathrm{Tr}[\Phi(2\pi, 0)]| \le 2\cosh(2\pi\kappa)$. Positive-damping counterexamples are
  provided in `exists_pos_kappa_table1_discrepancy`,
  `exists_pos_kappa_table1_discrepancy_of_two_lt_abs_trace`, and
  `exists_cos_kapitza_table1_counterexample`.
-/

public section

namespace Papers.arxiv_2408_08390

open Set Filter intervalIntegral
open scoped ContDiff Matrix Matrix.Norms.Operator Topology

/-! ### 1. Periodic and Antiperiodic Damped Stability Boundaries -/

private lemma damped_twisted_boundary_iff {p : ℝ → ℝ} (hp : Continuous p)
    (hper : Function.Periodic p (2 * Real.pi)) (a ε κ σ : ℝ) (hσ : σ ^ 2 = 1) :
    (transformedHillMonodromy p a ε κ).trace = σ * (2 * Real.cosh (2 * Real.pi * κ)) ↔
      ∃ x : ℝ → Fin 2 → ℝ, x ≠ 0 ∧
        (∀ t, HasDerivAt x (dampedHillGenerator p a ε κ t *ᵥ x t) t) ∧
        ∀ t, x (t + 2 * Real.pi) = σ • x t := by
  set A := dampedHillGenerator p a ε κ
  have hA : Continuous A := continuous_dampedHillGenerator hp a ε κ
  have hAper : Function.Periodic A (2 * Real.pi) := periodic_dampedHillGenerator hper a ε κ
  rw [TauCeti.exists_ne_zero_hasDerivAt_mulVec_and_add_eq_smul_iff hA hAper σ]
  have heig : (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ TauCeti.dysonSeriesLeft A (2 * Real.pi) *ᵥ v = σ • v) ↔
      ((1 : ℝ) • dampedHillMonodromy p a ε κ -
        σ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
    refine (exists_congr fun v ↦ and_congr_right fun _ ↦ ?_).symm.trans
      Matrix.exists_mulVec_eq_zero_iff
    rw [one_smul, ← dampedHillSTM_zero_right, ← dampedHillMonodromy_def, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
  rw [heig, TauCeti.Matrix.det_smul_sub_smul_one_fin_two, one_pow, mul_one, one_mul, hσ,
    det_dampedHillMonodromy hp]
  have hexp_pos : 0 < Real.exp (2 * Real.pi * κ) := Real.exp_pos _
  have hmul_id : Real.exp (2 * Real.pi * κ) *
      (Real.exp (-4 * Real.pi * κ) - (dampedHillMonodromy p a ε κ).trace * σ + 1) =
      2 * Real.cosh (2 * Real.pi * κ) - (transformedHillMonodromy p a ε κ).trace * σ := by
    rw [trace_transformedHillMonodromy_eq hp, ← exp_add_exp_neg_eq_two_mul_cosh]
    have hexp_prod : Real.exp (2 * Real.pi * κ) * Real.exp (-4 * Real.pi * κ) =
        Real.exp (-2 * Real.pi * κ) := by rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
    linear_combination hexp_prod
  constructor
  · intro htr_eq; apply mul_left_cancel₀ hexp_pos.ne'
    rw [mul_zero, hmul_id, htr_eq]; linear_combination -2 * Real.cosh (2 * Real.pi * κ) * hσ
  · intro hdet0
    have hz : 2 * Real.cosh (2 * Real.pi * κ) - (transformedHillMonodromy p a ε κ).trace * σ = 0 :=
      by rw [← hmul_id, hdet0, mul_zero]
    linear_combination -σ * hz - (transformedHillMonodromy p a ε κ).trace * hσ

/-- Periodic damped stability boundary characterization: for continuous $2\pi$-periodic `p`,
$\mathrm{Tr}[\Phi(2\pi, 0; a, \epsilon, \kappa)] = 2\cosh(2\pi\kappa)$ if and only if the damped
companion system admits a nonzero $2\pi$-periodic solution. -/
theorem trace_transformedHillMonodromy_eq_two_mul_cosh_iff {p : ℝ → ℝ} (hp : Continuous p)
    (hper : Function.Periodic p (2 * Real.pi)) (a ε κ : ℝ) :
    (transformedHillMonodromy p a ε κ).trace = 2 * Real.cosh (2 * Real.pi * κ) ↔
      ∃ x : ℝ → Fin 2 → ℝ, x ≠ 0 ∧
        (∀ t, HasDerivAt x (dampedHillGenerator p a ε κ t *ᵥ x t) t) ∧
        Function.Periodic x (2 * Real.pi) := by
  simpa [Function.Periodic] using damped_twisted_boundary_iff hp hper a ε κ 1 (by norm_num)

/-- Antiperiodic damped stability boundary characterization: for continuous $2\pi$-periodic `p`,
$\mathrm{Tr}[\Phi(2\pi, 0; a, \epsilon, \kappa)] = -2\cosh(2\pi\kappa)$ if and only if the damped
companion system admits a nonzero $2\pi$-antiperiodic solution ($x(t + 2\pi) = -x(t)$). -/
theorem trace_transformedHillMonodromy_eq_neg_two_mul_cosh_iff {p : ℝ → ℝ} (hp : Continuous p)
    (hper : Function.Periodic p (2 * Real.pi)) (a ε κ : ℝ) :
    (transformedHillMonodromy p a ε κ).trace = -2 * Real.cosh (2 * Real.pi * κ) ↔
      ∃ x : ℝ → Fin 2 → ℝ, x ≠ 0 ∧
        (∀ t, HasDerivAt x (dampedHillGenerator p a ε κ t *ᵥ x t) t) ∧
        ∀ t, x (t + 2 * Real.pi) = -x t := by
  simpa using damped_twisted_boundary_iff hp hper a ε κ (-1) (by norm_num)

/-! ### 2. Damped Stability-Boundary Implicit ODE and Left-Most Tongue-Tip Condition -/

private lemma partialA_comp_sub_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × ℝ → E} {a ε : ℝ} (κ : ℝ) (hg : DifferentiableAt ℝ g (a - κ ^ 2, ε)) :
    partialA (fun q ↦ g (q.1 - κ ^ 2, q.2)) (a, ε) = partialA g (a - κ ^ 2, ε) := by
  have hshift : HasFDerivAt (fun q : ℝ × ℝ ↦ (q.1 - κ ^ 2, q.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (a, ε) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.sub_const (κ ^ 2)).prodMk
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hcomp : HasFDerivAt (g ∘ fun q : ℝ × ℝ ↦ (q.1 - κ ^ 2, q.2))
      ((fderiv ℝ g (a - κ ^ 2, ε)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))) (a, ε) :=
    hg.hasFDerivAt.comp (a, ε) hshift
  rw [show (fun q : ℝ × ℝ ↦ g (q.1 - κ ^ 2, q.2)) = g ∘ fun q ↦ (q.1 - κ ^ 2, q.2) from rfl,
    HasFDerivAt.partialA_eq hcomp, DifferentiableAt.partialA_eq_fderiv hg]
  rfl

/-- Scalar contour map $(a, \epsilon) \mapsto \mathrm{Tr}[\Phi(2\pi, 0; a, \epsilon, \kappa)]$ at
fixed damping $\kappa$. -/
noncomputable def transformedHillTrace (p : ℝ → ℝ) (κ : ℝ) (q : ℝ × ℝ) : ℝ :=
  (transformedHillMonodromy p q.1 q.2 κ).trace

/-- Unfolded definition of `transformedHillTrace`. -/
theorem transformedHillTrace_def (p : ℝ → ℝ) (κ : ℝ) (q : ℝ × ℝ) :
    transformedHillTrace p κ q = (transformedHillMonodromy p q.1 q.2 κ).trace := by rfl

@[simp, grind =]
theorem transformedHillTrace_apply (p : ℝ → ℝ) (κ a ε : ℝ) :
    transformedHillTrace p κ (a, ε) = (transformedHillMonodromy p a ε κ).trace := by rfl

/-- Joint $C^1$ regularity of $(a, \epsilon) \mapsto \mathrm{Tr}[\Phi(2\pi, 0; a, \epsilon,
\kappa)]$ on $\mathbb{R}^2$. -/
theorem contDiff_transformedHillTrace {p : ℝ → ℝ} (hp : Continuous p) (κ : ℝ) :
    ContDiff ℝ 1 (transformedHillTrace p κ) := by
  rw [show transformedHillTrace p κ = fun q : ℝ × ℝ ↦ (hillMonodromy p (q.1 - κ ^ 2) q.2).trace
    from funext fun q ↦ by rw [transformedHillTrace_def, transformedHillMonodromy_def]]
  exact (contDiff_trace_hillMonodromy hp).comp
    ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)

/-- Differentiability of `transformedHillTrace` at every `q : ℝ × ℝ`. -/
theorem differentiableAt_transformedHillTrace {p : ℝ → ℝ} (hp : Continuous p) (κ : ℝ)
    (q : ℝ × ℝ) : DifferentiableAt ℝ (transformedHillTrace p κ) q :=
  (contDiff_transformedHillTrace hp κ).differentiable one_ne_zero q

/-- First-coordinate partial derivative of `transformedHillTrace`. -/
theorem partialA_transformedHillTrace {p : ℝ → ℝ} (hp : Continuous p) (κ a ε : ℝ) :
    partialA (transformedHillTrace p κ) (a, ε) =
      (hillSensitivityA p (2 * Real.pi) (a - κ ^ 2) ε).trace := by
  rw [show transformedHillTrace p κ = fun q : ℝ × ℝ ↦ (hillMonodromy p (q.1 - κ ^ 2) q.2).trace
      from funext fun q ↦ by rw [transformedHillTrace_def, transformedHillMonodromy_def],
    partialA_comp_sub_sq κ
      ((contDiff_trace_hillMonodromy hp).differentiable one_ne_zero (a - κ ^ 2, ε)),
    partialA_apply, deriv_trace_hillMonodromy_a hp]

/-- Second-coordinate partial derivative of `transformedHillTrace`. -/
theorem partialEps_transformedHillTrace {p : ℝ → ℝ} (hp : Continuous p) (κ a ε : ℝ) :
    partialEps (transformedHillTrace p κ) (a, ε) =
      (hillSensitivityEps p (2 * Real.pi) (a - κ ^ 2) ε).trace := by
  rw [partialEps_apply]
  simpa only [transformedHillTrace_apply, transformedHillMonodromy_def] using
    deriv_trace_hillMonodromy_eps hp (a - κ ^ 2) ε

/-- Implicit differential equation along any damped stability-boundary contour
$\mathrm{Tr}[\Phi(2\pi, 0; a(s), s, \kappa)] = c$ where
$\mathrm{Tr}[\partial_a \Theta(2\pi, 0; a(\epsilon) - \kappa^2, \epsilon)] \ne 0$. -/
theorem damped_boundary_ode_of_level_curveA {p : ℝ → ℝ} (hp : Continuous p) {a : ℝ → ℝ}
    {κ ε a' c : ℝ} (hlevel : ∀ᶠ s in 𝓝 ε, (transformedHillMonodromy p (a s) s κ).trace = c)
    (ha : HasDerivAt a a' ε) (hpa : (hillSensitivityA p (2 * Real.pi) (a ε - κ ^ 2) ε).trace ≠ 0) :
    HasDerivAt a (-(hillSensitivityEps p (2 * Real.pi) (a ε - κ ^ 2) ε).trace /
      (hillSensitivityA p (2 * Real.pi) (a ε - κ ^ 2) ε).trace) ε := by
  have hode := (contour_ode_of_level_curveA (f := transformedHillTrace p κ) hlevel
    (differentiableAt_transformedHillTrace hp κ (a ε, ε)) ha
    (by rwa [partialA_transformedHillTrace hp])).2
  rwa [contourSlopeA_def, partialEps_transformedHillTrace hp,
    partialA_transformedHillTrace hp] at hode

/-- Converse level conservation along the damped stability-boundary ODE on any order-connected
interval $J \subseteq \mathbb{R}$. -/
theorem trace_transformedHillMonodromy_eq_of_boundary_odeA {p : ℝ → ℝ} (hp : Continuous p)
    {J : Set ℝ} {a : ℝ → ℝ} {κ ε₀ : ℝ} (hJ : J.OrdConnected) (hε₀ : ε₀ ∈ J)
    (hpa : ∀ ε ∈ J, (hillSensitivityA p (2 * Real.pi) (a ε - κ ^ 2) ε).trace ≠ 0)
    (ha : ∀ ε ∈ J, HasDerivWithinAt a (-(hillSensitivityEps p (2 * Real.pi) (a ε - κ ^ 2) ε).trace /
      (hillSensitivityA p (2 * Real.pi) (a ε - κ ^ 2) ε).trace) J ε) :
    ∀ ε ∈ J, (transformedHillMonodromy p (a ε) ε κ).trace =
      (transformedHillMonodromy p (a ε₀) ε₀ κ).trace := by
  refine level_eq_of_contour_odeA (f := transformedHillTrace p κ) hJ hε₀
    (fun ε _ ↦ differentiableAt_transformedHillTrace hp κ (a ε, ε))
    (fun ε hε ↦ by rw [partialA_transformedHillTrace hp]; exact hpa ε hε) fun ε hε ↦ ?_
  rw [contourSlopeA_def, partialEps_transformedHillTrace hp,
    partialA_transformedHillTrace hp]
  exact ha ε hε

/-- Local $C^1$ existence and ODE characterization of a damped stability-boundary branch
$a(\epsilon)$ through $(a_0, \epsilon_0)$ with
$|\mathrm{Tr}[\Phi(2\pi, 0; a_0, \epsilon_0, \kappa)]| = 2\cosh(2\pi\kappa)$ and
$\mathrm{Tr}[\partial_a \Theta(2\pi, 0; a_0 - \kappa^2, \epsilon_0)] \ne 0$. -/
theorem exists_isOpen_contDiffOn_damped_boundaryA {p : ℝ → ℝ} (hp : Continuous p) {a₀ ε₀ κ : ℝ}
    (hbdy : |(transformedHillMonodromy p a₀ ε₀ κ).trace| = 2 * Real.cosh (2 * Real.pi * κ))
    (hpa : (hillSensitivityA p (2 * Real.pi) (a₀ - κ ^ 2) ε₀).trace ≠ 0) :
    ∃ (U : Set ℝ) (a : ℝ → ℝ), IsOpen U ∧ ε₀ ∈ U ∧ ContDiffOn ℝ 1 a U ∧ a ε₀ = a₀ ∧
      ∀ ε ∈ U, (hillSensitivityA p (2 * Real.pi) (a ε - κ ^ 2) ε).trace ≠ 0 ∧
        |(transformedHillMonodromy p (a ε) ε κ).trace| = 2 * Real.cosh (2 * Real.pi * κ) ∧
        HasDerivAt a (-(hillSensitivityEps p (2 * Real.pi) (a ε - κ ^ 2) ε).trace /
          (hillSensitivityA p (2 * Real.pi) (a ε - κ ^ 2) ε).trace) ε := by
  obtain ⟨U, a, hU, hε₀U, haU, ha₀, hprops⟩ :=
    exists_isOpen_contDiffOn_contourA isOpen_univ (mem_univ (a₀, ε₀)) one_ne_zero
      (contDiff_transformedHillTrace hp κ).contDiffOn (by rwa [partialA_transformedHillTrace hp])
  refine ⟨U, a, hU, hε₀U, haU, ha₀, fun ε hε ↦ ?_⟩
  obtain ⟨-, hpa_ε, heq_ε, hode_ε⟩ := hprops ε hε
  rw [partialA_transformedHillTrace hp] at hpa_ε
  rw [contourSlopeA_def, partialEps_transformedHillTrace hp,
    partialA_transformedHillTrace hp] at hode_ε
  rw [transformedHillTrace_apply, transformedHillTrace_apply] at heq_ε
  exact ⟨hpa_ε, heq_ε ▸ hbdy, hode_ε⟩

/-- Extremal tongue-tip trace condition: at any local extremum $a_0$ of a differentiable stability
boundary curve $a \mapsto \epsilon(a)$ satisfying $\mathrm{Tr}[\Phi(2\pi, 0; a, \epsilon(a),
\kappa)] = c$ near $a_0$, the scalar trace derivative
$\partial_a \mathrm{Tr}[\Phi(2\pi, 0; a, \epsilon(a_0), \kappa)]|_{a = a_0}$ vanishes. -/
theorem trace_hillSensitivityA_transformed_eq_zero_of_isLocalExtr {p : ℝ → ℝ} (hp : Continuous p)
    {ε : ℝ → ℝ} {a₀ ε' κ c : ℝ}
    (hlevel : ∀ᶠ a in 𝓝 a₀, (transformedHillMonodromy p a (ε a) κ).trace = c)
    (hε : HasDerivAt ε ε' a₀) (hextr : IsLocalExtr ε a₀) :
    (hillSensitivityA p (2 * Real.pi) (a₀ - κ ^ 2) (ε a₀)).trace = 0 ∧
      deriv (fun a ↦ (transformedHillMonodromy p a (ε a₀) κ).trace) a₀ = 0 := by
  have hzero := partialA_eq_zero_of_isLocalExtr_level_curveEps
    (f := transformedHillTrace p κ) hlevel
    (differentiableAt_transformedHillTrace hp κ (a₀, ε a₀)) hε hextr
  exact ⟨by rwa [partialA_transformedHillTrace hp] at hzero,
    by simpa only [partialA_apply, transformedHillTrace_apply] using hzero⟩

/-- Universal nonvanishing of the full $2 \times 2$ matrix partial derivative
$\frac{\partial}{\partial a}\Phi(2\pi, 0; a, \epsilon, \kappa)$ at every $(a_0, \epsilon_0,
\kappa) \in \mathbb{R}^3$. -/
theorem deriv_transformedHillMonodromy_a_ne_zero {p : ℝ → ℝ} (hp : Continuous p) (a₀ ε₀ κ : ℝ) :
    deriv (fun a ↦ transformedHillMonodromy p a ε₀ κ) a₀ =
        hillSensitivityA p (2 * Real.pi) (a₀ - κ ^ 2) ε₀ ∧
      deriv (fun a ↦ transformedHillMonodromy p a ε₀ κ) a₀ ≠ 0 := by
  have h_eq : deriv (fun a ↦ transformedHillMonodromy p a ε₀ κ) a₀ =
      hillSensitivityA p (2 * Real.pi) (a₀ - κ ^ 2) ε₀ := by
    have h1 := partialA_comp_sub_sq (g := fun q : ℝ × ℝ ↦ hillMonodromy p q.1 q.2) κ
      ((contDiff_hillMonodromy hp).differentiable one_ne_zero (a₀ - κ ^ 2, ε₀))
    rw [partialA_apply, partialA_apply] at h1
    exact (congrArg (fun f ↦ deriv f a₀)
      (funext fun a ↦ transformedHillMonodromy_def p a ε₀ κ)).trans <| h1.trans <|
      (congrArg (fun f ↦ deriv f (a₀ - κ ^ 2))
        (funext fun a' ↦ hillMonodromy_def p a' ε₀)).trans
        (hillSensitivityA_def p (2 * Real.pi) (a₀ - κ ^ 2) ε₀).symm
  exact ⟨h_eq, h_eq ▸ hillSensitivityA_two_pi_ne_zero hp (a₀ - κ ^ 2) ε₀⟩

/-! ### 3. Discrepancy Witnesses for $|\mathrm{Tr}[\Theta(2\pi, 0)]| \le 2$ at Positive Damping -/

/-- General positive-damping discrepancy bridge: given any continuous `p` and $(b, \epsilon)$ with
$2 < |\mathrm{Tr}[\Theta_{\mathrm{undamped}}(2\pi, 0; b, \epsilon)]|$, there exists $\kappa > 0$
such that at $a = b + \kappa^2$ one has $|\mathrm{Tr}[\Theta(2\pi, 0; a, \epsilon, \kappa)]| < 2$
while $|\mathrm{Tr}[\Phi(2\pi, 0; a, \epsilon, \kappa)]| > 2\cosh(2\pi\kappa)$ and
$\bar{\sigma}(\Theta(2\pi, 0; a, \epsilon, \kappa)) > 1$. -/
theorem exists_pos_kappa_table1_discrepancy {p : ℝ → ℝ} (hp : Continuous p) {b ε : ℝ}
    (htr : 2 < |(hillMonodromy p b ε).trace|) :
    ∃ κ > 0, |(dampedHillMonodromy p (b + κ ^ 2) ε κ).trace| < 2 ∧
      2 * Real.cosh (2 * Real.pi * κ) < |(transformedHillMonodromy p (b + κ ^ 2) ε κ).trace| ∧
      1 < spectralRadius ℂ ((dampedHillMonodromy p (b + κ ^ 2) ε κ).map (algebraMap ℝ ℂ)) := by
  set R := |(hillMonodromy p b ε).trace|
  have hdisc : 0 < (hillMonodromy p b ε).trace ^ 2 - 4 := by
    have hsq : (2 : ℝ) ^ 2 < R ^ 2 := sq_lt_sq.2 <| by
      rw [abs_of_pos (by norm_num), abs_of_nonneg (abs_nonneg _)]
      exact htr
    dsimp [R] at hsq; rw [sq_abs] at hsq; linarith
  set u := Real.sqrt ((hillMonodromy p b ε).trace ^ 2 - 4)
  have hu_pos : 0 < u := Real.sqrt_pos.2 hdisc
  have hu_sq : u ^ 2 = (hillMonodromy p b ε).trace ^ 2 - 4 := Real.sq_sqrt hdisc.le
  set s := (2 * R + u) / 4
  have hs_gt_half : R / 2 < s := by dsimp [s]; linarith
  have hs_gt1 : 1 < s := by linarith
  have hs_pos : 0 < s := zero_lt_one.trans hs_gt1
  set κ := Real.log s / (2 * Real.pi)
  have hκ_pos : 0 < κ := div_pos (Real.log_pos hs_gt1) Real.two_pi_pos
  have hexp_κ : Real.exp (2 * Real.pi * κ) = s := by
    rw [show 2 * Real.pi * κ = Real.log s by dsimp [κ]; field_simp [Real.two_pi_pos.ne'],
      Real.exp_log hs_pos]
  have hexp_neg_κ : Real.exp (-2 * Real.pi * κ) = s⁻¹ := by
    rw [show -2 * Real.pi * κ = -(2 * Real.pi * κ) by ring, Real.exp_neg, hexp_κ]
  have htrans_tr : |(transformedHillMonodromy p (b + κ ^ 2) ε κ).trace| = R := by
    rw [transformedHillMonodromy_def, add_sub_cancel_right]
  have hdamped_lt2 : |(dampedHillMonodromy p (b + κ ^ 2) ε κ).trace| < 2 := by
    have habs := congrArg abs (trace_transformedHillMonodromy_eq hp (b + κ ^ 2) ε κ)
    rw [htrans_tr, abs_mul, hexp_κ, abs_of_pos hs_pos] at habs; nlinarith
  have hcosh_lt : 2 * Real.cosh (2 * Real.pi * κ) <
      |(transformedHillMonodromy p (b + κ ^ 2) ε κ).trace| := by
    rw [htrans_tr, ← exp_add_exp_neg_eq_two_mul_cosh, hexp_κ, hexp_neg_κ]
    have hss : s * s⁻¹ = 1 := mul_inv_cancel₀ hs_pos.ne'
    have hR_sq : R ^ 2 = (hillMonodromy p b ε).trace ^ 2 := sq_abs _
    have hquad : 0 < s * R - s ^ 2 - 1 := by
      rw [show s * R - s ^ 2 - 1 = 3 * u ^ 2 / 16 by dsimp [s]; nlinarith [hu_sq, hR_sq]]
      positivity
    exact lt_of_mul_lt_mul_left (by nlinarith [hss, hquad] : s * (s + s⁻¹) < s * R) hs_pos.le
  exact ⟨κ, hκ_pos, hdamped_lt2, hcosh_lt,
    one_lt_spectralRadius_dampedHillMonodromy_of_two_mul_cosh_lt hp hcosh_lt⟩

/-- Positive-spring-constant discrepancy bridge: given continuous `p`, $b \ge 0$, and $\epsilon \in
\mathbb{R}$ with $2 < |\mathrm{Tr}[\Theta_{\mathrm{undamped}}(2\pi, 0; b, \epsilon)]|$, there exist
$a > 0$ and $\kappa > 0$ with $|\mathrm{Tr}[\Theta(2\pi, 0; a, \epsilon, \kappa)]| < 2$,
$|\mathrm{Tr}[\Phi(2\pi, 0; a, \epsilon, \kappa)]| > 2\cosh(2\pi\kappa)$, and
$\bar{\sigma}(\Theta(2\pi, 0; a, \epsilon, \kappa)) > 1$. -/
theorem exists_pos_kappa_table1_discrepancy_of_two_lt_abs_trace {p : ℝ → ℝ} (hp : Continuous p)
    {b ε : ℝ} (hb : 0 ≤ b) (htr : 2 < |(hillMonodromy p b ε).trace|) :
    ∃ a > 0, ∃ κ > 0, |(dampedHillMonodromy p a ε κ).trace| < 2 ∧
      2 * Real.cosh (2 * Real.pi * κ) < |(transformedHillMonodromy p a ε κ).trace| ∧
      1 < spectralRadius ℂ ((dampedHillMonodromy p a ε κ).map (algebraMap ℝ ℂ)) := by
  obtain ⟨κ, hκ_pos, hlt2, hcosh, hsr⟩ := exists_pos_kappa_table1_discrepancy hp htr
  exact ⟨b + κ ^ 2, by positivity, κ, hκ_pos, hlt2, hcosh, hsr⟩

/-- Unconditional sinusoidal-forcing counterexample ($p = \cos$, continuous, $2\pi$-periodic, and
zero-mean) showing that at positive forcing $\epsilon > 0$ and positive damping $\kappa > 0$,
$|\mathrm{Tr}[\Theta(2\pi, 0; a, \epsilon, \kappa)]| < 2$ is compatible with
$|\mathrm{Tr}[\Phi(2\pi, 0; a, \epsilon, \kappa)]| > 2\cosh(2\pi\kappa)$ and unbounded damped
solutions. -/
theorem exists_cos_kapitza_table1_counterexample :
    Continuous Real.cos ∧ Function.Periodic Real.cos (2 * Real.pi) ∧
      (∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos t = 0) ∧
      ∃ a : ℝ, ∃ ε > 0, ∃ κ > 0, |(dampedHillMonodromy Real.cos a ε κ).trace| < 2 ∧
        2 * Real.cosh (2 * Real.pi * κ) < |(transformedHillMonodromy Real.cos a ε κ).trace| ∧
        1 < spectralRadius ℂ ((dampedHillMonodromy Real.cos a ε κ).map (algebraMap ℝ ℂ)) ∧
        ∃ θ : ℝ → ℝ, IsDampedHillSolution Real.cos a ε κ θ ∧ ∀ B : ℝ, ∃ t ≥ 0, B < |θ t| := by
  have hper : Function.Periodic Real.cos (2 * Real.pi) := Real.cos_periodic
  have hint : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos t = 0 := by
    rw [integral_cos, Real.sin_two_pi, Real.sin_zero, sub_self]
  have htr0 : 2 < |(hillMonodromy Real.cos (-1) 0).trace| :=
    (two_lt_trace_hillMonodromy_eps_zero_of_neg Real.cos (by norm_num : (-1 : ℝ) < 0)).trans_le
      (le_abs_self _)
  have hcont_eps : Continuous (fun ε : ℝ ↦ |(hillMonodromy Real.cos (-1) ε).trace|) :=
    continuous_abs.comp <| (contDiff_trace_hillMonodromy Real.continuous_cos).continuous.comp
      (continuous_const.prodMk continuous_id)
  obtain ⟨δ, hδ_pos, hball⟩ :=
    Metric.isOpen_iff.1 (isOpen_lt continuous_const hcont_eps) 0 htr0
  have htr_ε : 2 < |(hillMonodromy Real.cos (-1) (δ / 2)).trace| := hball <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
    exact half_lt_self hδ_pos
  obtain ⟨κ, hκ_pos, hlt2, hcosh, hsr⟩ := exists_pos_kappa_table1_discrepancy
    Real.continuous_cos htr_ε
  obtain ⟨θ, -, -, hθ_sol, -, hunb⟩ :=
    exists_dampedHill_exp_growth_of_two_mul_cosh_lt Real.continuous_cos hper hcosh
  exact ⟨Real.continuous_cos, hper, hint, -1 + κ ^ 2, δ / 2, half_pos hδ_pos, κ, hκ_pos, hlt2,
    hcosh, hsr, θ, hθ_sol, hunb⟩

end Papers.arxiv_2408_08390

end
