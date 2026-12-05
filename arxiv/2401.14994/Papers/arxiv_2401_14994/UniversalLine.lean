module

public import Papers.arxiv_2401_14994.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Lady in the Lake: Universal Line, Tributary Controls, and Flowfield

Formalization of the Universal Line (UL) strategy, adjoint analysis, equilibrium tributary controls,
repaired retrograde and forward tributary flowfields, bijective coverage of the UL region, and
Hamilton–Jacobi–Isaacs verification for the Lady in the Lake differential game (`arXiv:2401.14994`).

## Main declarations

- `Papers.arxiv_2401_14994.ulHeading`, `Papers.arxiv_2401_14994.ulTerminalCost`,
  `Papers.arxiv_2401_14994.ulTotalValue`,
  `Papers.arxiv_2401_14994.ulTrajR`: UL equilibrium heading $\psi_{\mathrm{UL}} = \pi$, terminal
  transit
  cost $\Phi_{\mathrm{UL}}(r_f) = r_f / \mu$, total time value $\pi / 2 + r / \mu$, and radial
  UL trajectory $r(t) = r_0 - \mu t$.
- `Papers.arxiv_2401_14994.ulTraj_isRelativeTrajectoryOn`,
  `Papers.arxiv_2401_14994.ulTraj_cartesianPos`,
  `Papers.arxiv_2401_14994.ulTerminalCost_le_of_reaches_origin`: forward dynamics, straight-line
  Cartesian
  motion to the origin, and transit-time optimality along the UL.
- `Papers.arxiv_2401_14994.ulTerminalLambdaR`,
  `Papers.arxiv_2401_14994.hasDerivAt_ulTerminalCost`,
  `Papers.arxiv_2401_14994.ul_nu_zero_solves`, `Papers.arxiv_2401_14994.ul_nu_sq_solutions`,
  `Papers.arxiv_2401_14994.ul_nu_solutions_iff`,
  `Papers.arxiv_2401_14994.ul_nonzero_nu_extraneous_of_gt`,
  `Papers.arxiv_2401_14994.ul_nonzero_nu_extraneous_counterexample`,
  `Papers.arxiv_2401_14994.ul_negative_nu_thetaDot_pos`: terminal adjoint differentiation,
  complete
  classification of real solutions to the terminal Hamiltonian equation, extraneous-root
  counterexample for $r_f > \mu$, and outward angular velocity of the negative branch for
  $r_f < \mu$.
- `Papers.arxiv_2401_14994.ulTrib_minTimeHamiltonian`,
  `Papers.arxiv_2401_14994.ulTrib_equilibrium_heading_iff`,
  `Papers.arxiv_2401_14994.ulTrib_adjoint_constant`: collapse of the min-time Hamiltonian to $\cos
  \psi + 1$
  independent of $\omega$, uniqueness of $\cos \psi = -1$, and constant adjoint ODEs.
- `Papers.arxiv_2401_14994.ulFlowR`, `Papers.arxiv_2401_14994.ulFlowTheta`,
  `Papers.arxiv_2401_14994.ulFlow_isRetrogradeTrajectoryOn`,
  `Papers.arxiv_2401_14994.ulFlow_forward_isRelativeTrajectoryOn`,
  `Papers.arxiv_2401_14994.existsUnique_ulFlow_of_mem_ulRegion`,
  `Papers.arxiv_2401_14994.ulRegion_eq_image_ulFlow`,
  `Papers.arxiv_2401_14994.ulFlow_printed_missing_r0_counterexample`: repaired UL tributary
  flowfield
  $(r_0 + \mu \tau, \tau)$, forward concatenation with the UL, bijective parameterization of
  `ulRegion μ`, and counterexample to the printed flowfield missing $r_0$.
- `Papers.arxiv_2401_14994.hasDerivAt_ulTotalValue_along_traj`,
  `Papers.arxiv_2401_14994.ulTotalValue_add_time_monotoneOn`,
  `Papers.arxiv_2401_14994.ulTotalValue_add_time_eq_const_of_cos_eq_neg_one`,
  `Papers.arxiv_2401_14994.ulTotalValue_add_time_const_iff_cos_eq_neg_one`: HJI verification
  showing
  $t \mapsto V_{\mathrm{UL}}(r(t)) + t$ is monotone along every trajectory and constant iff
  $\cos \psi \equiv -1$ (for continuous $\psi$).

## Source correspondence

- Proposition `\label{prop:UL}` and equations `\label{eq:UL_definition}`, `\label{eq:h_UL}`:
  `Papers.arxiv_2401_14994.ulHeading`, `Papers.arxiv_2401_14994.ulTerminalCost`,
  `Papers.arxiv_2401_14994.ulTotalValue`,
  `Papers.arxiv_2401_14994.ulTrajR`, `Papers.arxiv_2401_14994.ul_rDot_eq`,
  `Papers.arxiv_2401_14994.ul_thetaDot_eq_zero`,
  `Papers.arxiv_2401_14994.ulTraj_isRelativeTrajectoryOn`,
  `Papers.arxiv_2401_14994.ulTraj_cartesianPos`,
  `Papers.arxiv_2401_14994.ulTerminalCost_le_of_reaches_origin`.
- Section `\label{sec:Equilibrium_Control_for_UL_Tributaries}` and equations
  `\label{eq:λrf_UL}`, `\label{eq:ψ_UL}`:
  `Papers.arxiv_2401_14994.ulTerminalLambdaR`,
  `Papers.arxiv_2401_14994.hasDerivAt_ulTerminalCost`,
  `Papers.arxiv_2401_14994.ul_nu_zero_solves`, `Papers.arxiv_2401_14994.ul_nu_sq_solutions`,
  `Papers.arxiv_2401_14994.ul_nu_solutions_iff`,
  `Papers.arxiv_2401_14994.ul_nonzero_nu_extraneous_of_gt`,
  `Papers.arxiv_2401_14994.ul_nonzero_nu_extraneous_counterexample`,
  `Papers.arxiv_2401_14994.ul_negative_nu_thetaDot_pos`,
  `Papers.arxiv_2401_14994.ulTrib_minTimeHamiltonian`,
  `Papers.arxiv_2401_14994.ulTrib_equilibrium_heading_iff`,
  `Papers.arxiv_2401_14994.ulTrib_adjoint_constant`.
- Section `\label{sec:Equilibrium_Flowfield_UL}`, Lemma `\label{lem:UL_flowfield}`, and equation
  `\label{eq:UL_flowfield}`:
  `Papers.arxiv_2401_14994.ulFlowR`, `Papers.arxiv_2401_14994.ulFlowTheta`,
  `Papers.arxiv_2401_14994.ulFlow_isRetrogradeTrajectoryOn`,
  `Papers.arxiv_2401_14994.ulFlow_isRetrogradeTrajectoryOn_Icc`,
  `Papers.arxiv_2401_14994.ulFlow_forward_isRelativeTrajectoryOn`,
  `Papers.arxiv_2401_14994.ulFlow_forward_total_time`,
  `Papers.arxiv_2401_14994.ulFlow_theta_le_r_div_mu`,
  `Papers.arxiv_2401_14994.existsUnique_ulFlow_of_mem_ulRegion`,
  `Papers.arxiv_2401_14994.ulRegion_eq_image_ulFlow`,
  `Papers.arxiv_2401_14994.ulFlow_printed_missing_r0_counterexample`,
  `Papers.arxiv_2401_14994.hasDerivAt_ulTotalValue_along_traj`,
  `Papers.arxiv_2401_14994.ulTotalValue_add_time_monotoneOn`,
  `Papers.arxiv_2401_14994.ulTotalValue_add_time_const_iff_cos_eq_neg_one`.

## Formalization Notes

1. Terminal adjoint equation `\label{eq:ν_UL}`: squaring
   $\sqrt{1/\mu^2 + \nu^2/r_f^2} = (1 - \nu)/\mu$ yields the algebraic branch
   $\nu = 2 r_f^2 / (r_f^2 - \mu^2)$ in addition to $\nu = 0$. When $r_f > \mu$, this nonzero
   branch satisfies $1 - \nu < 0$ and is therefore an extraneous root of the unsquared equation
   (`ul_nonzero_nu_extraneous_of_gt`, `ul_nonzero_nu_extraneous_counterexample`). When
   $r_f < \mu$, the negative branch solves the unsquared equation but induces
   $\dot{\theta}(t_f) = (\mu^2 - r_f^2)/(\mu^2 + r_f^2) > 0$, moving away from $\theta = 0$
   rather than entering the Universal Line (`ul_negative_nu_thetaDot_pos`).
2. UL tributary flowfield `\label{lem:UL_flowfield}` / `\label{eq:UL_flowfield}`: the printed
   expression $r(\tau) = \mu \tau$ omits the initial condition $r(0) = r_0 \in [0, 1)$, so it
   evaluates to $0 \ne r_0$ at $\tau = 0$ and traces only the partition line $\theta = r / \mu$
   (`ulFlow_printed_missing_r0_counterexample`). The repaired retrograde flowfield is
   $r(\tau) = r_0 + \mu \tau$, $\theta(\tau) = \tau$.
-/

@[expose] public section

namespace Papers.arxiv_2401_14994

/-! ### 1. Universal Line Controls, Dynamics, and Transit Time -/

/-- Equilibrium relative heading $\psi_{\mathrm{UL}} = \pi$ on the Universal Line and its
tributaries, directing $L$ straight toward the origin. -/
noncomputable def ulHeading : ℝ := Real.pi

theorem ulHeading_def : ulHeading = Real.pi := rfl
@[simp, grind =] theorem cos_ulHeading : Real.cos ulHeading = -1 := Real.cos_pi
@[simp, grind =] theorem sin_ulHeading : Real.sin ulHeading = 0 := Real.sin_pi

/-- The Universal Line heading $\psi_{\mathrm{UL}} = \pi$ is admissible in $[-\pi, \pi]$. -/
theorem ulHeading_mem_admissiblePsi : ulHeading ∈ admissiblePsi :=
  ⟨by rw [ulHeading_def]; linarith [Real.pi_nonneg], le_rfl⟩

/-- Radial velocity under the UL heading is $\dot{r} = -\mu$. -/
@[simp, grind =] theorem ul_rDot_eq (μ : ℝ) : rDot μ ulHeading = -μ := by
  rw [ulHeading_def, rDot_pi]

/-- Relative angular velocity under the UL heading and control $\omega$ is $\dot{\theta} = -\omega$.
-/
@[simp, grind =] theorem ul_thetaDot_eq (μ r ω : ℝ) : thetaDot μ r ulHeading ω = -ω := by
  rw [ulHeading_def, thetaDot_pi]

/-- Under the UL equilibrium controls $(\psi_{\mathrm{UL}}, 0)$, $\dot{\theta} = 0$, keeping
the state on $\theta = 0$. -/
theorem ul_thetaDot_eq_zero (μ r : ℝ) : thetaDot μ r ulHeading 0 = 0 := by simp

/-- Terminal cost $\Phi_{\mathrm{UL}}(r_f) = r_f / \mu$: time to reach the origin from $r_f$. -/
noncomputable def ulTerminalCost (μ r_f : ℝ) : ℝ := r_f / μ
theorem ulTerminalCost_def (μ r_f : ℝ) : ulTerminalCost μ r_f = r_f / μ := rfl
@[simp, grind =] theorem ulTerminalCost_zero_right (μ : ℝ) : ulTerminalCost μ 0 = 0 := by
  simp [ulTerminalCost]

/-- Nonnegativity of `ulTerminalCost μ r_f` for $\mu \ge 0$ and $r_f \ge 0$. -/
theorem ulTerminalCost_nonneg {μ r_f : ℝ} (hμ : 0 ≤ μ) (hr : 0 ≤ r_f) :
    0 ≤ ulTerminalCost μ r_f := div_nonneg hr hμ

/-- Total time-to-antipodal value $V_{\mathrm{UL}}(r) = \pi / 2 + r / \mu$ on the UL region. -/
noncomputable def ulTotalValue (μ r : ℝ) : ℝ := Real.pi / 2 + r / μ
theorem ulTotalValue_def (μ r : ℝ) : ulTotalValue μ r = Real.pi / 2 + r / μ := rfl
theorem ulTotalValue_eq_add_ulTerminalCost (μ r : ℝ) :
    ulTotalValue μ r = Real.pi / 2 + ulTerminalCost μ r := rfl
@[simp, grind =] theorem ulTotalValue_zero_right (μ : ℝ) : ulTotalValue μ 0 = Real.pi / 2 := by
  simp [ulTotalValue]

/-- Forward-time radial coordinate $r(t) = r_0 - \mu t$ along the Universal Line. -/
def ulTrajR (μ r₀ t : ℝ) : ℝ := r₀ - μ * t
theorem ulTrajR_def (μ r₀ t : ℝ) : ulTrajR μ r₀ t = r₀ - μ * t := rfl
@[simp, grind =] theorem ulTrajR_zero (μ r₀ : ℝ) : ulTrajR μ r₀ 0 = r₀ := by simp [ulTrajR]

/-- The Universal Line trajectory reaches $r = 0$ at time $t = r_0 / \mu$ whenever $\mu \ne 0$. -/
@[simp, grind =] theorem ulTrajR_at_ulTerminalCost {μ : ℝ} (hμ : μ ≠ 0) (r₀ : ℝ) :
    ulTrajR μ r₀ (ulTerminalCost μ r₀) = 0 := by
  rw [ulTrajR_def, ulTerminalCost_def, mul_div_cancel₀ r₀ hμ, sub_self]

/-- Time derivative of `ulTrajR μ r₀` is $-\mu = \dot{r}(\mu, \psi_{\mathrm{UL}})$. -/
theorem hasDerivAt_ulTrajR (μ r₀ t : ℝ) : HasDerivAt (ulTrajR μ r₀) (rDot μ ulHeading) t := by
  rw [ul_rDot_eq]
  have h : HasDerivAt (ulTrajR μ r₀) (0 - μ * 1) t :=
    (hasDerivAt_const t r₀).fun_sub ((hasDerivAt_id' t).const_mul μ)
  simpa only [zero_sub, mul_one] using h

/-- For $\mu > 0$, $T < r_0 / \mu$, and $t \le T$, the UL radius $r_0 - \mu t$ stays positive. -/
theorem ulTrajR_pos {μ r₀ T t : ℝ} (hμ : 0 < μ) (hT : T < r₀ / μ) (ht : t ≤ T) :
    0 < ulTrajR μ r₀ t := by
  have hlt : μ * T < r₀ := (lt_div_iff₀' hμ).mp hT
  rw [ulTrajR_def]; nlinarith

/-- For $\mu > 0$, $r_0 \le 1$, and $0 \le t \le T < r_0 / \mu$, the UL trajectory remains in
`universalTerminalManifold`. -/
theorem ulTraj_mem_universalTerminalManifold {μ r₀ T t : ℝ} (hμ : 0 < μ) (hr₁ : r₀ ≤ 1)
    (hT : T < r₀ / μ) (ht₀ : 0 ≤ t) (htT : t ≤ T) :
    (ulTrajR μ r₀ t, (0 : ℝ)) ∈ universalTerminalManifold :=
  ⟨ulTrajR_pos hμ hT htT, by rw [ulTrajR_def]; nlinarith, rfl⟩

/-- On $[0, T]$ with $0 \le T < r_0 / \mu$ and $\mu > 0$, $(r_0 - \mu t, 0)$ with controls
$(\psi_{\mathrm{UL}}, 0)$ is a forward relative trajectory. -/
theorem ulTraj_isRelativeTrajectoryOn {μ r₀ T : ℝ} (hμ : 0 < μ) (hT₀ : 0 ≤ T) (hT : T < r₀ / μ) :
    IsRelativeTrajectoryOn μ 0 T (ulTrajR μ r₀) (fun _ ↦ 0) (fun _ ↦ ulHeading) (fun _ ↦ 0) := by
  rw [isRelativeTrajectoryOn_iff_Icc hT₀]
  refine ⟨fun t ht ↦ ulTrajR_pos hμ hT ht.2, fun t _ ↦ hasDerivAt_ulTrajR μ r₀ t, fun t _ ↦ ?_⟩
  rw [ul_thetaDot_eq_zero]; exact hasDerivAt_const t (0 : ℝ)

/-- In global Cartesian coordinates with stationary $M$ at angle $\varphi_0$, the UL trajectory
moves along a straight radial line at constant velocity $(-\mu \cos \varphi_0, -\mu \sin \varphi_0)$
to $(0, 0)$ at time $r_0 / \mu$. -/
theorem ulTraj_cartesianPos {μ : ℝ} (hμ : μ ≠ 0) (r₀ φ₀ t : ℝ) :
    cartesianPos (ulTrajR μ r₀ t) 0 φ₀ =
        ((r₀ - μ * t) * Real.cos φ₀, (r₀ - μ * t) * Real.sin φ₀) ∧
      HasDerivAt (fun s ↦ cartesianPos (ulTrajR μ r₀ s) 0 φ₀)
        (-μ * Real.cos φ₀, -μ * Real.sin φ₀) t ∧
      cartesianPos (ulTrajR μ r₀ (ulTerminalCost μ r₀)) 0 φ₀ = (0, 0) := by
  refine ⟨by simp [cartesianPos_def, ulTrajR_def], ?_,
    by rw [ulTrajR_at_ulTerminalCost hμ r₀, cartesianPos_zero_left]⟩
  have hr := hasDerivAt_ulTrajR μ r₀ t
  rw [ul_rDot_eq] at hr
  have hfun : (fun s ↦ cartesianPos (ulTrajR μ r₀ s) 0 φ₀) =
      fun s ↦ (ulTrajR μ r₀ s * Real.cos φ₀, ulTrajR μ r₀ s * Real.sin φ₀) := by
    ext s <;> simp [cartesianPos_def]
  rw [hfun]; exact (hr.mul_const (Real.cos φ₀)).prodMk (hr.mul_const (Real.sin φ₀))

/-- Along any curve with $\dot{r}(t) = \mu \cos \psi(t)$ on $[t_0, t_1]$ ($\mu \ge 0$),
$r(t) + \mu t$ is monotone nondecreasing. -/
theorem radial_add_mul_time_monotoneOn {μ t₀ t₁ : ℝ} {r ψ : ℝ → ℝ} (hμ : 0 ≤ μ)
    (hr : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt r (rDot μ (ψ t)) t) :
    MonotoneOn (fun t ↦ r t + μ * t) (Set.Icc t₀ t₁) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₀ t₁)
  · exact fun t ht' ↦
      ((hr t ht').fun_add ((hasDerivAt_id' t).const_mul μ)).continuousAt.continuousWithinAt
  · exact fun t ht' ↦
      ((hr t (interior_subset ht')).fun_add ((hasDerivAt_id' t).const_mul μ)).hasDerivWithinAt
  · intro t _; rw [rDot_def]; nlinarith [Real.neg_one_le_cos (ψ t)]

/-- Transit-time optimality on the Universal Line: for $\mu > 0$, any trajectory with $r(0) = r_0$,
$r(T) = 0$ ($T \ge 0$), and $\dot{r}(t) = \mu \cos \psi(t)$ on $[0, T]$ satisfies
$r_0 / \mu \le T$. -/
theorem ulTerminalCost_le_of_reaches_origin {μ r₀ T : ℝ} {r ψ : ℝ → ℝ} (hμ : 0 < μ) (hT : 0 ≤ T)
    (hstart : r 0 = r₀) (hend : r T = 0)
    (hr : ∀ t ∈ Set.Icc 0 T, HasDerivAt r (rDot μ (ψ t)) t) :
    ulTerminalCost μ r₀ ≤ T := by
  have hle := radial_add_mul_time_monotoneOn hμ.le hr ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  rw [ulTerminalCost_def, div_le_iff₀' hμ]; linarith

/-! ### 2. Adjoint Analysis and Equilibrium Heading for UL Tributaries -/

/-- Terminal radial adjoint value $\lambda_{r_f} = 1 / \mu$ on the UL terminal manifold. -/
noncomputable def ulTerminalLambdaR (μ : ℝ) : ℝ := 1 / μ
theorem ulTerminalLambdaR_def (μ : ℝ) : ulTerminalLambdaR μ = 1 / μ := rfl

/-- The derivative of $\Phi_{\mathrm{UL}}(r_f) = r_f / \mu$ equals $\lambda_{r_f} = 1 / \mu$. -/
theorem hasDerivAt_ulTerminalCost (μ r_f : ℝ) :
    HasDerivAt (ulTerminalCost μ) (ulTerminalLambdaR μ) r_f :=
  (hasDerivAt_id' r_f).div_const μ

/-- For $\mu > 0$ and any $r_f$, $\nu = 0$ solves
$\sqrt{1 / \mu^2 + \nu^2 / r_f^2} = (1 - \nu) / \mu$. -/
theorem ul_nu_zero_solves {μ : ℝ} (hμ : 0 < μ) (r_f : ℝ) :
    Real.sqrt (1 / μ ^ 2 + (0 : ℝ) ^ 2 / r_f ^ 2) = (1 - 0) / μ := by
  rw [zero_pow two_ne_zero, zero_div, add_zero, sub_zero, one_div, one_div, ← inv_pow,
    Real.sqrt_sq (inv_nonneg.mpr hμ.le)]

/-- Solutions of the squared terminal Hamiltonian equation for $\mu > 0$, $r_f > 0$,
$r_f \ne \mu$: $\nu = 0$ or $\nu = 2 r_f^2 / (r_f^2 - \mu^2)$. -/
theorem ul_nu_sq_solutions {μ r_f ν : ℝ} (hμ : 0 < μ) (hr : 0 < r_f) (hne : r_f ≠ μ) :
    1 / μ ^ 2 + ν ^ 2 / r_f ^ 2 = ((1 - ν) / μ) ^ 2 ↔
      ν = 0 ∨ ν = 2 * r_f ^ 2 / (r_f ^ 2 - μ ^ 2) := by
  have hdiff : r_f ^ 2 - μ ^ 2 ≠ 0 := fun h0 ↦
    (mul_eq_zero.mp (show (r_f - μ) * (r_f + μ) = 0 by linarith)).elim
      (fun h1 ↦ hne (sub_eq_zero.mp h1)) (fun h2 ↦ by linarith)
  have hμ2 : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ.ne'
  have hr2 : r_f ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  have hclear : 1 / μ ^ 2 + ν ^ 2 / r_f ^ 2 = ((1 - ν) / μ) ^ 2 ↔
      ν * (ν * (r_f ^ 2 - μ ^ 2) - 2 * r_f ^ 2) = 0 := by
    constructor
    · intro h
      have hmul := congrArg (· * (μ ^ 2 * r_f ^ 2)) h
      have hlhs : (1 / μ ^ 2 + ν ^ 2 / r_f ^ 2) * (μ ^ 2 * r_f ^ 2) =
          r_f ^ 2 + ν ^ 2 * μ ^ 2 := by field_simp
      have hrhs : ((1 - ν) / μ) ^ 2 * (μ ^ 2 * r_f ^ 2) = (1 - ν) ^ 2 * r_f ^ 2 := by field_simp
      rw [hlhs, hrhs] at hmul; linarith
    · intro h; field_simp; linarith
  rw [hclear, mul_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.imp id (eq_div_of_mul_eq hdiff),
    fun h ↦ h.imp id (fun h' ↦ by rw [h', div_mul_cancel₀ _ hdiff])⟩

private lemma ul_nu_sq_at_eq {μ ν : ℝ} (hμ : 0 < μ) :
    1 / μ ^ 2 + ν ^ 2 / μ ^ 2 = ((1 - ν) / μ) ^ 2 ↔ ν = 0 := by
  have hμ2 : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ.ne'
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; ring⟩
  have hmul := congrArg (· * μ ^ 2) h
  have hlhs : (1 / μ ^ 2 + ν ^ 2 / μ ^ 2) * μ ^ 2 = 1 + ν ^ 2 := by field_simp
  have hrhs : ((1 - ν) / μ) ^ 2 * μ ^ 2 = (1 - ν) ^ 2 := by field_simp
  rw [hlhs, hrhs] at hmul; linarith

/-- Complete characterization of real solutions $\nu$ to
$\sqrt{1 / \mu^2 + \nu^2 / r_f^2} = (1 - \nu) / \mu$ for $\mu > 0$, $r_f > 0$:
$\nu = 0$, plus $\nu = 2 r_f^2 / (r_f^2 - \mu^2)$ iff $r_f < \mu$. -/
theorem ul_nu_solutions_iff {μ r_f ν : ℝ} (hμ : 0 < μ) (hr : 0 < r_f) :
    Real.sqrt (1 / μ ^ 2 + ν ^ 2 / r_f ^ 2) = (1 - ν) / μ ↔
      ν = 0 ∨ (r_f < μ ∧ ν = 2 * r_f ^ 2 / (r_f ^ 2 - μ ^ 2)) := by
  have hnonneg : 0 ≤ 1 / μ ^ 2 + ν ^ 2 / r_f ^ 2 := by positivity
  have hsqrt_iff : Real.sqrt (1 / μ ^ 2 + ν ^ 2 / r_f ^ 2) = (1 - ν) / μ ↔
      ν ≤ 1 ∧ 1 / μ ^ 2 + ν ^ 2 / r_f ^ 2 = ((1 - ν) / μ) ^ 2 := by
    refine ⟨fun h ↦ ?_, fun ⟨hν, hsq⟩ ↦ by rw [hsq, Real.sqrt_sq (div_nonneg (by linarith) hμ.le)]⟩
    have h0 : 0 ≤ (1 - ν) / μ := h ▸ Real.sqrt_nonneg _
    have h1 := (div_nonneg_iff.mp h0).elim (fun ⟨a, _⟩ ↦ a) (fun ⟨_, b⟩ ↦ by linarith)
    exact ⟨by linarith, by rw [← Real.sq_sqrt hnonneg, h]⟩
  rw [hsqrt_iff]
  rcases lt_trichotomy r_f μ with hlt | rfl | hgt
  · rw [ul_nu_sq_solutions hμ hr hlt.ne]
    refine ⟨fun ⟨_, h⟩ ↦ h.imp id (fun h' ↦ ⟨hlt, h'⟩), ?_⟩
    rintro (rfl | ⟨_, rfl⟩)
    · exact ⟨zero_le_one, Or.inl rfl⟩
    · have hν_neg : 2 * r_f ^ 2 / (r_f ^ 2 - μ ^ 2) < 0 :=
        div_neg_of_pos_of_neg (by positivity) (by nlinarith)
      exact ⟨by linarith, Or.inr rfl⟩
  · rw [ul_nu_sq_at_eq hμ]
    exact ⟨fun ⟨_, h⟩ ↦ Or.inl h, fun h ↦ h.elim (fun h0 ↦ ⟨h0 ▸ zero_le_one, h0⟩)
      (fun ⟨hlt, _⟩ ↦ absurd hlt (lt_irrefl _))⟩
  · rw [ul_nu_sq_solutions hμ hr hgt.ne']
    refine ⟨?_, fun h ↦ h.elim (fun h0 ↦ ⟨h0 ▸ zero_le_one, Or.inl h0⟩)
      (fun ⟨hlt, _⟩ ↦ by linarith)⟩
    rintro ⟨hν, rfl | rfl⟩
    · exact Or.inl rfl
    · have hgt1 : 1 < 2 * r_f ^ 2 / (r_f ^ 2 - μ ^ 2) := by
        rw [one_lt_div (by nlinarith)]; nlinarith
      linarith

/-- When $0 < \mu \le r_f$, $\nu = 0$ is the unique real solution of
$\sqrt{1 / \mu^2 + \nu^2 / r_f^2} = (1 - \nu) / \mu$. -/
theorem ul_nu_eq_zero_iff_of_le {μ r_f ν : ℝ} (hμ : 0 < μ) (hle : μ ≤ r_f) :
    Real.sqrt (1 / μ ^ 2 + ν ^ 2 / r_f ^ 2) = (1 - ν) / μ ↔ ν = 0 := by
  rw [ul_nu_solutions_iff hμ (hμ.trans_le hle)]
  exact ⟨fun h ↦ h.elim id (fun ⟨hlt, _⟩ ↦ absurd hlt (not_lt.mpr hle)), Or.inl⟩

/-- Erratum (extraneous branch for $r_f > \mu$): for $0 < \mu < r_f$,
$\nu = 2 r_f^2 / (r_f^2 - \mu^2)$ satisfies $1 - \nu < 0$ and fails the unsquared equation. -/
theorem ul_nonzero_nu_extraneous_of_gt {μ r_f : ℝ} (hμ : 0 < μ) (hgt : μ < r_f) :
    let ν := 2 * r_f ^ 2 / (r_f ^ 2 - μ ^ 2)
    1 - ν < 0 ∧ Real.sqrt (1 / μ ^ 2 + ν ^ 2 / r_f ^ 2) ≠ (1 - ν) / μ := by
  intro ν
  have hν_gt : 1 < ν := by
    change 1 < 2 * r_f ^ 2 / (r_f ^ 2 - μ ^ 2); rw [one_lt_div (by nlinarith)]; nlinarith
  have hneg : 1 - ν < 0 := by linarith
  refine ⟨hneg, fun heq ↦ ?_⟩
  have h0 := Real.sqrt_nonneg (1 / μ ^ 2 + ν ^ 2 / r_f ^ 2)
  have hrhs := div_neg_of_neg_of_pos hneg hμ
  linarith

/-- Concrete extraneous-root counterexample at $\mu = 1 / 2$, $r_f = 3 / 4$ ($\nu = 18 / 5$). -/
theorem ul_nonzero_nu_extraneous_counterexample :
    let μ : ℝ := 1 / 2
    let r_f : ℝ := 3 / 4
    let ν : ℝ := 2 * r_f ^ 2 / (r_f ^ 2 - μ ^ 2)
    ν = 18 / 5 ∧ (1 - ν) / μ = -26 / 5 ∧
      Real.sqrt (1 / μ ^ 2 + ν ^ 2 / r_f ^ 2) = 26 / 5 ∧
      Real.sqrt (1 / μ ^ 2 + ν ^ 2 / r_f ^ 2) ≠ (1 - ν) / μ := by
  intro μ r_f ν
  have hν : ν = 18 / 5 := by norm_num [ν, μ, r_f]
  have hrhs : (1 - ν) / μ = -26 / 5 := by rw [hν]; norm_num [μ]
  have hlhs : Real.sqrt (1 / μ ^ 2 + ν ^ 2 / r_f ^ 2) = 26 / 5 := by
    rw [hν, show 1 / μ ^ 2 + (18 / 5 : ℝ) ^ 2 / r_f ^ 2 = (26 / 5 : ℝ) ^ 2 by norm_num [μ, r_f],
      Real.sqrt_sq (by norm_num)]
  exact ⟨hν, hrhs, hlhs, by rw [hlhs, hrhs]; norm_num⟩

/-- For $0 < r_f < \mu$, the negative branch $\nu = 2 r_f^2 / (r_f^2 - \mu^2) < 0$ yields
$\dot{\theta} \ge (\mu^2 - r_f^2) / (\mu^2 + r_f^2) > 0$ for all $\omega \in [-1, 1]$, moving away
from $\theta = 0$. -/
theorem ul_negative_nu_thetaDot_pos {μ r_f ψ ω : ℝ} (hμ : 0 < μ) (hr : 0 < r_f) (hlt : r_f < μ)
    (hω : ω ∈ admissibleOmega)
    (hsin : Real.sin ψ =
      -(2 * r_f ^ 2 / (r_f ^ 2 - μ ^ 2)) /
        (r_f * Real.sqrt (1 / μ ^ 2 + (2 * r_f ^ 2 / (r_f ^ 2 - μ ^ 2)) ^ 2 / r_f ^ 2))) :
    2 * r_f ^ 2 / (r_f ^ 2 - μ ^ 2) < 0 ∧
      thetaDot μ r_f ψ 1 = (μ ^ 2 - r_f ^ 2) / (μ ^ 2 + r_f ^ 2) ∧
      0 < thetaDot μ r_f ψ ω := by
  set ν := 2 * r_f ^ 2 / (r_f ^ 2 - μ ^ 2)
  have hden : r_f ^ 2 - μ ^ 2 < 0 := by nlinarith
  have hν_neg : ν < 0 := div_neg_of_pos_of_neg (by positivity) hden
  have hsqrt := (ul_nu_solutions_iff hμ hr).mpr (Or.inr ⟨hlt, rfl⟩)
  have hsum_pos : 0 < μ ^ 2 + r_f ^ 2 := by positivity
  have hdiff_pos : 0 < μ ^ 2 - r_f ^ 2 := by nlinarith
  have hne : r_f ^ 2 - μ ^ 2 ≠ 0 := hden.ne
  have hne' : μ ^ 2 - r_f ^ 2 ≠ 0 := hdiff_pos.ne'
  have hsum_ne : μ ^ 2 + r_f ^ 2 ≠ 0 := hsum_pos.ne'
  have hμ_ne : μ ≠ 0 := hμ.ne'
  have hr_ne : r_f ≠ 0 := hr.ne'
  have hsin_eq : Real.sin ψ = 2 * μ * r_f / (μ ^ 2 + r_f ^ 2) := by
    rw [hsin, hsqrt]
    have h1 : 1 - ν = (μ ^ 2 + r_f ^ 2) / (μ ^ 2 - r_f ^ 2) := by
      change 1 - 2 * r_f ^ 2 / (r_f ^ 2 - μ ^ 2) = _; field_simp; ring
    have h2 : -ν = 2 * r_f ^ 2 / (μ ^ 2 - r_f ^ 2) := by
      change -(2 * r_f ^ 2 / (r_f ^ 2 - μ ^ 2)) = _; field_simp; ring
    rw [h1, h2]; field_simp
  have htd1 : thetaDot μ r_f ψ 1 = (μ ^ 2 - r_f ^ 2) / (μ ^ 2 + r_f ^ 2) := by
    rw [thetaDot_def, hsin_eq]; field_simp; ring
  have hle : thetaDot μ r_f ψ 1 ≤ thetaDot μ r_f ψ ω := by
    rw [thetaDot_def, thetaDot_def]; linarith [hω.2]
  exact ⟨hν_neg, htd1, lt_of_lt_of_le (by rw [htd1]; exact div_pos hdiff_pos hsum_pos) hle⟩

/-- With $\lambda_r = 1 / \mu$ and $\lambda_\theta = 0$ ($\mu \ne 0$), `minTimeHamiltonian`
equals $\cos \psi + 1$ for all $r, \psi, \omega$, independent of $\omega$. -/
theorem ulTrib_minTimeHamiltonian {μ : ℝ} (hμ : μ ≠ 0) (r ψ ω : ℝ) :
    minTimeHamiltonian μ r (1 / μ) 0 ψ ω = Real.cos ψ + 1 := by
  rw [minTimeHamiltonian_zero_lambdaTheta, ← mul_assoc, one_div_mul_cancel hμ, one_mul]

/-- Nonnegativity of the UL tributary Hamiltonian $\cos \psi + 1 \ge 0$ when $\mu \ne 0$. -/
theorem ulTrib_minTimeHamiltonian_nonneg {μ : ℝ} (hμ : μ ≠ 0) (r ψ ω : ℝ) :
    0 ≤ minTimeHamiltonian μ r (1 / μ) 0 ψ ω := by
  rw [ulTrib_minTimeHamiltonian hμ]; linarith [Real.neg_one_le_cos ψ]

/-- Equilibrium heading along UL tributaries ($\mu \ne 0$):
`minTimeHamiltonian μ r (1 / μ) 0 ψ ω = 0 ↔ cos ψ = -1 ∧ sin ψ = 0`. -/
theorem ulTrib_equilibrium_heading_iff {μ : ℝ} (hμ : μ ≠ 0) (r ψ ω : ℝ) :
    minTimeHamiltonian μ r (1 / μ) 0 ψ ω = 0 ↔ Real.cos ψ = -1 ∧ Real.sin ψ = 0 := by
  rw [ulTrib_minTimeHamiltonian hμ]
  refine ⟨fun h ↦ ?_, fun ⟨hcos, _⟩ ↦ by linarith⟩
  have hcos : Real.cos ψ = -1 := by linarith
  exact ⟨hcos, sq_eq_zero_iff.mp (by nlinarith [Real.cos_sq_add_sin_sq ψ, hcos])⟩

/-- Constant adjoints $\lambda_r \equiv 1 / \mu$, $\lambda_\theta \equiv 0$ satisfy both adjoint
ODEs and $\partial \mathscr{H} / \partial r = 0$. -/
theorem ulTrib_adjoint_constant {μ : ℝ} (hμ : μ ≠ 0) (r ψ ω t : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ ulTerminalLambdaR μ) ((0 : ℝ) * (μ / r ^ 2) * Real.sin ψ) t ∧
      HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t ∧
      HasDerivAt (fun r' : ℝ ↦ minTimeHamiltonian μ r' (ulTerminalLambdaR μ) 0 ψ ω) 0 r := by
  refine ⟨by simpa only [zero_mul] using hasDerivAt_const t (ulTerminalLambdaR μ),
    hasDerivAt_const t (0 : ℝ), ?_⟩
  have hconst : (fun r' : ℝ ↦ minTimeHamiltonian μ r' (ulTerminalLambdaR μ) 0 ψ ω) =
      fun _ ↦ Real.cos ψ + 1 := funext fun r' ↦ ulTrib_minTimeHamiltonian hμ r' ψ ω
  rw [hconst]; exact hasDerivAt_const r (Real.cos ψ + 1)

/-! ### 3. Repaired UL Tributary Flowfield, Region Coverage, and HJI Verification -/

/-- Repaired retrograde radial coordinate $r(\tau) = r_0 + \mu \tau$ along a UL tributary starting
from terminal radius $r_0$ on $\theta = 0$. -/
def ulFlowR (μ r₀ τ : ℝ) : ℝ := r₀ + μ * τ
theorem ulFlowR_def (μ r₀ τ : ℝ) : ulFlowR μ r₀ τ = r₀ + μ * τ := rfl
@[simp, grind =] theorem ulFlowR_zero (μ r₀ : ℝ) : ulFlowR μ r₀ 0 = r₀ := by simp [ulFlowR]

/-- Retrograde angular coordinate $\theta(\tau) = \tau$ along a UL tributary under $\omega^* = 1$.
-/
def ulFlowTheta (τ : ℝ) : ℝ := τ
theorem ulFlowTheta_def (τ : ℝ) : ulFlowTheta τ = τ := rfl
@[simp, grind =] theorem ulFlowTheta_zero : ulFlowTheta 0 = 0 := rfl

/-- Retrograde derivative of `ulFlowR μ r₀` is $\mu = -\dot{r}(\mu, \psi_{\mathrm{UL}})$. -/
theorem hasDerivAt_ulFlowR (μ r₀ τ : ℝ) : HasDerivAt (ulFlowR μ r₀) μ τ := by
  have h : HasDerivAt (ulFlowR μ r₀) (0 + μ * 1) τ :=
    (hasDerivAt_const τ r₀).fun_add ((hasDerivAt_id' τ).const_mul μ)
  simpa only [zero_add, mul_one] using h

/-- Retrograde derivative of `ulFlowTheta` is $1 = -\dot{\theta}(\mu, r, \psi_{\mathrm{UL}}, 1)$. -/
theorem hasDerivAt_ulFlowTheta (τ : ℝ) : HasDerivAt ulFlowTheta 1 τ := hasDerivAt_id' τ

/-- Repaired UL tributary retrograde flowfield on $[0, T]$ for positive terminal radius $r_0 > 0$:
$(r_0 + \mu \tau, \tau)$ solves the retrograde dynamics with controls $(\psi_{\mathrm{UL}}, 1)$. -/
theorem ulFlow_isRetrogradeTrajectoryOn {μ r₀ T : ℝ} (hμ : 0 < μ) (hr₀ : 0 < r₀) (hT : 0 ≤ T) :
    IsRetrogradeTrajectoryOn μ 0 T (ulFlowR μ r₀) ulFlowTheta (fun _ ↦ ulHeading) (fun _ ↦ 1) := by
  rw [isRetrogradeTrajectoryOn_iff_Icc hT]
  exact ⟨fun τ hτ ↦ by rw [ulFlowR_def]; nlinarith [hτ.1],
    fun τ _ ↦ by rw [ul_rDot_eq, neg_neg]; exact hasDerivAt_ulFlowR μ r₀ τ,
    fun τ _ ↦ by rw [ul_thetaDot_eq, neg_neg]; exact hasDerivAt_ulFlowTheta τ⟩

/-- Repaired UL tributary retrograde flowfield on any positive interval $[\varepsilon, T]$ with
$0 < \varepsilon \le T$ and $r_0 \ge 0$ (including the partition-line boundary $r_0 = 0$). -/
theorem ulFlow_isRetrogradeTrajectoryOn_Icc {μ r₀ ε T : ℝ} (hμ : 0 < μ) (hr₀ : 0 ≤ r₀)
    (hε : 0 < ε) (hT : ε ≤ T) :
    IsRetrogradeTrajectoryOn μ ε T (ulFlowR μ r₀) ulFlowTheta (fun _ ↦ ulHeading) (fun _ ↦ 1) := by
  rw [isRetrogradeTrajectoryOn_iff_Icc hT]
  exact ⟨fun τ hτ ↦ by rw [ulFlowR_def]; nlinarith [hτ.1],
    fun τ _ ↦ by rw [ul_rDot_eq, neg_neg]; exact hasDerivAt_ulFlowR μ r₀ τ,
    fun τ _ ↦ by rw [ul_thetaDot_eq, neg_neg]; exact hasDerivAt_ulFlowTheta τ⟩

/-- Forward-time UL tributary trajectory on $[0, T]$ ($\mu > 0$, $r_0 > 0$, $T \ge 0$) from
$(r_0 + \mu T, T)$ to $(r_0, 0)$ under $(\psi_{\mathrm{UL}}, 1)$. -/
theorem ulFlow_forward_isRelativeTrajectoryOn {μ r₀ T : ℝ} (hμ : 0 < μ) (hr₀ : 0 < r₀)
    (hT : 0 ≤ T) :
    IsRelativeTrajectoryOn μ 0 T
      (fun t ↦ ulFlowR μ r₀ (T - t)) (fun t ↦ ulFlowTheta (T - t))
      (fun _ ↦ ulHeading) (fun _ ↦ 1) :=
  (ulFlow_isRetrogradeTrajectoryOn hμ hr₀ hT).toForward

/-- Total transit time along a UL tributary followed by the UL:
$T + r_0 / \mu = (r_0 + \mu T) / \mu$. -/
theorem ulFlow_forward_total_time {μ : ℝ} (hμ : μ ≠ 0) (r₀ T : ℝ) :
    T + ulTerminalCost μ r₀ = ulTerminalCost μ (ulFlowR μ r₀ T) ∧
      Real.pi / 2 + (T + ulTerminalCost μ r₀) = ulTotalValue μ (ulFlowR μ r₀ T) := by
  have h : T + ulTerminalCost μ r₀ = ulTerminalCost μ (ulFlowR μ r₀ T) := by
    rw [ulTerminalCost_def, ulTerminalCost_def, ulFlowR_def]; field_simp; ring
  exact ⟨h, by rw [ulTotalValue_eq_add_ulTerminalCost, h]⟩

/-- Every point on the repaired UL flowfield ($\mu > 0$, $r_0 \ge 0$) satisfies
$\theta(\tau) \le r(\tau) / \mu$. -/
theorem ulFlow_theta_le_r_div_mu {μ r₀ : ℝ} (hμ : 0 < μ) (hr₀ : 0 ≤ r₀) (τ : ℝ) :
    ulFlowTheta τ ≤ ulFlowR μ r₀ τ / μ := by
  rw [ulFlowTheta_def, ulFlowR_def, le_div_iff₀ hμ]; nlinarith

/-- Bijective parameterization of `ulRegion μ` ($\mu > 0$): each $p \in \mathrm{ulRegion}\,\mu$
has a unique $(r_0, \tau) \in [0, 1] \times [0, \pi]$ via the repaired flowfield. -/
theorem existsUnique_ulFlow_of_mem_ulRegion {μ : ℝ} {p : ℝ × ℝ} (hμ : 0 < μ)
    (hp : p ∈ ulRegion μ) :
    ∃! q : ℝ × ℝ, q.1 ∈ Set.Icc (0 : ℝ) 1 ∧ q.2 ∈ Set.Icc (0 : ℝ) Real.pi ∧
      ulFlowR μ q.1 q.2 = p.1 ∧ ulFlowTheta q.2 = p.2 := by
  rcases hp with ⟨_, hr₁, hθ₀, hθr, hθπ⟩
  have hμθ_le := (le_div_iff₀' hμ).mp hθr
  refine ⟨(p.1 - μ * p.2, p.2), ⟨⟨by linarith, by nlinarith⟩, ⟨hθ₀, hθπ⟩,
    by rw [ulFlowR_def]; ring, rfl⟩, ?_⟩
  rintro ⟨r₀, τ⟩ ⟨_, _, hr_eq, hθ_eq⟩
  rw [ulFlowTheta_def] at hθ_eq; rw [ulFlowR_def, hθ_eq] at hr_eq
  exact Prod.ext (by linarith) hθ_eq

/-- For $\mu > 0$ and $(r, \theta) \in \mathrm{ulRegion}\,\mu$ with $r < 1 \lor 0 < \theta$, the
terminal radius satisfies $r - \mu \theta < 1$. -/
theorem ulFlow_terminal_radius_lt_one {μ : ℝ} {p : ℝ × ℝ} (hμ : 0 < μ) (hp : p ∈ ulRegion μ)
    (hne : p.1 < 1 ∨ 0 < p.2) : p.1 - μ * p.2 < 1 := by
  rcases hp with ⟨_, hr₁, hθ₀, _, _⟩
  rcases hne with h1 | h2 <;> nlinarith

/-- Image characterization of `ulRegion μ` for $\mu > 0$ via the repaired UL flowfield. -/
theorem ulRegion_eq_image_ulFlow {μ : ℝ} (hμ : 0 < μ) (p : ℝ × ℝ) :
    p ∈ ulRegion μ ↔
      ∃ r₀ ∈ Set.Icc (0 : ℝ) 1, ∃ τ ∈ Set.Icc (0 : ℝ) Real.pi,
        ulFlowR μ r₀ τ = p.1 ∧ ulFlowTheta τ = p.2 ∧ ulFlowR μ r₀ τ ≤ 1 := by
  constructor
  · intro hp
    obtain ⟨⟨r₀, τ⟩, ⟨hr₀, hτ, hr_eq, hθ_eq⟩, _⟩ := existsUnique_ulFlow_of_mem_ulRegion hμ hp
    exact ⟨r₀, hr₀, τ, hτ, hr_eq, hθ_eq, hr_eq.symm ▸ hp.2.1⟩
  · rintro ⟨r₀, hr₀, τ, hτ, hr_eq, hθ_eq, hr_le⟩
    rw [mem_ulRegion]
    exact ⟨by rw [← hr_eq, ulFlowR_def]; nlinarith [hr₀.1, hτ.1], hr_eq ▸ hr_le,
      by rw [← hθ_eq, ulFlowTheta_def]; exact hτ.1,
      by rw [← hr_eq, ← hθ_eq]; exact ulFlow_theta_le_r_div_mu hμ hr₀.1 τ,
      by rw [← hθ_eq, ulFlowTheta_def]; exact hτ.2⟩

/-- Erratum (missing initial condition $r_0$ in the printed flowfield): $(\mu \tau, \tau)$ vanishes
at $\tau = 0$ and misses $(1 / 2, 1 / 2) \in \mathrm{ulRegion}\,(1 / 2)$. -/
theorem ulFlow_printed_missing_r0_counterexample :
    (∀ μ : ℝ, ∀ r₀ ∈ Set.Ioo (0 : ℝ) 1, (fun τ ↦ μ * τ) 0 ≠ r₀) ∧
      ((1 / 2 : ℝ) * 0 ≠ 1 / 4) ∧
      ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ ulRegion (1 / 2) ∧
      ((1 / 2 : ℝ) < (1 / 2 : ℝ) / (1 / 2 : ℝ)) ∧
      ¬ ∃ τ : ℝ, 0 ≤ τ ∧ (1 / 2 : ℝ) * τ = 1 / 2 ∧ τ = 1 / 2 := by
  refine ⟨fun _ r₀ hr₀ ↦ by simp [hr₀.1.ne], by norm_num, ?_, by norm_num, ?_⟩
  · rw [mem_ulRegion]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by linarith [Real.two_le_pi]⟩
  · rintro ⟨τ, _, hmul, rfl⟩; norm_num at hmul

/-- HJI verification along an arbitrary relative trajectory: for $\mu \ne 0$,
$\frac{\mathrm{d}}{\mathrm{d}t}(V_{\mathrm{UL}}(r(t)) + t) = \cos \psi(t) + 1$. -/
theorem hasDerivAt_ulTotalValue_along_traj {μ t₀ t₁ t : ℝ} {r θ ψ ω : ℝ → ℝ} (hμ : μ ≠ 0)
    (h : IsRelativeTrajectoryOn μ t₀ t₁ r θ ψ ω) (ht : t ∈ Set.uIcc t₀ t₁) :
    HasDerivAt (fun s ↦ ulTotalValue μ (r s) + s) (Real.cos (ψ t) + 1) t := by
  have h1 := ((hasDerivAt_const t (Real.pi / 2)).fun_add
    ((h.hasDerivAt_r ht).div_const μ)).fun_add (hasDerivAt_id' t)
  have hderiv : 0 + rDot μ (ψ t) / μ + 1 = Real.cos (ψ t) + 1 := by
    rw [zero_add, rDot_def, mul_div_cancel_left₀ _ hμ]
  rwa [hderiv] at h1

/-- HJI monotonicity on the UL region: for $\mu \ne 0$ and $t_0 \le t_1$,
$t \mapsto V_{\mathrm{UL}}(r(t)) + t$ is monotone nondecreasing on $[t_0, t_1]$. -/
theorem ulTotalValue_add_time_monotoneOn {μ t₀ t₁ : ℝ} {r θ ψ ω : ℝ → ℝ} (hμ : μ ≠ 0)
    (ht : t₀ ≤ t₁) (h : IsRelativeTrajectoryOn μ t₀ t₁ r θ ψ ω) :
    MonotoneOn (fun t ↦ ulTotalValue μ (r t) + t) (Set.Icc t₀ t₁) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₀ t₁)
  · exact fun t ht' ↦ (hasDerivAt_ulTotalValue_along_traj hμ h
      (Set.uIcc_of_le ht ▸ ht')).continuousAt.continuousWithinAt
  · exact fun t ht' ↦ (hasDerivAt_ulTotalValue_along_traj hμ h
      (Set.uIcc_of_le ht ▸ interior_subset ht')).hasDerivWithinAt
  · exact fun t _ ↦ by linarith [Real.neg_one_le_cos (ψ t)]

/-- HJI constancy under equilibrium heading: if $\cos \psi(t) = -1$ on $[t_0, t_1]$ ($\mu \ne 0$,
$t_0 \le t_1$), then $V_{\mathrm{UL}}(r(t_1)) + t_1 = V_{\mathrm{UL}}(r(t_0)) + t_0$. -/
theorem ulTotalValue_add_time_eq_const_of_cos_eq_neg_one {μ t₀ t₁ : ℝ} {r θ ψ ω : ℝ → ℝ}
    (hμ : μ ≠ 0) (ht : t₀ ≤ t₁) (h : IsRelativeTrajectoryOn μ t₀ t₁ r θ ψ ω)
    (hcos : ∀ t ∈ Set.Icc t₀ t₁, Real.cos (ψ t) = -1) :
    ulTotalValue μ (r t₁) + t₁ = ulTotalValue μ (r t₀) + t₀ := by
  have hle := ulTotalValue_add_time_monotoneOn hμ ht h ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hanti : MonotoneOn (fun t ↦ -(ulTotalValue μ (r t) + t)) (Set.Icc t₀ t₁) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₀ t₁)
    · exact fun t ht' ↦ (hasDerivAt_ulTotalValue_along_traj hμ h
        (Set.uIcc_of_le ht ▸ ht')).neg.continuousAt.continuousWithinAt
    · exact fun t ht' ↦ (hasDerivAt_ulTotalValue_along_traj hμ h
        (Set.uIcc_of_le ht ▸ interior_subset ht')).neg.hasDerivWithinAt
    · intro t ht'; rw [hcos t (interior_subset ht')]; norm_num
  have hge := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  linarith

/-- HJI constancy characterization on $[t_0, t_1]$ with continuous heading $\psi$: for $\mu \ne 0$
and $t_0 < t_1$, $t \mapsto V_{\mathrm{UL}}(r(t)) + t$ is constant on $[t_0, t_1]$ iff
$\cos \psi(t) = -1$ for all $t \in [t_0, t_1]$. -/
theorem ulTotalValue_add_time_const_iff_cos_eq_neg_one {μ t₀ t₁ : ℝ} {r θ ψ ω : ℝ → ℝ}
    (hμ : μ ≠ 0) (ht : t₀ < t₁) (h : IsRelativeTrajectoryOn μ t₀ t₁ r θ ψ ω)
    (hψ : ContinuousOn ψ (Set.Icc t₀ t₁)) :
    (∀ t ∈ Set.Icc t₀ t₁, ulTotalValue μ (r t) + t = ulTotalValue μ (r t₀) + t₀) ↔
      ∀ t ∈ Set.Icc t₀ t₁, Real.cos (ψ t) = -1 := by
  constructor
  · intro hconst
    have hopen : ∀ t ∈ Set.Ioo t₀ t₁, Real.cos (ψ t) = -1 := by
      intro t ht'
      have hd := hasDerivAt_ulTotalValue_along_traj hμ h
        (Set.uIcc_of_le ht.le ▸ Set.Ioo_subset_Icc_self ht')
      have hev : (fun s ↦ ulTotalValue μ (r s) + s) =ᶠ[nhds t]
          fun _ ↦ ulTotalValue μ (r t₀) + t₀ :=
        Filter.eventually_of_mem (Icc_mem_nhds ht'.1 ht'.2) hconst
      have h0 := (hasDerivAt_const t (ulTotalValue μ (r t₀) + t₀)).congr_of_eventuallyEq hev
      linarith [hd.unique h0]
    exact Set.EqOn.of_subset_closure (fun s hs ↦ hopen s hs)
      (Real.continuous_cos.comp_continuousOn hψ) continuousOn_const
      Set.Ioo_subset_Icc_self (by rw [closure_Ioo ht.ne])
  · intro hcos t ht'
    have hsub : Set.uIcc t₀ t ⊆ Set.uIcc t₀ t₁ := by
      rw [Set.uIcc_of_le ht'.1, Set.uIcc_of_le ht.le]; exact Set.Icc_subset_Icc_right ht'.2
    exact ulTotalValue_add_time_eq_const_of_cos_eq_neg_one hμ ht'.1 (h.mono hsub)
      (fun s hs ↦ hcos s ⟨hs.1, hs.2.trans ht'.2⟩)

end Papers.arxiv_2401_14994
end
