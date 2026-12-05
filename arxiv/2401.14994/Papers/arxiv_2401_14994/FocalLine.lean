module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2401_14994.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lady in the Lake: Focal Line Dynamics, Tributaries, and Equilibrium Flowfield

Formalization of the Focal Line (FL) equilibrium controls, transit time, adjoint analysis,
tributary controls, tangential entry, exact retrograde equilibrium flowfield, and global Cartesian
straight-line geometry for the Lady in the Lake differential game (`arXiv:2401.14994`).

## Main declarations

- `Papers.arxiv_2401_14994.flHeading`, `Papers.arxiv_2401_14994.flTerminalCost`,
  `Papers.arxiv_2401_14994.flTrajR`,
  `Papers.arxiv_2401_14994.flAdaptiveHeading`: Focal Line heading $\psi_{\mathrm{FL}} = \arcsin(r
  / \mu)$,
  transit time $\Phi(s) = \pi / 2 - \arcsin(s / \mu)$, radial trajectory, and adaptive heading.
- `Papers.arxiv_2401_14994.fl_thetaDot_eq_zero`, `Papers.arxiv_2401_14994.fl_rDot_eq_sqrt`,
  `Papers.arxiv_2401_14994.flTraj_isRelativeTrajectoryOn`,
  `Papers.arxiv_2401_14994.flTerminalCost_eq_arccos`,
  `Papers.arxiv_2401_14994.flTerminalCost_eq_integral_limit`,
  `Papers.arxiv_2401_14994.hasDerivAt_flTerminalCost`,
  `Papers.arxiv_2401_14994.fl_adaptive_robustness`,
  `Papers.arxiv_2401_14994.fl_transit_time_le_of_rDot_ge`: Focal Line
  dynamics, trajectory attainment, transit-time integral, derivative, and upper-bound robustness.
- `Papers.arxiv_2401_14994.flTerminalLambdaR`, `Papers.arxiv_2401_14994.flNu`,
  `Papers.arxiv_2401_14994.flLambdaRMag`,
  `Papers.arxiv_2401_14994.flTribSinPsi`, `Papers.arxiv_2401_14994.flTribCosPsiMag`: terminal
  costate $\lambda_{r_f}$,
  constant angular costate $\nu$, radial costate magnitude, and tributary heading components.
- `Papers.arxiv_2401_14994.flNu_unique_solution`, `Papers.arxiv_2401_14994.flLambdaR_sq_eq`,
  `Papers.arxiv_2401_14994.flTrib_equilibrium_heading`,
  `Papers.arxiv_2401_14994.flTrib_equilibrium_omega`,
  `Papers.arxiv_2401_14994.flTrib_enter_tangentially`,
  `Papers.arxiv_2401_14994.hasDerivAt_minTimeHamiltonian_r`,
  `Papers.arxiv_2401_14994.fl_adjoint_sign_counterexample`: tributary costates, controls,
  tangential entry,
  and radial adjoint sign analysis.
- `Papers.arxiv_2401_14994.flTurnTime`, `Papers.arxiv_2401_14994.flFlowR`,
  `Papers.arxiv_2401_14994.flFlowTheta`,
  `Papers.arxiv_2401_14994.flFlowHeading`, `Papers.arxiv_2401_14994.flFlowLambdaR`,
  `Papers.arxiv_2401_14994.flFlow_isRetrogradeTrajectoryOn`,
  `Papers.arxiv_2401_14994.flFlow_forward_isRelativeTrajectoryOn`,
  `Papers.arxiv_2401_14994.hasDerivAt_flFlowLambdaR_forward`,
  `Papers.arxiv_2401_14994.flFlow_cartesianPos_eq_line`,
  `Papers.arxiv_2401_14994.flFlow_cartesianPos_eq_rotated_line`: retrograde turn time
  $\bar{\tau}$,
  equilibrium flowfield, forward/retrograde ODE verification, adjoint ODE, and straight-line
  global Cartesian geometry.

## Source correspondence

- `\label{prop:focal}`, `\label{eq:h}`:
  `Papers.arxiv_2401_14994.flHeading`, `Papers.arxiv_2401_14994.flTerminalCost`,
  `Papers.arxiv_2401_14994.flTrajR`,
  `Papers.arxiv_2401_14994.fl_thetaDot_eq_zero`, `Papers.arxiv_2401_14994.fl_rDot_eq_sqrt`,
  `Papers.arxiv_2401_14994.flTraj_isRelativeTrajectoryOn`,
  `Papers.arxiv_2401_14994.flTerminalCost_eq_arccos`,
  `Papers.arxiv_2401_14994.flTerminalCost_eq_integral_limit`,
  `Papers.arxiv_2401_14994.fl_adaptive_robustness`,
  `Papers.arxiv_2401_14994.fl_transit_time_le_of_rDot_ge`.
- `\label{sec:Analysis_of_FL_Tributaries}`, `\label{eq:λr_in_terms_of_r}`: `flTerminalLambdaR`,
  `Papers.arxiv_2401_14994.hasDerivAt_flTerminalCost`, `Papers.arxiv_2401_14994.flNu`,
  `Papers.arxiv_2401_14994.flNu_neg`,
  `Papers.arxiv_2401_14994.flNu_unique_solution`, `Papers.arxiv_2401_14994.fl_saddle_denom`,
  `Papers.arxiv_2401_14994.flLambdaRMag`, `Papers.arxiv_2401_14994.flLambdaR_sq_eq`,
  `Papers.arxiv_2401_14994.hasDerivAt_minTimeHamiltonian_r`,
  `Papers.arxiv_2401_14994.fl_adjoint_sign_counterexample`.
- `\label{lem:ψ_FL}`, `\label{lem:enter_FL_tangentially}`:
  `Papers.arxiv_2401_14994.flTribSinPsi`, `Papers.arxiv_2401_14994.flTribCosPsiMag`,
  `Papers.arxiv_2401_14994.flTrib_equilibrium_heading`,
  `Papers.arxiv_2401_14994.flTrib_equilibrium_omega`,
  `Papers.arxiv_2401_14994.flFlow_cartesianPos_eq_line`,
  `Papers.arxiv_2401_14994.flFlow_cartesianPos_eq_rotated_line`,
  `Papers.arxiv_2401_14994.flTrib_enter_tangentially`.
- `\label{sec:Equilibrium_Flowfield}`, `\label{lem:FL_flowfield}`:
  `Papers.arxiv_2401_14994.flTurnTime`, `Papers.arxiv_2401_14994.flFlowR`,
  `Papers.arxiv_2401_14994.flFlowTheta`,
  `Papers.arxiv_2401_14994.flFlowHeading`, `Papers.arxiv_2401_14994.flFlowLambdaR`,
  `Papers.arxiv_2401_14994.flFlowR_ge_min`,
  `Papers.arxiv_2401_14994.hasDerivAt_flFlowR`,
  `Papers.arxiv_2401_14994.hasDerivAt_flFlowTheta`,
  `Papers.arxiv_2401_14994.flFlow_isRetrogradeTrajectoryOn`,
  `Papers.arxiv_2401_14994.flFlow_forward_isRelativeTrajectoryOn`,
  `Papers.arxiv_2401_14994.hasDerivAt_flFlowLambdaR_forward`.

## Formalization Notes

- In `\label{eq:λrdot_FL_generic}`, $-\partial \mathscr{H} / \partial r$ is written as
  $-\lambda_\theta (\mu / r^2) \sin \psi^*$. Since
  $\partial \mathscr{H} / \partial r = -\lambda_\theta (\mu / r^2) \sin \psi^*$, the negated
  partial derivative is $+\lambda_\theta (\mu / r^2) \sin \psi^* < 0$ along FL tributaries
  (matching $\mathrm{sign}(\dot{\lambda}_r) = -1$ and `Papers.arxiv_2401_14994.flFlowLambdaR`).
  See
  `Papers.arxiv_2401_14994.hasDerivAt_minTimeHamiltonian_r`,
  `Papers.arxiv_2401_14994.fl_adjoint_sign_counterexample`,
  and `Papers.arxiv_2401_14994.hasDerivAt_flFlowLambdaR_forward`.
-/

@[expose] public section

namespace Papers.arxiv_2401_14994

/-! ### 1. Focal Line Controls, Dynamics, Transit Time, and Robustness -/

/-- Focal Line heading angle $\psi_{\mathrm{FL}}(r) = \arcsin(r / \mu)$. -/
noncomputable def flHeading (μ r : ℝ) : ℝ := Real.arcsin (r / μ)
theorem flHeading_def (μ r : ℝ) : flHeading μ r = Real.arcsin (r / μ) := rfl
@[simp, grind =] theorem flHeading_zero_right (μ : ℝ) : flHeading μ 0 = 0 := by simp [flHeading]

/-- For $\mu > 0$ and $r \ge 0$, $\psi_{\mathrm{FL}}(r) \in [0, \pi / 2]$ and is admissible. -/
theorem flHeading_mem_admissiblePsi {μ r : ℝ} (hμ : 0 < μ) (hr₀ : 0 ≤ r) :
    flHeading μ r ∈ admissiblePsi := by
  rw [mem_admissiblePsi, flHeading_def]
  exact ⟨le_trans (neg_nonpos.mpr Real.pi_nonneg) (Real.arcsin_nonneg.mpr (div_nonneg hr₀ hμ.le)),
    by linarith [Real.arcsin_le_pi_div_two (r / μ), Real.pi_pos]⟩

/-- For $\mu > 0$ and $0 \le r \le \mu$, $\sin(\psi_{\mathrm{FL}}(r)) = r / \mu$. -/
theorem sin_flHeading {μ r : ℝ} (hμ : 0 < μ) (hr₀ : 0 ≤ r) (hrμ : r ≤ μ) :
    Real.sin (flHeading μ r) = r / μ :=
  Real.sin_arcsin (by linarith [div_nonneg hr₀ hμ.le]) ((div_le_one hμ).mpr hrμ)

/-- Cosine of `flHeading`: $\cos(\psi_{\mathrm{FL}}(r)) = \sqrt{1 - r^2 / \mu^2}$. -/
theorem cos_flHeading (μ r : ℝ) : Real.cos (flHeading μ r) = Real.sqrt (1 - r ^ 2 / μ ^ 2) := by
  rw [flHeading_def, Real.cos_arcsin, div_pow]

/-- Focal Line terminal cost $\Phi(s) = \pi / 2 - \arcsin(s / \mu)$. -/
noncomputable def flTerminalCost (μ s : ℝ) : ℝ := Real.pi / 2 - Real.arcsin (s / μ)
theorem flTerminalCost_def (μ s : ℝ) :
    flTerminalCost μ s = Real.pi / 2 - Real.arcsin (s / μ) := rfl
@[simp, grind =] theorem flTerminalCost_zero_right (μ : ℝ) :
    flTerminalCost μ 0 = Real.pi / 2 := by simp [flTerminalCost]

/-- Equivalence between `flTerminalCost` and $\arccos(s / \mu)$. -/
theorem flTerminalCost_eq_arccos (μ s : ℝ) : flTerminalCost μ s = Real.arccos (s / μ) := by
  rw [flTerminalCost_def, Real.arccos_eq_pi_div_two_sub_arcsin]

/-- For $0 \le s < \mu$, the Focal Line transit time $\Phi(s)$ is strictly positive. -/
theorem flTerminalCost_pos {μ s : ℝ} (hμ : 0 < μ) (hs₀ : 0 ≤ s) (hs : s < μ) :
    0 < flTerminalCost μ s := by
  rw [flTerminalCost_def]
  have hlt : Real.arcsin (s / μ) < Real.pi / 2 := by
    rw [← Real.arcsin_one]
    exact Real.arcsin_lt_arcsin (by linarith [div_nonneg hs₀ hμ.le]) ((div_lt_one hμ).mpr hs) le_rfl
  linarith

/-- Radial trajectory along the Focal Line: $r(t) = \mu \sin(t + \arcsin(s / \mu))$. -/
noncomputable def flTrajR (μ s t : ℝ) : ℝ := μ * Real.sin (t + Real.arcsin (s / μ))
theorem flTrajR_def (μ s t : ℝ) : flTrajR μ s t = μ * Real.sin (t + Real.arcsin (s / μ)) := rfl

/-- Boundary values of `flTrajR`: $r(0) = s$ and $r(\Phi(s)) = \mu$ for $0 \le s \le \mu$,
$\mu > 0$. -/
theorem flTrajR_endpoints {μ s : ℝ} (hμ : 0 < μ) (hs₀ : 0 ≤ s) (hsμ : s ≤ μ) :
    flTrajR μ s 0 = s ∧ flTrajR μ s (flTerminalCost μ s) = μ := by
  refine ⟨?_, ?_⟩
  · rw [flTrajR_def, zero_add,
      Real.sin_arcsin (by linarith [div_nonneg hs₀ hμ.le]) ((div_le_one hμ).mpr hsμ)]; field_simp
  · rw [flTrajR_def, flTerminalCost_def,
      show Real.pi / 2 - Real.arcsin (s / μ) + Real.arcsin (s / μ) = Real.pi / 2 by ring,
      Real.sin_pi_div_two, mul_one]

/-- Focal Line invariance of $\theta = \pi$: for $\mu > 0$ and $0 < r \le \mu$,
$\dot{\theta}(\mu, r, \psi_{\mathrm{FL}}(r), 1) = 0$. -/
theorem fl_thetaDot_eq_zero {μ r : ℝ} (hμ : 0 < μ) (hr₀ : 0 < r) (hrμ : r ≤ μ) :
    thetaDot μ r (flHeading μ r) 1 = 0 :=
  thetaDot_eq_zero_of_sin_eq hμ.ne' hr₀.ne' (sin_flHeading hμ hr₀.le hrμ)

/-- Radial velocity along the Focal Line: for $\mu > 0$ and $0 \le r \le \mu$,
$\dot{r}(\mu, \psi_{\mathrm{FL}}(r)) = \sqrt{\mu^2 - r^2}$. -/
theorem fl_rDot_eq_sqrt {μ r : ℝ} (hμ : 0 < μ) (hr₀ : 0 ≤ r) (hrμ : r ≤ μ) :
    rDot μ (flHeading μ r) = Real.sqrt (μ ^ 2 - r ^ 2) := by
  rw [rDot_def, cos_flHeading, show 1 - r ^ 2 / μ ^ 2 = (μ ^ 2 - r ^ 2) / μ ^ 2 by field_simp,
    Real.sqrt_div (by nlinarith), Real.sqrt_sq hμ.le]; field_simp

private lemma flTrajR_bounds {μ s t : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ)
    (ht : t ∈ Set.Icc 0 (flTerminalCost μ s)) :
    s ≤ flTrajR μ s t ∧ flTrajR μ s t ≤ μ ∧
      t + Real.arcsin (s / μ) ∈ Set.Icc (Real.arcsin (s / μ)) (Real.pi / 2) := by
  have harc₀ : 0 < Real.arcsin (s / μ) := Real.arcsin_pos.mpr (div_pos hs₀ hμ)
  have hu_lo : Real.arcsin (s / μ) ≤ t + Real.arcsin (s / μ) := by linarith [ht.1]
  have hu_hi : t + Real.arcsin (s / μ) ≤ Real.pi / 2 := by
    have h2 : t ≤ Real.pi / 2 - Real.arcsin (s / μ) := ht.2; linarith
  have hsin_lo := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hu_hi hu_lo
  rw [Real.sin_arcsin (by linarith [div_pos hs₀ hμ]) ((div_le_one hμ).mpr hsμ.le)] at hsin_lo
  refine ⟨?_, mul_le_of_le_one_right hμ.le (Real.sin_le_one _), hu_lo, hu_hi⟩
  have hmul := mul_le_mul_of_nonneg_left hsin_lo hμ.le
  rwa [mul_div_cancel₀ s hμ.ne'] at hmul

/-- Focal Line trajectory theorem: for $0 < s < \mu$, `(flTrajR μ s, fun _ ↦ π)` solves the
relative polar dynamics on $[0, \Phi(s)]$ with controls
`(fun t ↦ flHeading μ (flTrajR μ s t), fun _ ↦ 1)`, stays in `focalLine μ`, starts at $(s, \pi)$,
and reaches `antipodalPoint μ` at $t = \Phi(s)$. -/
theorem flTraj_isRelativeTrajectoryOn {μ s : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ) :
    IsRelativeTrajectoryOn μ 0 (flTerminalCost μ s)
        (flTrajR μ s) (fun _ ↦ Real.pi) (fun t ↦ flHeading μ (flTrajR μ s t)) (fun _ ↦ 1) ∧
      (∀ t ∈ Set.Icc 0 (flTerminalCost μ s), (flTrajR μ s t, Real.pi) ∈ focalLine μ) ∧
      (flTrajR μ s 0, Real.pi) = (s, Real.pi) ∧
      (flTrajR μ s (flTerminalCost μ s), Real.pi) = antipodalPoint μ := by
  obtain ⟨hr0, hrT⟩ := flTrajR_endpoints hμ hs₀.le hsμ.le
  refine ⟨?_, fun t ht ↦ ?_, by simp [hr0], by simp [antipodalPoint_def, hrT]⟩
  · rw [isRelativeTrajectoryOn_iff_Icc (flTerminalCost_pos hμ hs₀.le hsμ).le]
    refine ⟨fun t ht ↦ lt_of_lt_of_le hs₀ (flTrajR_bounds hμ hs₀ hsμ ht).1,
      fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · obtain ⟨_, _, _, hu_hi⟩ := flTrajR_bounds hμ hs₀ hsμ ht
      have harc_pos : 0 ≤ Real.arcsin (s / μ) := Real.arcsin_nonneg.mpr (div_nonneg hs₀.le hμ.le)
      have harg : Real.arcsin (flTrajR μ s t / μ) = t + Real.arcsin (s / μ) := by
        rw [flTrajR_def, mul_div_cancel_left₀ _ hμ.ne']
        exact Real.arcsin_sin (by linarith [Real.pi_pos, ht.1]) hu_hi
      have hlin : HasDerivAt (fun x ↦ x + Real.arcsin (s / μ)) 1 t := by
        simpa using (hasDerivAt_id' t).add_const (Real.arcsin (s / μ))
      have hfn : flTrajR μ s = fun y ↦ μ * (Real.sin ∘ fun x ↦ x + Real.arcsin (s / μ)) y := rfl
      rw [rDot_def, flHeading_def, harg, hfn]
      simpa using ((Real.hasDerivAt_sin (t + Real.arcsin (s / μ))).comp t hlin).const_mul μ
    · obtain ⟨hr_lo, hr_hi, _⟩ := flTrajR_bounds hμ hs₀ hsμ ht
      rw [fl_thetaDot_eq_zero hμ (lt_of_lt_of_le hs₀ hr_lo) hr_hi]; exact hasDerivAt_const t Real.pi
  · obtain ⟨hr_lo, hr_hi, _⟩ := flTrajR_bounds hμ hs₀ hsμ ht
    exact ⟨lt_of_lt_of_le hs₀ hr_lo, hr_hi, rfl⟩

/-- Derivative of `flTerminalCost` for $0 < s < \mu$: $\Phi'(s) = -1 / \sqrt{\mu^2 - s^2}$. -/
theorem hasDerivAt_flTerminalCost {μ s : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ) :
    HasDerivAt (flTerminalCost μ) (-1 / Real.sqrt (μ ^ 2 - s ^ 2)) s := by
  have hdiv_lt : s / μ < 1 := (div_lt_one hμ).mpr hsμ
  have hdiv_gt : -1 < s / μ := by linarith [div_pos hs₀ hμ]
  have h1 : HasDerivAt (fun x ↦ x / μ) (1 / μ) s := by simpa using (hasDerivAt_id' s).div_const μ
  have hsub := (hasDerivAt_const s (Real.pi / 2)).fun_sub
    ((Real.hasDerivAt_arcsin hdiv_gt.ne' hdiv_lt.ne).comp s h1)
  have hsqrt_eq : Real.sqrt (1 - (s / μ) ^ 2) * μ = Real.sqrt (μ ^ 2 - s ^ 2) := by
    rw [show 1 - (s / μ) ^ 2 = (μ ^ 2 - s ^ 2) / μ ^ 2 by field_simp,
      Real.sqrt_div (by nlinarith), Real.sqrt_sq hμ.le]; field_simp
  have hval : 0 - 1 / Real.sqrt (1 - (s / μ) ^ 2) * (1 / μ) = -1 / Real.sqrt (μ ^ 2 - s ^ 2) := by
    rw [← hsqrt_eq]; ring
  have hfn : flTerminalCost μ = fun i ↦ Real.pi / 2 - (Real.arcsin ∘ fun x ↦ x / μ) i := rfl
  rwa [hfn, ← hval]

private lemma integral_inv_sqrt_one_sub_sq {μ s b : ℝ} (hμ : 0 < μ) (hs₀ : 0 ≤ s)
    (hsb : s / μ ≤ b) (hb : b < 1) :
    ∫ x in (s / μ)..b, (Real.sqrt (1 - x ^ 2))⁻¹ = Real.arcsin b - Real.arcsin (s / μ) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ ?_)
    (ContinuousOn.intervalIntegrable fun x hx ↦ ?_)
  · rw [Set.uIcc_of_le hsb] at hx; have hx₀ : 0 ≤ x := le_trans (div_nonneg hs₀ hμ.le) hx.1
    simpa [one_div] using Real.hasDerivAt_arcsin (by linarith) (lt_of_le_of_lt hx.2 hb).ne
  · rw [Set.uIcc_of_le hsb] at hx; have hx₀ : 0 ≤ x := le_trans (div_nonneg hs₀ hμ.le) hx.1
    have hx₁ : x < 1 := lt_of_le_of_lt hx.2 hb
    have hne : Real.sqrt (1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
    exact (((continuousAt_const.sub (continuousAt_id.pow 2)).sqrt).inv₀ hne).continuousWithinAt

/-- Improper-integral derivation of the Focal Line transit time: as $b \to 1^-$,
$\int_{s / \mu}^b (\sqrt{1 - x^2})^{-1}\,\mathrm{d}x \to \Phi(s)$. -/
theorem flTerminalCost_eq_integral_limit {μ s : ℝ} (hμ : 0 < μ) (hs₀ : 0 ≤ s) (hsμ : s < μ) :
    Filter.Tendsto (fun b ↦ ∫ x in (s / μ)..b, (Real.sqrt (1 - x ^ 2))⁻¹)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (flTerminalCost μ s)) := by
  have hcont : Filter.Tendsto (fun b ↦ Real.arcsin b - Real.arcsin (s / μ))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (flTerminalCost μ s)) := by
    rw [flTerminalCost_def, ← Real.arcsin_one]
    exact ((Real.continuous_arcsin.tendsto 1).mono_left nhdsWithin_le_nhds).sub_const _
  refine hcont.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT ((div_lt_one hμ).mpr hsμ)] with b hb
  exact (integral_inv_sqrt_one_sub_sq hμ hs₀ hb.1.le hb.2).symm

/-- Adaptive Focal Line heading $\psi_{\mathrm{adapt}}(r, \omega) = \arcsin((r / \mu) \omega)$. -/
noncomputable def flAdaptiveHeading (μ r ω : ℝ) : ℝ := Real.arcsin ((r / μ) * ω)
theorem flAdaptiveHeading_def (μ r ω : ℝ) :
    flAdaptiveHeading μ r ω = Real.arcsin ((r / μ) * ω) := rfl
@[simp, grind =] theorem flAdaptiveHeading_one (μ r : ℝ) :
    flAdaptiveHeading μ r 1 = flHeading μ r := by simp [flAdaptiveHeading_def, flHeading_def]

/-- Focal Line robustness against any $\omega \in [-1, 1]$: playing `flAdaptiveHeading μ r ω`
keeps $\psi \in [-\pi, \pi]$, $\dot{\theta} = 0$, and $\dot{r} \ge \sqrt{\mu^2 - r^2}$. -/
theorem fl_adaptive_robustness {μ r ω : ℝ} (hμ : 0 < μ) (hr₀ : 0 < r) (hrμ : r ≤ μ)
    (hω : ω ∈ admissibleOmega) :
    flAdaptiveHeading μ r ω ∈ admissiblePsi ∧
      thetaDot μ r (flAdaptiveHeading μ r ω) ω = 0 ∧
      Real.sqrt (μ ^ 2 - r ^ 2) ≤ rDot μ (flAdaptiveHeading μ r ω) := by
  have hdiv_nonneg : 0 ≤ r / μ := div_nonneg hr₀.le hμ.le
  have hdiv_le : r / μ ≤ 1 := (div_le_one hμ).mpr hrμ
  have habs_ω : |ω| ≤ 1 := abs_le_one_iff_mem_admissibleOmega.mpr hω
  have habs_arg : |(r / μ) * ω| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hdiv_nonneg]
    linarith [mul_le_mul_of_nonneg_left habs_ω hdiv_nonneg]
  have harg : -1 ≤ (r / μ) * ω ∧ (r / μ) * ω ≤ 1 := abs_le.mp habs_arg
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_admissiblePsi, flAdaptiveHeading_def]
    exact ⟨by linarith [Real.neg_pi_div_two_le_arcsin ((r / μ) * ω), Real.pi_pos],
      by linarith [Real.arcsin_le_pi_div_two ((r / μ) * ω), Real.pi_pos]⟩
  · rw [thetaDot_def, flAdaptiveHeading_def, Real.sin_arcsin harg.1 harg.2]; field_simp; ring
  · rw [rDot_def, flAdaptiveHeading_def, Real.cos_arcsin]
    have hω_sq : ω ^ 2 ≤ 1 := by nlinarith [hω.1, hω.2]
    have hsub_le : 1 - r ^ 2 / μ ^ 2 ≤ 1 - ((r / μ) * ω) ^ 2 := by
      have hsq_nonneg : 0 ≤ r ^ 2 / μ ^ 2 := by positivity
      rw [show ((r / μ) * ω) ^ 2 = (r ^ 2 / μ ^ 2) * ω ^ 2 by ring]; nlinarith
    have hmul_le := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsub_le) hμ.le
    rwa [← cos_flHeading, ← rDot_def, fl_rDot_eq_sqrt hμ hr₀.le hrμ] at hmul_le

/-- Comparison bound: any radial trajectory on $[0, T]$ from $r(0) = s$ with $0 \le r(t) < \mu$
and $\dot{r}(t) \ge \sqrt{\mu^2 - r(t)^2}$ satisfies $T \le \Phi(s)$. -/
theorem fl_transit_time_le_of_rDot_ge {μ s T : ℝ} {r : ℝ → ℝ} (hμ : 0 < μ) (hT : 0 ≤ T)
    (hr0 : r 0 = s) (hr_bounds : ∀ t ∈ Set.Icc 0 T, 0 ≤ r t ∧ r t < μ)
    (hr_deriv : ∀ t ∈ Set.Icc 0 T, ∃ v, HasDerivAt r v t ∧ Real.sqrt (μ ^ 2 - (r t) ^ 2) ≤ v) :
    T ≤ flTerminalCost μ s := by
  let g : ℝ → ℝ := fun t ↦ Real.arcsin (r t / μ) - t
  have hg_deriv : ∀ t ∈ Set.Icc 0 T, ∃ d, HasDerivAt g d t ∧ 0 ≤ d := by
    intro t ht
    obtain ⟨v, hv, hv_ge⟩ := hr_deriv t ht
    obtain ⟨hr₀, hrμ⟩ := hr_bounds t ht
    have hdiv_lt : r t / μ < 1 := (div_lt_one hμ).mpr hrμ
    have hdiv_gt : -1 < r t / μ := by linarith [div_nonneg hr₀ hμ.le]
    have harc := (Real.hasDerivAt_arcsin hdiv_gt.ne' hdiv_lt.ne).comp t (hv.div_const μ)
    have hpos : 0 < μ ^ 2 - (r t) ^ 2 := by nlinarith
    have hsqrt_eq : Real.sqrt (1 - (r t / μ) ^ 2) * μ = Real.sqrt (μ ^ 2 - (r t) ^ 2) := by
      rw [show 1 - (r t / μ) ^ 2 = (μ ^ 2 - (r t) ^ 2) / μ ^ 2 by field_simp,
        Real.sqrt_div hpos.le, Real.sqrt_sq hμ.le]; field_simp
    refine ⟨1 / Real.sqrt (1 - (r t / μ) ^ 2) * (v / μ) - 1, harc.fun_sub (hasDerivAt_id' t), ?_⟩
    have hprod_eq : 1 / Real.sqrt (1 - (r t / μ) ^ 2) * (v / μ) =
        v / Real.sqrt (μ ^ 2 - (r t) ^ 2) := by rw [← hsqrt_eq]; ring
    rwa [hprod_eq, sub_nonneg, one_le_div (Real.sqrt_pos.mpr hpos)]
  have hmono : MonotoneOn g (Set.Icc 0 T) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      (fun t ht ↦ let ⟨_, hd, _⟩ := hg_deriv t ht; hd.continuousAt.continuousWithinAt)
      (fun t ht ↦ let ⟨_, hd, _⟩ := hg_deriv t (interior_subset ht)
        hd.differentiableAt.differentiableWithinAt)
      (fun t ht ↦ let ⟨_, hd, hd0⟩ := hg_deriv t (interior_subset ht); hd.deriv.symm ▸ hd0)
  have hle : Real.arcsin (s / μ) - 0 ≤ Real.arcsin (r T / μ) - T := by
    simpa [g, hr0] using hmono ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  rw [flTerminalCost_def]; linarith [Real.arcsin_le_pi_div_two (r T / μ)]

/-! ### 2. Focal Line Tributaries: Adjoint Analysis and Equilibrium Controls -/

/-- Terminal radial costate $\lambda_{r_f} = -1 / \sqrt{\mu^2 - s^2}$. -/
noncomputable def flTerminalLambdaR (μ s : ℝ) : ℝ := -1 / Real.sqrt (μ ^ 2 - s ^ 2)
theorem flTerminalLambdaR_def (μ s : ℝ) :
    flTerminalLambdaR μ s = -1 / Real.sqrt (μ ^ 2 - s ^ 2) := rfl

/-- Constant angular costate $\nu = -s^2 / (\mu^2 - s^2)$. -/
noncomputable def flNu (μ s : ℝ) : ℝ := -(s ^ 2) / (μ ^ 2 - s ^ 2)
theorem flNu_def (μ s : ℝ) : flNu μ s = -(s ^ 2) / (μ ^ 2 - s ^ 2) := rfl
@[simp, grind =] theorem flNu_zero_right (μ : ℝ) : flNu μ 0 = 0 := by simp [flNu]

/-- For $0 < s < \mu$, the angular costate $\nu = -s^2 / (\mu^2 - s^2)$ is strictly negative. -/
theorem flNu_neg {μ s : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ) : flNu μ s < 0 :=
  div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hs₀)) (by nlinarith)

/-- Saddle-point denominator along FL tributaries: $(1 - \nu) / \mu = \mu / (\mu^2 - s^2)$. -/
theorem fl_saddle_denom {μ s : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ) :
    (1 - flNu μ s) / μ = μ / (μ ^ 2 - s ^ 2) := by
  have hsub : μ ^ 2 - s ^ 2 ≠ 0 := by nlinarith
  rw [flNu_def]; field_simp; ring

/-- Uniqueness of $\nu$ from the terminal vanishing Hamiltonian: for $0 < s < \mu$,
$\sqrt{\lambda_{r_f}^2 + \nu^2 / s^2} = (1 - \nu) / \mu \iff \nu = \mathrm{flNu}(\mu, s)$. -/
theorem flNu_unique_solution {μ s ν : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ) :
    Real.sqrt ((flTerminalLambdaR μ s) ^ 2 + ν ^ 2 / s ^ 2) = (1 - ν) / μ ↔
      ν = flNu μ s := by
  have hsub_pos : 0 < μ ^ 2 - s ^ 2 := by nlinarith
  have hsub_ne := hsub_pos.ne'; have hs_ne := hs₀.ne'; have hμ_ne := hμ.ne'
  have hlam_sq : (flTerminalLambdaR μ s) ^ 2 = 1 / (μ ^ 2 - s ^ 2) := by
    rw [flTerminalLambdaR_def, div_pow, neg_one_sq, Real.sq_sqrt hsub_pos.le]
  constructor
  · intro heq
    have hsq : (flTerminalLambdaR μ s) ^ 2 + ν ^ 2 / s ^ 2 = ((1 - ν) / μ) ^ 2 := by
      rw [← heq, Real.sq_sqrt (by positivity)]
    rw [hlam_sq] at hsq
    have hpoly : (ν * (μ ^ 2 - s ^ 2) + s ^ 2) ^ 2 = 0 := by
      have hclear := congrArg (· * (s ^ 2 * μ ^ 2 * (μ ^ 2 - s ^ 2))) hsq
      have hlhs : (1 / (μ ^ 2 - s ^ 2) + ν ^ 2 / s ^ 2) * (s ^ 2 * μ ^ 2 * (μ ^ 2 - s ^ 2)) =
          s ^ 2 * μ ^ 2 + ν ^ 2 * μ ^ 2 * (μ ^ 2 - s ^ 2) := by field_simp
      have hrhs : ((1 - ν) / μ) ^ 2 * (s ^ 2 * μ ^ 2 * (μ ^ 2 - s ^ 2)) =
          (1 - ν) ^ 2 * s ^ 2 * (μ ^ 2 - s ^ 2) := by field_simp
      rw [hlhs, hrhs] at hclear; nlinarith
    rw [flNu_def]; exact eq_div_of_mul_eq hsub_ne (by linarith [sq_eq_zero_iff.mp hpoly])
  · rintro rfl
    rw [fl_saddle_denom hμ hs₀ hsμ, hlam_sq, flNu_def,
      show 1 / (μ ^ 2 - s ^ 2) + (-(s ^ 2) / (μ ^ 2 - s ^ 2)) ^ 2 / s ^ 2 =
        (μ / (μ ^ 2 - s ^ 2)) ^ 2 by field_simp; ring,
      Real.sqrt_sq (div_nonneg hμ.le hsub_pos.le)]

/-- Radial costate magnitude $|\lambda_r(r)| = \frac{1}{\mu^2 - s^2} \sqrt{\mu^2 - s^4 / r^2}$. -/
noncomputable def flLambdaRMag (μ s r : ℝ) : ℝ :=
  (1 / (μ ^ 2 - s ^ 2)) * Real.sqrt (μ ^ 2 - s ^ 4 / r ^ 2)
theorem flLambdaRMag_def (μ s r : ℝ) :
    flLambdaRMag μ s r = (1 / (μ ^ 2 - s ^ 2)) * Real.sqrt (μ ^ 2 - s ^ 4 / r ^ 2) := rfl

/-- Characterization of $\lambda_r$ in terms of $r$: for $0 < s < \mu$ and $s^2 / \mu \le r$,
$\sqrt{\lambda_r^2 + \nu^2 / r^2} = (1 - \nu) / \mu \iff \lambda_r = \pm |\lambda_r(r)|$. -/
theorem flLambdaR_sq_eq {μ s r lamR : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ)
    (hr : s ^ 2 / μ ≤ r) :
    Real.sqrt (lamR ^ 2 + (flNu μ s) ^ 2 / r ^ 2) = (1 - flNu μ s) / μ ↔
      lamR = flLambdaRMag μ s r ∨ lamR = -flLambdaRMag μ s r := by
  have hsub_pos : 0 < μ ^ 2 - s ^ 2 := by nlinarith
  have hsub_ne := hsub_pos.ne'
  have hr_pos : 0 < r := lt_of_lt_of_le (div_pos (sq_pos_of_pos hs₀) hμ) hr
  have hr_ne := hr_pos.ne'
  have hinner_nonneg : 0 ≤ μ ^ 2 - s ^ 4 / r ^ 2 := by
    have hs2_le : s ^ 2 ≤ r * μ := (div_le_iff₀ hμ).mp hr
    rw [sub_nonneg, div_le_iff₀ (sq_pos_of_pos hr_pos)]; nlinarith
  have hmag_sq : (flLambdaRMag μ s r) ^ 2 = (μ / (μ ^ 2 - s ^ 2)) ^ 2 - (flNu μ s) ^ 2 / r ^ 2 := by
    rw [flLambdaRMag_def, flNu_def, mul_pow, Real.sq_sqrt hinner_nonneg]; field_simp
  have hdenom_nonneg : 0 ≤ (1 - flNu μ s) / μ := by
    rw [fl_saddle_denom hμ hs₀ hsμ]; exact div_nonneg hμ.le hsub_pos.le
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) hdenom_nonneg, fl_saddle_denom hμ hs₀ hsμ]
  have hiff : lamR ^ 2 + (flNu μ s) ^ 2 / r ^ 2 = (μ / (μ ^ 2 - s ^ 2)) ^ 2 ↔
      lamR ^ 2 = (flLambdaRMag μ s r) ^ 2 := by
    rw [hmag_sq]; constructor <;> intro h <;> linarith
  rw [hiff, sq_eq_sq_iff_eq_or_eq_neg]

/-- Equilibrium $\sin \psi^* = s^2 / (\mu r)$ along FL tributaries. -/
noncomputable def flTribSinPsi (μ s r : ℝ) : ℝ := s ^ 2 / (μ * r)
theorem flTribSinPsi_def (μ s r : ℝ) : flTribSinPsi μ s r = s ^ 2 / (μ * r) := rfl

/-- Equilibrium $|\cos \psi^*| = \sqrt{1 - s^4 / (\mu^2 r^2)}$ along FL tributaries. -/
noncomputable def flTribCosPsiMag (μ s r : ℝ) : ℝ := Real.sqrt (1 - s ^ 4 / (μ ^ 2 * r ^ 2))
theorem flTribCosPsiMag_def (μ s r : ℝ) :
    flTribCosPsiMag μ s r = Real.sqrt (1 - s ^ 4 / (μ ^ 2 * r ^ 2)) := rfl

/-- Exact ratio `flLambdaRMag μ s r / ((1 - flNu μ s) / μ) = flTribCosPsiMag μ s r`. -/
theorem flLambdaRMag_div_saddle_denom {μ s r : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ)
    (hr : s ^ 2 / μ ≤ r) :
    flLambdaRMag μ s r / ((1 - flNu μ s) / μ) = flTribCosPsiMag μ s r := by
  have hsub_pos : 0 < μ ^ 2 - s ^ 2 := by nlinarith
  have hr_pos : 0 < r := lt_of_lt_of_le (div_pos (sq_pos_of_pos hs₀) hμ) hr
  have hinner_nonneg : 0 ≤ μ ^ 2 - s ^ 4 / r ^ 2 := by
    have hs2_le : s ^ 2 ≤ r * μ := (div_le_iff₀ hμ).mp hr
    rw [sub_nonneg, div_le_iff₀ (sq_pos_of_pos hr_pos)]; nlinarith
  rw [flLambdaRMag_def, fl_saddle_denom hμ hs₀ hsμ, flTribCosPsiMag_def]
  have hdiv : Real.sqrt (μ ^ 2 - s ^ 4 / r ^ 2) / μ =
      Real.sqrt (1 - s ^ 4 / (μ ^ 2 * r ^ 2)) := by
    rw [← show (μ ^ 2 - s ^ 4 / r ^ 2) / μ ^ 2 = 1 - s ^ 4 / (μ ^ 2 * r ^ 2) by field_simp,
      Real.sqrt_div hinner_nonneg, Real.sqrt_sq hμ.le]
  rw [← hdiv]; have hsub_ne := hsub_pos.ne'; field_simp

/-- Equilibrium heading along FL tributaries: for $0 < s < \mu$, $s^2 / \mu \le r$, and
$\sqrt{\lambda_r^2 + \nu^2 / r^2} = (1 - \nu) / \mu$, any $\psi$ minimizing
`minTimeHamiltonian μ r lamR (flNu μ s) ψ 1` satisfies $\sin \psi = s^2 / (\mu r)$ and
$\cos \psi = \pm \sqrt{1 - s^4 / (\mu^2 r^2)}$, with the sign opposite to $\lambda_r$. -/
theorem flTrib_equilibrium_heading {μ s r lamR ψ : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ)
    (hr : s ^ 2 / μ ≤ r)
    (hH : Real.sqrt (lamR ^ 2 + (flNu μ s) ^ 2 / r ^ 2) = (1 - flNu μ s) / μ)
    (hmin : ∀ ψ', minTimeHamiltonian μ r lamR (flNu μ s) ψ 1 ≤
      minTimeHamiltonian μ r lamR (flNu μ s) ψ' 1) :
    (Real.cos ψ = flTribCosPsiMag μ s r ∨ Real.cos ψ = -flTribCosPsiMag μ s r) ∧
      Real.sin ψ = flTribSinPsi μ s r ∧
      (lamR = flLambdaRMag μ s r → Real.cos ψ = -flTribCosPsiMag μ s r) ∧
      (lamR = -flLambdaRMag μ s r → Real.cos ψ = flTribCosPsiMag μ s r) := by
  have hr_pos : 0 < r := lt_of_lt_of_le (div_pos (sq_pos_of_pos hs₀) hμ) hr
  have hdenom_ne : lamR ^ 2 + (flNu μ s) ^ 2 / r ^ 2 ≠ 0 :=
    sq_add_div_sq_ne_zero hr_pos.ne' (Or.inr (flNu_neg hμ hs₀ hsμ).ne)
  obtain ⟨ψStar, _, hcosStar, hsinStar⟩ :=
    exists_minTimeHamiltonian_saddle_psi hr_pos.ne' hdenom_ne
  have hval_le : minTimeHamiltonian μ r lamR (flNu μ s) ψ 1 ≤
      -μ * Real.sqrt (lamR ^ 2 + (flNu μ s) ^ 2 / r ^ 2) - flNu μ s * 1 + 1 := by
    have h1 := hmin ψStar
    rw [minTimeHamiltonian_at_saddle_one hdenom_ne hcosStar hsinStar μ] at h1; linarith
  have hval_eq := le_antisymm hval_le (minTimeHamiltonian_ge hμ.le r lamR (flNu μ s) ψ 1)
  obtain ⟨hcos, hsin⟩ := (minTimeHamiltonian_eq_min_psi_iff hμ hdenom_ne ψ 1).mp hval_eq
  rw [hH] at hcos hsin
  have hsin_eq : Real.sin ψ = flTribSinPsi μ s r := by
    rw [hsin, fl_saddle_denom hμ hs₀ hsμ, flNu_def, flTribSinPsi_def]
    have hsub_ne : μ ^ 2 - s ^ 2 ≠ 0 := by nlinarith
    field_simp
  have hratio := flLambdaRMag_div_saddle_denom hμ hs₀ hsμ hr
  have hcase1 : lamR = flLambdaRMag μ s r → Real.cos ψ = -flTribCosPsiMag μ s r :=
    fun hlam ↦ by rw [hcos, hlam, neg_div, hratio]
  have hcase2 : lamR = -flLambdaRMag μ s r → Real.cos ψ = flTribCosPsiMag μ s r :=
    fun hlam ↦ by rw [hcos, hlam, neg_neg, hratio]
  refine ⟨?_, hsin_eq, hcase1, hcase2⟩
  rcases (flLambdaR_sq_eq hμ hs₀ hsμ hr).mp hH with h1 | h2
  · exact Or.inr (hcase1 h1)
  · exact Or.inl (hcase2 h2)

/-- Along FL tributaries ($0 < s < \mu$), $-\mathrm{sign}(\nu) = 1$ and $\omega^* = 1$ uniquely
maximizes `minTimeHamiltonian` over `admissibleOmega`. -/
theorem flTrib_equilibrium_omega {μ s : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ)
    (r lamR ψ : ℝ) :
    -Real.sign (flNu μ s) = 1 ∧
      (∀ ω ∈ admissibleOmega,
        minTimeHamiltonian μ r lamR (flNu μ s) ψ ω ≤
          minTimeHamiltonian μ r lamR (flNu μ s) ψ 1) ∧
      (∀ ω ∈ admissibleOmega,
        minTimeHamiltonian μ r lamR (flNu μ s) ψ ω =
          minTimeHamiltonian μ r lamR (flNu μ s) ψ 1 ↔ ω = 1) := by
  have hν_neg : flNu μ s < 0 := flNu_neg hμ hs₀ hsμ
  exact ⟨by rw [Real.sign_of_neg hν_neg, neg_neg],
    fun ω hω ↦ minTimeHamiltonian_le_at_one hν_neg.le hω μ r lamR ψ,
    fun ω hω ↦ minTimeHamiltonian_eq_at_one_iff hν_neg hω μ r lamR ψ⟩

/-- Exact radial derivative $\partial \mathscr{H} / \partial r =
-\lambda_\theta (\mu / r^2) \sin \psi$ for $r \ne 0$, showing
$-\partial \mathscr{H} / \partial r = +\lambda_\theta (\mu / r^2) \sin \psi$. -/
theorem hasDerivAt_minTimeHamiltonian_r {r : ℝ} (hr : r ≠ 0) (μ lamR lamTheta ψ ω : ℝ) :
    HasDerivAt (fun x ↦ minTimeHamiltonian μ x lamR lamTheta ψ ω)
      (-lamTheta * (μ / r ^ 2) * Real.sin ψ) r := by
  have hinv : HasDerivAt (fun x : ℝ ↦ μ / x) (-μ / r ^ 2) r := by
    convert (hasDerivAt_inv hr).const_mul μ using 1
    · ext x; rw [div_eq_mul_inv]
    · ring
  have hterm : HasDerivAt (fun x : ℝ ↦ lamTheta * ((μ / x) * Real.sin ψ - ω))
      (lamTheta * ((-μ / r ^ 2) * Real.sin ψ)) r := by
    simpa using ((hinv.mul_const (Real.sin ψ)).sub_const ω).const_mul lamTheta
  convert ((hasDerivAt_const r (lamR * (μ * Real.cos ψ))).fun_add hterm).add_const 1 using 1
  · ext x; rw [minTimeHamiltonian_def]
  · ring

/-- Counterexample to the radial adjoint sign at $\mu = 1 / 2$, $s = 1 / 4$, $r = 1 / 3$:
$-\partial \mathscr{H} / \partial r = -9 / 16 \ne 9 / 16 =
-\lambda_\theta (\mu / r^2) \sin \psi^*$. -/
theorem fl_adjoint_sign_counterexample :
    let μ : ℝ := 1 / 2; let s : ℝ := 1 / 4; let r : ℝ := 1 / 3
    let ν : ℝ := flNu μ s; let sinPsi : ℝ := flTribSinPsi μ s r
    ν = -1 / 3 ∧ sinPsi = 3 / 8 ∧ ν * (μ / r ^ 2) * sinPsi = -9 / 16 ∧
      -(ν * (μ / r ^ 2) * sinPsi) = 9 / 16 ∧
      ν * (μ / r ^ 2) * sinPsi ≠ -ν * (μ / r ^ 2) * sinPsi := by
  dsimp only; rw [flNu_def, flTribSinPsi_def]; norm_num

/-- Tangential entry onto the Focal Line: at $r = s$ ($0 < s < \mu$), any $\psi$ with
$\sin \psi = \mathrm{flTribSinPsi}(\mu, s, s)$ satisfies $\dot{\theta}(\mu, s, \psi, 1) = 0$, and on
the terminal branch $\cos \psi = +\mathrm{flTribCosPsiMag}(\mu, s, s)$ gives
$\dot{r} = \sqrt{\mu^2 - s^2} > 0$. -/
theorem flTrib_enter_tangentially {μ s ψ : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ)
    (hsin : Real.sin ψ = flTribSinPsi μ s s) :
    thetaDot μ s ψ 1 = 0 ∧
      (Real.cos ψ = flTribCosPsiMag μ s s →
        rDot μ ψ = Real.sqrt (μ ^ 2 - s ^ 2) ∧ 0 < rDot μ ψ) := by
  have hs_ne : s ≠ 0 := hs₀.ne'
  have hsin' : Real.sin ψ = s / μ := by rw [hsin, flTribSinPsi_def]; field_simp
  refine ⟨thetaDot_eq_zero_of_sin_eq hμ.ne' hs_ne hsin', fun hcos ↦ ?_⟩
  have hsub_pos : 0 < μ ^ 2 - s ^ 2 := by nlinarith
  have hrDot_eq : rDot μ ψ = Real.sqrt (μ ^ 2 - s ^ 2) := by
    rw [rDot_def, hcos, flTribCosPsiMag_def,
      show 1 - s ^ 4 / (μ ^ 2 * s ^ 2) = (μ ^ 2 - s ^ 2) / μ ^ 2 by field_simp,
      Real.sqrt_div hsub_pos.le, Real.sqrt_sq hμ.le]; field_simp
  exact ⟨hrDot_eq, hrDot_eq ▸ Real.sqrt_pos.mpr hsub_pos⟩

/-! ### 3. Equilibrium Flowfield, Adjoint ODE, and Global Straight-Line Geometry -/

/-- Retrograde turn time $\bar{\tau} = (s / \mu) \sqrt{1 - s^2 / \mu^2}$. -/
noncomputable def flTurnTime (μ s : ℝ) : ℝ := (s / μ) * Real.sqrt (1 - s ^ 2 / μ ^ 2)
theorem flTurnTime_def (μ s : ℝ) :
    flTurnTime μ s = (s / μ) * Real.sqrt (1 - s ^ 2 / μ ^ 2) := rfl
@[simp, grind =] theorem flTurnTime_zero_right (μ : ℝ) : flTurnTime μ 0 = 0 := by simp [flTurnTime]

/-- Alternative form $\bar{\tau} = s \sqrt{\mu^2 - s^2} / \mu^2$ for $0 \le s \le \mu$, $\mu > 0$.
-/
theorem flTurnTime_eq_div_sq {μ s : ℝ} (hμ : 0 < μ) (hsμ : s ≤ μ) (hs₀ : 0 ≤ s) :
    flTurnTime μ s = s * Real.sqrt (μ ^ 2 - s ^ 2) / μ ^ 2 := by
  rw [flTurnTime_def, show 1 - s ^ 2 / μ ^ 2 = (μ ^ 2 - s ^ 2) / μ ^ 2 by field_simp,
    Real.sqrt_div (by nlinarith), Real.sqrt_sq hμ.le]; ring

/-- For $0 < s < \mu$, the retrograde turn time $\bar{\tau}$ is strictly positive. -/
theorem flTurnTime_pos {μ s : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ) :
    0 < flTurnTime μ s := by
  rw [flTurnTime_eq_div_sq hμ hsμ.le hs₀.le]
  exact div_pos (mul_pos hs₀ (Real.sqrt_pos.mpr (by nlinarith))) (sq_pos_of_pos hμ)

/-- Retrograde radial flowfield
$r(\tau; s) = \sqrt{s^2 - 2 \tau s \sqrt{\mu^2 - s^2} + \mu^2 \tau^2}$. -/
noncomputable def flFlowR (μ s τ : ℝ) : ℝ :=
  Real.sqrt (s ^ 2 - 2 * τ * s * Real.sqrt (μ ^ 2 - s ^ 2) + μ ^ 2 * τ ^ 2)
theorem flFlowR_def (μ s τ : ℝ) :
    flFlowR μ s τ =
      Real.sqrt (s ^ 2 - 2 * τ * s * Real.sqrt (μ ^ 2 - s ^ 2) + μ ^ 2 * τ ^ 2) := rfl
@[simp, grind =] theorem flFlowR_zero_right (μ s : ℝ) : flFlowR μ s 0 = |s| := by
  simp [flFlowR_def, Real.sqrt_sq_eq_abs]

private lemma flFlowR_radicand_eq {μ s : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ) (τ : ℝ) :
    s ^ 2 - 2 * τ * s * Real.sqrt (μ ^ 2 - s ^ 2) + μ ^ 2 * τ ^ 2 =
      (s ^ 2 / μ) ^ 2 + (μ * τ - (s / μ) * Real.sqrt (μ ^ 2 - s ^ 2)) ^ 2 := by
  have hsq : Real.sqrt (μ ^ 2 - s ^ 2) ^ 2 = μ ^ 2 - s ^ 2 := Real.sq_sqrt (by nlinarith)
  have hμ_ne : μ ≠ 0 := hμ.ne'
  field_simp; linear_combination -s ^ 2 * hsq

/-- Completed-square formula:
$r(\tau; s)^2 = (s^2 / \mu)^2 + (\mu \tau - (s / \mu) \sqrt{\mu^2 - s^2})^2$. -/
theorem flFlowR_sq_eq {μ s : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ) (τ : ℝ) :
    (flFlowR μ s τ) ^ 2 =
      (s ^ 2 / μ) ^ 2 + (μ * τ - (s / μ) * Real.sqrt (μ ^ 2 - s ^ 2)) ^ 2 := by
  rw [flFlowR_def, flFlowR_radicand_eq hμ hs₀ hsμ τ, Real.sq_sqrt (by positivity)]

private lemma flFlowR_sq_eq_quad {μ s : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ) (τ : ℝ) :
    (flFlowR μ s τ) ^ 2 =
      s ^ 2 - 2 * τ * s * Real.sqrt (μ ^ 2 - s ^ 2) + μ ^ 2 * τ ^ 2 := by
  rw [flFlowR_sq_eq hμ hs₀ hsμ τ, ← flFlowR_radicand_eq hμ hs₀ hsμ τ]

/-- Minimum radius along the FL flowfield: $s^2 / \mu \le r(\tau; s)$ for all $\tau \in \mathbb{R}$,
with $r(\bar{\tau}; s) = s^2 / \mu$. -/
theorem flFlowR_ge_min {μ s : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ) (τ : ℝ) :
    s ^ 2 / μ ≤ flFlowR μ s τ ∧ flFlowR μ s (flTurnTime μ s) = s ^ 2 / μ := by
  have hmin_nonneg : 0 ≤ s ^ 2 / μ := div_nonneg (sq_nonneg s) hμ.le
  refine ⟨?_, ?_⟩
  · rw [flFlowR_def, flFlowR_radicand_eq hμ hs₀ hsμ τ]
    calc
      s ^ 2 / μ = Real.sqrt ((s ^ 2 / μ) ^ 2) := (Real.sqrt_sq hmin_nonneg).symm
      _ ≤ Real.sqrt ((s ^ 2 / μ) ^ 2 + (μ * τ - (s / μ) * Real.sqrt (μ ^ 2 - s ^ 2)) ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg (μ * τ - (s / μ) * Real.sqrt (μ ^ 2 - s ^ 2))])
  · rw [flFlowR_def, flFlowR_radicand_eq hμ hs₀ hsμ, flTurnTime_eq_div_sq hμ hsμ.le hs₀.le]
    have hzero : μ * (s * Real.sqrt (μ ^ 2 - s ^ 2) / μ ^ 2) -
        s / μ * Real.sqrt (μ ^ 2 - s ^ 2) = 0 := by have := hμ.ne'; field_simp; ring
    rw [hzero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hmin_nonneg]

/-- Strict positivity $0 < r(\tau; s)$ for $0 < s < \mu$ and all $\tau \in \mathbb{R}$. -/
theorem flFlowR_pos {μ s : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ) (τ : ℝ) :
    0 < flFlowR μ s τ :=
  lt_of_lt_of_le (div_pos (sq_pos_of_pos hs₀) hμ) (flFlowR_ge_min hμ hs₀ hsμ τ).1

/-- Initial condition $r(0; s) = s$ for $s \ge 0$. -/
theorem flFlowR_zero {μ s : ℝ} (hs : 0 ≤ s) : flFlowR μ s 0 = s := by simp [abs_of_nonneg hs]

/-- Retrograde angular flowfield:
$\theta(\tau; s) = \pi + \tau - \arctan((\mu^2 / s^2) \tau - \sqrt{\mu^2 / s^2 - 1}) -
\arctan(\sqrt{\mu^2 / s^2 - 1})$. -/
noncomputable def flFlowTheta (μ s τ : ℝ) : ℝ :=
  Real.pi + τ - Real.arctan ((μ ^ 2 / s ^ 2) * τ - Real.sqrt (μ ^ 2 / s ^ 2 - 1)) -
    Real.arctan (Real.sqrt (μ ^ 2 / s ^ 2 - 1))
theorem flFlowTheta_def (μ s τ : ℝ) : flFlowTheta μ s τ =
    Real.pi + τ - Real.arctan ((μ ^ 2 / s ^ 2) * τ - Real.sqrt (μ ^ 2 / s ^ 2 - 1)) -
      Real.arctan (Real.sqrt (μ ^ 2 / s ^ 2 - 1)) := rfl
@[simp, grind =] theorem flFlowTheta_zero (μ s : ℝ) : flFlowTheta μ s 0 = Real.pi := by
  simp [flFlowTheta_def]

/-- Smooth relative heading along the FL tributary flowfield:
$\psi(\tau; s) = \pi / 2 + \arctan((\mu^2 / s^2) \tau - \sqrt{\mu^2 / s^2 - 1})$. -/
noncomputable def flFlowHeading (μ s τ : ℝ) : ℝ :=
  Real.pi / 2 + Real.arctan ((μ ^ 2 / s ^ 2) * τ - Real.sqrt (μ ^ 2 / s ^ 2 - 1))
theorem flFlowHeading_def (μ s τ : ℝ) : flFlowHeading μ s τ =
    Real.pi / 2 + Real.arctan ((μ ^ 2 / s ^ 2) * τ - Real.sqrt (μ ^ 2 / s ^ 2 - 1)) := rfl

/-- For all $\tau \in \mathbb{R}$, `flFlowHeading μ s τ` lies in $(0, \pi)$ and is admissible. -/
theorem flFlowHeading_mem_admissiblePsi (μ s τ : ℝ) :
    flFlowHeading μ s τ ∈ Set.Ioo 0 Real.pi ∧ flFlowHeading μ s τ ∈ admissiblePsi := by
  have hlo := Real.neg_pi_div_two_lt_arctan ((μ ^ 2 / s ^ 2) * τ - Real.sqrt (μ ^ 2 / s ^ 2 - 1))
  have hhi := Real.arctan_lt_pi_div_two ((μ ^ 2 / s ^ 2) * τ - Real.sqrt (μ ^ 2 / s ^ 2 - 1))
  rw [flFlowHeading_def, mem_admissiblePsi]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [Real.pi_pos], by linarith⟩⟩

private lemma flFlow_arctan_arg_sq_add_one {μ s : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ)
    (τ : ℝ) :
    1 + ((μ ^ 2 / s ^ 2) * τ - Real.sqrt (μ ^ 2 / s ^ 2 - 1)) ^ 2 =
      (μ * flFlowR μ s τ / s ^ 2) ^ 2 := by
  have hsub : 0 ≤ μ ^ 2 - s ^ 2 := by nlinarith
  have hs_ne : s ≠ 0 := hs₀.ne'
  have hsqrt_div : Real.sqrt (μ ^ 2 / s ^ 2 - 1) = Real.sqrt (μ ^ 2 - s ^ 2) / s := by
    rw [show μ ^ 2 / s ^ 2 - 1 = (μ ^ 2 - s ^ 2) / s ^ 2 by field_simp,
      Real.sqrt_div hsub, Real.sqrt_sq hs₀.le]
  have hsq : Real.sqrt (μ ^ 2 - s ^ 2) ^ 2 = μ ^ 2 - s ^ 2 := Real.sq_sqrt hsub
  rw [hsqrt_div, div_pow, mul_pow, flFlowR_sq_eq_quad hμ hs₀ hsμ τ]
  field_simp; linear_combination s ^ 2 * hsq

private lemma flFlow_arctan_arg_eq {μ s : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ) (τ : ℝ) :
    (μ ^ 2 / s ^ 2) * τ - Real.sqrt (μ ^ 2 / s ^ 2 - 1) =
      (μ ^ 2 * τ - s * Real.sqrt (μ ^ 2 - s ^ 2)) / s ^ 2 := by
  have hs_ne : s ≠ 0 := hs₀.ne'
  rw [show μ ^ 2 / s ^ 2 - 1 = (μ ^ 2 - s ^ 2) / s ^ 2 by field_simp,
    Real.sqrt_div (by nlinarith), Real.sqrt_sq hs₀.le]; field_simp

/-- Sine of `flFlowHeading`: $\sin(\psi(\tau; s)) = s^2 / (\mu r(\tau; s))$. -/
theorem sin_flFlowHeading {μ s : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ) (τ : ℝ) :
    Real.sin (flFlowHeading μ s τ) = flTribSinPsi μ s (flFlowR μ s τ) := by
  have hr_pos : 0 < flFlowR μ s τ := flFlowR_pos hμ hs₀ hsμ τ
  rw [flFlowHeading_def, Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two, one_mul, zero_mul,
    add_zero, Real.cos_arctan, flFlow_arctan_arg_sq_add_one hμ hs₀ hsμ τ,
    Real.sqrt_sq (div_nonneg (mul_nonneg hμ.le hr_pos.le) (sq_nonneg s)), flTribSinPsi_def]
  have hs_ne := hs₀.ne'; have hμ_ne := hμ.ne'; have hr_ne := hr_pos.ne'; field_simp

/-- Cosine of `flFlowHeading` and its sign split across $\bar{\tau}$:
$\cos(\psi(\tau; s)) = (s \sqrt{\mu^2 - s^2} - \mu^2 \tau) / (\mu r(\tau; s))$, equal to
`+flTribCosPsiMag` for $\tau \le \bar{\tau}$ and `-flTribCosPsiMag` for $\tau \ge \bar{\tau}$. -/
theorem cos_flFlowHeading {μ s : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ) (τ : ℝ) :
    Real.cos (flFlowHeading μ s τ) =
        (s * Real.sqrt (μ ^ 2 - s ^ 2) - μ ^ 2 * τ) / (μ * flFlowR μ s τ) ∧
      (τ ≤ flTurnTime μ s →
        Real.cos (flFlowHeading μ s τ) = flTribCosPsiMag μ s (flFlowR μ s τ)) ∧
      (flTurnTime μ s ≤ τ →
        Real.cos (flFlowHeading μ s τ) = -flTribCosPsiMag μ s (flFlowR μ s τ)) := by
  have hr_pos : 0 < flFlowR μ s τ := flFlowR_pos hμ hs₀ hsμ τ
  have hs_ne := hs₀.ne'; have hμ_ne := hμ.ne'; have hr_ne := hr_pos.ne'
  have hcos : Real.cos (flFlowHeading μ s τ) =
      (s * Real.sqrt (μ ^ 2 - s ^ 2) - μ ^ 2 * τ) / (μ * flFlowR μ s τ) := by
    rw [flFlowHeading_def, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul,
      one_mul, zero_sub, Real.sin_arctan, flFlow_arctan_arg_sq_add_one hμ hs₀ hsμ τ,
      Real.sqrt_sq (div_nonneg (mul_nonneg hμ.le hr_pos.le) (sq_nonneg s)),
      flFlow_arctan_arg_eq hμ hs₀ hsμ τ]; field_simp; ring
  have hcos_sq : Real.cos (flFlowHeading μ s τ) ^ 2 =
      (flTribCosPsiMag μ s (flFlowR μ s τ)) ^ 2 := by
    have h1 : Real.cos (flFlowHeading μ s τ) ^ 2 = 1 - Real.sin (flFlowHeading μ s τ) ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq (flFlowHeading μ s τ)]
    rw [h1, sin_flFlowHeading hμ hs₀ hsμ τ, flTribSinPsi_def, flTribCosPsiMag_def]
    have hs2 : s ^ 2 ≤ flFlowR μ s τ * μ := (div_le_iff₀ hμ).mp (flFlowR_ge_min hμ hs₀ hsμ τ).1
    have hinner : 0 ≤ 1 - s ^ 4 / (μ ^ 2 * flFlowR μ s τ ^ 2) := by
      rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
    rw [Real.sq_sqrt hinner]; ring
  have hmag_nonneg : 0 ≤ flTribCosPsiMag μ s (flFlowR μ s τ) := Real.sqrt_nonneg _
  have hturn := flTurnTime_eq_div_sq hμ hsμ.le hs₀.le
  have hden_pos : 0 < μ * flFlowR μ s τ := mul_pos hμ hr_pos
  refine ⟨hcos, fun hle ↦ ?_, fun hge ↦ ?_⟩
  · rw [hturn, le_div_iff₀ (sq_pos_of_pos hμ)] at hle
    have hcos_nonneg : 0 ≤ Real.cos (flFlowHeading μ s τ) := by
      rw [hcos]; exact div_nonneg (by linarith) hden_pos.le
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcos_sq with h | h <;> linarith
  · rw [hturn, div_le_iff₀ (sq_pos_of_pos hμ)] at hge
    have hcos_nonpos : Real.cos (flFlowHeading μ s τ) ≤ 0 := by
      rw [hcos]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden_pos.le
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcos_sq with h | h <;> linarith

/-- Retrograde radial derivative:
$\mathring{r}(\tau) = (\mu^2 \tau - s \sqrt{\mu^2 - s^2}) / r(\tau) = -\dot{r}(\psi(\tau; s))$,
negative for $\tau < \bar{\tau}$, zero at $\bar{\tau}$, and positive for $\tau > \bar{\tau}$. -/
theorem hasDerivAt_flFlowR {μ s : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ) (τ : ℝ) :
    HasDerivAt (flFlowR μ s) ((μ ^ 2 * τ - s * Real.sqrt (μ ^ 2 - s ^ 2)) / flFlowR μ s τ) τ ∧
      (μ ^ 2 * τ - s * Real.sqrt (μ ^ 2 - s ^ 2)) / flFlowR μ s τ =
        -rDot μ (flFlowHeading μ s τ) ∧
      (τ < flTurnTime μ s → (μ ^ 2 * τ - s * Real.sqrt (μ ^ 2 - s ^ 2)) / flFlowR μ s τ < 0) ∧
      (τ = flTurnTime μ s → (μ ^ 2 * τ - s * Real.sqrt (μ ^ 2 - s ^ 2)) / flFlowR μ s τ = 0) ∧
      (flTurnTime μ s < τ → 0 < (μ ^ 2 * τ - s * Real.sqrt (μ ^ 2 - s ^ 2)) / flFlowR μ s τ) := by
  have hr_pos : 0 < flFlowR μ s τ := flFlowR_pos hμ hs₀ hsμ τ
  have hrad_pos : 0 < s ^ 2 - 2 * τ * s * Real.sqrt (μ ^ 2 - s ^ 2) + μ ^ 2 * τ ^ 2 := by
    rw [flFlowR_radicand_eq hμ hs₀ hsμ τ]; positivity
  have hq : HasDerivAt
      (fun x ↦ s ^ 2 - 2 * x * s * Real.sqrt (μ ^ 2 - s ^ 2) + μ ^ 2 * x ^ 2)
      (-2 * s * Real.sqrt (μ ^ 2 - s ^ 2) + 2 * μ ^ 2 * τ) τ := by
    have h1 : HasDerivAt (fun x ↦ 2 * x * s * Real.sqrt (μ ^ 2 - s ^ 2))
        (2 * s * Real.sqrt (μ ^ 2 - s ^ 2)) τ := by
      simpa using (((hasDerivAt_id' τ).const_mul 2).mul_const s).mul_const
        (Real.sqrt (μ ^ 2 - s ^ 2))
    have h2 : HasDerivAt (fun x ↦ μ ^ 2 * x ^ 2) (μ ^ 2 * (2 * τ)) τ := by
      simpa using (hasDerivAt_pow 2 τ).const_mul (μ ^ 2)
    convert ((hasDerivAt_const τ (s ^ 2)).fun_sub h1).fun_add h2 using 1; ring
  have hsqrt := (Real.hasDerivAt_sqrt hrad_pos.ne').comp τ hq
  have hturn := flTurnTime_eq_div_sq hμ hsμ.le hs₀.le
  have hμsq : 0 < μ ^ 2 := sq_pos_of_pos hμ
  have hμ_ne := hμ.ne'; have hr_ne := hr_pos.ne'
  refine ⟨?_, ?_, fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
  · have hfn : flFlowR μ s =
        Real.sqrt ∘ fun x ↦ s ^ 2 - 2 * x * s * Real.sqrt (μ ^ 2 - s ^ 2) + μ ^ 2 * x ^ 2 := rfl
    have hval : 1 / (2 *
          Real.sqrt (s ^ 2 - 2 * τ * s * Real.sqrt (μ ^ 2 - s ^ 2) + μ ^ 2 * τ ^ 2)) *
        (-2 * s * Real.sqrt (μ ^ 2 - s ^ 2) + 2 * μ ^ 2 * τ) =
        (μ ^ 2 * τ - s * Real.sqrt (μ ^ 2 - s ^ 2)) / flFlowR μ s τ := by rw [flFlowR_def]; ring
    rw [hval] at hsqrt; exact hfn ▸ hsqrt
  · rw [rDot_def, (cos_flFlowHeading hμ hs₀ hsμ τ).1]; field_simp; ring
  · rw [hturn, lt_div_iff₀ hμsq] at hlt; exact div_neg_of_neg_of_pos (by linarith) hr_pos
  · rw [heq, hturn]
    have hr_ne' := (flFlowR_pos hμ hs₀ hsμ (s * Real.sqrt (μ ^ 2 - s ^ 2) / μ ^ 2)).ne'
    field_simp; ring
  · rw [hturn, div_lt_iff₀ hμsq] at hgt; exact div_pos (by linarith) hr_pos

/-- Retrograde angular derivative:
$\mathring{\theta}(\tau) = 1 - s^2 / r(\tau)^2 = -\dot{\theta}(r(\tau), \psi(\tau; s), 1)$. -/
theorem hasDerivAt_flFlowTheta {μ s : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ) (τ : ℝ) :
    HasDerivAt (flFlowTheta μ s) (1 - s ^ 2 / (flFlowR μ s τ) ^ 2) τ ∧
      1 - s ^ 2 / (flFlowR μ s τ) ^ 2 =
        -thetaDot μ (flFlowR μ s τ) (flFlowHeading μ s τ) 1 := by
  have hr_pos : 0 < flFlowR μ s τ := flFlowR_pos hμ hs₀ hsμ τ
  have hlin : HasDerivAt (fun x ↦ (μ ^ 2 / s ^ 2) * x - Real.sqrt (μ ^ 2 / s ^ 2 - 1))
      (μ ^ 2 / s ^ 2) τ := by
    simpa using ((hasDerivAt_id' τ).const_mul (μ ^ 2 / s ^ 2)).sub_const
      (Real.sqrt (μ ^ 2 / s ^ 2 - 1))
  have hall := (((hasDerivAt_const τ Real.pi).fun_add (hasDerivAt_id' τ)).fun_sub
    ((Real.hasDerivAt_arctan _).comp τ hlin)).sub_const
      (Real.arctan (Real.sqrt (μ ^ 2 / s ^ 2 - 1)))
  have hden := flFlow_arctan_arg_sq_add_one hμ hs₀ hsμ τ
  have hμ_ne := hμ.ne'; have hs_ne := hs₀.ne'; have hr_ne := hr_pos.ne'
  refine ⟨?_, ?_⟩
  · have hfn : flFlowTheta μ s = fun x ↦ Real.pi + x -
        (Real.arctan ∘ fun y ↦ (μ ^ 2 / s ^ 2) * y - Real.sqrt (μ ^ 2 / s ^ 2 - 1)) x -
        Real.arctan (Real.sqrt (μ ^ 2 / s ^ 2 - 1)) := rfl
    rw [hfn]; convert hall using 1; rw [hden]; field_simp; ring
  · rw [thetaDot_def, sin_flFlowHeading hμ hs₀ hsμ τ, flTribSinPsi_def]; field_simp; ring

/-- Equilibrium retrograde flowfield theorem: `(flFlowR μ s, flFlowTheta μ s)` is an exact
retrograde relative trajectory on $[0, T]$ under controls `(flFlowHeading μ s, fun _ ↦ 1)` from
$(s, \pi)$. -/
theorem flFlow_isRetrogradeTrajectoryOn {μ s : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ)
    (T : ℝ) :
    IsRetrogradeTrajectoryOn μ 0 T
        (flFlowR μ s) (flFlowTheta μ s) (flFlowHeading μ s) (fun _ ↦ 1) ∧
      flFlowR μ s 0 = s ∧ flFlowTheta μ s 0 = Real.pi := by
  refine ⟨⟨fun τ _ ↦ flFlowR_pos hμ hs₀ hsμ τ, fun τ _ ↦ ?_, fun τ _ ↦ ?_⟩,
    flFlowR_zero hs₀.le, flFlowTheta_zero μ s⟩
  · obtain ⟨hd, heq, _⟩ := hasDerivAt_flFlowR hμ hs₀ hsμ τ; rwa [heq] at hd
  · obtain ⟨hd, heq⟩ := hasDerivAt_flFlowTheta hμ hs₀ hsμ τ; rwa [heq] at hd

/-- Forward-time equilibrium flowfield corollary via `IsRetrogradeTrajectoryOn.toForward`. -/
theorem flFlow_forward_isRelativeTrajectoryOn {μ s : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ)
    (T : ℝ) :
    IsRelativeTrajectoryOn μ 0 T
        (fun t ↦ flFlowR μ s (T - t)) (fun t ↦ flFlowTheta μ s (T - t))
        (fun t ↦ flFlowHeading μ s (T - t)) (fun _ ↦ 1) ∧
      flFlowR μ s (T - T) = s ∧ flFlowTheta μ s (T - T) = Real.pi :=
  ⟨(flFlow_isRetrogradeTrajectoryOn hμ hs₀ hsμ T).1.toForward,
    by simp [flFlowR_zero hs₀.le], by simp⟩

/-- Closed-form radial costate along the FL equilibrium flowfield:
$\lambda_r(\tau; s) = (\mu^2 \tau - s \sqrt{\mu^2 - s^2}) / ((\mu^2 - s^2) r(\tau; s))$. -/
noncomputable def flFlowLambdaR (μ s τ : ℝ) : ℝ :=
  (μ ^ 2 * τ - s * Real.sqrt (μ ^ 2 - s ^ 2)) / ((μ ^ 2 - s ^ 2) * flFlowR μ s τ)
theorem flFlowLambdaR_def (μ s τ : ℝ) :
    flFlowLambdaR μ s τ =
      (μ ^ 2 * τ - s * Real.sqrt (μ ^ 2 - s ^ 2)) / ((μ ^ 2 - s ^ 2) * flFlowR μ s τ) := rfl

/-- Boundary values and saddle identities for `flFlowLambdaR` at $\tau = 0$, $\tau = \bar{\tau}$,
and general $\tau \in \mathbb{R}$. -/
theorem flFlowLambdaR_properties {μ s : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ) (τ : ℝ) :
    flFlowLambdaR μ s 0 = flTerminalLambdaR μ s ∧ flFlowLambdaR μ s (flTurnTime μ s) = 0 ∧
      Real.sqrt ((flFlowLambdaR μ s τ) ^ 2 + (flNu μ s) ^ 2 / (flFlowR μ s τ) ^ 2) =
        (1 - flNu μ s) / μ ∧
      Real.cos (flFlowHeading μ s τ) = -flFlowLambdaR μ s τ / ((1 - flNu μ s) / μ) ∧
      (τ ≤ flTurnTime μ s → flFlowLambdaR μ s τ = -flLambdaRMag μ s (flFlowR μ s τ)) ∧
      (flTurnTime μ s ≤ τ → flFlowLambdaR μ s τ = flLambdaRMag μ s (flFlowR μ s τ)) := by
  have hsub_pos : 0 < μ ^ 2 - s ^ 2 := by nlinarith
  have hsub_ne := hsub_pos.ne'; have hs_ne := hs₀.ne'; have hμ_ne := hμ.ne'
  have hr_ne := (flFlowR_pos hμ hs₀ hsμ τ).ne'
  have hz : flFlowLambdaR μ s 0 = flTerminalLambdaR μ s := by
    rw [flFlowLambdaR_def, flFlowR_zero hs₀.le, flTerminalLambdaR_def]
    have hsq_ne := (Real.sqrt_pos.mpr hsub_pos).ne'; have hmul := Real.mul_self_sqrt hsub_pos.le
    field_simp; nlinarith
  have hturn : flFlowLambdaR μ s (flTurnTime μ s) = 0 := by
    rw [flFlowLambdaR_def, flTurnTime_eq_div_sq hμ hsμ.le hs₀.le,
      show μ ^ 2 * (s * Real.sqrt (μ ^ 2 - s ^ 2) / μ ^ 2) - s * Real.sqrt (μ ^ 2 - s ^ 2) = 0 by
        field_simp; ring, zero_div]
  obtain ⟨hcos, hcos_le, hcos_ge⟩ := cos_flFlowHeading hμ hs₀ hsμ τ
  have hcos_eq : Real.cos (flFlowHeading μ s τ) =
      -flFlowLambdaR μ s τ / ((1 - flNu μ s) / μ) := by
    rw [hcos, flFlowLambdaR_def, fl_saddle_denom hμ hs₀ hsμ]; field_simp; ring
  have hH : Real.sqrt ((flFlowLambdaR μ s τ) ^ 2 + (flNu μ s) ^ 2 / (flFlowR μ s τ) ^ 2) =
      (1 - flNu μ s) / μ := by
    rw [fl_saddle_denom hμ hs₀ hsμ, flFlowLambdaR_def, flNu_def]
    have hsq_rad : Real.sqrt (μ ^ 2 - s ^ 2) ^ 2 = μ ^ 2 - s ^ 2 := Real.sq_sqrt hsub_pos.le
    have hr2 := flFlowR_sq_eq_quad hμ hs₀ hsμ τ
    rw [show ((μ ^ 2 * τ - s * Real.sqrt (μ ^ 2 - s ^ 2)) / ((μ ^ 2 - s ^ 2) * flFlowR μ s τ)) ^ 2 +
        (-(s ^ 2) / (μ ^ 2 - s ^ 2)) ^ 2 / flFlowR μ s τ ^ 2 = (μ / (μ ^ 2 - s ^ 2)) ^ 2 by
        field_simp; linear_combination -(μ ^ 2 * hr2) + s ^ 2 * hsq_rad,
      Real.sqrt_sq (div_nonneg hμ.le hsub_pos.le)]
  have hratio := flLambdaRMag_div_saddle_denom hμ hs₀ hsμ (flFlowR_ge_min hμ hs₀ hsμ τ).1
  have hdenom_pos : 0 < (1 - flNu μ s) / μ := by
    rw [fl_saddle_denom hμ hs₀ hsμ]; exact div_pos hμ hsub_pos
  refine ⟨hz, hturn, hH, hcos_eq, fun hle ↦ ?_, fun hge ↦ ?_⟩
  · have h1 := hcos_le hle; rw [hcos_eq, ← hratio] at h1
    linarith [(div_left_inj₀ hdenom_pos.ne').mp h1]
  · have h1 := hcos_ge hge; rw [hcos_eq, ← hratio, ← neg_div] at h1
    linarith [(div_left_inj₀ hdenom_pos.ne').mp h1]

/-- Forward-time adjoint ODE along the FL flowfield:
$\frac{\mathrm{d}}{\mathrm{d}t} \lambda_r(T - t; s) =
+\nu (\mu / r(T - t)^2) \sin(\psi(T - t; s)) < 0$. -/
theorem hasDerivAt_flFlowLambdaR_forward {μ s : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ)
    (T t : ℝ) :
    HasDerivAt (fun x ↦ flFlowLambdaR μ s (T - x))
        (flNu μ s * (μ / (flFlowR μ s (T - t)) ^ 2) * Real.sin (flFlowHeading μ s (T - t))) t ∧
      flNu μ s * (μ / (flFlowR μ s (T - t)) ^ 2) * Real.sin (flFlowHeading μ s (T - t)) < 0 := by
  have hsub_pos : 0 < μ ^ 2 - s ^ 2 := by nlinarith
  have hsub_ne := hsub_pos.ne'; have hμ_ne := hμ.ne'
  have hr_pos : 0 < flFlowR μ s (T - t) := flFlowR_pos hμ hs₀ hsμ (T - t)
  have hr_ne := hr_pos.ne'
  have hnum_deriv : HasDerivAt (fun x ↦ μ ^ 2 * x - s * Real.sqrt (μ ^ 2 - s ^ 2)) (μ ^ 2)
      (T - t) := by
    simpa using ((hasDerivAt_id' (T - t)).const_mul (μ ^ 2)).sub_const
      (s * Real.sqrt (μ ^ 2 - s ^ 2))
  have hdiv_deriv := hnum_deriv.fun_div
    ((hasDerivAt_flFlowR hμ hs₀ hsμ (T - t)).1.const_mul (μ ^ 2 - s ^ 2))
    (mul_ne_zero hsub_ne hr_ne)
  have hsub_t : HasDerivAt (fun x ↦ T - x) (-1) t := by
    convert (hasDerivAt_const t T).fun_sub (hasDerivAt_id' t) using 1; norm_num
  have hcomp := hdiv_deriv.comp t hsub_t
  have hval_eq :
      flNu μ s * (μ / (flFlowR μ s (T - t)) ^ 2) * Real.sin (flFlowHeading μ s (T - t)) =
        -(s ^ 4) / ((μ ^ 2 - s ^ 2) * (flFlowR μ s (T - t)) ^ 3) := by
    rw [flNu_def, sin_flFlowHeading hμ hs₀ hsμ (T - t), flTribSinPsi_def]; field_simp
  refine ⟨?_, ?_⟩
  · have hfn : (fun x ↦ flFlowLambdaR μ s (T - x)) =
        (fun y ↦ (μ ^ 2 * y - s * Real.sqrt (μ ^ 2 - s ^ 2)) /
          ((μ ^ 2 - s ^ 2) * flFlowR μ s y)) ∘ fun x ↦ T - x := rfl
    have hr2 := flFlowR_sq_eq_quad hμ hs₀ hsμ (T - t)
    have hsq_rad : Real.sqrt (μ ^ 2 - s ^ 2) ^ 2 = μ ^ 2 - s ^ 2 := Real.sq_sqrt hsub_pos.le
    have hd_eq : (μ ^ 2 * ((μ ^ 2 - s ^ 2) * flFlowR μ s (T - t)) -
          (μ ^ 2 * (T - t) - s * Real.sqrt (μ ^ 2 - s ^ 2)) *
            ((μ ^ 2 - s ^ 2) *
              ((μ ^ 2 * (T - t) - s * Real.sqrt (μ ^ 2 - s ^ 2)) / flFlowR μ s (T - t)))) /
        ((μ ^ 2 - s ^ 2) * flFlowR μ s (T - t)) ^ 2 * (-1) =
        -(s ^ 4) / ((μ ^ 2 - s ^ 2) * (flFlowR μ s (T - t)) ^ 3) := by
      field_simp; rw [hr2]; linear_combination s ^ 2 * hsq_rad
    rw [hval_eq, ← hd_eq]; exact hfn ▸ hcomp
  · rw [hval_eq]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (pow_pos hs₀ 4))
      (mul_pos hsub_pos (pow_pos hr_pos 3))

/-- Constant global heading invariant along an FL tributary flowfield:
$\theta(\tau; s) - \tau + \psi(\tau; s) = 3 \pi / 2 - \arctan(\sqrt{\mu^2 / s^2 - 1})$. -/
theorem flFlow_global_heading_const (μ s τ : ℝ) :
    flFlowTheta μ s τ + (-τ) + flFlowHeading μ s τ =
      3 * Real.pi / 2 - Real.arctan (Real.sqrt (μ ^ 2 / s ^ 2 - 1)) := by
  rw [flFlowTheta_def, flFlowHeading_def]; ring

/-- Global Cartesian straight-line theorem for FL tributaries: with $\varphi_M(\tau) = -\tau$,
the global Cartesian trajectory is the affine line $(-s + \tau \sqrt{\mu^2 - s^2},\, \tau s)$ for
all $\tau \in \mathbb{R}$. -/
theorem flFlow_cartesianPos_eq_line {μ s : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ) (τ : ℝ) :
    cartesianPos (flFlowR μ s τ) (flFlowTheta μ s τ) (-τ) =
      (-s + τ * Real.sqrt (μ ^ 2 - s ^ 2), τ * s) := by
  have hsub : 0 ≤ μ ^ 2 - s ^ 2 := by nlinarith
  have hr_pos : 0 < flFlowR μ s τ := flFlowR_pos hμ hs₀ hsμ τ
  have hs_ne := hs₀.ne'; have hμ_ne := hμ.ne'; have hr_ne := hr_pos.ne'
  set a := Real.sqrt (μ ^ 2 / s ^ 2 - 1); set u := (μ ^ 2 / s ^ 2) * τ - a
  have ha_eq : a = Real.sqrt (μ ^ 2 - s ^ 2) / s := by
    dsimp only [a]; rw [show μ ^ 2 / s ^ 2 - 1 = (μ ^ 2 - s ^ 2) / s ^ 2 by field_simp,
      Real.sqrt_div hsub, Real.sqrt_sq hs₀.le]
  have ha_sq : 1 + a ^ 2 = (μ / s) ^ 2 := by
    rw [ha_eq, div_pow, Real.sq_sqrt hsub]; field_simp; ring
  have hcos_a : Real.cos (Real.arctan a) = s / μ := by
    rw [Real.cos_arctan, ha_sq, Real.sqrt_sq (div_nonneg hμ.le hs₀.le)]; field_simp
  have hsin_a : Real.sin (Real.arctan a) = Real.sqrt (μ ^ 2 - s ^ 2) / μ := by
    rw [Real.sin_arctan, ha_sq, Real.sqrt_sq (div_nonneg hμ.le hs₀.le), ha_eq]; field_simp
  have hsqrt_u : Real.sqrt (1 + u ^ 2) = μ * flFlowR μ s τ / s ^ 2 := by
    rw [flFlow_arctan_arg_sq_add_one hμ hs₀ hsμ τ,
      Real.sqrt_sq (div_nonneg (mul_nonneg hμ.le hr_pos.le) (sq_nonneg s))]
  have hcos_u : Real.cos (Real.arctan u) = s ^ 2 / (μ * flFlowR μ s τ) := by
    rw [Real.cos_arctan, hsqrt_u]; field_simp
  have hsin_u : Real.sin (Real.arctan u) =
      (μ ^ 2 * τ - s * Real.sqrt (μ ^ 2 - s ^ 2)) / (μ * flFlowR μ s τ) := by
    rw [Real.sin_arctan, hsqrt_u,
      show u = (μ ^ 2 * τ - s * Real.sqrt (μ ^ 2 - s ^ 2)) / s ^ 2 from
        flFlow_arctan_arg_eq hμ hs₀ hsμ τ]; field_simp
  have hangle : flFlowTheta μ s τ + (-τ) = Real.pi - (Real.arctan u + Real.arctan a) := by
    rw [flFlowTheta_def]; ring
  have hsq_rad : Real.sqrt (μ ^ 2 - s ^ 2) ^ 2 = μ ^ 2 - s ^ 2 := Real.sq_sqrt hsub
  rw [cartesianPos_def, hangle, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_add, Real.sin_add,
    hcos_u, hsin_u, hcos_a, hsin_a]
  ext <;> dsimp only <;> field_simp
  · linear_combination -s * hsq_rad
  · ring

/-- Rotated Cartesian straight-line formula for arbitrary terminal perimeter angle
$\varphi_{M_0}$: setting $\varphi_M(\tau) = \varphi_{M_0} - \tau$ rotates
`(-s + τ * √(μ² - s²), τ * s)` by $\varphi_{M_0}$. -/
theorem flFlow_cartesianPos_eq_rotated_line {μ s : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ)
    (φM₀ τ : ℝ) :
    cartesianPos (flFlowR μ s τ) (flFlowTheta μ s τ) (φM₀ - τ) =
      ((-s + τ * Real.sqrt (μ ^ 2 - s ^ 2)) * Real.cos φM₀ - (τ * s) * Real.sin φM₀,
        (-s + τ * Real.sqrt (μ ^ 2 - s ^ 2)) * Real.sin φM₀ + (τ * s) * Real.cos φM₀) := by
  have hbase := flFlow_cartesianPos_eq_line hμ hs₀ hsμ τ
  set α := flFlowTheta μ s τ + (-τ)
  have hx : flFlowR μ s τ * Real.cos α = -s + τ * Real.sqrt (μ ^ 2 - s ^ 2) := by
    simpa [cartesianPos_def, α] using congrArg Prod.fst hbase
  have hy : flFlowR μ s τ * Real.sin α = τ * s := by
    simpa [cartesianPos_def, α] using congrArg Prod.snd hbase
  rw [cartesianPos_def, show flFlowTheta μ s τ + (φM₀ - τ) = α + φM₀ by dsimp only [α]; ring,
    show flFlowR μ s τ * Real.cos (α + φM₀) =
      (-s + τ * Real.sqrt (μ ^ 2 - s ^ 2)) * Real.cos φM₀ - (τ * s) * Real.sin φM₀ by
      rw [Real.cos_add]; linear_combination Real.cos φM₀ * hx - Real.sin φM₀ * hy,
    show flFlowR μ s τ * Real.sin (α + φM₀) =
      (-s + τ * Real.sqrt (μ ^ 2 - s ^ 2)) * Real.sin φM₀ + (τ * s) * Real.cos φM₀ by
      rw [Real.sin_add]; linear_combination Real.sin φM₀ * hx + Real.cos φM₀ * hy]

end Papers.arxiv_2401_14994

end
