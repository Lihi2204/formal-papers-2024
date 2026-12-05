module

public import Papers.arxiv_2401_14994.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Lady in the Lake: Classical Solution, Escape Angle, and Barrier Surface

Formalization of Section 2 of `arXiv:2401.14994`: equilibrium state adjoints and heading controls,
flow integration, straight-line global Cartesian trajectories, Hamilton–Jacobi–Isaacs saddle-point
verification of the classical value function, the antipodal escape angle $\theta_T$, the unique
critical speed ratio $\mu_{\mathrm{crit}} \approx 0.21723$, and the semi-permeable barrier curve
$B(r)$ with its vertical translates.

## Main declarations

- `Papers.arxiv_2401_14994.classicalTerminalAdjoint`,
  `Papers.arxiv_2401_14994.classicalLambdaR`,
  `Papers.arxiv_2401_14994.classicalCosPsi`, `Papers.arxiv_2401_14994.classicalSinPsi`,
  `Papers.arxiv_2401_14994.classicalHeading`: terminal adjoint $\nu$, radial adjoint
  $\lambda_r(r)$, and
  equilibrium heading $\psi^*(r) = \arcsin(\mu / r)$ on $r \ge \mu$.
- `Papers.arxiv_2401_14994.classicalHamiltonian_zero_iff_sq`,
  `Papers.arxiv_2401_14994.classicalHeading_matches_general_saddle`,
  `Papers.arxiv_2401_14994.hasDerivAt_classicalLambdaR_along_traj`,
  `Papers.arxiv_2401_14994.classical_dtheta_dr`:
  zero-Hamiltonian characterization, saddle-control matching, adjoint ODE verification, and
  equilibrium slope $\mathrm{d}\theta / \mathrm{d}r$.
- `Papers.arxiv_2401_14994.classicalAntideriv`,
  `Papers.arxiv_2401_14994.hasDerivAt_classicalAntideriv`,
  `Papers.arxiv_2401_14994.classicalValue`, `Papers.arxiv_2401_14994.classicalFlow_integral`:
  exact antiderivative,
  closed-form classical value function $V(r, \theta)$, and flow-integral identity.
- `Papers.arxiv_2401_14994.classicalTrajR`, `Papers.arxiv_2401_14994.classicalTrajTheta`,
  `Papers.arxiv_2401_14994.classicalTrajExitTime`,
  `Papers.arxiv_2401_14994.classicalTraj_isRelativeTrajectoryOn`,
  `Papers.arxiv_2401_14994.classicalTraj_cartesianPos_straight_line`: explicit closed-form
  classical
  equilibrium trajectory and straight-line global Cartesian path tangent to radius $\mu$.
- `Papers.arxiv_2401_14994.hasDerivAt_classicalValue_along_traj`,
  `Papers.arxiv_2401_14994.classical_upper_bound_of_omega_one`,
  `Papers.arxiv_2401_14994.classical_lower_bound_of_classicalHeading`: HJI chain rule and
  saddle-point
  optimality bounds for $V(r, \theta)$.
- `Papers.arxiv_2401_14994.escapeAngle`, `Papers.arxiv_2401_14994.strictMonoOn_escapeAngle`,
  `Papers.arxiv_2401_14994.existsUnique_criticalSpeed`, `Papers.arxiv_2401_14994.criticalSpeed`,
  `Papers.arxiv_2401_14994.escapeAngle_pos_iff`, `Papers.arxiv_2401_14994.criticalSpeed_bounds`:
  antipodal escape angle
  $\theta_T(\mu)$, strict monotonicity, and critical speed $\mu_{\mathrm{crit}} \in (0.21, 0.22)$.
- `Papers.arxiv_2401_14994.barrier`, `Papers.arxiv_2401_14994.subBarrierRegion`,
  `Papers.arxiv_2401_14994.hasDerivAt_barrier`,
  `Papers.arxiv_2401_14994.strictAntiOn_barrier`,
  `Papers.arxiv_2401_14994.le_mu_of_mem_subBarrierRegion_of_theta_eq_pi`,
  `Papers.arxiv_2401_14994.classicalValue_sub_escapeAngle`: barrier curve $B(r)$ and sub-barrier
  region.
- `Papers.arxiv_2401_14994.barrierNormal`, `Papers.arxiv_2401_14994.barrierNormalDot`,
  `Papers.arxiv_2401_14994.barrier_condition_saddle`,
  `Papers.arxiv_2401_14994.barrier_invariance_below`,
  `Papers.arxiv_2401_14994.barrier_invariance_above`,
  `Papers.arxiv_2401_14994.barrier_printed_cos_counterexample`:
  Isaacs barrier normal saddle condition, semi-permeability of $B(r) + c$, and counterexample to
  the sign typo in the printed barrier cosine expression.

## Source correspondence

- Section `\label{sec:The_Classical_Lady_in_the_Lake_Scenario}`, equations
  `\label{eq:dλr_classical}`–`\label{eq:ψ_classical}`:
  `Papers.arxiv_2401_14994.classicalTerminalAdjoint`,
  `Papers.arxiv_2401_14994.classicalLambdaR`, `Papers.arxiv_2401_14994.classicalCosPsi`,
  `Papers.arxiv_2401_14994.classicalSinPsi`, `Papers.arxiv_2401_14994.classicalHeading`,
  `Papers.arxiv_2401_14994.classicalHamiltonian_zero_iff_sq`,
  `Papers.arxiv_2401_14994.classicalLambdaR_at_one`,
  `Papers.arxiv_2401_14994.classicalHeading_matches_general_saddle`,
  `Papers.arxiv_2401_14994.hasDerivAt_classicalLambdaR_along_traj`,
  `Papers.arxiv_2401_14994.classical_dtheta_dr`.
- Equations `\label{eq:flow_classical}`–`\label{eq:V_classical_solution}` and straight-line
  geometry: `Papers.arxiv_2401_14994.classicalAntideriv`,
  `Papers.arxiv_2401_14994.hasDerivAt_classicalAntideriv`,
  `Papers.arxiv_2401_14994.classicalValue`, `Papers.arxiv_2401_14994.classicalValue_at_one`,
  `Papers.arxiv_2401_14994.classicalFlow_integral`, `Papers.arxiv_2401_14994.classicalTrajR`,
  `Papers.arxiv_2401_14994.classicalTrajTheta`, `Papers.arxiv_2401_14994.classicalTrajExitTime`,
  `Papers.arxiv_2401_14994.classicalTraj_isRelativeTrajectoryOn`,
  `Papers.arxiv_2401_14994.classicalTraj_terminal_state`,
  `Papers.arxiv_2401_14994.classicalTraj_cartesianPos_straight_line`,
  `Papers.arxiv_2401_14994.classicalTraj_cartesianPos_affine`,
  `Papers.arxiv_2401_14994.hasDerivAt_classicalValue_along_traj`,
  `Papers.arxiv_2401_14994.classical_upper_bound_of_omega_one`,
  `Papers.arxiv_2401_14994.classical_lower_bound_of_classicalHeading`.
- Equations `\label{eq:θ_T}` and `\label{eq:B}`: `Papers.arxiv_2401_14994.escapeAngle`,
  `Papers.arxiv_2401_14994.classicalValue_antipodalPoint`,
  `Papers.arxiv_2401_14994.hasDerivAt_escapeAngle`,
  `Papers.arxiv_2401_14994.strictMonoOn_escapeAngle`,
  `Papers.arxiv_2401_14994.existsUnique_criticalSpeed`,
  `Papers.arxiv_2401_14994.criticalSpeed`, `Papers.arxiv_2401_14994.escapeAngle_pos_iff`,
  `Papers.arxiv_2401_14994.criticalSpeed_bounds`,
  `Papers.arxiv_2401_14994.criticalSpeed_lt_half`,
  `Papers.arxiv_2401_14994.escapeAngle_half_pos`, `Papers.arxiv_2401_14994.barrier`,
  `Papers.arxiv_2401_14994.subBarrierRegion`,
  `Papers.arxiv_2401_14994.barrier_at_mu`, `Papers.arxiv_2401_14994.barrier_at_one`,
  `Papers.arxiv_2401_14994.hasDerivAt_barrier`,
  `Papers.arxiv_2401_14994.strictAntiOn_barrier`, `Papers.arxiv_2401_14994.barrier_lt_pi`,
  `Papers.arxiv_2401_14994.le_mu_of_mem_subBarrierRegion_of_theta_eq_pi`,
  `Papers.arxiv_2401_14994.classicalValue_sub_escapeAngle`,
  `Papers.arxiv_2401_14994.classicalValue_lt_escapeAngle_iff`.
- Equations `\label{eq:n}`–`\label{eq:barrier_definition}` and vertical translates of $B$:
  `Papers.arxiv_2401_14994.barrierNormal`, `Papers.arxiv_2401_14994.barrierNormalDot`,
  `Papers.arxiv_2401_14994.barrier_condition_saddle`,
  `Papers.arxiv_2401_14994.barrier_invariance_below`,
  `Papers.arxiv_2401_14994.barrier_invariance_above`,
  `Papers.arxiv_2401_14994.barrier_printed_cos_counterexample`,
  `Papers.arxiv_2401_14994.barrier_printed_cos_dot_eq`.

## Formalization Notes

- In Section `\label{sec:The_Classical_Lady_in_the_Lake_Scenario}` (display after
  `\label{eq:barrier_definition}`), the maximizing cosine for
  $-\frac{\mathrm{d}\theta}{\mathrm{d}r}\mu \cos\psi + \frac{\mu}{r}\sin\psi - \omega$ is printed
  as $\cos\psi = \frac{\mathrm{d}\theta/\mathrm{d}r}{\sqrt{(\mathrm{d}\theta/\mathrm{d}r)^2 +
  1/r^2}}$ instead of $\frac{-\mathrm{d}\theta/\mathrm{d}r}{\sqrt{(\mathrm{d}\theta/\mathrm{d}r)^2
  + 1/r^2}}$. Along $B(r)$ where $\mathrm{d}\theta/\mathrm{d}r < 0$, the printed formula yields
  normal inner product $2(\mu^2 / r^2 - 1) < 0$ (e.g. $-3/2 \ne 0$ at $\mu = 1/2$, $r = 1$),
  formalized in `Papers.arxiv_2401_14994.barrier_printed_cos_dot_eq` and
  `Papers.arxiv_2401_14994.barrier_printed_cos_counterexample`; the repaired sign is proved in
  `Papers.arxiv_2401_14994.barrier_condition_saddle`.
-/

@[expose] public section

namespace Papers.arxiv_2401_14994

private lemma sqrt_div_pos_eq {a b : ℝ} (hb : 0 < b) :
    Real.sqrt a / b = Real.sqrt (a / b ^ 2) := by
  rw [Real.sqrt_div' a (sq_nonneg b), Real.sqrt_sq hb.le]

private lemma mul_sqrt_pos_eq {a b : ℝ} (ha : 0 ≤ a) :
    a * Real.sqrt b = Real.sqrt (a ^ 2 * b) := by
  rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

private lemma one_mem_admissibleOmega : (1 : ℝ) ∈ admissibleOmega := by
  rw [mem_admissibleOmega]; norm_num

/-! ### 1. Classical Adjoint Solution and Equilibrium Controls -/

/-- Terminal radial adjoint $\nu = \sqrt{1 / \mu^2 - 1}$ in the classical game. -/
noncomputable def classicalTerminalAdjoint (μ : ℝ) : ℝ := Real.sqrt (1 / μ ^ 2 - 1)
theorem classicalTerminalAdjoint_def (μ : ℝ) :
    classicalTerminalAdjoint μ = Real.sqrt (1 / μ ^ 2 - 1) := rfl
@[simp, grind =] theorem classicalTerminalAdjoint_one : classicalTerminalAdjoint 1 = 0 := by
  simp [classicalTerminalAdjoint]

/-- Equilibrium radial adjoint $\lambda_r(r) = \sqrt{1 / \mu^2 - 1 / r^2}$ for $r \ge \mu$. -/
noncomputable def classicalLambdaR (μ r : ℝ) : ℝ := Real.sqrt (1 / μ ^ 2 - 1 / r ^ 2)
theorem classicalLambdaR_def (μ r : ℝ) :
    classicalLambdaR μ r = Real.sqrt (1 / μ ^ 2 - 1 / r ^ 2) := rfl
@[simp, grind =] theorem classicalLambdaR_self (μ : ℝ) : classicalLambdaR μ μ = 0 := by
  simp [classicalLambdaR]
@[simp, grind =] theorem classicalLambdaR_at_one (μ : ℝ) :
    classicalLambdaR μ 1 = classicalTerminalAdjoint μ := by
  simp [classicalLambdaR, classicalTerminalAdjoint]

private lemma classicalLambdaR_pos {μ r : ℝ} (hμ : 0 < μ) (hμr : μ < r) :
    0 < classicalLambdaR μ r :=
  Real.sqrt_pos.mpr (sub_pos.mpr (one_div_lt_one_div_of_lt (sq_pos_of_pos hμ) (by nlinarith)))

/-- Square of $\lambda_r(r)$ for $0 < \mu \le r$: $\lambda_r(r)^2 = 1 / \mu^2 - 1 / r^2$. -/
theorem classicalLambdaR_sq {μ r : ℝ} (hμ : 0 < μ) (hμr : μ ≤ r) :
    classicalLambdaR μ r ^ 2 = 1 / μ ^ 2 - 1 / r ^ 2 :=
  Real.sq_sqrt (sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos hμ) (by nlinarith)))

/-- Equilibrium heading cosine $\cos \psi^* = \sqrt{1 - \mu^2 / r^2}$. -/
noncomputable def classicalCosPsi (μ r : ℝ) : ℝ := Real.sqrt (1 - μ ^ 2 / r ^ 2)
theorem classicalCosPsi_def (μ r : ℝ) : classicalCosPsi μ r = Real.sqrt (1 - μ ^ 2 / r ^ 2) := rfl
@[simp, grind =] theorem classicalCosPsi_self {μ : ℝ} (hμ : μ ≠ 0) : classicalCosPsi μ μ = 0 := by
  simp [classicalCosPsi, hμ]

/-- Equilibrium heading sine $\sin \psi^* = \mu / r$. -/
noncomputable def classicalSinPsi (μ r : ℝ) : ℝ := μ / r
theorem classicalSinPsi_def (μ r : ℝ) : classicalSinPsi μ r = μ / r := rfl
@[simp, grind =] theorem classicalSinPsi_self {μ : ℝ} (hμ : μ ≠ 0) : classicalSinPsi μ μ = 1 := by
  simp [classicalSinPsi, hμ]

/-- Classical equilibrium relative heading $\psi^*(r) = \arcsin(\mu / r)$ for $r \ge \mu$. -/
noncomputable def classicalHeading (μ r : ℝ) : ℝ := Real.arcsin (μ / r)
theorem classicalHeading_def (μ r : ℝ) : classicalHeading μ r = Real.arcsin (μ / r) := rfl
@[simp, grind =] theorem classicalHeading_self {μ : ℝ} (hμ : μ ≠ 0) :
    classicalHeading μ μ = Real.pi / 2 := by simp [classicalHeading, hμ]

/-- The classical heading $\psi^*(r) = \arcsin(\mu / r)$ lies in $[-\pi, \pi]$. -/
theorem classicalHeading_mem_admissiblePsi (μ r : ℝ) :
    classicalHeading μ r ∈ admissiblePsi := by
  rw [classicalHeading_def, mem_admissiblePsi]
  have h := Real.arcsin_mem_Icc (μ / r)
  exact ⟨by linarith [h.1, Real.pi_pos], by linarith [h.2, Real.pi_pos]⟩

/-- For $0 \le \mu \le r$ with $0 < r$, $\sin(\psi^*(r)) = \mu / r$. -/
theorem sin_classicalHeading {μ r : ℝ} (hμ : 0 ≤ μ) (hμr : μ ≤ r) (hr : 0 < r) :
    Real.sin (classicalHeading μ r) = classicalSinPsi μ r :=
  Real.sin_arcsin (by linarith [div_nonneg hμ hr.le]) ((div_le_one hr).mpr hμr)

@[simp, grind =] theorem cos_classicalHeading (μ r : ℝ) :
    Real.cos (classicalHeading μ r) = classicalCosPsi μ r := by
  rw [classicalHeading_def, classicalCosPsi_def, Real.cos_arcsin, div_pow]

/-- Zero-Hamiltonian characterization at the classical saddle: for $\mu > 0$ and $r > 0$,
$\mu \sqrt{\lambda_r^2 + 1 / r^2} - 1 = 0 \iff \lambda_r^2 = 1 / \mu^2 - 1 / r^2$. -/
theorem classicalHamiltonian_zero_iff_sq {μ r lamR : ℝ} (hμ : 0 < μ) (hr : 0 < r) :
    μ * Real.sqrt (lamR ^ 2 + 1 / r ^ 2) - 1 = 0 ↔ lamR ^ 2 = 1 / μ ^ 2 - 1 / r ^ 2 := by
  have hpos : 0 ≤ lamR ^ 2 + 1 / r ^ 2 := by positivity
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h2 := congrArg (· ^ 2) (eq_div_of_mul_eq hμ.ne' (by linarith) :
      Real.sqrt (lamR ^ 2 + 1 / r ^ 2) = 1 / μ)
    rw [Real.sq_sqrt hpos, one_div_pow] at h2; linarith
  · rw [show lamR ^ 2 + 1 / r ^ 2 = (1 / μ) ^ 2 by rw [h, one_div_pow]; ring,
      Real.sqrt_sq (one_div_nonneg.mpr hμ.le)]; field_simp; ring

/-- Substituting $\lambda_r = \sqrt{1 / \mu^2 - 1 / r^2}$ into the general saddle controls gives
`classicalCosPsi μ r` and `classicalSinPsi μ r` for $0 < \mu \le r$. -/
theorem classicalHeading_matches_general_saddle {μ r : ℝ} (hμ : 0 < μ) (hμr : μ ≤ r) :
    classicalLambdaR μ r / Real.sqrt (classicalLambdaR μ r ^ 2 + 1 / r ^ 2) =
        classicalCosPsi μ r ∧
      1 / (r * Real.sqrt (classicalLambdaR μ r ^ 2 + 1 / r ^ 2)) = classicalSinPsi μ r := by
  have hr : 0 < r := lt_of_lt_of_le hμ hμr
  have hroot : Real.sqrt (classicalLambdaR μ r ^ 2 + 1 / r ^ 2) = 1 / μ := by
    rw [show classicalLambdaR μ r ^ 2 + 1 / r ^ 2 = (1 / μ) ^ 2 by
      rw [classicalLambdaR_sq hμ hμr, one_div_pow]; ring, Real.sqrt_sq (one_div_nonneg.mpr hμ.le)]
  refine ⟨?_, by rw [hroot, classicalSinPsi_def]; field_simp⟩
  rw [hroot, show classicalLambdaR μ r / (1 / μ) = μ * classicalLambdaR μ r by field_simp,
    classicalLambdaR_def, classicalCosPsi_def, mul_sqrt_pos_eq hμ.le]; congr 1; field_simp

/-- The classical Hamiltonian vanishes at $(\lambda_r(r), 1, \psi^*(r), 1)$ when $0 < \mu \le r$. -/
theorem classicalHamiltonian_at_classicalHeading {μ r : ℝ} (hμ : 0 < μ) (hμr : μ ≤ r) :
    classicalHamiltonian μ r (classicalLambdaR μ r) 1 (classicalHeading μ r) 1 = 0 := by
  have hr : 0 < r := lt_of_lt_of_le hμ hμr
  obtain ⟨hcos, hsin⟩ := classicalHeading_matches_general_saddle hμ hμr
  rw [classicalHamiltonian_at_saddle hr.ne'
    (by rw [cos_classicalHeading, hcos]) (by rw [sin_classicalHeading hμ.le hμr hr, hsin])]
  exact (classicalHamiltonian_zero_iff_sq hμ hr).mpr (classicalLambdaR_sq hμ hμr)

private lemma classicalHamiltonian_le_zero_at_omega_one {μ r : ℝ}
    (hμ : 0 < μ) (hμr : μ ≤ r) (ψ : ℝ) :
    classicalHamiltonian μ r (classicalLambdaR μ r) 1 ψ 1 ≤ 0 := by
  have hr : 0 < r := lt_of_lt_of_le hμ hμr
  obtain ⟨hcos, hsin⟩ := classicalHeading_matches_general_saddle hμ hμr
  have hs := (classicalHamiltonian_saddle (ψ := ψ) hμ.le hr.ne'
    (by rw [cos_classicalHeading, hcos])
    (by rw [sin_classicalHeading hμ.le hμr hr, hsin]) one_mem_admissibleOmega).1
  rwa [classicalHamiltonian_at_classicalHeading hμ hμr] at hs

private lemma classicalHamiltonian_nonneg_at_classicalHeading {μ r ω : ℝ}
    (hμ : 0 < μ) (hμr : μ ≤ r) (hω : ω ∈ admissibleOmega) :
    0 ≤ classicalHamiltonian μ r (classicalLambdaR μ r) 1 (classicalHeading μ r) ω := by
  have hle := classicalHamiltonian_one_le_of_mem_admissibleOmega zero_le_one hω μ r
    (classicalLambdaR μ r) (classicalHeading μ r)
  rwa [classicalHamiltonian_at_classicalHeading hμ hμr] at hle

/-- Radial derivative of $\lambda_r(r) = \sqrt{1 / \mu^2 - 1 / r^2}$ for $0 < \mu < r$. -/
theorem hasDerivAt_classicalLambdaR {μ r : ℝ} (hμ : 0 < μ) (hμr : μ < r) :
    HasDerivAt (classicalLambdaR μ) (1 / (r ^ 3 * classicalLambdaR μ r)) r := by
  have hr : 0 < r := lt_trans hμ hμr
  have hinner : 0 < 1 / μ ^ 2 - 1 / r ^ 2 :=
    sub_pos.mpr (one_div_lt_one_div_of_lt (sq_pos_of_pos hμ) (by nlinarith))
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 / μ ^ 2 - 1 / x ^ 2) ((2 * r) / (r ^ 2) ^ 2) r :=
    ((hasDerivAt_const r (1 / μ ^ 2)).fun_sub
      ((hasDerivAt_const r 1).fun_div hsq (pow_ne_zero 2 hr.ne'))).congr_deriv (by ring)
  have hlam_ne : classicalLambdaR μ r ≠ 0 := (classicalLambdaR_pos hμ hμr).ne'
  refine ((Real.hasDerivAt_sqrt hinner.ne').comp r hsub).congr_deriv ?_
  rw [classicalLambdaR_def] at hlam_ne ⊢; field_simp

/-- Verification of the classical adjoint differential equation
$\dot{\lambda}_r = \lambda_\theta \frac{\mu}{r^2} \sin \psi^*$ (with $\lambda_\theta = 1$)
along any radial trajectory satisfying $\dot{r} = \mu \cos \psi^*(r)$ and $r(t) > \mu$. -/
theorem hasDerivAt_classicalLambdaR_along_traj {μ t : ℝ} {r : ℝ → ℝ}
    (hμ : 0 < μ) (hμr : μ < r t)
    (hr : HasDerivAt r (rDot μ (classicalHeading μ (r t))) t) :
    HasDerivAt (fun s ↦ classicalLambdaR μ (r s))
      (1 * (μ / (r t) ^ 2) * Real.sin (classicalHeading μ (r t))) t := by
  have hrt : 0 < r t := lt_trans hμ hμr
  have hlam_ne : classicalLambdaR μ (r t) ≠ 0 := (classicalLambdaR_pos hμ hμr).ne'
  have hcos_eq : classicalCosPsi μ (r t) = μ * classicalLambdaR μ (r t) := by
    rw [classicalCosPsi_def, classicalLambdaR_def, mul_sqrt_pos_eq hμ.le]; congr 1; field_simp
  refine ((hasDerivAt_classicalLambdaR hμ hμr).comp t hr).congr_deriv ?_
  rw [rDot_def, cos_classicalHeading, sin_classicalHeading hμ.le hμr.le hrt, classicalSinPsi_def,
    hcos_eq]; field_simp

/-- Equilibrium slope $\dot{\theta} / \dot{r} = -(1 / \mu) \sqrt{1 - \mu^2 / r^2}$ for
$0 < \mu < r$. -/
theorem classical_dtheta_dr {μ r : ℝ} (hμ : 0 < μ) (hμr : μ < r) :
    thetaDot μ r (classicalHeading μ r) 1 / rDot μ (classicalHeading μ r) =
      -(1 / μ) * Real.sqrt (1 - μ ^ 2 / r ^ 2) := by
  have hr : 0 < r := lt_trans hμ hμr
  have hrad_pos : 0 < 1 - μ ^ 2 / r ^ 2 := by
    rw [sub_pos, div_lt_one (sq_pos_of_pos hr)]; nlinarith
  set S := Real.sqrt (1 - μ ^ 2 / r ^ 2)
  have hS_ne : S ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
  rw [thetaDot_def, rDot_def, sin_classicalHeading hμ.le hμr.le hr, classicalSinPsi_def,
    cos_classicalHeading, classicalCosPsi_def]
  change ((μ / r) * (μ / r) - 1) / (μ * S) = -(1 / μ) * S
  rw [show (μ / r) * (μ / r) - 1 = -(S ^ 2) by rw [Real.sq_sqrt hrad_pos.le]; ring]; field_simp

private lemma eq_classical_thetaDot {μ r : ℝ} (hμ : 0 < μ) (hμr : μ < r) :
    thetaDot μ r (classicalHeading μ r) 1 =
      -(1 / μ * (Real.sqrt (1 - μ ^ 2 / r ^ 2) * rDot μ (classicalHeading μ r))) := by
  have hr : 0 < r := lt_trans hμ hμr
  have hsq : Real.sqrt (1 - μ ^ 2 / r ^ 2) ^ 2 = 1 - μ ^ 2 / r ^ 2 :=
    Real.sq_sqrt (by rw [sub_nonneg, div_le_one (sq_pos_of_pos hr)]; nlinarith)
  rw [thetaDot_def, rDot_def, sin_classicalHeading hμ.le hμr.le hr, classicalSinPsi_def,
    cos_classicalHeading, classicalCosPsi_def]
  calc
    (μ / r) * (μ / r) - 1 = -(Real.sqrt (1 - μ ^ 2 / r ^ 2) ^ 2) := by rw [hsq]; ring
    _ = -(1 / μ * (Real.sqrt (1 - μ ^ 2 / r ^ 2) * (μ * Real.sqrt (1 - μ ^ 2 / r ^ 2)))) := by
      field_simp

/-! ### 2. Classical Flow Integration, Explicit Trajectory, and Value Function -/

/-- Antiderivative $F_\mu(r) = \sqrt{r^2 - \mu^2} - \mu \arccos(\mu / r)$ of
$\sqrt{1 - \mu^2 / r^2}$ on $(\mu, \infty)$. -/
noncomputable def classicalAntideriv (μ r : ℝ) : ℝ :=
  Real.sqrt (r ^ 2 - μ ^ 2) - μ * Real.arccos (μ / r)
theorem classicalAntideriv_def (μ r : ℝ) :
    classicalAntideriv μ r = Real.sqrt (r ^ 2 - μ ^ 2) - μ * Real.arccos (μ / r) := rfl
@[simp, grind =] theorem classicalAntideriv_self {μ : ℝ} (hμ : μ ≠ 0) :
    classicalAntideriv μ μ = 0 := by simp [classicalAntideriv, hμ]
@[simp, grind =] theorem classicalAntideriv_at_one (μ : ℝ) :
    classicalAntideriv μ 1 = Real.sqrt (1 - μ ^ 2) - μ * Real.arccos μ := by
  simp [classicalAntideriv]

private lemma continuousOn_classicalAntideriv {μ : ℝ} (hμ : 0 < μ) :
    ContinuousOn (classicalAntideriv μ) (Set.Ici μ) := fun r hr ↦ by
  have hr_ne : r ≠ 0 := (lt_of_lt_of_le hμ hr).ne'
  have h1 : ContinuousAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 - μ ^ 2)) r :=
    Real.continuous_sqrt.continuousAt.comp ((continuousAt_pow r 2).sub continuousAt_const)
  exact (h1.sub (continuousAt_const.mul (Real.continuous_arccos.continuousAt.comp
    (continuousAt_const.div continuousAt_id hr_ne)))).continuousWithinAt

/-- Derivative of `classicalAntideriv μ`: for $0 < \mu < r$,
$\frac{\mathrm{d}}{\mathrm{d}r} F_\mu(r) = \sqrt{1 - \mu^2 / r^2}$. -/
theorem hasDerivAt_classicalAntideriv {μ r : ℝ} (hμ : 0 < μ) (hμr : μ < r) :
    HasDerivAt (classicalAntideriv μ) (Real.sqrt (1 - μ ^ 2 / r ^ 2)) r := by
  have hr : 0 < r := lt_trans hμ hμr
  have hsub_pos : 0 < r ^ 2 - μ ^ 2 := by nlinarith
  have hpoly : HasDerivAt (fun x : ℝ ↦ x ^ 2 - μ ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).sub_const (μ ^ 2)
  have h1 : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 - μ ^ 2))
      (r / Real.sqrt (r ^ 2 - μ ^ 2)) r :=
    ((Real.hasDerivAt_sqrt hsub_pos.ne').comp r hpoly).congr_deriv (by field_simp)
  have hdiv : HasDerivAt (fun x : ℝ ↦ μ / x) (-μ / r ^ 2) r := by
    refine ((hasDerivAt_const r μ).fun_div (hasDerivAt_id r) hr.ne').congr_deriv ?_
    simp only [id_eq]; ring
  have h2 : HasDerivAt (fun x : ℝ ↦ μ * Real.arccos (μ / x))
      (μ ^ 2 / (r ^ 2 * Real.sqrt (1 - (μ / r) ^ 2))) r :=
    (((Real.hasDerivAt_arccos (by linarith [div_pos hμ hr])
      ((div_lt_one hr).mpr hμr).ne).comp r hdiv).const_mul μ).congr_deriv (by ring)
  have hsqrt_rel : Real.sqrt (1 - (μ / r) ^ 2) = Real.sqrt (r ^ 2 - μ ^ 2) / r := by
    rw [sqrt_div_pos_eq hr]; congr 1; field_simp
  have hsqrt_ne : Real.sqrt (r ^ 2 - μ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsub_pos).ne'
  refine (h1.fun_sub h2).congr_deriv ?_
  rw [hsqrt_rel, ← div_pow, hsqrt_rel]
  have hsq : Real.sqrt (r ^ 2 - μ ^ 2) ^ 2 = r ^ 2 - μ ^ 2 := Real.sq_sqrt hsub_pos.le
  field_simp; linarith

/-- Classical Value function
$V(r, \theta) = \theta - \sqrt{1 / \mu^2 - 1} + \arccos \mu + \sqrt{r^2 / \mu^2 - 1} -
\arccos(\mu / r)$ on $r \ge \mu$. -/
noncomputable def classicalValue (μ r θ : ℝ) : ℝ :=
  θ - Real.sqrt (1 / μ ^ 2 - 1) + Real.arccos μ + Real.sqrt (r ^ 2 / μ ^ 2 - 1) -
    Real.arccos (μ / r)
theorem classicalValue_def (μ r θ : ℝ) :
    classicalValue μ r θ =
      θ - Real.sqrt (1 / μ ^ 2 - 1) + Real.arccos μ + Real.sqrt (r ^ 2 / μ ^ 2 - 1) -
        Real.arccos (μ / r) := rfl
@[simp, grind =] theorem classicalValue_at_one (μ θ : ℝ) : classicalValue μ 1 θ = θ := by
  simp only [classicalValue, one_pow, div_one]; ring

/-- Relation $V(r, \theta) = \theta - \frac{1}{\mu}(F_\mu(1) - F_\mu(r))$ for $\mu > 0$. -/
theorem classicalValue_eq_sub_antideriv {μ : ℝ} (hμ : 0 < μ) (r θ : ℝ) :
    classicalValue μ r θ =
      θ - (1 / μ) * (classicalAntideriv μ 1 - classicalAntideriv μ r) := by
  have h1 : Real.sqrt (1 - μ ^ 2) / μ = Real.sqrt (1 / μ ^ 2 - 1) := by
    rw [sqrt_div_pos_eq hμ]; congr 1; field_simp
  have h2 : Real.sqrt (r ^ 2 - μ ^ 2) / μ = Real.sqrt (r ^ 2 / μ ^ 2 - 1) := by
    rw [sqrt_div_pos_eq hμ]; congr 1; field_simp
  rw [classicalValue_def, classicalAntideriv_at_one, classicalAntideriv_def,
    show (1 / μ) * (Real.sqrt (1 - μ ^ 2) - μ * Real.arccos μ -
      (Real.sqrt (r ^ 2 - μ ^ 2) - μ * Real.arccos (μ / r))) =
      Real.sqrt (1 - μ ^ 2) / μ - Real.arccos μ -
      Real.sqrt (r ^ 2 - μ ^ 2) / μ + Real.arccos (μ / r) by field_simp; ring, h1, h2]
  ring

/-- Classical flow integral: along any relative trajectory on $[0, t_f]$ ($0 \le t_f$) under the
equilibrium controls $(\psi^*(r), 1)$ with $r(t) \ge \mu$ on $[0, t_f]$ and $r(t) > \mu$ on
$(0, t_f)$, $\theta(t_f) - \theta(0) = -\frac{1}{\mu}(F_\mu(r(t_f)) - F_\mu(r(0)))$. -/
theorem classicalFlow_integral {μ tf : ℝ} {r θ : ℝ → ℝ}
    (hμ : 0 < μ) (htf : 0 ≤ tf)
    (htraj : IsRelativeTrajectoryOn μ 0 tf r θ (fun t ↦ classicalHeading μ (r t)) (fun _ ↦ 1))
    (hr_ge : ∀ t ∈ Set.Icc 0 tf, μ ≤ r t) (hr_gt : ∀ t ∈ Set.Ioo 0 tf, μ < r t) :
    θ tf - θ 0 = -(1 / μ) * (classicalAntideriv μ (r tf) - classicalAntideriv μ (r 0)) := by
  let g : ℝ → ℝ := fun t ↦ θ t + (1 / μ) * classicalAntideriv μ (r t)
  have hcont : ContinuousOn g (Set.Icc 0 tf) := by
    have hr_cont : ContinuousOn r (Set.Icc 0 tf) := by
      simpa [Set.uIcc_of_le htf] using htraj.continuousOn_r
    have hθ_cont : ContinuousOn θ (Set.Icc 0 tf) := by
      simpa [Set.uIcc_of_le htf] using htraj.continuousOn_theta
    exact hθ_cont.add
      (continuousOn_const.mul ((continuousOn_classicalAntideriv hμ).comp hr_cont hr_ge))
  have hderiv :
      ∀ t ∈ interior (Set.Icc 0 tf), HasDerivWithinAt g 0 (interior (Set.Icc 0 tf)) t := by
    intro t ht; rw [interior_Icc] at ht
    have ht_u : t ∈ Set.uIcc 0 tf := by rw [Set.uIcc_of_le htf]; exact ⟨ht.1.le, ht.2.le⟩
    have hF_d := (hasDerivAt_classicalAntideriv hμ (hr_gt t ht)).comp t (htraj.hasDerivAt_r ht_u)
    refine ((htraj.hasDerivAt_theta ht_u).fun_add (hF_d.const_mul (1 / μ)) |>.congr_deriv
      ?_).hasDerivWithinAt
    rw [eq_classical_thetaDot hμ (hr_gt t ht)]; ring
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 tf) hcont hderiv
    (fun _ _ ↦ le_rfl)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 tf) hcont hderiv
    (fun _ _ ↦ le_rfl)
  have heq : g tf = g 0 :=
    le_antisymm (hanti ⟨le_rfl, htf⟩ ⟨htf, le_rfl⟩ htf) (hmono ⟨le_rfl, htf⟩ ⟨htf, le_rfl⟩ htf)
  change θ tf + (1 / μ) * classicalAntideriv μ (r tf) =
    θ 0 + (1 / μ) * classicalAntideriv μ (r 0) at heq; linarith

/-- Explicit radial coordinate $r(t) = \sqrt{(\sqrt{r_0^2 - \mu^2} + \mu t)^2 + \mu^2}$. -/
noncomputable def classicalTrajR (μ r₀ t : ℝ) : ℝ :=
  Real.sqrt ((Real.sqrt (r₀ ^ 2 - μ ^ 2) + μ * t) ^ 2 + μ ^ 2)
theorem classicalTrajR_def (μ r₀ t : ℝ) :
    classicalTrajR μ r₀ t = Real.sqrt ((Real.sqrt (r₀ ^ 2 - μ ^ 2) + μ * t) ^ 2 + μ ^ 2) := rfl

/-- Explicit relative angular coordinate of the classical equilibrium trajectory. -/
noncomputable def classicalTrajTheta (μ r₀ θ₀ t : ℝ) : ℝ :=
  θ₀ - (1 / μ) * (classicalAntideriv μ (classicalTrajR μ r₀ t) - classicalAntideriv μ r₀)
theorem classicalTrajTheta_def (μ r₀ θ₀ t : ℝ) :
    classicalTrajTheta μ r₀ θ₀ t =
      θ₀ - (1 / μ) * (classicalAntideriv μ (classicalTrajR μ r₀ t) - classicalAntideriv μ r₀) :=
  rfl

/-- Exit time $T = (\sqrt{1 - \mu^2} - \sqrt{r_0^2 - \mu^2}) / \mu$ to reach $r = 1$. -/
noncomputable def classicalTrajExitTime (μ r₀ : ℝ) : ℝ :=
  (Real.sqrt (1 - μ ^ 2) - Real.sqrt (r₀ ^ 2 - μ ^ 2)) / μ
theorem classicalTrajExitTime_def (μ r₀ : ℝ) :
    classicalTrajExitTime μ r₀ = (Real.sqrt (1 - μ ^ 2) - Real.sqrt (r₀ ^ 2 - μ ^ 2)) / μ := rfl

/-- Nonnegativity of `classicalTrajExitTime μ r₀` when $\mu > 0$ and $0 \le r_0 \le 1$. -/
theorem classicalTrajExitTime_nonneg {μ r₀ : ℝ} (hμ : 0 < μ) (hr₀ : 0 ≤ r₀) (hr₁ : r₀ ≤ 1) :
    0 ≤ classicalTrajExitTime μ r₀ :=
  div_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt (by nlinarith))) hμ.le

/-- Initial radial state $r(0) = r_0$ for $0 \le \mu \le r_0$. -/
theorem classicalTrajR_zero {μ r₀ : ℝ} (hμ : 0 ≤ μ) (hμr : μ ≤ r₀) :
    classicalTrajR μ r₀ 0 = r₀ := by
  rw [classicalTrajR_def, mul_zero, add_zero, Real.sq_sqrt (by nlinarith), sub_add_cancel,
    Real.sqrt_sq (le_trans hμ hμr)]

/-- Initial angular state $\theta(0) = \theta_0$ for $0 \le \mu \le r_0$. -/
theorem classicalTrajTheta_zero {μ r₀ θ₀ : ℝ} (hμ : 0 ≤ μ) (hμr : μ ≤ r₀) :
    classicalTrajTheta μ r₀ θ₀ 0 = θ₀ := by
  rw [classicalTrajTheta_def, classicalTrajR_zero hμ hμr, sub_self, mul_zero, sub_zero]

/-- Lower bound $\mu \le r(t)$ along the classical trajectory for $\mu \ge 0$. -/
theorem classicalTrajR_ge_mu {μ r₀ : ℝ} (hμ : 0 ≤ μ) (t : ℝ) :
    μ ≤ classicalTrajR μ r₀ t := by
  rw [classicalTrajR_def, Real.le_sqrt hμ (by positivity)]
  linarith [sq_nonneg (Real.sqrt (r₀ ^ 2 - μ ^ 2) + μ * t)]

private lemma classicalTrajR_gt_mu {μ r₀ t : ℝ} (hμ : 0 ≤ μ)
    (hpos : 0 < Real.sqrt (r₀ ^ 2 - μ ^ 2) + μ * t) : μ < classicalTrajR μ r₀ t := by
  rw [classicalTrajR_def, Real.lt_sqrt hμ]; nlinarith

private lemma classicalTrajR_sq_sub {μ r₀ t : ℝ} :
    classicalTrajR μ r₀ t ^ 2 - μ ^ 2 = (Real.sqrt (r₀ ^ 2 - μ ^ 2) + μ * t) ^ 2 := by
  rw [classicalTrajR_def, Real.sq_sqrt (by positivity)]; ring

/-- At `classicalTrajExitTime μ r₀`, $r(T) = 1$ whenever $0 < \mu \le 1$. -/
theorem classicalTrajR_at_exitTime {μ r₀ : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1) :
    classicalTrajR μ r₀ (classicalTrajExitTime μ r₀) = 1 := by
  rw [classicalTrajR_def, classicalTrajExitTime_def, mul_div_cancel₀ _ hμ.ne', add_sub_cancel,
    Real.sq_sqrt (by nlinarith), sub_add_cancel, Real.sqrt_one]

/-- Terminal state of the classical trajectory: $r(T) = 1$ and $\theta(T) = V(r_0, \theta_0)$. -/
theorem classicalTraj_terminal_state {μ r₀ θ₀ : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1) :
    classicalTrajR μ r₀ (classicalTrajExitTime μ r₀) = 1 ∧
      classicalTrajTheta μ r₀ θ₀ (classicalTrajExitTime μ r₀) = classicalValue μ r₀ θ₀ :=
  ⟨classicalTrajR_at_exitTime hμ hμ₁, by
    rw [classicalTrajTheta_def, classicalTrajR_at_exitTime hμ hμ₁,
      classicalValue_eq_sub_antideriv hμ]⟩

private lemma hasDerivAt_classicalTrajR {μ r₀ t : ℝ} (hμ : 0 < μ)
    (hs_nonneg : 0 ≤ Real.sqrt (r₀ ^ 2 - μ ^ 2) + μ * t) :
    HasDerivAt (classicalTrajR μ r₀) (rDot μ (classicalHeading μ (classicalTrajR μ r₀ t))) t := by
  set s := Real.sqrt (r₀ ^ 2 - μ ^ 2) + μ * t
  set rt := classicalTrajR μ r₀ t
  have hrt_pos : 0 < rt := lt_of_lt_of_le hμ (classicalTrajR_ge_mu hμ.le t)
  have hinner_pos : 0 < s ^ 2 + μ ^ 2 := by positivity
  have hs_d : HasDerivAt (fun u ↦ Real.sqrt (r₀ ^ 2 - μ ^ 2) + μ * u) μ t :=
    ((hasDerivAt_const t (Real.sqrt (r₀ ^ 2 - μ ^ 2))).fun_add
      ((hasDerivAt_id t).const_mul μ)).congr_deriv (by ring)
  have hsq_d : HasDerivAt (fun u ↦ (Real.sqrt (r₀ ^ 2 - μ ^ 2) + μ * u) ^ 2 + μ ^ 2)
      (2 * s * μ) t := ((hs_d.pow 2).add_const (μ ^ 2)).congr_deriv (by ring)
  have hcos_eq : classicalCosPsi μ rt = s / rt := by
    rw [classicalCosPsi_def]
    have hsq : rt ^ 2 = s ^ 2 + μ ^ 2 := Real.sq_sqrt hinner_pos.le
    rw [show 1 - μ ^ 2 / rt ^ 2 = (s / rt) ^ 2 by rw [div_pow, hsq]; field_simp; ring,
      Real.sqrt_sq (div_nonneg hs_nonneg hrt_pos.le)]
  refine ((Real.hasDerivAt_sqrt hinner_pos.ne').comp t hsq_d).congr_deriv ?_
  rw [rDot_def, cos_classicalHeading, hcos_eq]
  change 1 / (2 * rt) * (2 * s * μ) = μ * (s / rt); field_simp

private lemma hasDerivAt_classicalTrajTheta {μ r₀ t : ℝ} (hμ : 0 < μ)
    (hs_pos : 0 < Real.sqrt (r₀ ^ 2 - μ ^ 2) + μ * t) (θ₀ : ℝ) :
    HasDerivAt (classicalTrajTheta μ r₀ θ₀)
      (thetaDot μ (classicalTrajR μ r₀ t) (classicalHeading μ (classicalTrajR μ r₀ t)) 1) t := by
  have hμr : μ < classicalTrajR μ r₀ t := classicalTrajR_gt_mu hμ.le hs_pos
  have hF_d :=
    (hasDerivAt_classicalAntideriv hμ hμr).comp t (hasDerivAt_classicalTrajR hμ hs_pos.le)
  refine (((hF_d.sub_const (classicalAntideriv μ r₀)).const_mul (1 / μ)).const_sub θ₀).congr_deriv
    ?_
  rw [eq_classical_thetaDot hμ hμr]

/-- The explicit closed-form trajectory `(classicalTrajR μ r₀, classicalTrajTheta μ r₀ θ₀)` is a
forward relative polar trajectory on $[0, T]$ under $(\psi^*(r), 1)$ whenever $0 < \mu < r_0$ and
$0 \le T$. -/
theorem classicalTraj_isRelativeTrajectoryOn {μ r₀ θ₀ T : ℝ}
    (hμ : 0 < μ) (hμr : μ < r₀) (hT : 0 ≤ T) :
    IsRelativeTrajectoryOn μ 0 T
      (classicalTrajR μ r₀) (classicalTrajTheta μ r₀ θ₀)
      (fun t ↦ classicalHeading μ (classicalTrajR μ r₀ t)) (fun _ ↦ 1) := by
  rw [isRelativeTrajectoryOn_iff_Icc hT]
  have hs0 : 0 < Real.sqrt (r₀ ^ 2 - μ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  exact ⟨fun t _ ↦ lt_of_lt_of_le hμ (classicalTrajR_ge_mu hμ.le t),
    fun _ ht ↦ hasDerivAt_classicalTrajR hμ (by nlinarith [ht.1]),
    fun _ ht ↦ hasDerivAt_classicalTrajTheta hμ (by nlinarith [ht.1]) θ₀⟩

/-- Straight-line geometry of the classical equilibrium trajectory in global Cartesian coordinates:
when $M$ moves at $\omega = 1$ ($\varphi_M(t) = \varphi_0 + t$), `cartesianPos` moves along the
straight line tangent to the circle of radius $\mu$ at angle $\alpha = \theta_0 + \varphi_0 -
\arccos(\mu / r_0)$. -/
theorem classicalTraj_cartesianPos_straight_line {μ r₀ θ₀ φ₀ t : ℝ}
    (hμ : 0 < μ) (ht : 0 ≤ t) :
    let α := θ₀ + φ₀ - Real.arccos (μ / r₀)
    cartesianPos (classicalTrajR μ r₀ t) (classicalTrajTheta μ r₀ θ₀ t) (φ₀ + t) =
      (μ * Real.cos α - (Real.sqrt (r₀ ^ 2 - μ ^ 2) + μ * t) * Real.sin α,
        μ * Real.sin α + (Real.sqrt (r₀ ^ 2 - μ ^ 2) + μ * t) * Real.cos α) := by
  intro α
  set s := Real.sqrt (r₀ ^ 2 - μ ^ 2) + μ * t
  set rt := classicalTrajR μ r₀ t
  have hs_nonneg : 0 ≤ s := add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hμ.le ht)
  have hrt_ge : μ ≤ rt := classicalTrajR_ge_mu hμ.le t
  have hrt_pos : 0 < rt := lt_of_lt_of_le hμ hrt_ge
  have hangle : classicalTrajTheta μ r₀ θ₀ t + (φ₀ + t) = α + Real.arccos (μ / rt) := by
    have hsq : Real.sqrt (rt ^ 2 - μ ^ 2) = s := by
      rw [classicalTrajR_sq_sub, Real.sqrt_sq hs_nonneg]
    rw [classicalTrajTheta_def, classicalAntideriv_def, classicalAntideriv_def, hsq]
    dsimp only [α, s]; field_simp; ring
  have hcos_arccos : Real.cos (Real.arccos (μ / rt)) = μ / rt :=
    Real.cos_arccos (by linarith [div_nonneg hμ.le hrt_pos.le]) ((div_le_one hrt_pos).mpr hrt_ge)
  have hsin_arccos : Real.sin (Real.arccos (μ / rt)) = s / rt := by
    have hsq : rt ^ 2 = s ^ 2 + μ ^ 2 := Real.sq_sqrt (by positivity)
    have h1 : 1 - (μ / rt) ^ 2 = (s / rt) ^ 2 := by rw [div_pow, div_pow, hsq]; field_simp; ring
    rw [Real.sin_arccos, h1, Real.sqrt_sq (div_nonneg hs_nonneg hrt_pos.le)]
  rw [cartesianPos_def, hangle, Real.cos_add, Real.sin_add, hcos_arccos, hsin_arccos]
  ext <;> dsimp only <;> field_simp

/-- Affine straight-line parameterization of the classical equilibrium trajectory in global
Cartesian coordinates: $p(t) = p(0) + t (-\mu \sin \alpha, \mu \cos \alpha)$. -/
theorem classicalTraj_cartesianPos_affine {μ r₀ θ₀ φ₀ t : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t) :
    let α := θ₀ + φ₀ - Real.arccos (μ / r₀)
    let p₀ := cartesianPos (classicalTrajR μ r₀ 0) (classicalTrajTheta μ r₀ θ₀ 0) (φ₀ + 0)
    cartesianPos (classicalTrajR μ r₀ t) (classicalTrajTheta μ r₀ θ₀ t) (φ₀ + t) =
      (p₀.1 + t * (-μ * Real.sin α), p₀.2 + t * (μ * Real.cos α)) := by
  intro α p₀
  have h0 := classicalTraj_cartesianPos_straight_line (r₀ := r₀) (φ₀ := φ₀) (θ₀ := θ₀) hμ le_rfl
  have ht' := classicalTraj_cartesianPos_straight_line (r₀ := r₀) (φ₀ := φ₀) (θ₀ := θ₀) hμ ht
  dsimp only [p₀]; rw [ht', h0]; ext <;> dsimp only <;> ring

/-! ### 3. Classical HJI Verification and Saddle-Point Optimality -/

/-- Partial derivative $\partial_r V(r, \theta) = \lambda_r(r)$ for $0 < \mu < r$. -/
theorem hasDerivAt_classicalValue_r {μ r : ℝ} (hμ : 0 < μ) (hμr : μ < r) (θ : ℝ) :
    HasDerivAt (fun x ↦ classicalValue μ x θ) (classicalLambdaR μ r) r := by
  rw [show (fun x ↦ classicalValue μ x θ) =
    fun x ↦ θ - (1 / μ) * (classicalAntideriv μ 1 - classicalAntideriv μ x) by
    ext x; exact classicalValue_eq_sub_antideriv hμ x θ]
  refine ((((hasDerivAt_classicalAntideriv hμ hμr).const_sub
    (classicalAntideriv μ 1)).const_mul (1 / μ)).const_sub θ).congr_deriv ?_
  rw [classicalLambdaR_def, show -((1 / μ) * -Real.sqrt (1 - μ ^ 2 / r ^ 2)) =
    Real.sqrt (1 - μ ^ 2 / r ^ 2) / μ by ring, sqrt_div_pos_eq hμ]; congr 1; field_simp

/-- HJI chain rule for `classicalValue`: along any relative polar trajectory $(r, \theta)$ under
arbitrary controls $(\psi, \omega)$, at any time $t$ with $r(t) > \mu$,
$\frac{\mathrm{d}}{\mathrm{d}t} V(r(t), \theta(t)) =
\mathscr{H}(\mu, r(t), \lambda_r(r(t)), 1, \psi(t), \omega(t))$. -/
theorem hasDerivAt_classicalValue_along_traj {μ t₀ t₁ t : ℝ} {r θ ψ ω : ℝ → ℝ}
    (hμ : 0 < μ) (htraj : IsRelativeTrajectoryOn μ t₀ t₁ r θ ψ ω)
    (ht : t ∈ Set.uIcc t₀ t₁) (hμr : μ < r t) :
    HasDerivAt (fun s ↦ classicalValue μ (r s) (θ s))
      (classicalHamiltonian μ (r t) (classicalLambdaR μ (r t)) 1 (ψ t) (ω t)) t := by
  rw [show (fun s ↦ classicalValue μ (r s) (θ s)) = fun s ↦ θ s + classicalValue μ (r s) 0 by
    ext s; simp only [classicalValue_def]; ring]
  refine ((htraj.hasDerivAt_theta ht).fun_add
    ((hasDerivAt_classicalValue_r hμ hμr 0).comp t (htraj.hasDerivAt_r ht))).congr_deriv ?_
  rw [classicalHamiltonian_eq_pairing]; ring

private lemma continuousOn_classicalValue_along_traj {μ t₀ t₁ : ℝ} {r θ ψ ω : ℝ → ℝ}
    (hμ : 0 < μ) (ht : t₀ ≤ t₁) (htraj : IsRelativeTrajectoryOn μ t₀ t₁ r θ ψ ω)
    (hr_ge : ∀ t ∈ Set.Icc t₀ t₁, μ ≤ r t) :
    ContinuousOn (fun t ↦ classicalValue μ (r t) (θ t)) (Set.Icc t₀ t₁) := by
  rw [show (fun t ↦ classicalValue μ (r t) (θ t)) =
    fun t ↦ θ t - (1 / μ) * (classicalAntideriv μ 1 - classicalAntideriv μ (r t)) by
    ext t; exact classicalValue_eq_sub_antideriv hμ (r t) (θ t)]
  have hr_cont : ContinuousOn r (Set.Icc t₀ t₁) := by
    simpa [Set.uIcc_of_le ht] using htraj.continuousOn_r
  have hθ_cont : ContinuousOn θ (Set.Icc t₀ t₁) := by
    simpa [Set.uIcc_of_le ht] using htraj.continuousOn_theta
  exact hθ_cont.sub (continuousOn_const.mul
    (continuousOn_const.sub ((continuousOn_classicalAntideriv hμ).comp hr_cont hr_ge)))

private lemma antitoneOn_classicalValue_of_omega_one {μ t₀ t₁ : ℝ} {r θ ψ : ℝ → ℝ}
    (hμ : 0 < μ) (ht : t₀ ≤ t₁)
    (htraj : IsRelativeTrajectoryOn μ t₀ t₁ r θ ψ (fun _ ↦ 1))
    (hr_ge : ∀ t ∈ Set.Icc t₀ t₁, μ ≤ r t) (hr_gt : ∀ t ∈ Set.Ioo t₀ t₁, μ < r t) :
    AntitoneOn (fun t ↦ classicalValue μ (r t) (θ t)) (Set.Icc t₀ t₁) := by
  let f' : ℝ → ℝ := fun t ↦ classicalHamiltonian μ (r t) (classicalLambdaR μ (r t)) 1 (ψ t) 1
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Icc t₀ t₁)
    (continuousOn_classicalValue_along_traj hμ ht htraj hr_ge) ?_ ?_
  · intro t htm; rw [interior_Icc] at htm
    have ht_u : t ∈ Set.uIcc t₀ t₁ := by rw [Set.uIcc_of_le ht]; exact ⟨htm.1.le, htm.2.le⟩
    exact (hasDerivAt_classicalValue_along_traj hμ htraj ht_u (hr_gt t htm)).hasDerivWithinAt
  · intro t htm; rw [interior_Icc] at htm
    exact classicalHamiltonian_le_zero_at_omega_one hμ (hr_gt t htm).le (ψ t)

private lemma monotoneOn_classicalValue_of_classicalHeading {μ t₀ t₁ : ℝ} {r θ ω : ℝ → ℝ}
    (hμ : 0 < μ) (ht : t₀ ≤ t₁)
    (htraj : IsRelativeTrajectoryOn μ t₀ t₁ r θ (fun t ↦ classicalHeading μ (r t)) ω)
    (hω : ∀ t ∈ Set.Icc t₀ t₁, ω t ∈ admissibleOmega)
    (hr_ge : ∀ t ∈ Set.Icc t₀ t₁, μ ≤ r t) (hr_gt : ∀ t ∈ Set.Ioo t₀ t₁, μ < r t) :
    MonotoneOn (fun t ↦ classicalValue μ (r t) (θ t)) (Set.Icc t₀ t₁) := by
  let f' : ℝ → ℝ := fun t ↦
    classicalHamiltonian μ (r t) (classicalLambdaR μ (r t)) 1 (classicalHeading μ (r t)) (ω t)
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc t₀ t₁)
    (continuousOn_classicalValue_along_traj hμ ht htraj hr_ge) ?_ ?_
  · intro t htm; rw [interior_Icc] at htm
    have ht_u : t ∈ Set.uIcc t₀ t₁ := by rw [Set.uIcc_of_le ht]; exact ⟨htm.1.le, htm.2.le⟩
    exact (hasDerivAt_classicalValue_along_traj hμ htraj ht_u (hr_gt t htm)).hasDerivWithinAt
  · intro t htm; rw [interior_Icc] at htm
    exact classicalHamiltonian_nonneg_at_classicalHeading hμ (hr_gt t htm).le
      (hω t ⟨htm.1.le, htm.2.le⟩)

/-- Classical HJI upper bound: for $\omega \equiv 1$, $r \ge \mu$ on $[0, t_f]$, $r > \mu$ on
$(0, t_f)$, and $r(t_f) = 1$, $\theta(t_f) \le V(r(0), \theta(0))$ for any heading $\psi$. -/
theorem classical_upper_bound_of_omega_one {μ tf : ℝ} {r θ ψ : ℝ → ℝ}
    (hμ : 0 < μ) (htf : 0 ≤ tf) (htraj : IsRelativeTrajectoryOn μ 0 tf r θ ψ (fun _ ↦ 1))
    (hr_ge : ∀ t ∈ Set.Icc 0 tf, μ ≤ r t) (hr_gt : ∀ t ∈ Set.Ioo 0 tf, μ < r t)
    (hr_end : r tf = 1) : θ tf ≤ classicalValue μ (r 0) (θ 0) := by
  have hle : classicalValue μ (r tf) (θ tf) ≤ classicalValue μ (r 0) (θ 0) :=
    antitoneOn_classicalValue_of_omega_one hμ htf htraj hr_ge hr_gt ⟨le_rfl, htf⟩ ⟨htf, le_rfl⟩ htf
  rwa [hr_end, classicalValue_at_one] at hle

/-- Classical HJI lower bound: for $\psi = \psi^* \circ r$, $\omega(t) \in [-1, 1]$, $r \ge \mu$ on
$[0, t_f]$, $r > \mu$ on $(0, t_f)$, and $r(t_f) = 1$, $V(r(0), \theta(0)) \le \theta(t_f)$. -/
theorem classical_lower_bound_of_classicalHeading {μ tf : ℝ} {r θ ω : ℝ → ℝ}
    (hμ : 0 < μ) (htf : 0 ≤ tf)
    (htraj : IsRelativeTrajectoryOn μ 0 tf r θ (fun t ↦ classicalHeading μ (r t)) ω)
    (hω : ∀ t ∈ Set.Icc 0 tf, ω t ∈ admissibleOmega)
    (hr_ge : ∀ t ∈ Set.Icc 0 tf, μ ≤ r t) (hr_gt : ∀ t ∈ Set.Ioo 0 tf, μ < r t)
    (hr_end : r tf = 1) : classicalValue μ (r 0) (θ 0) ≤ θ tf := by
  have hle : classicalValue μ (r 0) (θ 0) ≤ classicalValue μ (r tf) (θ tf) :=
    monotoneOn_classicalValue_of_classicalHeading hμ htf htraj hω hr_ge hr_gt
      ⟨le_rfl, htf⟩ ⟨htf, le_rfl⟩ htf
  rwa [hr_end, classicalValue_at_one] at hle

/-! ### 4. Escape Angle, Critical Speed, and Barrier Curve -/

/-- Antipodal escape angle $\theta_T(\mu) = \pi - \sqrt{1 / \mu^2 - 1} + \arccos \mu$. -/
noncomputable def escapeAngle (μ : ℝ) : ℝ :=
  Real.pi - Real.sqrt (1 / μ ^ 2 - 1) + Real.arccos μ
theorem escapeAngle_def (μ : ℝ) :
    escapeAngle μ = Real.pi - Real.sqrt (1 / μ ^ 2 - 1) + Real.arccos μ := rfl
@[simp, grind =] theorem escapeAngle_one : escapeAngle 1 = Real.pi := by simp [escapeAngle]

/-- At the antipodal point $E = (\mu, \pi)$ with $\mu > 0$, $V(\mu, \pi) = \theta_T(\mu)$. -/
theorem classicalValue_antipodalPoint {μ : ℝ} (hμ : 0 < μ) :
    classicalValue μ μ Real.pi = escapeAngle μ := by
  rw [classicalValue_def, escapeAngle_def, div_self (pow_ne_zero 2 hμ.ne'), div_self hμ.ne']; simp

private lemma continuousOn_escapeAngle : ContinuousOn escapeAngle (Set.Ioc 0 1) := fun μ hμ ↦
  ((continuousAt_const.sub (Real.continuous_sqrt.continuousAt.comp
    ((continuousAt_const.div (continuousAt_pow μ 2) (pow_ne_zero 2 hμ.1.ne')).sub
      continuousAt_const))).add Real.continuous_arccos.continuousAt).continuousWithinAt

/-- Derivative $\frac{\mathrm{d}\theta_T}{\mathrm{d}\mu} = \frac{\sqrt{1 - \mu^2}}{\mu^2}$ on
$(0, 1)$. -/
theorem hasDerivAt_escapeAngle {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    HasDerivAt escapeAngle (Real.sqrt (1 - μ ^ 2) / μ ^ 2) μ := by
  have hinner : 0 < 1 / μ ^ 2 - 1 := by
    rw [sub_pos, one_lt_div (sq_pos_of_pos hμ₀)]; nlinarith
  have h1m_pos : 0 < 1 - μ ^ 2 := by nlinarith
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * μ) μ := by simpa using hasDerivAt_pow 2 μ
  have hpow : HasDerivAt (fun x : ℝ ↦ 1 / x ^ 2 - 1) (-(2 * μ) / (μ ^ 2) ^ 2) μ :=
    (((hasDerivAt_const μ 1).fun_div hsq (pow_ne_zero 2 hμ₀.ne')).sub_const 1).congr_deriv (by ring)
  have hsqrt_d := (Real.hasDerivAt_sqrt hinner.ne').comp μ hpow
  have harccos_d := Real.hasDerivAt_arccos (by linarith : μ ≠ -1) hμ₁.ne
  have hrel : Real.sqrt (1 / μ ^ 2 - 1) = Real.sqrt (1 - μ ^ 2) / μ := by
    rw [sqrt_div_pos_eq hμ₀]; congr 1; field_simp
  have h1m_ne : Real.sqrt (1 - μ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1m_pos).ne'
  refine (((hasDerivAt_const μ Real.pi).fun_sub hsqrt_d).fun_add harccos_d).congr_deriv ?_
  rw [hrel]; have hsq1 : Real.sqrt (1 - μ ^ 2) ^ 2 = 1 - μ ^ 2 := Real.sq_sqrt h1m_pos.le
  field_simp; linarith

/-- The escape angle $\theta_T(\mu)$ is strictly increasing on $(0, 1]$. -/
theorem strictMonoOn_escapeAngle : StrictMonoOn escapeAngle (Set.Ioc 0 1) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun μ ↦ Real.sqrt (1 - μ ^ 2) / μ ^ 2)
    (convex_Ioc 0 1) continuousOn_escapeAngle ?_ ?_
  · intro μ hμ; rw [interior_Ioc] at hμ; exact (hasDerivAt_escapeAngle hμ.1 hμ.2).hasDerivWithinAt
  · intro μ hμ; rw [interior_Ioc] at hμ
    exact div_pos (Real.sqrt_pos.mpr (by nlinarith [hμ.1, hμ.2])) (sq_pos_of_pos hμ.1)

private lemma escapeAngle_21_100_neg : escapeAngle (21 / 100) < 0 := by
  rw [escapeAngle_def, Real.arccos_eq_pi_div_two_sub_arcsin]
  have hsqrt : (4.65 : ℝ) < Real.sqrt (1 / (21 / 100 : ℝ) ^ 2 - 1) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have harcsin : (21 / 100 : ℝ) < Real.arcsin (21 / 100) :=
    (Real.lt_arcsin_iff_sin_lt ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
      ⟨by norm_num, by norm_num⟩).mpr (Real.sin_lt (by norm_num))
  linarith [Real.pi_lt_d4]

private lemma escapeAngle_22_100_pos : 0 < escapeAngle (22 / 100) := by
  rw [escapeAngle_def, Real.arccos_eq_pi_div_two_sub_arcsin]
  have hsqrt : Real.sqrt (1 / (22 / 100 : ℝ) ^ 2 - 1) < 4.44 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsin : (22 / 100 : ℝ) < Real.sin (223 / 1000) := by
    linarith [Real.sin_gt_sub_cube (x := 223 / 1000) (by norm_num)]
  have harcsin : Real.arcsin (22 / 100) < 223 / 1000 :=
    (Real.arcsin_lt_iff_lt_sin ⟨by norm_num, by norm_num⟩
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩).mpr hsin
  linarith [Real.pi_gt_d4]

/-- Existence and uniqueness of $\mu_{\mathrm{crit}} \in (0, 1)$ solving $\theta_T(\mu) = 0$. -/
theorem existsUnique_criticalSpeed : ∃! μc ∈ Set.Ioo (0 : ℝ) 1, escapeAngle μc = 0 := by
  have hsub : Set.Icc (21 / 100 : ℝ) (22 / 100) ⊆ Set.Ioc 0 1 := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨μc, hμc_mem, hμc_eq⟩ := intermediate_value_Icc (by norm_num : (21 / 100 : ℝ) ≤ 22 / 100)
    (continuousOn_escapeAngle.mono hsub) ⟨escapeAngle_21_100_neg.le, escapeAngle_22_100_pos.le⟩
  refine ⟨μc, ⟨⟨by linarith [hμc_mem.1], by linarith [hμc_mem.2]⟩, hμc_eq⟩, ?_⟩
  rintro y ⟨hy, hy_eq⟩
  exact strictMonoOn_escapeAngle.injOn ⟨hy.1, hy.2.le⟩ (hsub hμc_mem) (hy_eq.trans hμc_eq.symm)

/-- The unique critical speed ratio $\mu_{\mathrm{crit}} \in (0, 1)$ solving
$\theta_T(\mu_{\mathrm{crit}}) = 0$ ($\mu_{\mathrm{crit}} \approx 0.21723$). -/
noncomputable def criticalSpeed : ℝ := Classical.choose existsUnique_criticalSpeed

/-- Membership $\mu_{\mathrm{crit}} \in (0, 1)$. -/
theorem criticalSpeed_mem_Ioo : criticalSpeed ∈ Set.Ioo (0 : ℝ) 1 :=
  (Classical.choose_spec existsUnique_criticalSpeed).1.1
/-- Positivity $0 < \mu_{\mathrm{crit}}$. -/
theorem criticalSpeed_pos : 0 < criticalSpeed := criticalSpeed_mem_Ioo.1
/-- Upper bound $\mu_{\mathrm{crit}} < 1$. -/
theorem criticalSpeed_lt_one : criticalSpeed < 1 := criticalSpeed_mem_Ioo.2
@[simp, grind =] theorem escapeAngle_criticalSpeed : escapeAngle criticalSpeed = 0 :=
  (Classical.choose_spec existsUnique_criticalSpeed).1.2

/-- Uniqueness of $\mu_{\mathrm{crit}}$ on $(0, 1)$. -/
theorem criticalSpeed_unique {μ : ℝ} (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (h : escapeAngle μ = 0) :
    μ = criticalSpeed :=
  (Classical.choose_spec existsUnique_criticalSpeed).2 μ ⟨hμ, h⟩

/-- Escape positivity threshold on $(0, 1]$: $\theta_T(\mu) > 0 \iff \mu_{\mathrm{crit}} < \mu$. -/
theorem escapeAngle_pos_iff {μ : ℝ} (hμ : μ ∈ Set.Ioc (0 : ℝ) 1) :
    0 < escapeAngle μ ↔ criticalSpeed < μ := by
  rw [← escapeAngle_criticalSpeed]
  exact strictMonoOn_escapeAngle.lt_iff_lt ⟨criticalSpeed_pos, criticalSpeed_lt_one.le⟩ hμ

/-- Numerical bracket $0.21 < \mu_{\mathrm{crit}} < 0.22$. -/
theorem criticalSpeed_bounds : (21 / 100 : ℝ) < criticalSpeed ∧ criticalSpeed < 22 / 100 := by
  have hc : criticalSpeed ∈ Set.Ioc (0 : ℝ) 1 := ⟨criticalSpeed_pos, criticalSpeed_lt_one.le⟩
  refine ⟨(strictMonoOn_escapeAngle.lt_iff_lt ⟨by norm_num, by norm_num⟩ hc).mp ?_,
    (escapeAngle_pos_iff ⟨by norm_num, by norm_num⟩).mp escapeAngle_22_100_pos⟩
  rw [escapeAngle_criticalSpeed]; exact escapeAngle_21_100_neg

/-- In particular, $\mu_{\mathrm{crit}} < 1 / 2$. -/
theorem criticalSpeed_lt_half : criticalSpeed < 1 / 2 := by linarith [criticalSpeed_bounds.2]
/-- Positivity $\theta_T(1 / 2) > 0$. -/
theorem escapeAngle_half_pos : 0 < escapeAngle (1 / 2) :=
  (escapeAngle_pos_iff ⟨by norm_num, by norm_num⟩).mpr criticalSpeed_lt_half

/-- Classical barrier curve
$B(r) = \pi - \sqrt{r^2 / \mu^2 - 1} + \arccos(\mu / r)$ for $r \ge \mu$. -/
noncomputable def barrier (μ r : ℝ) : ℝ :=
  Real.pi - Real.sqrt (r ^ 2 / μ ^ 2 - 1) + Real.arccos (μ / r)
theorem barrier_def (μ r : ℝ) :
    barrier μ r = Real.pi - Real.sqrt (r ^ 2 / μ ^ 2 - 1) + Real.arccos (μ / r) := rfl
@[simp, grind =] theorem barrier_at_mu {μ : ℝ} (hμ : μ ≠ 0) : barrier μ μ = Real.pi := by
  rw [barrier_def, div_self (pow_ne_zero 2 hμ), div_self hμ]; simp
@[simp, grind =] theorem barrier_at_one (μ : ℝ) : barrier μ 1 = escapeAngle μ := by
  simp [barrier, escapeAngle]

/-- Relation $B(r) = \pi - \frac{1}{\mu} F_\mu(r)$ for $\mu > 0$. -/
theorem barrier_eq_pi_sub_antideriv {μ : ℝ} (hμ : 0 < μ) (r : ℝ) :
    barrier μ r = Real.pi - (1 / μ) * classicalAntideriv μ r := by
  have h1 : Real.sqrt (r ^ 2 - μ ^ 2) / μ = Real.sqrt (r ^ 2 / μ ^ 2 - 1) := by
    rw [sqrt_div_pos_eq hμ]; congr 1; field_simp
  rw [barrier_def, classicalAntideriv_def,
    show (1 / μ) * (Real.sqrt (r ^ 2 - μ ^ 2) - μ * Real.arccos (μ / r)) =
      Real.sqrt (r ^ 2 - μ ^ 2) / μ - Real.arccos (μ / r) by field_simp, h1]; ring

/-- Value-function shift identity: $V(r, \theta) - \theta_T(\mu) = \theta - B(r)$. -/
theorem classicalValue_sub_escapeAngle (μ r θ : ℝ) :
    classicalValue μ r θ - escapeAngle μ = θ - barrier μ r := by
  rw [classicalValue_def, escapeAngle_def, barrier_def]; ring

/-- Below-barrier characterization: $\theta < B(r) \iff V(r, \theta) < \theta_T(\mu)$. -/
theorem classicalValue_lt_escapeAngle_iff (μ r θ : ℝ) :
    classicalValue μ r θ < escapeAngle μ ↔ θ < barrier μ r := by
  have h := classicalValue_sub_escapeAngle μ r θ
  exact ⟨fun hlt ↦ by linarith, fun hlt ↦ by linarith⟩

/-- Derivative $B'(r) = -\frac{1}{\mu} \sqrt{1 - \mu^2 / r^2}$ for $0 < \mu < r$. -/
theorem hasDerivAt_barrier {μ r : ℝ} (hμ : 0 < μ) (hμr : μ < r) :
    HasDerivAt (barrier μ) (-(1 / μ) * Real.sqrt (1 - μ ^ 2 / r ^ 2)) r := by
  rw [show barrier μ = fun x ↦ Real.pi - (1 / μ) * classicalAntideriv μ x by
    ext x; exact barrier_eq_pi_sub_antideriv hμ x]
  exact (((hasDerivAt_classicalAntideriv hμ hμr).const_mul (1 / μ)).const_sub
    Real.pi).congr_deriv (by ring)

private lemma continuousOn_barrier {μ : ℝ} (hμ : 0 < μ) :
    ContinuousOn (barrier μ) (Set.Ici μ) := by
  rw [show barrier μ = fun x ↦ Real.pi - (1 / μ) * classicalAntideriv μ x by
    ext x; exact barrier_eq_pi_sub_antideriv hμ x]
  exact continuousOn_const.sub (continuousOn_const.mul (continuousOn_classicalAntideriv hμ))

/-- For $\mu > 0$, the barrier curve $B(r)$ is strictly decreasing on $[\mu, \infty)$. -/
theorem strictAntiOn_barrier {μ : ℝ} (hμ : 0 < μ) : StrictAntiOn (barrier μ) (Set.Ici μ) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg
    (f' := fun r ↦ -(1 / μ) * Real.sqrt (1 - μ ^ 2 / r ^ 2))
    (convex_Ici μ) (continuousOn_barrier hμ) ?_ ?_
  · intro r hr; rw [interior_Ici] at hr; exact (hasDerivAt_barrier hμ hr).hasDerivWithinAt
  · intro r hr; rw [interior_Ici, Set.mem_Ioi] at hr
    have hr_pos : 0 < r := lt_trans hμ hr
    have hsqrt : 0 < Real.sqrt (1 - μ ^ 2 / r ^ 2) := by
      rw [Real.sqrt_pos, sub_pos, div_lt_one (sq_pos_of_pos hr_pos)]; nlinarith
    nlinarith [one_div_pos.mpr hμ]

/-- For $0 < \mu < r$, $B(r) < \pi$. -/
theorem barrier_lt_pi {μ r : ℝ} (hμ : 0 < μ) (hμr : μ < r) : barrier μ r < Real.pi := by
  rw [← barrier_at_mu hμ.ne']
  exact strictAntiOn_barrier hμ Set.self_mem_Ici hμr.le hμr

/-- The sub-barrier region of $\mathcal{R}$ where $r \le \mu$ or $\theta \le B(r)$. -/
def subBarrierRegion (μ : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ stateSpace | p.1 ≤ μ ∨ p.2 ≤ barrier μ p.1}
theorem subBarrierRegion_def (μ : ℝ) :
    subBarrierRegion μ = {p ∈ stateSpace | p.1 ≤ μ ∨ p.2 ≤ barrier μ p.1} := rfl
@[simp, grind =] theorem mem_subBarrierRegion {μ : ℝ} {p : ℝ × ℝ} :
    p ∈ subBarrierRegion μ ↔ p ∈ stateSpace ∧ (p.1 ≤ μ ∨ p.2 ≤ barrier μ p.1) := Iff.rfl
/-- Inclusion `subBarrierRegion μ ⊆ stateSpace`. -/
theorem subBarrierRegion_subset_stateSpace (μ : ℝ) : subBarrierRegion μ ⊆ stateSpace :=
  fun _ hp ↦ hp.1

/-- Every point $(r, \pi)$ in `subBarrierRegion μ` ($\mu > 0$) satisfies $r \le \mu$. -/
theorem le_mu_of_mem_subBarrierRegion_of_theta_eq_pi {μ r : ℝ} (hμ : 0 < μ)
    (hp : (r, Real.pi) ∈ subBarrierRegion μ) : r ≤ μ := by
  by_contra hgt; push Not at hgt
  exact hp.2.elim (not_le_of_gt hgt) (not_lt_of_ge · (barrier_lt_pi hμ hgt))

/-! ### 5. Isaacs Barrier Normal Condition, Semi-Permeability, and Source Erratum -/

/-- Upward-rightward normal vector $\overrightarrow{n} = (-\mathrm{d}\theta / \mathrm{d}r, 1)$. -/
def barrierNormal (dθdr : ℝ) : ℝ × ℝ := (-dθdr, 1)
theorem barrierNormal_def (dθdr : ℝ) : barrierNormal dθdr = (-dθdr, 1) := rfl
@[simp, grind =] theorem barrierNormal_fst (dθdr : ℝ) : (barrierNormal dθdr).1 = -dθdr := rfl
@[simp, grind =] theorem barrierNormal_snd (dθdr : ℝ) : (barrierNormal dθdr).2 = 1 := rfl

/-- Inner product $\overrightarrow{n} \cdot (\dot{r}, \dot{\theta}) =
(-\mathrm{d}\theta / \mathrm{d}r) \dot{r} + \dot{\theta}$. -/
noncomputable def barrierNormalDot (μ r dθdr ψ ω : ℝ) : ℝ :=
  (-dθdr) * rDot μ ψ + thetaDot μ r ψ ω
theorem barrierNormalDot_def (μ r dθdr ψ ω : ℝ) :
    barrierNormalDot μ r dθdr ψ ω = (-dθdr) * rDot μ ψ + thetaDot μ r ψ ω := rfl

/-- Equivalence of `barrierNormalDot` with `classicalHamiltonian` at $(-\mathrm{d}\theta /
\mathrm{d}r, 1)$. -/
theorem barrierNormalDot_eq_classicalHamiltonian (μ r dθdr ψ ω : ℝ) :
    barrierNormalDot μ r dθdr ψ ω = classicalHamiltonian μ r (-dθdr) 1 ψ ω := by
  rw [barrierNormalDot_def, classicalHamiltonian_eq_pairing, one_mul]

/-- Isaacs barrier saddle-point condition along $B(r)$ for $0 < \mu < r$ and
$\mathrm{d}\theta / \mathrm{d}r = B'(r) = -(1 / \mu) \sqrt{1 - \mu^2 / r^2}$. -/
theorem barrier_condition_saddle {μ r : ℝ} (hμ : 0 < μ) (hμr : μ < r) :
    let dθdr := -(1 / μ) * Real.sqrt (1 - μ ^ 2 / r ^ 2)
    (∀ ψ : ℝ, barrierNormalDot μ r dθdr ψ 1 ≤ 0) ∧
      (∀ ψ : ℝ, barrierNormalDot μ r dθdr ψ 1 = 0 ↔
        Real.cos ψ = -dθdr / Real.sqrt (dθdr ^ 2 + 1 / r ^ 2) ∧
          Real.sin ψ = 1 / (r * Real.sqrt (dθdr ^ 2 + 1 / r ^ 2))) ∧
      (∀ ω ∈ admissibleOmega, 0 ≤ barrierNormalDot μ r dθdr (classicalHeading μ r) ω) ∧
      (∀ ω ∈ admissibleOmega,
        barrierNormalDot μ r dθdr (classicalHeading μ r) ω = 0 ↔ ω = 1) := by
  intro dθdr
  have hr : 0 < r := lt_trans hμ hμr
  have hneg_eq : -dθdr = classicalLambdaR μ r := by
    dsimp only [dθdr]
    rw [classicalLambdaR_def, neg_mul, neg_neg, one_div_mul_eq_div, sqrt_div_pos_eq hμ]
    congr 1; field_simp
  have hroot : Real.sqrt (dθdr ^ 2 + 1 / r ^ 2) = 1 / μ := by
    rw [show dθdr ^ 2 + 1 / r ^ 2 = (1 / μ) ^ 2 by
      rw [← neg_sq dθdr, hneg_eq, classicalLambdaR_sq hμ hμr.le, one_div_pow]; ring,
      Real.sqrt_sq (one_div_nonneg.mpr hμ.le)]
  refine ⟨fun ψ ↦ ?_, fun ψ ↦ ?_, fun ω hω ↦ ?_, fun ω hω ↦ ?_⟩
  · rw [barrierNormalDot_eq_classicalHamiltonian, hneg_eq]
    exact classicalHamiltonian_le_zero_at_omega_one hμ hμr.le ψ
  · rw [barrierNormalDot_eq_classicalHamiltonian, hneg_eq]
    have hiff := classicalHamiltonian_eq_max_psi_iff hμ hr.ne' (classicalLambdaR μ r) ψ 1
    rw [show μ * Real.sqrt (classicalLambdaR μ r ^ 2 + 1 / r ^ 2) - 1 = 0 by
      rw [← hneg_eq, neg_sq, hroot]; field_simp; ring] at hiff
    rw [hiff, ← hneg_eq, neg_sq]
  · rw [barrierNormalDot_eq_classicalHamiltonian, hneg_eq]
    exact classicalHamiltonian_nonneg_at_classicalHeading hμ hμr.le hω
  · rw [barrierNormalDot_eq_classicalHamiltonian, hneg_eq,
      ← classicalHamiltonian_at_classicalHeading hμ hμr.le]
    exact classicalHamiltonian_eq_at_one_iff zero_lt_one hω μ r (classicalLambdaR μ r)
      (classicalHeading μ r)

/-- Semi-permeability of $B(r) + c$ from below: for $\omega \equiv 1$, $r \ge \mu$ on $[t_0, t_1]$,
and $r > \mu$ on $(t_0, t_1)$, $t \mapsto \theta(t) - (B(r(t)) + c)$ is antitone. -/
theorem barrier_invariance_below {μ t₀ t₁ : ℝ} {r θ ψ : ℝ → ℝ}
    (hμ : 0 < μ) (ht : t₀ ≤ t₁) (htraj : IsRelativeTrajectoryOn μ t₀ t₁ r θ ψ (fun _ ↦ 1))
    (hr_ge : ∀ t ∈ Set.Icc t₀ t₁, μ ≤ r t) (hr_gt : ∀ t ∈ Set.Ioo t₀ t₁, μ < r t) (c : ℝ) :
    AntitoneOn (fun t ↦ θ t - (barrier μ (r t) + c)) (Set.Icc t₀ t₁) := fun s hs u hu hsu ↦ by
  have hle := antitoneOn_classicalValue_of_omega_one hμ ht htraj hr_ge hr_gt hs hu hsu
  dsimp only at hle ⊢
  linarith [classicalValue_sub_escapeAngle μ (r s) (θ s),
    classicalValue_sub_escapeAngle μ (r u) (θ u)]

/-- Semi-permeability of $B(r) + c$ from above: for $\psi = \psi^* \circ r$, $\omega \in [-1, 1]$,
$r \ge \mu$ on $[t_0, t_1]$, and $r > \mu$ on $(t_0, t_1)$, $t \mapsto \theta(t) - (B(r(t)) + c)$
is monotone. -/
theorem barrier_invariance_above {μ t₀ t₁ : ℝ} {r θ ω : ℝ → ℝ}
    (hμ : 0 < μ) (ht : t₀ ≤ t₁)
    (htraj : IsRelativeTrajectoryOn μ t₀ t₁ r θ (fun t ↦ classicalHeading μ (r t)) ω)
    (hω : ∀ t ∈ Set.Icc t₀ t₁, ω t ∈ admissibleOmega)
    (hr_ge : ∀ t ∈ Set.Icc t₀ t₁, μ ≤ r t) (hr_gt : ∀ t ∈ Set.Ioo t₀ t₁, μ < r t) (c : ℝ) :
    MonotoneOn (fun t ↦ θ t - (barrier μ (r t) + c)) (Set.Icc t₀ t₁) := fun s hs u hu hsu ↦ by
  have hle := monotoneOn_classicalValue_of_classicalHeading hμ ht htraj hω hr_ge hr_gt hs hu hsu
  dsimp only at hle ⊢
  linarith [classicalValue_sub_escapeAngle μ (r s) (θ s),
    classicalValue_sub_escapeAngle μ (r u) (θ u)]

/-- General identity for the source erratum on the barrier maximizing cosine: for $0 < \mu < r$
and $\mathrm{d}\theta / \mathrm{d}r = B'(r)$, the printed positive-sign cosine formula evaluates
the normal inner product at $\omega = 1$ to $2(\mu^2 / r^2 - 1) < 0$. -/
theorem barrier_printed_cos_dot_eq {μ r : ℝ} (hμ : 0 < μ) (hμr : μ < r) :
    let dθdr := -(1 / μ) * Real.sqrt (1 - μ ^ 2 / r ^ 2)
    let denom := Real.sqrt (dθdr ^ 2 + 1 / r ^ 2)
    let cosPrinted := dθdr / denom
    let sinPrinted := 1 / (r * denom)
    (-dθdr) * (μ * cosPrinted) + (μ / r) * sinPrinted - 1 = 2 * (μ ^ 2 / r ^ 2 - 1) ∧
      2 * (μ ^ 2 / r ^ 2 - 1) < 0 := by
  intro dθdr denom cosPrinted sinPrinted
  have hr : 0 < r := lt_trans hμ hμr
  have hdθ_sq : dθdr ^ 2 = (1 - μ ^ 2 / r ^ 2) / μ ^ 2 := by
    dsimp only [dθdr]
    rw [mul_pow, neg_sq, one_div_pow,
      Real.sq_sqrt (by rw [sub_nonneg, div_le_one (sq_pos_of_pos hr)]; nlinarith)]; ring
  have hdenom : denom = 1 / μ := by
    dsimp only [denom]
    rw [show dθdr ^ 2 + 1 / r ^ 2 = (1 / μ) ^ 2 by rw [hdθ_sq, one_div_pow]; field_simp; ring,
      Real.sqrt_sq (one_div_nonneg.mpr hμ.le)]
  refine ⟨?_, by linarith [(div_lt_one (sq_pos_of_pos hr)).mpr (by nlinarith : μ ^ 2 < r ^ 2)]⟩
  dsimp only [cosPrinted, sinPrinted]; rw [hdenom]
  rw [show (-dθdr) * (μ * (dθdr / (1 / μ))) + μ / r * (1 / (r * (1 / μ))) - 1 =
    -(μ ^ 2 * dθdr ^ 2) + μ ^ 2 / r ^ 2 - 1 by field_simp, hdθ_sq]; field_simp; ring

/-- Concrete counterexample to the printed barrier cosine sign (display after
`\label{eq:barrier_definition}`): at $\mu = 1 / 2$ ($\mu_{\mathrm{crit}} < 1 / 2 < 1$) and
$r = 1$, the printed cosine formula gives normal inner product $-3 / 2 \ne 0$. -/
theorem barrier_printed_cos_counterexample :
    criticalSpeed < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      let dθdr := -(1 / (1 / 2 : ℝ)) * Real.sqrt (1 - (1 / 2 : ℝ) ^ 2 / (1 : ℝ) ^ 2)
      let denom := Real.sqrt (dθdr ^ 2 + 1 / (1 : ℝ) ^ 2)
      let cosPrinted := dθdr / denom
      let sinPrinted := 1 / ((1 : ℝ) * denom)
      HasDerivAt (barrier (1 / 2)) dθdr 1 ∧
        (-dθdr) * ((1 / 2 : ℝ) * cosPrinted) + ((1 / 2 : ℝ) / 1) * sinPrinted - 1 = -3 / 2 ∧
        (-dθdr) * ((1 / 2 : ℝ) * cosPrinted) + ((1 / 2 : ℝ) / 1) * sinPrinted - 1 ≠ 0 := by
  refine ⟨criticalSpeed_lt_half, by norm_num, ?_⟩
  dsimp only
  have hd := hasDerivAt_barrier (μ := 1 / 2) (r := 1) (by norm_num) (by norm_num)
  have hdot := (barrier_printed_cos_dot_eq (μ := 1 / 2) (r := 1) (by norm_num) (by norm_num)).1
  exact ⟨hd, by rw [hdot]; norm_num, by rw [hdot]; norm_num⟩

end Papers.arxiv_2401_14994

end
