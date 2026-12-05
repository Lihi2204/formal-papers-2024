module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pansheng Li, Dongling Wang, "Asymptotic
   Stability of Many Numerical Schemes for Phase-Field Modeling", arXiv:2411.06943,
   https://arxiv.org/abs/2411.06943, DOI: https://doi.org/10.1007/s10915-025-03147-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Scalar Allen--Cahn ODE Foundations and Monotone Trajectory Helpers

This module formalizes under standard Lean axioms the foundational continuous and discrete
analytical objects from Section 1 of Pansheng Li and Dongling Wang, *Asymptotic Stability of Many
Numerical Schemes for Phase-Field Modeling*, `arXiv:2411.06943`
(`V4.tex`), together with reusable monotone-trajectory convergence,
critical-step infimum, and oscillation/overshoot refutation lemmas shared across the six
time-stepping schemes analyzed in Sections 2 and 3.

## Main declarations

* **Reaction, double-well potential, and free energy**:
  `reaction`, `eq_one_of_reaction_eq_zero_of_pos`, `potential`, `hasDerivAt_potential`,
  `deriv_potential`, `energy`, `hasDerivAt_energy`.
* **Closed-form exact ODE trajectory, exponential convergence, and continuous energy dissipation**:
  `exactSol`, `exactSol_radicand_pos`, `exactSol_eq_sign_of_mem`, `hasDerivAt_exactSol`,
  `exactSol_ode_eq`, `hasDerivAt_energy_exactSol`, `deriv_energy_exactSol_nonpos`,
  `antitoneOn_energy_exactSol`, `strictAntiOn_exactSol_of_one_lt`,
  `strictMonoOn_exactSol_of_mem_Ioo`, `tendsto_exactSol_atTop`, `exists_exp_decay_exactSol`.
* **Discrete asymptotic stability predicates and monotone trajectory helpers**:
  `ConvergesToSteadyState`, `ConvergesToWrongSteadyState`, `IsMonotoneSeq`,
  `ConvergesMonotonicallyToSteadyState`, `IsEnergyStable`, `not_isMonotoneSeq_of_lt_gt`,
  `not_isMonotoneSeq_of_gt_lt`, `not_convergesMonotonicallyToSteadyState_of_overshoot`,
  `convergesMonotonicallyToSteadyState_of_antitone_ge_one`,
  `convergesMonotonicallyToSteadyState_of_monotone_le_one`,
  `sInf_range_eq_zero_of_pos_of_tendsto`, `trichotomy_of_notMem_equilibria`.

## Source correspondence

* `V4.tex`, Section 1:
  - Cubic reaction $f(u) = u^3 - u$ and double-well potential $F(u) = \frac{1}{4}(u^2 - 1)^2$
    (`V4.tex:97`), scalar free energy $E(u) = \frac{1}{\varepsilon^2} F(u)$ (`V4.tex:146`):
    `reaction`, `potential`, `energy`.
  - Scalar Allen--Cahn ODE `\label{1.1}` (`V4.tex:115-117`) and closed-form exact solution
    (`V4.tex:120`): `exactSol`, `hasDerivAt_exactSol`, `exactSol_ode_eq`.
  - Exponential convergence to $\mathrm{sign}(u_0)$ (`V4.tex:134-136`) and discrete steady-state
    criterion `\label{eq:xx}` (`V4.tex:138-140`): `tendsto_exactSol_atTop`,
    `exists_exp_decay_exactSol`, `ConvergesToSteadyState`, `ConvergesToWrongSteadyState`.
  - Continuous energy dissipation law `\label{eq:ode-energy}` (`V4.tex:143-146`) and discrete
    energy stability (`V4.tex:108`): `hasDerivAt_energy_exactSol`, `deriv_energy_exactSol_nonpos`,
    `antitoneOn_energy_exactSol`, `IsEnergyStable`.
  - Monotonicity of ODE and discrete trajectories and critical-step infima (`V4.tex:167-176`):
    `strictAntiOn_exactSol_of_one_lt`, `strictMonoOn_exactSol_of_mem_Ioo`, `IsMonotoneSeq`,
    `ConvergesMonotonicallyToSteadyState`,
    `convergesMonotonicallyToSteadyState_of_antitone_ge_one`,
    `convergesMonotonicallyToSteadyState_of_monotone_le_one`,
    `sInf_range_eq_zero_of_pos_of_tendsto`.
-/

public section

namespace Papers.arxiv_2411_06943

/-! ### 1. Reaction, double-well potential, and scalar free energy -/

/-- The cubic reaction function $f(u) = u^3 - u$ governing the scalar Allen--Cahn equation. -/
def reaction (u : ℝ) : ℝ := u ^ 3 - u

/-- Function-level definitional expansion of `reaction`. -/
theorem reaction_def : reaction = fun u ↦ u ^ 3 - u := by rfl

@[simp low, grind =]
theorem reaction_apply (u : ℝ) : reaction u = u ^ 3 - u := by rfl

@[simp]
theorem reaction_zero : reaction 0 = 0 := by
  simp only [reaction_apply]
  norm_num

@[simp]
theorem reaction_one : reaction 1 = 0 := by
  simp only [reaction_apply]
  norm_num

@[simp high]
theorem reaction_neg_one : reaction (-1) = 0 := by
  simp only [reaction_apply]
  norm_num

@[simp]
theorem reaction_neg (u : ℝ) : reaction (-u) = -reaction u := by
  simp only [reaction_apply]
  ring

/-- The zeros of $f(u) = u^3 - u$ are precisely the three equilibria $0$, $1$, and $-1$. -/
theorem reaction_eq_zero_iff {u : ℝ} : reaction u = 0 ↔ u = 0 ∨ u = 1 ∨ u = -1 := by
  have hfac : reaction u = u * ((u - 1) * (u + 1)) := by
    simp only [reaction_apply]
    ring
  rw [hfac, mul_eq_zero, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- Set-membership form of the equilibrium characterization for `reaction`. -/
theorem reaction_eq_zero_iff_mem {u : ℝ} : reaction u = 0 ↔ u ∈ ({0, 1, -1} : Set ℝ) := by
  simp only [reaction_eq_zero_iff, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- The only positive equilibrium of `reaction` is $1$. -/
theorem eq_one_of_reaction_eq_zero_of_pos {u : ℝ} (hu : 0 < u) (h : reaction u = 0) : u = 1 := by
  rcases reaction_eq_zero_iff.mp h with rfl | rfl | rfl
  · exact absurd rfl hu.ne'
  · rfl
  · linarith

/-- For $u > 1$, the cubic reaction satisfies $f(u) > 0$. -/
theorem reaction_pos_of_one_lt {u : ℝ} (hu : 1 < u) : 0 < reaction u := by
  have hfac : reaction u = u * (u - 1) * (u + 1) := by
    simp only [reaction_apply]
    ring
  rw [hfac]
  exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

/-- For $u \ge 1$, the cubic reaction satisfies $f(u) \ge 0$. -/
theorem reaction_nonneg_of_one_le {u : ℝ} (hu : 1 ≤ u) : 0 ≤ reaction u := by
  have hfac : reaction u = u * (u - 1) * (u + 1) := by
    simp only [reaction_apply]
    ring
  rw [hfac]
  exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)

/-- For $u \in (0, 1)$, the cubic reaction satisfies $f(u) < 0$. -/
theorem reaction_neg_of_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo 0 1) : reaction u < 0 := by
  have hfac : reaction u = u * (u + 1) * (u - 1) := by
    simp only [reaction_apply]
    ring
  rw [hfac]
  exact mul_neg_of_pos_of_neg (mul_pos hu.1 (by linarith [hu.1])) (by linarith [hu.2])

/-- For $u \in [0, 1]$, the cubic reaction satisfies $f(u) \le 0$. -/
theorem reaction_nonpos_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc 0 1) : reaction u ≤ 0 := by
  have hfac : reaction u = u * (u + 1) * (u - 1) := by
    simp only [reaction_apply]
    ring
  rw [hfac]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hu.1 (by linarith [hu.1])) (by linarith [hu.2])

/-- Continuity of the cubic reaction function `reaction`. -/
theorem continuous_reaction : Continuous reaction := by
  rw [reaction_def]
  exact (continuous_pow 3).sub continuous_id

/-- The double-well potential $F(u) = \frac{1}{4}(u^2 - 1)^2$. -/
noncomputable def potential (u : ℝ) : ℝ := (u ^ 2 - 1) ^ 2 / 4

/-- Function-level definitional expansion of `potential`. -/
theorem potential_def : potential = fun u ↦ (u ^ 2 - 1) ^ 2 / 4 := by rfl

@[simp low, grind =]
theorem potential_apply (u : ℝ) : potential u = (u ^ 2 - 1) ^ 2 / 4 := by rfl

/-- The double-well potential $F(u) = \frac{1}{4}(u^2 - 1)^2$ is everywhere nonnegative. -/
theorem potential_nonneg (u : ℝ) : 0 ≤ potential u :=
  div_nonneg (sq_nonneg _) (by norm_num)

@[simp]
theorem potential_neg (u : ℝ) : potential (-u) = potential u := by
  simp only [potential_apply, neg_sq]

@[simp]
theorem potential_one : potential 1 = 0 := by
  simp only [potential_apply]
  norm_num

@[simp high]
theorem potential_neg_one : potential (-1) = 0 := by
  simp only [potential_neg, potential_one]

/-- Value of the double-well potential at the unstable equilibrium $u = 0$. -/
theorem potential_zero : potential 0 = 1 / 4 := by
  simp only [potential_apply]
  norm_num

/-- The double-well potential vanishes precisely at the two stable equilibria $\pm 1$. -/
theorem potential_eq_zero_iff {u : ℝ} : potential u = 0 ↔ u = 1 ∨ u = -1 := by
  rw [potential_apply, div_eq_zero_iff]
  constructor
  · rintro (hsq | hfour)
    · have hfac : (u - 1) * (u + 1) = 0 := by
        linear_combination sq_eq_zero_iff.mp hsq
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (add_eq_zero_iff_eq_neg.mp h2)
    · norm_num at hfour
  · rintro (rfl | rfl) <;> norm_num

/-- The derivative of the double-well potential $F(u) = \frac{1}{4}(u^2 - 1)^2$ is the cubic
reaction $f(u) = u^3 - u$. -/
theorem hasDerivAt_potential (u : ℝ) : HasDerivAt potential (reaction u) u := by
  rw [potential_def]
  have h1 : HasDerivAt (fun v : ℝ ↦ v ^ 2 - 1) (2 * u ^ (2 - 1)) u :=
    (hasDerivAt_pow 2 u).sub_const 1
  exact ((h1.pow 2).div_const 4).congr_deriv (by simp only [reaction_apply]; ring)

/-- Functional identity `F' = f` relating `potential` and `reaction`. -/
theorem deriv_potential : deriv potential = reaction :=
  funext fun u ↦ (hasDerivAt_potential u).deriv

/-- The scalar Allen--Cahn free energy $E_\varepsilon(u) = \frac{1}{\varepsilon^2} F(u)$. -/
noncomputable def energy (ε u : ℝ) : ℝ := potential u / ε ^ 2

/-- Function-level definitional expansion of `energy`. -/
theorem energy_def (ε : ℝ) : energy ε = fun u ↦ potential u / ε ^ 2 := by rfl

@[simp low, grind =]
theorem energy_apply (ε u : ℝ) : energy ε u = potential u / ε ^ 2 := by rfl

/-- Explicit rational formula $E_\varepsilon(u) = \frac{(u^2 - 1)^2}{4 \varepsilon^2}$. -/
theorem energy_apply_explicit (ε u : ℝ) : energy ε u = (u ^ 2 - 1) ^ 2 / (4 * ε ^ 2) := by
  simp only [energy_apply, potential_apply, div_div]

/-- The scalar free energy $E_\varepsilon(u)$ is everywhere nonnegative. -/
theorem energy_nonneg (ε u : ℝ) : 0 ≤ energy ε u :=
  div_nonneg (potential_nonneg u) (sq_nonneg ε)

@[simp]
theorem energy_neg (ε u : ℝ) : energy ε (-u) = energy ε u := by
  simp only [energy_apply, potential_neg]

@[simp]
theorem energy_one (ε : ℝ) : energy ε 1 = 0 := by
  simp only [energy_apply, potential_one, zero_div]

@[simp high]
theorem energy_neg_one (ε : ℝ) : energy ε (-1) = 0 := by
  simp only [energy_neg, energy_one]

/-- For $\varepsilon > 0$, the free energy $E_\varepsilon(u)$ vanishes if and only if
$u = \pm 1$. -/
theorem energy_eq_zero_iff {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    energy ε u = 0 ↔ u = 1 ∨ u = -1 := by
  rw [energy_apply, div_eq_zero_iff, potential_eq_zero_iff]
  exact ⟨fun h ↦ h.resolve_right (sq_pos_of_pos hε).ne', Or.inl⟩

/-- For $\varepsilon > 0$, the derivative of $u \mapsto E_\varepsilon(u)$ at $u$ is
$f(u) / \varepsilon^2$. -/
theorem hasDerivAt_energy {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    HasDerivAt (energy ε) (reaction u / ε ^ 2) u := by
  rw [energy_def]
  have h := (hasDerivAt_potential u).div (hasDerivAt_const u (ε ^ 2)) (pow_ne_zero 2 hε.ne')
  exact h.congr_deriv (by have hne : ε ≠ 0 := hε.ne'; field_simp; ring)

/-! ### 2. Scalar Allen--Cahn ODE, exact solution, and continuous energy dissipation -/

/-- Closed-form exact solution
$u(t) = u_0 / \sqrt{e^{-2t/\varepsilon^2} + u_0^2 (1 - e^{-2t/\varepsilon^2})}$
of the scalar Allen--Cahn initial value problem $u_t + \varepsilon^{-2}(u^3 - u) = 0$ with
$u(0) = u_0$. -/
noncomputable def exactSol (ε u₀ t : ℝ) : ℝ :=
  u₀ / Real.sqrt (Real.exp (-2 * t / ε ^ 2) + u₀ ^ 2 * (1 - Real.exp (-2 * t / ε ^ 2)))

/-- Function-level definitional expansion of `exactSol`. -/
theorem exactSol_def (ε u₀ : ℝ) :
    exactSol ε u₀ = fun t ↦
      u₀ / Real.sqrt (Real.exp (-2 * t / ε ^ 2) + u₀ ^ 2 * (1 - Real.exp (-2 * t / ε ^ 2))) := by
  rfl

@[simp low, grind =]
theorem exactSol_apply (ε u₀ t : ℝ) :
    exactSol ε u₀ t =
      u₀ / Real.sqrt (Real.exp (-2 * t / ε ^ 2) + u₀ ^ 2 * (1 - Real.exp (-2 * t / ε ^ 2))) := by
  rfl

/-- Positivity guard for the radicand in `exactSol` when $\varepsilon > 0$ and
$t \ge 0$. -/
theorem exactSol_radicand_pos {ε : ℝ} (hε : 0 < ε) (u₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 < Real.exp (-2 * t / ε ^ 2) + u₀ ^ 2 * (1 - Real.exp (-2 * t / ε ^ 2)) := by
  have hle : -2 * t / ε ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_pos_of_pos hε).le
  have hexp_le : Real.exp (-2 * t / ε ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr hle
  have hexp_pos : 0 < Real.exp (-2 * t / ε ^ 2) := Real.exp_pos _
  have hmul : 0 ≤ u₀ ^ 2 * (1 - Real.exp (-2 * t / ε ^ 2)) :=
    mul_nonneg (sq_nonneg u₀) (sub_nonneg.mpr hexp_le)
  linarith

@[simp]
theorem exactSol_zero (ε u₀ : ℝ) : exactSol ε u₀ 0 = u₀ := by
  simp only [exactSol_apply, mul_zero, zero_div, Real.exp_zero, sub_self, add_zero, Real.sqrt_one,
    div_one]

@[simp]
theorem exactSol_neg (ε u₀ t : ℝ) : exactSol ε (-u₀) t = -exactSol ε u₀ t := by
  simp only [exactSol_apply, neg_sq, neg_div]

/-- At any equilibrium $u_0 \in \{0, 1, -1\}$, the exact trajectory is stationary and equal to
$\mathrm{sign}(u_0)$. -/
theorem exactSol_eq_sign_of_mem (ε : ℝ) {u₀ : ℝ} (hu₀ : u₀ ∈ ({0, 1, -1} : Set ℝ)) (t : ℝ) :
    exactSol ε u₀ t = Real.sign u₀ := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu₀
  rcases hu₀ with rfl | rfl | rfl
  · simp only [exactSol_apply, zero_div, Real.sign_zero]
  · have hrad : Real.exp (-2 * t / ε ^ 2) + (1 : ℝ) ^ 2 * (1 - Real.exp (-2 * t / ε ^ 2)) = 1 := by
      ring
    rw [exactSol_apply, hrad, Real.sqrt_one, div_one, Real.sign_one]
  · have hrad : Real.exp (-2 * t / ε ^ 2) + (1 : ℝ) ^ 2 * (1 - Real.exp (-2 * t / ε ^ 2)) = 1 := by
      ring
    rw [show (-1 : ℝ) = -(1 : ℝ) by ring, exactSol_neg, exactSol_apply, hrad, Real.sqrt_one,
      div_one, Real.sign_neg, Real.sign_one]

/-- For $\varepsilon > 0$ and $t \ge 0$, `exactSol` has time derivative
$-f(u(t)) / \varepsilon^2$. -/
theorem hasDerivAt_exactSol {ε : ℝ} (hε : 0 < ε) (u₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (exactSol ε u₀) (-reaction (exactSol ε u₀ t) / ε ^ 2) t := by
  let e : ℝ → ℝ := fun s ↦ Real.exp (-2 * s / ε ^ 2)
  let r : ℝ → ℝ := fun s ↦ e s + u₀ ^ 2 * (1 - e s)
  have hr_pos : 0 < r t := exactSol_radicand_pos hε u₀ ht
  have hsqrt_pos : 0 < Real.sqrt (r t) := Real.sqrt_pos.mpr hr_pos
  have hlin : HasDerivAt (fun s : ℝ ↦ -2 * s / ε ^ 2) (-2 * 1 / ε ^ 2) t :=
    ((hasDerivAt_id t).const_mul (-2)).div_const (ε ^ 2)
  have he : HasDerivAt e (e t * (-2 * 1 / ε ^ 2)) t := hlin.exp
  have hr : HasDerivAt r (e t * (-2 * 1 / ε ^ 2) + u₀ ^ 2 * (0 - e t * (-2 * 1 / ε ^ 2))) t :=
    he.add (((hasDerivAt_const t (1 : ℝ)).sub he).const_mul (u₀ ^ 2))
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (r s))
      ((e t * (-2 * 1 / ε ^ 2) + u₀ ^ 2 * (0 - e t * (-2 * 1 / ε ^ 2))) /
        (2 * Real.sqrt (r t))) t :=
    hr.sqrt hr_pos.ne'
  have hquot := (hasDerivAt_const t u₀).div hsqrt hsqrt_pos.ne'
  have hgoal_eq : exactSol ε u₀ = (fun _ ↦ u₀) / fun s ↦ Real.sqrt (r s) := rfl
  rw [hgoal_eq]
  refine hquot.congr_deriv ?_
  rw [reaction_apply]
  simp only [Pi.div_apply, zero_mul, zero_sub]
  set s := Real.sqrt (r t)
  have hsq : s ^ 2 = e t + u₀ ^ 2 * (1 - e t) := Real.sq_sqrt hr_pos.le
  have hε_ne : ε ≠ 0 := hε.ne'
  have hs_ne : s ≠ 0 := hsqrt_pos.ne'
  field_simp
  rw [hsq]
  ring

/-- For $\varepsilon > 0$ and $t \ge 0$, `exactSol` satisfies the scalar Allen--Cahn ODE
$u_t + \varepsilon^{-2} f(u) = 0$. -/
theorem exactSol_ode_eq {ε : ℝ} (hε : 0 < ε) (u₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    deriv (exactSol ε u₀) t + reaction (exactSol ε u₀ t) / ε ^ 2 = 0 := by
  rw [(hasDerivAt_exactSol hε u₀ ht).deriv]
  ring

/-- Continuous energy dissipation identity $\frac{\mathrm{d}}{\mathrm{d}t} E_\varepsilon(u(t)) =
-|u_t(t)|^2$ along `exactSol` for $\varepsilon > 0$ and $t \ge 0$. -/
theorem hasDerivAt_energy_exactSol {ε : ℝ} (hε : 0 < ε) (u₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ energy ε (exactSol ε u₀ s)) (-(deriv (exactSol ε u₀) t) ^ 2) t := by
  have hu := hasDerivAt_exactSol hε u₀ ht
  have hcomp : HasDerivAt (fun s ↦ energy ε (exactSol ε u₀ s))
      ((reaction (exactSol ε u₀ t) / ε ^ 2) * (-reaction (exactSol ε u₀ t) / ε ^ 2)) t :=
    HasDerivAt.comp t (hasDerivAt_energy hε (exactSol ε u₀ t)) hu
  refine hcomp.congr_deriv ?_
  rw [hu.deriv]
  ring

/-- Nonpositivity $\frac{\mathrm{d}}{\mathrm{d}t} E_\varepsilon(u(t)) \le 0$ of the continuous
energy derivative along `exactSol` for $\varepsilon > 0$ and $t \ge 0$. -/
theorem deriv_energy_exactSol_nonpos {ε : ℝ} (hε : 0 < ε) (u₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    deriv (fun s ↦ energy ε (exactSol ε u₀ s)) t ≤ 0 := by
  rw [(hasDerivAt_energy_exactSol hε u₀ ht).deriv]
  exact neg_nonpos.mpr (sq_nonneg _)

/-- The scalar free energy $t \mapsto E_\varepsilon(u(t))$ is antitone on $[0, \infty)$ for every
initial datum $u_0 \in \mathbb{R}$ and $\varepsilon > 0$. -/
theorem antitoneOn_energy_exactSol {ε : ℝ} (hε : 0 < ε) (u₀ : ℝ) :
    AntitoneOn (fun t ↦ energy ε (exactSol ε u₀ t)) (Set.Ici 0) :=
  antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun _ ht ↦ (hasDerivAt_energy_exactSol hε u₀ ht).continuousAt.continuousWithinAt)
    (fun _ ht ↦
      (hasDerivAt_energy_exactSol hε u₀
        (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun _ ht ↦ deriv_energy_exactSol_nonpos hε u₀ (interior_subset ht))

/-- When $u_0 > 1$ and $\varepsilon > 0$, the exact solution stays strictly above $1$ for all
$t \ge 0$. -/
private lemma one_lt_exactSol_of_one_lt {ε u₀ : ℝ} (hε : 0 < ε) (hu₀ : 1 < u₀) {t : ℝ}
    (ht : 0 ≤ t) : 1 < exactSol ε u₀ t := by
  set e := Real.exp (-2 * t / ε ^ 2)
  have he_pos : 0 < e := Real.exp_pos _
  have hr_pos : 0 < e + u₀ ^ 2 * (1 - e) := exactSol_radicand_pos hε u₀ ht
  have hr_lt : e + u₀ ^ 2 * (1 - e) < u₀ ^ 2 := by
    have hu₀_sq : 1 < u₀ ^ 2 := by nlinarith
    nlinarith
  have hsqrt_pos : 0 < Real.sqrt (e + u₀ ^ 2 * (1 - e)) := Real.sqrt_pos.mpr hr_pos
  have hsqrt_lt : Real.sqrt (e + u₀ ^ 2 * (1 - e)) < u₀ := by
    calc
      Real.sqrt (e + u₀ ^ 2 * (1 - e)) < Real.sqrt (u₀ ^ 2) := Real.sqrt_lt_sqrt hr_pos.le hr_lt
      _ = u₀ := Real.sqrt_sq (by linarith)
  rw [exactSol_apply]
  exact (one_lt_div hsqrt_pos).mpr hsqrt_lt

/-- When $u_0 \in (0, 1)$ and $\varepsilon > 0$, the exact solution remains in $(0, 1)$ for all
$t \ge 0$. -/
private lemma exactSol_mem_Ioo_of_mem_Ioo {ε u₀ : ℝ} (hε : 0 < ε) (hu₀ : u₀ ∈ Set.Ioo 0 1) {t : ℝ}
    (ht : 0 ≤ t) : exactSol ε u₀ t ∈ Set.Ioo 0 1 := by
  set e := Real.exp (-2 * t / ε ^ 2)
  have he_pos : 0 < e := Real.exp_pos _
  have hr_pos : 0 < e + u₀ ^ 2 * (1 - e) := exactSol_radicand_pos hε u₀ ht
  have hr_gt : u₀ ^ 2 < e + u₀ ^ 2 * (1 - e) := by
    have hu₀_sq : u₀ ^ 2 < 1 := by nlinarith [hu₀.1, hu₀.2]
    nlinarith
  have hsqrt_pos : 0 < Real.sqrt (e + u₀ ^ 2 * (1 - e)) := Real.sqrt_pos.mpr hr_pos
  have hsqrt_gt : u₀ < Real.sqrt (e + u₀ ^ 2 * (1 - e)) := by
    calc
      u₀ = Real.sqrt (u₀ ^ 2) := (Real.sqrt_sq hu₀.1.le).symm
      _ < Real.sqrt (e + u₀ ^ 2 * (1 - e)) := Real.sqrt_lt_sqrt (sq_nonneg u₀) hr_gt
  rw [exactSol_apply]
  exact ⟨div_pos hu₀.1 hsqrt_pos, (div_lt_one hsqrt_pos).mpr hsqrt_gt⟩

/-- For $\varepsilon > 0$ and $u_0 > 1$, the exact solution $t \mapsto u(t)$ is strictly decreasing
on $[0, \infty)$. -/
theorem strictAntiOn_exactSol_of_one_lt {ε u₀ : ℝ} (hε : 0 < ε) (hu₀ : 1 < u₀) :
    StrictAntiOn (exactSol ε u₀) (Set.Ici 0) :=
  strictAntiOn_of_deriv_neg (convex_Ici 0)
    (fun _ ht ↦ (hasDerivAt_exactSol hε u₀ ht).continuousAt.continuousWithinAt)
    fun t ht ↦ by
      have ht0 : 0 ≤ t := interior_subset ht
      rw [(hasDerivAt_exactSol hε u₀ ht0).deriv]
      have hpos : 0 < reaction (exactSol ε u₀ t) :=
        reaction_pos_of_one_lt (one_lt_exactSol_of_one_lt hε hu₀ ht0)
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hpos) (sq_pos_of_pos hε)

/-- For $\varepsilon > 0$ and $u_0 \in (0, 1)$, the exact solution $t \mapsto u(t)$ is strictly
increasing on $[0, \infty)$. -/
theorem strictMonoOn_exactSol_of_mem_Ioo {ε u₀ : ℝ} (hε : 0 < ε) (hu₀ : u₀ ∈ Set.Ioo 0 1) :
    StrictMonoOn (exactSol ε u₀) (Set.Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun _ ht ↦ (hasDerivAt_exactSol hε u₀ ht).continuousAt.continuousWithinAt)
    fun t ht ↦ by
      have ht0 : 0 ≤ t := interior_subset ht
      rw [(hasDerivAt_exactSol hε u₀ ht0).deriv]
      have hneg : reaction (exactSol ε u₀ t) < 0 :=
        reaction_neg_of_mem_Ioo (exactSol_mem_Ioo_of_mem_Ioo hε hu₀ ht0)
      exact div_pos (neg_pos.mpr hneg) (sq_pos_of_pos hε)

private lemma tendsto_exactSol_radicand_atTop {ε : ℝ} (hε : 0 < ε) (u₀ : ℝ) :
    Filter.Tendsto
      (fun t : ℝ ↦ Real.exp (-2 * t / ε ^ 2) + u₀ ^ 2 * (1 - Real.exp (-2 * t / ε ^ 2)))
      Filter.atTop (nhds (u₀ ^ 2)) := by
  have hc : -2 / ε ^ 2 < 0 := div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hε)
  have hlin : Filter.Tendsto (fun t : ℝ ↦ -2 * t / ε ^ 2) Filter.atTop Filter.atBot := by
    have hmul := Filter.Tendsto.const_mul_atTop_of_neg hc Filter.tendsto_id
    exact hmul.congr fun t ↦ by simp only [id_eq]; ring
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-2 * t / ε ^ 2)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hsum : Filter.Tendsto
      (fun t : ℝ ↦ Real.exp (-2 * t / ε ^ 2) + u₀ ^ 2 * (1 - Real.exp (-2 * t / ε ^ 2)))
      Filter.atTop (nhds (0 + u₀ ^ 2 * ((1 : ℝ) - 0))) :=
    hexp.add (((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).const_mul (u₀ ^ 2))
  simpa only [sub_zero, mul_one, zero_add] using hsum

/-- As $t \to +\infty$, the exact solution `exactSol` converges to $\mathrm{sign}(u_0)$
for every initial value $u_0 \in \mathbb{R}$ and $\varepsilon > 0$. -/
theorem tendsto_exactSol_atTop {ε : ℝ} (hε : 0 < ε) (u₀ : ℝ) :
    Filter.Tendsto (exactSol ε u₀) Filter.atTop (nhds (Real.sign u₀)) := by
  rcases lt_trichotomy u₀ 0 with hu₀ | rfl | hu₀
  · have hsqrt : Filter.Tendsto
        (fun t : ℝ ↦
          Real.sqrt (Real.exp (-2 * t / ε ^ 2) + u₀ ^ 2 * (1 - Real.exp (-2 * t / ε ^ 2))))
        Filter.atTop (nhds (-u₀)) := by
      have hcomp := Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_exactSol_radicand_atTop hε u₀)
      rwa [Real.sqrt_sq_eq_abs, abs_of_neg hu₀] at hcomp
    have hlim : Filter.Tendsto (exactSol ε u₀) Filter.atTop (nhds (u₀ / -u₀)) :=
      tendsto_const_nhds.div hsqrt (neg_ne_zero.mpr hu₀.ne)
    have hval : u₀ / -u₀ = Real.sign u₀ := by
      rw [Real.sign_of_neg hu₀, div_neg, div_self hu₀.ne]
    exact hval ▸ hlim
  · simp only [exactSol_def, zero_div, Real.sign_zero]
    exact tendsto_const_nhds
  · have hsqrt : Filter.Tendsto
        (fun t : ℝ ↦
          Real.sqrt (Real.exp (-2 * t / ε ^ 2) + u₀ ^ 2 * (1 - Real.exp (-2 * t / ε ^ 2))))
        Filter.atTop (nhds u₀) := by
      have hcomp := Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_exactSol_radicand_atTop hε u₀)
      rwa [Real.sqrt_sq hu₀.le] at hcomp
    have hlim : Filter.Tendsto (exactSol ε u₀) Filter.atTop (nhds (u₀ / u₀)) :=
      tendsto_const_nhds.div hsqrt hu₀.ne'
    have hval : u₀ / u₀ = Real.sign u₀ := by
      rw [Real.sign_of_pos hu₀, div_self hu₀.ne']
    exact hval ▸ hlim

private lemma exists_exp_decay_exactSol_pos {ε u₀ : ℝ} (hε : 0 < ε) (hu₀ : 0 < u₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
      |exactSol ε u₀ t - Real.sign u₀| ≤ C * Real.exp (-2 * t / ε ^ 2) := by
  set m := min 1 u₀
  have hm_pos : 0 < m := lt_min zero_lt_one hu₀
  have hden_pos : 0 < m * (u₀ + m) := mul_pos hm_pos (add_pos hu₀ hm_pos)
  refine ⟨|u₀ ^ 2 - 1| / (m * (u₀ + m)), div_nonneg (abs_nonneg _) hden_pos.le, fun t ht ↦ ?_⟩
  set e := Real.exp (-2 * t / ε ^ 2)
  set r := e + u₀ ^ 2 * (1 - e)
  have he_pos : 0 < e := Real.exp_pos _
  have he_le : e ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_pos_of_pos hε).le)
  have hm_le_one : m ≤ 1 := min_le_left 1 u₀
  have hm_le_u₀ : m ≤ u₀ := min_le_right 1 u₀
  have hm_sq_le_one : m ^ 2 ≤ 1 := by nlinarith
  have hm_sq_le_u₀ : m ^ 2 ≤ u₀ ^ 2 := by nlinarith
  have hm_sq_le_r : m ^ 2 ≤ r := by
    dsimp only [r]
    nlinarith [mul_le_mul_of_nonneg_right hm_sq_le_one he_pos.le,
      mul_le_mul_of_nonneg_right hm_sq_le_u₀ (sub_nonneg.mpr he_le)]
  have hr_pos : 0 < r := lt_of_lt_of_le (sq_pos_of_pos hm_pos) hm_sq_le_r
  have hm_le_sqrt : m ≤ Real.sqrt r := by
    calc m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm_pos.le).symm
      _ ≤ Real.sqrt r := Real.sqrt_le_sqrt hm_sq_le_r
  have hsqrt_pos : 0 < Real.sqrt r := lt_of_lt_of_le hm_pos hm_le_sqrt
  have hden_le : m * (u₀ + m) ≤ Real.sqrt r * (u₀ + Real.sqrt r) :=
    mul_le_mul hm_le_sqrt (by linarith) (by linarith) hsqrt_pos.le
  have hdiff : exactSol ε u₀ t - Real.sign u₀ =
      (u₀ ^ 2 - 1) * e / (Real.sqrt r * (u₀ + Real.sqrt r)) := by
    rw [exactSol_apply, Real.sign_of_pos hu₀]
    change u₀ / Real.sqrt r - 1 = (u₀ ^ 2 - 1) * e / (Real.sqrt r * (u₀ + Real.sqrt r))
    have hne1 : Real.sqrt r ≠ 0 := hsqrt_pos.ne'
    have hne2 : u₀ + Real.sqrt r ≠ 0 := (add_pos hu₀ hsqrt_pos).ne'
    field_simp
    have hsq : Real.sqrt r ^ 2 = e + u₀ ^ 2 * (1 - e) := Real.sq_sqrt hr_pos.le
    nlinarith
  rw [hdiff, abs_div, abs_mul, abs_of_pos he_pos,
    abs_of_pos (mul_pos hsqrt_pos (add_pos hu₀ hsqrt_pos)), div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) he_pos.le) hden_pos hden_le

/-- Quantitative exponential convergence of `exactSol` as $t \to +\infty$: for every
$\varepsilon > 0$ and $u_0 \in \mathbb{R}$, there exists $C \ge 0$ such that
$|u(t) - \mathrm{sign}(u_0)| \le C e^{-2 t / \varepsilon^2}$ for all $t \ge 0$. -/
theorem exists_exp_decay_exactSol {ε : ℝ} (hε : 0 < ε) (u₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
      |exactSol ε u₀ t - Real.sign u₀| ≤ C * Real.exp (-2 * t / ε ^ 2) := by
  rcases lt_trichotomy u₀ 0 with hu₀ | rfl | hu₀
  · obtain ⟨C, hC0, hC⟩ := exists_exp_decay_exactSol_pos hε (neg_pos.mpr hu₀)
    refine ⟨C, hC0, fun t ht ↦ ?_⟩
    have hneg : exactSol ε u₀ t - Real.sign u₀ = -(exactSol ε (-u₀) t - Real.sign (-u₀)) := by
      rw [exactSol_neg, Real.sign_neg]
      ring
    rw [hneg, abs_neg]
    exact hC t ht
  · refine ⟨0, le_rfl, fun t _ ↦ ?_⟩
    simp only [exactSol_apply, zero_div, Real.sign_zero, sub_self, abs_zero, zero_mul, le_rfl]
  · exact exists_exp_decay_exactSol_pos hε hu₀

/-! ### 3. Discrete asymptotic stability predicates and monotone trajectory helpers -/

/-- A discrete sequence $(u_n)_{n \in \mathbb{N}}$ converges to the correct steady state of the
Allen--Cahn ODE starting from $u_0$ if $\lim_{n \to \infty} u_n = \mathrm{sign}(u_0)$. -/
def ConvergesToSteadyState (u₀ : ℝ) (u : ℕ → ℝ) : Prop :=
  Filter.Tendsto u Filter.atTop (nhds (Real.sign u₀))

/-- Definitional expansion of `ConvergesToSteadyState`. -/
theorem convergesToSteadyState_def (u₀ : ℝ) (u : ℕ → ℝ) :
    ConvergesToSteadyState u₀ u ↔ Filter.Tendsto u Filter.atTop (nhds (Real.sign u₀)) := by rfl

@[simp, grind =]
theorem convergesToSteadyState_iff {u₀ : ℝ} {u : ℕ → ℝ} :
    ConvergesToSteadyState u₀ u ↔ Filter.Tendsto u Filter.atTop (nhds (Real.sign u₀)) := by rfl

/-- Odd-symmetry transfer for `ConvergesToSteadyState`. -/
theorem ConvergesToSteadyState.neg {u₀ : ℝ} {u : ℕ → ℝ} (h : ConvergesToSteadyState u₀ u) :
    ConvergesToSteadyState (-u₀) (fun n ↦ -u n) := by
  rw [convergesToSteadyState_iff, Real.sign_neg]
  exact Filter.Tendsto.neg h

/-- A sequence equal to $\mathrm{sign}(u_0)$ for all $n \ge 1$ converges to the correct steady
state. -/
theorem convergesToSteadyState_of_forall_pos {u₀ : ℝ} {u : ℕ → ℝ}
    (h : ∀ n : ℕ, 1 ≤ n → u n = Real.sign u₀) : ConvergesToSteadyState u₀ u := by
  rw [convergesToSteadyState_iff]
  exact tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ (h n hn).symm⟩)

/-- A discrete sequence $(u_n)_{n \in \mathbb{N}}$ converges to an incorrect equilibrium state if it
converges to some $L \in \{0, 1, -1\}$ with $L \ne \mathrm{sign}(u_0)$. -/
def ConvergesToWrongSteadyState (u₀ : ℝ) (u : ℕ → ℝ) : Prop :=
  ∃ L ∈ ({0, 1, -1} : Set ℝ), L ≠ Real.sign u₀ ∧ Filter.Tendsto u Filter.atTop (nhds L)

/-- Definitional expansion of `ConvergesToWrongSteadyState`. -/
theorem convergesToWrongSteadyState_def (u₀ : ℝ) (u : ℕ → ℝ) :
    ConvergesToWrongSteadyState u₀ u ↔
      ∃ L ∈ ({0, 1, -1} : Set ℝ), L ≠ Real.sign u₀ ∧ Filter.Tendsto u Filter.atTop (nhds L) :=
  by rfl

@[simp, grind =]
theorem convergesToWrongSteadyState_iff {u₀ : ℝ} {u : ℕ → ℝ} :
    ConvergesToWrongSteadyState u₀ u ↔
      ∃ L ∈ ({0, 1, -1} : Set ℝ), L ≠ Real.sign u₀ ∧ Filter.Tendsto u Filter.atTop (nhds L) :=
  by rfl

/-- Convergence to a wrong equilibrium state precludes convergence to the correct steady state. -/
theorem ConvergesToWrongSteadyState.not_convergesToSteadyState {u₀ : ℝ} {u : ℕ → ℝ}
    (h : ConvergesToWrongSteadyState u₀ u) : ¬ ConvergesToSteadyState u₀ u := by
  rintro hc
  rcases h with ⟨L, _, hne, hL⟩
  exact hne (tendsto_nhds_unique hL hc)

/-- If $u_0 > 0$ and $u_n = -1$ for all $n \ge 1$, then $(u_n)$ converges to the wrong steady
state. -/
theorem convergesToWrongSteadyState_of_forall_pos_eq_neg_one {u₀ : ℝ} {u : ℕ → ℝ} (hu₀ : 0 < u₀)
    (h : ∀ n : ℕ, 1 ≤ n → u n = -1) : ConvergesToWrongSteadyState u₀ u := by
  refine ⟨-1, by simp, ?_, ?_⟩
  · rw [Real.sign_of_pos hu₀]
    norm_num
  · exact tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ (h n hn).symm⟩)

/-- If $u_0 < 0$ and $u_n = 1$ for all $n \ge 1$, then $(u_n)$ converges to the wrong steady
state. -/
theorem convergesToWrongSteadyState_of_forall_pos_eq_one {u₀ : ℝ} {u : ℕ → ℝ} (hu₀ : u₀ < 0)
    (h : ∀ n : ℕ, 1 ≤ n → u n = 1) : ConvergesToWrongSteadyState u₀ u := by
  refine ⟨1, by simp, ?_, ?_⟩
  · rw [Real.sign_of_neg hu₀]
    norm_num
  · exact tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ (h n hn).symm⟩)

/-- A discrete trajectory $(u_n)_{n \in \mathbb{N}}$ is monotone (non-oscillatory) if it is either
monotonically nondecreasing or monotonically nonincreasing. -/
def IsMonotoneSeq (u : ℕ → ℝ) : Prop :=
  Monotone u ∨ Antitone u

/-- Definitional expansion of `IsMonotoneSeq`. -/
theorem isMonotoneSeq_def (u : ℕ → ℝ) : IsMonotoneSeq u ↔ Monotone u ∨ Antitone u := by rfl

@[simp, grind =]
theorem isMonotoneSeq_iff {u : ℕ → ℝ} : IsMonotoneSeq u ↔ Monotone u ∨ Antitone u := by rfl

/-- Negation preserves `IsMonotoneSeq` by swapping nondecreasing and nonincreasing
trajectories. -/
theorem IsMonotoneSeq.neg {u : ℕ → ℝ} (h : IsMonotoneSeq u) : IsMonotoneSeq (fun n ↦ -u n) := by
  rcases h with hm | ha
  · exact Or.inr hm.neg
  · exact Or.inl ha.neg

/-- Strict peak refutation: if $i < j < k$ with $u_i < u_j$ and $u_k < u_j$, then $(u_n)$ is not
monotone. -/
theorem not_isMonotoneSeq_of_lt_gt {u : ℕ → ℝ} {i j k : ℕ} (hij : i < j) (hjk : j < k)
    (h1 : u i < u j) (h2 : u k < u j) : ¬ IsMonotoneSeq u := by
  rintro (hm | ha)
  · exact not_le_of_gt h2 (hm hjk.le)
  · exact not_le_of_gt h1 (ha hij.le)

/-- Strict trough refutation: if $i < j < k$ with $u_j < u_i$ and $u_j < u_k$, then $(u_n)$ is not
monotone. -/
theorem not_isMonotoneSeq_of_gt_lt {u : ℕ → ℝ} {i j k : ℕ} (hij : i < j) (hjk : j < k)
    (h1 : u j < u i) (h2 : u j < u k) : ¬ IsMonotoneSeq u := by
  rintro (hm | ha)
  · exact not_le_of_gt h1 (hm hij.le)
  · exact not_le_of_gt h2 (ha hjk.le)

/-- A discrete trajectory $(u_n)_{n \in \mathbb{N}}$ converges monotonically to the correct steady
state starting from $u_0$ if it is monotone and converges to $\mathrm{sign}(u_0)$. -/
def ConvergesMonotonicallyToSteadyState (u₀ : ℝ) (u : ℕ → ℝ) : Prop :=
  IsMonotoneSeq u ∧ ConvergesToSteadyState u₀ u

/-- Definitional expansion of `ConvergesMonotonicallyToSteadyState`. -/
theorem convergesMonotonicallyToSteadyState_def (u₀ : ℝ) (u : ℕ → ℝ) :
    ConvergesMonotonicallyToSteadyState u₀ u ↔
      IsMonotoneSeq u ∧ ConvergesToSteadyState u₀ u := by rfl

@[simp, grind =]
theorem convergesMonotonicallyToSteadyState_iff {u₀ : ℝ} {u : ℕ → ℝ} :
    ConvergesMonotonicallyToSteadyState u₀ u ↔
      IsMonotoneSeq u ∧ ConvergesToSteadyState u₀ u := by rfl

/-- Odd-symmetry transfer for `ConvergesMonotonicallyToSteadyState`. -/
theorem ConvergesMonotonicallyToSteadyState.neg {u₀ : ℝ} {u : ℕ → ℝ}
    (h : ConvergesMonotonicallyToSteadyState u₀ u) :
    ConvergesMonotonicallyToSteadyState (-u₀) (fun n ↦ -u n) :=
  ⟨h.1.neg, h.2.neg⟩

private lemma not_convergesMonotonicallyToSteadyState_of_overshoot_pos {u₀ : ℝ} {u : ℕ → ℝ}
    (hu₀ : 1 < u₀) (hu0 : u 0 = u₀) (hu1 : u 1 < 1) :
    ¬ ConvergesMonotonicallyToSteadyState u₀ u := by
  rintro ⟨hmono, hlim⟩
  have h10 : u 1 < u 0 := hu1.trans (hu0 ▸ hu₀)
  rcases hmono with hm | ha
  · exact not_le_of_gt h10 (hm (Nat.zero_le 1))
  · rw [convergesToSteadyState_iff, Real.sign_of_pos (zero_lt_one.trans hu₀)] at hlim
    have hev : ∀ᶠ n in Filter.atTop, u n ≤ u 1 :=
      Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ha hn⟩
    exact not_le_of_gt hu1 (le_of_tendsto hlim hev)

/-- Overshoot refutation for $|u_0| > 1$: if the first step overshoots the target equilibrium
($\mathrm{sign}(u_0) u_1 < 1$), then $(u_n)$ cannot converge monotonically to
$\mathrm{sign}(u_0)$. -/
theorem not_convergesMonotonicallyToSteadyState_of_overshoot {u₀ : ℝ} {u : ℕ → ℝ}
    (hu₀ : 1 < |u₀|) (hu0 : u 0 = u₀) (hu1 : Real.sign u₀ * u 1 < 1) :
    ¬ ConvergesMonotonicallyToSteadyState u₀ u := by
  rcases lt_or_gt_of_ne (show u₀ ≠ 0 by rintro rfl; norm_num at hu₀) with hneg | hpos
  · rw [abs_of_neg hneg] at hu₀
    rw [Real.sign_of_neg hneg] at hu1
    intro h
    exact not_convergesMonotonicallyToSteadyState_of_overshoot_pos hu₀
      (show -u 0 = -u₀ by rw [hu0]) (by linarith) h.neg
  · rw [abs_of_pos hpos] at hu₀
    rw [Real.sign_of_pos hpos, one_mul] at hu1
    exact not_convergesMonotonicallyToSteadyState_of_overshoot_pos hu₀ hu0 hu1

/-- Discrete original-energy stability: $E_\varepsilon(u_{n+1}) \le E_\varepsilon(u_n)$ for all
$n \in \mathbb{N}$. -/
def IsEnergyStable (ε : ℝ) (u : ℕ → ℝ) : Prop :=
  Antitone (fun n ↦ energy ε (u n))

/-- Definitional expansion of `IsEnergyStable`. -/
theorem isEnergyStable_def (ε : ℝ) (u : ℕ → ℝ) :
    IsEnergyStable ε u ↔ Antitone (fun n ↦ energy ε (u n)) := by rfl

@[simp, grind =]
theorem isEnergyStable_iff {ε : ℝ} {u : ℕ → ℝ} :
    IsEnergyStable ε u ↔ Antitone (fun n ↦ energy ε (u n)) := by rfl

/-- One-step characterization of `IsEnergyStable`. -/
theorem isEnergyStable_iff_forall_le {ε : ℝ} {u : ℕ → ℝ} :
    IsEnergyStable ε u ↔ ∀ n : ℕ, energy ε (u (n + 1)) ≤ energy ε (u n) := by
  rw [isEnergyStable_iff]
  exact ⟨fun h n ↦ h (Nat.le_succ n),
    fun h ↦ antitone_nat_of_succ_le (f := fun n ↦ energy ε (u n)) h⟩

/-- Evenness of the scalar free energy implies that `IsEnergyStable` is preserved under
sign reversal. -/
theorem IsEnergyStable.neg {ε : ℝ} {u : ℕ → ℝ} (h : IsEnergyStable ε u) :
    IsEnergyStable ε (fun n ↦ -u n) := by
  simpa only [isEnergyStable_iff, energy_neg] using h

private lemma eq_zero_of_tendsto_step {u : ℕ → ℝ} {L : ℝ} {G : ℝ → ℝ → ℝ}
    (hlim : Filter.Tendsto u Filter.atTop (nhds L))
    (hcont : Continuous (fun p : ℝ × ℝ ↦ G p.1 p.2))
    (hstep : ∀ n : ℕ, G (u n) (u (n + 1)) = 0) : G L L = 0 := by
  have hlim_succ : Filter.Tendsto (fun n ↦ u (n + 1)) Filter.atTop (nhds L) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hlim
  have hG_lim : Filter.Tendsto (fun n ↦ G (u n) (u (n + 1))) Filter.atTop (nhds (G L L)) :=
    hcont.continuousAt.tendsto.comp (hlim.prodMk_nhds hlim_succ)
  exact tendsto_nhds_unique hG_lim (by simp only [hstep, tendsto_const_nhds])

/-- Monotone convergence helper from above $1$: if $u_0 > 1$, $u_0 = u(0)$, $u_n \ge 1$, and
$u_{n+1} \le u_n$ for a continuous implicit/explicit step relation $G(u_n, u_{n+1}) = 0$ whose only
fixed point on $[1, u_0]$ is $1$, then $(u_n)$ converges monotonically to
$1 = \mathrm{sign}(u_0)$. -/
theorem convergesMonotonicallyToSteadyState_of_antitone_ge_one {u₀ : ℝ} {u : ℕ → ℝ}
    {G : ℝ → ℝ → ℝ} (hu₀ : 1 < u₀) (hu0 : u 0 = u₀) (hge : ∀ n : ℕ, 1 ≤ u n)
    (hanti : ∀ n : ℕ, u (n + 1) ≤ u n)
    (hcont : Continuous (fun p : ℝ × ℝ ↦ G p.1 p.2))
    (hstep : ∀ n : ℕ, G (u n) (u (n + 1)) = 0)
    (hfix : ∀ L : ℝ, L ∈ Set.Icc 1 u₀ → G L L = 0 → L = 1) :
    ConvergesMonotonicallyToSteadyState u₀ u := by
  have hanti_seq : Antitone u := antitone_nat_of_succ_le hanti
  have hbdd : BddBelow (Set.range u) := ⟨1, by rintro _ ⟨n, rfl⟩; exact hge n⟩
  set L := ⨅ n, u n
  have hlim : Filter.Tendsto u Filter.atTop (nhds L) := tendsto_atTop_ciInf hanti_seq hbdd
  have hL_ge : 1 ≤ L := ge_of_tendsto' hlim hge
  have hL_le : L ≤ u₀ := le_of_tendsto' hlim (fun n ↦ hu0 ▸ hanti_seq (Nat.zero_le n))
  have hL_eq : L = 1 := hfix L ⟨hL_ge, hL_le⟩ (eq_zero_of_tendsto_step hlim hcont hstep)
  refine ⟨Or.inr hanti_seq, ?_⟩
  rw [convergesToSteadyState_iff, Real.sign_of_pos (zero_lt_one.trans hu₀), ← hL_eq]
  exact hlim

/-- Monotone convergence helper on $(0, 1)$: if $u_0 \in (0, 1)$, $u(0) = u_0$, $u_n \le 1$, and
$u_n \le u_{n+1}$ for a continuous step relation $G(u_n, u_{n+1}) = 0$ whose only fixed point on
$[u_0, 1]$ is $1$, then $(u_n)$ converges monotonically to $1 = \mathrm{sign}(u_0)$. -/
theorem convergesMonotonicallyToSteadyState_of_monotone_le_one {u₀ : ℝ} {u : ℕ → ℝ}
    {G : ℝ → ℝ → ℝ} (hu₀ : u₀ ∈ Set.Ioo 0 1) (hu0 : u 0 = u₀) (hle : ∀ n : ℕ, u n ≤ 1)
    (hmono : ∀ n : ℕ, u n ≤ u (n + 1))
    (hcont : Continuous (fun p : ℝ × ℝ ↦ G p.1 p.2))
    (hstep : ∀ n : ℕ, G (u n) (u (n + 1)) = 0)
    (hfix : ∀ L : ℝ, L ∈ Set.Icc u₀ 1 → G L L = 0 → L = 1) :
    ConvergesMonotonicallyToSteadyState u₀ u := by
  have hmono_seq : Monotone u := monotone_nat_of_le_succ hmono
  have hbdd : BddAbove (Set.range u) := ⟨1, by rintro _ ⟨n, rfl⟩; exact hle n⟩
  set L := ⨆ n, u n
  have hlim : Filter.Tendsto u Filter.atTop (nhds L) := tendsto_atTop_ciSup hmono_seq hbdd
  have hL_ge : u₀ ≤ L := ge_of_tendsto' hlim (fun n ↦ hu0 ▸ hmono_seq (Nat.zero_le n))
  have hL_le : L ≤ 1 := le_of_tendsto' hlim hle
  have hL_eq : L = 1 := hfix L ⟨hL_ge, hL_le⟩ (eq_zero_of_tendsto_step hlim hcont hstep)
  refine ⟨Or.inl hmono_seq, ?_⟩
  rw [convergesToSteadyState_iff, Real.sign_of_pos hu₀.1, ← hL_eq]
  exact hlim

/-- Real infimum helper for critical step thresholds: if $g(u_0) > 0$ for all $u_0 \in \mathbb{R}$
and $\lim_{u_0 \to +\infty} g(u_0) = 0$, then $\{g(u_0) : u_0 \in \mathbb{R}\}$ is bounded below and
satisfies $\inf_{u_0 \in \mathbb{R}} g(u_0) = 0$. -/
theorem sInf_range_eq_zero_of_pos_of_tendsto {g : ℝ → ℝ} (hpos : ∀ u₀ : ℝ, 0 < g u₀)
    (htend : Filter.Tendsto g Filter.atTop (nhds 0)) :
    BddBelow (Set.range g) ∧ sInf (Set.range g) = 0 := by
  have hbdd : BddBelow (Set.range g) := ⟨0, by rintro _ ⟨u₀, rfl⟩; exact (hpos u₀).le⟩
  refine ⟨hbdd, le_antisymm ?_ ?_⟩
  · refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    rw [zero_add]
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hδ))
    exact (csInf_le hbdd ⟨N, rfl⟩).trans_lt (hN N le_rfl)
  · exact le_csInf (Set.range_nonempty g) (by rintro _ ⟨u₀, rfl⟩; exact (hpos u₀).le)

/-- Non-equilibrium initial value decomposition into positive $(1, \infty)$ or $(0, 1)$ cases for
either $u_0$ or $-u_0$. -/
theorem trichotomy_of_notMem_equilibria {u₀ : ℝ} (h : u₀ ∉ ({0, 1, -1} : Set ℝ)) :
    (1 < u₀ ∨ u₀ ∈ Set.Ioo 0 1) ∨ (1 < -u₀ ∨ -u₀ ∈ Set.Ioo 0 1) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
  rcases h with ⟨hne0, hne1, hnem1⟩
  rcases lt_trichotomy u₀ 0 with hneg | rfl | hpos
  · right
    rcases lt_trichotomy (-u₀) 1 with hlt1 | heq1 | hgt1
    · exact Or.inr ⟨neg_pos.mpr hneg, hlt1⟩
    · exact absurd (neg_eq_iff_eq_neg.mp heq1) hnem1
    · exact Or.inl hgt1
  · exact absurd rfl hne0
  · left
    rcases lt_trichotomy u₀ 1 with hlt1 | rfl | hgt1
    · exact Or.inr ⟨hpos, hlt1⟩
    · exact absurd rfl hne1
    · exact Or.inl hgt1

end Papers.arxiv_2411_06943
