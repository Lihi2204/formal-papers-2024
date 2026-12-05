module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sadek Belamfedel Alaoui, Adnane Saoud, "How
   to discretize continuous state-action spaces in Q-learning: A symbolic control approach",
   arXiv:2406.01548 (v1), https://arxiv.org/abs/2406.01548. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01548.CaseStudies

import PaperLib.Probability.StochasticApproximation.StepSize
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Van der Pol Oscillator Case Study and Complete End-to-End Pipeline Witness

Formalization of the Van der Pol oscillator benchmark (Section VIII-B) and complete end-to-end
pipeline instantiation from `main.tex` (`arXiv:2406.01548v1`) under
standard Lean axioms:

1. **Van der Pol oscillator (Section VIII-B)**:
   - Continuous state box `vanDerPolState` ($[-2, 2] \times [-3, 3]$), action box `vanDerPolAction`
     ($[-1, 1]$), Euler-discretized dynamics `vanDerPolDyn` ($\tau = 0.01$, $\zeta = 2$),
     box-clamped dynamics `vanDerPolClampedDyn`, and quadratic regulation reward `vanDerPolReward`.
   - Dynamics and reward Lipschitz bounds `vanDerPol_isDynamicsLipschitz`,
     `vanDerPolClamped_isDynamicsLipschitz`, state invariance `vanDerPolClampedDyn_mem_state`, and
     `vanDerPolReward_isRewardLipschitz`.
   - Boundary reachable-ball analysis `vanDerPol_boundary_symEnabled_empty` and uniform box
     partition witness `vanDerPol_caseStudy_witness` ($N_S = (40, 60)$, $N_A = 20$, $\eta = 1/20$,
     $\mu = 1/20$, $\gamma = 9/10$).
2. **Complete end-to-end pipeline witness (`full_pipeline_endToEnd_witness`)**:
   - Simultaneous instantiation of alternating simulation (`prop1_altSimulation`), symbolic optimal
     values and greedy policies (`thm2_symOptimalValues`, `cor2_symGreedyPolicies`), asynchronous
     symbolic Q-learning (`alg3_symQLearning_det_tendsto`), finite- and infinite-horizon Q-value
     sandwiches (`thm3_qValue_sandwich_of_lipschitz`, `thm3_optQValue_sandwich`), discretization
     error and precision bounds (`repaired_thm5_qGap_bound`, `repaired_thm5_optQGap_bound`,
     `repaired_cor3_precision`), Stein Lyapunov stability and uniform precision
     (`isSchurStable_lipTransitionMatrix_of_stein`, `repaired_thm6_stein_uniform_precision`), and
     closed-loop controller refinement (`refinedController_closedLoop_bridge`,
     `refinedMinController_worstCase_guarantee`, `refinedController_suboptimality_bound`).

## Main declarations

* Van der Pol: `vanDerPolLo`, `vanDerPolHi`, `vanDerPolState`, `vanDerPolAction`, `vanDerPolDyn`,
  `vanDerPolClampedDyn`, `vanDerPolReward`, `vanDerPol_isDynamicsLipschitz`,
  `vanDerPolClamped_isDynamicsLipschitz`, `vanDerPolClampedDyn_mem_state`,
  `vanDerPolReward_isRewardLipschitz`, `vanDerPol_boundary_symEnabled_empty`,
  `vanDerPol_caseStudy_witness`.
* Joint end-to-end witness: `full_pipeline_endToEnd_witness`.

## Source correspondence

* Section VIII-B: `vanDerPolLo`, `vanDerPolHi`, `vanDerPolState`,
  `vanDerPolAction`, `vanDerPolDyn`, `vanDerPolClampedDyn`, `vanDerPolReward`,
  `vanDerPol_isDynamicsLipschitz`, `vanDerPolClamped_isDynamicsLipschitz`,
  `vanDerPolReward_isRewardLipschitz`, `vanDerPol_caseStudy_witness`.
* Sections IV–VII joint pipeline instantiation: `full_pipeline_endToEnd_witness`.

## Formalization Notes

None beyond those documented in the imported modules.
-/

@[expose] public section
noncomputable section

open Filter Finset PaperLib
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2406_01548

/-! ### Section VIII-B: Van der Pol Oscillator Case Study -/

section VanDerPolCaseStudy

/-- Lower state-space bounds $(-2, -3)$ for the Van der Pol oscillator. -/
def vanDerPolLo : Fin 2 → ℝ := fun i ↦ if i = 0 then -2 else -3

/-- Definitional unfolding of `vanDerPolLo`. -/
theorem vanDerPolLo_def : vanDerPolLo = fun i : Fin 2 ↦ if i = 0 then (-2 : ℝ) else -3 := rfl

/-- Coordinatewise evaluation of `vanDerPolLo`. -/
@[simp, grind =]
theorem vanDerPolLo_apply (i : Fin 2) :
    vanDerPolLo i = if i = 0 then (-2 : ℝ) else -3 := rfl

/-- Upper state-space bounds $(2, 3)$ for the Van der Pol oscillator. -/
def vanDerPolHi : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 3

/-- Definitional unfolding of `vanDerPolHi`. -/
theorem vanDerPolHi_def : vanDerPolHi = fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 3 := rfl

/-- Coordinatewise evaluation of `vanDerPolHi`. -/
@[simp, grind =]
theorem vanDerPolHi_apply (i : Fin 2) :
    vanDerPolHi i = if i = 0 then (2 : ℝ) else 3 := rfl

private lemma vanDerPolLo_le_hi : ∀ i : Fin 2, vanDerPolLo i ≤ vanDerPolHi i := by
  intro i
  fin_cases i <;> norm_num

/-- Continuous state box $\mathcal{S} = [-2, 2] \times [-3, 3]$ for the Van der Pol oscillator. -/
def vanDerPolState : Set (Fin 2 → ℝ) :=
  Set.univ.pi fun i ↦ Set.Icc (vanDerPolLo i) (vanDerPolHi i)

/-- Definitional unfolding of `vanDerPolState`. -/
theorem vanDerPolState_def :
    vanDerPolState = Set.univ.pi fun i ↦ Set.Icc (vanDerPolLo i) (vanDerPolHi i) := rfl

/-- Membership characterization for `vanDerPolState`. -/
@[simp, grind =]
theorem mem_vanDerPolState_iff (ξ : Fin 2 → ℝ) :
    ξ ∈ vanDerPolState ↔ ∀ i, vanDerPolLo i ≤ ξ i ∧ ξ i ≤ vanDerPolHi i :=
  Set.mem_univ_pi

/-- Continuous control-input box $\mathcal{A} = [-1, 1]$ for the Van der Pol oscillator. -/
def vanDerPolAction : Set (Fin 1 → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Icc (-1 : ℝ) 1

/-- Definitional unfolding of `vanDerPolAction`. -/
theorem vanDerPolAction_def :
    vanDerPolAction = Set.univ.pi fun _ ↦ Set.Icc (-1 : ℝ) 1 := rfl

/-- Membership characterization for `vanDerPolAction`. -/
@[simp, grind =]
theorem mem_vanDerPolAction_iff (u : Fin 1 → ℝ) :
    u ∈ vanDerPolAction ↔ ∀ i, (-1 : ℝ) ≤ u i ∧ u i ≤ 1 :=
  Set.mem_univ_pi

/-- Discrete-time Euler-discretized Van der Pol oscillator dynamics ($\tau = 0.01$, $\zeta = 2$):
$f(\xi, u) = (\xi_0 + 0.01 \xi_1,\, \xi_1 + 0.01 (2 (1 - \xi_0^2) \xi_1 - \xi_0 + u_0))$. -/
def vanDerPolDyn (ξ : Fin 2 → ℝ) (u : Fin 1 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then ξ 0 + (1 / 100) * ξ 1
    else ξ 1 + (1 / 100) * (2 * (1 - ξ 0 ^ 2) * ξ 1 - ξ 0 + u 0)

/-- Definitional unfolding of `vanDerPolDyn`. -/
theorem vanDerPolDyn_def (ξ : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    vanDerPolDyn ξ u = fun i ↦ if i = 0 then ξ 0 + (1 / 100) * ξ 1
      else ξ 1 + (1 / 100) * (2 * (1 - ξ 0 ^ 2) * ξ 1 - ξ 0 + u 0) := rfl

/-- Coordinatewise evaluation of `vanDerPolDyn`. -/
@[simp, grind =]
theorem vanDerPolDyn_apply (ξ : Fin 2 → ℝ) (u : Fin 1 → ℝ) (i : Fin 2) :
    vanDerPolDyn ξ u i = if i = 0 then ξ 0 + (1 / 100) * ξ 1
      else ξ 1 + (1 / 100) * (2 * (1 - ξ 0 ^ 2) * ξ 1 - ξ 0 + u 0) := rfl

/-- Box-clamped discrete-time Van der Pol dynamics projecting `vanDerPolDyn ξ u` onto
`vanDerPolState`. -/
def vanDerPolClampedDyn (ξ : Fin 2 → ℝ) (u : Fin 1 → ℝ) : Fin 2 → ℝ :=
  clampBox vanDerPolLo vanDerPolHi (vanDerPolDyn ξ u)

/-- Definitional unfolding of `vanDerPolClampedDyn`. -/
theorem vanDerPolClampedDyn_def (ξ : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    vanDerPolClampedDyn ξ u = clampBox vanDerPolLo vanDerPolHi (vanDerPolDyn ξ u) := rfl

/-- Coordinatewise evaluation of `vanDerPolClampedDyn`. -/
@[simp, grind =]
theorem vanDerPolClampedDyn_apply (ξ : Fin 2 → ℝ) (u : Fin 1 → ℝ) (i : Fin 2) :
    vanDerPolClampedDyn ξ u i = clampBox vanDerPolLo vanDerPolHi (vanDerPolDyn ξ u) i := rfl

/-- Quadratic origin-regulation stage reward $g(\xi, u) = -(\xi_0^2 + \xi_1^2)$ for the Van der
Pol oscillator. -/
def vanDerPolReward (ξ : Fin 2 → ℝ) (_ : Fin 1 → ℝ) : ℝ :=
  -(ξ 0 ^ 2 + ξ 1 ^ 2)

/-- Definitional unfolding of `vanDerPolReward`. -/
theorem vanDerPolReward_def (ξ : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    vanDerPolReward ξ u = -(ξ 0 ^ 2 + ξ 1 ^ 2) := rfl

/-- Evaluation formula for `vanDerPolReward`. -/
@[simp, grind =]
theorem vanDerPolReward_apply (ξ : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    vanDerPolReward ξ u = -(ξ 0 ^ 2 + ξ 1 ^ 2) := rfl

private lemma vanDerPolDyn_box_lipschitz {Bx Bv Lfξ : ℝ} (hBx : 0 ≤ Bx) (hBv : 0 ≤ Bv)
    (hL : 1 + (1 / 50) * max 1 (Bx ^ 2 - 1) + ((1 / 50) * Bv * (2 * Bx) + 1 / 100) ≤ Lfξ)
    {ξ ξ' : Fin 2 → ℝ} (hξ0 : |ξ 0| ≤ Bx) (hξ'0 : |ξ' 0| ≤ Bx) (hξ'1 : |ξ' 1| ≤ Bv)
    (u u' : Fin 1 → ℝ) :
    ‖vanDerPolDyn ξ u - vanDerPolDyn ξ' u'‖ ≤ Lfξ * ‖ξ - ξ'‖ + (1 / 100) * ‖u - u'‖ := by
  have hd0 : |ξ 0 - ξ' 0| ≤ ‖ξ - ξ'‖ := by simpa using norm_le_pi_norm (ξ - ξ') 0
  have hd1 : |ξ 1 - ξ' 1| ≤ ‖ξ - ξ'‖ := by simpa using norm_le_pi_norm (ξ - ξ') 1
  have hdu : |u 0 - u' 0| ≤ ‖u - u'‖ := by simpa using norm_le_pi_norm (u - u') 0
  have hL_nonneg : 0 ≤ Lfξ := by
    have h1 : 0 ≤ max (1 : ℝ) (Bx ^ 2 - 1) := le_trans zero_le_one (le_max_left _ _)
    have h2 : 0 ≤ (1 / 50) * Bv * (2 * Bx) + 1 / 100 := by positivity
    linarith
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  fin_cases i
  · change |(ξ 0 + 1 / 100 * ξ 1) - (ξ' 0 + 1 / 100 * ξ' 1)| ≤
      Lfξ * ‖ξ - ξ'‖ + 1 / 100 * ‖u - u'‖
    have habs : |(ξ 0 - ξ' 0) + 1 / 100 * (ξ 1 - ξ' 1)| ≤
        |ξ 0 - ξ' 0| + 1 / 100 * |ξ 1 - ξ' 1| := by
      simpa [abs_mul] using abs_add_le (ξ 0 - ξ' 0) (1 / 100 * (ξ 1 - ξ' 1))
    rw [show (ξ 0 + 1 / 100 * ξ 1) - (ξ' 0 + 1 / 100 * ξ' 1) =
        (ξ 0 - ξ' 0) + 1 / 100 * (ξ 1 - ξ' 1) by ring]
    have h101 : (101 / 100 : ℝ) ≤ Lfξ := by
      have h1 : 1 ≤ max (1 : ℝ) (Bx ^ 2 - 1) := le_max_left _ _
      have h2 : 0 ≤ (1 / 50 : ℝ) * Bv * (2 * Bx) := by positivity
      linarith
    nlinarith [norm_nonneg (ξ - ξ'), norm_nonneg (u - u')]
  · change |(ξ 1 + 1 / 100 * (2 * (1 - ξ 0 ^ 2) * ξ 1 - ξ 0 + u 0)) -
        (ξ' 1 + 1 / 100 * (2 * (1 - ξ' 0 ^ 2) * ξ' 1 - ξ' 0 + u' 0))| ≤
      Lfξ * ‖ξ - ξ'‖ + 1 / 100 * ‖u - u'‖
    have hsq : ξ 0 ^ 2 ≤ Bx ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hξ0 2
    have h1x : |1 - ξ 0 ^ 2| ≤ max 1 (Bx ^ 2 - 1) := by
      rw [abs_le]
      exact ⟨by linarith [le_max_right (1 : ℝ) (Bx ^ 2 - 1)],
        by linarith [sq_nonneg (ξ 0), le_max_left (1 : ℝ) (Bx ^ 2 - 1)]⟩
    have hc1 : |1 + 1 / 50 * (1 - ξ 0 ^ 2)| ≤ 1 + 1 / 50 * max 1 (Bx ^ 2 - 1) := by
      have htri := abs_add_le (1 : ℝ) (1 / 50 * (1 - ξ 0 ^ 2))
      rw [abs_one, abs_mul, show |(1 / 50 : ℝ)| = 1 / 50 by norm_num] at htri
      linarith
    have hsum_x : |ξ 0 + ξ' 0| ≤ 2 * Bx := (abs_add_le _ _).trans (by linarith)
    have hc2 : |1 / 50 * ξ' 1 * (ξ 0 + ξ' 0) + 1 / 100| ≤
        1 / 50 * Bv * (2 * Bx) + 1 / 100 := by
      have htri := abs_add_le (1 / 50 * ξ' 1 * (ξ 0 + ξ' 0)) (1 / 100 : ℝ)
      rw [abs_mul, abs_mul, show |(1 / 50 : ℝ)| = 1 / 50 by norm_num,
        show |(1 / 100 : ℝ)| = 1 / 100 by norm_num] at htri
      have hm : (1 / 50 : ℝ) * |ξ' 1| * |ξ 0 + ξ' 0| ≤ 1 / 50 * Bv * (2 * Bx) := by
        have hm1 : (1 / 50 : ℝ) * |ξ' 1| ≤ 1 / 50 * Bv := by linarith
        exact mul_le_mul hm1 hsum_x (abs_nonneg _) (by positivity)
      linarith
    have hsplit :
        (ξ 1 + 1 / 100 * (2 * (1 - ξ 0 ^ 2) * ξ 1 - ξ 0 + u 0)) -
          (ξ' 1 + 1 / 100 * (2 * (1 - ξ' 0 ^ 2) * ξ' 1 - ξ' 0 + u' 0)) =
        (1 + 1 / 50 * (1 - ξ 0 ^ 2)) * (ξ 1 - ξ' 1) -
          (1 / 50 * ξ' 1 * (ξ 0 + ξ' 0) + 1 / 100) * (ξ 0 - ξ' 0) +
          1 / 100 * (u 0 - u' 0) := by
      ring
    rw [hsplit]
    have htri1 := abs_add_le ((1 + 1 / 50 * (1 - ξ 0 ^ 2)) * (ξ 1 - ξ' 1) -
      (1 / 50 * ξ' 1 * (ξ 0 + ξ' 0) + 1 / 100) * (ξ 0 - ξ' 0)) (1 / 100 * (u 0 - u' 0))
    have htri2 : |(1 + 1 / 50 * (1 - ξ 0 ^ 2)) * (ξ 1 - ξ' 1) -
        (1 / 50 * ξ' 1 * (ξ 0 + ξ' 0) + 1 / 100) * (ξ 0 - ξ' 0)| ≤
        |1 + 1 / 50 * (1 - ξ 0 ^ 2)| * |ξ 1 - ξ' 1| +
        |1 / 50 * ξ' 1 * (ξ 0 + ξ' 0) + 1 / 100| * |ξ 0 - ξ' 0| := by
      rw [sub_eq_add_neg]
      have hsum := abs_add_le ((1 + 1 / 50 * (1 - ξ 0 ^ 2)) * (ξ 1 - ξ' 1))
        (-((1 / 50 * ξ' 1 * (ξ 0 + ξ' 0) + 1 / 100) * (ξ 0 - ξ' 0)))
      simpa only [abs_neg, abs_mul] using hsum
    rw [abs_mul, show |(1 / 100 : ℝ)| = 1 / 100 by norm_num] at htri1
    have hp1 := mul_le_mul hc1 hd1 (abs_nonneg _) (by positivity)
    have hp2 := mul_le_mul hc2 hd0 (abs_nonneg _) (by positivity)
    have hcomb : (1 + 1 / 50 * max 1 (Bx ^ 2 - 1)) * ‖ξ - ξ'‖ +
        (1 / 50 * Bv * (2 * Bx) + 1 / 100) * ‖ξ - ξ'‖ ≤ Lfξ * ‖ξ - ξ'‖ := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hL (norm_nonneg _)
    linarith

/-- Dynamics Lipschitz bound for `vanDerPolDyn` on `vanDerPolState × vanDerPolAction` with
constants $L_{f\xi} = 131 / 100$ and $L_{fv} = 1 / 100$. -/
theorem vanDerPol_isDynamicsLipschitz :
    IsDynamicsLipschitz vanDerPolState (fun _ ↦ vanDerPolAction)
      vanDerPolDyn (131 / 100) (1 / 100) := by
  refine ⟨by norm_num, by norm_num, fun ξ hξ ξ' hξ' u _ u' _ ↦ ?_⟩
  have hξ0 := (mem_vanDerPolState_iff ξ).mp hξ 0
  have hξ'0 := (mem_vanDerPolState_iff ξ').mp hξ' 0
  have hξ'1 := (mem_vanDerPolState_iff ξ').mp hξ' 1
  simp only [vanDerPolLo_apply, vanDerPolHi_apply,
    ↓reduceIte, one_ne_zero] at hξ0 hξ'0 hξ'1
  exact vanDerPolDyn_box_lipschitz (Bx := 2) (Bv := 3) (Lfξ := 131 / 100)
    (by norm_num) (by norm_num) (by norm_num)
    (abs_le.mpr hξ0) (abs_le.mpr hξ'0) (abs_le.mpr hξ'1) u u'

/-- Dynamics Lipschitz bound for `vanDerPolClampedDyn` on `vanDerPolState × vanDerPolAction`
with constants $L_{f\xi} = 131 / 100$ and $L_{fv} = 1 / 100$. -/
theorem vanDerPolClamped_isDynamicsLipschitz :
    IsDynamicsLipschitz vanDerPolState (fun _ ↦ vanDerPolAction)
      vanDerPolClampedDyn (131 / 100) (1 / 100) :=
  ⟨by norm_num, by norm_num, fun ξ hξ ξ' hξ' u hu u' hu' ↦
    (norm_clampBox_sub_le vanDerPolLo vanDerPolHi (vanDerPolDyn ξ u)
      (vanDerPolDyn ξ' u')).trans
      (vanDerPol_isDynamicsLipschitz.bound hξ hξ' hu hu')⟩

/-- Every step of `vanDerPolClampedDyn` maps into `vanDerPolState`. -/
theorem vanDerPolClampedDyn_mem_state (ξ : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    vanDerPolClampedDyn ξ u ∈ vanDerPolState :=
  clampBox_mem_box vanDerPolLo_le_hi (vanDerPolDyn ξ u)

/-- Reward Lipschitz bound for `vanDerPolReward` on `vanDerPolState` with constants
$L_{g\xi} = 10$ and $L_{gv} = 0$. -/
theorem vanDerPolReward_isRewardLipschitz :
    IsRewardLipschitz vanDerPolState (fun _ ↦ vanDerPolAction) vanDerPolReward 10 0 := by
  refine ⟨by norm_num, le_rfl, fun ξ hξ ξ' hξ' u _ u' _ ↦ ?_⟩
  have hξ0 := (mem_vanDerPolState_iff ξ).mp hξ 0
  have hξ1 := (mem_vanDerPolState_iff ξ).mp hξ 1
  have hξ'0 := (mem_vanDerPolState_iff ξ').mp hξ' 0
  have hξ'1 := (mem_vanDerPolState_iff ξ').mp hξ' 1
  simp only [vanDerPolLo_apply, vanDerPolHi_apply,
    ↓reduceIte, one_ne_zero] at hξ0 hξ1 hξ'0 hξ'1
  have hd0 : |ξ 0 - ξ' 0| ≤ ‖ξ - ξ'‖ := by simpa using norm_le_pi_norm (ξ - ξ') 0
  have hd1 : |ξ 1 - ξ' 1| ≤ ‖ξ - ξ'‖ := by simpa using norm_le_pi_norm (ξ - ξ') 1
  have ha0 : |ξ' 0 + ξ 0| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
  have ha1 : |ξ' 1 + ξ 1| ≤ 6 := abs_le.mpr ⟨by linarith, by linarith⟩
  have habs := abs_add_le ((ξ' 0 - ξ 0) * (ξ' 0 + ξ 0)) ((ξ' 1 - ξ 1) * (ξ' 1 + ξ 1))
  rw [abs_mul, abs_mul, abs_sub_comm (ξ' 0), abs_sub_comm (ξ' 1)] at habs
  have hm0 := mul_le_mul hd0 ha0 (abs_nonneg _) (norm_nonneg _)
  have hm1 := mul_le_mul hd1 ha1 (abs_nonneg _) (norm_nonneg _)
  simp only [vanDerPolReward_apply]
  rw [show -(ξ 0 ^ 2 + ξ 1 ^ 2) - -(ξ' 0 ^ 2 + ξ' 1 ^ 2) =
      (ξ' 0 - ξ 0) * (ξ' 0 + ξ 0) + (ξ' 1 - ξ 1) * (ξ' 1 + ξ 1) by ring]
  linarith

/-- On the unpadded state box `vanDerPolState`, at the top boundary cell $(20, 59)$ with center
$(0.05, 2.95)$, every action center $u_c \in [-1, 1]$ drives $v_{k+1} \ge 2.9983525$, so adding
the reachable-ball radius $(131/100)(1/20) + (1/100)(1/20) = 0.066$ exits `vanDerPolState` and
`symEnabled` is empty at $(20, 59)$. -/
theorem vanDerPol_boundary_symEnabled_empty :
    let NS : Fin 2 → ℕ := fun i ↦ if i = 0 then 40 else 60
    let NA : Fin 1 → ℕ := fun _ ↦ 20
    let centerS := uniformBoxCenter vanDerPolLo vanDerPolHi NS
    let centerA := uniformBoxCenter (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1) NA
    let iBdy : ∀ k : Fin 2, Fin (NS k) := fun k ↦
      if h : k = 0 then ⟨20, by rw [h]; decide⟩ else ⟨59, by simp [NS, h]⟩
    symEnabled vanDerPolState vanDerPolClampedDyn (131 / 100) (1 / 100) (1 / 20) (1 / 20)
      centerS centerA iBdy = ∅ := by
  intro NS NA centerS centerA iBdy
  rw [Finset.eq_empty_iff_forall_notMem]
  intro j hj
  rw [mem_symEnabled_iff] at hj
  have hc0 : centerS iBdy 0 = 1 / 20 := by
    simp only [centerS, uniformBoxCenter_apply, iBdy, NS, vanDerPolLo_apply, vanDerPolHi_apply,
      ↓reduceDIte, ↓reduceIte]
    norm_num
  have hc1 : centerS iBdy 1 = 59 / 20 := by
    simp only [centerS, uniformBoxCenter_apply, iBdy, NS, vanDerPolLo_apply, vanDerPolHi_apply,
      one_ne_zero, ↓reduceDIte, ↓reduceIte]
    norm_num
  have hu_lo : (-1 : ℝ) ≤ centerA j 0 := by
    have hj_mem := uniformBoxCenter_mem_uniformBoxCell (fun _ : Fin 1 ↦ (-1 : ℝ))
      (fun _ ↦ 1) NA j (fun _ ↦ by norm_num)
    exact (uniformBoxCell_subset_box (fun _ : Fin 1 ↦ (-1 : ℝ)) (fun _ ↦ 1) NA j
      (fun _ ↦ by decide) (fun _ ↦ by norm_num) hj_mem 0 trivial).1
  have hdyn_lo : (2998 / 1000 : ℝ) ≤ vanDerPolClampedDyn (centerS iBdy) (centerA j) 1 := by
    simp only [vanDerPolClampedDyn_apply, clampBox_apply, vanDerPolDyn_apply, one_ne_zero,
      ↓reduceIte, vanDerPolLo_apply, vanDerPolHi_apply, hc0, hc1]
    exact le_max_of_le_right (le_min (by norm_num) (by linarith))
  let y : Fin 2 → ℝ := fun k ↦
    if k = 0 then vanDerPolClampedDyn (centerS iBdy) (centerA j) 0
    else vanDerPolClampedDyn (centerS iBdy) (centerA j) 1 +
      ((131 / 100) * (1 / 20) + (1 / 100) * (1 / 20))
  have hy_ball : y ∈ reachBall vanDerPolClampedDyn (131 / 100) (1 / 100) (1 / 20) (1 / 20)
      centerS centerA iBdy j := by
    rw [mem_reachBall_iff_norm]
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun k ↦ ?_
    fin_cases k
    · change |y 0 - vanDerPolClampedDyn (centerS iBdy) (centerA j) 0| ≤
        131 / 100 * (1 / 20) + 1 / 100 * (1 / 20)
      have hy0 : y 0 = vanDerPolClampedDyn (centerS iBdy) (centerA j) 0 := by
        simp only [y, ↓reduceIte]
      rw [hy0, sub_self, abs_zero]
      norm_num
    · change |y 1 - vanDerPolClampedDyn (centerS iBdy) (centerA j) 1| ≤
        131 / 100 * (1 / 20) + 1 / 100 * (1 / 20)
      have hy1 : y 1 = vanDerPolClampedDyn (centerS iBdy) (centerA j) 1 +
          ((131 / 100) * (1 / 20) + (1 / 100) * (1 / 20)) := by
        simp only [y, one_ne_zero, ↓reduceIte]
      rw [hy1, add_sub_cancel_left, abs_of_pos (by norm_num)]
  have hy_mem := ((mem_vanDerPolState_iff y).mp (hj hy_ball) 1).2
  simp only [y, one_ne_zero, ↓reduceIte, vanDerPolHi_apply] at hy_mem
  linarith

private lemma vdp_padded_reachBall_subset {n m : ℕ} {ιS ιA : Type*}
    {lo hi : Fin n → ℝ} {pad Lfξ Lfv η μ : ℝ}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {centerS : ιS → Fin n → ℝ} {centerA : ιA → Fin m → ℝ}
    (hf_box : ∀ i j, f (centerS i) (centerA j) ∈ Set.univ.pi fun k ↦ Set.Icc (lo k) (hi k))
    (hrad : Lfξ * η + Lfv * μ ≤ pad) (i : ιS) (j : ιA) :
    reachBall f Lfξ Lfv η μ centerS centerA i j ⊆
      Set.univ.pi fun k ↦ Set.Icc (lo k - pad) (hi k + pad) := by
  intro y hy
  rw [mem_reachBall_iff_norm] at hy
  have hc := Set.mem_univ_pi.mp (hf_box i j)
  refine Set.mem_univ_pi.mpr fun k ↦ ?_
  have hk : |y k - f (centerS i) (centerA j) k| ≤ pad := by
    have h1 := norm_le_pi_norm (y - f (centerS i) (centerA j)) k
    rw [Pi.sub_apply, Real.norm_eq_abs] at h1
    exact h1.trans (hy.trans hrad)
  have hle := abs_le.mp hk
  exact ⟨by linarith [(hc k).1], by linarith [(hc k).2]⟩

private lemma vdp_padded_symTrans_nonempty {n m : ℕ} {ιS ιA : Type*} [Fintype ιS] [Fintype ιA]
    {S : Set (Fin n → ℝ)} {cellS : ιS → Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {Lfξ Lfv η μ : ℝ}
    {centerS : ιS → Fin n → ℝ} {centerA : ιA → Fin m → ℝ}
    (hrad : 0 ≤ Lfξ * η + Lfv * μ)
    (hf_cov : ∀ i j, ∃ i', f (centerS i) (centerA j) ∈ cellS i') :
    ∀ i, ∀ j ∈ symEnabled S f Lfξ Lfv η μ centerS centerA i,
      (symTrans cellS f Lfξ Lfv η μ centerS centerA i j).Nonempty := by
  intro i j _
  obtain ⟨i', hi'⟩ := hf_cov i j
  exact ⟨i', mem_symTrans_iff.mpr
    ⟨f (centerS i) (centerA j), hi', Metric.mem_closedBall_self hrad⟩⟩

private lemma vdp_padded_step_cov {n m : ℕ} {ιS ιA : Type*} [Fintype ιS] [Fintype ιA]
    {S : Set (Fin n → ℝ)} {A : Set (Fin m → ℝ)}
    {cellS : ιS → Set (Fin n → ℝ)} {cellA : ιA → Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {Lfξ Lfv η μ : ℝ}
    {centerS : ιS → Fin n → ℝ} {centerA : ιA → Fin m → ℝ}
    (hf : IsDynamicsLipschitz S (fun _ ↦ A) f Lfξ Lfv)
    (hsubS : ∀ i, cellS i ⊆ S) (hsubA : ∀ j, cellA j ⊆ A)
    (hcenterS : ∀ i, centerS i ∈ cellS i) (hcenterA : ∀ j, centerA j ∈ cellA j)
    (hradS : ∀ i, ∀ ξ ∈ cellS i, ‖ξ - centerS i‖ ≤ η)
    (hradA : ∀ j, ∀ v ∈ cellA j, ‖v - centerA j‖ ≤ μ)
    (hf_mem : ∀ ξ v, ∃ i', f ξ v ∈ cellS i') :
    ∀ i (j : {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerS centerA i}),
      ∀ ξ ∈ cellS i, ∀ v ∈ cellA j.1,
        ∃ i' ∈ symTrans cellS f Lfξ Lfv η μ centerS centerA i j.1, f ξ v ∈ cellS i' := by
  intro i j ξ hξ v hv
  have hreach := f_mem_reachBall hf (hsubS i hξ) (hsubS i (hcenterS i))
    (hsubA j.1 hv) (hsubA j.1 (hcenterA j.1)) (hradS i ξ hξ) (hradA j.1 v hv)
  obtain ⟨i', hi'⟩ := hf_mem ξ v
  exact ⟨i', mem_symTrans_iff.mpr ⟨f ξ v, hi', hreach⟩, hi'⟩

private lemma vdp_padded_closedLoop_worstCase {n m : ℕ} {ιS ιA : Type*} [Fintype ιS] [Fintype ιA]
    {S S_inner : Set (Fin n → ℝ)} {A : Set (Fin m → ℝ)}
    {cellS : ιS → Set (Fin n → ℝ)} {cellA : ιA → Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {Lfξ Lfv Lgξ Lgv η μ γ : ℝ}
    {centerS : ιS → Fin n → ℝ} {centerA : ιA → Fin m → ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hS : IsCompact S) (hAcomp : IsCompact A)
    (hf : IsDynamicsLipschitz S (fun _ ↦ A) f Lfξ Lfv)
    (hg : IsRewardLipschitz S (fun _ ↦ A) g Lgξ Lgv)
    (hsubS : ∀ i, cellS i ⊆ S) (hcompS : ∀ i, IsCompact (cellS i))
    (hcompA : ∀ j, IsCompact (cellA j)) (hsubA : ∀ j, cellA j ⊆ A)
    (hcenterS : ∀ i, centerS i ∈ cellS i) (hcenterA : ∀ j, centerA j ∈ cellA j)
    (hradS : ∀ i, ∀ ξ ∈ cellS i, ‖ξ - centerS i‖ ≤ η)
    (hradA : ∀ j, ∀ v ∈ cellA j, ‖v - centerA j‖ ≤ μ)
    (hE : ∀ i, (symEnabled S f Lfξ Lfv η μ centerS centerA i).Nonempty)
    (hΔ : ∀ i, ∀ j ∈ symEnabled S f Lfξ Lfv η μ centerS centerA i,
      (symTrans cellS f Lfξ Lfv η μ centerS centerA i j).Nonempty)
    (hf_inner : ∀ ξ v, f ξ v ∈ S_inner)
    (selectCell : (Fin n → ℝ) → ιS) (hsel : ∀ ξ ∈ S_inner, ξ ∈ cellS (selectCell ξ))
    {ξ₀ : Fin n → ℝ} (hξ₀ : ξ₀ ∈ S_inner) :
    let cMin := refinedMinController S cellS cellA f g Lfξ Lfv η μ
      centerS centerA hE hΔ hγ₀ hγ₁ selectCell
    let ξ : ℕ → Fin n → ℝ := fun t ↦ closedLoopTraj f cMin t ξ₀
    let v : ℕ → Fin m → ℝ := fun t ↦ cMin (ξ t)
    (∀ t : ℕ, ξ t ∈ S_inner) ∧
    symMinOptValue S cellS cellA f g Lfξ Lfv η μ centerS centerA
        hE hΔ hγ₀ hγ₁ (selectCell ξ₀) ≤ contDiscountedReturn g γ ξ v ∧
      contDiscountedReturn g γ ξ v ≤
        symMaxOptValue S cellS cellA f g Lfξ Lfv η μ centerS centerA
          hE hΔ hγ₀ hγ₁ (selectCell ξ₀) := by
  intro cMin ξ v
  have hξ_mem : ∀ t : ℕ, ξ t ∈ S_inner := fun t ↦ by
    induction t with
    | zero => exact hξ₀
    | succ t _ => change f (ξ t) (cMin (ξ t)) ∈ S_inner; exact hf_inner (ξ t) (cMin (ξ t))
  let piMin := symMinGreedyPolicy S cellS cellA f g Lfξ Lfv η μ centerS centerA hE hΔ hγ₀ hγ₁
  let s : ℕ → ιS := fun t ↦ selectCell (ξ t)
  have hs_step : ∀ t : ℕ,
      s (t + 1) ∈ symTrans cellS f Lfξ Lfv η μ centerS centerA (s t) (piMin (s t)).1 := by
    intro t
    have hcell_t := hsel (ξ t) (hξ_mem t)
    have hact_t := hcenterA (piMin (s t)).1
    have hreach := f_mem_reachBall hf (hsubS (s t) hcell_t) (hsubS (s t) (hcenterS (s t)))
      (hsubA (piMin (s t)).1 hact_t) (hsubA (piMin (s t)).1 hact_t)
      (hradS (s t) (ξ t) hcell_t) (hradA (piMin (s t)).1 (v t) hact_t)
    exact mem_symTrans_iff.mpr ⟨ξ (t + 1), hsel (ξ (t + 1)) (hξ_mem (t + 1)), hreach⟩
  obtain ⟨Mg, _, hMg⟩ := exists_reward_bound_of_compact hS hAcomp hg
  have hγabs : |γ| < 1 := abs_lt.mpr ⟨by linarith, hγ₁⟩
  have hsum_cont : Summable (fun t : ℕ ↦ γ ^ t * g (ξ t) (v t)) :=
    summable_contDiscountedReturn g hγabs fun t ↦
      hMg (ξ t) (hsubS (s t) (hsel (ξ t) (hξ_mem t))) (v t) (hsubA _ (hcenterA (piMin (s t)).1))
  have hsum_min : Summable (fun t : ℕ ↦
      γ ^ t * symRewardMin cellS cellA g (s (0 + t)) (piMin (s (0 + t))).1) :=
    ProbabilityTheory.summable_ndReturn_policy
      (symEnabled S f Lfξ Lfv η μ centerS centerA) (symRewardMin cellS cellA g) hγabs piMin s 0
  have hsum_max : Summable (fun t : ℕ ↦
      γ ^ t * symRewardMax cellS cellA g (s (0 + t)) (piMin (s (0 + t))).1) :=
    ProbabilityTheory.summable_ndReturn_policy
      (symEnabled S f Lfξ Lfv η μ centerS centerA) (symRewardMax cellS cellA g) hγabs piMin s 0
  have hrew : ∀ t : ℕ,
      symRewardMin cellS cellA g (s t) (piMin (s t)).1 ≤ g (ξ t) (v t) ∧
      g (ξ t) (v t) ≤ symRewardMax cellS cellA g (s t) (piMin (s t)).1 := fun t ↦
    symRewardMin_le_reward_le_symRewardMax hg (hcompS (s t)) (hcompA (piMin (s t)).1)
      (hsubS (s t)) (fun _ _ ↦ hsubA (piMin (s t)).1) (hsel (ξ t) (hξ_mem t))
      (hcenterA (piMin (s t)).1)
  have htsum_lo : ProbabilityTheory.ndReturn (symRewardMin cellS cellA g) γ s
      (fun t ↦ (piMin (s t)).1) 0 ≤ contDiscountedReturn g γ ξ v := by
    rw [ProbabilityTheory.ndReturn_def, contDiscountedReturn_def]
    exact hsum_min.tsum_le_tsum (fun t ↦ by
      rw [zero_add]; exact mul_le_mul_of_nonneg_left (hrew t).1 (pow_nonneg hγ₀ t)) hsum_cont
  have htsum_hi : contDiscountedReturn g γ ξ v ≤ ProbabilityTheory.ndReturn
      (symRewardMax cellS cellA g) γ s (fun t ↦ (piMin (s t)).1) 0 := by
    rw [contDiscountedReturn_def, ProbabilityTheory.ndReturn_def]
    exact hsum_cont.tsum_le_tsum (fun t ↦ by
      rw [zero_add]; exact mul_le_mul_of_nonneg_left (hrew t).2 (pow_nonneg hγ₀ t)) hsum_max
  have hpol_lo := ProbabilityTheory.ndMinPolicyValue_le_ndReturn
    (symEnabled S f Lfξ Lfv η μ centerS centerA)
    (symTrans cellS f Lfξ Lfv η μ centerS centerA) hΔ (symRewardMin cellS cellA g) hγ₀ hγ₁
    piMin hs_step 0
  have hpol_hi := ProbabilityTheory.ndReturn_le_ndMaxPolicyValue
    (symEnabled S f Lfξ Lfv η μ centerS centerA)
    (symTrans cellS f Lfξ Lfv η μ centerS centerA) hΔ (symRewardMax cellS cellA g) hγ₀ hγ₁
    piMin hs_step 0
  have hcor := cor2_symGreedyPolicies S cellS cellA f g Lfξ Lfv η μ
    centerS centerA hE hΔ hγ₀ hγ₁
  have hmin_eq : symMinPolicyValue S cellS cellA f g Lfξ Lfv η μ
      centerS centerA hΔ hγ₀ hγ₁ piMin (selectCell ξ₀) =
      symMinOptValue S cellS cellA f g Lfξ Lfv η μ centerS centerA
        hE hΔ hγ₀ hγ₁ (selectCell ξ₀) := congr_fun hcor.2.1 (selectCell ξ₀)
  have hmax_le := ProbabilityTheory.ndMaxPolicyValue_le_ndMaxOptValue
    (symEnabled S f Lfξ Lfv η μ centerS centerA) hE
    (symTrans cellS f Lfξ Lfv η μ centerS centerA) hΔ
    (symRewardMax cellS cellA g) hγ₀ hγ₁ piMin (selectCell ξ₀)
  change symMinPolicyValue S cellS cellA f g Lfξ Lfv η μ
      centerS centerA hΔ hγ₀ hγ₁ piMin (selectCell ξ₀) ≤ _ at hpol_lo
  change _ ≤ symMaxPolicyValue S cellS cellA f g Lfξ Lfv η μ
      centerS centerA hΔ hγ₀ hγ₁ piMin (selectCell ξ₀) at hpol_hi
  exact ⟨hξ_mem, hmin_eq ▸ (hpol_lo.trans htsum_lo), (htsum_hi.trans hpol_hi).trans hmax_le⟩

/-- Van der Pol oscillator case-study witness (Section VIII-B): instantiating the $40 \times 60$
state and $20$-action uniform box partitions (`N_S = fun i ↦ if i = 0 then 40 else 60`,
`N_A = fun _ ↦ 20`, cell radii `η = 1 / 20`, `μ = 1 / 20`, discount factor `γ = 9 / 10`) on
`vanDerPolState × vanDerPolAction` (and on the padded invariant box accommodating boundary
reachable balls) verifies `prop1_altSimulation`, `thm2_symOptimalValues`,
`thm3_optQValue_sandwich`, `repaired_thm5_qGap_bound`, `alg3_symQLearning_det_tendsto`, and
`refinedMinController_worstCase_guarantee` on `vanDerPolClampedDyn` with `vanDerPolReward`. -/
theorem vanDerPol_caseStudy_witness :
    let NS : Fin 2 → ℕ := fun i ↦ if i = 0 then 40 else 60
    let NA : Fin 1 → ℕ := fun _ ↦ 20
    let loA : Fin 1 → ℝ := fun _ ↦ -1
    let hiA : Fin 1 → ℝ := fun _ ↦ 1
    let cellS := uniformBoxCell vanDerPolLo vanDerPolHi NS
    let centerS := uniformBoxCenter vanDerPolLo vanDerPolHi NS
    let cellA := uniformBoxCell loA hiA NA
    let centerA := uniformBoxCenter loA hiA NA
    let loPad : Fin 2 → ℝ := fun k ↦ vanDerPolLo k - 1 / 5
    let hiPad : Fin 2 → ℝ := fun k ↦ vanDerPolHi k + 1 / 5
    let SPad : Set (Fin 2 → ℝ) := Set.univ.pi fun k ↦ Set.Icc (loPad k) (hiPad k)
    let cellSPad := uniformBoxCell loPad hiPad NS
    let centerSPad := uniformBoxCenter loPad hiPad NS
    SetRel.IsFullAltSimulation
      (symTransRel cellS vanDerPolClampedDyn (131 / 100) (1 / 100) (1 / 20) (1 / 20)
        centerS centerA)
      (symEnabledSet vanDerPolState vanDerPolClampedDyn (131 / 100) (1 / 100) (1 / 20) (1 / 20)
        centerS centerA)
      (concreteTransRel vanDerPolState vanDerPolAction vanDerPolClampedDyn)
      (enabledInputs vanDerPolState vanDerPolAction vanDerPolClampedDyn)
      (symAltRel vanDerPolState cellS) ∧
    (∃ (hE : ∀ i,
        (symEnabled SPad vanDerPolClampedDyn (131 / 100) (1 / 100) (1 / 20) (1 / 20)
          centerS centerA i).Nonempty)
      (hΔ : ∀ i, ∀ j ∈ symEnabled SPad vanDerPolClampedDyn (131 / 100) (1 / 100) (1 / 20) (1 / 20)
          centerS centerA i,
        (symTrans cellS vanDerPolClampedDyn (131 / 100) (1 / 100) (1 / 20) (1 / 20)
          centerS centerA i j).Nonempty)
      (hγ₀ : (0 : ℝ) ≤ 9 / 10) (hγ₁ : (9 / 10 : ℝ) < 1)
      (qStar : (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ)
      (qMax qMin : ℕ → (Σ i : (∀ k : Fin 2, Fin (NS k)),
        {j // j ∈ symEnabled SPad vanDerPolClampedDyn (131 / 100) (1 / 100) (1 / 20) (1 / 20)
          centerS centerA i}) → ℝ)
      (selectCell : (Fin 2 → ℝ) → (∀ k : Fin 2, Fin (NS k))),
      let E := symEnabled SPad vanDerPolClampedDyn (131 / 100) (1 / 100) (1 / 20) (1 / 20)
        centerS centerA
      let cMin := refinedMinController SPad cellS cellA vanDerPolClampedDyn
        vanDerPolReward (131 / 100) (1 / 100) (1 / 20) (1 / 20) centerS centerA
        hE hΔ hγ₀ hγ₁ selectCell
      symMinOptValue SPad cellS cellA vanDerPolClampedDyn vanDerPolReward
          (131 / 100) (1 / 100) (1 / 20) (1 / 20) centerS centerA hE hΔ hγ₀ hγ₁ ≤
        symMaxOptValue SPad cellS cellA vanDerPolClampedDyn vanDerPolReward
          (131 / 100) (1 / 100) (1 / 20) (1 / 20) centerS centerA hE hΔ hγ₀ hγ₁ ∧
      (∀ i (j : {j // j ∈ E i}), ∀ ξ ∈ cellS i, ∀ v ∈ cellA j.1,
        symMinOptQValue SPad cellS cellA vanDerPolClampedDyn vanDerPolReward
            (131 / 100) (1 / 100) (1 / 20) (1 / 20) centerS centerA hE hΔ hγ₀ hγ₁ ⟨i, j⟩ ≤
          qStar ξ v ∧
        qStar ξ v ≤
          symMaxOptQValue SPad cellS cellA vanDerPolClampedDyn vanDerPolReward
            (131 / 100) (1 / 100) (1 / 20) (1 / 20) centerS centerA hE hΔ hγ₀ hγ₁ ⟨i, j⟩) ∧
      (∀ k : ℕ, ∀ i, ∀ j : {j // j ∈ E i},
        |symMinQIter SPad cellS cellA vanDerPolClampedDyn vanDerPolReward
            (131 / 100) (1 / 100) (1 / 20) (1 / 20) centerS centerA hE hΔ
            (9 / 10) (fun _ ↦ 0) k ⟨i, j⟩ -
          symMaxQIter SPad cellS cellA vanDerPolClampedDyn vanDerPolReward
            (131 / 100) (1 / 100) (1 / 20) (1 / 20) centerS centerA hE hΔ
            (9 / 10) (fun _ ↦ 0) k ⟨i, j⟩| ≤
          2 * (symQGapState (9 / 10) (131 / 100) (1 / 100) 0 11 0 0 0 0 k * (1 / 20) +
            symQGapAction (9 / 10) (131 / 100) (1 / 100) 0 11 0 0 0 0 k * (1 / 20))) ∧
      Tendsto qMax atTop (𝓝 (symMaxOptQValue SPad cellS cellA vanDerPolClampedDyn
        vanDerPolReward (131 / 100) (1 / 100) (1 / 20) (1 / 20) centerS centerA hE hΔ hγ₀ hγ₁)) ∧
      Tendsto qMin atTop (𝓝 (symMinOptQValue SPad cellS cellA vanDerPolClampedDyn
        vanDerPolReward (131 / 100) (1 / 100) (1 / 20) (1 / 20) centerS centerA hE hΔ hγ₀ hγ₁)) ∧
      (∀ ξ ∈ vanDerPolState, ξ ∈ cellS (selectCell ξ)) ∧
      (∀ ξ₀ ∈ vanDerPolState,
        (∀ t : ℕ, closedLoopTraj vanDerPolClampedDyn cMin t ξ₀ ∈ vanDerPolState) ∧
        symMinOptValue SPad cellS cellA vanDerPolClampedDyn vanDerPolReward
            (131 / 100) (1 / 100) (1 / 20) (1 / 20) centerS centerA hE hΔ hγ₀ hγ₁
            (selectCell ξ₀) ≤
          contDiscountedReturn vanDerPolReward (9 / 10)
            (fun t ↦ closedLoopTraj vanDerPolClampedDyn cMin t ξ₀)
            (fun t ↦ cMin (closedLoopTraj vanDerPolClampedDyn cMin t ξ₀)) ∧
        contDiscountedReturn vanDerPolReward (9 / 10)
            (fun t ↦ closedLoopTraj vanDerPolClampedDyn cMin t ξ₀)
            (fun t ↦ cMin (closedLoopTraj vanDerPolClampedDyn cMin t ξ₀)) ≤
          symMaxOptValue SPad cellS cellA vanDerPolClampedDyn vanDerPolReward
            (131 / 100) (1 / 100) (1 / 20) (1 / 20) centerS centerA hE hΔ hγ₀ hγ₁
            (selectCell ξ₀))) ∧
    (∃ (hEPad : ∀ i,
        (symEnabled SPad vanDerPolClampedDyn (7 / 5) (1 / 100) (11 / 200) (1 / 20)
          centerSPad centerA i).Nonempty)
      (hΔPad : ∀ i, ∀ j ∈ symEnabled SPad vanDerPolClampedDyn (7 / 5) (1 / 100) (11 / 200) (1 / 20)
          centerSPad centerA i,
        (symTrans cellSPad vanDerPolClampedDyn (7 / 5) (1 / 100) (11 / 200) (1 / 20)
          centerSPad centerA i j).Nonempty)
      (hγ₀ : (0 : ℝ) ≤ 9 / 10) (hγ₁ : (9 / 10 : ℝ) < 1)
      (selectPad : (Fin 2 → ℝ) → (∀ k : Fin 2, Fin (NS k))),
      let cMinPad := refinedMinController SPad cellSPad cellA vanDerPolClampedDyn
        vanDerPolReward (7 / 5) (1 / 100) (11 / 200) (1 / 20) centerSPad centerA
        hEPad hΔPad hγ₀ hγ₁ selectPad
      ∀ ξ₀ ∈ SPad,
        symMinOptValue SPad cellSPad cellA vanDerPolClampedDyn vanDerPolReward
            (7 / 5) (1 / 100) (11 / 200) (1 / 20) centerSPad centerA hEPad hΔPad hγ₀ hγ₁
            (selectPad ξ₀) ≤
          contDiscountedReturn vanDerPolReward (9 / 10)
            (fun t ↦ closedLoopTraj vanDerPolClampedDyn cMinPad t ξ₀)
            (fun t ↦ cMinPad (closedLoopTraj vanDerPolClampedDyn cMinPad t ξ₀)) ∧
        contDiscountedReturn vanDerPolReward (9 / 10)
            (fun t ↦ closedLoopTraj vanDerPolClampedDyn cMinPad t ξ₀)
            (fun t ↦ cMinPad (closedLoopTraj vanDerPolClampedDyn cMinPad t ξ₀)) ≤
          symMaxOptValue SPad cellSPad cellA vanDerPolClampedDyn vanDerPolReward
            (7 / 5) (1 / 100) (11 / 200) (1 / 20) centerSPad centerA hEPad hΔPad hγ₀ hγ₁
            (selectPad ξ₀)) := by
  intro NS NA loA hiA cellS centerS cellA centerA loPad hiPad SPad cellSPad centerSPad
  have hNS : ∀ k : Fin 2, 0 < NS k := fun k ↦ by fin_cases k <;> decide
  have hNA : ∀ k : Fin 1, 0 < NA k := fun _ ↦ by decide
  have hboxA : ∀ k : Fin 1, loA k ≤ hiA k := fun _ ↦ by norm_num [loA, hiA]
  have hboxPad : ∀ k : Fin 2, loPad k ≤ hiPad k := fun k ↦ by
    have hk := vanDerPolLo_le_hi k
    dsimp [loPad, hiPad]
    fin_cases k <;> norm_num at hk ⊢
  have hcovS : vanDerPolState = ⋃ i, cellS i :=
    iUnion_uniformBoxCell_eq_box vanDerPolLo vanDerPolHi NS hNS vanDerPolLo_le_hi
  have hcovA : vanDerPolAction = ⋃ j, cellA j :=
    iUnion_uniformBoxCell_eq_box loA hiA NA hNA hboxA
  have hcovPad : SPad = ⋃ i, cellSPad i :=
    iUnion_uniformBoxCell_eq_box loPad hiPad NS hNS hboxPad
  have hsubA : ∀ j, cellA j ⊆ vanDerPolAction :=
    fun j ↦ uniformBoxCell_subset_box loA hiA NA j hNA hboxA
  have hcenterS : ∀ i, centerS i ∈ cellS i :=
    fun i ↦ uniformBoxCenter_mem_uniformBoxCell vanDerPolLo vanDerPolHi NS i vanDerPolLo_le_hi
  have hcenterA : ∀ j, centerA j ∈ cellA j :=
    fun j ↦ uniformBoxCenter_mem_uniformBoxCell loA hiA NA j hboxA
  have hcenterPad : ∀ i, centerSPad i ∈ cellSPad i :=
    fun i ↦ uniformBoxCenter_mem_uniformBoxCell loPad hiPad NS i hboxPad
  have hradS : ∀ i, ∀ ξ ∈ cellS i, ‖ξ - centerS i‖ ≤ 1 / 20 :=
    fun i ξ hξ ↦ norm_sub_uniformBoxCenter_le vanDerPolLo vanDerPolHi NS i (by norm_num)
      (fun k ↦ by fin_cases k <;> simp [NS] <;> norm_num) hξ
  have hradA : ∀ j, ∀ v ∈ cellA j, ‖v - centerA j‖ ≤ 1 / 20 :=
    fun j v hv ↦ norm_sub_uniformBoxCenter_le loA hiA NA j (by norm_num)
      (fun _ ↦ by simp [loA, hiA, NA]; norm_num) hv
  have hradPad : ∀ i, ∀ ξ ∈ cellSPad i, ‖ξ - centerSPad i‖ ≤ 11 / 200 :=
    fun i ξ hξ ↦ norm_sub_uniformBoxCenter_le loPad hiPad NS i (by norm_num)
      (fun k ↦ by
        dsimp [loPad, hiPad, NS]
        fin_cases k <;> simp <;> norm_num) hξ
  have halt := prop1_altSimulation vanDerPolClamped_isDynamicsLipschitz hcovS
    hcenterS hcenterA hsubA hradS hradA
  have hinner_sub : vanDerPolState ⊆ SPad := by
    intro ξ hξ
    have hξm := (mem_vanDerPolState_iff ξ).mp hξ
    refine Set.mem_univ_pi.mpr fun k ↦ ?_
    have hk := hξm k
    dsimp [loPad, hiPad]
    fin_cases k <;> norm_num at hk ⊢ <;> constructor <;> linarith
  have hsubS : ∀ i, cellS i ⊆ SPad := fun i ↦
    (uniformBoxCell_subset_box vanDerPolLo vanDerPolHi NS i hNS vanDerPolLo_le_hi).trans
      hinner_sub
  have hsubSPad : ∀ i, cellSPad i ⊆ SPad :=
    fun i ↦ uniformBoxCell_subset_box loPad hiPad NS i hNS hboxPad
  have hf_pad : IsDynamicsLipschitz SPad (fun _ ↦ vanDerPolAction)
      vanDerPolClampedDyn (7 / 5) (1 / 100) := by
    refine ⟨by norm_num, by norm_num, fun ξ hξ ξ' hξ' u _ u' _ ↦ ?_⟩
    have hξm := Set.mem_univ_pi.mp hξ
    have hξ'm := Set.mem_univ_pi.mp hξ'
    dsimp [loPad, hiPad] at hξm hξ'm
    have hξm0 := Set.mem_Icc.mp (hξm 0)
    have hξ'm0 := Set.mem_Icc.mp (hξ'm 0)
    have hξ'm1 := Set.mem_Icc.mp (hξ'm 1)
    norm_num [vanDerPolLo_apply, vanDerPolHi_apply] at hξm0 hξ'm0 hξ'm1
    exact (norm_clampBox_sub_le vanDerPolLo vanDerPolHi (vanDerPolDyn ξ u)
      (vanDerPolDyn ξ' u')).trans
      (vanDerPolDyn_box_lipschitz (Bx := 11 / 5) (Bv := 16 / 5) (Lfξ := 7 / 5)
        (by norm_num) (by norm_num) (by norm_num)
        (abs_le.mpr hξm0) (abs_le.mpr hξ'm0) (abs_le.mpr hξ'm1) u u')
  have hf_pad_inner : IsDynamicsLipschitz SPad (fun _ ↦ vanDerPolAction)
      vanDerPolClampedDyn (131 / 100) (1 / 100) := by
    refine ⟨by norm_num, by norm_num, fun ξ hξ ξ' hξ' u _ u' _ ↦ ?_⟩
    have hξm := Set.mem_univ_pi.mp hξ
    have hξ'm := Set.mem_univ_pi.mp hξ'
    dsimp [loPad, hiPad] at hξm hξ'm
    have hξm0 := Set.mem_Icc.mp (hξm 0)
    have hξm1 := Set.mem_Icc.mp (hξm 1)
    have hξ'm0 := Set.mem_Icc.mp (hξ'm 0)
    have hξ'm1 := Set.mem_Icc.mp (hξ'm 1)
    norm_num [vanDerPolLo_apply, vanDerPolHi_apply] at hξm0 hξm1 hξ'm0 hξ'm1
    refine (norm_clampBox_sub_le vanDerPolLo vanDerPolHi (vanDerPolDyn ξ u)
      (vanDerPolDyn ξ' u')).trans ?_
    have hξ0 : |ξ 0| ≤ 11 / 5 := abs_le.mpr ⟨by linarith [hξm0.1], by linarith [hξm0.2]⟩
    have hξ1 : |ξ 1| ≤ 16 / 5 := abs_le.mpr ⟨by linarith [hξm1.1], by linarith [hξm1.2]⟩
    have hξ'0 : |ξ' 0| ≤ 11 / 5 := abs_le.mpr ⟨by linarith [hξ'm0.1], by linarith [hξ'm0.2]⟩
    have hξ'1 : |ξ' 1| ≤ 16 / 5 := abs_le.mpr ⟨by linarith [hξ'm1.1], by linarith [hξ'm1.2]⟩
    have hd0 : |ξ 0 - ξ' 0| ≤ ‖ξ - ξ'‖ := by simpa using norm_le_pi_norm (ξ - ξ') 0
    have hd1 : |ξ 1 - ξ' 1| ≤ ‖ξ - ξ'‖ := by simpa using norm_le_pi_norm (ξ - ξ') 1
    have hdu : |u 0 - u' 0| ≤ ‖u - u'‖ := by simpa using norm_le_pi_norm (u - u') 0
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    fin_cases i
    · change |(ξ 0 + 1 / 100 * ξ 1) - (ξ' 0 + 1 / 100 * ξ' 1)| ≤
        (131 / 100) * ‖ξ - ξ'‖ + (1 / 100) * ‖u - u'‖
      have habs : |(ξ 0 - ξ' 0) + 1 / 100 * (ξ 1 - ξ' 1)| ≤
          |ξ 0 - ξ' 0| + 1 / 100 * |ξ 1 - ξ' 1| := by
        simpa [abs_mul] using abs_add_le (ξ 0 - ξ' 0) (1 / 100 * (ξ 1 - ξ' 1))
      rw [show (ξ 0 + 1 / 100 * ξ 1) - (ξ' 0 + 1 / 100 * ξ' 1) =
          (ξ 0 - ξ' 0) + 1 / 100 * (ξ 1 - ξ' 1) by ring]
      nlinarith [norm_nonneg (ξ - ξ'), norm_nonneg (u - u')]
    · change |(ξ 1 + 1 / 100 * (2 * (1 - ξ 0 ^ 2) * ξ 1 - ξ 0 + u 0)) -
          (ξ' 1 + 1 / 100 * (2 * (1 - ξ' 0 ^ 2) * ξ' 1 - ξ' 0 + u' 0))| ≤
        (131 / 100) * ‖ξ - ξ'‖ + (1 / 100) * ‖u - u'‖
      have hc1 : |51 / 50 - 1 / 50 * ξ 0 ^ 2| ≤ 51 / 50 := by
        rw [abs_of_nonneg (by nlinarith [sq_abs (ξ 0)])]
        nlinarith [sq_nonneg (ξ 0)]
      have hsym_mid :
          (ξ 1 + 1 / 100 * (2 * (1 - ξ 0 ^ 2) * ξ 1 - ξ 0 + u 0)) -
            (ξ' 1 + 1 / 100 * (2 * (1 - ξ' 0 ^ 2) * ξ' 1 - ξ' 0 + u' 0)) =
          (51 / 50 - 1 / 50 * ξ 0 ^ 2) * (ξ 1 - ξ' 1) -
            (1 / 50 * ξ' 1 * (ξ 0 + ξ' 0) + 1 / 100) * (ξ 0 - ξ' 0) +
            1 / 100 * (u 0 - u' 0) := by
        ring
      rw [hsym_mid]
      have htri1 := abs_add_le ((51 / 50 - 1 / 50 * ξ 0 ^ 2) * (ξ 1 - ξ' 1) -
        (1 / 50 * ξ' 1 * (ξ 0 + ξ' 0) + 1 / 100) * (ξ 0 - ξ' 0)) (1 / 100 * (u 0 - u' 0))
      have htri2 : |(51 / 50 - 1 / 50 * ξ 0 ^ 2) * (ξ 1 - ξ' 1) -
          (1 / 50 * ξ' 1 * (ξ 0 + ξ' 0) + 1 / 100) * (ξ 0 - ξ' 0)| ≤
          |51 / 50 - 1 / 50 * ξ 0 ^ 2| * |ξ 1 - ξ' 1| +
          |1 / 50 * ξ' 1 * (ξ 0 + ξ' 0) + 1 / 100| * |ξ 0 - ξ' 0| := by
        rw [sub_eq_add_neg]
        have hsum := abs_add_le ((51 / 50 - 1 / 50 * ξ 0 ^ 2) * (ξ 1 - ξ' 1))
          (-((1 / 50 * ξ' 1 * (ξ 0 + ξ' 0) + 1 / 100) * (ξ 0 - ξ' 0)))
        simpa only [abs_neg, abs_mul] using hsum
      have htri3 := abs_add_le (1 / 50 * ξ' 1 * (ξ 0 + ξ' 0)) (1 / 100 : ℝ)
      rw [abs_mul] at htri1
      rw [abs_mul, abs_mul, show |(1 / 50 : ℝ)| = 1 / 50 by norm_num,
        show |(1 / 100 : ℝ)| = 1 / 100 by norm_num] at htri3
      have hsum_b : |(51 / 50 - 1 / 50 * ξ 0 ^ 2)| + |1 / 50 * ξ' 1 * (ξ 0 + ξ' 0) + 1 / 100| ≤
          131 / 100 := by
        have h16 : (1 / 50 : ℝ) * |ξ' 1| * |ξ 0 + ξ' 0| ≤ 16 / 250 * (|ξ 0| + 11 / 5) := by
          have hadd : |ξ 0 + ξ' 0| ≤ |ξ 0| + 11 / 5 := (abs_add_le (ξ 0) (ξ' 0)).trans (by linarith)
          nlinarith [abs_nonneg (ξ 0 + ξ' 0), abs_nonneg (ξ 0)]
        have h51 : |51 / 50 - 1 / 50 * ξ 0 ^ 2| = 51 / 50 - 1 / 50 * |ξ 0| ^ 2 := by
          rw [sq_abs, abs_of_nonneg (by nlinarith [sq_abs (ξ 0)])]
        nlinarith [sq_nonneg (|ξ 0| - 8 / 5)]
      have h1_mul := mul_le_mul_of_nonneg_left hd1 (abs_nonneg (51 / 50 - 1 / 50 * ξ 0 ^ 2))
      have h0_mul := mul_le_mul_of_nonneg_left hd0
        (abs_nonneg (1 / 50 * ξ' 1 * (ξ 0 + ξ' 0) + 1 / 100))
      have hcomb : |51 / 50 - 1 / 50 * ξ 0 ^ 2| * ‖ξ - ξ'‖ +
          |1 / 50 * ξ' 1 * (ξ 0 + ξ' 0) + 1 / 100| * ‖ξ - ξ'‖ ≤ (131 / 100) * ‖ξ - ξ'‖ := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right hsum_b (norm_nonneg _)
      rw [show |(1 / 100 : ℝ)| = 1 / 100 by norm_num] at htri1
      linarith
  have hg_pad : IsRewardLipschitz SPad (fun _ ↦ vanDerPolAction) vanDerPolReward 11 0 := by
    refine ⟨by norm_num, le_rfl, fun ξ hξ ξ' hξ' u _ u' _ ↦ ?_⟩
    have hξm := Set.mem_univ_pi.mp hξ
    have hξ'm := Set.mem_univ_pi.mp hξ'
    dsimp [loPad, hiPad] at hξm hξ'm
    have hξm0 := Set.mem_Icc.mp (hξm 0)
    have hξm1 := Set.mem_Icc.mp (hξm 1)
    have hξ'm0 := Set.mem_Icc.mp (hξ'm 0)
    have hξ'm1 := Set.mem_Icc.mp (hξ'm 1)
    norm_num [vanDerPolLo_apply, vanDerPolHi_apply] at hξm0 hξm1 hξ'm0 hξ'm1
    have hd0 : |ξ 0 - ξ' 0| ≤ ‖ξ - ξ'‖ := by simpa using norm_le_pi_norm (ξ - ξ') 0
    have hd1 : |ξ 1 - ξ' 1| ≤ ‖ξ - ξ'‖ := by simpa using norm_le_pi_norm (ξ - ξ') 1
    have ha0 : |ξ' 0 + ξ 0| ≤ 22 / 5 := abs_le.mpr ⟨by linarith [hξm0.1, hξ'm0.1],
      by linarith [hξm0.2, hξ'm0.2]⟩
    have ha1 : |ξ' 1 + ξ 1| ≤ 32 / 5 := abs_le.mpr ⟨by linarith [hξm1.1, hξ'm1.1],
      by linarith [hξm1.2, hξ'm1.2]⟩
    have habs : |-(ξ 0 ^ 2 + ξ 1 ^ 2) - -(ξ' 0 ^ 2 + ξ' 1 ^ 2)| ≤
        |(ξ' 0 - ξ 0) * (ξ' 0 + ξ 0)| + |(ξ' 1 - ξ 1) * (ξ' 1 + ξ 1)| := by
      rw [show -(ξ 0 ^ 2 + ξ 1 ^ 2) - -(ξ' 0 ^ 2 + ξ' 1 ^ 2) =
        (ξ' 0 - ξ 0) * (ξ' 0 + ξ 0) + (ξ' 1 - ξ 1) * (ξ' 1 + ξ 1) by ring]
      exact abs_add_le _ _
    rw [abs_mul, abs_mul, abs_sub_comm (ξ' 0), abs_sub_comm (ξ' 1)] at habs
    have hm0 := mul_le_mul hd0 ha0 (abs_nonneg _) (norm_nonneg _)
    have hm1 := mul_le_mul hd1 ha1 (abs_nonneg _) (norm_nonneg _)
    change |-(ξ 0 ^ 2 + ξ 1 ^ 2) - -(ξ' 0 ^ 2 + ξ' 1 ^ 2)| ≤ 11 * ‖ξ - ξ'‖ + 0 * ‖u - u'‖
    linarith [norm_nonneg (ξ - ξ'), norm_nonneg (u - u')]
  have hreach_sub : ∀ i j,
      reachBall vanDerPolClampedDyn (131 / 100) (1 / 100) (1 / 20) (1 / 20)
        centerS centerA i j ⊆ SPad :=
    vdp_padded_reachBall_subset (fun i j ↦ vanDerPolClampedDyn_mem_state (centerS i) (centerA j))
      (by norm_num)
  have hE : ∀ i,
      (symEnabled SPad vanDerPolClampedDyn (131 / 100) (1 / 100) (1 / 20) (1 / 20)
        centerS centerA i).Nonempty :=
    symEnabled_nonempty_of_invariant hreach_sub
  have hΔ : ∀ i, ∀ j ∈ symEnabled SPad vanDerPolClampedDyn (131 / 100) (1 / 100) (1 / 20) (1 / 20)
        centerS centerA i,
      (symTrans cellS vanDerPolClampedDyn (131 / 100) (1 / 100) (1 / 20) (1 / 20)
        centerS centerA i j).Nonempty :=
    vdp_padded_symTrans_nonempty (by norm_num)
      (fun i j ↦ Set.mem_iUnion.mp (hcovS ▸ vanDerPolClampedDyn_mem_state (centerS i) (centerA j)))
  have hstep_cov := vdp_padded_step_cov hf_pad_inner hsubS hsubA hcenterS hcenterA hradS hradA
    (fun ξ u ↦ Set.mem_iUnion.mp (hcovS ▸ vanDerPolClampedDyn_mem_state ξ u))
  have hact_cov := symEnabled_act_cov_of_const hsubS (fun _ _ ↦ rfl) hcovA
    (symEnabled_eq_univ_of_invariant hreach_sub)
  have hScomp : IsCompact SPad := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hAcomp : IsCompact vanDerPolAction := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hneA_set : vanDerPolAction.Nonempty :=
    ⟨0, (mem_vanDerPolAction_iff 0).mpr fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
  have hinv_pad : ∀ ξ ∈ SPad, ∀ u ∈ vanDerPolAction, vanDerPolClampedDyn ξ u ∈ SPad :=
    fun ξ _ u _ ↦ hinner_sub (vanDerPolClampedDyn_mem_state ξ u)
  obtain ⟨qStar, _, _, _, hsand⟩ := thm3_optQValue_sandwich
    (S := SPad) (A := vanDerPolAction) (A_adm := fun _ ↦ vanDerPolAction)
    (cellState := cellS) (cellAction := cellA)
    (f := vanDerPolClampedDyn) (g := vanDerPolReward)
    (Lfξ := 131 / 100) (Lfv := 1 / 100) (LA := 0) (Lgξ := 11) (Lgv := 0)
    (η := 1 / 20) (μ := 1 / 20) (γ := 9 / 10)
    (centerState := centerS) (centerAction := centerA)
    (by norm_num) (by norm_num) hScomp hAcomp (fun _ _ ↦ Set.Subset.rfl) hinv_pad
    (fun _ _ ↦ hneA_set) (fun _ _ ↦ hAcomp) hf_pad_inner
    (isAdmissibleHausdorffLipschitz_const SPad vanDerPolAction) hg_pad hsubS
    (fun i ↦ isCompact_uniformBoxCell vanDerPolLo vanDerPolHi NS i)
    (fun j ↦ uniformBoxCell_nonempty loA hiA NA j hboxA)
    (fun j ↦ isCompact_uniformBoxCell loA hiA NA j)
    (fun _ j _ _ ↦ hsubA j) hE hΔ hstep_cov hact_cov
  have hgap := repaired_thm5_qGap_bound
    (S := SPad) (A_adm := fun _ ↦ vanDerPolAction)
    (cellState := cellS) (cellAction := cellA)
    (f := vanDerPolClampedDyn) (g := vanDerPolReward) (q₀ := fun _ _ ↦ 0)
    (Lfξ := 131 / 100) (Lfv := 1 / 100) (LA := 0) (Lgξ := 11) (Lgv := 0)
    (Lξ₀ := 0) (Lv₀ := 0) (Mξ₀ := 0) (Mv₀ := 0)
    (η := 1 / 20) (μ := 1 / 20) (γ := 9 / 10)
    (centerState := centerS) (centerAction := centerA)
    (by norm_num) hinv_pad (fun _ _ ↦ hneA_set) (fun _ _ ↦ hAcomp) hf_pad_inner
    (isAdmissibleHausdorffLipschitz_const SPad vanDerPolAction) hg_pad
    (isQInitLipschitz_zero SPad _) hsubS
    (fun i ↦ isCompact_uniformBoxCell vanDerPolLo vanDerPolHi NS i)
    (fun j ↦ isCompact_uniformBoxCell loA hiA NA j)
    (fun _ j _ _ ↦ hsubA j) hcenterS hcenterA hradS hradA hE hΔ hstep_cov hact_cov
    (isQInitOrdered_zero SPad cellS cellA vanDerPolClampedDyn (131 / 100) (1 / 100)
      (1 / 20) (1 / 20) centerS centerA)
    (fun _ _ ↦ by norm_num)
  let α : ℕ → (Σ i : (∀ k : Fin 2, Fin (NS k)),
      {j // j ∈ symEnabled SPad vanDerPolClampedDyn (131 / 100) (1 / 100) (1 / 20) (1 / 20)
        centerS centerA i}) → ℝ :=
    fun k _ ↦ 1 / ((k : ℝ) + 1)
  have hα₀ : ∀ k ij, 0 ≤ α k ij := fun k _ ↦ by positivity
  have hα₁ : ∀ k ij, α k ij ≤ 1 := fun k _ ↦ by
    dsimp [α]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hα_ns : ∀ ij, ¬ Summable (fun k ↦ α k ij) := fun _ ↦
    ProbabilityTheory.isRobbinsMonroStepSize_one_div_succ.not_summable
  let E := symEnabled SPad vanDerPolClampedDyn (131 / 100) (1 / 100) (1 / 20) (1 / 20)
    centerS centerA
  let Δ := symTrans cellS vanDerPolClampedDyn (131 / 100) (1 / 100) (1 / 20) (1 / 20)
    centerS centerA
  let qMax : ℕ → (Σ i : (∀ k : Fin 2, Fin (NS k)), {j // j ∈ E i}) → ℝ :=
    Nat.rec (fun _ ↦ 0) (fun k prev ij ↦ (1 - α k ij) * prev ij + α k ij *
      ProbabilityTheory.ndMaxOptQBellmanOp E hE Δ hΔ
        (symRewardMax cellS cellA vanDerPolReward) (9 / 10) prev ij)
  let qMin : ℕ → (Σ i : (∀ k : Fin 2, Fin (NS k)), {j // j ∈ E i}) → ℝ :=
    Nat.rec (fun _ ↦ 0) (fun k prev ij ↦ (1 - α k ij) * prev ij + α k ij *
      ProbabilityTheory.ndMinOptQBellmanOp E hE Δ hΔ
        (symRewardMin cellS cellA vanDerPolReward) (9 / 10) prev ij)
  obtain ⟨hqMax_conv, hqMin_conv⟩ := alg3_symQLearning_det_tendsto SPad cellS cellA
    vanDerPolClampedDyn vanDerPolReward (131 / 100) (1 / 100) (1 / 20) (1 / 20)
    centerS centerA hE hΔ (γ := 9 / 10) (by norm_num) (by norm_num)
    (qMax := qMax) (qMin := qMin)
    (fun _ _ ↦ by dsimp [qMax, E, Δ]; simp only [add_zero])
    (fun _ _ ↦ by dsimp [qMin, E, Δ]; simp only [add_zero])
    hα₀ hα₁ hα₀ hα₁ hα_ns hα_ns (fun _ ↦ tendsto_const_nhds) (fun _ ↦ tendsto_const_nhds)
  classical
  let selectCell : (Fin 2 → ℝ) → (∀ k : Fin 2, Fin (NS k)) := fun ξ ↦
    if h : ξ ∈ vanDerPolState then (Set.mem_iUnion.mp (hcovS ▸ h)).choose
    else fun k ↦ ⟨0, by fin_cases k <;> decide⟩
  have hsel : ∀ ξ ∈ vanDerPolState, ξ ∈ cellS (selectCell ξ) := by
    intro ξ hξ
    simp only [selectCell, hξ, ↓reduceDIte]
    exact (Set.mem_iUnion.mp (hcovS ▸ hξ)).choose_spec
  have hreach_pad : ∀ i j,
      reachBall vanDerPolClampedDyn (7 / 5) (1 / 100) (11 / 200) (1 / 20)
        centerSPad centerA i j ⊆ SPad :=
    vdp_padded_reachBall_subset
      (fun i j ↦ vanDerPolClampedDyn_mem_state (centerSPad i) (centerA j)) (by norm_num)
  have hEPad : ∀ i,
      (symEnabled SPad vanDerPolClampedDyn (7 / 5) (1 / 100) (11 / 200) (1 / 20)
        centerSPad centerA i).Nonempty :=
    symEnabled_nonempty_of_invariant hreach_pad
  have hΔPad : ∀ i, ∀ j ∈ symEnabled SPad vanDerPolClampedDyn (7 / 5) (1 / 100) (11 / 200) (1 / 20)
        centerSPad centerA i,
      (symTrans cellSPad vanDerPolClampedDyn (7 / 5) (1 / 100) (11 / 200) (1 / 20)
        centerSPad centerA i j).Nonempty :=
    fun _ _ hj ↦ symTrans_nonempty_of_enabled (by norm_num) hcovPad hj
  let selectPad : (Fin 2 → ℝ) → (∀ k : Fin 2, Fin (NS k)) := fun ξ ↦
    if h : ξ ∈ SPad then (Set.mem_iUnion.mp (hcovPad ▸ h)).choose
    else fun k ↦ ⟨0, by fin_cases k <;> decide⟩
  have hselPad : ∀ ξ ∈ SPad, ξ ∈ cellSPad (selectPad ξ) := by
    intro ξ hξ
    simp only [selectPad, hξ, ↓reduceDIte]
    exact (Set.mem_iUnion.mp (hcovPad ▸ hξ)).choose_spec
  refine ⟨halt, ⟨hE, hΔ, by norm_num, by norm_num, qStar, qMax, qMin, selectCell,
      (symMinOptValue_le_symMaxOptValue hg_pad
        (fun i ↦ uniformBoxCell_nonempty vanDerPolLo vanDerPolHi NS i vanDerPolLo_le_hi)
        (fun i ↦ isCompact_uniformBoxCell vanDerPolLo vanDerPolHi NS i)
        (fun j ↦ uniformBoxCell_nonempty loA hiA NA j hboxA)
        (fun j ↦ isCompact_uniformBoxCell loA hiA NA j)
        hsubS (fun _ j _ _ ↦ hsubA j) hE hΔ (by norm_num) (by norm_num)).1,
      hsand, fun k i j ↦ (hgap k i j).1, hqMax_conv, hqMin_conv, hsel,
      fun ξ₀ hξ₀ ↦ vdp_padded_closedLoop_worstCase
        (S := SPad) (S_inner := vanDerPolState) (A := vanDerPolAction)
        (cellS := cellS) (cellA := cellA)
        (f := vanDerPolClampedDyn) (g := vanDerPolReward)
        (Lfξ := 131 / 100) (Lfv := 1 / 100) (Lgξ := 11) (Lgv := 0)
        (η := 1 / 20) (μ := 1 / 20) (γ := 9 / 10)
        (centerS := centerS) (centerA := centerA)
        (by norm_num) (by norm_num) hScomp hAcomp hf_pad_inner hg_pad hsubS
        (fun i ↦ isCompact_uniformBoxCell vanDerPolLo vanDerPolHi NS i)
        (fun j ↦ isCompact_uniformBoxCell loA hiA NA j)
        hsubA hcenterS hcenterA hradS hradA hE hΔ vanDerPolClampedDyn_mem_state
        selectCell hsel hξ₀⟩,
    ⟨hEPad, hΔPad, by norm_num, by norm_num, selectPad, fun ξ₀ hξ₀ ↦
      refinedMinController_worstCase_guarantee (by norm_num) (by norm_num) hScomp hAcomp
        hf_pad hg_pad hsubSPad (fun i ↦ isCompact_uniformBoxCell loPad hiPad NS i)
        (fun j ↦ isCompact_uniformBoxCell loA hiA NA j) hsubA hcenterPad hcenterA
        hradPad hradA hEPad hΔPad selectPad hselPad hξ₀⟩⟩

end VanDerPolCaseStudy

/-! ### Complete End-to-End Pipeline Instantiation Witness -/

section EndToEndWitness

/-- End-to-end pipeline witness connecting Sections IV–VII simultaneously on `vanDerPolClampedDyn`
over the padded invariant box (`SPad`, `cellSPad`, `η = 11 / 200`, `μ = 1 / 20`, `γ = 7 / 10`,
diagonal Stein certificate `P = 1`, `Q = diag(39551 / 1000000, 1)`): establishes
`prop1_altSimulation`, `thm2_symOptimalValues`, `cor2_symGreedyPolicies`,
`alg3_symQLearning_det_tendsto`, `isSchurStable_lipTransitionMatrix_of_stein`,
`repaired_thm6_stein_uniform_precision`, `refinedController_closedLoop_bridge`,
`refinedMinController_worstCase_guarantee`, and `refinedController_suboptimality_bound`. -/
theorem full_pipeline_endToEnd_witness :
    let NS : Fin 2 → ℕ := fun i ↦ if i = 0 then 40 else 60
    let NA : Fin 1 → ℕ := fun _ ↦ 20
    let loA : Fin 1 → ℝ := fun _ ↦ -1
    let hiA : Fin 1 → ℝ := fun _ ↦ 1
    let loPad : Fin 2 → ℝ := fun k ↦ vanDerPolLo k - 1 / 5
    let hiPad : Fin 2 → ℝ := fun k ↦ vanDerPolHi k + 1 / 5
    let SPad : Set (Fin 2 → ℝ) := Set.univ.pi fun k ↦ Set.Icc (loPad k) (hiPad k)
    let cellSPad := uniformBoxCell loPad hiPad NS
    let centerSPad := uniformBoxCenter loPad hiPad NS
    let cellA := uniformBoxCell loA hiA NA
    let centerA := uniformBoxCenter loA hiA NA
    let E := symEnabled SPad vanDerPolClampedDyn (7 / 5) (1 / 100) (11 / 200) (1 / 20)
      centerSPad centerA
    let Δ := symTrans cellSPad vanDerPolClampedDyn (7 / 5) (1 / 100) (11 / 200) (1 / 20)
      centerSPad centerA
    SetRel.IsFullAltSimulation
      (symTransRel cellSPad vanDerPolClampedDyn (7 / 5) (1 / 100) (11 / 200) (1 / 20)
        centerSPad centerA)
      (symEnabledSet SPad vanDerPolClampedDyn (7 / 5) (1 / 100) (11 / 200) (1 / 20)
        centerSPad centerA)
      (concreteTransRel SPad vanDerPolAction vanDerPolClampedDyn)
      (enabledInputs SPad vanDerPolAction vanDerPolClampedDyn)
      (symAltRel SPad cellSPad) ∧
    (lipTransitionMatrix (7 / 10) (7 / 5) (1 / 100) 0).IsSchurStable ∧
    (∃ (hE : ∀ i, (E i).Nonempty) (hΔ : ∀ i, ∀ j ∈ E i, (Δ i j).Nonempty)
      (hγ₀ : (0 : ℝ) ≤ 7 / 10) (hγ₁ : (7 / 10 : ℝ) < 1)
      (selectPad : (Fin 2 → ℝ) → (∀ k : Fin 2, Fin (NS k)))
      (qStar : (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ)
      (qMax qMin : ℕ → (Σ i : (∀ k : Fin 2, Fin (NS k)), {j // j ∈ E i}) → ℝ),
      let cMin := refinedMinController SPad cellSPad cellA vanDerPolClampedDyn
        vanDerPolReward (7 / 5) (1 / 100) (11 / 200) (1 / 20) centerSPad centerA
        hE hΔ hγ₀ hγ₁ selectPad
      Tendsto qMax atTop (𝓝 (symMaxOptQValue SPad cellSPad cellA vanDerPolClampedDyn
        vanDerPolReward (7 / 5) (1 / 100) (11 / 200) (1 / 20) centerSPad centerA
        hE hΔ hγ₀ hγ₁)) ∧
      Tendsto qMin atTop (𝓝 (symMinOptQValue SPad cellSPad cellA vanDerPolClampedDyn
        vanDerPolReward (7 / 5) (1 / 100) (11 / 200) (1 / 20) centerSPad centerA
        hE hΔ hγ₀ hγ₁)) ∧
      (∀ ξ ∈ SPad, ξ ∈ cellSPad (selectPad ξ)) ∧
      (∀ k : ℕ, ∀ i, ∀ j : {j // j ∈ E i}, ∀ ξ ∈ cellSPad i, ∀ v ∈ cellA j.1,
        |contQIter vanDerPolClampedDyn vanDerPolReward (fun _ ↦ vanDerPolAction)
            (7 / 10) (fun _ _ ↦ 0) k ξ v -
          symMaxQIter SPad cellSPad cellA vanDerPolClampedDyn vanDerPolReward
            (7 / 5) (1 / 100) (11 / 200) (1 / 20) centerSPad centerA
            hE hΔ (7 / 10) (fun _ ↦ 0) k ⟨i, j⟩| ≤
          2 * ((2 * qLipEq (7 / 10) (7 / 5) (1 / 100) 0 11 0 0 / (1 - 7 / 10)) * (11 / 200) +
            (2 * qLipEq (7 / 10) (7 / 5) (1 / 100) 0 11 0 1 / (1 - 7 / 10)) * (1 / 20))) ∧
      (∀ ξ₀ ∈ SPad,
        (∀ t : ℕ, closedLoopTraj vanDerPolClampedDyn cMin t ξ₀ ∈ SPad) ∧
        symMinOptValue SPad cellSPad cellA vanDerPolClampedDyn vanDerPolReward
            (7 / 5) (1 / 100) (11 / 200) (1 / 20) centerSPad centerA
            hE hΔ hγ₀ hγ₁ (selectPad ξ₀) ≤
          contDiscountedReturn vanDerPolReward (7 / 10)
            (fun t ↦ closedLoopTraj vanDerPolClampedDyn cMin t ξ₀)
            (fun t ↦ cMin (closedLoopTraj vanDerPolClampedDyn cMin t ξ₀)) ∧
        |contOptValue vanDerPolAction qStar ξ₀ -
          contDiscountedReturn vanDerPolReward (7 / 10)
            (fun t ↦ closedLoopTraj vanDerPolClampedDyn cMin t ξ₀)
            (fun t ↦ cMin (closedLoopTraj vanDerPolClampedDyn cMin t ξ₀))| ≤
          (2 * qLipEq (7 / 10) (7 / 5) (1 / 100) 0 11 0 0 / (1 - 7 / 10)) * (11 / 200) +
            (2 * qLipEq (7 / 10) (7 / 5) (1 / 100) 0 11 0 1 / (1 - 7 / 10)) * (1 / 20))) := by
  intro NS NA loA hiA loPad hiPad SPad cellSPad centerSPad cellA centerA E Δ
  have hNS : ∀ k : Fin 2, 0 < NS k := fun k ↦ by fin_cases k <;> decide
  have hNA : ∀ k : Fin 1, 0 < NA k := fun _ ↦ by decide
  have hboxA : ∀ k : Fin 1, loA k ≤ hiA k := fun _ ↦ by norm_num [loA, hiA]
  have hboxPad : ∀ k : Fin 2, loPad k ≤ hiPad k := fun k ↦ by
    have hk := vanDerPolLo_le_hi k
    dsimp [loPad, hiPad]
    fin_cases k <;> norm_num at hk ⊢
  have hcovPad : SPad = ⋃ i, cellSPad i :=
    iUnion_uniformBoxCell_eq_box loPad hiPad NS hNS hboxPad
  have hcovA : vanDerPolAction = ⋃ j, cellA j :=
    iUnion_uniformBoxCell_eq_box loA hiA NA hNA hboxA
  have hsubSPad : ∀ i, cellSPad i ⊆ SPad :=
    fun i ↦ uniformBoxCell_subset_box loPad hiPad NS i hNS hboxPad
  have hsubA : ∀ j, cellA j ⊆ vanDerPolAction :=
    fun j ↦ uniformBoxCell_subset_box loA hiA NA j hNA hboxA
  have hcenterPad : ∀ i, centerSPad i ∈ cellSPad i :=
    fun i ↦ uniformBoxCenter_mem_uniformBoxCell loPad hiPad NS i hboxPad
  have hcenterA : ∀ j, centerA j ∈ cellA j :=
    fun j ↦ uniformBoxCenter_mem_uniformBoxCell loA hiA NA j hboxA
  have hradPad : ∀ i, ∀ ξ ∈ cellSPad i, ‖ξ - centerSPad i‖ ≤ 11 / 200 :=
    fun i ξ hξ ↦ norm_sub_uniformBoxCenter_le loPad hiPad NS i (by norm_num)
      (fun k ↦ by
        dsimp [loPad, hiPad, NS]
        fin_cases k <;> simp <;> norm_num) hξ
  have hradA : ∀ j, ∀ v ∈ cellA j, ‖v - centerA j‖ ≤ 1 / 20 :=
    fun j v hv ↦ norm_sub_uniformBoxCenter_le loA hiA NA j (by norm_num)
      (fun _ ↦ by simp [loA, hiA, NA]; norm_num) hv
  have hinner_sub : vanDerPolState ⊆ SPad := by
    intro ξ hξ; have hξm := (mem_vanDerPolState_iff ξ).mp hξ
    refine Set.mem_univ_pi.mpr fun k ↦ ?_
    have hk := hξm k
    dsimp [loPad, hiPad]
    fin_cases k <;> norm_num at hk ⊢ <;> constructor <;> linarith
  have hf_pad : IsDynamicsLipschitz SPad (fun _ ↦ vanDerPolAction)
      vanDerPolClampedDyn (7 / 5) (1 / 100) := by
    refine ⟨by norm_num, by norm_num, fun ξ hξ ξ' hξ' u _ u' _ ↦ ?_⟩
    have hξm := Set.mem_univ_pi.mp hξ
    have hξ'm := Set.mem_univ_pi.mp hξ'
    dsimp [loPad, hiPad] at hξm hξ'm
    have hξm0 := Set.mem_Icc.mp (hξm 0)
    have hξ'm0 := Set.mem_Icc.mp (hξ'm 0)
    have hξ'm1 := Set.mem_Icc.mp (hξ'm 1)
    norm_num [vanDerPolLo_apply, vanDerPolHi_apply] at hξm0 hξ'm0 hξ'm1
    exact (norm_clampBox_sub_le vanDerPolLo vanDerPolHi (vanDerPolDyn ξ u)
      (vanDerPolDyn ξ' u')).trans
      (vanDerPolDyn_box_lipschitz (Bx := 11 / 5) (Bv := 16 / 5) (Lfξ := 7 / 5)
        (by norm_num) (by norm_num) (by norm_num)
        (abs_le.mpr hξm0) (abs_le.mpr hξ'm0) (abs_le.mpr hξ'm1) u u')
  have hg_pad : IsRewardLipschitz SPad (fun _ ↦ vanDerPolAction) vanDerPolReward 11 0 := by
    refine ⟨by norm_num, le_rfl, fun ξ hξ ξ' hξ' u _ u' _ ↦ ?_⟩
    have hξm := Set.mem_univ_pi.mp hξ
    have hξ'm := Set.mem_univ_pi.mp hξ'
    dsimp [loPad, hiPad] at hξm hξ'm
    have hξm0 := Set.mem_Icc.mp (hξm 0)
    have hξm1 := Set.mem_Icc.mp (hξm 1)
    have hξ'm0 := Set.mem_Icc.mp (hξ'm 0)
    have hξ'm1 := Set.mem_Icc.mp (hξ'm 1)
    norm_num [vanDerPolLo_apply, vanDerPolHi_apply] at hξm0 hξm1 hξ'm0 hξ'm1
    have hd0 : |ξ 0 - ξ' 0| ≤ ‖ξ - ξ'‖ := by simpa using norm_le_pi_norm (ξ - ξ') 0
    have hd1 : |ξ 1 - ξ' 1| ≤ ‖ξ - ξ'‖ := by simpa using norm_le_pi_norm (ξ - ξ') 1
    have ha0 : |ξ' 0 + ξ 0| ≤ 22 / 5 := abs_le.mpr ⟨by linarith [hξm0.1, hξ'm0.1],
      by linarith [hξm0.2, hξ'm0.2]⟩
    have ha1 : |ξ' 1 + ξ 1| ≤ 32 / 5 := abs_le.mpr ⟨by linarith [hξm1.1, hξ'm1.1],
      by linarith [hξm1.2, hξ'm1.2]⟩
    have habs : |-(ξ 0 ^ 2 + ξ 1 ^ 2) - -(ξ' 0 ^ 2 + ξ' 1 ^ 2)| ≤
        |(ξ' 0 - ξ 0) * (ξ' 0 + ξ 0)| + |(ξ' 1 - ξ 1) * (ξ' 1 + ξ 1)| := by
      rw [show -(ξ 0 ^ 2 + ξ 1 ^ 2) - -(ξ' 0 ^ 2 + ξ' 1 ^ 2) =
        (ξ' 0 - ξ 0) * (ξ' 0 + ξ 0) + (ξ' 1 - ξ 1) * (ξ' 1 + ξ 1) by ring]
      exact abs_add_le _ _
    rw [abs_mul, abs_mul, abs_sub_comm (ξ' 0), abs_sub_comm (ξ' 1)] at habs
    have hm0 := mul_le_mul hd0 ha0 (abs_nonneg _) (norm_nonneg _)
    have hm1 := mul_le_mul hd1 ha1 (abs_nonneg _) (norm_nonneg _)
    change |-(ξ 0 ^ 2 + ξ 1 ^ 2) - -(ξ' 0 ^ 2 + ξ' 1 ^ 2)| ≤ 11 * ‖ξ - ξ'‖ + 0 * ‖u - u'‖
    linarith [norm_nonneg (ξ - ξ'), norm_nonneg (u - u')]
  have hinv_pad : ∀ ξ ∈ SPad, ∀ u ∈ vanDerPolAction, vanDerPolClampedDyn ξ u ∈ SPad :=
    fun ξ _ u _ ↦ hinner_sub (vanDerPolClampedDyn_mem_state ξ u)
  have halt := prop1_altSimulation hf_pad hcovPad hcenterPad hcenterA hsubA hradPad hradA
  have hreach_pad : ∀ i j,
      reachBall vanDerPolClampedDyn (7 / 5) (1 / 100) (11 / 200) (1 / 20)
        centerSPad centerA i j ⊆ SPad :=
    vdp_padded_reachBall_subset
      (fun i j ↦ vanDerPolClampedDyn_mem_state (centerSPad i) (centerA j)) (by norm_num)
  have hE : ∀ i, (E i).Nonempty := symEnabled_nonempty_of_invariant hreach_pad
  have hΔ : ∀ i, ∀ j ∈ E i, (Δ i j).Nonempty :=
    fun _ _ hj ↦ symTrans_nonempty_of_enabled (by norm_num) hcovPad hj
  let P : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![39551 / 1000000, 1]
  have hstein : ∃ P Q : Matrix (Fin 2) (Fin 2) ℝ, P.PosDef ∧ Q.PosDef ∧
      Matrix.steinLinearMap (lipTransitionMatrix (7 / 10) (7 / 5) (1 / 100) 0) P = Q := by
    refine ⟨P, Q, Matrix.PosDef.one, Matrix.PosDef.diagonal (fun i ↦ by
      fin_cases i <;> norm_num), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Q, Matrix.steinLinearMap_apply, Matrix.mul_apply, lipTransitionMatrix_apply,
        Fin.sum_univ_two]
    norm_num
  have hschur := isSchurStable_lipTransitionMatrix_of_stein hstein
  have hScomp : IsCompact SPad := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hAcomp : IsCompact vanDerPolAction := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hneA_set : vanDerPolAction.Nonempty :=
    ⟨0, (mem_vanDerPolAction_iff 0).mpr fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
  have hstep_cov := symTrans_step_cov_of_lipschitz hf_pad hcovPad
    (fun _ j _ _ ↦ hsubA j) hcenterPad hcenterA hradPad hradA
  have hact_cov := symEnabled_act_cov_of_const hsubSPad (fun _ _ ↦ rfl) hcovA
    (symEnabled_eq_univ_of_invariant hreach_pad)
  have hthm6 := repaired_thm6_stein_uniform_precision (by norm_num) (by norm_num) hScomp hAcomp
    (fun _ _ ↦ Set.Subset.rfl) hinv_pad (fun _ _ ↦ hneA_set) (fun _ _ ↦ hAcomp) hf_pad
    (isAdmissibleHausdorffLipschitz_const SPad vanDerPolAction) hg_pad hsubSPad
    (fun i ↦ isCompact_uniformBoxCell loPad hiPad NS i)
    (fun j ↦ isCompact_uniformBoxCell loA hiA NA j)
    (fun _ j _ _ ↦ hsubA j) hcenterPad hcenterA hradPad hradA hE hΔ hstep_cov hact_cov
    (by norm_num) (by norm_num) hstein
  classical
  let selectPad : (Fin 2 → ℝ) → (∀ k : Fin 2, Fin (NS k)) := fun ξ ↦
    if h : ξ ∈ SPad then (Set.mem_iUnion.mp (hcovPad ▸ h)).choose
    else fun k ↦ ⟨0, by fin_cases k <;> decide⟩
  have hselPad : ∀ ξ ∈ SPad, ξ ∈ cellSPad (selectPad ξ) := by
    intro ξ hξ; simp only [selectPad, hξ, ↓reduceDIte]
    exact (Set.mem_iUnion.mp (hcovPad ▸ hξ)).choose_spec
  obtain ⟨qStar, _, _, hsubopt⟩ := refinedController_suboptimality_bound
    (S := SPad) (A := vanDerPolAction) (cellState := cellSPad) (cellAction := cellA)
    (f := vanDerPolClampedDyn) (g := vanDerPolReward)
    (Lfξ := 7 / 5) (Lfv := 1 / 100) (Lgξ := 11) (Lgv := 0)
    (η := 11 / 200) (μ := 1 / 20) (γ := 7 / 10)
    (centerState := centerSPad) (centerAction := centerA)
    (by norm_num) (by norm_num) hScomp hAcomp hneA_set
    hf_pad hg_pad hsubSPad (fun i ↦ isCompact_uniformBoxCell loPad hiPad NS i)
    (fun j ↦ isCompact_uniformBoxCell loA hiA NA j) hsubA hcenterPad hcenterA hradPad hradA
    hE hΔ hstep_cov hact_cov (by norm_num) (by norm_num) hstein selectPad hselPad
  let α : ℕ → (Σ i : (∀ k : Fin 2, Fin (NS k)), {j // j ∈ E i}) → ℝ :=
    fun k _ ↦ 1 / ((k : ℝ) + 1)
  have hα₀ : ∀ k ij, 0 ≤ α k ij := fun k _ ↦ by positivity
  have hα₁ : ∀ k ij, α k ij ≤ 1 := fun k _ ↦ by
    dsimp [α]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hα_ns : ∀ ij, ¬ Summable (fun k ↦ α k ij) := fun _ ↦
    ProbabilityTheory.isRobbinsMonroStepSize_one_div_succ.not_summable
  let qMax : ℕ → (Σ i : (∀ k : Fin 2, Fin (NS k)), {j // j ∈ E i}) → ℝ :=
    Nat.rec (fun _ ↦ 0) (fun k prev ij ↦ (1 - α k ij) * prev ij + α k ij *
      ProbabilityTheory.ndMaxOptQBellmanOp E hE Δ hΔ
        (symRewardMax cellSPad cellA vanDerPolReward) (7 / 10) prev ij)
  let qMin : ℕ → (Σ i : (∀ k : Fin 2, Fin (NS k)), {j // j ∈ E i}) → ℝ :=
    Nat.rec (fun _ ↦ 0) (fun k prev ij ↦ (1 - α k ij) * prev ij + α k ij *
      ProbabilityTheory.ndMinOptQBellmanOp E hE Δ hΔ
        (symRewardMin cellSPad cellA vanDerPolReward) (7 / 10) prev ij)
  obtain ⟨hqMax_conv, hqMin_conv⟩ := alg3_symQLearning_det_tendsto SPad cellSPad cellA
    vanDerPolClampedDyn vanDerPolReward (7 / 5) (1 / 100) (11 / 200) (1 / 20)
    centerSPad centerA hE hΔ (γ := 7 / 10) (by norm_num) (by norm_num)
    (qMax := qMax) (qMin := qMin)
    (fun _ _ ↦ by dsimp [qMax, E, Δ]; simp only [add_zero])
    (fun _ _ ↦ by dsimp [qMin, E, Δ]; simp only [add_zero])
    hα₀ hα₁ hα₀ hα₁ hα_ns hα_ns (fun _ ↦ tendsto_const_nhds) (fun _ ↦ tendsto_const_nhds)
  refine ⟨halt, hschur, hE, hΔ, by norm_num, by norm_num, selectPad, qStar, qMax, qMin,
    hqMax_conv, hqMin_conv, hselPad, fun k i j ξ hξ v hv ↦ (hthm6.2.1 k i j).2 ξ hξ v hv |>.1,
    fun ξ₀ hξ₀ ↦ ?_⟩
  obtain ⟨_, _, _, hmem_cl, _, _, _, _, _, _⟩ := refinedController_closedLoop_bridge hf_pad
    hsubSPad hcenterPad hcenterA hsubA hradPad hradA selectPad hselPad
    (symMinGreedyPolicy SPad cellSPad cellA vanDerPolClampedDyn vanDerPolReward
      (7 / 5) (1 / 100) (11 / 200) (1 / 20) centerSPad centerA hE hΔ
      (γ := 7 / 10) (by norm_num) (by norm_num)) hξ₀
  have hwc := (refinedMinController_worstCase_guarantee (γ := 7 / 10)
    (by norm_num) (by norm_num) hScomp hAcomp
    hf_pad hg_pad hsubSPad (fun i ↦ isCompact_uniformBoxCell loPad hiPad NS i)
    (fun j ↦ isCompact_uniformBoxCell loA hiA NA j) hsubA hcenterPad hcenterA hradPad hradA
    hE hΔ selectPad hselPad hξ₀).1
  exact ⟨by simpa only [refinedMinController_def] using hmem_cl, hwc, (hsubopt ξ₀ hξ₀).1⟩

end EndToEndWitness

end Papers.arxiv_2406_01548

end
