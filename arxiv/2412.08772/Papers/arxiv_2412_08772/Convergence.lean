/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Getachew K. Befekadu, "On improving
   generalization in a class of learning problems with the method of small parameters for
   weakly-controlled optimal gradient systems", arXiv:2412.08772,
   https://arxiv.org/abs/2412.08772. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_08772.Perturbation
public import Papers.arxiv_2412_08772.Problem
public import Papers.arxiv_2412_08772.RegularPerturbationSensitivity
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Constructive Expansions, Loss Improvements, and Convergence Rates (`arXiv:2412.08772`, Section 2)

Formalizes the constructive regular-perturbation expansion, repaired training/validation loss
improvements, quadratic convergence rate, and suboptimality of the four-step decomposed algorithm
from Section 2 of Getachew K. Befekadu, *"On improving generalization in a class of learning
problems with the method of small parameters for weakly-controlled optimal gradient systems"*
(`arXiv:2412.08772`):

* Unconditional constructive regular-perturbation expansion proving `(Eq2.2)–(Eq2.7)` from a
  bounded unperturbed gradient trajectory (`proposition1_constructive_expansion`).
* First-order loss-improvement approximation `firstOrderLossImprovement` and repaired
  $\mathcal{O}(\epsilon^2)$ error bounds for training (`Eq2.8`) and validation (`Eq2.9`) losses.
* Quantitative and asymptotic $\mathcal{O}(\epsilon^2)$ convergence rates `J^ε[u^ε] - J^ε[u^0]`
  (`Eq2.10`) and suboptimality of `decomposedApproxParam`.

## Main declarations

* `Papers.arxiv_2412_08772.proposition1_constructive_expansion`: constructive Proposition 1
  (`Eq2.2`–`Eq2.7`).
* `Papers.arxiv_2412_08772.firstOrderLossImprovement`,
  `Papers.arxiv_2412_08772.firstOrderLossImprovement_def`,
  `Papers.arxiv_2412_08772.firstOrderLossImprovement_apply`,
  `Papers.arxiv_2412_08772.firstOrderLossImprovement_eq_empiricalLoss_sub`,
  `Papers.arxiv_2412_08772.empiricalLoss_sub_eq_firstOrderLossImprovement_add_O_sq`,
  `Papers.arxiv_2412_08772.trainingLoss_improvement_isBigO_sq`,
  `Papers.arxiv_2412_08772.validationLoss_improvement_isBigO_sq`: repaired loss improvements
  (`Eq2.8`, `Eq2.9`).
* `Papers.arxiv_2412_08772.proposition2_convergence_rate_le`,
  `Papers.arxiv_2412_08772.proposition2_convergence_rate_isBigO`,
  `Papers.arxiv_2412_08772.decomposedApproxParam_suboptimality`: constructive Proposition 2
  (`Eq2.10`) and decomposed algorithm suboptimality.

## Source correspondence

* Main compiled TeX source in `arXiv:2412.08772` (`\label{S2}`,
  `\label{Eq2.2}`–`\label{Eq2.10}`, Algorithm Steps 1–4, `arXiv:2412.08772`): all
  declarations in `Papers.arxiv_2412_08772`.

## Formalization Notes

* `\label{Eq2.8}` and `\label{Eq2.9}` omit the $+\,\mathcal{O}(\epsilon^2)$ error term from
  replacing $\theta^\epsilon(T)$ by $\theta^0(T) + \epsilon \theta^1(T)$; repaired in
  `empiricalLoss_sub_eq_firstOrderLossImprovement_add_O_sq`,
  `trainingLoss_improvement_isBigO_sq`, and `validationLoss_improvement_isBigO_sq`. See
  `Papers/arxiv_2412_08772/Counterexamples.lean`.
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology

namespace Papers.arxiv_2412_08772

section ConstructiveExpansionAndConvergence

/-- **Proposition 1 (constructive perturbation version):** Given a bounded unperturbed gradient
trajectory $\theta^0$ (`IsUnperturbedState`) strictly inside `Metric.ball 0 R₀` (`R₀ < R`),
`p0 := zerothCostate` satisfies `IsZerothCostate` (`Eq2.4` repaired), `u0 :=
zerothExtremalControl` satisfies `IsZerothExtremalControl` (`Eq2.5`), and for all small $|\epsilon|
\le \epsilon_0$ and every admissible control $u$, the unique `Metric.ball 0 R`-bounded controlled
trajectory $\theta^\epsilon_u$ satisfies uniform $\mathcal{O}(\epsilon)$ deviation, the
$\mathcal{O}(\epsilon^2)$ state expansion (`Eq2.7`), and the $\mathcal{O}(\epsilon^2)$ cost
expansion (`Eq2.2`). -/
theorem proposition1_constructive_expansion
    {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1 Z1Tilde : Fin m₁ → X × Y) (Φ : EuclideanSpace ℝ (Fin p) → ℝ)
    (U : Set ℝ) (T R₀ R : ℝ) (θ₀ : EuclideanSpace ℝ (Fin p))
    (hR₀ : 0 < R₀) (hR : R₀ < R) (hT : 0 ≤ T) (hUne : U.Nonempty) (hU : IsCompact U)
    (hJ1 : ContDiff ℝ 3 (empiricalLoss h loss Z1))
    (hJ1t : ContDiff ℝ 2 (empiricalLoss h loss Z1Tilde))
    (hΦ : ContDiff ℝ 2 Φ)
    (θ0 : ℝ → EuclideanSpace ℝ (Fin p))
    (hθ0 : IsUnperturbedState h loss Z1 θ₀ T θ0)
    (hθ0_bd : ∀ t ∈ Icc 0 T, ‖θ0 t‖ < R₀) :
    let hJ1_2 := hJ1.of_le (by norm_num)
    let p0 := zerothCostate h loss Z1 Φ T hT hJ1_2 θ0 hθ0.1
    let u0 := zerothExtremalControl h loss Z1Tilde U θ0 p0
    IsZerothCostate h loss Z1 Φ T θ0 p0 ∧
      IsZerothExtremalControl h loss Z1Tilde U T θ0 p0 u0 ∧
      ∃ (ε₀ C₁ C₂ C₃ : ℝ), 0 < ε₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
        ∀ (ε : ℝ), |ε| ≤ ε₀ → ∀ (u : ℝ → ℝ) (hu : IsAdmissibleControl U T u),
          ∃ (θ_u : ℝ → EuclideanSpace ℝ (Fin p)) (hu_bd : ∃ M_U, ∀ t ∈ Icc 0 T, |u t| ≤ M_U),
            IsControlledState h loss Z1 Z1Tilde ε θ₀ T u θ_u ∧
            (∀ t ∈ Icc 0 T, θ_u t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin p)) R) ∧
            let θ1_u := firstOrderState h loss Z1 Z1Tilde T hT hJ1_2 hJ1t θ0 hθ0.1 u hu.1 hu_bd
            (∀ t ∈ Icc 0 T, ‖θ_u t - θ0 t‖ ≤ C₁ * |ε|) ∧
            (∀ t ∈ Icc 0 T, ‖θ_u t - (θ0 t + ε • θ1_u t)‖ ≤ C₂ * ε ^ 2) ∧
            ‖θ_u T - approxOptimalParam θ0 θ1_u T ε‖ ≤ C₂ * ε ^ 2 ∧
            |costFunctional Φ T θ_u -
              (Φ (θ0 T) + ε * inner ℝ (gradient Φ (θ0 T)) (θ1_u T))| ≤ C₃ * ε ^ 2 ∧
            |costFunctional Φ T θ_u -
              (Φ (θ0 T) - ε * inner ℝ (p0 T) (θ1_u T))| ≤ C₃ * ε ^ 2 := by
  intro hJ1_2 p0 u0
  have hp0_sol := isZerothCostate_zerothCostate h loss Z1 Φ T hT hJ1_2 θ0 hθ0.1
  have hu0_sol := isZerothExtremalControl_zerothExtremalControl h loss Z1Tilde hUne hU hJ1t hθ0.1
    hp0_sol.1
  obtain ⟨M_U, hU_bd⟩ := hU.isBounded.subset_closedBall (0 : ℝ)
  have hU_abs : ∀ v ∈ U, |v| ≤ M_U := fun v hv ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hU_bd hv
  have hMU_nn : 0 ≤ M_U := by
    obtain ⟨v, hv⟩ := hUne
    exact (abs_nonneg v).trans (hU_abs v hv)
  have hf₀_c2 : ContDiff ℝ 2 (fun ϑ ↦ -gradient (empiricalLoss h loss Z1) ϑ) :=
    (contDiff_gradient (n := 2) hJ1).neg
  have hg_c1 : ContDiff ℝ 1 (gradSqField h loss Z1Tilde) :=
    contDiff_gradSqField h loss Z1Tilde (n := 1) hJ1t
  obtain ⟨ε₀, hε₀, hex⟩ := exists_bounded_controlledState h loss Z1 Z1Tilde U T R₀ R θ₀ θ0
    hR₀ hR hT hU hJ1 hJ1t hθ0.1 hθ0.2 hθ0_bd
  obtain ⟨C₁, C₂, C₃, hC1, hC2, hC3, hexp⟩ := Dynamics.exists_perturbed_expansion_constants
    (f₀ := fun ϑ ↦ -gradient (empiricalLoss h loss Z1) ϑ) (g := gradSqField h loss Z1Tilde)
    (Φ := Φ) (hR₀.trans hR) hf₀_c2 hg_c1 hΦ hT hMU_nn
  refine ⟨hp0_sol, hu0_sol, ε₀, C₁, C₂, C₃, hε₀, hC1, hC2, hC3, fun ε hε u hu ↦ ?_⟩
  obtain ⟨θ_u, hθu_state, hθu_ball, _⟩ := hex ε hε u hu
  have hu_bd : ∃ M_U, ∀ t ∈ Icc 0 T, |u t| ≤ M_U := ⟨M_U, fun t ht ↦ hU_abs (u t) (hu.2 t ht)⟩
  have hθ0_cb : ∀ t ∈ Icc 0 T, θ0 t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R :=
    fun t ht ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact (hθ0_bd t ht).le.trans hR.le
  have hbounds := hexp θ₀ θ0 hθ0.1 hθ0.2 hθ0_cb ε u hu.1
    (fun t ht ↦ hU_abs (u t) (hu.2 t ht)) θ_u hθu_state.1
    (fun t ht ↦ by simpa only [controlledDrift_apply] using hθu_state.2 t ht)
    (fun t ht ↦ Metric.ball_subset_closedBall (hθu_ball t ht))
  have hT_mem : T ∈ Icc 0 T := right_mem_Icc.mpr hT
  have hθ1_eq : EqOn
      (Dynamics.linearVarTraj (fun ϑ ↦ -gradient (empiricalLoss h loss Z1) ϑ)
        (gradSqField h loss Z1Tilde) θ0 u T hT (hf₀_c2.of_le one_le_two) hg_c1.continuous
        hθ0.1 hu.1 hu_bd)
      (firstOrderState h loss Z1 Z1Tilde T hT hJ1_2 hJ1t θ0 hθ0.1 u hu.1 hu_bd) (Icc 0 T) := by
    have hsol := isFirstOrderState_firstOrderState h loss Z1 Z1Tilde T hT hJ1_2 hJ1t θ0 hθ0.1 u
      hu.1 hu_bd
    refine (Dynamics.eqOn_linearVarTraj_of_eq_intervalIntegral hT (hf₀_c2.of_le one_le_two)
      hg_c1.continuous hθ0.1 hu.1 hu_bd hsol.1 fun t ht ↦ ?_).symm
    rw [hsol.2 t ht]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hdf : fderiv ℝ (fun ϑ ↦ -gradient (empiricalLoss h loss Z1) ϑ) (θ0 s) =
        -hessianLin (empiricalLoss h loss Z1) (θ0 s) :=
      ((contDiff_gradient (n := 1) hJ1_2).differentiable one_ne_zero (θ0 s)
        |>.hasFDerivAt.neg).fderiv
    rw [hdf, neg_apply]
  have hdev2 : ∀ t ∈ Icc 0 T,
      ‖θ_u t - (θ0 t + ε •
        firstOrderState h loss Z1 Z1Tilde T hT hJ1_2 hJ1t θ0 hθ0.1 u hu.1 hu_bd t)‖ ≤
        C₂ * ε ^ 2 := fun t ht ↦ by
    rw [← hθ1_eq ht]
    exact hbounds.2.1 t ht
  have hp0_T : p0 T = -gradient Φ (θ0 T) := isZerothCostate_terminal hT hp0_sol
  have hcost_grad : |costFunctional Φ T θ_u -
      (Φ (θ0 T) + ε * inner ℝ (gradient Φ (θ0 T))
        (firstOrderState h loss Z1 Z1Tilde T hT hJ1_2 hJ1t θ0 hθ0.1 u hu.1 hu_bd T))| ≤
      C₃ * ε ^ 2 := by
    have h0 := hbounds.2.2.1
    rw [Dynamics.linearAdjointTraj_terminal, hθ1_eq hT_mem] at h0
    simpa only [costFunctional_apply, inner_neg_left, mul_neg, sub_neg_eq_add] using h0
  have hcost_p0 : |costFunctional Φ T θ_u -
      (Φ (θ0 T) - ε * inner ℝ (p0 T)
        (firstOrderState h loss Z1 Z1Tilde T hT hJ1_2 hJ1t θ0 hθ0.1 u hu.1 hu_bd T))| ≤
      C₃ * ε ^ 2 := by
    rw [hp0_T, inner_neg_left, mul_neg, sub_neg_eq_add]
    exact hcost_grad
  refine ⟨θ_u, hu_bd, hθu_state, hθu_ball, hbounds.1, hdev2, hdev2 T hT_mem,
    hcost_grad, hcost_p0⟩

/-- First-order approximation to the empirical loss change
$\frac{1}{m}\sum_{i=1}^m (\ell(h_{\theta^0(T) + \epsilon \theta^1(T)}(x_i), y_i) -
\ell(h_{\theta^0(T)}(x_i), y_i))$. -/
@[expose] noncomputable def firstOrderLossImprovement {X Y : Type*} {p m : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z : Fin m → X × Y) (θ0 θ1 : ℝ → EuclideanSpace ℝ (Fin p)) (T ε : ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, (loss (h (θ0 T + ε • θ1 T) (Z i).1) (Z i).2 -
    loss (h (θ0 T) (Z i).1) (Z i).2)

/-- Definitional unfolding of `firstOrderLossImprovement`. -/
theorem firstOrderLossImprovement_def {X Y : Type*} {p m : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z : Fin m → X × Y) (θ0 θ1 : ℝ → EuclideanSpace ℝ (Fin p)) (T ε : ℝ) :
    firstOrderLossImprovement h loss Z θ0 θ1 T ε =
      (m : ℝ)⁻¹ * ∑ i : Fin m, (loss (h (θ0 T + ε • θ1 T) (Z i).1) (Z i).2 -
        loss (h (θ0 T) (Z i).1) (Z i).2) := rfl

/-- Evaluation formula for `firstOrderLossImprovement`. -/
@[simp, grind =]
theorem firstOrderLossImprovement_apply {X Y : Type*} {p m : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z : Fin m → X × Y) (θ0 θ1 : ℝ → EuclideanSpace ℝ (Fin p)) (T ε : ℝ) :
    firstOrderLossImprovement h loss Z θ0 θ1 T ε =
      (m : ℝ)⁻¹ * ∑ i : Fin m, (loss (h (θ0 T + ε • θ1 T) (Z i).1) (Z i).2 -
        loss (h (θ0 T) (Z i).1) (Z i).2) := rfl

/-- `firstOrderLossImprovement` equals `empiricalLoss h loss Z (θ0 T + ε • θ1 T) -
empiricalLoss h loss Z (θ0 T)`. -/
theorem firstOrderLossImprovement_eq_empiricalLoss_sub {X Y : Type*} {p m : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z : Fin m → X × Y) (θ0 θ1 : ℝ → EuclideanSpace ℝ (Fin p)) (T ε : ℝ) :
    firstOrderLossImprovement h loss Z θ0 θ1 T ε =
      empiricalLoss h loss Z (θ0 T + ε • θ1 T) - empiricalLoss h loss Z (θ0 T) := by
  simp only [firstOrderLossImprovement_apply, empiricalLoss_apply, Finset.sum_sub_distrib, mul_sub]

/-- **Repaired loss-improvement approximation (repaired `Eq2.8` / `Eq2.9`):** For any $C^1$
empirical loss $J_0(\cdot, Z)$ and any terminal state $\theta^\epsilon(T) = \theta^0(T) +
\epsilon \theta^1(T) + \mathcal{O}(\epsilon^2)$, replacing $\theta^\epsilon(T)$ by
$\theta^0(T) + \epsilon \theta^1(T)$ in $J_0(\theta^\epsilon(T), Z) - J_0(\theta^0(T), Z)$
incurs an $\mathcal{O}(\epsilon^2)$ remainder. -/
theorem empiricalLoss_sub_eq_firstOrderLossImprovement_add_O_sq {X Y : Type*} {p m : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z : Fin m → X × Y) (hJ : ContDiff ℝ 1 (empiricalLoss h loss Z))
    (θ0 θ1 : ℝ → EuclideanSpace ℝ (Fin p)) (θ_eps : ℝ → ℝ → EuclideanSpace ℝ (Fin p))
    {T ε₀ C : ℝ} (hε₀ : 0 < ε₀) (hC : 0 ≤ C)
    (h_exp : ∀ ε ∈ Icc 0 ε₀, ‖θ_eps ε T - (θ0 T + ε • θ1 T)‖ ≤ C * ε ^ 2) :
    (∃ K ≥ 0, ∀ ε ∈ Icc 0 ε₀,
      |(empiricalLoss h loss Z (θ_eps ε T) - empiricalLoss h loss Z (θ0 T)) -
        firstOrderLossImprovement h loss Z θ0 θ1 T ε| ≤ K * ε ^ 2) ∧
    (fun ε : ℝ ↦ (empiricalLoss h loss Z (θ_eps ε T) - empiricalLoss h loss Z (θ0 T)) -
      firstOrderLossImprovement h loss Z θ0 θ1 T ε) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  let R : ℝ := ‖θ0 T‖ + ε₀ * ‖θ1 T‖ + C * ε₀ ^ 2 + 1
  have hR : 0 < R := by positivity
  obtain ⟨L, hL⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin p)) R).exists_bound_of_continuousOn
      (hJ.continuous_fderiv one_ne_zero).continuousOn
  let K : ℝ := max L 0 * C
  have h_le : ∀ ε ∈ Icc 0 ε₀,
      |(empiricalLoss h loss Z (θ_eps ε T) - empiricalLoss h loss Z (θ0 T)) -
        firstOrderLossImprovement h loss Z θ0 θ1 T ε| ≤ K * ε ^ 2 := fun ε hε ↦ by
    rw [firstOrderLossImprovement_eq_empiricalLoss_sub]
    have hid : (empiricalLoss h loss Z (θ_eps ε T) - empiricalLoss h loss Z (θ0 T)) -
        (empiricalLoss h loss Z (θ0 T + ε • θ1 T) - empiricalLoss h loss Z (θ0 T)) =
        empiricalLoss h loss Z (θ_eps ε T) - empiricalLoss h loss Z (θ0 T + ε • θ1 T) := by ring
    rw [hid]
    have hmem1 : θ0 T + ε • θ1 T ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖θ0 T + ε • θ1 T‖ ≤ ‖θ0 T‖ + |ε| * ‖θ1 T‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
      rw [abs_of_nonneg hε.1] at h1
      nlinarith [norm_nonneg (θ1 T), hε.2, show 0 ≤ C * ε₀ ^ 2 + 1 by positivity]
    have hmem2 : θ_eps ε T ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖θ_eps ε T‖ ≤ ‖θ_eps ε T - (θ0 T + ε • θ1 T)‖ + ‖θ0 T + ε • θ1 T‖ := by
        simpa only [sub_add_cancel] using
          norm_add_le (θ_eps ε T - (θ0 T + ε • θ1 T)) (θ0 T + ε • θ1 T)
      have h2 : ‖θ0 T + ε • θ1 T‖ ≤ ‖θ0 T‖ + ε * ‖θ1 T‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε.1])
      have h3 : C * ε ^ 2 ≤ C * ε₀ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.1 hε.2 2) hC
      nlinarith [h_exp ε hε, norm_nonneg (θ1 T), hε.2]
    have hmv := (convex_closedBall (0 : EuclideanSpace ℝ (Fin p)) R)
      |>.norm_image_sub_le_of_norm_fderiv_le (C := max L 0)
        (fun z _ ↦ hJ.differentiable one_ne_zero z)
        (fun z hz ↦ (hL z hz).trans (le_max_left L 0)) hmem1 hmem2
    rw [Real.norm_eq_abs] at hmv
    exact hmv.trans ((mul_le_mul_of_nonneg_left (h_exp ε hε) (le_max_right L 0)).trans_eq (by ring))
  refine ⟨⟨K, by positivity, h_le⟩, Asymptotics.isBigO_iff.mpr ⟨K, ?_⟩⟩
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
  exact h_le ε ⟨hε.1.le, hε.2.le⟩

/-- Repaired training-loss improvement (`Eq2.8`):
$J_0(\theta^\epsilon(T), \mathcal{Z}^{(1)}) - J_0(\theta^0(T), \mathcal{Z}^{(1)}) =
\mathrm{firstOrderLossImprovement}(\mathcal{Z}^{(1)}) + \mathcal{O}(\epsilon^2)$. -/
theorem trainingLoss_improvement_isBigO_sq {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1 : Fin m₁ → X × Y) (hJ1 : ContDiff ℝ 1 (empiricalLoss h loss Z1))
    (θ0 θ1 : ℝ → EuclideanSpace ℝ (Fin p)) (θ_eps : ℝ → ℝ → EuclideanSpace ℝ (Fin p))
    {T ε₀ C : ℝ} (hε₀ : 0 < ε₀) (hC : 0 ≤ C)
    (h_exp : ∀ ε ∈ Icc 0 ε₀, ‖θ_eps ε T - (θ0 T + ε • θ1 T)‖ ≤ C * ε ^ 2) :
    (fun ε : ℝ ↦ (empiricalLoss h loss Z1 (θ_eps ε T) - empiricalLoss h loss Z1 (θ0 T)) -
      firstOrderLossImprovement h loss Z1 θ0 θ1 T ε) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) :=
  (empiricalLoss_sub_eq_firstOrderLossImprovement_add_O_sq h loss Z1 hJ1 θ0 θ1 θ_eps
    hε₀ hC h_exp).2

/-- Repaired validation-loss improvement (`Eq2.9`):
$J_0(\theta^\epsilon(T), \mathcal{Z}^{(2)}) - J_0(\theta^0(T), \mathcal{Z}^{(2)}) =
\mathrm{firstOrderLossImprovement}(\mathcal{Z}^{(2)}) + \mathcal{O}(\epsilon^2)$. -/
theorem validationLoss_improvement_isBigO_sq {X Y : Type*} {p m₂ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z2 : Fin m₂ → X × Y) (hJ2 : ContDiff ℝ 1 (empiricalLoss h loss Z2))
    (θ0 θ1 : ℝ → EuclideanSpace ℝ (Fin p)) (θ_eps : ℝ → ℝ → EuclideanSpace ℝ (Fin p))
    {T ε₀ C : ℝ} (hε₀ : 0 < ε₀) (hC : 0 ≤ C)
    (h_exp : ∀ ε ∈ Icc 0 ε₀, ‖θ_eps ε T - (θ0 T + ε • θ1 T)‖ ≤ C * ε ^ 2) :
    (fun ε : ℝ ↦ (empiricalLoss h loss Z2 (θ_eps ε T) - empiricalLoss h loss Z2 (θ0 T)) -
      firstOrderLossImprovement h loss Z2 θ0 θ1 T ε) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) :=
  (empiricalLoss_sub_eq_firstOrderLossImprovement_add_O_sq h loss Z2 hJ2 θ0 θ1 θ_eps
    hε₀ hC h_exp).2

/-- **Proposition 2 (quantitative $\mathcal{O}(\epsilon^2)$ convergence rate):** Given an
unperturbed trajectory $\theta^0$ strictly inside `Metric.ball 0 R₀` (`R₀ < R`), the zeroth-order
extremal control $u^0$ achieves cost $J^\epsilon[u^0]$ within $C \epsilon^2$ of both the infimal
attainable cost and any $\epsilon$-optimal control trajectory $(u^\epsilon, \theta^\epsilon)$
for all $0 \le \epsilon \le \epsilon_0$. -/
theorem proposition2_convergence_rate_le
    {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1 Z1Tilde : Fin m₁ → X × Y) (Φ : EuclideanSpace ℝ (Fin p) → ℝ)
    (U : Set ℝ) (T R₀ R : ℝ) (θ₀ : EuclideanSpace ℝ (Fin p))
    (hR₀ : 0 < R₀) (hR : R₀ < R) (hT : 0 ≤ T) (hUne : U.Nonempty) (hU : IsCompact U)
    (hJ1 : ContDiff ℝ 3 (empiricalLoss h loss Z1))
    (hJ1t : ContDiff ℝ 2 (empiricalLoss h loss Z1Tilde))
    (hΦ : ContDiff ℝ 2 Φ)
    (θ0 : ℝ → EuclideanSpace ℝ (Fin p))
    (hθ0 : IsUnperturbedState h loss Z1 θ₀ T θ0)
    (hθ0_bd : ∀ t ∈ Icc 0 T, ‖θ0 t‖ < R₀) :
    let hJ1_2 := hJ1.of_le (by norm_num)
    let p0 := zerothCostate h loss Z1 Φ T hT hJ1_2 θ0 hθ0.1
    let u0 := zerothExtremalControl h loss Z1Tilde U θ0 p0
    ∃ (ε₀ C : ℝ), 0 < ε₀ ∧ 0 ≤ C ∧
      ∀ ε ∈ Icc 0 ε₀,
        ∃ θ_u0 : ℝ → EuclideanSpace ℝ (Fin p),
          IsControlledState h loss Z1 Z1Tilde ε θ₀ T u0 θ_u0 ∧
          (∀ t ∈ Icc 0 T, θ_u0 t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin p)) R) ∧
          |sInf (Dynamics.perturbedTerminalCostSet
            (fun ϑ ↦ -gradient (empiricalLoss h loss Z1) ϑ)
            (gradSqField h loss Z1Tilde) Φ U R T θ₀ ε) - costFunctional Φ T θ_u0| ≤ C * ε ^ 2 ∧
          ∀ (u_opt : ℝ → ℝ) (θ_opt : ℝ → EuclideanSpace ℝ (Fin p)),
            IsOptimalControl h loss Z1 Z1Tilde Φ U T R ε θ₀ u_opt θ_opt →
            0 ≤ costFunctional Φ T θ_u0 - costFunctional Φ T θ_opt ∧
            costFunctional Φ T θ_u0 - costFunctional Φ T θ_opt ≤ C * ε ^ 2 := by
  intro hJ1_2 p0 u0
  have hp0_sol := isZerothCostate_zerothCostate h loss Z1 Φ T hT hJ1_2 θ0 hθ0.1
  have hu0_sol := isZerothExtremalControl_zerothExtremalControl h loss Z1Tilde hUne hU hJ1t hθ0.1
    hp0_sol.1
  obtain ⟨M_U, hU_bd⟩ := hU.isBounded.subset_closedBall (0 : ℝ)
  have hU_abs : ∀ v ∈ U, |v| ≤ M_U := fun v hv ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hU_bd hv
  have hMU_nn : 0 ≤ M_U := by
    obtain ⟨v, hv⟩ := hUne
    exact (abs_nonneg v).trans (hU_abs v hv)
  have hf₀_c2 : ContDiff ℝ 2 (fun ϑ ↦ -gradient (empiricalLoss h loss Z1) ϑ) :=
    (contDiff_gradient (n := 2) hJ1).neg
  have hg_c1 : ContDiff ℝ 1 (gradSqField h loss Z1Tilde) :=
    contDiff_gradSqField h loss Z1Tilde (n := 1) hJ1t
  have hu0_max : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ v ∈ U,
      v * inner ℝ (Dynamics.linearAdjointTraj (fun ϑ ↦ -gradient (empiricalLoss h loss Z1) ϑ)
          Φ θ0 T hT (hf₀_c2.of_le one_le_two) hθ0.1 t)
        (gradSqField h loss Z1Tilde (θ0 t)) ≤
      u0 t * inner ℝ (Dynamics.linearAdjointTraj (fun ϑ ↦ -gradient (empiricalLoss h loss Z1) ϑ)
          Φ θ0 T hT (hf₀_c2.of_le one_le_two) hθ0.1 t)
        (gradSqField h loss Z1Tilde (θ0 t)) :=
    (isZerothExtremalControl_iff_mul_inner h loss Z1Tilde U T θ0 p0 u0).mp hu0_sol |>.2
  obtain ⟨ε₁, hε₁, hex⟩ := exists_bounded_controlledState h loss Z1 Z1Tilde U T R₀ R θ₀ θ0
    hR₀ hR hT hU hJ1 hJ1t hθ0.1 hθ0.2 hθ0_bd
  obtain ⟨ε₂, C_inf, hε₂, hC_inf, habs⟩ := Dynamics.abs_optimalCost_sub_zerothControlCost_le
    (f₀ := fun ϑ ↦ -gradient (empiricalLoss h loss Z1) ϑ) (g := gradSqField h loss Z1Tilde)
    (Φ := Φ) hR₀ hR hT hMU_nn hf₀_c2 hg_c1 hΦ hU_abs θ₀ θ0 hθ0.1 hθ0.2 hθ0_bd u0
    hu0_sol.1.1 hu0_sol.1.2 hu0_max
  obtain ⟨C_sub, hC_sub, hsub⟩ := Dynamics.zerothControlCost_sub_le
    (f₀ := fun ϑ ↦ -gradient (empiricalLoss h loss Z1) ϑ) (g := gradSqField h loss Z1Tilde)
    (Φ := Φ) hR₀ hR hT hMU_nn hf₀_c2 hg_c1 hΦ hU_abs θ₀ θ0 hθ0.1 hθ0.2 hθ0_bd u0
    hu0_sol.1.1 hu0_sol.1.2 hu0_max
  refine ⟨min ε₁ ε₂, max C_inf C_sub, lt_min hε₁ hε₂, by positivity, fun ε hε ↦ ?_⟩
  have hε_abs : |ε| ≤ ε₁ := by rw [abs_of_nonneg hε.1]; exact hε.2.trans (min_le_left _ _)
  obtain ⟨θ_u0, hθu0_state, hθu0_ball, _⟩ := hex ε hε_abs u0 hu0_sol.1
  have hθu0_int : ∀ t ∈ Icc 0 T, θ_u0 t = θ₀ + ∫ s in (0 : ℝ)..t,
      (-gradient (empiricalLoss h loss Z1) (θ_u0 s) +
        (ε * u0 s) • gradSqField h loss Z1Tilde (θ_u0 s)) :=
    fun t ht ↦ by simpa only [controlledDrift_apply] using hθu0_state.2 t ht
  have h_inf := habs ε hε.1 (hε.2.trans (min_le_right _ _)) θ_u0 hθu0_state.1 hθu0_ball hθu0_int
  refine ⟨θ_u0, hθu0_state, hθu0_ball, h_inf.trans (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (sq_nonneg ε)), fun u_opt θ_opt hopt ↦ ?_⟩
  refine ⟨sub_nonneg.mpr (hopt.2.2.2 u0 θ_u0 hu0_sol.1 hθu0_state hθu0_ball), ?_⟩
  have hθopt_int : ∀ t ∈ Icc 0 T, θ_opt t = θ₀ + ∫ s in (0 : ℝ)..t,
      (-gradient (empiricalLoss h loss Z1) (θ_opt s) +
        (ε * u_opt s) • gradSqField h loss Z1Tilde (θ_opt s)) :=
    fun t ht ↦ by simpa only [controlledDrift_apply] using hopt.2.1.2 t ht
  exact (hsub ε hε.1 θ_u0 hθu0_state.1 hθu0_ball hθu0_int u_opt θ_opt hopt.1.1 hopt.1.2
    hopt.2.1.1 hopt.2.2.1 hθopt_int).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (sq_nonneg ε))

/-- **Proposition 2 (asymptotic $\mathcal{O}(\epsilon^2)$ convergence rate):** Under the
constructive assumptions of `proposition2_convergence_rate_le`, the zeroth-order extremal control
`u0` yields exact $\mathcal{O}(\epsilon^2)$ convergence $J^\epsilon[u^\epsilon] -
J^\epsilon[u^0] = \mathcal{O}(\epsilon^2)$ as $\epsilon \to 0^+$. -/
theorem proposition2_convergence_rate_isBigO
    {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1 Z1Tilde : Fin m₁ → X × Y) (Φ : EuclideanSpace ℝ (Fin p) → ℝ)
    (U : Set ℝ) (T R₀ R : ℝ) (θ₀ : EuclideanSpace ℝ (Fin p))
    (hR₀ : 0 < R₀) (hR : R₀ < R) (hT : 0 ≤ T) (hUne : U.Nonempty) (hU : IsCompact U)
    (hJ1 : ContDiff ℝ 3 (empiricalLoss h loss Z1))
    (hJ1t : ContDiff ℝ 2 (empiricalLoss h loss Z1Tilde))
    (hΦ : ContDiff ℝ 2 Φ)
    (θ0 : ℝ → EuclideanSpace ℝ (Fin p))
    (hθ0 : IsUnperturbedState h loss Z1 θ₀ T θ0)
    (hθ0_bd : ∀ t ∈ Icc 0 T, ‖θ0 t‖ < R₀) :
    let hJ1_2 := hJ1.of_le (by norm_num)
    let p0 := zerothCostate h loss Z1 Φ T hT hJ1_2 θ0 hθ0.1
    let u0 := zerothExtremalControl h loss Z1Tilde U θ0 p0
    ∃ (ε₀ : ℝ) (θ_u0_eps : ℝ → ℝ → EuclideanSpace ℝ (Fin p)), 0 < ε₀ ∧
      (∀ ε ∈ Icc 0 ε₀, IsControlledState h loss Z1 Z1Tilde ε θ₀ T u0 (θ_u0_eps ε) ∧
        ∀ t ∈ Icc 0 T, θ_u0_eps ε t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin p)) R) ∧
      (fun ε : ℝ ↦ sInf (Dynamics.perturbedTerminalCostSet
        (fun ϑ ↦ -gradient (empiricalLoss h loss Z1) ϑ)
        (gradSqField h loss Z1Tilde) Φ U R T θ₀ ε) - costFunctional Φ T (θ_u0_eps ε))
        =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) ∧
      ∀ (u_opt : ℝ → ℝ → ℝ) (θ_opt : ℝ → ℝ → EuclideanSpace ℝ (Fin p)),
        (∀ ε ∈ Ioo 0 ε₀, IsOptimalControl h loss Z1 Z1Tilde Φ U T R ε θ₀ (u_opt ε) (θ_opt ε)) →
        (fun ε : ℝ ↦ costFunctional Φ T (θ_opt ε) - costFunctional Φ T (θ_u0_eps ε))
          =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  classical
  intro hJ1_2 p0 u0
  obtain ⟨ε₀, C, hε₀, _, hprop⟩ := proposition2_convergence_rate_le h loss Z1 Z1Tilde Φ U T R₀ R
    θ₀ hR₀ hR hT hUne hU hJ1 hJ1t hΦ θ0 hθ0 hθ0_bd
  let θ_u0_eps : ℝ → ℝ → EuclideanSpace ℝ (Fin p) := fun ε ↦
    if hε : ε ∈ Icc 0 ε₀ then (hprop ε hε).choose else θ0
  have hspec : ∀ ε (hε : ε ∈ Icc 0 ε₀),
      IsControlledState h loss Z1 Z1Tilde ε θ₀ T u0 (θ_u0_eps ε) ∧
      (∀ t ∈ Icc 0 T, θ_u0_eps ε t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin p)) R) ∧
      |sInf (Dynamics.perturbedTerminalCostSet
        (fun ϑ ↦ -gradient (empiricalLoss h loss Z1) ϑ)
        (gradSqField h loss Z1Tilde) Φ U R T θ₀ ε) - costFunctional Φ T (θ_u0_eps ε)| ≤ C * ε ^ 2 ∧
      ∀ (u_opt : ℝ → ℝ) (θ_opt : ℝ → EuclideanSpace ℝ (Fin p)),
        IsOptimalControl h loss Z1 Z1Tilde Φ U T R ε θ₀ u_opt θ_opt →
        0 ≤ costFunctional Φ T (θ_u0_eps ε) - costFunctional Φ T θ_opt ∧
        costFunctional Φ T (θ_u0_eps ε) - costFunctional Φ T θ_opt ≤ C * ε ^ 2 := fun ε hε ↦ by
    simpa only [θ_u0_eps, hε, ↓reduceDIte] using (hprop ε hε).choose_spec
  refine ⟨ε₀, θ_u0_eps, hε₀, fun ε hε ↦ ⟨(hspec ε hε).1, (hspec ε hε).2.1⟩, ?_, ?_⟩
  · refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
    exact (hspec ε ⟨hε.1.le, hε.2.le⟩).2.2.1
  · intro u_opt θ_opt hopt
    refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε), abs_sub_comm]
    have hbd := (hspec ε ⟨hε.1.le, hε.2.le⟩).2.2.2 (u_opt ε) (θ_opt ε) (hopt ε hε)
    rw [abs_of_nonneg hbd.1]
    exact hbd.2

/-- **Optimality of the four-step decomposed algorithm:** Under the constructive hypotheses of
`proposition1_constructive_expansion`, evaluating the validation objective $\Phi$ at the output
`decomposedApproxParam` $\theta^0(T) + \epsilon \theta^1(T)$ approximates both the infimal
attainable cost and any $\epsilon$-optimal trajectory cost to order $\mathcal{O}(\epsilon^2)$. -/
theorem decomposedApproxParam_suboptimality
    {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1 Z1Tilde : Fin m₁ → X × Y) (Φ : EuclideanSpace ℝ (Fin p) → ℝ)
    (U : Set ℝ) (T R₀ R : ℝ) (θ₀ : EuclideanSpace ℝ (Fin p))
    (hR₀ : 0 < R₀) (hR : R₀ < R) (hT : 0 ≤ T) (hUne : U.Nonempty) (hU : IsCompact U)
    (hJ1 : ContDiff ℝ 3 (empiricalLoss h loss Z1))
    (hJ1t : ContDiff ℝ 2 (empiricalLoss h loss Z1Tilde))
    (hΦ : ContDiff ℝ 2 Φ)
    (θ0 : ℝ → EuclideanSpace ℝ (Fin p))
    (hθ0 : IsUnperturbedState h loss Z1 θ₀ T θ0)
    (hθ0_bd : ∀ t ∈ Icc 0 T, ‖θ0 t‖ < R₀) :
    let hJ1_2 := hJ1.of_le (by norm_num)
    ∃ (ε₀ C : ℝ), 0 < ε₀ ∧ 0 ≤ C ∧
      ∀ ε ∈ Icc 0 ε₀,
        let θ_alg := decomposedApproxParam h loss Z1 Z1Tilde Φ U hUne hU T hT hJ1_2 hJ1t θ0
          hθ0.1 ε
        |sInf (Dynamics.perturbedTerminalCostSet
          (fun ϑ ↦ -gradient (empiricalLoss h loss Z1) ϑ)
          (gradSqField h loss Z1Tilde) Φ U R T θ₀ ε) - Φ θ_alg| ≤ C * ε ^ 2 ∧
        ∀ (u_opt : ℝ → ℝ) (θ_opt : ℝ → EuclideanSpace ℝ (Fin p)),
          IsOptimalControl h loss Z1 Z1Tilde Φ U T R ε θ₀ u_opt θ_opt →
          |costFunctional Φ T θ_opt - Φ θ_alg| ≤ C * ε ^ 2 := by
  intro hJ1_2
  obtain ⟨hp0, hu0, ε₁, C₁, C₂, C₃, hε₁, _, hC2, hC3, hexp1⟩ := proposition1_constructive_expansion
    h loss Z1 Z1Tilde Φ U T R₀ R θ₀ hR₀ hR hT hUne hU hJ1 hJ1t hΦ θ0 hθ0 hθ0_bd
  obtain ⟨ε₂, C_p2, hε₂, hCp2, hprop2⟩ := proposition2_convergence_rate_le h loss Z1 Z1Tilde Φ U T
    R₀ R θ₀ hR₀ hR hT hUne hU hJ1 hJ1t hΦ θ0 hθ0 hθ0_bd
  let p0 := zerothCostate h loss Z1 Φ T hT hJ1_2 θ0 hθ0.1
  let u0 := zerothExtremalControl h loss Z1Tilde U θ0 p0
  obtain ⟨M_U, hU_bd⟩ := hU.isBounded.subset_closedBall (0 : ℝ)
  have hu0_bd : ∃ M, ∀ t ∈ Icc 0 T, |u0 t| ≤ M := ⟨M_U, fun t _ ↦ by
    have hmem := hU_bd (zerothExtremalControl_mem h loss Z1Tilde hUne hU θ0 p0 t)
    rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem⟩
  let θ1_u0 := firstOrderState h loss Z1 Z1Tilde T hT hJ1_2 hJ1t θ0 hθ0.1 u0 hu0.1.1 hu0_bd
  let ε₀ : ℝ := min ε₁ ε₂
  let RΦ : ℝ := R + ε₀ * ‖θ1_u0 T‖ + 1
  obtain ⟨LΦ, hLΦ⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin p)) RΦ).exists_bound_of_continuousOn
      ((contDiff_gradient (n := 1) hΦ).continuous_fderiv one_ne_zero).continuousOn
  have hgrad_lip : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) RΦ,
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) RΦ,
      ‖gradient Φ x - gradient Φ y‖ ≤ max LΦ 0 * ‖x - y‖ := fun x hx y hy ↦
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin p)) RΦ).norm_image_sub_le_of_norm_fderiv_le
      (C := max LΦ 0) (fun z _ ↦ (contDiff_gradient (n := 1) hΦ).differentiable one_ne_zero z)
      (fun z hz ↦ (hLΦ z hz).trans (le_max_left LΦ 0)) hy hx
  let K_alg : ℝ := max LΦ 0 * ‖θ1_u0 T‖ ^ 2
  refine ⟨ε₀, C_p2 + C₃ + K_alg, lt_min hε₁ hε₂, by positivity, fun ε hε ↦ ?_⟩
  have hε₁_le : |ε| ≤ ε₁ := by rw [abs_of_nonneg hε.1]; exact hε.2.trans (min_le_left _ _)
  have hε₂_mem : ε ∈ Icc 0 ε₂ := ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
  obtain ⟨θ_u, hu_bd', hθu_st, hθu_b, _, _, _, hθu_cost, _⟩ := hexp1 ε hε₁_le u0 hu0.1
  obtain ⟨θ_u0, hθu0_st, hθu0_b, h_inf_u0, h_opt_u0⟩ := hprop2 ε hε₂_mem
  have hθ_eq : EqOn θ_u θ_u0 (Icc 0 T) :=
    eqOn_of_isControlledState hT (hR₀.trans hR) hJ1_2 hJ1t hu0.1.1 hu_bd' hθu_st hθu0_st
      (fun t ht ↦ Metric.ball_subset_closedBall (hθu_b t ht))
      (fun t ht ↦ Metric.ball_subset_closedBall (hθu0_b t ht))
  have hcost_eq : costFunctional Φ T θ_u = costFunctional Φ T θ_u0 := by
    simp only [costFunctional_apply, hθ_eq (right_mem_Icc.mpr hT)]
  have hmem0 : θ0 T ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) RΦ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [hθ0_bd T (right_mem_Icc.mpr hT), hR, show 0 ≤ ε₀ * ‖θ1_u0 T‖ + 1 by positivity]
  have hmem1 : θ0 T + ε • θ1_u0 T ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) RΦ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖θ0 T + ε • θ1_u0 T‖ ≤ ‖θ0 T‖ + ε * ‖θ1_u0 T‖ :=
      (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε.1])
    nlinarith [hθ0_bd T (right_mem_Icc.mpr hT), hR, hε.2, norm_nonneg (θ1_u0 T)]
  have htay : |Φ (θ0 T + ε • θ1_u0 T) - (Φ (θ0 T) + ε * inner ℝ (gradient Φ (θ0 T)) (θ1_u0 T))| ≤
      K_alg * ε ^ 2 := by
    have hb := Dynamics.abs_sub_inner_gradient_le_of_lipschitzOn_gradient
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin p)) RΦ) hΦ hgrad_lip (θ0 T) hmem0
      (θ0 T + ε • θ1_u0 T) hmem1
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hε.1, mul_pow,
      ← mul_assoc, inner_smul_right, sub_sub] at hb
    refine hb.trans_eq ?_
    dsimp only [K_alg]; ring
  have halg_eq : decomposedApproxParam h loss Z1 Z1Tilde Φ U hUne hU T hT hJ1_2 hJ1t θ0 hθ0.1 ε =
      θ0 T + ε • θ1_u0 T := by
    rw [decomposedApproxParam_eq h loss Z1 Z1Tilde Φ U hUne hU T hT hJ1_2 hJ1t θ0 hθ0.1 ε
      hu0.1.1 hu0_bd, approxOptimalParam_apply]
  have h_u0_alg : |costFunctional Φ T θ_u0 - Φ (θ0 T + ε • θ1_u0 T)| ≤ (C₃ + K_alg) * ε ^ 2 := by
    rw [← hcost_eq]
    have hid : costFunctional Φ T θ_u - Φ (θ0 T + ε • θ1_u0 T) =
        (costFunctional Φ T θ_u - (Φ (θ0 T) + ε * inner ℝ (gradient Φ (θ0 T)) (θ1_u0 T))) -
          (Φ (θ0 T + ε • θ1_u0 T) - (Φ (θ0 T) + ε * inner ℝ (gradient Φ (θ0 T)) (θ1_u0 T))) := by
      ring
    rw [hid]
    exact (abs_sub _ _).trans (by linarith [hθu_cost, htay])
  rw [halg_eq]
  refine ⟨?_, fun u_opt θ_opt hopt ↦ ?_⟩
  · have hid : sInf (Dynamics.perturbedTerminalCostSet
        (fun ϑ ↦ -gradient (empiricalLoss h loss Z1) ϑ)
        (gradSqField h loss Z1Tilde) Φ U R T θ₀ ε) - Φ (θ0 T + ε • θ1_u0 T) =
        (sInf (Dynamics.perturbedTerminalCostSet
          (fun ϑ ↦ -gradient (empiricalLoss h loss Z1) ϑ)
          (gradSqField h loss Z1Tilde) Φ U R T θ₀ ε) - costFunctional Φ T θ_u0) +
          (costFunctional Φ T θ_u0 - Φ (θ0 T + ε • θ1_u0 T)) := by ring
    rw [hid]
    exact (abs_add_le _ _).trans (by linarith [h_inf_u0, h_u0_alg])
  · have hopt_bd := h_opt_u0 u_opt θ_opt hopt
    have hopt_abs : |costFunctional Φ T θ_opt - costFunctional Φ T θ_u0| ≤ C_p2 * ε ^ 2 := by
      rw [abs_sub_comm, abs_of_nonneg hopt_bd.1]; exact hopt_bd.2
    have hid : costFunctional Φ T θ_opt - Φ (θ0 T + ε • θ1_u0 T) =
        (costFunctional Φ T θ_opt - costFunctional Φ T θ_u0) +
          (costFunctional Φ T θ_u0 - Φ (θ0 T + ε • θ1_u0 T)) := by ring
    rw [hid]
    exact (abs_add_le _ _).trans (by linarith [hopt_abs, h_u0_alg])

end ConstructiveExpansionAndConvergence

end Papers.arxiv_2412_08772
