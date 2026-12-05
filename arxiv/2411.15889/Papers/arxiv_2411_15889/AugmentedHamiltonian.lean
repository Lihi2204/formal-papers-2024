module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Getachew K. Befekadu, "Further extensions
   on the successive approximation method for hierarchical optimal control problems and its
   application to learning", arXiv:2411.15889 (v1), https://arxiv.org/abs/2411.15889. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2411_15889.ProblemStatement

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Modified Successive Approximation via Augmented Hamiltonians

This module formalizes under standard Lean axioms the modified successive approximation method
of Getachew K. Befekadu, *"Further extensions on the successive approximation method for
hierarchical optimal control problems and its application to learning"*, `arXiv:2411.15889v1`:
augmented Pontryagin Hamiltonians for the follower and the leader, exact reduction to the
un-augmented Hamiltonians when the augmentation weights vanish, quadratic completion of squares
along nominal state trajectories, strong-convexity regularization of the singular leader
subproblem, Euclidean metric projection onto nonempty closed convex control sets and unique
pointwise auxiliary minimizers, fixed-point optimality equivalence with Pontryagin variational
inequalities, classical versus augmented control updates, and a Hilbert-space contraction theorem
proving geometric convergence of the augmented follower sweep on $L^2([0, 1])$ at
$\gamma_2 = 3 / 4 \in [0, 1)$ on a linear-quadratic control problem whose un-augmented sweep
($\gamma_2 = 0$) diverges exponentially.

## Main declarations

* `Papers.«arxiv-2411.15889».augFollowerHamiltonian`,
  `Papers.«arxiv-2411.15889».augLeaderHamiltonian`,
  `Papers.«arxiv-2411.15889».augFollowerHamiltonian_eq_explicit`,
  `Papers.«arxiv-2411.15889».augLeaderHamiltonian_eq_explicit`,
  `Papers.«arxiv-2411.15889».followerHamiltonian_le_augFollowerHamiltonian`,
  `Papers.«arxiv-2411.15889».leaderHamiltonian_le_augLeaderHamiltonian`,
  `Papers.«arxiv-2411.15889».augFollowerHamiltonian_zero`,
  `Papers.«arxiv-2411.15889».augLeaderHamiltonian_zero`,
  `Papers.«arxiv-2411.15889».isMinOn_augFollowerHamiltonian_zero_iff`,
  `Papers.«arxiv-2411.15889».isMinOn_augLeaderHamiltonian_zero_iff`.
* `Papers.«arxiv-2411.15889».augFollowerTarget`, `Papers.«arxiv-2411.15889».augLeaderTarget`,
  `Papers.«arxiv-2411.15889».augFollowerHamiltonian_complete_sq`,
  `Papers.«arxiv-2411.15889».augLeaderHamiltonian_complete_sq`,
  `Papers.«arxiv-2411.15889».augLeaderHamiltonian_regularizes_unbounded_subproblem`,
  `Papers.«arxiv-2411.15889».existsUnique_norm_eq_iInf_of_complete_convex`,
  `Papers.«arxiv-2411.15889».euclideanProj`,
  `Papers.«arxiv-2411.15889».lipschitzWith_euclideanProj`,
  `Papers.«arxiv-2411.15889».isMinOn_augFollowerHamiltonian_iff_eq_euclideanProj`,
  `Papers.«arxiv-2411.15889».isMinOn_augLeaderHamiltonian_iff_eq_euclideanProj`,
  `Papers.«arxiv-2411.15889».isMinOn_augFollowerHamiltonian_self_iff`,
  `Papers.«arxiv-2411.15889».isMinOn_augLeaderHamiltonian_self_iff`.
* `Papers.«arxiv-2411.15889».algoOFollowerStep`, `Papers.«arxiv-2411.15889».algoOLeaderStep`,
  `Papers.«arxiv-2411.15889».algo1FollowerControlUpdate`,
  `Papers.«arxiv-2411.15889».algo1LeaderControlUpdate`,
  `Papers.«arxiv-2411.15889».isAdmissibleControl_algo1FollowerControlUpdate`,
  `Papers.«arxiv-2411.15889».isAdmissibleControl_algo1LeaderControlUpdate`,
  `Papers.«arxiv-2411.15889».lqFollowerState`, `Papers.«arxiv-2411.15889».lqFollowerCostate`,
  `Papers.«arxiv-2411.15889».lqUnaugFollowerSweep`, `Papers.«arxiv-2411.15889».lqFollowerEigenmode`,
  `Papers.«arxiv-2411.15889».lqVolterraCLM`, `Papers.«arxiv-2411.15889».lqAugFollowerSweepL2`,
  `Papers.«arxiv-2411.15889».augmented_follower_converges_where_unaugmented_diverges`.

## Source correspondence

* Section 3.1 (`\label{S3.1}`, `\label{S3.1.1}`, `\label{S3.1.2}`), `\label{Eq3.1}`–`\label{Eq3.6}`,
  Remark 2 (`\label{R2}`), `ALGORITHM - 1`, and Appendix `ALGORITHM - O`.
-/

public section

open Bornology Filter Function InnerProductSpace MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2411_15889

local notation "Euc[" p "]" => EuclideanSpace ℝ (Fin p)

/-! ### Augmented Pontryagin Hamiltonians and vanishing-weight reduction -/

section AugmentedHamiltonians
variable {p : ℕ}
/-- Augmented Pontryagin Hamiltonian $\tilde{H}_2$ for the follower's control update, penalizing
squared deviations of the costate and state gradients of `followerHamiltonian` from `(θBar, v₂Bar)`
with weight `γ₂ / 2`. -/
noncomputable def augFollowerHamiltonian (J₀ : Euc[p] → ℝ) (α β γ₂ : ℝ) (Ω₁ Ω₂ : Set ℝ)
    (u₁ : ℝ → Euc[p]) (t : ℝ) (θ p₂ θBar v₂Bar v₂ : Euc[p]) : ℝ :=
  followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t θ p₂ v₂ +
    (γ₂ / 2) * ‖gradient (fun q ↦ followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t θ q v₂) p₂ -
      gradient (fun q ↦ followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t θBar q v₂Bar) p₂‖ ^ 2 +
    (γ₂ / 2) * ‖gradient (fun x ↦ followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t x p₂ v₂) θ -
      gradient (fun x ↦ followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t x p₂ v₂Bar) θBar‖ ^ 2
theorem augFollowerHamiltonian_def (J₀ : Euc[p] → ℝ) (α β γ₂ : ℝ) (Ω₁ Ω₂ : Set ℝ)
    (u₁ : ℝ → Euc[p]) (t : ℝ) (θ p₂ θBar v₂Bar v₂ : Euc[p]) :
    augFollowerHamiltonian J₀ α β γ₂ Ω₁ Ω₂ u₁ t θ p₂ θBar v₂Bar v₂ =
      followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t θ p₂ v₂ +
        (γ₂ / 2) * ‖gradient (fun q ↦ followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t θ q v₂) p₂ -
          gradient (fun q ↦ followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t θBar q v₂Bar) p₂‖ ^ 2 +
        (γ₂ / 2) * ‖gradient (fun x ↦ followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t x p₂ v₂) θ -
          gradient (fun x ↦ followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t x p₂ v₂Bar) θBar‖ ^ 2 := by rfl
@[grind =] theorem augFollowerHamiltonian_apply (J₀ : Euc[p] → ℝ) (α β γ₂ : ℝ) (Ω₁ Ω₂ : Set ℝ)
    (u₁ : ℝ → Euc[p]) (t : ℝ) (θ p₂ θBar v₂Bar v₂ : Euc[p]) :
    augFollowerHamiltonian J₀ α β γ₂ Ω₁ Ω₂ u₁ t θ p₂ θBar v₂Bar v₂ =
      followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t θ p₂ v₂ +
        (γ₂ / 2) * ‖gradient (fun q ↦ followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t θ q v₂) p₂ -
          gradient (fun q ↦ followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t θBar q v₂Bar) p₂‖ ^ 2 +
        (γ₂ / 2) * ‖gradient (fun x ↦ followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t x p₂ v₂) θ -
          gradient (fun x ↦ followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t x p₂ v₂Bar) θBar‖ ^ 2 := by rfl
/-- Augmented Pontryagin Hamiltonian $\tilde{H}_1$ for the leader's control update, penalizing
squared deviations of the costate and state gradients of `leaderHamiltonian` from `(θBar, v₁Bar)`
with weight `γ₁ / 2`. -/
noncomputable def augLeaderHamiltonian (J₀ : Euc[p] → ℝ) (γ₁ : ℝ) (Ω₁ Ω₂ : Set ℝ)
    (u₂ : ℝ → Euc[p]) (t : ℝ) (θ p₁ θBar v₁Bar v₁ : Euc[p]) : ℝ :=
  leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t θ p₁ v₁ +
    (γ₁ / 2) * ‖gradient (fun q ↦ leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t θ q v₁) p₁ -
      gradient (fun q ↦ leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t θBar q v₁Bar) p₁‖ ^ 2 +
    (γ₁ / 2) * ‖gradient (fun x ↦ leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t x p₁ v₁) θ -
      gradient (fun x ↦ leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t x p₁ v₁Bar) θBar‖ ^ 2
theorem augLeaderHamiltonian_def (J₀ : Euc[p] → ℝ) (γ₁ : ℝ) (Ω₁ Ω₂ : Set ℝ) (u₂ : ℝ → Euc[p])
    (t : ℝ) (θ p₁ θBar v₁Bar v₁ : Euc[p]) :
    augLeaderHamiltonian J₀ γ₁ Ω₁ Ω₂ u₂ t θ p₁ θBar v₁Bar v₁ =
      leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t θ p₁ v₁ +
        (γ₁ / 2) * ‖gradient (fun q ↦ leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t θ q v₁) p₁ -
          gradient (fun q ↦ leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t θBar q v₁Bar) p₁‖ ^ 2 +
        (γ₁ / 2) * ‖gradient (fun x ↦ leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t x p₁ v₁) θ -
          gradient (fun x ↦ leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t x p₁ v₁Bar) θBar‖ ^ 2 := by rfl
@[grind =] theorem augLeaderHamiltonian_apply (J₀ : Euc[p] → ℝ) (γ₁ : ℝ) (Ω₁ Ω₂ : Set ℝ)
    (u₂ : ℝ → Euc[p]) (t : ℝ) (θ p₁ θBar v₁Bar v₁ : Euc[p]) :
    augLeaderHamiltonian J₀ γ₁ Ω₁ Ω₂ u₂ t θ p₁ θBar v₁Bar v₁ =
      leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t θ p₁ v₁ +
        (γ₁ / 2) * ‖gradient (fun q ↦ leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t θ q v₁) p₁ -
          gradient (fun q ↦ leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t θBar q v₁Bar) p₁‖ ^ 2 +
        (γ₁ / 2) * ‖gradient (fun x ↦ leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t x p₁ v₁) θ -
          gradient (fun x ↦ leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t x p₁ v₁Bar) θBar‖ ^ 2 := by rfl
/-- Explicit expanded formula for `augFollowerHamiltonian` when `gradient J₀` is differentiable at
`θ` and `θBar`. -/
theorem augFollowerHamiltonian_eq_explicit (J₀ : Euc[p] → ℝ) (α β γ₂ : ℝ) (Ω₁ Ω₂ : Set ℝ)
    (u₁ : ℝ → Euc[p]) (t : ℝ) (θ p₂ θBar v₂Bar v₂ : Euc[p])
    (hθ : DifferentiableAt ℝ (gradient J₀) θ) (hθBar : DifferentiableAt ℝ (gradient J₀) θBar) :
    augFollowerHamiltonian J₀ α β γ₂ Ω₁ Ω₂ u₁ t θ p₂ θBar v₂Bar v₂ =
      inner ℝ (-gradient J₀ θ + Ω₁.indicator u₁ t + Ω₂.indicator (fun _ ↦ v₂) t) p₂ +
        (α / 2) * ‖θ‖ ^ 2 + (β / 2) * ‖Ω₂.indicator (fun _ ↦ v₂) t‖ ^ 2 +
        (γ₂ / 2) * ‖(gradient J₀ θBar - gradient J₀ θ) +
          (Ω₂.indicator (fun _ ↦ v₂) t - Ω₂.indicator (fun _ ↦ v₂Bar) t)‖ ^ 2 +
        (γ₂ / 2) * ‖((fderiv ℝ (gradient J₀) θBar).adjoint p₂ -
          (fderiv ℝ (gradient J₀) θ).adjoint p₂) + α • (θ - θBar)‖ ^ 2 := by
  rw [augFollowerHamiltonian_def, followerHamiltonian_apply, gradient_followerHamiltonian_costate,
    gradient_followerHamiltonian_costate, gradient_followerHamiltonian_state _ _ _ _ _ _ _ _ _ _ hθ,
    gradient_followerHamiltonian_state _ _ _ _ _ _ _ _ _ _ hθBar,
    show (-gradient J₀ θ + Ω₁.indicator u₁ t + Ω₂.indicator (fun _ ↦ v₂) t) -
        (-gradient J₀ θBar + Ω₁.indicator u₁ t + Ω₂.indicator (fun _ ↦ v₂Bar) t) =
      (gradient J₀ θBar - gradient J₀ θ) +
        (Ω₂.indicator (fun _ ↦ v₂) t - Ω₂.indicator (fun _ ↦ v₂Bar) t) by abel,
    show (-(fderiv ℝ (gradient J₀) θ).adjoint p₂ + α • θ) -
        (-(fderiv ℝ (gradient J₀) θBar).adjoint p₂ + α • θBar) =
      ((fderiv ℝ (gradient J₀) θBar).adjoint p₂ - (fderiv ℝ (gradient J₀) θ).adjoint p₂) +
        α • (θ - θBar) by rw [smul_sub]; abel]
/-- Explicit expanded formula for `augLeaderHamiltonian` when `gradient J₀` is differentiable at
`θ` and `θBar`. -/
theorem augLeaderHamiltonian_eq_explicit (J₀ : Euc[p] → ℝ) (γ₁ : ℝ) (Ω₁ Ω₂ : Set ℝ)
    (u₂ : ℝ → Euc[p]) (t : ℝ) (θ p₁ θBar v₁Bar v₁ : Euc[p])
    (hθ : DifferentiableAt ℝ (gradient J₀) θ) (hθBar : DifferentiableAt ℝ (gradient J₀) θBar) :
    augLeaderHamiltonian J₀ γ₁ Ω₁ Ω₂ u₂ t θ p₁ θBar v₁Bar v₁ =
      inner ℝ (-gradient J₀ θ + Ω₁.indicator (fun _ ↦ v₁) t + Ω₂.indicator u₂ t) p₁ +
        (1 / 2 : ℝ) * ‖θ‖ ^ 2 +
        (γ₁ / 2) * ‖(gradient J₀ θBar - gradient J₀ θ) +
          (Ω₁.indicator (fun _ ↦ v₁) t - Ω₁.indicator (fun _ ↦ v₁Bar) t)‖ ^ 2 +
        (γ₁ / 2) * ‖((fderiv ℝ (gradient J₀) θBar).adjoint p₁ -
          (fderiv ℝ (gradient J₀) θ).adjoint p₁) + (θ - θBar)‖ ^ 2 := by
  rw [augLeaderHamiltonian_def, leaderHamiltonian_apply, gradient_leaderHamiltonian_costate,
    gradient_leaderHamiltonian_costate, gradient_leaderHamiltonian_state _ _ _ _ _ _ _ _ hθ,
    gradient_leaderHamiltonian_state _ _ _ _ _ _ _ _ hθBar,
    show (-gradient J₀ θ + Ω₁.indicator (fun _ ↦ v₁) t + Ω₂.indicator u₂ t) -
        (-gradient J₀ θBar + Ω₁.indicator (fun _ ↦ v₁Bar) t + Ω₂.indicator u₂ t) =
      (gradient J₀ θBar - gradient J₀ θ) +
        (Ω₁.indicator (fun _ ↦ v₁) t - Ω₁.indicator (fun _ ↦ v₁Bar) t) by abel,
    show (-(fderiv ℝ (gradient J₀) θ).adjoint p₁ + θ) -
        (-(fderiv ℝ (gradient J₀) θBar).adjoint p₁ + θBar) =
      ((fderiv ℝ (gradient J₀) θBar).adjoint p₁ - (fderiv ℝ (gradient J₀) θ).adjoint p₁) +
        (θ - θBar) by abel]
/-- Dominance of `augFollowerHamiltonian` over `followerHamiltonian` for `0 ≤ γ₂`. -/
theorem followerHamiltonian_le_augFollowerHamiltonian (J₀ : Euc[p] → ℝ) (α β : ℝ) {γ₂ : ℝ}
    (Ω₁ Ω₂ : Set ℝ) (u₁ : ℝ → Euc[p]) (t : ℝ) (θ p₂ θBar v₂Bar v₂ : Euc[p]) (hγ₂ : 0 ≤ γ₂) :
    followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t θ p₂ v₂ ≤
      augFollowerHamiltonian J₀ α β γ₂ Ω₁ Ω₂ u₁ t θ p₂ θBar v₂Bar v₂ := by
  rw [augFollowerHamiltonian_def, add_assoc]; exact le_add_of_nonneg_right (by positivity)
/-- Dominance of `augLeaderHamiltonian` over `leaderHamiltonian` for `0 ≤ γ₁`. -/
theorem leaderHamiltonian_le_augLeaderHamiltonian (J₀ : Euc[p] → ℝ) {γ₁ : ℝ} (Ω₁ Ω₂ : Set ℝ)
    (u₂ : ℝ → Euc[p]) (t : ℝ) (θ p₁ θBar v₁Bar v₁ : Euc[p]) (hγ₁ : 0 ≤ γ₁) :
    leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t θ p₁ v₁ ≤
      augLeaderHamiltonian J₀ γ₁ Ω₁ Ω₂ u₂ t θ p₁ θBar v₁Bar v₁ := by
  rw [augLeaderHamiltonian_def, add_assoc]; exact le_add_of_nonneg_right (by positivity)
/-- At `(θBar, v₂Bar)`, `augFollowerHamiltonian` coincides with `followerHamiltonian`. -/
@[simp, grind =] theorem augFollowerHamiltonian_nominal (J₀ : Euc[p] → ℝ) (α β γ₂ : ℝ)
    (Ω₁ Ω₂ : Set ℝ) (u₁ : ℝ → Euc[p]) (t : ℝ) (θBar p₂ v₂Bar : Euc[p]) :
    augFollowerHamiltonian J₀ α β γ₂ Ω₁ Ω₂ u₁ t θBar p₂ θBar v₂Bar v₂Bar =
      followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t θBar p₂ v₂Bar := by simp [augFollowerHamiltonian_def]
/-- At `(θBar, v₁Bar)`, `augLeaderHamiltonian` coincides with `leaderHamiltonian`. -/
@[simp, grind =] theorem augLeaderHamiltonian_nominal (J₀ : Euc[p] → ℝ) (γ₁ : ℝ) (Ω₁ Ω₂ : Set ℝ)
    (u₂ : ℝ → Euc[p]) (t : ℝ) (θBar p₁ v₁Bar : Euc[p]) :
    augLeaderHamiltonian J₀ γ₁ Ω₁ Ω₂ u₂ t θBar p₁ θBar v₁Bar v₁Bar =
      leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t θBar p₁ v₁Bar := by simp [augLeaderHamiltonian_def]
/-- When `γ₂ = 0`, `augFollowerHamiltonian` reduces identically to `followerHamiltonian`. -/
@[simp, grind =] theorem augFollowerHamiltonian_zero (J₀ : Euc[p] → ℝ) (α β : ℝ) (Ω₁ Ω₂ : Set ℝ)
    (u₁ : ℝ → Euc[p]) (t : ℝ) (θ p₂ θBar v₂Bar v₂ : Euc[p]) :
    augFollowerHamiltonian J₀ α β 0 Ω₁ Ω₂ u₁ t θ p₂ θBar v₂Bar v₂ =
      followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t θ p₂ v₂ := by simp [augFollowerHamiltonian_def]
/-- When `γ₁ = 0`, `augLeaderHamiltonian` reduces identically to `leaderHamiltonian`. -/
@[simp, grind =] theorem augLeaderHamiltonian_zero (J₀ : Euc[p] → ℝ) (Ω₁ Ω₂ : Set ℝ)
    (u₂ : ℝ → Euc[p]) (t : ℝ) (θ p₁ θBar v₁Bar v₁ : Euc[p]) :
    augLeaderHamiltonian J₀ 0 Ω₁ Ω₂ u₂ t θ p₁ θBar v₁Bar v₁ =
      leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t θ p₁ v₁ := by simp [augLeaderHamiltonian_def]
/-- Equivalence of minimizing `augFollowerHamiltonian` at `γ₂ = 0` and `followerHamiltonian`. -/
theorem isMinOn_augFollowerHamiltonian_zero_iff (J₀ : Euc[p] → ℝ) (α β : ℝ) (Ω₁ Ω₂ : Set ℝ)
    (u₁ : ℝ → Euc[p]) (t : ℝ) (θ p₂ θBar v₂Bar v₂Star : Euc[p]) (U : Set Euc[p]) :
    IsMinOn (fun v₂ ↦ augFollowerHamiltonian J₀ α β 0 Ω₁ Ω₂ u₁ t θ p₂ θBar v₂Bar v₂) U v₂Star ↔
      IsMinOn (fun v₂ ↦ followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t θ p₂ v₂) U v₂Star := by
  simp only [augFollowerHamiltonian_zero]
/-- Equivalence of minimizing `augLeaderHamiltonian` at `γ₁ = 0` and `leaderHamiltonian`. -/
theorem isMinOn_augLeaderHamiltonian_zero_iff (J₀ : Euc[p] → ℝ) (Ω₁ Ω₂ : Set ℝ) (u₂ : ℝ → Euc[p])
    (t : ℝ) (θ p₁ θBar v₁Bar v₁Star : Euc[p]) (U : Set Euc[p]) :
    IsMinOn (fun v₁ ↦ augLeaderHamiltonian J₀ 0 Ω₁ Ω₂ u₂ t θ p₁ θBar v₁Bar v₁) U v₁Star ↔
      IsMinOn (fun v₁ ↦ leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t θ p₁ v₁) U v₁Star := by
  simp only [augLeaderHamiltonian_zero]

end AugmentedHamiltonians

/-! ### Pointwise auxiliary subproblems, strong convexity, projection, and fixed points -/

section AuxiliaryMinimization
variable {p : ℕ}
private lemma gradient_add_const_eq {f : Euc[p] → ℝ} (c₁ c₂ : ℝ) (θ : Euc[p]) :
    gradient (fun x ↦ f x + c₁) θ = gradient (fun x ↦ f x + c₂) θ :=
  (toDual ℝ Euc[p]).injective (by simp only [toDual_gradient, fderiv_add_const])
/-- Along `θ = θBar`, `augFollowerHamiltonian` adds `(γ₂ / 2)` times the squared norm of the active
follower control increment to `followerHamiltonian`. -/
theorem augFollowerHamiltonian_state_same (J₀ : Euc[p] → ℝ) (α β γ₂ : ℝ) (Ω₁ Ω₂ : Set ℝ)
    (u₁ : ℝ → Euc[p]) (t : ℝ) (θBar p₂ v₂Bar v₂ : Euc[p]) :
    augFollowerHamiltonian J₀ α β γ₂ Ω₁ Ω₂ u₁ t θBar p₂ θBar v₂Bar v₂ =
      followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t θBar p₂ v₂ +
        (γ₂ / 2) * ‖Ω₂.indicator (fun _ ↦ v₂ - v₂Bar) t‖ ^ 2 := by
  have hfn : ∀ w : Euc[p], (fun x ↦ followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t x p₂ w) =
      fun x ↦ (inner ℝ (-gradient J₀ x + Ω₁.indicator u₁ t) p₂ + (α / 2) * ‖x‖ ^ 2) +
        (inner ℝ (Ω₂.indicator (fun _ ↦ w) t) p₂ + (β / 2) * ‖Ω₂.indicator (fun _ ↦ w) t‖ ^ 2) :=
    fun w ↦ funext fun x ↦ by rw [followerHamiltonian_apply, inner_add_left]; ring
  have hgrad : gradient (fun x ↦ followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t x p₂ v₂) θBar =
      gradient (fun x ↦ followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t x p₂ v₂Bar) θBar := by
    rw [hfn v₂, hfn v₂Bar]; exact gradient_add_const_eq _ _ θBar
  rw [augFollowerHamiltonian_def, gradient_followerHamiltonian_costate,
    gradient_followerHamiltonian_costate, hgrad, sub_self, norm_zero]
  have hc : (-gradient J₀ θBar + Ω₁.indicator u₁ t + Ω₂.indicator (fun _ ↦ v₂) t) -
      (-gradient J₀ θBar + Ω₁.indicator u₁ t + Ω₂.indicator (fun _ ↦ v₂Bar) t) =
      Ω₂.indicator (fun _ ↦ v₂ - v₂Bar) t := by
    by_cases ht : t ∈ Ω₂
    · simp only [indicator_of_mem ht]; abel
    · simp only [indicator_of_notMem ht]; abel
  rw [hc]; ring
/-- Along `θ = θBar`, `augLeaderHamiltonian` adds `(γ₁ / 2)` times the squared norm of the active
leader control increment to `leaderHamiltonian`. -/
theorem augLeaderHamiltonian_state_same (J₀ : Euc[p] → ℝ) (γ₁ : ℝ) (Ω₁ Ω₂ : Set ℝ)
    (u₂ : ℝ → Euc[p]) (t : ℝ) (θBar p₁ v₁Bar v₁ : Euc[p]) :
    augLeaderHamiltonian J₀ γ₁ Ω₁ Ω₂ u₂ t θBar p₁ θBar v₁Bar v₁ =
      leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t θBar p₁ v₁ +
        (γ₁ / 2) * ‖Ω₁.indicator (fun _ ↦ v₁ - v₁Bar) t‖ ^ 2 := by
  have hfn : ∀ w : Euc[p], (fun x ↦ leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t x p₁ w) =
      fun x ↦ (inner ℝ (-gradient J₀ x + Ω₂.indicator u₂ t) p₁ + (1 / 2 : ℝ) * ‖x‖ ^ 2) +
        inner ℝ (Ω₁.indicator (fun _ ↦ w) t) p₁ :=
    fun w ↦ funext fun x ↦ by
      rw [leaderHamiltonian_apply, add_right_comm (-gradient J₀ x), inner_add_left]; ring
  have hgrad : gradient (fun x ↦ leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t x p₁ v₁) θBar =
      gradient (fun x ↦ leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t x p₁ v₁Bar) θBar := by
    rw [hfn v₁, hfn v₁Bar]; exact gradient_add_const_eq _ _ θBar
  rw [augLeaderHamiltonian_def, gradient_leaderHamiltonian_costate,
    gradient_leaderHamiltonian_costate, hgrad, sub_self, norm_zero]
  have hc : (-gradient J₀ θBar + Ω₁.indicator (fun _ ↦ v₁) t + Ω₂.indicator u₂ t) -
      (-gradient J₀ θBar + Ω₁.indicator (fun _ ↦ v₁Bar) t + Ω₂.indicator u₂ t) =
      Ω₁.indicator (fun _ ↦ v₁ - v₁Bar) t := by
    by_cases ht : t ∈ Ω₁
    · simp only [indicator_of_mem ht]; abel
    · simp only [indicator_of_notMem ht]; abel
  rw [hc]; ring
/-- Unconstrained stationary target `(β + γ₂)⁻¹ • (γ₂ • v₂Bar - p₂)` of `augFollowerHamiltonian`. -/
noncomputable def augFollowerTarget (β γ₂ : ℝ) (p₂ v₂Bar : Euc[p]) : Euc[p] :=
  (β + γ₂)⁻¹ • (γ₂ • v₂Bar - p₂)
theorem augFollowerTarget_def (β γ₂ : ℝ) (p₂ v₂Bar : Euc[p]) :
    augFollowerTarget β γ₂ p₂ v₂Bar = (β + γ₂)⁻¹ • (γ₂ • v₂Bar - p₂) := by rfl
@[simp, grind =] theorem augFollowerTarget_apply (β γ₂ : ℝ) (p₂ v₂Bar : Euc[p]) :
    augFollowerTarget β γ₂ p₂ v₂Bar = (β + γ₂)⁻¹ • (γ₂ • v₂Bar - p₂) := by rfl
/-- Unconstrained stationary target `v₁Bar - γ₁⁻¹ • p₁` of `augLeaderHamiltonian`. -/
noncomputable def augLeaderTarget (γ₁ : ℝ) (p₁ v₁Bar : Euc[p]) : Euc[p] := v₁Bar - γ₁⁻¹ • p₁
theorem augLeaderTarget_def (γ₁ : ℝ) (p₁ v₁Bar : Euc[p]) :
    augLeaderTarget γ₁ p₁ v₁Bar = v₁Bar - γ₁⁻¹ • p₁ := by rfl
@[simp, grind =] theorem augLeaderTarget_apply (γ₁ : ℝ) (p₁ v₁Bar : Euc[p]) :
    augLeaderTarget γ₁ p₁ v₁Bar = v₁Bar - γ₁⁻¹ • p₁ := by rfl
/-- Completion of squares in `v₂` for `augFollowerHamiltonian` along `θ = θBar` on `t ∈ Ω₂`. -/
theorem augFollowerHamiltonian_complete_sq (J₀ : Euc[p] → ℝ) (α : ℝ) {β γ₂ : ℝ} (Ω₁ Ω₂ : Set ℝ)
    (u₁ : ℝ → Euc[p]) {t : ℝ} (θBar p₂ v₂Bar v₂ : Euc[p]) (ht : t ∈ Ω₂) (hβ : 0 < β)
    (hγ₂ : 0 ≤ γ₂) :
    augFollowerHamiltonian J₀ α β γ₂ Ω₁ Ω₂ u₁ t θBar p₂ θBar v₂Bar v₂ =
      augFollowerHamiltonian J₀ α β γ₂ Ω₁ Ω₂ u₁ t θBar p₂ θBar v₂Bar
        (augFollowerTarget β γ₂ p₂ v₂Bar) +
        ((β + γ₂) / 2) * ‖v₂ - augFollowerTarget β γ₂ p₂ v₂Bar‖ ^ 2 := by
  have hc_ne : β + γ₂ ≠ 0 := by linarith
  let w := augFollowerTarget β γ₂ p₂ v₂Bar
  have hw : (β + γ₂) • w = γ₂ • v₂Bar - p₂ := smul_inv_smul₀ hc_ne _
  rw [augFollowerHamiltonian_state_same, augFollowerHamiltonian_state_same,
    followerHamiltonian_apply, followerHamiltonian_apply]; simp only [indicator_of_mem ht]
  change inner ℝ (-gradient J₀ θBar + Ω₁.indicator u₁ t + v₂) p₂ + (α / 2) * ‖θBar‖ ^ 2 +
      (β / 2) * ‖v₂‖ ^ 2 + (γ₂ / 2) * ‖v₂ - v₂Bar‖ ^ 2 =
    inner ℝ (-gradient J₀ θBar + Ω₁.indicator u₁ t + w) p₂ + (α / 2) * ‖θBar‖ ^ 2 +
      (β / 2) * ‖w‖ ^ 2 + (γ₂ / 2) * ‖w - v₂Bar‖ ^ 2 + ((β + γ₂) / 2) * ‖v₂ - w‖ ^ 2
  have hi_v : (β + γ₂) * inner ℝ v₂ w = γ₂ * inner ℝ v₂ v₂Bar - inner ℝ v₂ p₂ := by
    rw [← inner_smul_right, hw, inner_sub_right, inner_smul_right]
  have hi_w : (β + γ₂) * ‖w‖ ^ 2 = γ₂ * inner ℝ w v₂Bar - inner ℝ w p₂ := by
    rw [← real_inner_self_eq_norm_sq, ← inner_smul_right, hw, inner_sub_right, inner_smul_right]
  rw [inner_add_left (-gradient J₀ θBar + Ω₁.indicator u₁ t) v₂ p₂,
    inner_add_left (-gradient J₀ θBar + Ω₁.indicator u₁ t) w p₂,
    norm_sub_sq_real v₂ v₂Bar, norm_sub_sq_real w v₂Bar, norm_sub_sq_real v₂ w]
  linear_combination hi_v - hi_w
/-- Completion of squares in `v₁` for `augLeaderHamiltonian` along `θ = θBar` on `t ∈ Ω₁`. -/
theorem augLeaderHamiltonian_complete_sq (J₀ : Euc[p] → ℝ) {γ₁ : ℝ} (Ω₁ Ω₂ : Set ℝ)
    (u₂ : ℝ → Euc[p]) {t : ℝ} (θBar p₁ v₁Bar v₁ : Euc[p]) (ht : t ∈ Ω₁) (hγ₁ : 0 < γ₁) :
    augLeaderHamiltonian J₀ γ₁ Ω₁ Ω₂ u₂ t θBar p₁ θBar v₁Bar v₁ =
      augLeaderHamiltonian J₀ γ₁ Ω₁ Ω₂ u₂ t θBar p₁ θBar v₁Bar (augLeaderTarget γ₁ p₁ v₁Bar) +
        (γ₁ / 2) * ‖v₁ - augLeaderTarget γ₁ p₁ v₁Bar‖ ^ 2 := by
  let w := augLeaderTarget γ₁ p₁ v₁Bar
  have hw : γ₁ • (w - v₁Bar) = -p₁ := by
    dsimp only [w]; rw [augLeaderTarget_def, sub_sub_cancel_left, smul_neg, smul_inv_smul₀ hγ₁.ne']
  rw [augLeaderHamiltonian_state_same, augLeaderHamiltonian_state_same,
    leaderHamiltonian_apply, leaderHamiltonian_apply]; simp only [indicator_of_mem ht]
  change inner ℝ (-gradient J₀ θBar + v₁ + Ω₂.indicator u₂ t) p₁ + (1 / 2 : ℝ) * ‖θBar‖ ^ 2 +
      (γ₁ / 2) * ‖v₁ - v₁Bar‖ ^ 2 =
    inner ℝ (-gradient J₀ θBar + w + Ω₂.indicator u₂ t) p₁ + (1 / 2 : ℝ) * ‖θBar‖ ^ 2 +
      (γ₁ / 2) * ‖w - v₁Bar‖ ^ 2 + (γ₁ / 2) * ‖v₁ - w‖ ^ 2
  have hnorm : ‖v₁ - v₁Bar‖ ^ 2 =
      ‖v₁ - w‖ ^ 2 + 2 * inner ℝ (v₁ - w) (w - v₁Bar) + ‖w - v₁Bar‖ ^ 2 := by
    rw [show v₁ - v₁Bar = (v₁ - w) + (w - v₁Bar) by abel, norm_add_sq_real]
  have hi : γ₁ * inner ℝ (v₁ - w) (w - v₁Bar) = -(inner ℝ v₁ p₁ - inner ℝ w p₁) := by
    rw [← inner_smul_right, hw, inner_neg_right, inner_sub_left]
  rw [add_right_comm (-gradient J₀ θBar) v₁, add_right_comm (-gradient J₀ θBar) w,
    inner_add_left (-gradient J₀ θBar + Ω₂.indicator u₂ t) v₁ p₁,
    inner_add_left (-gradient J₀ θBar + Ω₂.indicator u₂ t) w p₁, hnorm]
  linear_combination hi
private lemma strongConvexOn_const_add_half_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (C c : ℝ) (w : E) :
    StrongConvexOn univ c (fun v : E ↦ C + (c / 2) * ‖v - w‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  have hlin : (fun v : E ↦ C + (c / 2) * ‖v - w‖ ^ 2 - c / 2 * ‖v‖ ^ 2) =
      fun v ↦ (-c • innerSL ℝ w) v + (C + (c / 2) * ‖w‖ ^ 2) := by
    ext v; rw [norm_sub_sq_real, real_inner_comm w v]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
  rw [hlin]; exact ((-c • innerSL ℝ w).toLinearMap.convexOn convex_univ).add_const _
/-- Strong convexity of `augFollowerHamiltonian` with modulus `β + γ₂` on `Euc[p]` for `t ∈ Ω₂`. -/
theorem strongConvexOn_augFollowerHamiltonian (J₀ : Euc[p] → ℝ) (α : ℝ) {β γ₂ : ℝ} (Ω₁ Ω₂ : Set ℝ)
    (u₁ : ℝ → Euc[p]) {t : ℝ} (θBar p₂ v₂Bar : Euc[p]) (ht : t ∈ Ω₂) (hβ : 0 < β) (hγ₂ : 0 ≤ γ₂) :
    StrongConvexOn univ (β + γ₂)
      (fun v₂ ↦ augFollowerHamiltonian J₀ α β γ₂ Ω₁ Ω₂ u₁ t θBar p₂ θBar v₂Bar v₂) := by
  rw [funext fun v₂ ↦ augFollowerHamiltonian_complete_sq J₀ α Ω₁ Ω₂ u₁ θBar p₂ v₂Bar v₂ ht hβ hγ₂]
  exact strongConvexOn_const_add_half_norm_sub_sq _ _ _
/-- Strong convexity of `augLeaderHamiltonian` with modulus `γ₁` on `Euc[p]` for `t ∈ Ω₁`. -/
theorem strongConvexOn_augLeaderHamiltonian (J₀ : Euc[p] → ℝ) {γ₁ : ℝ} (Ω₁ Ω₂ : Set ℝ)
    (u₂ : ℝ → Euc[p]) {t : ℝ} (θBar p₁ v₁Bar : Euc[p]) (ht : t ∈ Ω₁) (hγ₁ : 0 < γ₁) :
    StrongConvexOn univ γ₁
      (fun v₁ ↦ augLeaderHamiltonian J₀ γ₁ Ω₁ Ω₂ u₂ t θBar p₁ θBar v₁Bar v₁) := by
  rw [funext fun v₁ ↦ augLeaderHamiltonian_complete_sq J₀ Ω₁ Ω₂ u₂ θBar p₁ v₁Bar v₁ ht hγ₁]
  exact strongConvexOn_const_add_half_norm_sub_sq _ _ _
/-- At `t ∈ Ω₁` with `p₁ ≠ 0`, the un-augmented `leaderHamiltonian` has no global minimizer. -/
theorem not_exists_isMinOn_univ_leaderHamiltonian (J₀ : Euc[p] → ℝ) (Ω₁ Ω₂ : Set ℝ)
    (u₂ : ℝ → Euc[p]) {t : ℝ} (θBar : Euc[p]) {p₁ : Euc[p]} (ht : t ∈ Ω₁) (hp₁ : p₁ ≠ 0) :
    ¬ ∃ v₁Star : Euc[p],
      IsMinOn (fun v₁ ↦ leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t θBar p₁ v₁) univ v₁Star := by
  rintro ⟨v₁Star, hmin⟩
  have hle := hmin (mem_univ (v₁Star - p₁))
  change leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t θBar p₁ v₁Star ≤
    leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t θBar p₁ (v₁Star - p₁) at hle
  rw [leaderHamiltonian_apply, leaderHamiltonian_apply, indicator_of_mem ht, indicator_of_mem ht,
    add_right_comm (-gradient J₀ θBar) v₁Star, add_right_comm (-gradient J₀ θBar) (v₁Star - p₁),
    inner_add_left (-gradient J₀ θBar + Ω₂.indicator u₂ t) v₁Star p₁,
    inner_add_left (-gradient J₀ θBar + Ω₂.indicator u₂ t) (v₁Star - p₁) p₁,
    inner_sub_left v₁Star p₁ p₁, real_inner_self_eq_norm_sq] at hle
  linarith [sq_pos_of_pos (norm_pos_iff.mpr hp₁)]
/-- Existence and uniqueness of the closest point in a nonempty complete convex subset. -/
theorem existsUnique_norm_eq_iInf_of_complete_convex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) (x : E) : ∃! v : E, v ∈ U ∧ ‖x - v‖ = ⨅ w : U, ‖x - w‖ := by
  obtain ⟨v, hvU, hvmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hcomp hconv x
  refine ⟨v, ⟨hvU, hvmin⟩, fun u ⟨huU, humin⟩ ↦ ?_⟩
  have hvin := (norm_eq_iInf_iff_real_inner_le_zero hconv hvU).mp hvmin u huU
  have huin := (norm_eq_iInf_iff_real_inner_le_zero hconv huU).mp humin v hvU
  have huin' : inner ℝ (x - u) (u - v) = -inner ℝ (x - u) (v - u) := by
    rw [← inner_neg_right, neg_sub]
  have hdiff : inner ℝ ((x - v) - (x - u)) (u - v) ≤ 0 := by rw [inner_sub_left, huin']; linarith
  rw [show (x - v) - (x - u) = u - v by abel, real_inner_self_eq_norm_sq] at hdiff
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (u - v)]))
/-- Euclidean metric projection onto a nonempty closed convex subset `U ⊆ Euc[p]`. -/
noncomputable def euclideanProj (U : Set Euc[p]) (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) (x : Euc[p]) : Euc[p] :=
  (existsUnique_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv x).choose
theorem euclideanProj_def (U : Set Euc[p]) (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) (x : Euc[p]) : euclideanProj U hne hclosed hconv x =
      (existsUnique_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv x).choose := by
  rfl
@[simp] theorem euclideanProj_mem (U : Set Euc[p]) (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) (x : Euc[p]) : euclideanProj U hne hclosed hconv x ∈ U :=
  (existsUnique_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv x).choose_spec.1.1
theorem norm_sub_euclideanProj_eq_iInf (U : Set Euc[p]) (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) (x : Euc[p]) :
    ‖x - euclideanProj U hne hclosed hconv x‖ = ⨅ w : U, ‖x - w‖ :=
  (existsUnique_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv x).choose_spec.1.2
/-- Obtuse-angle variational inequality for `euclideanProj`. -/
theorem inner_sub_euclideanProj_le_zero (U : Set Euc[p]) (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) (x : Euc[p]) {w : Euc[p]} (hw : w ∈ U) :
    inner ℝ (x - euclideanProj U hne hclosed hconv x)
      (w - euclideanProj U hne hclosed hconv x) ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero hconv (euclideanProj_mem U hne hclosed hconv x)).mp
    (norm_sub_euclideanProj_eq_iInf U hne hclosed hconv x) w hw
/-- Variational-inequality characterization of `euclideanProj`. -/
theorem euclideanProj_eq_iff (U : Set Euc[p]) (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) (x v : Euc[p]) :
    euclideanProj U hne hclosed hconv x = v ↔ v ∈ U ∧ ∀ w ∈ U, inner ℝ (x - v) (w - v) ≤ 0 := by
  refine ⟨?_, fun ⟨hvU, hvin⟩ ↦ ?_⟩
  · rintro rfl; exact ⟨euclideanProj_mem U hne hclosed hconv x,
      fun w hw ↦ inner_sub_euclideanProj_le_zero U hne hclosed hconv x hw⟩
  · have hmin := (norm_eq_iInf_iff_real_inner_le_zero hconv hvU).mpr hvin
    exact ((existsUnique_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv
      x).choose_spec.2 v ⟨hvU, hmin⟩).symm
/-- Fixed-point property of `euclideanProj` on points already in `U`. -/
@[simp] theorem euclideanProj_eq_self (U : Set Euc[p]) (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {x : Euc[p]} (hx : x ∈ U) : euclideanProj U hne hclosed hconv x = x :=
  (euclideanProj_eq_iff U hne hclosed hconv x x).mpr ⟨hx, fun _ _ ↦ by simp⟩
/-- Non-expansiveness (`1`-Lipschitz continuity) of `euclideanProj`. -/
theorem lipschitzWith_euclideanProj (U : Set Euc[p]) (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) : LipschitzWith 1 (euclideanProj U hne hclosed hconv) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  let px := euclideanProj U hne hclosed hconv x
  let py := euclideanProj U hne hclosed hconv y
  have hx := inner_sub_euclideanProj_le_zero U hne hclosed hconv x
    (euclideanProj_mem U hne hclosed hconv y)
  have hy := inner_sub_euclideanProj_le_zero U hne hclosed hconv y
    (euclideanProj_mem U hne hclosed hconv x)
  have hy' : inner ℝ (y - py) (py - px) = -inner ℝ (y - py) (px - py) := by
    rw [← inner_neg_right, neg_sub]
  have hsum : inner ℝ ((x - px) - (y - py)) (py - px) ≤ 0 := by rw [inner_sub_left, hy']; linarith
  rw [show (x - px) - (y - py) = (x - y) - (px - py) by abel,
    show py - px = -(px - py) by abel, inner_neg_right, inner_sub_left,
    real_inner_self_eq_norm_sq] at hsum
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _)
    (by nlinarith [real_inner_le_norm (x - y) (px - py), sq_nonneg (‖x - y‖ - ‖px - py‖)])
private lemma isMinOn_shifted_sq_iff_eq_euclideanProj (U : Set Euc[p]) (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) {C c : ℝ} (hc : 0 < c) (target : Euc[p])
    {f : Euc[p] → ℝ} (hf : ∀ v, f v = C + (c / 2) * ‖v - target‖ ^ 2) :
    IsMinOn f U (euclideanProj U hne hclosed hconv target) ∧
      ∀ v ∈ U, IsMinOn f U v ↔ v = euclideanProj U hne hclosed hconv target := by
  let pStar := euclideanProj U hne hclosed hconv target
  have hpyth : ∀ w ∈ U, (c / 2) * ‖w - pStar‖ ^ 2 ≤ f w - f pStar := fun w hw ↦ by
    rw [hf w, hf pStar]
    have hob := inner_sub_euclideanProj_le_zero U hne hclosed hconv target hw
    have hnorm : ‖w - target‖ ^ 2 =
        ‖w - pStar‖ ^ 2 - 2 * inner ℝ (target - pStar) (w - pStar) + ‖target - pStar‖ ^ 2 := by
      rw [show w - target = (w - pStar) - (target - pStar) by abel, norm_sub_sq_real,
        real_inner_comm (target - pStar) (w - pStar)]
    rw [norm_sub_rev pStar target, hnorm]; nlinarith
  have hmin : IsMinOn f U pStar := fun w hw ↦ by
    change f pStar ≤ f w
    linarith [hpyth w hw, mul_nonneg (by linarith : 0 ≤ c / 2) (sq_nonneg ‖w - pStar‖)]
  refine ⟨hmin, fun v hv ↦ ⟨fun hv_min ↦ ?_, fun h_eq ↦ h_eq ▸ hmin⟩⟩
  have hle : f v ≤ f pStar := hv_min (euclideanProj_mem U hne hclosed hconv target)
  have hsq0 : ‖v - pStar‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right
    (by linarith [hpyth v hv] : (c / 2) * ‖v - pStar‖ ^ 2 ≤ 0) (by positivity)
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (v - pStar)]))
/-- Regularization of the singular leader subproblem: at `t ∈ Ω₁` with `p₁ ≠ 0`, `leaderHamiltonian`
has no global minimum on `Euc[p]`, whereas for `γ₁ ∈ Ioo 0 1`, `augLeaderHamiltonian` is
`γ₁`-strongly convex with unique global minimizer `augLeaderTarget γ₁ p₁ v₁Bar`. -/
theorem augLeaderHamiltonian_regularizes_unbounded_subproblem (J₀ : Euc[p] → ℝ) {γ₁ : ℝ}
    (Ω₁ Ω₂ : Set ℝ) (u₂ : ℝ → Euc[p]) {t : ℝ} (θBar : Euc[p]) {p₁ : Euc[p]} (v₁Bar : Euc[p])
    (ht : t ∈ Ω₁) (hp₁ : p₁ ≠ 0) (hγ₁ : γ₁ ∈ Ioo (0 : ℝ) 1) :
    (¬ ∃ v₁Star : Euc[p],
      IsMinOn (fun v₁ ↦ leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t θBar p₁ v₁) univ v₁Star) ∧
    StrongConvexOn univ γ₁
      (fun v₁ ↦ augLeaderHamiltonian J₀ γ₁ Ω₁ Ω₂ u₂ t θBar p₁ θBar v₁Bar v₁) ∧
    IsMinOn (fun v₁ ↦ augLeaderHamiltonian J₀ γ₁ Ω₁ Ω₂ u₂ t θBar p₁ θBar v₁Bar v₁) univ
      (augLeaderTarget γ₁ p₁ v₁Bar) ∧
    ∀ v₁ : Euc[p],
      IsMinOn (fun w ↦ augLeaderHamiltonian J₀ γ₁ Ω₁ Ω₂ u₂ t θBar p₁ θBar v₁Bar w) univ v₁ ↔
        v₁ = augLeaderTarget γ₁ p₁ v₁Bar := by
  obtain ⟨hmin, huniq⟩ := isMinOn_shifted_sq_iff_eq_euclideanProj univ ⟨0, mem_univ 0⟩
    isClosed_univ convex_univ hγ₁.1 (augLeaderTarget γ₁ p₁ v₁Bar) fun v ↦
      augLeaderHamiltonian_complete_sq J₀ Ω₁ Ω₂ u₂ θBar p₁ v₁Bar v ht hγ₁.1
  rw [euclideanProj_eq_self univ ⟨0, mem_univ 0⟩ isClosed_univ convex_univ (mem_univ _)]
    at hmin huniq
  exact ⟨not_exists_isMinOn_univ_leaderHamiltonian J₀ Ω₁ Ω₂ u₂ θBar ht hp₁,
    strongConvexOn_augLeaderHamiltonian J₀ Ω₁ Ω₂ u₂ θBar p₁ v₁Bar ht hγ₁.1, hmin,
    fun v₁ ↦ huniq v₁ (mem_univ _)⟩
/-- Unique minimization of `augFollowerHamiltonian` on `U` by `euclideanProj` (`t ∈ Ω₂`). -/
theorem isMinOn_augFollowerHamiltonian_iff_eq_euclideanProj (J₀ : Euc[p] → ℝ) (α : ℝ) {β γ₂ : ℝ}
    (Ω₁ Ω₂ : Set ℝ) (u₁ : ℝ → Euc[p]) {t : ℝ} (θBar p₂ v₂Bar : Euc[p]) (U : Set Euc[p])
    (hne : U.Nonempty) (hclosed : IsClosed U) (hconv : Convex ℝ U) (ht : t ∈ Ω₂) (hβ : 0 < β)
    (hγ₂ : 0 ≤ γ₂) :
    IsMinOn (fun v₂ ↦ augFollowerHamiltonian J₀ α β γ₂ Ω₁ Ω₂ u₁ t θBar p₂ θBar v₂Bar v₂) U
        (euclideanProj U hne hclosed hconv (augFollowerTarget β γ₂ p₂ v₂Bar)) ∧
      ∀ v₂ ∈ U,
        IsMinOn (fun w ↦ augFollowerHamiltonian J₀ α β γ₂ Ω₁ Ω₂ u₁ t θBar p₂ θBar v₂Bar w) U v₂ ↔
          v₂ = euclideanProj U hne hclosed hconv (augFollowerTarget β γ₂ p₂ v₂Bar) :=
  isMinOn_shifted_sq_iff_eq_euclideanProj U hne hclosed hconv (by linarith)
    (augFollowerTarget β γ₂ p₂ v₂Bar) fun v ↦
      augFollowerHamiltonian_complete_sq J₀ α Ω₁ Ω₂ u₁ θBar p₂ v₂Bar v ht hβ hγ₂
/-- Unique minimization of `augFollowerHamiltonian` under compact `U` and convex `velocitySet`. -/
theorem isMinOn_augFollowerHamiltonian_of_isCompact (J₀ : Euc[p] → ℝ) (α : ℝ) {β γ₂ : ℝ}
    (Ω₁ Ω₂ : Set ℝ) (u₁ : ℝ → Euc[p]) {t : ℝ} (θBar p₂ v₂Bar : Euc[p]) {U : Set Euc[p]}
    (hne : U.Nonempty) (hU_comp : IsCompact U) (hvel : Convex ℝ (velocitySet J₀ U θBar))
    (ht : t ∈ Ω₂) (hβ : 0 < β) (hγ₂ : 0 ≤ γ₂) :
    let hconv : Convex ℝ U := (convex_velocitySet_iff J₀ U θBar).mp hvel
    IsMinOn (fun v₂ ↦ augFollowerHamiltonian J₀ α β γ₂ Ω₁ Ω₂ u₁ t θBar p₂ θBar v₂Bar v₂) U
        (euclideanProj U hne hU_comp.isClosed hconv (augFollowerTarget β γ₂ p₂ v₂Bar)) ∧
      (∀ v₂ ∈ U,
        IsMinOn (fun w ↦ augFollowerHamiltonian J₀ α β γ₂ Ω₁ Ω₂ u₁ t θBar p₂ θBar v₂Bar w) U v₂ ↔
          v₂ = euclideanProj U hne hU_comp.isClosed hconv (augFollowerTarget β γ₂ p₂ v₂Bar)) ∧
      (augFollowerTarget β γ₂ p₂ v₂Bar ∈ U →
        euclideanProj U hne hU_comp.isClosed hconv (augFollowerTarget β γ₂ p₂ v₂Bar) =
          augFollowerTarget β γ₂ p₂ v₂Bar) := by
  intro hconv
  obtain ⟨hmin, huniq⟩ := isMinOn_augFollowerHamiltonian_iff_eq_euclideanProj J₀ α Ω₁ Ω₂ u₁
    θBar p₂ v₂Bar U hne hU_comp.isClosed hconv ht hβ hγ₂
  exact ⟨hmin, huniq, fun hmem ↦ euclideanProj_eq_self U hne hU_comp.isClosed hconv hmem⟩
/-- Unique minimization of `augLeaderHamiltonian` on `U` by `euclideanProj` (`t ∈ Ω₁`, `0 < γ₁`). -/
theorem isMinOn_augLeaderHamiltonian_iff_eq_euclideanProj (J₀ : Euc[p] → ℝ) {γ₁ : ℝ}
    (Ω₁ Ω₂ : Set ℝ) (u₂ : ℝ → Euc[p]) {t : ℝ} (θBar p₁ v₁Bar : Euc[p]) (U : Set Euc[p])
    (hne : U.Nonempty) (hclosed : IsClosed U) (hconv : Convex ℝ U) (ht : t ∈ Ω₁) (hγ₁ : 0 < γ₁) :
    IsMinOn (fun v₁ ↦ augLeaderHamiltonian J₀ γ₁ Ω₁ Ω₂ u₂ t θBar p₁ θBar v₁Bar v₁) U
        (euclideanProj U hne hclosed hconv (augLeaderTarget γ₁ p₁ v₁Bar)) ∧
      ∀ v₁ ∈ U,
        IsMinOn (fun w ↦ augLeaderHamiltonian J₀ γ₁ Ω₁ Ω₂ u₂ t θBar p₁ θBar v₁Bar w) U v₁ ↔
          v₁ = euclideanProj U hne hclosed hconv (augLeaderTarget γ₁ p₁ v₁Bar) :=
  isMinOn_shifted_sq_iff_eq_euclideanProj U hne hclosed hconv hγ₁
    (augLeaderTarget γ₁ p₁ v₁Bar) fun v ↦
      augLeaderHamiltonian_complete_sq J₀ Ω₁ Ω₂ u₂ θBar p₁ v₁Bar v ht hγ₁
/-- Unique minimization of `augLeaderHamiltonian` under compact `U` and convex `velocitySet`. -/
theorem isMinOn_augLeaderHamiltonian_of_isCompact (J₀ : Euc[p] → ℝ) {γ₁ : ℝ} (Ω₁ Ω₂ : Set ℝ)
    (u₂ : ℝ → Euc[p]) {t : ℝ} (θBar p₁ v₁Bar : Euc[p]) {U : Set Euc[p]} (hne : U.Nonempty)
    (hU_comp : IsCompact U) (hvel : Convex ℝ (velocitySet J₀ U θBar)) (ht : t ∈ Ω₁) (hγ₁ : 0 < γ₁) :
    let hconv : Convex ℝ U := (convex_velocitySet_iff J₀ U θBar).mp hvel
    IsMinOn (fun v₁ ↦ augLeaderHamiltonian J₀ γ₁ Ω₁ Ω₂ u₂ t θBar p₁ θBar v₁Bar v₁) U
        (euclideanProj U hne hU_comp.isClosed hconv (augLeaderTarget γ₁ p₁ v₁Bar)) ∧
      (∀ v₁ ∈ U,
        IsMinOn (fun w ↦ augLeaderHamiltonian J₀ γ₁ Ω₁ Ω₂ u₂ t θBar p₁ θBar v₁Bar w) U v₁ ↔
          v₁ = euclideanProj U hne hU_comp.isClosed hconv (augLeaderTarget γ₁ p₁ v₁Bar)) ∧
      (augLeaderTarget γ₁ p₁ v₁Bar ∈ U →
        euclideanProj U hne hU_comp.isClosed hconv (augLeaderTarget γ₁ p₁ v₁Bar) =
          augLeaderTarget γ₁ p₁ v₁Bar) := by
  intro hconv
  obtain ⟨hmin, huniq⟩ := isMinOn_augLeaderHamiltonian_iff_eq_euclideanProj J₀ Ω₁ Ω₂ u₂
    θBar p₁ v₁Bar U hne hU_comp.isClosed hconv ht hγ₁
  exact ⟨hmin, huniq, fun hmem ↦ euclideanProj_eq_self U hne hU_comp.isClosed hconv hmem⟩
private lemma isMinOn_quadratic_expansion_iff {U : Set Euc[p]} {vBar g : Euc[p]} {c : ℝ}
    {f : Euc[p] → ℝ} (hconv : Convex ℝ U) (hvBar : vBar ∈ U) (hc : 0 ≤ c)
    (hexp : ∀ v, f v - f vBar = inner ℝ g (v - vBar) + (c / 2) * ‖v - vBar‖ ^ 2) :
    IsMinOn f U vBar ↔ ∀ v ∈ U, 0 ≤ inner ℝ g (v - vBar) := by
  constructor
  · intro hmin v hv; by_contra hlt; rw [not_le] at hlt
    let D := c * ‖v - vBar‖ ^ 2 + 1
    have hD_pos : 0 < D := by positivity
    let τ := min (1 : ℝ) ((-inner ℝ g (v - vBar)) / D)
    have hτ_pos : 0 < τ := lt_min zero_lt_one (div_pos (by linarith) hD_pos)
    have hτ_le2 : τ * D ≤ -inner ℝ g (v - vBar) :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hD_pos.le).trans_eq
        (div_mul_cancel₀ _ hD_pos.ne')
    let vτ := (1 - τ) • vBar + τ • v
    have hvτ_mem : vτ ∈ U := hconv hvBar hv (sub_nonneg.mpr (min_le_left _ _)) hτ_pos.le
      (sub_add_cancel 1 τ)
    have hvτ_sub : vτ - vBar = τ • (v - vBar) := by simp only [vτ]; module
    have hge : 0 ≤ f vτ - f vBar := sub_nonneg.mpr (hmin hvτ_mem)
    rw [hexp vτ, hvτ_sub, inner_smul_right, norm_smul, Real.norm_of_nonneg hτ_pos.le,
      mul_pow] at hge
    have hstep : 0 ≤ inner ℝ g (v - vBar) + (c / 2) * τ * ‖v - vBar‖ ^ 2 := by nlinarith
    have h1 : (c / 2) * τ * ‖v - vBar‖ ^ 2 ≤ (1 / 2) * (τ * D) := by
      simp only [D]; nlinarith [sq_nonneg ‖v - vBar‖]
    linarith
  · intro hvi v hv; change f vBar ≤ f v
    have hge : 0 ≤ f v - f vBar := by
      rw [hexp v]; exact add_nonneg (hvi v hv) (mul_nonneg (by linarith) (sq_nonneg _))
    linarith
private lemma forall_inner_nonneg_interior_iff {U : Set Euc[p]} {vBar g : Euc[p]}
    (hv_int : vBar ∈ interior U) : (∀ v ∈ U, 0 ≤ inner ℝ g (v - vBar)) ↔ g = 0 := by
  refine ⟨fun hvi ↦ ?_, fun hg v _ ↦ by simp [hg]⟩
  by_contra hg_ne
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hv_int)
  have hgnorm : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
  let δ := ε / (2 * ‖g‖)
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  let v := vBar - δ • g
  have hv_mem : v ∈ U := hball (by
    rw [Metric.mem_ball, dist_eq_norm, show v - vBar = -(δ • g) by simp [v], norm_neg, norm_smul,
      Real.norm_of_nonneg hδ_pos.le]
    have hcalc : δ * ‖g‖ = ε / 2 := by simp only [δ]; field_simp [hgnorm.ne']
    linarith)
  have hge := hvi v hv_mem
  rw [show v - vBar = -(δ • g) by simp [v], inner_neg_right, inner_smul_right,
    real_inner_self_eq_norm_sq] at hge
  linarith [mul_pos hδ_pos (sq_pos_of_pos hgnorm)]
/-- Fixed-point optimality equivalence for the follower (`t ∈ Ω₂`, `0 < β`, `0 ≤ γ₂`). -/
theorem isMinOn_augFollowerHamiltonian_self_iff (J₀ : Euc[p] → ℝ) (α : ℝ) {β γ₂ : ℝ}
    (Ω₁ Ω₂ : Set ℝ) (u₁ : ℝ → Euc[p]) {t : ℝ} (θBar p₂ : Euc[p]) {v₂Bar : Euc[p]} {U : Set Euc[p]}
    (ht : t ∈ Ω₂) (hβ : 0 < β) (hγ₂ : 0 ≤ γ₂) (hconv : Convex ℝ U) (hv₂Bar : v₂Bar ∈ U) :
    IsMinOn (fun v₂ ↦ augFollowerHamiltonian J₀ α β γ₂ Ω₁ Ω₂ u₁ t θBar p₂ θBar v₂Bar v₂) U v₂Bar ↔
      ∀ v ∈ U, 0 ≤ inner ℝ
        (gradient (fun w ↦ followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t θBar p₂ w) v₂Bar)
        (v - v₂Bar) := by
  refine isMinOn_quadratic_expansion_iff hconv hv₂Bar (c := β + γ₂) (by linarith) fun v ↦ ?_
  rw [augFollowerHamiltonian_state_same, augFollowerHamiltonian_nominal,
    followerHamiltonian_apply, followerHamiltonian_apply, gradient_followerHamiltonian_control]
  simp only [indicator_of_mem ht]
  rw [show ‖v‖ ^ 2 = ‖v₂Bar + (v - v₂Bar)‖ ^ 2 from congrArg (fun z ↦ ‖z‖ ^ 2) (by abel),
    norm_add_sq_real, inner_add_left (-gradient J₀ θBar + Ω₁.indicator u₁ t) v p₂,
    inner_add_left (-gradient J₀ θBar + Ω₁.indicator u₁ t) v₂Bar p₂,
    inner_add_left p₂ (β • v₂Bar), inner_smul_left, RCLike.conj_to_real,
    real_inner_comm (v - v₂Bar) p₂, inner_sub_left v v₂Bar p₂]; ring
/-- Interior fixed-point optimality equivalence for the follower (`v₂Bar ∈ interior U`). -/
theorem isMinOn_augFollowerHamiltonian_self_interior_iff (J₀ : Euc[p] → ℝ) (α : ℝ) {β γ₂ : ℝ}
    (Ω₁ Ω₂ : Set ℝ) (u₁ : ℝ → Euc[p]) {t : ℝ} (θBar p₂ : Euc[p]) {v₂Bar : Euc[p]} {U : Set Euc[p]}
    (ht : t ∈ Ω₂) (hβ : 0 < β) (hγ₂ : 0 ≤ γ₂) (hconv : Convex ℝ U)
    (hv₂Bar : v₂Bar ∈ interior U) :
    IsMinOn (fun v₂ ↦ augFollowerHamiltonian J₀ α β γ₂ Ω₁ Ω₂ u₁ t θBar p₂ θBar v₂Bar v₂) U v₂Bar ↔
      gradient (fun w ↦ followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t θBar p₂ w) v₂Bar = 0 :=
  (isMinOn_augFollowerHamiltonian_self_iff J₀ α Ω₁ Ω₂ u₁ θBar p₂ ht hβ hγ₂ hconv
    (interior_subset hv₂Bar)).trans (forall_inner_nonneg_interior_iff hv₂Bar)
/-- Fixed-point optimality equivalence for the leader (`t ∈ Ω₁`, `γ₁ ∈ Ioo 0 1`). -/
theorem isMinOn_augLeaderHamiltonian_self_iff (J₀ : Euc[p] → ℝ) {γ₁ : ℝ} (Ω₁ Ω₂ : Set ℝ)
    (u₂ : ℝ → Euc[p]) {t : ℝ} (θBar p₁ : Euc[p]) {v₁Bar : Euc[p]} {U : Set Euc[p]}
    (ht : t ∈ Ω₁) (hγ₁ : γ₁ ∈ Ioo (0 : ℝ) 1) (hconv : Convex ℝ U) (hv₁Bar : v₁Bar ∈ U) :
    IsMinOn (fun v₁ ↦ augLeaderHamiltonian J₀ γ₁ Ω₁ Ω₂ u₂ t θBar p₁ θBar v₁Bar v₁) U v₁Bar ↔
      ∀ v ∈ U, 0 ≤ inner ℝ
        (gradient (fun w ↦ leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t θBar p₁ w) v₁Bar) (v - v₁Bar) := by
  refine isMinOn_quadratic_expansion_iff hconv hv₁Bar (c := γ₁) hγ₁.1.le fun v ↦ ?_
  rw [augLeaderHamiltonian_state_same, augLeaderHamiltonian_nominal,
    leaderHamiltonian_apply, leaderHamiltonian_apply, gradient_leaderHamiltonian_control]
  simp only [indicator_of_mem ht]
  rw [add_right_comm (-gradient J₀ θBar) v, add_right_comm (-gradient J₀ θBar) v₁Bar,
    inner_add_left (-gradient J₀ θBar + Ω₂.indicator u₂ t) v p₁,
    inner_add_left (-gradient J₀ θBar + Ω₂.indicator u₂ t) v₁Bar p₁,
    real_inner_comm (v - v₁Bar) p₁, inner_sub_left v v₁Bar p₁]; ring
/-- Interior fixed-point optimality equivalence for the leader (`v₁Bar ∈ interior U`). -/
theorem isMinOn_augLeaderHamiltonian_self_interior_iff (J₀ : Euc[p] → ℝ) {γ₁ : ℝ} (Ω₁ Ω₂ : Set ℝ)
    (u₂ : ℝ → Euc[p]) {t : ℝ} (θBar p₁ : Euc[p]) {v₁Bar : Euc[p]} {U : Set Euc[p]}
    (ht : t ∈ Ω₁) (hγ₁ : γ₁ ∈ Ioo (0 : ℝ) 1) (hconv : Convex ℝ U)
    (hv₁Bar : v₁Bar ∈ interior U) :
    IsMinOn (fun v₁ ↦ augLeaderHamiltonian J₀ γ₁ Ω₁ Ω₂ u₂ t θBar p₁ θBar v₁Bar v₁) U v₁Bar ↔
      gradient (fun w ↦ leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t θBar p₁ w) v₁Bar = 0 :=
  (isMinOn_augLeaderHamiltonian_self_iff J₀ Ω₁ Ω₂ u₂ θBar p₁ ht hγ₁ hconv
    (interior_subset hv₁Bar)).trans (forall_inner_nonneg_interior_iff hv₁Bar)

end AuxiliaryMinimization

/-! ### Classical versus augmented successive-approximation updates and Hilbert contraction -/

section UpdatesAndContraction
variable {p : ℕ}
/-- Pointwise follower control update step of the classical algorithm `ALGORITHM - O`. -/
noncomputable def algoOFollowerStep (J₀ : Euc[p] → ℝ) (α β γ₂ : ℝ) (Ω₁ Ω₂ : Set ℝ)
    (u₁ θ p₂ u₂ : ℝ → Euc[p]) (t : ℝ) : Euc[p] :=
  u₂ t + γ₂ • gradient (fun w ↦ followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t (θ t) (p₂ t) w) (u₂ t)
theorem algoOFollowerStep_def (J₀ : Euc[p] → ℝ) (α β γ₂ : ℝ) (Ω₁ Ω₂ : Set ℝ)
    (u₁ θ p₂ u₂ : ℝ → Euc[p]) : algoOFollowerStep J₀ α β γ₂ Ω₁ Ω₂ u₁ θ p₂ u₂ = fun t ↦
      u₂ t + γ₂ • gradient (fun w ↦ followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t (θ t) (p₂ t) w)
        (u₂ t) := by rfl
@[simp, grind =] theorem algoOFollowerStep_apply (J₀ : Euc[p] → ℝ) (α β γ₂ : ℝ) (Ω₁ Ω₂ : Set ℝ)
    (u₁ θ p₂ u₂ : ℝ → Euc[p]) (t : ℝ) :
    algoOFollowerStep J₀ α β γ₂ Ω₁ Ω₂ u₁ θ p₂ u₂ t =
      u₂ t + γ₂ • Ω₂.indicator (fun _ ↦ p₂ t + β • u₂ t) t := by
  simp only [algoOFollowerStep_def, gradient_followerHamiltonian_control]
/-- Pointwise leader control update step of the classical algorithm `ALGORITHM - O`. -/
noncomputable def algoOLeaderStep (J₀ : Euc[p] → ℝ) (γ₁ : ℝ) (Ω₁ Ω₂ : Set ℝ)
    (u₂ θ p₁ u₁ : ℝ → Euc[p]) (t : ℝ) : Euc[p] :=
  u₁ t + γ₁ • gradient (fun w ↦ leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t (θ t) (p₁ t) w) (u₁ t)
theorem algoOLeaderStep_def (J₀ : Euc[p] → ℝ) (γ₁ : ℝ) (Ω₁ Ω₂ : Set ℝ)
    (u₂ θ p₁ u₁ : ℝ → Euc[p]) : algoOLeaderStep J₀ γ₁ Ω₁ Ω₂ u₂ θ p₁ u₁ = fun t ↦
      u₁ t + γ₁ • gradient (fun w ↦ leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t (θ t) (p₁ t) w) (u₁ t) := by
  rfl
@[simp, grind =] theorem algoOLeaderStep_apply (J₀ : Euc[p] → ℝ) (γ₁ : ℝ) (Ω₁ Ω₂ : Set ℝ)
    (u₂ θ p₁ u₁ : ℝ → Euc[p]) (t : ℝ) :
    algoOLeaderStep J₀ γ₁ Ω₁ Ω₂ u₂ θ p₁ u₁ t = u₁ t + γ₁ • Ω₁.indicator (fun _ ↦ p₁ t) t := by
  simp only [algoOLeaderStep_def, gradient_leaderHamiltonian_control]
/-- Pointwise follower control update of `ALGORITHM - 1` projecting `augFollowerTarget` onto `U`. -/
noncomputable def algo1FollowerControlUpdate (U : Set Euc[p]) (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) (β γ₂ : ℝ) (p₂ u₂Bar : ℝ → Euc[p]) (t : ℝ) :
    Euc[p] := euclideanProj U hne hclosed hconv (augFollowerTarget β γ₂ (p₂ t) (u₂Bar t))
theorem algo1FollowerControlUpdate_def (U : Set Euc[p]) (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) (β γ₂ : ℝ) (p₂ u₂Bar : ℝ → Euc[p]) :
    algo1FollowerControlUpdate U hne hclosed hconv β γ₂ p₂ u₂Bar =
      fun t ↦ euclideanProj U hne hclosed hconv (augFollowerTarget β γ₂ (p₂ t) (u₂Bar t)) := by
  rfl
@[simp, grind =] theorem algo1FollowerControlUpdate_apply (U : Set Euc[p]) (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) (β γ₂ : ℝ) (p₂ u₂Bar : ℝ → Euc[p]) (t : ℝ) :
    algo1FollowerControlUpdate U hne hclosed hconv β γ₂ p₂ u₂Bar t =
      euclideanProj U hne hclosed hconv ((β + γ₂)⁻¹ • (γ₂ • u₂Bar t - p₂ t)) := by rfl
/-- Pointwise leader control update of `ALGORITHM - 1` projecting `augLeaderTarget` onto `U`. -/
noncomputable def algo1LeaderControlUpdate (U : Set Euc[p]) (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) (γ₁ : ℝ) (p₁ u₁Bar : ℝ → Euc[p]) (t : ℝ) :
    Euc[p] := euclideanProj U hne hclosed hconv (augLeaderTarget γ₁ (p₁ t) (u₁Bar t))
theorem algo1LeaderControlUpdate_def (U : Set Euc[p]) (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) (γ₁ : ℝ) (p₁ u₁Bar : ℝ → Euc[p]) :
    algo1LeaderControlUpdate U hne hclosed hconv γ₁ p₁ u₁Bar =
      fun t ↦ euclideanProj U hne hclosed hconv (augLeaderTarget γ₁ (p₁ t) (u₁Bar t)) := by rfl
@[simp, grind =] theorem algo1LeaderControlUpdate_apply (U : Set Euc[p]) (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) (γ₁ : ℝ) (p₁ u₁Bar : ℝ → Euc[p]) (t : ℝ) :
    algo1LeaderControlUpdate U hne hclosed hconv γ₁ p₁ u₁Bar t =
      euclideanProj U hne hclosed hconv (u₁Bar t - γ₁⁻¹ • p₁ t) := by rfl
/-- Pointwise minimization of `augFollowerHamiltonian` on `U` by `algo1FollowerControlUpdate`. -/
theorem isMinOn_algo1FollowerControlUpdate (J₀ : Euc[p] → ℝ) (α : ℝ) {β γ₂ : ℝ} (Ω₁ Ω₂ : Set ℝ)
    (u₁ θBar p₂ u₂Bar : ℝ → Euc[p]) (U : Set Euc[p]) (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) (hβ : 0 < β) (hγ₂ : 0 ≤ γ₂) (t : ℝ) :
    IsMinOn (fun v₂ ↦ augFollowerHamiltonian J₀ α β γ₂ Ω₁ Ω₂ u₁ t (θBar t) (p₂ t) (θBar t)
        (u₂Bar t) v₂) U (algo1FollowerControlUpdate U hne hclosed hconv β γ₂ p₂ u₂Bar t) := by
  by_cases ht : t ∈ Ω₂
  · exact (isMinOn_augFollowerHamiltonian_iff_eq_euclideanProj J₀ α Ω₁ Ω₂ u₁ (θBar t) (p₂ t)
      (u₂Bar t) U hne hclosed hconv ht hβ hγ₂).1
  · intro v₂ _
    change augFollowerHamiltonian J₀ α β γ₂ Ω₁ Ω₂ u₁ t (θBar t) (p₂ t) (θBar t) (u₂Bar t)
        (algo1FollowerControlUpdate U hne hclosed hconv β γ₂ p₂ u₂Bar t) ≤
      augFollowerHamiltonian J₀ α β γ₂ Ω₁ Ω₂ u₁ t (θBar t) (p₂ t) (θBar t) (u₂Bar t) v₂
    rw [augFollowerHamiltonian_state_same, augFollowerHamiltonian_state_same,
      followerHamiltonian_apply, followerHamiltonian_apply]; simp [ht]
/-- Pointwise minimization of `augLeaderHamiltonian` on `U` by `algo1LeaderControlUpdate`. -/
theorem isMinOn_algo1LeaderControlUpdate (J₀ : Euc[p] → ℝ) {γ₁ : ℝ} (Ω₁ Ω₂ : Set ℝ)
    (u₂ θBar p₁ u₁Bar : ℝ → Euc[p]) (U : Set Euc[p]) (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) (hγ₁ : 0 < γ₁) (t : ℝ) :
    IsMinOn (fun v₁ ↦ augLeaderHamiltonian J₀ γ₁ Ω₁ Ω₂ u₂ t (θBar t) (p₁ t) (θBar t)
        (u₁Bar t) v₁) U (algo1LeaderControlUpdate U hne hclosed hconv γ₁ p₁ u₁Bar t) := by
  by_cases ht : t ∈ Ω₁
  · exact (isMinOn_augLeaderHamiltonian_iff_eq_euclideanProj J₀ Ω₁ Ω₂ u₂ (θBar t) (p₁ t)
      (u₁Bar t) U hne hclosed hconv ht hγ₁).1
  · intro v₁ _
    change augLeaderHamiltonian J₀ γ₁ Ω₁ Ω₂ u₂ t (θBar t) (p₁ t) (θBar t) (u₁Bar t)
        (algo1LeaderControlUpdate U hne hclosed hconv γ₁ p₁ u₁Bar t) ≤
      augLeaderHamiltonian J₀ γ₁ Ω₁ Ω₂ u₂ t (θBar t) (p₁ t) (θBar t) (u₁Bar t) v₁
    rw [augLeaderHamiltonian_state_same, augLeaderHamiltonian_state_same,
      leaderHamiltonian_apply, leaderHamiltonian_apply]; simp [ht]
private lemma isAdmissibleControl_comp_euclideanProj {T : ℝ} (U : Set Euc[p]) (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) {y : ℝ → Euc[p]}
    (hy_top : MemLp y ⊤ (volume.restrict (Icc 0 T))) :
    IsAdmissibleControl T U (fun t ↦ euclideanProj U hne hclosed hconv (y t)) := by
  have hlip := lipschitzWith_euclideanProj U hne hclosed hconv
  have hmeas := hlip.continuous.comp_aestronglyMeasurable hy_top.aestronglyMeasurable
  rcases hne with ⟨u₀, hu₀⟩
  have hbound_pt : ∀ t, ‖euclideanProj U ⟨u₀, hu₀⟩ hclosed hconv (y t)‖ ≤ ‖y t‖ + 2 * ‖u₀‖ :=
    fun t ↦ by
      have hd := hlip.dist_le_mul (y t) u₀
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
        euclideanProj_eq_self U ⟨u₀, hu₀⟩ hclosed hconv hu₀] at hd
      linarith [norm_le_norm_sub_add (euclideanProj U ⟨u₀, hu₀⟩ hclosed hconv (y t)) u₀,
        norm_sub_le (y t) u₀]
  exact (isAdmissibleControl_iff T U _).mpr ⟨hmeas,
    (hy_top.norm.add (memLp_top_const (2 * ‖u₀‖))).mono' hmeas (Eventually.of_forall hbound_pt),
    Eventually.of_forall fun t ↦ euclideanProj_mem U ⟨u₀, hu₀⟩ hclosed hconv (y t)⟩
/-- `algo1FollowerControlUpdate` preserves `IsAdmissibleControl T U` whenever `p₂ ∈ L^\infty`. -/
theorem isAdmissibleControl_algo1FollowerControlUpdate {T : ℝ} (U : Set Euc[p]) (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) (β γ₂ : ℝ) {p₂ u₂Bar : ℝ → Euc[p]}
    (hp₂ : MemLp p₂ ⊤ (volume.restrict (Icc 0 T))) (hu₂Bar : IsAdmissibleControl T U u₂Bar) :
    IsAdmissibleControl T U (algo1FollowerControlUpdate U hne hclosed hconv β γ₂ p₂ u₂Bar) := by
  rw [algo1FollowerControlUpdate_def]
  exact isAdmissibleControl_comp_euclideanProj U hne hclosed hconv
    (((hu₂Bar.memLp_top.const_smul γ₂).sub hp₂).const_smul (β + γ₂)⁻¹)
/-- `algo1LeaderControlUpdate` preserves `IsAdmissibleControl T U` whenever `p₁ ∈ L^\infty`. -/
theorem isAdmissibleControl_algo1LeaderControlUpdate {T : ℝ} (U : Set Euc[p]) (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) (γ₁ : ℝ) {p₁ u₁Bar : ℝ → Euc[p]}
    (hp₁ : MemLp p₁ ⊤ (volume.restrict (Icc 0 T))) (hu₁Bar : IsAdmissibleControl T U u₁Bar) :
    IsAdmissibleControl T U (algo1LeaderControlUpdate U hne hclosed hconv γ₁ p₁ u₁Bar) := by
  rw [algo1LeaderControlUpdate_def]
  exact isAdmissibleControl_comp_euclideanProj U hne hclosed hconv
    (hu₁Bar.memLp_top.sub (hp₁.const_smul γ₁⁻¹))

/-! #### Benchmark linear-quadratic follower problem and strict Hilbert-space contraction -/

/-- Forward state `θ_u(t) = θ₀ + ∫ s in 0..t, u s` of the scalar LQ follower problem. -/
noncomputable def lqFollowerState (θ₀ : Euc[1]) (u : ℝ → Euc[1]) (t : ℝ) : Euc[1] :=
  θ₀ + ∫ s in 0..t, u s
theorem lqFollowerState_def (θ₀ : Euc[1]) (u : ℝ → Euc[1]) :
    lqFollowerState θ₀ u = fun t ↦ θ₀ + ∫ s in 0..t, u s := by rfl
@[simp, grind =] theorem lqFollowerState_apply (θ₀ : Euc[1]) (u : ℝ → Euc[1]) (t : ℝ) :
    lqFollowerState θ₀ u t = θ₀ + ∫ s in 0..t, u s := by rfl
/-- Backward costate `p₂_u(t) = 4 • ∫ s in t..1, θ_u(s)` of the scalar LQ follower problem. -/
noncomputable def lqFollowerCostate (θ₀ : Euc[1]) (u : ℝ → Euc[1]) (t : ℝ) : Euc[1] :=
  (4 : ℝ) • ∫ s in t..1, lqFollowerState θ₀ u s
theorem lqFollowerCostate_def (θ₀ : Euc[1]) (u : ℝ → Euc[1]) :
    lqFollowerCostate θ₀ u = fun t ↦ (4 : ℝ) • ∫ s in t..1, lqFollowerState θ₀ u s := by rfl
@[simp, grind =] theorem lqFollowerCostate_apply (θ₀ : Euc[1]) (u : ℝ → Euc[1]) (t : ℝ) :
    lqFollowerCostate θ₀ u t = (4 : ℝ) • ∫ s in t..1, (θ₀ + ∫ τ in 0..s, u τ) := by rfl
/-- Un-augmented (`γ₂ = 0`, `β = 1`) follower sweep `u ↦ -p₂_u`. -/
noncomputable def lqUnaugFollowerSweep (θ₀ : Euc[1]) (u : ℝ → Euc[1]) (t : ℝ) : Euc[1] :=
  augFollowerTarget 1 0 (lqFollowerCostate θ₀ u t) (u t)
theorem lqUnaugFollowerSweep_def (θ₀ : Euc[1]) (u : ℝ → Euc[1]) :
    lqUnaugFollowerSweep θ₀ u =
      fun t ↦ augFollowerTarget 1 0 (lqFollowerCostate θ₀ u t) (u t) := by rfl
@[simp, grind =] theorem lqUnaugFollowerSweep_apply (θ₀ : Euc[1]) (u : ℝ → Euc[1]) (t : ℝ) :
    lqUnaugFollowerSweep θ₀ u t = -lqFollowerCostate θ₀ u t := by simp [lqUnaugFollowerSweep_def]
/-- Fundamental cosine eigenmode `u₀(t) = single 0 (cos (π t / 2))` on `[0, 1]`. -/
noncomputable def lqFollowerEigenmode (t : ℝ) : Euc[1] :=
  EuclideanSpace.single 0 (Real.cos (Real.pi * t / 2))
theorem lqFollowerEigenmode_def :
    lqFollowerEigenmode = fun t ↦ EuclideanSpace.single 0 (Real.cos (Real.pi * t / 2)) := by rfl
@[simp, grind =] theorem lqFollowerEigenmode_apply (t : ℝ) :
    lqFollowerEigenmode t = EuclideanSpace.single 0 (Real.cos (Real.pi * t / 2)) := by rfl
private lemma gradient_zero_fn : gradient (0 : Euc[1] → ℝ) = 0 :=
  funext fun x ↦ (hasGradientAt_const x (0 : ℝ)).gradient
/-- `lqFollowerState θ₀ u` agrees on `[0, 1]` with `controlledTrajectory` for `J₀ = 0`, `Ω₁ = ∅`,
`Ω₂ = Icc 0 1`, and `u₁ = 0`. -/
theorem lqFollowerState_eqOn_controlledTrajectory (θ₀ : Euc[1]) {u : ℝ → Euc[1]}
    (hu : IntegrableOn u (Icc 0 1) volume) :
    EqOn (lqFollowerState θ₀ u)
      (controlledTrajectory 0 0 1 θ₀ (splitControl ∅ (Icc 0 1) 0 u)) (Icc 0 1) := by
  have hL : LipschitzWith 0 (gradient (0 : Euc[1] → ℝ)) := by
    rw [gradient_zero_fn]; exact LipschitzWith.const 0
  have hsplit_eq : EqOn (splitControl ∅ (Icc 0 1) 0 u) u (Icc 0 1) := fun s hs ↦ by
    rw [splitControl_apply, indicator_empty, zero_add, indicator_of_mem hs]
  intro t ht
  rw [controlledTrajectory_eq_add_intervalIntegral θ₀ zero_le_one hL
    (hu.congr_fun hsplit_eq.symm measurableSet_Icc) t ht, lqFollowerState_apply]
  congr 1; refine (intervalIntegral.integral_congr fun s hs ↦ ?_).symm
  rw [uIcc_of_le ht.1] at hs
  rw [gradient_zero_fn, Pi.zero_apply, neg_zero, zero_add, hsplit_eq ⟨hs.1, hs.2.trans ht.2⟩]
private noncomputable def single_clm : ℝ →L[ℝ] Euc[1] :=
  ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (EuclideanSpace.single 0 (1 : ℝ))
private lemma single_clm_eq (r : ℝ) : EuclideanSpace.single 0 r = single_clm r :=
  ext_inner_left ℝ fun v ↦ by simp [single_clm, EuclideanSpace.inner_single_right, inner_smul_right]
/-- Eigenmode amplification under `lqUnaugFollowerSweep 0` (`γ₂ = 0`). -/
theorem lqUnaugFollowerSweep_smul_eigenmode (c : ℝ) :
    lqUnaugFollowerSweep 0 (c • lqFollowerEigenmode) =
      (-(16 / Real.pi ^ 2) * c) • lqFollowerEigenmode := by
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hint_cos : ∀ s : ℝ, (∫ τ in 0..s, Real.cos (Real.pi * τ / 2)) =
      (2 / Real.pi) * Real.sin (Real.pi * s / 2) := fun s ↦ by
    have hd : ∀ x ∈ uIcc 0 s, HasDerivAt (fun τ ↦ (2 / Real.pi) * Real.sin (Real.pi * τ / 2))
        (Real.cos (Real.pi * x / 2)) x := fun x _ ↦
      (((Real.hasDerivAt_sin (Real.pi * x / 2)).comp x
        (((hasDerivAt_id x).const_mul Real.pi).div_const 2)).const_mul
        (2 / Real.pi)).congr_deriv (by field_simp [hpi_ne])
    have hc : IntervalIntegrable (fun τ ↦ Real.cos (Real.pi * τ / 2)) volume 0 s :=
      (Real.continuous_cos.comp
        ((continuous_const.mul continuous_id).div_const 2)).intervalIntegrable 0 s
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc]; simp
  have hint_sin : ∀ t : ℝ, (∫ s in t..1, Real.sin (Real.pi * s / 2)) =
      (2 / Real.pi) * Real.cos (Real.pi * t / 2) := fun t ↦ by
    have hd : ∀ x ∈ uIcc t 1, HasDerivAt (fun s ↦ -(2 / Real.pi) * Real.cos (Real.pi * s / 2))
        (Real.sin (Real.pi * x / 2)) x := fun x _ ↦
      (((Real.hasDerivAt_cos (Real.pi * x / 2)).comp x
        (((hasDerivAt_id x).const_mul Real.pi).div_const 2)).const_mul
        (-(2 / Real.pi))).congr_deriv (by field_simp [hpi_ne])
    have hc : IntervalIntegrable (fun s ↦ Real.sin (Real.pi * s / 2)) volume t 1 :=
      (Real.continuous_sin.comp
        ((continuous_const.mul continuous_id).div_const 2)).intervalIntegrable t 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc, mul_one, Real.cos_pi_div_two]; ring
  funext t
  have hstate : ∀ s : ℝ, (0 : Euc[1]) + (∫ τ in 0..s, (c • lqFollowerEigenmode) τ) =
      single_clm (c * ((2 / Real.pi) * Real.sin (Real.pi * s / 2))) := fun s ↦ by
    rw [zero_add, show (fun τ ↦ (c • lqFollowerEigenmode) τ) =
        fun τ ↦ single_clm (c * Real.cos (Real.pi * τ / 2)) from funext fun τ ↦ by
      rw [Pi.smul_apply, lqFollowerEigenmode_apply, single_clm_eq, ← single_clm.map_smul,
        smul_eq_mul]]
    have hci : IntervalIntegrable (fun τ ↦ c * Real.cos (Real.pi * τ / 2)) volume 0 s :=
      (continuous_const.mul (Real.continuous_cos.comp
        ((continuous_const.mul continuous_id).div_const 2))).intervalIntegrable 0 s
    rw [single_clm.intervalIntegral_comp_comm hci, intervalIntegral.integral_const_mul, hint_cos]
  rw [lqUnaugFollowerSweep_apply, lqFollowerCostate_apply]; simp_rw [hstate]
  have hsi : IntervalIntegrable
      (fun s ↦ c * ((2 / Real.pi) * Real.sin (Real.pi * s / 2))) volume t 1 :=
    (continuous_const.mul (continuous_const.mul (Real.continuous_sin.comp
      ((continuous_const.mul continuous_id).div_const 2)))).intervalIntegrable t 1
  rw [single_clm.intervalIntegral_comp_comm hsi, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hint_sin, ← single_clm.map_smul, ← single_clm.map_neg,
    Pi.smul_apply, lqFollowerEigenmode_apply, single_clm_eq, ← single_clm.map_smul]
  congr 1; simp only [smul_eq_mul]; field_simp [hpi_ne]; ring
private noncomputable abbrev lqMeasure : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
private instance : IsFiniteMeasure lqMeasure :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
private lemma integrableOn_of_lp (w : Lp Euc[1] 2 lqMeasure) :
    IntegrableOn w (Icc (0 : ℝ) 1) volume := (Lp.memLp w).integrable one_le_two
private noncomputable def volterraRaw (f : ℝ → Euc[1]) (t : ℝ) : Euc[1] := ∫ s in 0..t, f s
private noncomputable def volterraAdjRaw (f : ℝ → Euc[1]) (t : ℝ) : Euc[1] := ∫ s in t..1, f s
private lemma continuousOn_volterraRaw (w : Lp Euc[1] 2 lqMeasure) :
    ContinuousOn (volterraRaw w) (Icc (0 : ℝ) 1) :=
  uIcc_of_le (zero_le_one' ℝ) ▸
    ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := volterraRaw w) zero_le_one (integrableOn_of_lp w)).mpr fun _ _ ↦ by
        simp [volterraRaw]).1.continuousOn
private lemma continuousOn_volterraAdjRaw (w : Lp Euc[1] 2 lqMeasure) :
    ContinuousOn (volterraAdjRaw w) (Icc (0 : ℝ) 1) :=
  uIcc_of_le (zero_le_one' ℝ) ▸
    ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
      (x := volterraAdjRaw w) (g := -w) zero_le_one (integrableOn_of_lp w).neg).mpr fun _ _ ↦ by
        simp [volterraAdjRaw]).1.continuousOn
private lemma memLp_of_continuousOn_Icc {f : ℝ → Euc[1]} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    MemLp f 2 lqMeasure := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) C
    ((ae_restrict_mem measurableSet_Icc).mono hC)
private noncomputable def mkContinuousIntervalLin (K : Lp Euc[1] 2 lqMeasure → ℝ → Euc[1])
    (hcont : ∀ w, ContinuousOn (K w) (Icc (0 : ℝ) 1))
    (hadd : ∀ (w₁ w₂) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → K (w₁ + w₂) t = K w₁ t + K w₂ t)
    (hsmul : ∀ (c : ℝ) (w) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → K (c • w) t = c • K w t) :
    Lp Euc[1] 2 lqMeasure →ₗ[ℝ] Lp Euc[1] 2 lqMeasure where
  toFun w := (memLp_of_continuousOn_Icc (hcont w)).toLp (K w)
  map_add' w₁ w₂ := Lp.ext <| by
    filter_upwards [MemLp.coeFn_toLp (memLp_of_continuousOn_Icc (hcont (w₁ + w₂))),
      Lp.coeFn_add ((memLp_of_continuousOn_Icc (hcont w₁)).toLp _)
        ((memLp_of_continuousOn_Icc (hcont w₂)).toLp _),
      MemLp.coeFn_toLp (memLp_of_continuousOn_Icc (hcont w₁)),
      MemLp.coeFn_toLp (memLp_of_continuousOn_Icc (hcont w₂)),
      ae_restrict_mem measurableSet_Icc] with t h1 h2 h3 h4 ht
    rw [h1, h2, Pi.add_apply, h3, h4, hadd w₁ w₂ t ht]
  map_smul' c w := Lp.ext <| by
    filter_upwards [MemLp.coeFn_toLp (memLp_of_continuousOn_Icc (hcont (c • w))),
      Lp.coeFn_smul c ((memLp_of_continuousOn_Icc (hcont w)).toLp _),
      MemLp.coeFn_toLp (memLp_of_continuousOn_Icc (hcont w)),
      ae_restrict_mem measurableSet_Icc] with t h1 h2 h3 ht
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, hsmul c w t ht]
private lemma norm_volterraRaw_sq_le (w : Lp Euc[1] 2 lqMeasure) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖volterraRaw w t‖ ^ 2 ≤ t * ‖w‖ ^ 2 := by
  have hs_sub : Ioc 0 t ⊆ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have hμs_eq : lqMeasure (Ioc 0 t) = ENNReal.ofReal t := by
    rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_self_of_subset_left hs_sub,
      Real.volume_Ioc, sub_zero]
  have hμs : lqMeasure (Ioc 0 t) ≠ ⊤ := hμs_eq ▸ ENNReal.ofReal_ne_top
  have hreal : lqMeasure.real (Ioc 0 t) = t := by
    rw [Measure.real, hμs_eq, ENNReal.toReal_ofReal ht.1]
  have hset_int : (∫ s in Ioc 0 t, (w : ℝ → Euc[1]) s ∂lqMeasure) = volterraRaw w t := by
    rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_self_of_subset_left hs_sub,
      volterraRaw, intervalIntegral.integral_of_le ht.1]
  let c := volterraRaw w t
  let ψ := indicatorConstLp 2 measurableSet_Ioc hμs c
  have hinner : inner ℝ ψ w = ‖c‖ ^ 2 := by
    have h1 := L2.inner_indicatorConstLp_eq_inner_setIntegral (𝕜 := ℝ) measurableSet_Ioc hμs c w
    rwa [hset_int, real_inner_self_eq_norm_sq] at h1
  have hψ_norm : ‖ψ‖ ^ 2 = t * ‖c‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_indicatorConstLp_indicatorConstLp
      measurableSet_Ioc measurableSet_Ioc hμs hμs c c, inter_self, hreal,
      real_inner_self_eq_norm_sq, smul_eq_mul]
  have hcs : (inner ℝ ψ w) ^ 2 ≤ ‖ψ‖ ^ 2 * ‖w‖ ^ 2 := by
    have h := mul_self_le_mul_self (abs_nonneg _) (abs_real_inner_le_norm ψ w)
    rw [← sq, sq_abs] at h
    linarith [show (‖ψ‖ * ‖w‖) * (‖ψ‖ * ‖w‖) = ‖ψ‖ ^ 2 * ‖w‖ ^ 2 by ring]
  rw [hinner, hψ_norm] at hcs
  by_cases hc0 : ‖c‖ ^ 2 = 0
  · rw [hc0]; exact mul_nonneg ht.1 (sq_nonneg _)
  · nlinarith [lt_of_le_of_ne (sq_nonneg ‖c‖) (Ne.symm hc0)]
private lemma integral_Icc_eq_intervalIntegral_zero_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) : (∫ t, f t ∂lqMeasure) = ∫ t in 0..1, f t := by
  rw [lqMeasure, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]
private lemma intervalIntegral_lp_add (w₁ w₂ : Lp Euc[1] 2 lqMeasure) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ s in a..b, (w₁ + w₂ : Lp Euc[1] 2 lqMeasure) s) =
      (∫ s in a..b, w₁ s) + ∫ s in a..b, w₂ s := by
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := fun x hx ↦ ⟨ha.trans hx.1, hx.2.trans hb⟩
  exact (intervalIntegral.integral_congr_ae_restrict (uIoc_of_le hab ▸
    ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans hsub)
      (Lp.coeFn_add w₁ w₂))).trans (intervalIntegral.integral_add
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((integrableOn_of_lp w₁).mono_set hsub))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((integrableOn_of_lp w₂).mono_set hsub)))
private lemma intervalIntegral_lp_smul (c : ℝ) (w : Lp Euc[1] 2 lqMeasure) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ s in a..b, (c • w : Lp Euc[1] 2 lqMeasure) s) = c • ∫ s in a..b, w s := by
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := fun x hx ↦ ⟨ha.trans hx.1, hx.2.trans hb⟩
  exact (intervalIntegral.integral_congr_ae_restrict (uIoc_of_le hab ▸
    ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans hsub)
      (Lp.coeFn_smul c w))).trans (intervalIntegral.integral_smul c w)
private noncomputable def volterraLin : Lp Euc[1] 2 lqMeasure →ₗ[ℝ] Lp Euc[1] 2 lqMeasure :=
  mkContinuousIntervalLin (fun w ↦ volterraRaw w) continuousOn_volterraRaw
    (fun w₁ w₂ _ ht ↦ intervalIntegral_lp_add w₁ w₂ le_rfl ht.1 ht.2)
    (fun c w _ ht ↦ intervalIntegral_lp_smul c w le_rfl ht.1 ht.2)
private lemma volterraLin_coeFn_ae (w : Lp Euc[1] 2 lqMeasure) :
    (volterraLin w : ℝ → Euc[1]) =ᵐ[lqMeasure] volterraRaw w :=
  MemLp.coeFn_toLp (memLp_of_continuousOn_Icc (continuousOn_volterraRaw w))
private lemma norm_volterraLin_sq_le (w : Lp Euc[1] 2 lqMeasure) :
    ‖volterraLin w‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hae : (fun t ↦ inner ℝ (volterraLin w t) (volterraLin w t)) =ᵐ[lqMeasure]
      fun t ↦ ‖volterraRaw w t‖ ^ 2 :=
    (volterraLin_coeFn_ae w).mono fun t ht ↦ by dsimp only; rw [ht, real_inner_self_eq_norm_sq]
  rw [integral_congr_ae hae, integral_Icc_eq_intervalIntegral_zero_one]
  have hint1 : IntervalIntegrable (fun t ↦ ‖volterraRaw w t‖ ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (((continuousOn_volterraRaw w).norm.pow 2).integrableOn_Icc)
  have hint2 : IntervalIntegrable (fun t ↦ t * ‖w‖ ^ 2) volume 0 1 :=
    (continuous_id.mul continuous_const).intervalIntegrable 0 1
  have hmono := intervalIntegral.integral_mono_on zero_le_one hint1 hint2
    fun t ht ↦ norm_volterraRaw_sq_le w ht
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (t ^ 2 / 2) * ‖w‖ ^ 2) (x * ‖w‖ ^ 2) x := fun x _ ↦ by
    simpa using (((hasDerivAt_pow 2 x).div_const 2).mul_const (‖w‖ ^ 2)).congr_deriv (by ring)
  have heval : (∫ t in 0..1, t * ‖w‖ ^ 2) = (1 / 2 : ℝ) * ‖w‖ ^ 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint2]; ring
  linarith
/-- Bounded Volterra integration operator `(S w)(t) = ∫ s in 0..t, w s` on `L²([0, 1])`. -/
noncomputable def lqVolterraCLM :
    Lp Euc[1] 2 (volume.restrict (Icc (0 : ℝ) 1)) →L[ℝ]
      Lp Euc[1] 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
  volterraLin.mkContinuous 1 fun w ↦ by
    rw [one_mul]; exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _)
      (by linarith [norm_volterraLin_sq_le w, sq_nonneg ‖w‖])
private lemma lqVolterraCLM_coeFn_ae (w : Lp Euc[1] 2 lqMeasure) :
    (lqVolterraCLM w : ℝ → Euc[1]) =ᵐ[lqMeasure] volterraRaw w := by
  rw [lqVolterraCLM, LinearMap.mkContinuous_apply]; exact volterraLin_coeFn_ae w
/-- Quadratic form bounds `0 ≤ ⟨S* S w, w⟩ ≤ (1 / 2) * ‖w‖ ^ 2` for `lqVolterraCLM`. -/
theorem inner_lqVolterraCLM_adjoint_comp_bounds
    (w : Lp Euc[1] 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    0 ≤ inner ℝ ((lqVolterraCLM.adjoint ∘L lqVolterraCLM) w) w ∧
      inner ℝ ((lqVolterraCLM.adjoint ∘L lqVolterraCLM) w) w ≤ (1 / 2 : ℝ) * ‖w‖ ^ 2 := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq, lqVolterraCLM, LinearMap.mkContinuous_apply]
  exact ⟨sq_nonneg _, norm_volterraLin_sq_le w⟩
private noncomputable def volterraAdjLin : Lp Euc[1] 2 lqMeasure →ₗ[ℝ] Lp Euc[1] 2 lqMeasure :=
  mkContinuousIntervalLin (fun w ↦ volterraAdjRaw w) continuousOn_volterraAdjRaw
    (fun w₁ w₂ _ ht ↦ intervalIntegral_lp_add w₁ w₂ ht.1 ht.2 le_rfl)
    (fun c w _ ht ↦ intervalIntegral_lp_smul c w ht.1 ht.2 le_rfl)
private lemma volterraAdjLin_coeFn_ae (w : Lp Euc[1] 2 lqMeasure) :
    (volterraAdjLin w : ℝ → Euc[1]) =ᵐ[lqMeasure] volterraAdjRaw w :=
  MemLp.coeFn_toLp (memLp_of_continuousOn_Icc (continuousOn_volterraAdjRaw w))
private lemma lqVolterraCLM_adjoint_apply (g : Lp Euc[1] 2 lqMeasure) :
    lqVolterraCLM.adjoint g = volterraAdjLin g := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, L2.inner_def, L2.inner_def]
  have hae₁ : (fun t ↦ inner ℝ (volterraAdjLin g t) (w t)) =ᵐ[lqMeasure]
      fun t ↦ inner ℝ (volterraAdjRaw g t) (w t) :=
    (volterraAdjLin_coeFn_ae g).mono fun t ht ↦ by dsimp only; rw [ht]
  have hae₂ : (fun t ↦ inner ℝ (g t) (lqVolterraCLM w t)) =ᵐ[lqMeasure]
      fun t ↦ inner ℝ (g t) (volterraRaw w t) :=
    (lqVolterraCLM_coeFn_ae w).mono fun t ht ↦ by dsimp only; rw [ht]
  rw [integral_congr_ae hae₁, integral_congr_ae hae₂,
    integral_Icc_eq_intervalIntegral_zero_one, integral_Icc_eq_intervalIntegral_zero_one]
  have hdual := ODE.inner_adjoint_sub_eq_integral (A := fun _ : ℝ ↦ (0 : Euc[1] →L[ℝ] Euc[1]))
    (v := w) (g := g) (y := volterraRaw w) (p := volterraAdjRaw g) zero_le_one
    aestronglyMeasurable_const (by simp) (integrableOn_of_lp w) (integrableOn_of_lp g)
    (continuousOn_volterraRaw w) (continuousOn_volterraAdjRaw g)
    (fun _ _ ↦ by simp [volterraRaw]) (fun _ _ ↦ by simp [volterraAdjRaw])
  rw [show volterraAdjRaw g 1 = 0 by simp [volterraAdjRaw],
    show volterraRaw w 0 = 0 by simp [volterraRaw],
    inner_zero_left, inner_zero_right, sub_zero] at hdual
  have hint_l : IntervalIntegrable (fun t ↦ inner ℝ (volterraAdjRaw g t) (w t)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      ((integrable_congr hae₁).mp (L2.integrable_inner (volterraAdjLin g) w))
  have hint_r : IntervalIntegrable (fun t ↦ inner ℝ (g t) (volterraRaw w t)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      ((integrable_congr hae₂).mp (L2.integrable_inner g (lqVolterraCLM w)))
  rw [intervalIntegral.integral_sub hint_l hint_r] at hdual; linarith
private lemma opNorm_le_of_isSymmetric_abs_inner_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {B : H →L[ℝ] H} {C : ℝ} (hC : 0 ≤ C)
    (hB : (B : H →ₗ[ℝ] H).IsSymmetric) (hquad : ∀ x : H, |inner ℝ (B x) x| ≤ C * ‖x‖ ^ 2) :
    ‖B‖ ≤ C := by
  refine B.opNorm_le_bound hC fun x ↦ ?_
  by_cases hBx : ‖B x‖ = 0
  · rw [hBx]; positivity
  have hBx_pos : 0 < ‖B x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hBx)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun hx0 ↦ by simp [hx0] at hBx
  let y := (‖x‖ / ‖B x‖) • B x
  have hy_norm : ‖y‖ = ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hx_pos.le hBx_pos.le),
      div_mul_cancel₀ _ hBx_pos.ne']
  have hpol : inner ℝ (B (x + y)) (x + y) - inner ℝ (B (x - y)) (x - y) =
      4 * inner ℝ (B x) y := by
    rw [map_add, map_sub, inner_add_left, inner_add_right, inner_add_right,
      inner_sub_left, inner_sub_right, inner_sub_right]
    have hsym : inner ℝ (B y) x = inner ℝ (B x) y := by
      rw [hB.apply_clm y x, real_inner_comm (B x) y]
    linarith
  have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
    have hp := parallelogram_law_with_norm ℝ x y; rw [hy_norm] at hp; linarith
  have hinner_le : 4 * inner ℝ (B x) y ≤ 4 * C * ‖x‖ ^ 2 := by
    nlinarith [le_abs_self (inner ℝ (B (x + y)) (x + y)),
      neg_le_abs (inner ℝ (B (x - y)) (x - y)), hquad (x + y), hquad (x - y)]
  have heval : inner ℝ (B x) y = ‖x‖ * ‖B x‖ := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hBx_pos.ne']
  rw [heval] at hinner_le; nlinarith
/-- Augmented (`ALGORITHM - 1`) follower sweep operator on `L²([0, 1])`. -/
noncomputable def lqAugFollowerSweepL2 (γ₂ : ℝ) (θ₀ : Euc[1])
    (u : Lp Euc[1] 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    Lp Euc[1] 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
  (1 + γ₂)⁻¹ • (γ₂ • u - (4 : ℝ) •
    lqVolterraCLM.adjoint ((memLp_const θ₀).toLp (fun _ ↦ θ₀) + lqVolterraCLM u))
theorem lqAugFollowerSweepL2_def (γ₂ : ℝ) (θ₀ : Euc[1])
    (u : Lp Euc[1] 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    lqAugFollowerSweepL2 γ₂ θ₀ u =
      (1 + γ₂)⁻¹ • (γ₂ • u - (4 : ℝ) •
        lqVolterraCLM.adjoint ((memLp_const θ₀).toLp (fun _ ↦ θ₀) + lqVolterraCLM u)) := by rfl
/-- On `[0, 1]`, `lqAugFollowerSweepL2 γ₂ θ₀ u` agrees a.e. with the pointwise `ALGORITHM - 1`
follower update `t ↦ augFollowerTarget 1 γ₂ (lqFollowerCostate θ₀ u t) (u t)`. -/
theorem lqAugFollowerSweepL2_coeFn_ae (γ₂ : ℝ) (θ₀ : Euc[1])
    (u : Lp Euc[1] 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    (lqAugFollowerSweepL2 γ₂ θ₀ u : ℝ → Euc[1]) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      fun t ↦ augFollowerTarget 1 γ₂ (lqFollowerCostate θ₀ u t) (u t) := by
  rw [lqAugFollowerSweepL2_def, lqVolterraCLM_adjoint_apply]
  let ψ₀ : Lp Euc[1] 2 lqMeasure := (memLp_const θ₀).toLp (fun _ ↦ θ₀)
  let w : Lp Euc[1] 2 lqMeasure := ψ₀ + lqVolterraCLM u
  have hsum_ae : (w : ℝ → Euc[1]) =ᵐ[lqMeasure] lqFollowerState θ₀ u := by
    filter_upwards [Lp.coeFn_add ψ₀ (lqVolterraCLM u),
      MemLp.coeFn_toLp (memLp_const (p := 2) (μ := lqMeasure) θ₀),
      lqVolterraCLM_coeFn_ae u] with s hadd hc hv
    rw [hadd, Pi.add_apply, hc, hv, lqFollowerState_apply, volterraRaw]
  have hadj_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      (4 : ℝ) • volterraAdjRaw w t = lqFollowerCostate θ₀ u t := fun t ht ↦ by
    rw [volterraAdjRaw, lqFollowerCostate_def]; congr 1
    exact intervalIntegral.integral_congr_ae_restrict (uIoc_of_le ht.2 ▸
      ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht.1))
        hsum_ae)
  let q := volterraAdjLin w
  filter_upwards [Lp.coeFn_smul (1 + γ₂)⁻¹ (γ₂ • u - (4 : ℝ) • q),
    Lp.coeFn_sub (γ₂ • u) ((4 : ℝ) • q), Lp.coeFn_smul γ₂ u, Lp.coeFn_smul (4 : ℝ) q,
    volterraAdjLin_coeFn_ae w, ae_restrict_mem measurableSet_Icc]
    with t hsm₁ hsub hsm₂ hsm₃ hq ht
  rw [hsm₁, Pi.smul_apply, hsub, Pi.sub_apply, hsm₂, Pi.smul_apply, hsm₃, Pi.smul_apply, hq,
    hadj_eq t ht, augFollowerTarget_apply]
private noncomputable def lqContractionOp : Lp Euc[1] 2 lqMeasure →L[ℝ] Lp Euc[1] 2 lqMeasure :=
  (3 / 4 : ℝ) • ContinuousLinearMap.id ℝ _ - (4 : ℝ) • (lqVolterraCLM.adjoint ∘L lqVolterraCLM)
private lemma lqContractionOp_apply (z : Lp Euc[1] 2 lqMeasure) :
    lqContractionOp z =
      (3 / 4 : ℝ) • z - (4 : ℝ) • (lqVolterraCLM.adjoint (lqVolterraCLM z)) := by
  simp only [lqContractionOp, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply]
/-- Strict contraction of `lqAugFollowerSweepL2 (3 / 4) θ₀` with constant `5 / 7 < 1` on `L²`. -/
theorem contractingWith_lqAugFollowerSweepL2 (θ₀ : Euc[1]) :
    ContractingWith (5 / 7 : ℝ≥0) (lqAugFollowerSweepL2 (3 / 4) θ₀) := by
  refine ⟨by norm_num, ?_⟩
  have hB_sym : (lqContractionOp : Lp Euc[1] 2 lqMeasure →ₗ[ℝ] Lp Euc[1] 2 lqMeasure).IsSymmetric :=
    fun x y ↦ by
      change inner ℝ (lqContractionOp x) y = inner ℝ x (lqContractionOp y)
      rw [lqContractionOp_apply x, lqContractionOp_apply y, inner_sub_left, inner_sub_right,
        real_inner_smul_left x y (3 / 4), real_inner_smul_left _ y 4,
        real_inner_smul_right x y (3 / 4), real_inner_smul_right x _ 4,
        ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  have hB_quad : ∀ w : Lp Euc[1] 2 lqMeasure,
      |inner ℝ (lqContractionOp w) w| ≤ (5 / 4 : ℝ) * ‖w‖ ^ 2 := fun w ↦ by
    obtain ⟨hlow, hhigh⟩ := inner_lqVolterraCLM_adjoint_comp_bounds w
    rw [ContinuousLinearMap.comp_apply] at hlow hhigh
    have hinner : inner ℝ (lqContractionOp w) w = (3 / 4 : ℝ) * ‖w‖ ^ 2 -
        4 * inner ℝ (lqVolterraCLM.adjoint (lqVolterraCLM w)) w := by
      rw [lqContractionOp_apply w, inner_sub_left, real_inner_smul_left w w (3 / 4),
        real_inner_smul_left _ w 4, real_inner_self_eq_norm_sq]
    rw [hinner, abs_le]; exact ⟨by linarith [sq_nonneg ‖w‖], by linarith [sq_nonneg ‖w‖]⟩
  have hB_norm : ‖lqContractionOp‖ ≤ 5 / 4 :=
    opNorm_le_of_isSymmetric_abs_inner_le (by norm_num) hB_sym hB_quad
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hinv : (1 + (3 / 4 : ℝ))⁻¹ = 4 / 7 := by norm_num
  have hdiff : lqAugFollowerSweepL2 (3 / 4) θ₀ u - lqAugFollowerSweepL2 (3 / 4) θ₀ v =
      (4 / 7 : ℝ) • lqContractionOp (u - v) := by
    rw [lqAugFollowerSweepL2_def, lqAugFollowerSweepL2_def, ← smul_sub,
      lqContractionOp_apply (u - v)]
    refine congrArg₂ (· • ·) hinv ?_; simp only [map_sub, map_add, smul_add, smul_sub]; abel
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 7),
    show ((5 / 7 : ℝ≥0) : ℝ) = 5 / 7 by norm_num]
  calc (4 / 7 : ℝ) * ‖lqContractionOp (u - v)‖ ≤ (4 / 7 : ℝ) * ((5 / 4 : ℝ) * ‖u - v‖) :=
        mul_le_mul_of_nonneg_left ((lqContractionOp.le_opNorm (u - v)).trans
          (mul_le_mul_of_nonneg_right hB_norm (norm_nonneg _))) (by norm_num)
    _ = (5 / 7 : ℝ) * ‖u - v‖ := by ring
private lemma followerReducedCost_lq_eq (θ₀ : Euc[1]) (u : Lp Euc[1] 2 lqMeasure) :
    followerReducedCost 0 1 4 1 ∅ (Icc 0 1) θ₀ 0 u =
      2 * ‖((memLp_const θ₀).toLp (fun _ ↦ θ₀) : Lp Euc[1] 2 lqMeasure) + lqVolterraCLM u‖ ^ 2 +
        (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
  let ψ₀ : Lp Euc[1] 2 lqMeasure := (memLp_const θ₀).toLp (fun _ ↦ θ₀)
  rw [followerReducedCost_apply]
  have htraj := lqFollowerState_eqOn_controlledTrajectory θ₀ (integrableOn_of_lp u)
  have hint_congr : (∫ t in 0..1,
      ((4 / 2 : ℝ) * ‖controlledTrajectory 0 0 1 θ₀ (splitControl ∅ (Icc 0 1) 0 u) t‖ ^ 2 +
        (1 / 2 : ℝ) * ‖(Icc (0 : ℝ) 1).indicator (u : ℝ → Euc[1]) t‖ ^ 2)) =
      ∫ t in 0..1, (2 * ‖lqFollowerState θ₀ u t‖ ^ 2 + (1 / 2 : ℝ) * ‖u t‖ ^ 2) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht; rw [← htraj ht, indicator_of_mem ht]; ring
  rw [hint_congr]
  have hstate_ae : (fun t ↦ inner ℝ ((ψ₀ + lqVolterraCLM u) t) ((ψ₀ + lqVolterraCLM u) t)) =ᵐ[
      lqMeasure] fun t ↦ ‖lqFollowerState θ₀ u t‖ ^ 2 := by
    filter_upwards [Lp.coeFn_add ψ₀ (lqVolterraCLM u),
      MemLp.coeFn_toLp (memLp_const (p := 2) (μ := lqMeasure) θ₀),
      lqVolterraCLM_coeFn_ae u] with t hadd hc hv
    rw [real_inner_self_eq_norm_sq, hadd, Pi.add_apply, hc, hv, lqFollowerState_apply, volterraRaw]
  have hnorm_state : ‖ψ₀ + lqVolterraCLM u‖ ^ 2 = ∫ t in 0..1, ‖lqFollowerState θ₀ u t‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, integral_congr_ae hstate_ae,
      integral_Icc_eq_intervalIntegral_zero_one]
  have hnorm_u : ‖u‖ ^ 2 = ∫ t in 0..1, ‖u t‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def,
      integral_congr_ae (Eventually.of_forall fun t ↦ real_inner_self_eq_norm_sq (u t)),
      integral_Icc_eq_intervalIntegral_zero_one]
  have hi₁ : IntervalIntegrable (fun t ↦ ‖lqFollowerState θ₀ u t‖ ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (((continuous_const.continuousOn.add (continuousOn_volterraRaw u)).norm.pow
        2).integrableOn_Icc)
  have hi₂ : IntervalIntegrable (fun t ↦ ‖u t‖ ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      ((Lp.memLp u).integrable_norm_pow two_ne_zero)
  rw [intervalIntegral.integral_add (hi₁.const_mul 2) (hi₂.const_mul (1 / 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← hnorm_state, ← hnorm_u]
/-- **Main Convergence Advantage Theorem**: on the scalar linear-quadratic follower problem
(`p = 1`, `J₀ = 0`, `T = 1`, `α = 4`, `β = 1`, `Ω₁ = ∅`, `Ω₂ = Icc 0 1`, `u₁ = 0`):
1. At `γ₂ = 0` (`θ₀ = 0`), the un-augmented Hamiltonian minimization sweep maps
   `c • lqFollowerEigenmode` to `(-(16 / π ^ 2) * c) • lqFollowerEigenmode`, and its iterates from
   `lqFollowerEigenmode` have norm at `t = 0` equal to `(16 / π ^ 2) ^ n → +∞` as `n → ∞`.
2. At `γ₂ = 3 / 4 ∈ Ico 0 1` and for **every** initial state `θ₀`, `lqAugFollowerSweepL2 (3 / 4) θ₀`
   is a strict contraction with constant `5 / 7 < 1` on `L²([0, 1])`, admitting a unique optimal
   control `uStar` (the unique global minimizer of `followerReducedCost`) to which the iterates from
   every initial control in $L^2([0, 1])$ converge geometrically at rate `(5 / 7) ^ n`. -/
theorem augmented_follower_converges_where_unaugmented_diverges :
    (∀ c : ℝ, lqUnaugFollowerSweep 0 (c • lqFollowerEigenmode) =
      (-(16 / Real.pi ^ 2) * c) • lqFollowerEigenmode) ∧
    (1 < 16 / Real.pi ^ 2) ∧
    (∀ n : ℕ, ‖(lqUnaugFollowerSweep 0)^[n] lqFollowerEigenmode 0‖ = (16 / Real.pi ^ 2) ^ n) ∧
    Tendsto (fun n : ℕ ↦ ‖(lqUnaugFollowerSweep 0)^[n] lqFollowerEigenmode 0‖) atTop atTop ∧
    ((3 / 4 : ℝ) ∈ Ico (0 : ℝ) 1) ∧
    ∀ θ₀ : Euc[1],
      ContractingWith (5 / 7 : ℝ≥0) (lqAugFollowerSweepL2 (3 / 4) θ₀) ∧
      ∃! uStar : Lp Euc[1] 2 (volume.restrict (Icc (0 : ℝ) 1)),
        IsFixedPt (lqAugFollowerSweepL2 (3 / 4) θ₀) uStar ∧
        IsMinOn (fun u : Lp Euc[1] 2 (volume.restrict (Icc (0 : ℝ) 1)) ↦
          followerReducedCost 0 1 4 1 ∅ (Icc 0 1) θ₀ 0 u) univ uStar ∧
        (∀ u : Lp Euc[1] 2 (volume.restrict (Icc (0 : ℝ) 1)),
          followerReducedCost 0 1 4 1 ∅ (Icc 0 1) θ₀ 0 u ≤
            followerReducedCost 0 1 4 1 ∅ (Icc 0 1) θ₀ 0 uStar → u = uStar) ∧
        ∀ uInit : Lp Euc[1] 2 (volume.restrict (Icc (0 : ℝ) 1)),
          Tendsto (fun n : ℕ ↦ (lqAugFollowerSweepL2 (3 / 4) θ₀)^[n] uInit) atTop (𝓝 uStar) ∧
          ∀ n : ℕ, ‖(lqAugFollowerSweepL2 (3 / 4) θ₀)^[n] uInit - uStar‖ ≤
            (5 / 7 : ℝ) ^ n * ‖uInit - uStar‖ := by
  have hgt_one : 1 < 16 / Real.pi ^ 2 :=
    (one_lt_div (sq_pos_of_pos Real.pi_pos)).mpr (by nlinarith [Real.pi_pos, Real.pi_lt_four])
  have hiter : ∀ n : ℕ, (lqUnaugFollowerSweep 0)^[n] lqFollowerEigenmode =
      (-(16 / Real.pi ^ 2)) ^ n • lqFollowerEigenmode := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, lqUnaugFollowerSweep_smul_eigenmode]
      exact congrArg (· • lqFollowerEigenmode) (pow_succ' (-(16 / Real.pi ^ 2)) k).symm
  have heig0 : ‖lqFollowerEigenmode 0‖ = 1 := by
    have hsq : ‖lqFollowerEigenmode 0‖ ^ 2 = 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, lqFollowerEigenmode_apply, mul_zero, zero_div,
        Real.cos_zero, EuclideanSpace.inner_single_left]; simp
    nlinarith [norm_nonneg (lqFollowerEigenmode 0)]
  have hnorm_iter : ∀ n : ℕ,
      ‖(lqUnaugFollowerSweep 0)^[n] lqFollowerEigenmode 0‖ = (16 / Real.pi ^ 2) ^ n := fun n ↦ by
    rw [hiter n, Pi.smul_apply, norm_smul, heig0, mul_one, Real.norm_eq_abs, abs_pow, abs_neg,
      abs_of_pos (zero_lt_one.trans hgt_one)]
  refine ⟨lqUnaugFollowerSweep_smul_eigenmode, hgt_one, hnorm_iter,
    by simp_rw [hnorm_iter]; exact tendsto_pow_atTop_atTop_of_one_lt hgt_one,
    ⟨by norm_num, by norm_num⟩, fun θ₀ ↦ ?_⟩
  have hcontr := contractingWith_lqAugFollowerSweepL2 θ₀
  refine ⟨hcontr, ?_⟩
  let uStar := ContractingWith.fixedPoint (lqAugFollowerSweepL2 (3 / 4) θ₀) hcontr
  have hfix : IsFixedPt (lqAugFollowerSweepL2 (3 / 4) θ₀) uStar := hcontr.fixedPoint_isFixedPt
  let ψ₀ : Lp Euc[1] 2 lqMeasure := (memLp_const θ₀).toLp (fun _ ↦ θ₀)
  have hopt_eq : uStar + (4 : ℝ) • lqVolterraCLM.adjoint (ψ₀ + lqVolterraCLM uStar) = 0 := by
    have hmul := congrArg (fun v : Lp Euc[1] 2 lqMeasure ↦ (7 / 4 : ℝ) • v) hfix.eq
    rw [lqAugFollowerSweepL2_def, smul_smul,
      show (7 / 4 : ℝ) * (1 + (3 / 4 : ℝ))⁻¹ = 1 by norm_num, one_smul] at hmul
    calc uStar + (4 : ℝ) • lqVolterraCLM.adjoint (ψ₀ + lqVolterraCLM uStar)
        = (7 / 4 : ℝ) • uStar - (3 / 4 : ℝ) • uStar +
            (4 : ℝ) • lqVolterraCLM.adjoint (ψ₀ + lqVolterraCLM uStar) := by
          rw [← sub_smul]; norm_num
      _ = 0 := by rw [← hmul]; abel
  have hcost_diff : ∀ u : Lp Euc[1] 2 lqMeasure,
      followerReducedCost 0 1 4 1 ∅ (Icc 0 1) θ₀ 0 u -
        followerReducedCost 0 1 4 1 ∅ (Icc 0 1) θ₀ 0 uStar =
      2 * ‖lqVolterraCLM (u - uStar)‖ ^ 2 + (1 / 2 : ℝ) * ‖u - uStar‖ ^ 2 := fun u ↦ by
    rw [followerReducedCost_lq_eq θ₀ u, followerReducedCost_lq_eq θ₀ uStar]
    let h := u - uStar
    have hu : u = uStar + h := by simp [h]
    have hS : ‖ψ₀ + lqVolterraCLM u‖ ^ 2 = ‖ψ₀ + lqVolterraCLM uStar‖ ^ 2 +
        2 * inner ℝ (ψ₀ + lqVolterraCLM uStar) (lqVolterraCLM h) + ‖lqVolterraCLM h‖ ^ 2 := by
      rw [show ψ₀ + lqVolterraCLM u = (ψ₀ + lqVolterraCLM uStar) + lqVolterraCLM h by
        rw [hu, map_add]; abel, norm_add_sq_real]
    have hU : ‖u‖ ^ 2 = ‖uStar‖ ^ 2 + 2 * inner ℝ uStar h + ‖h‖ ^ 2 := by
      rw [show u = uStar + h from hu, norm_add_sq_real]
    have hlin : inner ℝ (uStar + (4 : ℝ) • lqVolterraCLM.adjoint (ψ₀ + lqVolterraCLM uStar)) h =
        0 := by rw [hopt_eq, inner_zero_left]
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real,
      ContinuousLinearMap.adjoint_inner_left] at hlin
    rw [hS, hU]; linarith
  have hmin : IsMinOn (fun u : Lp Euc[1] 2 lqMeasure ↦
      followerReducedCost 0 1 4 1 ∅ (Icc 0 1) θ₀ 0 u) univ uStar := fun u _ ↦ by
    change followerReducedCost 0 1 4 1 ∅ (Icc 0 1) θ₀ 0 uStar ≤
      followerReducedCost 0 1 4 1 ∅ (Icc 0 1) θ₀ 0 u
    linarith [hcost_diff u,
      show 0 ≤ 2 * ‖lqVolterraCLM (u - uStar)‖ ^ 2 + (1 / 2 : ℝ) * ‖u - uStar‖ ^ 2 by positivity]
  have huniq_cost : ∀ u : Lp Euc[1] 2 lqMeasure,
      followerReducedCost 0 1 4 1 ∅ (Icc 0 1) θ₀ 0 u ≤
        followerReducedCost 0 1 4 1 ∅ (Icc 0 1) θ₀ 0 uStar → u = uStar := fun u hle ↦ by
    have hsq : ‖u - uStar‖ ^ 2 ≤ 0 :=
      by nlinarith [hcost_diff u, sq_nonneg ‖lqVolterraCLM (u - uStar)‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (u - uStar)]))
  have hgeom : ∀ uInit : Lp Euc[1] 2 lqMeasure,
      Tendsto (fun n : ℕ ↦ (lqAugFollowerSweepL2 (3 / 4) θ₀)^[n] uInit) atTop (𝓝 uStar) ∧
      ∀ n : ℕ, ‖(lqAugFollowerSweepL2 (3 / 4) θ₀)^[n] uInit - uStar‖ ≤
        (5 / 7 : ℝ) ^ n * ‖uInit - uStar‖ := fun uInit ↦ by
    refine ⟨hcontr.tendsto_iterate_fixedPoint uInit, fun n ↦ ?_⟩
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hd := hcontr.dist_le_mul ((lqAugFollowerSweepL2 (3 / 4) θ₀)^[k] uInit) uStar
      rw [hfix.eq, dist_eq_norm, dist_eq_norm, show ((5 / 7 : ℝ≥0) : ℝ) = 5 / 7 by norm_num] at hd
      exact hd.trans ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq
        (by rw [pow_succ', mul_assoc]))
  exact ⟨uStar, ⟨hfix, hmin, huniq_cost, hgeom⟩, fun v hv ↦ hcontr.fixedPoint_unique hv.1⟩

end UpdatesAndContraction

end Papers.arxiv_2411_15889
