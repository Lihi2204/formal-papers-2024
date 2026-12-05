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

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2411_15889.ProblemStatement

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Adjoint Equations, Linearized Trajectories, and Follower Pontryagin Optimality

This module formalizes under standard Lean axioms the backward costate equations, forward
linearized variational equations, control-to-state Fréchet differentiability, and follower
Pontryagin optimality theory for Section 2 of Getachew K. Befekadu, *"Further extensions on the
successive approximation method for hierarchical optimal control problems and its application to
learning"*, `arXiv:2411.15889v1`:

* Carathéodory backward adjoint equations (`IsFollowerAdjointOn`, `followerAdjoint`,
  `IsLeaderAdjointOn`, `leaderAdjoint`) and forward linearized variational equations
  (`IsLinearizedTrajectoryOn`, `linearizedTrajectory`), with Hamiltonian gradient equivalences,
  existence, integral representations, and uniqueness on `[a, b]`.
* Strict Fréchet differentiability on $L^2([0, T])$ of the nonlinear control-to-state trajectory
  map (`controlledTrajectoryCMap`, `linearizedTrajectoryCLM`,
  `hasStrictFDerivAt_controlledTrajectoryCMap`, `continuousMapToLp2`) together with Pontryagin
  adjoint-linearized duality identities (`followerAdjoint_duality_integral`,
  `leaderAdjoint_duality_integral`).
* Exact nonlinear Gateaux differentiation of `followerReducedCost`, the constrained Pontryagin
  variational inequality over compact convex control sets, interior Euler–Lagrange stationarity,
  and a boundary-control counterexample showing that unconstrained gradient vanishing fails on
  $\partial U$.

## Main declarations

* `Papers.«arxiv-2411.15889».IsFollowerAdjointOn`, `Papers.«arxiv-2411.15889».followerAdjoint`,
  `Papers.«arxiv-2411.15889».IsLeaderAdjointOn`, `Papers.«arxiv-2411.15889».leaderAdjoint`,
  `Papers.«arxiv-2411.15889».IsLinearizedTrajectoryOn`,
  `Papers.«arxiv-2411.15889».linearizedTrajectory`.
* `Papers.«arxiv-2411.15889».controlledTrajectoryCMap`,
  `Papers.«arxiv-2411.15889».linearizedTrajectoryCLM`,
  `Papers.«arxiv-2411.15889».hasStrictFDerivAt_controlledTrajectoryCMap`,
  `Papers.«arxiv-2411.15889».continuousMapToLp2`,
  `Papers.«arxiv-2411.15889».followerAdjoint_duality_integral`,
  `Papers.«arxiv-2411.15889».leaderAdjoint_duality_integral`.
* `Papers.«arxiv-2411.15889».hasDerivAt_followerReducedCost`,
  `Papers.«arxiv-2411.15889».follower_pontryagin_variational_inequality`,
  `Papers.«arxiv-2411.15889».follower_interior_euler_lagrange`,
  `Papers.«arxiv-2411.15889».errata_follower_extremum_boundary_counterexample`.

## Source correspondence

* Section 2 (`\label{S2}`): Follower optimality (`\label{Eq2.7}`–`\label{Eq2.12}`) and backward
  adjoint equations (`\label{Eq2.10}`, `\label{Eq2.17}`–`\label{Eq2.18}`).
-/

public section
open Asymptotics Bornology Filter Function InnerProductSpace MeasureTheory Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology
namespace Papers.arxiv_2411_15889
local notation "Euc[" p "]" => EuclideanSpace ℝ (Fin p)

section AdjointAndLinearized
variable {p : ℕ}

private lemma contDiff_one_gradient_of_contDiff_two {J₀ : Euc[p] → ℝ} (hJ₀ : ContDiff ℝ 2 J₀) :
    ContDiff ℝ 1 (gradient J₀) := by
  have hgrad_eq : gradient J₀ = (toDual ℝ Euc[p]).symm ∘ fderiv ℝ J₀ :=
    funext fun x ↦ by simp [← toDual_gradient]
  rw [hgrad_eq]; exact (toDual ℝ Euc[p]).symm.contDiff.comp (hJ₀.fderiv_right (by norm_num))

private lemma differentiable_gradient_of_contDiff_two {J₀ : Euc[p] → ℝ} (hJ₀ : ContDiff ℝ 2 J₀) :
    Differentiable ℝ (gradient J₀) :=
  (contDiff_one_gradient_of_contDiff_two hJ₀).differentiable one_ne_zero

private lemma continuous_fderiv_gradient_of_contDiff_two {J₀ : Euc[p] → ℝ} (hJ₀ : ContDiff ℝ 2 J₀) :
    Continuous (fderiv ℝ (gradient J₀)) :=
  (contDiff_one_gradient_of_contDiff_two hJ₀).continuous_fderiv one_ne_zero

private lemma isCaratheodoryLipschitzOn_costateField {J₀ : Euc[p] → ℝ} {a b : ℝ} {θ g : ℝ → Euc[p]}
    (hab : a ≤ b) (hH : ContinuousOn (fun t ↦ fderiv ℝ (gradient J₀) (θ t)) (Icc a b))
    (hg : ContinuousOn g (Icc a b)) :
    ODE.IsCaratheodoryLipschitzOn (fun t q ↦ (fderiv ℝ (gradient J₀) (θ t)).adjoint q - g t) a b
      (fun t ↦ ‖-fderiv ℝ (gradient J₀) (θ t)‖) := by
  convert ODE.isCaratheodoryLipschitzOn_neg_adjoint (A := fun t ↦ -fderiv ℝ (gradient J₀) (θ t)) hab
    (hH.neg.aestronglyMeasurable measurableSet_Icc) (ContinuousOn.norm hH.neg).integrableOn_Icc
    hg.integrableOn_Icc using 2
  ext t q; simp

private noncomputable def costateBackwardSol (J₀ : Euc[p] → ℝ) (a b : ℝ) (p_T : Euc[p])
    (θ g : ℝ → Euc[p]) : ℝ → Euc[p] := by
  classical
  exact if h : ∃ k, ODE.IsCaratheodoryLipschitzOn
      (fun t q ↦ (fderiv ℝ (gradient J₀) (θ t)).adjoint q - g t) a b k then
    (Classical.choose_spec h).backwardSol p_T else fun _ ↦ p_T

private lemma costateBackwardSol_terminal (J₀ : Euc[p] → ℝ) (a b : ℝ) (p_T : Euc[p])
    (θ g : ℝ → Euc[p]) : costateBackwardSol J₀ a b p_T θ g b = p_T := by
  classical simp only [costateBackwardSol]; split_ifs with h
  · exact (Classical.choose_spec h).backwardSol_terminal p_T
  · rfl

private lemma continuousOn_costateBackwardSol (J₀ : Euc[p] → ℝ) (a b : ℝ) (p_T : Euc[p])
    (θ g : ℝ → Euc[p]) : ContinuousOn (costateBackwardSol J₀ a b p_T θ g) (Icc a b) := by
  classical simp only [costateBackwardSol]; split_ifs with h
  · exact (Classical.choose_spec h).continuousOn_backwardSol p_T
  · exact continuousOn_const

private lemma isCostateOn_costateBackwardSol {J₀ : Euc[p] → ℝ} {a b : ℝ} (p_T : Euc[p])
    {θ g : ℝ → Euc[p]} (hab : a ≤ b)
    (hH : ContinuousOn (fun t ↦ fderiv ℝ (gradient J₀) (θ t)) (Icc a b))
    (hg : ContinuousOn g (Icc a b)) :
    (AbsolutelyContinuousOnInterval (costateBackwardSol J₀ a b p_T θ g) a b ∧
      costateBackwardSol J₀ a b p_T θ g b = p_T ∧ ∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt (costateBackwardSol J₀ a b p_T θ g)
          ((fderiv ℝ (gradient J₀) (θ t)).adjoint (costateBackwardSol J₀ a b p_T θ g t) - g t) t) ∧
    ∀ t ∈ Icc a b, costateBackwardSol J₀ a b p_T θ g t = p_T + ∫ s in t..b,
      ((-(fderiv ℝ (gradient J₀) (θ s))).adjoint (costateBackwardSol J₀ a b p_T θ g s) + g s) := by
  have hex := Exists.intro _ (isCaratheodoryLipschitzOn_costateField hab hH hg)
  have heq : costateBackwardSol J₀ a b p_T θ g = (Classical.choose_spec hex).backwardSol p_T := by
    rw [costateBackwardSol, dite_eq_left_of_eq_true (eq_true hex)]
  refine ⟨?_, fun t ht ↦ ?_⟩
  · rw [heq]; exact ⟨(Classical.choose_spec hex).absolutelyContinuousOnInterval_backwardSol p_T,
      (Classical.choose_spec hex).backwardSol_terminal p_T,
      (Classical.choose_spec hex).ae_hasDerivAt_backwardSol p_T⟩
  · rw [heq, (Classical.choose_spec hex).backwardSol_eq_sub_intervalIntegral p_T t ht,
      sub_eq_add_neg, ← intervalIntegral.integral_neg]
    congr 1; exact intervalIntegral.integral_congr fun s _ ↦ by simp only [map_neg, neg_apply]; abel

private lemma eqOn_costateBackwardSol {J₀ : Euc[p] → ℝ} {a b : ℝ} {p_T : Euc[p]}
    {θ g q : ℝ → Euc[p]} (hab : a ≤ b)
    (hH : ContinuousOn (fun t ↦ fderiv ℝ (gradient J₀) (θ t)) (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hq_ac : AbsolutelyContinuousOnInterval q a b) (hqb : q b = p_T)
    (hq_d : ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt q ((fderiv ℝ (gradient J₀) (θ t)).adjoint (q t) - g t) t) :
    EqOn q (costateBackwardSol J₀ a b p_T θ g) (Icc a b) := by
  have hf := isCaratheodoryLipschitzOn_costateField hab hH hg
  have hex := Exists.intro _ hf
  have hq_cont : ContinuousOn q (Icc a b) := uIcc_of_le hab ▸ hq_ac.continuousOn
  have hq_int :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
      hab (hf.integrableOn_comp hq_cont)).mp ⟨hq_ac, hq_d⟩
  rw [costateBackwardSol, dite_eq_left_of_eq_true (eq_true hex)]
  exact (Classical.choose_spec hex).eqOn_backwardSol_of_eq_sub_intervalIntegral hq_cont
    fun t ht ↦ hqb ▸ hq_int t ht

/-- Carathéodory backward adjoint predicate on `[a, b]` for the follower costate equation. -/
def IsFollowerAdjointOn (J₀ : Euc[p] → ℝ) (α a b : ℝ) (θ p₂ : ℝ → Euc[p]) : Prop :=
  AbsolutelyContinuousOnInterval p₂ a b ∧ p₂ b = 0 ∧ ∀ᵐ t ∂volume.restrict (Icc a b),
    HasDerivAt p₂ ((fderiv ℝ (gradient J₀) (θ t)).adjoint (p₂ t) - α • θ t) t
theorem isFollowerAdjointOn_def (J₀ : Euc[p] → ℝ) (α a b : ℝ) (θ p₂ : ℝ → Euc[p]) :
    IsFollowerAdjointOn J₀ α a b θ p₂ = (AbsolutelyContinuousOnInterval p₂ a b ∧ p₂ b = 0 ∧
      ∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt p₂ ((fderiv ℝ (gradient J₀) (θ t)).adjoint (p₂ t) - α • θ t) t) := by rfl
@[simp, grind =] theorem isFollowerAdjointOn_iff (J₀ : Euc[p] → ℝ) (α a b : ℝ)
    (θ p₂ : ℝ → Euc[p]) : IsFollowerAdjointOn J₀ α a b θ p₂ ↔
      AbsolutelyContinuousOnInterval p₂ a b ∧ p₂ b = 0 ∧ ∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt p₂ ((fderiv ℝ (gradient J₀) (θ t)).adjoint (p₂ t) - α • θ t) t := by rfl

/-- Equivalence between `IsFollowerAdjointOn` and the negated state gradient of
`followerHamiltonian`. -/
theorem isFollowerAdjointOn_iff_hamiltonian (J₀ : Euc[p] → ℝ) (α β a b : ℝ) (Ω₁ Ω₂ : Set ℝ)
    (u₁ v₂ θ p₂ : ℝ → Euc[p]) (hdiff : ∀ t ∈ Icc a b, DifferentiableAt ℝ (gradient J₀) (θ t)) :
    IsFollowerAdjointOn J₀ α a b θ p₂ ↔ AbsolutelyContinuousOnInterval p₂ a b ∧ p₂ b = 0 ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt p₂
        (-gradient (fun x ↦ followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t x (p₂ t) (v₂ t)) (θ t)) t := by
  rw [isFollowerAdjointOn_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ eventually_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [gradient_followerHamiltonian_state J₀ α β Ω₁ Ω₂ u₁ t (θ t) (p₂ t) (v₂ t) (hdiff t ht),
    show -(-(fderiv ℝ (gradient J₀) (θ t)).adjoint (p₂ t) + α • θ t) =
      (fderiv ℝ (gradient J₀) (θ t)).adjoint (p₂ t) - α • θ t by abel]

/-- Canonical follower backward costate on `[a, b]` with terminal value `0` at `b`. -/
noncomputable def followerAdjoint (J₀ : Euc[p] → ℝ) (α a b : ℝ) (θ : ℝ → Euc[p]) : ℝ → Euc[p] :=
  costateBackwardSol J₀ a b 0 θ (fun t ↦ α • θ t)
theorem followerAdjoint_def (J₀ : Euc[p] → ℝ) (α a b : ℝ) (θ : ℝ → Euc[p]) :
    followerAdjoint J₀ α a b θ = @dite _ (∃ k, ODE.IsCaratheodoryLipschitzOn
      (fun t q ↦ (fderiv ℝ (gradient J₀) (θ t)).adjoint q - α • θ t) a b k)
      (Classical.propDecidable _) (fun h ↦ (Classical.choose_spec h).backwardSol 0)
      (fun _ _ ↦ 0) := by rfl
@[simp, grind =] theorem followerAdjoint_terminal (J₀ : Euc[p] → ℝ) (α a b : ℝ)
    (θ : ℝ → Euc[p]) : followerAdjoint J₀ α a b θ b = 0 := costateBackwardSol_terminal J₀ a b 0 θ _
/-- Continuity of `followerAdjoint J₀ α a b θ` on `[a, b]`. -/
theorem continuousOn_followerAdjoint (J₀ : Euc[p] → ℝ) (α a b : ℝ) (θ : ℝ → Euc[p]) :
    ContinuousOn (followerAdjoint J₀ α a b θ) (Icc a b) :=
  continuousOn_costateBackwardSol J₀ a b 0 θ _
/-- `followerAdjoint` satisfies `IsFollowerAdjointOn` under continuity of `θ` and `∇²J₀ ∘ θ`. -/
theorem isFollowerAdjointOn_followerAdjoint {J₀ : Euc[p] → ℝ} {α a b : ℝ} {θ : ℝ → Euc[p]}
    (hab : a ≤ b) (hH : ContinuousOn (fun t ↦ fderiv ℝ (gradient J₀) (θ t)) (Icc a b))
    (hθ : ContinuousOn θ (Icc a b)) : IsFollowerAdjointOn J₀ α a b θ (followerAdjoint J₀ α a b θ) :=
  (isCostateOn_costateBackwardSol 0 hab hH (hθ.const_smul α)).1
/-- `followerAdjoint` satisfies `IsFollowerAdjointOn` when `J₀` is `C²` and `θ` is continuous. -/
theorem isFollowerAdjointOn_followerAdjoint_of_contDiff {J₀ : Euc[p] → ℝ} {α a b : ℝ}
    {θ : ℝ → Euc[p]} (hab : a ≤ b) (hJ₀ : ContDiff ℝ 2 J₀) (hθ : ContinuousOn θ (Icc a b)) :
    IsFollowerAdjointOn J₀ α a b θ (followerAdjoint J₀ α a b θ) :=
  isFollowerAdjointOn_followerAdjoint hab
    ((continuous_fderiv_gradient_of_contDiff_two hJ₀).comp_continuousOn hθ) hθ
/-- Backward integral equation for `followerAdjoint` on `[a, b]`. -/
theorem followerAdjoint_eq_integral {J₀ : Euc[p] → ℝ} {α a b : ℝ} {θ : ℝ → Euc[p]} (hab : a ≤ b)
    (hH : ContinuousOn (fun t ↦ fderiv ℝ (gradient J₀) (θ t)) (Icc a b))
    (hθ : ContinuousOn θ (Icc a b)) : ∀ t ∈ Icc a b, followerAdjoint J₀ α a b θ t =
      0 + ∫ s in t..b, ((-(fderiv ℝ (gradient J₀) (θ s))).adjoint
        (followerAdjoint J₀ α a b θ s) + α • θ s) :=
  (isCostateOn_costateBackwardSol 0 hab hH (hθ.const_smul α)).2
/-- Uniqueness on `[a, b]` of Carathéodory solutions to `IsFollowerAdjointOn`. -/
theorem eqOn_followerAdjoint_of_isFollowerAdjointOn {J₀ : Euc[p] → ℝ} {α a b : ℝ}
    {θ p₂ : ℝ → Euc[p]} (hab : a ≤ b)
    (hH : ContinuousOn (fun t ↦ fderiv ℝ (gradient J₀) (θ t)) (Icc a b))
    (hθ : ContinuousOn θ (Icc a b)) (hp₂ : IsFollowerAdjointOn J₀ α a b θ p₂) :
    EqOn p₂ (followerAdjoint J₀ α a b θ) (Icc a b) :=
  eqOn_costateBackwardSol hab hH (hθ.const_smul α) hp₂.1 hp₂.2.1 hp₂.2.2

/-- Carathéodory backward adjoint predicate on `[a, b]` for the leader costate equation. -/
def IsLeaderAdjointOn (J₀ : Euc[p] → ℝ) (a b : ℝ) (p_T : Euc[p]) (θ p₁ : ℝ → Euc[p]) : Prop :=
  AbsolutelyContinuousOnInterval p₁ a b ∧ p₁ b = p_T ∧ ∀ᵐ t ∂volume.restrict (Icc a b),
    HasDerivAt p₁ ((fderiv ℝ (gradient J₀) (θ t)).adjoint (p₁ t) - θ t) t
theorem isLeaderAdjointOn_def (J₀ : Euc[p] → ℝ) (a b : ℝ) (p_T : Euc[p]) (θ p₁ : ℝ → Euc[p]) :
    IsLeaderAdjointOn J₀ a b p_T θ p₁ = (AbsolutelyContinuousOnInterval p₁ a b ∧ p₁ b = p_T ∧
      ∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt p₁ ((fderiv ℝ (gradient J₀) (θ t)).adjoint (p₁ t) - θ t) t) := by rfl
@[simp, grind =] theorem isLeaderAdjointOn_iff (J₀ : Euc[p] → ℝ) (a b : ℝ) (p_T : Euc[p])
    (θ p₁ : ℝ → Euc[p]) : IsLeaderAdjointOn J₀ a b p_T θ p₁ ↔
      AbsolutelyContinuousOnInterval p₁ a b ∧ p₁ b = p_T ∧ ∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt p₁ ((fderiv ℝ (gradient J₀) (θ t)).adjoint (p₁ t) - θ t) t := by rfl

/-- Equivalence between `IsLeaderAdjointOn` and the negated state gradient of
`leaderHamiltonian`. -/
theorem isLeaderAdjointOn_iff_hamiltonian (J₀ : Euc[p] → ℝ) (a b : ℝ) (Ω₁ Ω₂ : Set ℝ)
    (p_T : Euc[p]) (u₂ v₁ θ p₁ : ℝ → Euc[p])
    (hdiff : ∀ t ∈ Icc a b, DifferentiableAt ℝ (gradient J₀) (θ t)) :
    IsLeaderAdjointOn J₀ a b p_T θ p₁ ↔ AbsolutelyContinuousOnInterval p₁ a b ∧ p₁ b = p_T ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt p₁
        (-gradient (fun x ↦ leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t x (p₁ t) (v₁ t)) (θ t)) t := by
  rw [isLeaderAdjointOn_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ eventually_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [gradient_leaderHamiltonian_state J₀ Ω₁ Ω₂ u₂ t (θ t) (p₁ t) (v₁ t) (hdiff t ht),
    show -(-(fderiv ℝ (gradient J₀) (θ t)).adjoint (p₁ t) + θ t) =
      (fderiv ℝ (gradient J₀) (θ t)).adjoint (p₁ t) - θ t by abel]

/-- Canonical leader backward costate on `[a, b]` with terminal value `p_T` at `b`. -/
noncomputable def leaderAdjoint (J₀ : Euc[p] → ℝ) (a b : ℝ) (p_T : Euc[p])
    (θ : ℝ → Euc[p]) : ℝ → Euc[p] := costateBackwardSol J₀ a b p_T θ θ
theorem leaderAdjoint_def (J₀ : Euc[p] → ℝ) (a b : ℝ) (p_T : Euc[p]) (θ : ℝ → Euc[p]) :
    leaderAdjoint J₀ a b p_T θ = @dite _ (∃ k, ODE.IsCaratheodoryLipschitzOn
      (fun t q ↦ (fderiv ℝ (gradient J₀) (θ t)).adjoint q - θ t) a b k)
      (Classical.propDecidable _) (fun h ↦ (Classical.choose_spec h).backwardSol p_T)
      (fun _ _ ↦ p_T) := by rfl
@[simp, grind =] theorem leaderAdjoint_terminal (J₀ : Euc[p] → ℝ) (a b : ℝ) (p_T : Euc[p])
    (θ : ℝ → Euc[p]) : leaderAdjoint J₀ a b p_T θ b = p_T :=
  costateBackwardSol_terminal J₀ a b p_T θ θ
/-- Continuity of `leaderAdjoint J₀ a b p_T θ` on `[a, b]`. -/
theorem continuousOn_leaderAdjoint (J₀ : Euc[p] → ℝ) (a b : ℝ) (p_T : Euc[p]) (θ : ℝ → Euc[p]) :
    ContinuousOn (leaderAdjoint J₀ a b p_T θ) (Icc a b) :=
  continuousOn_costateBackwardSol J₀ a b p_T θ θ
/-- `leaderAdjoint` satisfies `IsLeaderAdjointOn` under continuity of `θ` and `∇²J₀ ∘ θ`. -/
theorem isLeaderAdjointOn_leaderAdjoint {J₀ : Euc[p] → ℝ} {a b : ℝ} (p_T : Euc[p])
    {θ : ℝ → Euc[p]} (hab : a ≤ b)
    (hH : ContinuousOn (fun t ↦ fderiv ℝ (gradient J₀) (θ t)) (Icc a b))
    (hθ : ContinuousOn θ (Icc a b)) : IsLeaderAdjointOn J₀ a b p_T θ (leaderAdjoint J₀ a b p_T θ) :=
  (isCostateOn_costateBackwardSol p_T hab hH hθ).1
/-- `leaderAdjoint` satisfies `IsLeaderAdjointOn` when `J₀` is `C²` and `θ` is continuous. -/
theorem isLeaderAdjointOn_leaderAdjoint_of_contDiff {J₀ : Euc[p] → ℝ} {a b : ℝ} (p_T : Euc[p])
    {θ : ℝ → Euc[p]} (hab : a ≤ b) (hJ₀ : ContDiff ℝ 2 J₀) (hθ : ContinuousOn θ (Icc a b)) :
    IsLeaderAdjointOn J₀ a b p_T θ (leaderAdjoint J₀ a b p_T θ) :=
  isLeaderAdjointOn_leaderAdjoint p_T hab
    ((continuous_fderiv_gradient_of_contDiff_two hJ₀).comp_continuousOn hθ) hθ
/-- Backward integral equation for `leaderAdjoint` on `[a, b]`. -/
theorem leaderAdjoint_eq_add_integral {J₀ : Euc[p] → ℝ} {a b : ℝ} (p_T : Euc[p]) {θ : ℝ → Euc[p]}
    (hab : a ≤ b) (hH : ContinuousOn (fun t ↦ fderiv ℝ (gradient J₀) (θ t)) (Icc a b))
    (hθ : ContinuousOn θ (Icc a b)) : ∀ t ∈ Icc a b, leaderAdjoint J₀ a b p_T θ t =
      p_T + ∫ s in t..b, ((-(fderiv ℝ (gradient J₀) (θ s))).adjoint
        (leaderAdjoint J₀ a b p_T θ s) + θ s) :=
  (isCostateOn_costateBackwardSol p_T hab hH hθ).2
/-- Uniqueness on `[a, b]` of Carathéodory solutions to `IsLeaderAdjointOn`. -/
theorem eqOn_leaderAdjoint_of_isLeaderAdjointOn {J₀ : Euc[p] → ℝ} {a b : ℝ} {p_T : Euc[p]}
    {θ p₁ : ℝ → Euc[p]} (hab : a ≤ b)
    (hH : ContinuousOn (fun t ↦ fderiv ℝ (gradient J₀) (θ t)) (Icc a b))
    (hθ : ContinuousOn θ (Icc a b)) (hp₁ : IsLeaderAdjointOn J₀ a b p_T θ p₁) :
    EqOn p₁ (leaderAdjoint J₀ a b p_T θ) (Icc a b) :=
  eqOn_costateBackwardSol hab hH hθ hp₁.1 hp₁.2.1 hp₁.2.2

/-- Carathéodory forward linearized variational equation on `[a, b]` around trajectory `θ`. -/
def IsLinearizedTrajectoryOn (J₀ : Euc[p] → ℝ) (a b : ℝ) (θ v y : ℝ → Euc[p]) : Prop :=
  AbsolutelyContinuousOnInterval y a b ∧ y a = 0 ∧ ∀ᵐ t ∂volume.restrict (Icc a b),
    HasDerivAt y (-(fderiv ℝ (gradient J₀) (θ t)) (y t) + v t) t
theorem isLinearizedTrajectoryOn_def (J₀ : Euc[p] → ℝ) (a b : ℝ) (θ v y : ℝ → Euc[p]) :
    IsLinearizedTrajectoryOn J₀ a b θ v y = (AbsolutelyContinuousOnInterval y a b ∧ y a = 0 ∧
      ∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt y (-(fderiv ℝ (gradient J₀) (θ t)) (y t) + v t) t) := by rfl
@[simp, grind =] theorem isLinearizedTrajectoryOn_iff (J₀ : Euc[p] → ℝ) (a b : ℝ)
    (θ v y : ℝ → Euc[p]) : IsLinearizedTrajectoryOn J₀ a b θ v y ↔
      AbsolutelyContinuousOnInterval y a b ∧ y a = 0 ∧ ∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt y (-(fderiv ℝ (gradient J₀) (θ t)) (y t) + v t) t := by rfl

/-- Canonical solution on `[a, b]` of the forward linearized state equation around `θ`. -/
noncomputable def linearizedTrajectory (J₀ : Euc[p] → ℝ) (a b : ℝ) (θ v : ℝ → Euc[p]) :
    ℝ → Euc[p] := by
  classical
  exact if h : ∃ k, ODE.IsCaratheodoryLipschitzOn
      (fun t y ↦ -(fderiv ℝ (gradient J₀) (θ t)) y + v t) a b k then
    (Classical.choose_spec h).forwardSol 0 else 0
theorem linearizedTrajectory_def (J₀ : Euc[p] → ℝ) (a b : ℝ) (θ v : ℝ → Euc[p]) :
    linearizedTrajectory J₀ a b θ v = @dite _ (∃ k, ODE.IsCaratheodoryLipschitzOn
      (fun t y ↦ -(fderiv ℝ (gradient J₀) (θ t)) y + v t) a b k)
      (Classical.propDecidable _) (fun h ↦ (Classical.choose_spec h).forwardSol 0)
      (fun _ _ ↦ 0) := by rfl
@[simp, grind =] theorem linearizedTrajectory_initial (J₀ : Euc[p] → ℝ) (a b : ℝ)
    (θ v : ℝ → Euc[p]) : linearizedTrajectory J₀ a b θ v a = 0 := by
  classical rw [linearizedTrajectory_def]; split_ifs with h
  · exact (Classical.choose_spec h).forwardSol_initial 0
  · rfl
/-- Continuity of `linearizedTrajectory J₀ a b θ v` on `[a, b]`. -/
theorem continuousOn_linearizedTrajectory (J₀ : Euc[p] → ℝ) (a b : ℝ) (θ v : ℝ → Euc[p]) :
    ContinuousOn (linearizedTrajectory J₀ a b θ v) (Icc a b) := by
  classical rw [linearizedTrajectory_def]; split_ifs with h
  · exact (Classical.choose_spec h).continuousOn_forwardSol 0
  · exact continuousOn_const

private lemma isCaratheodoryLipschitzOn_linearizedField {J₀ : Euc[p] → ℝ} {a b : ℝ}
    {θ v : ℝ → Euc[p]} (hab : a ≤ b)
    (hH : ContinuousOn (fun t ↦ fderiv ℝ (gradient J₀) (θ t)) (Icc a b))
    (hv : IntegrableOn v (Icc a b) volume) :
    ODE.IsCaratheodoryLipschitzOn (fun t y ↦ -(fderiv ℝ (gradient J₀) (θ t)) y + v t) a b
      (fun t ↦ ‖-fderiv ℝ (gradient J₀) (θ t)‖) := by
  convert ODE.isCaratheodoryLipschitzOn_linear (A := fun t ↦ -fderiv ℝ (gradient J₀) (θ t)) hab
    (hH.neg.aestronglyMeasurable measurableSet_Icc)
    (ContinuousOn.norm hH.neg).integrableOn_Icc hv using 2

/-- `linearizedTrajectory` satisfies `IsLinearizedTrajectoryOn` on `[a, b]`. -/
theorem isLinearizedTrajectoryOn_linearizedTrajectory {J₀ : Euc[p] → ℝ} {a b : ℝ}
    {θ v : ℝ → Euc[p]} (hab : a ≤ b)
    (hH : ContinuousOn (fun t ↦ fderiv ℝ (gradient J₀) (θ t)) (Icc a b))
    (hv : IntegrableOn v (Icc a b) volume) :
    IsLinearizedTrajectoryOn J₀ a b θ v (linearizedTrajectory J₀ a b θ v) := by
  have hex := Exists.intro _ (isCaratheodoryLipschitzOn_linearizedField hab hH hv)
  rw [linearizedTrajectory_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact ⟨(Classical.choose_spec hex).absolutelyContinuousOnInterval_forwardSol 0,
    (Classical.choose_spec hex).forwardSol_initial 0,
    (Classical.choose_spec hex).ae_hasDerivAt_forwardSol 0⟩
/-- Integral equation for `linearizedTrajectory` on `[a, b]`. -/
theorem linearizedTrajectory_eq_integral {J₀ : Euc[p] → ℝ} {a b : ℝ} {θ v : ℝ → Euc[p]}
    (hab : a ≤ b) (hH : ContinuousOn (fun t ↦ fderiv ℝ (gradient J₀) (θ t)) (Icc a b))
    (hv : IntegrableOn v (Icc a b) volume) : ∀ t ∈ Icc a b, linearizedTrajectory J₀ a b θ v t =
      0 + ∫ s in a..t, ((-(fderiv ℝ (gradient J₀) (θ s))) (linearizedTrajectory J₀ a b θ v s) +
        v s) := by
  have hex := Exists.intro _ (isCaratheodoryLipschitzOn_linearizedField hab hH hv)
  intro t ht; rw [linearizedTrajectory_def, dite_eq_left_of_eq_true (eq_true hex)]
  simpa only [neg_apply] using (Classical.choose_spec hex).forwardSol_eq_add_intervalIntegral 0 t ht
/-- Uniqueness on `[a, b]` of Carathéodory solutions to `IsLinearizedTrajectoryOn`. -/
theorem eqOn_linearizedTrajectory_of_isLinearizedTrajectoryOn {J₀ : Euc[p] → ℝ} {a b : ℝ}
    {θ v y : ℝ → Euc[p]} (hab : a ≤ b)
    (hH : ContinuousOn (fun t ↦ fderiv ℝ (gradient J₀) (θ t)) (Icc a b))
    (hv : IntegrableOn v (Icc a b) volume) (hy : IsLinearizedTrajectoryOn J₀ a b θ v y) :
    EqOn y (linearizedTrajectory J₀ a b θ v) (Icc a b) := by
  have hf := isCaratheodoryLipschitzOn_linearizedField hab hH hv
  have hex := Exists.intro _ hf
  have hy_cont : ContinuousOn y (Icc a b) := uIcc_of_le hab ▸ hy.1.continuousOn
  have hy_int := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hab (hf.integrableOn_comp hy_cont)).mp ⟨hy.1, hy.2.2⟩
  rw [linearizedTrajectory_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact (Classical.choose_spec hex).eqOn_forwardSol_of_eq_add_intervalIntegral hy_cont
    fun t ht ↦ hy.2.1 ▸ hy_int t ht

end AdjointAndLinearized

section FollowerOptimality
variable {p : ℕ}

private lemma integrableOn_of_memLp_two {a b : ℝ} {v : ℝ → Euc[p]}
    (hv : MemLp v 2 (volume.restrict (Icc a b))) : IntegrableOn v (Icc a b) volume := by
  let _ : IsFiniteMeasure (volume.restrict (Icc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  exact hv.integrable one_le_two

private lemma integrableOn_lp_two {a b : ℝ} (w : Lp Euc[p] 2 (volume.restrict (Icc a b))) :
    IntegrableOn w (Icc a b) volume := integrableOn_of_memLp_two (Lp.memLp w)

private lemma intervalIntegral_eq_integral_restrict_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a ≤ b) (f : ℝ → E) :
    (∫ t in a..b, f t) = ∫ t, f t ∂volume.restrict (Icc a b) := by
  rw [intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioc_ae_eq_Icc]

private lemma integral_norm_le_mul_norm_lp {T : ℝ} (hT : 0 ≤ T)
    (h : Lp Euc[p] 2 (volume.restrict (Icc 0 T))) : (∫ s in 0..T, ‖h s‖) ≤ (T + 1) * ‖h‖ := by
  rcases eq_or_lt_of_le (norm_nonneg h) with hc0 | hc_pos
  · have hzero : h = 0 := norm_eq_zero.mp hc0.symm; subst hzero
    have hae : ∀ᵐ s, s ∈ Set.uIoc 0 T → ‖(0 : Lp Euc[p] 2 (volume.restrict (Icc 0 T))) s‖ = 0 := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
        (Lp.coeFn_zero Euc[p] 2 (volume.restrict (Icc 0 T)))] with s hs hst
      rw [uIoc_of_le hT] at hst; rw [hs (Ioc_subset_Icc_self hst), Pi.zero_apply, norm_zero]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero, norm_zero, mul_zero]
  · have hsq_i : IntervalIntegrable (fun s ↦ ‖h s‖ ^ 2) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
        ((Lp.memLp h).integrable_norm_pow two_ne_zero)
    have h1_i : IntervalIntegrable (fun s ↦ ‖h s‖) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (integrableOn_lp_two h).norm
    have hpt (s : ℝ) : ‖h s‖ ≤ (2 * ‖h‖)⁻¹ * ‖h s‖ ^ 2 + ‖h‖ / 2 := by
      have hp2 : 0 < 2 * ‖h‖ := by positivity
      rw [show (2 * ‖h‖)⁻¹ * ‖h s‖ ^ 2 + ‖h‖ / 2 = (‖h s‖ ^ 2 + ‖h‖ ^ 2) / (2 * ‖h‖) by
        field_simp [hp2.ne'], le_div_iff₀ hp2]; nlinarith [sq_nonneg (‖h s‖ - ‖h‖)]
    have hint := intervalIntegral.integral_mono_on hT h1_i
      ((hsq_i.const_mul _).add intervalIntegrable_const) fun s _ ↦ hpt s
    have hsq_eq : (∫ s in 0..T, ‖h s‖ ^ 2) = ‖h‖ ^ 2 := by
      rw [intervalIntegral_eq_integral_restrict_Icc hT, ← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun s ↦ (real_inner_self_eq_norm_sq (h s)).symm)
    rw [intervalIntegral.integral_add (hsq_i.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, hsq_eq, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, show (2 * ‖h‖)⁻¹ * ‖h‖ ^ 2 + T * (‖h‖ / 2) = ((1 + T) / 2) * ‖h‖ by
        field_simp [hc_pos.ne']] at hint
    exact hint.trans (mul_le_mul_of_nonneg_right (by linarith) hc_pos.le)

/-- Almost-everywhere equal integrable controls on `[a, b]` generate identical controlled
trajectories on `[a, b]`. -/
theorem eqOn_controlledTrajectory_of_ae_eq {J₀ : Euc[p] → ℝ} {a b : ℝ} {L : ℝ≥0}
    (θ₀ : Euc[p]) {u₁ u₂ : ℝ → Euc[p]} (hab : a ≤ b) (hL : LipschitzWith L (gradient J₀))
    (hu₁ : IntegrableOn u₁ (Icc a b) volume) (hu₂ : IntegrableOn u₂ (Icc a b) volume)
    (hae : u₁ =ᵐ[volume.restrict (Icc a b)] u₂) :
    EqOn (controlledTrajectory J₀ a b θ₀ u₁) (controlledTrajectory J₀ a b θ₀ u₂) (Icc a b) := by
  intro t ht
  have hgr := norm_controlledTrajectory_sub_le θ₀ θ₀ hab hL hu₁ hu₂ t ht
  have hae_t : ∀ᵐ s, s ∈ Set.uIoc a t → ‖u₁ s - u₂ s‖ = 0 := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with s hs hst
    rw [uIoc_of_le ht.1] at hst; rw [hs ⟨hst.1.le, hst.2.trans ht.2⟩, sub_self, norm_zero]
  simp only [sub_self, norm_zero, zero_add, intervalIntegral.integral_congr_ae hae_t,
    intervalIntegral.integral_zero, zero_mul] at hgr
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)

/-- Almost-everywhere equal integrable perturbations on `[a, b]` generate identical linearized
trajectories on `[a, b]`. -/
theorem eqOn_linearizedTrajectory_of_ae_eq {J₀ : Euc[p] → ℝ} {a b : ℝ} {θ v₁ v₂ : ℝ → Euc[p]}
    (hab : a ≤ b) (hH : ContinuousOn (fun t ↦ fderiv ℝ (gradient J₀) (θ t)) (Icc a b))
    (hv₁ : IntegrableOn v₁ (Icc a b) volume) (hv₂ : IntegrableOn v₂ (Icc a b) volume)
    (hae : v₁ =ᵐ[volume.restrict (Icc a b)] v₂) :
    EqOn (linearizedTrajectory J₀ a b θ v₁) (linearizedTrajectory J₀ a b θ v₂) (Icc a b) := by
  rcases isLinearizedTrajectoryOn_linearizedTrajectory hab hH hv₁ with ⟨hac, h0, hderiv⟩
  refine eqOn_linearizedTrajectory_of_isLinearizedTrajectoryOn hab hH hv₂ ⟨hac, h0, ?_⟩
  filter_upwards [hderiv, hae] with t ht heq; rwa [← heq]

private lemma isCaratheodoryLipschitzOn_linearizedConst {J₀ : Euc[p] → ℝ} {a b : ℝ} {L : ℝ≥0}
    {θ v : ℝ → Euc[p]} (hab : a ≤ b) (hL : LipschitzWith L (gradient J₀))
    (hH : ContinuousOn (fun t ↦ fderiv ℝ (gradient J₀) (θ t)) (Icc a b))
    (hv : IntegrableOn v (Icc a b) volume) :
    ODE.IsCaratheodoryLipschitzOn (fun t y ↦ -(fderiv ℝ (gradient J₀) (θ t)) y + v t) a b
      (fun _ ↦ (L : ℝ)) := by
  have h1 := isCaratheodoryLipschitzOn_linearizedField hab hH hv
  rw [ODE.isCaratheodoryLipschitzOn_iff] at h1 ⊢
  refine ⟨hab, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ NNReal.coe_nonneg L, h1.2.2.2.1, h1.2.2.2.2.1, ?_⟩
  filter_upwards [h1.2.2.2.2.2] with t ht x y
  exact (ht x y).trans (mul_le_mul_of_nonneg_right
    ((norm_neg _).trans_le (norm_fderiv_le_of_lipschitz ℝ hL)) (norm_nonneg _))

private lemma norm_linearizedTrajectory_le_const {J₀ : Euc[p] → ℝ} {T : ℝ} {L : ℝ≥0} (hT : 0 ≤ T)
    (hJ₀ : ContDiff ℝ 2 J₀) (hL : LipschitzWith L (gradient J₀)) {θ : ℝ → Euc[p]}
    (hθ : ContinuousOn θ (Icc 0 T)) (h : Lp Euc[p] 2 (volume.restrict (Icc 0 T))) :
    ∀ t ∈ Icc 0 T, ‖linearizedTrajectory J₀ 0 T θ h t‖ ≤
      ((T + 1) * Real.exp ((L : ℝ) * T)) * ‖h‖ := by
  intro t ht
  have hH := (continuous_fderiv_gradient_of_contDiff_two hJ₀).comp_continuousOn hθ
  have hf := isCaratheodoryLipschitzOn_linearizedConst hT hL hH (integrableOn_lp_two h)
  have hbnd := ODE.norm_sub_le_of_eq_add_intervalIntegral (f₂ := fun _ _ ↦ (0 : Euc[p]))
    (x₂ := fun _ ↦ (0 : Euc[p])) hf (continuousOn_linearizedTrajectory J₀ 0 T θ h)
    continuousOn_const integrableOn_zero
    (fun r hr ↦ by rw [linearizedTrajectory_initial]
                   exact linearizedTrajectory_eq_integral hT hH (integrableOn_lp_two h) r hr)
    (fun _ _ ↦ by simp) t ht
  simp only [linearizedTrajectory_initial, sub_zero, norm_zero, zero_add, map_zero, neg_zero,
    intervalIntegral.integral_const, smul_eq_mul] at hbnd
  have h1 := (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (integrableOn_lp_two h).norm)).trans (integral_norm_le_mul_norm_lp hT h)
  have h2 := Real.exp_le_exp.mpr (by nlinarith [ht.2, NNReal.coe_nonneg L] : t * L ≤ L * T)
  exact hbnd.trans ((mul_le_mul h1 h2 (Real.exp_nonneg _) (by positivity)).trans_eq (by ring))

/-- Nonlinear control-to-state map sending an $L^2([0, T])$ control perturbation `w` over baseline
drift `f₀` to `t ↦ controlledTrajectory J₀ 0 T θ₀ (f₀ + w) t` in `C(Icc 0 T, Euc[p])`. -/
noncomputable def controlledTrajectoryCMap (J₀ : Euc[p] → ℝ) {T : ℝ} (_hT : 0 ≤ T) (θ₀ : Euc[p])
    (f₀ : ℝ → Euc[p]) (w : Lp Euc[p] 2 (volume.restrict (Icc 0 T))) : C(Icc 0 T, Euc[p]) :=
  ⟨fun t ↦ controlledTrajectory J₀ 0 T θ₀ (f₀ + w) t,
    (continuousOn_controlledTrajectory J₀ 0 T θ₀ (f₀ + w)).comp_continuous
      continuous_subtype_val Subtype.prop⟩
theorem controlledTrajectoryCMap_def (J₀ : Euc[p] → ℝ) {T : ℝ} (hT : 0 ≤ T) (θ₀ : Euc[p])
    (f₀ : ℝ → Euc[p]) (w : Lp Euc[p] 2 (volume.restrict (Icc 0 T))) :
    controlledTrajectoryCMap J₀ hT θ₀ f₀ w =
      ⟨fun t ↦ controlledTrajectory J₀ 0 T θ₀ (f₀ + w) t,
        (continuousOn_controlledTrajectory J₀ 0 T θ₀ (f₀ + w)).comp_continuous
          continuous_subtype_val Subtype.prop⟩ := by rfl
@[simp, grind =] theorem controlledTrajectoryCMap_apply (J₀ : Euc[p] → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (θ₀ : Euc[p]) (f₀ : ℝ → Euc[p]) (w : Lp Euc[p] 2 (volume.restrict (Icc 0 T)))
    (t : Icc 0 T) :
    controlledTrajectoryCMap J₀ hT θ₀ f₀ w t =
      controlledTrajectory J₀ 0 T θ₀ (f₀ + w) t := by rfl

/-- Bounded linear control-to-linearized-state operator sending an $L^2([0, T])$ perturbation `h`
to `t ↦ linearizedTrajectory J₀ 0 T θ h t` in `C(Icc 0 T, Euc[p])`. -/
noncomputable def linearizedTrajectoryCLM (J₀ : Euc[p] → ℝ) {T : ℝ} {L : ℝ≥0} (hT : 0 ≤ T)
    (hJ₀ : ContDiff ℝ 2 J₀) (hL : LipschitzWith L (gradient J₀)) {θ : ℝ → Euc[p]}
    (hθ : ContinuousOn θ (Icc 0 T)) :
    Lp Euc[p] 2 (volume.restrict (Icc 0 T)) →L[ℝ] C(Icc 0 T, Euc[p]) := by
  have hH := (continuous_fderiv_gradient_of_contDiff_two hJ₀).comp_continuousOn hθ
  refine LinearMap.mkContinuous
    { toFun := fun h ↦ ⟨fun t ↦ linearizedTrajectory J₀ 0 T θ h t,
        (continuousOn_linearizedTrajectory J₀ 0 T θ h).comp_continuous
          continuous_subtype_val Subtype.prop⟩
      map_add' := fun h₁ h₂ ↦ ContinuousMap.ext fun t ↦ by
        change linearizedTrajectory J₀ 0 T θ (h₁ + h₂ : Lp Euc[p] 2 _) t = _
        rw [eqOn_linearizedTrajectory_of_ae_eq hT hH (integrableOn_lp_two (h₁ + h₂))
          ((integrableOn_lp_two h₁).add (integrableOn_lp_two h₂)) (Lp.coeFn_add h₁ h₂) t.2]
        rcases isLinearizedTrajectoryOn_linearizedTrajectory hT hH (integrableOn_lp_two h₁) with
          ⟨hac₁, _, hd₁⟩
        rcases isLinearizedTrajectoryOn_linearizedTrajectory hT hH (integrableOn_lp_two h₂) with
          ⟨hac₂, _, hd₂⟩
        refine (eqOn_linearizedTrajectory_of_isLinearizedTrajectoryOn hT hH
          ((integrableOn_lp_two h₁).add (integrableOn_lp_two h₂)) ⟨hac₁.add hac₂, by simp, ?_⟩
          t.2).symm
        filter_upwards [hd₁, hd₂] with s hs₁ hs₂
        exact (hs₁.add hs₂).congr_deriv (by simp only [Pi.add_apply, map_add]; abel)
      map_smul' := fun c h ↦ ContinuousMap.ext fun t ↦ by
        change linearizedTrajectory J₀ 0 T θ (c • h : Lp Euc[p] 2 _) t = _
        rw [eqOn_linearizedTrajectory_of_ae_eq hT hH (integrableOn_lp_two (c • h))
          ((integrableOn_lp_two h).smul c) (Lp.coeFn_smul c h) t.2]
        rcases isLinearizedTrajectoryOn_linearizedTrajectory hT hH (integrableOn_lp_two h) with
          ⟨hac, _, hd⟩
        refine (eqOn_linearizedTrajectory_of_isLinearizedTrajectoryOn hT hH
          ((integrableOn_lp_two h).smul c) ⟨hac.const_smul c, by simp, ?_⟩ t.2).symm
        filter_upwards [hd] with s hs
        exact (hs.const_smul c).congr_deriv (by simp only [Pi.smul_apply, map_smul]; module) }
    ((T + 1) * Real.exp ((L : ℝ) * T)) fun h ↦
      (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦
        norm_linearizedTrajectory_le_const hT hJ₀ hL hθ h t t.2
theorem linearizedTrajectoryCLM_def (J₀ : Euc[p] → ℝ) {T : ℝ} {L : ℝ≥0} (hT : 0 ≤ T)
    (hJ₀ : ContDiff ℝ 2 J₀) (hL : LipschitzWith L (gradient J₀)) {θ : ℝ → Euc[p]}
    (hθ : ContinuousOn θ (Icc 0 T)) (h : Lp Euc[p] 2 (volume.restrict (Icc 0 T))) :
    linearizedTrajectoryCLM J₀ hT hJ₀ hL hθ h =
      ⟨fun t ↦ linearizedTrajectory J₀ 0 T θ h t,
        (continuousOn_linearizedTrajectory J₀ 0 T θ h).comp_continuous
          continuous_subtype_val Subtype.prop⟩ := by rfl
@[simp, grind =] theorem linearizedTrajectoryCLM_apply (J₀ : Euc[p] → ℝ) {T : ℝ} {L : ℝ≥0}
    (hT : 0 ≤ T) (hJ₀ : ContDiff ℝ 2 J₀) (hL : LipschitzWith L (gradient J₀)) {θ : ℝ → Euc[p]}
    (hθ : ContinuousOn θ (Icc 0 T)) (h : Lp Euc[p] 2 (volume.restrict (Icc 0 T)))
    (t : Icc 0 T) :
    linearizedTrajectoryCLM J₀ hT hJ₀ hL hθ h t = linearizedTrajectory J₀ 0 T θ h t := by rfl

private lemma norm_controlledTrajectory_lp_sub_le {J₀ : Euc[p] → ℝ} {T : ℝ} {L : ℝ≥0} (hT : 0 ≤ T)
    (hL : LipschitzWith L (gradient J₀)) (θ₀ : Euc[p]) {f₀ : ℝ → Euc[p]}
    (hf₀ : IntegrableOn f₀ (Icc 0 T) volume) (w₁ w₂ : Lp Euc[p] 2 (volume.restrict (Icc 0 T))) :
    ∀ t ∈ Icc 0 T,
      ‖controlledTrajectory J₀ 0 T θ₀ (f₀ + w₁) t - controlledTrajectory J₀ 0 T θ₀ (f₀ + w₂) t‖ ≤
        ((T + 1) * Real.exp ((L : ℝ) * T)) * ‖w₁ - w₂‖ := by
  intro t ht
  have hgr := norm_controlledTrajectory_sub_le θ₀ θ₀ hT hL
    (hf₀.add (integrableOn_lp_two w₁)) (hf₀.add (integrableOn_lp_two w₂)) t ht
  have hae_sub : ∀ᵐ s, s ∈ Set.uIoc 0 t →
      ‖(f₀ + ↑w₁) s - (f₀ + ↑w₂) s‖ = ‖(w₁ - w₂ : Lp Euc[p] 2 _) s‖ := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (Lp.coeFn_sub w₁ w₂)] with s hs hst
    rw [uIoc_of_le ht.1] at hst
    simp only [Pi.add_apply, Pi.sub_apply, hs ⟨hst.1.le, hst.2.trans ht.2⟩]; congr 1; abel
  rw [sub_self, norm_zero, zero_add, sub_zero, intervalIntegral.integral_congr_ae hae_sub] at hgr
  have h1 := (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (integrableOn_lp_two (w₁ - w₂)).norm)).trans (integral_norm_le_mul_norm_lp hT (w₁ - w₂))
  have h2 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (NNReal.coe_nonneg L))
  exact hgr.trans ((mul_le_mul h1 h2 (Real.exp_nonneg _) (by positivity)).trans_eq (by ring))

/-- Strict Fréchet differentiability of `controlledTrajectoryCMap` at any $L^2([0, T])$ control
perturbation `w₀`, with derivative `linearizedTrajectoryCLM`. -/
theorem hasStrictFDerivAt_controlledTrajectoryCMap {J₀ : Euc[p] → ℝ} {T : ℝ} {L : ℝ≥0}
    (hT : 0 ≤ T) (hJ₀ : ContDiff ℝ 2 J₀) (hL : LipschitzWith L (gradient J₀)) (θ₀ : Euc[p])
    {f₀ : ℝ → Euc[p]} (hf₀ : IntegrableOn f₀ (Icc 0 T) volume)
    (w₀ : Lp Euc[p] 2 (volume.restrict (Icc 0 T))) :
    HasStrictFDerivAt (controlledTrajectoryCMap J₀ hT θ₀ f₀)
      (linearizedTrajectoryCLM J₀ hT hJ₀ hL
        (continuousOn_controlledTrajectory J₀ 0 T θ₀ (f₀ + w₀))) w₀ := by
  set C₁ : ℝ := (T + 1) * Real.exp ((L : ℝ) * T)
  have hC₁_pos : 0 < C₁ := by positivity
  set θ₀_tr := controlledTrajectory J₀ 0 T θ₀ (f₀ + w₀)
  have hθ₀_cont := continuousOn_controlledTrajectory J₀ 0 T θ₀ (f₀ + w₀)
  have hH₀_cont := (continuous_fderiv_gradient_of_contDiff_two hJ₀).comp_continuousOn hθ₀_cont
  obtain ⟨R₀, hR₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hθ₀_cont
  set R : ℝ := max R₀ 0 + C₁
  have huc := (isCompact_closedBall (0 : Euc[p]) R).uniformContinuousOn_of_continuous
    (continuous_fderiv_gradient_of_contDiff_two hJ₀).neg.continuousOn
  rw [hasStrictFDerivAt_iff_isLittleO, isLittleO_iff]; intro c hc
  set ε' : ℝ := c / (C₁ * C₁ + 1)
  have hε'_pos : 0 < ε' := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε' hε'_pos
  set r₀ : ℝ := min 1 (δ / (C₁ + 1))
  have hr₀_pos : 0 < r₀ := lt_min zero_lt_one (div_pos hδ_pos (by positivity))
  filter_upwards [Metric.ball_mem_nhds (w₀, w₀) hr₀_pos] with ⟨w₁, w₂⟩ hw
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hw
  have hw_sub (w : Lp Euc[p] 2 _) (hlt : dist w w₀ < r₀) : ‖w - w₀‖ ≤ 1 ∧ C₁ * ‖w - w₀‖ < δ := by
    rw [dist_eq_norm] at hlt
    have h2 := (lt_div_iff₀' (by positivity : 0 < C₁ + 1)).mp (hlt.trans_le (min_le_right _ _))
    exact ⟨hlt.le.trans (min_le_left _ _), by nlinarith [norm_nonneg (w - w₀)]⟩
  rcases hw_sub w₁ hw.1 with ⟨hw₁_1, hw₁_δ⟩; rcases hw_sub w₂ hw.2 with ⟨hw₂_1, hw₂_δ⟩
  set θ₁ := controlledTrajectory J₀ 0 T θ₀ (f₀ + w₁)
  set θ₂ := controlledTrajectory J₀ 0 T θ₀ (f₀ + w₂)
  have h_in_B (w : Lp Euc[p] 2 (volume.restrict (Icc 0 T))) (h1 : ‖w - w₀‖ ≤ 1)
      (hd : C₁ * ‖w - w₀‖ < δ) (s : ℝ) (hs : s ∈ Icc 0 T) :
      controlledTrajectory J₀ 0 T θ₀ (f₀ + ↑w) s ∈
        Metric.ball (θ₀_tr s) δ ∩ Metric.closedBall 0 R := by
    have hle := norm_controlledTrajectory_lp_sub_le hT hL θ₀ hf₀ w w₀ s hs
    refine ⟨by rw [Metric.mem_ball, dist_eq_norm]; exact hle.trans_lt hd, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri : ‖controlledTrajectory J₀ 0 T θ₀ (f₀ + ↑w) s‖ ≤
        ‖θ₀_tr s‖ + ‖controlledTrajectory J₀ 0 T θ₀ (f₀ + ↑w) s - θ₀_tr s‖ := by
      simpa using norm_add_le (θ₀_tr s) (controlledTrajectory J₀ 0 T θ₀ (f₀ + ↑w) s - θ₀_tr s)
    linarith [(hR₀ s hs).trans (le_max_left R₀ 0), mul_le_of_le_one_right hC₁_pos.le h1]
  have hrem_pt (s : ℝ) (hs : s ∈ Icc 0 T) :
      ‖(-gradient J₀ (θ₁ s)) - (-gradient J₀ (θ₂ s)) -
        (-fderiv ℝ (gradient J₀) (θ₀_tr s)) (θ₁ s - θ₂ s)‖ ≤ ε' * C₁ * ‖w₁ - w₂‖ := by
    have hm₀ : θ₀_tr s ∈ Metric.closedBall (0 : Euc[p]) R := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith [(hR₀ s hs).trans (le_max_left R₀ 0)]
    exact (Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := fun x ↦ -gradient J₀ x) (f' := fun x ↦ -fderiv ℝ (gradient J₀) x)
      (φ := -fderiv ℝ (gradient J₀) (θ₀_tr s)) (s := segment ℝ (θ₂ s) (θ₁ s)) (C := ε')
      (fun z _ ↦
        ((differentiable_gradient_of_contDiff_two hJ₀ z).hasFDerivAt.neg).hasFDerivWithinAt)
      (fun z hz ↦ by
        have hz_in := ((convex_ball (θ₀_tr s) δ).inter (convex_closedBall 0 R)).segment_subset
          (h_in_B w₂ hw₂_1 hw₂_δ s hs) (h_in_B w₁ hw₁_1 hw₁_δ s hs) hz
        have hdz := hδ z hz_in.2 (θ₀_tr s) hm₀ hz_in.1
        rw [dist_eq_norm] at hdz; exact hdz.le)
      (convex_segment _ _) (left_mem_segment _ _ _) (right_mem_segment _ _ _)).trans
      (by rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (norm_controlledTrajectory_lp_sub_le hT hL θ₀ hf₀ w₁ w₂ s hs) hε'_pos.le)
  set y := linearizedTrajectory J₀ 0 T θ₀_tr (w₁ - w₂ : Lp Euc[p] 2 _)
  set e : ℝ → Euc[p] := fun s ↦ θ₁ s - θ₂ s - y s
  have he_cont : ContinuousOn e (Icc 0 T) :=
    ((continuousOn_controlledTrajectory J₀ 0 T θ₀ (f₀ + w₁)).sub
      (continuousOn_controlledTrajectory J₀ 0 T θ₀ (f₀ + w₂))).sub
      (continuousOn_linearizedTrajectory J₀ 0 T θ₀_tr _)
  have he_gr (r : ℝ) (hr : r ∈ Icc 0 T) :
      ‖e r‖ ≤ T * (ε' * C₁ * ‖w₁ - w₂‖) + ∫ s in 0..r, (L : ℝ) * ‖e s‖ := by
    have hi_c (w : Lp Euc[p] 2 (volume.restrict (Icc 0 T))) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (((isCaratheodoryLipschitzOn_controlledGrad hT hL
          (hf₀.add (integrableOn_lp_two w))).integrableOn_comp
          (continuousOn_controlledTrajectory J₀ 0 T θ₀ (f₀ + w))).mono_set
          (Icc_subset_Icc_right hr.2))
    have hiy := (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
      (((isCaratheodoryLipschitzOn_linearizedField hT hH₀_cont
        (integrableOn_lp_two (w₁ - w₂))).integrableOn_comp
        (continuousOn_linearizedTrajectory J₀ 0 T θ₀_tr (w₁ - w₂ : Lp Euc[p] 2 _))).mono_set
        (Icc_subset_Icc_right hr.2))
    have he_eq : e r = ∫ s in 0..r, ((-gradient J₀ (θ₁ s) + (f₀ + ↑w₁) s) -
        (-gradient J₀ (θ₂ s) + (f₀ + ↑w₂) s) -
        (-(fderiv ℝ (gradient J₀) (θ₀_tr s)) (y s) + (w₁ - w₂ : Lp Euc[p] 2 _) s)) := by
      dsimp only [e, θ₁, θ₂, y]
      rw [controlledTrajectory_eq_add_intervalIntegral θ₀ hT hL
          (hf₀.add (integrableOn_lp_two w₁)) r hr,
        controlledTrajectory_eq_add_intervalIntegral θ₀ hT hL
          (hf₀.add (integrableOn_lp_two w₂)) r hr,
        linearizedTrajectory_eq_integral hT hH₀_cont (integrableOn_lp_two (w₁ - w₂)) r hr,
        add_sub_add_left_eq_sub, zero_add]
      simp only [neg_apply]
      rw [← intervalIntegral.integral_sub (hi_c w₁) (hi_c w₂),
        ← intervalIntegral.integral_sub ((hi_c w₁).sub (hi_c w₂)) hiy]
    have hke_int : IntervalIntegrable (fun s ↦ (L : ℝ) * ‖e s‖) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        ((he_cont.norm.const_smul (L : ℝ)).integrableOn_Icc.mono_set (Icc_subset_Icc_right hr.2))
    have hae_bd : ∀ᵐ s, s ∈ Ioc 0 r →
        ‖(-gradient J₀ (θ₁ s) + (f₀ + ↑w₁) s) - (-gradient J₀ (θ₂ s) + (f₀ + ↑w₂) s) -
          (-(fderiv ℝ (gradient J₀) (θ₀_tr s)) (y s) + (w₁ - w₂ : Lp Euc[p] 2 _) s)‖ ≤
          ε' * C₁ * ‖w₁ - w₂‖ + (L : ℝ) * ‖e s‖ := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (Lp.coeFn_sub w₁ w₂)] with s hs hsr
      have hsT : s ∈ Icc 0 T := ⟨hsr.1.le, hsr.2.trans hr.2⟩
      rw [show (-gradient J₀ (θ₁ s) + (f₀ + ↑w₁) s) - (-gradient J₀ (θ₂ s) + (f₀ + ↑w₂) s) -
          (-(fderiv ℝ (gradient J₀) (θ₀_tr s)) (y s) + (w₁ - w₂ : Lp Euc[p] 2 _) s) =
          ((-gradient J₀ (θ₁ s)) - (-gradient J₀ (θ₂ s)) -
            (-fderiv ℝ (gradient J₀) (θ₀_tr s)) (θ₁ s - θ₂ s)) +
          (-fderiv ℝ (gradient J₀) (θ₀_tr s)) (e s) by
        simp only [Pi.add_apply, Pi.sub_apply, hs hsT, e, map_sub, neg_apply]; abel]
      exact (norm_add_le _ _).trans (add_le_add (hrem_pt s hsT)
        (((-fderiv ℝ (gradient J₀) (θ₀_tr s)).le_opNorm (e s)).trans (mul_le_mul_of_nonneg_right
          ((norm_neg _).trans_le (norm_fderiv_le_of_lipschitz ℝ hL)) (norm_nonneg _))))
    rw [he_eq]
    refine (intervalIntegral.norm_integral_le_of_norm_le hr.1 hae_bd
      (intervalIntegrable_const.add hke_int)).trans ?_
    rw [intervalIntegral.integral_add intervalIntegrable_const hke_int,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    gcongr; exact hr.2
  have he_all := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 he_cont.norm
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ NNReal.coe_nonneg L) he_gr
  rw [ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg (w₁ - w₂)))]; intro t
  have ht_bd := he_all t t.2
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at ht_bd
  have hexp_le : Real.exp ((t : ℝ) * (L : ℝ)) ≤ Real.exp ((L : ℝ) * T) :=
    Real.exp_le_exp.mpr (by nlinarith [t.2.2, NNReal.coe_nonneg L])
  have hTC : T * Real.exp ((L : ℝ) * T) ≤ C₁ := by
    dsimp only [C₁]; nlinarith [Real.exp_nonneg ((L : ℝ) * T)]
  calc ‖(controlledTrajectoryCMap J₀ hT θ₀ f₀ w₁ - controlledTrajectoryCMap J₀ hT θ₀ f₀ w₂ -
        linearizedTrajectoryCLM J₀ hT hJ₀ hL hθ₀_cont (w₁ - w₂)) t‖
    _ ≤ (T * (ε' * C₁ * ‖w₁ - w₂‖)) * Real.exp ((L : ℝ) * T) :=
        ht_bd.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
    _ = (T * Real.exp ((L : ℝ) * T)) * (ε' * C₁ * ‖w₁ - w₂‖) := by ring
    _ ≤ C₁ * (ε' * C₁ * ‖w₁ - w₂‖) := mul_le_mul_of_nonneg_right hTC (by positivity)
    _ = (ε' * (C₁ * C₁)) * ‖w₁ - w₂‖ := by ring
    _ ≤ c * ‖w₁ - w₂‖ := mul_le_mul_of_nonneg_right
        (by dsimp only [ε']; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith [hc.le, sq_nonneg C₁]) (norm_nonneg _)

/-- Continuous linear embedding of `C(Icc 0 T, Euc[p])` into `Lp Euc[p] 2` on `[0, T]`. -/
noncomputable def continuousMapToLp2 {T : ℝ} (hT : 0 ≤ T) :
    C(Icc 0 T, Euc[p]) →L[ℝ] Lp Euc[p] 2 (volume.restrict (Icc 0 T)) := by
  set μ := volume.restrict (Icc 0 T)
  have hmem (θ : C(Icc 0 T, Euc[p])) : MemLp (IccExtend hT θ) 2 μ :=
    MemLp.of_bound (θ.continuous.Icc_extend'.aestronglyMeasurable) ‖θ‖ (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [IccExtend_of_mem hT θ ht]; exact ContinuousMap.norm_coe_le_norm θ ⟨t, ht⟩)
  refine LinearMap.mkContinuous
    { toFun := fun θ ↦ (hmem θ).toLp (IccExtend hT θ)
      map_add' := fun θ₁ θ₂ ↦ (MemLp.toLp_congr (hmem (θ₁ + θ₂)) ((hmem θ₁).add (hmem θ₂)) (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          simp [IccExtend_of_mem hT _ ht])).trans ((hmem θ₁).toLp_add (hmem θ₂))
      map_smul' := fun r θ ↦ by
        rw [RingHom.id_apply]
        exact (MemLp.toLp_congr (hmem (r • θ)) ((hmem θ).const_smul r) (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          simp [IccExtend_of_mem hT _ ht])).trans ((hmem θ).toLp_const_smul r) }
    (Real.sqrt T) fun θ ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt hT,
        ← real_inner_self_eq_norm_sq, L2.inner_def, ← intervalIntegral_eq_integral_restrict_Icc hT]
      have hi : IntervalIntegrable (fun t ↦ inner ℝ (((hmem θ).toLp (IccExtend hT θ)) t)
          (((hmem θ).toLp (IccExtend hT θ)) t)) volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (L2.integrable_inner _ _)
      have hae : ∀ᵐ t ∂μ, inner ℝ (((hmem θ).toLp (IccExtend hT θ)) t)
          (((hmem θ).toLp (IccExtend hT θ)) t) ≤ ‖θ‖ ^ 2 := by
        filter_upwards [(hmem θ).coeFn_toLp, ae_restrict_mem measurableSet_Icc] with t h1 ht
        rw [h1, IccExtend_of_mem hT θ ht, real_inner_self_eq_norm_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm θ ⟨t, ht⟩) 2
      simpa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using
        intervalIntegral.integral_mono_ae_restrict hT hi intervalIntegrable_const hae
theorem continuousMapToLp2_def {T : ℝ} (hT : 0 ≤ T) (θ : C(Icc 0 T, Euc[p])) :
    continuousMapToLp2 hT θ =
      (MemLp.of_bound (θ.continuous.Icc_extend'.aestronglyMeasurable) ‖θ‖ (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [IccExtend_of_mem hT θ ht]; exact ContinuousMap.norm_coe_le_norm θ ⟨t, ht⟩)).toLp
        (IccExtend hT θ) := by rfl

/-- Almost-everywhere evaluation of `continuousMapToLp2` on `[0, T]` via `IccExtend`. -/
theorem continuousMapToLp2_coeFn {T : ℝ} (hT : 0 ≤ T) (θ : C(Icc 0 T, Euc[p])) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), continuousMapToLp2 hT θ t = IccExtend hT θ t := by
  exact (MemLp.of_bound (θ.continuous.Icc_extend'.aestronglyMeasurable) ‖θ‖ (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [IccExtend_of_mem hT θ ht]; exact ContinuousMap.norm_coe_le_norm θ ⟨t, ht⟩)).coeFn_toLp

private lemma hasDerivAt_half_mul_norm_sq_comp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {γ : ℝ → H} {γ' : H} (c : ℝ) (hγ : HasDerivAt γ γ' 0) :
    HasDerivAt (fun ε ↦ (c / 2) * ‖γ ε‖ ^ 2) (c * inner ℝ (γ 0) γ') 0 := by
  have h1 : (fun ε ↦ (c / 2) * ‖γ ε‖ ^ 2) = fun ε ↦ (c / 2) * inner ℝ (γ ε) (γ ε) :=
    funext fun ε ↦ by rw [real_inner_self_eq_norm_sq]
  rw [h1]; exact ((hγ.inner ℝ hγ).const_mul (c / 2)).congr_deriv (by rw [real_inner_comm]; ring)

private lemma intervalIntegrable_inner_of_continuousOn {T : ℝ} (hT : 0 ≤ T) {q v : ℝ → Euc[p]}
    (hq : ContinuousOn q (Icc 0 T)) (hv : IntegrableOn v (Icc 0 T) volume) :
    IntervalIntegrable (fun t ↦ inner ℝ (q t) (v t)) volume 0 T := by
  obtain ⟨Mp, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
  refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
    ((hv.norm.const_mul (max Mp 0)).mono'
      ((hq.aestronglyMeasurable measurableSet_Icc).inner hv.aestronglyMeasurable) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right ((hMp t ht).trans (le_max_left Mp 0)) (norm_nonneg _))

private lemma adjoint_duality_integral {J₀ : Euc[p] → ℝ} {T α : ℝ} {L : ℝ≥0}
    (hT : 0 ≤ T) (hJ₀ : ContDiff ℝ 2 J₀) (_ : LipschitzWith L (gradient J₀))
    (θ₀ p_T : Euc[p]) {u v : ℝ → Euc[p]} (_hu : IntegrableOn u (Icc 0 T) volume)
    (hv : IntegrableOn v (Icc 0 T) volume) :
    let θ := controlledTrajectory J₀ 0 T θ₀ u
    let q := costateBackwardSol J₀ 0 T p_T θ (fun s ↦ α • θ s)
    let y := linearizedTrajectory J₀ 0 T θ v
    (∫ t in 0..T, inner ℝ (α • θ t) (y t)) + inner ℝ p_T (y T) =
      ∫ t in 0..T, inner ℝ (q t) (v t) := by
  intro θ q y
  have hθ_cont := continuousOn_controlledTrajectory J₀ 0 T θ₀ u
  have hH_cont := (continuous_fderiv_gradient_of_contDiff_two hJ₀).comp_continuousOn hθ_cont
  have hy_cont := continuousOn_linearizedTrajectory J₀ 0 T θ v
  have hq_cont := continuousOn_costateBackwardSol J₀ 0 T p_T θ (fun s ↦ α • θ s)
  have hdual := ODE.inner_adjoint_sub_eq_integral (A := fun s ↦ -fderiv ℝ (gradient J₀) (θ s))
    (v := v) (g := fun s ↦ α • θ s) (y := y) (p := q) hT
    (hH_cont.neg.aestronglyMeasurable measurableSet_Icc)
    (ContinuousOn.norm hH_cont.neg).integrableOn_Icc hv
    (hθ_cont.const_smul α).integrableOn_Icc hy_cont hq_cont
    (fun t ht ↦ by
      rw [show y 0 = 0 from linearizedTrajectory_initial J₀ 0 T θ v]
      exact linearizedTrajectory_eq_integral hT hH_cont hv t ht)
    (fun t ht ↦ by
      rw [show q T = p_T from costateBackwardSol_terminal J₀ 0 T p_T θ _]
      exact (isCostateOn_costateBackwardSol p_T hT hH_cont (hθ_cont.const_smul α)).2 t ht)
  rw [show q T = p_T from costateBackwardSol_terminal J₀ 0 T p_T θ _,
    show y 0 = 0 from linearizedTrajectory_initial J₀ 0 T θ v, inner_zero_right, sub_zero] at hdual
  have hi_gy : IntervalIntegrable (fun t ↦ inner ℝ (α • θ t) (y t)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      ((hθ_cont.const_smul α).inner hy_cont).integrableOn_Icc
  rw [intervalIntegral.integral_sub
    (intervalIntegrable_inner_of_continuousOn hT hq_cont hv) hi_gy] at hdual
  linarith

/-- Pontryagin adjoint-linearized duality identity on `[0, T]` pairing `followerAdjoint` with
`linearizedTrajectory`. -/
theorem followerAdjoint_duality_integral {J₀ : Euc[p] → ℝ} {T α : ℝ} {L : ℝ≥0}
    (hT : 0 ≤ T) (hJ₀ : ContDiff ℝ 2 J₀) (hL : LipschitzWith L (gradient J₀))
    (θ₀ : Euc[p]) {u v : ℝ → Euc[p]} (hu : IntegrableOn u (Icc 0 T) volume)
    (hv : IntegrableOn v (Icc 0 T) volume) :
    let θ := controlledTrajectory J₀ 0 T θ₀ u
    let p₂ := followerAdjoint J₀ α 0 T θ
    let y := linearizedTrajectory J₀ 0 T θ v
    (∫ t in 0..T, inner ℝ (α • θ t) (y t)) = ∫ t in 0..T, inner ℝ (p₂ t) (v t) := by
  intro θ p₂ y
  have h := adjoint_duality_integral (α := α) hT hJ₀ hL θ₀ 0 hu hv
  simp only [inner_zero_left, add_zero] at h
  exact h

/-- Pontryagin adjoint-linearized duality identity on `[0, T]` pairing `leaderAdjoint` (with
terminal value `p_T`) and `linearizedTrajectory`. -/
theorem leaderAdjoint_duality_integral {J₀ : Euc[p] → ℝ} {T : ℝ} {L : ℝ≥0}
    (hT : 0 ≤ T) (hJ₀ : ContDiff ℝ 2 J₀) (hL : LipschitzWith L (gradient J₀))
    (θ₀ p_T : Euc[p]) {u v : ℝ → Euc[p]} (hu : IntegrableOn u (Icc 0 T) volume)
    (hv : IntegrableOn v (Icc 0 T) volume) :
    let θ := controlledTrajectory J₀ 0 T θ₀ u
    let p₁ := leaderAdjoint J₀ 0 T p_T θ
    let y := linearizedTrajectory J₀ 0 T θ v
    (∫ t in 0..T, inner ℝ (θ t) (y t)) + inner ℝ p_T (y T) =
      ∫ t in 0..T, inner ℝ (p₁ t) (v t) := by
  intro θ p₁ y
  have h := adjoint_duality_integral (α := 1) hT hJ₀ hL θ₀ p_T hu hv
  simp only [one_smul] at h
  exact h

/-- Exact nonlinear Gateaux derivative of `followerReducedCost` at `u₂` along any $L^2$ control
perturbation `η`, expressed through `followerAdjoint` and `followerHamiltonian`. -/
theorem hasDerivAt_followerReducedCost {J₀ : Euc[p] → ℝ} {T α β : ℝ} {L : ℝ≥0}
    {Ω₁ Ω₂ : Set ℝ} {θ₀ : Euc[p]} {u₁ u₂ η : ℝ → Euc[p]} (hT : 0 ≤ T)
    (hJ₀ : ContDiff ℝ 2 J₀) (hL : LipschitzWith L (gradient J₀))
    (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂) (hu₁ : IntegrableOn u₁ (Icc 0 T) volume)
    (hu₂ : MemLp u₂ 2 (volume.restrict (Icc 0 T))) (hη : MemLp η 2 (volume.restrict (Icc 0 T))) :
    let θ := controlledTrajectory J₀ 0 T θ₀ (splitControl Ω₁ Ω₂ u₁ u₂)
    let p₂ := followerAdjoint J₀ α 0 T θ
    HasDerivAt (fun ε : ℝ ↦ followerReducedCost J₀ T α β Ω₁ Ω₂ θ₀ u₁ (u₂ + ε • η))
      (∫ t in 0..T, inner ℝ
        (gradient (fun w ↦ followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t (θ t) (p₂ t) w) (u₂ t))
        (η t)) 0 := by
  intro θ p₂
  set μ := volume.restrict (Icc 0 T); set f₀ : ℝ → Euc[p] := Ω₁.indicator u₁
  have hf₀ : IntegrableOn f₀ (Icc 0 T) volume := hu₁.indicator hΩ₁
  have hw₀_m : MemLp (Ω₂.indicator u₂) 2 μ := hu₂.indicator hΩ₂.nullMeasurableSet
  have hw₁_m : MemLp (Ω₂.indicator η) 2 μ := hη.indicator hΩ₂.nullMeasurableSet
  set w₀ : Lp Euc[p] 2 μ := hw₀_m.toLp (Ω₂.indicator u₂)
  set w₁ : Lp Euc[p] 2 μ := hw₁_m.toLp (Ω₂.indicator η)
  set γ : ℝ → Lp Euc[p] 2 μ := fun ε ↦ w₀ + ε • w₁
  have hγ0 : γ 0 = w₀ := by simp [γ]
  have hline : HasDerivAt γ w₁ 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero,
      show (fun h : ℝ ↦ γ (0 + h) - γ 0 - h • w₁) = 0 by ext h; simp [γ]]
    exact isLittleO_zero _ _
  have htraj_d : HasDerivAt (fun ε : ℝ ↦
        continuousMapToLp2 hT (controlledTrajectoryCMap J₀ hT θ₀ f₀ (γ ε)))
      (continuousMapToLp2 hT (linearizedTrajectoryCLM J₀ hT hJ₀ hL
        (continuousOn_controlledTrajectory J₀ 0 T θ₀ (f₀ + γ 0)) w₁)) 0 :=
    ((continuousMapToLp2 hT).hasFDerivAt.comp (γ 0)
      (hasStrictFDerivAt_controlledTrajectoryCMap hT hJ₀ hL θ₀ hf₀
        (γ 0)).hasFDerivAt).comp_hasDerivAt 0 hline
  have hθ_eq : EqOn (controlledTrajectory J₀ 0 T θ₀ (f₀ + w₀)) θ (Icc 0 T) :=
    eqOn_controlledTrajectory_of_ae_eq θ₀ hT hL (hf₀.add (integrableOn_lp_two w₀))
      (hf₀.add (integrableOn_of_memLp_two hw₀_m)) (by
        filter_upwards [hw₀_m.coeFn_toLp] with t ht
        simp only [Pi.add_apply, splitControl_apply, f₀, add_right_inj]; exact ht)
  have hp₂_eq : EqOn (followerAdjoint J₀ α 0 T (controlledTrajectory J₀ 0 T θ₀ (f₀ + w₀)))
      p₂ (Icc 0 T) := by
    rcases isFollowerAdjointOn_followerAdjoint_of_contDiff (α := α) hT hJ₀
      (continuousOn_controlledTrajectory J₀ 0 T θ₀ (f₀ + w₀)) with ⟨hac, hT0, hd⟩
    refine eqOn_followerAdjoint_of_isFollowerAdjointOn hT
      ((continuous_fderiv_gradient_of_contDiff_two hJ₀).comp_continuousOn
        (continuousOn_controlledTrajectory J₀ 0 T θ₀ _))
      (continuousOn_controlledTrajectory J₀ 0 T θ₀ _) ⟨hac, hT0, ?_⟩
    filter_upwards [hd, ae_restrict_mem measurableSet_Icc] with t hdt ht; rwa [hθ_eq ht] at hdt
  have hsum_fn (ε : ℝ) : followerReducedCost J₀ T α β Ω₁ Ω₂ θ₀ u₁ (u₂ + ε • η) =
      (α / 2) * ‖continuousMapToLp2 hT (controlledTrajectoryCMap J₀ hT θ₀ f₀ (γ ε))‖ ^ 2 +
        (β / 2) * ‖γ ε‖ ^ 2 := by
    have hind_ε : Ω₂.indicator (u₂ + ε • η) = Ω₂.indicator u₂ + ε • Ω₂.indicator η := by
      ext t; by_cases ht : t ∈ Ω₂ <;> simp [ht]
    have hae_ε : ((γ ε : Lp Euc[p] 2 μ) : ℝ → Euc[p]) =ᵐ[μ] Ω₂.indicator (u₂ + ε • η) := by
      filter_upwards [Lp.coeFn_add w₀ (ε • w₁), Lp.coeFn_smul ε w₁,
        hw₀_m.coeFn_toLp, hw₁_m.coeFn_toLp] with t hadd hsm h₀ h₁
      rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, h₀, h₁, hind_ε, Pi.add_apply, Pi.smul_apply]
    have htraj_ε : EqOn (controlledTrajectory J₀ 0 T θ₀ (splitControl Ω₁ Ω₂ u₁ (u₂ + ε • η)))
        (controlledTrajectory J₀ 0 T θ₀ (f₀ + ↑(γ ε))) (Icc 0 T) :=
      eqOn_controlledTrajectory_of_ae_eq θ₀ hT hL
        ((hu₁.indicator hΩ₁).add (integrableOn_of_memLp_two ((hu₂.add (hη.const_smul ε)).indicator
          hΩ₂.nullMeasurableSet))) (hf₀.add (integrableOn_lp_two (γ ε))) (by
          filter_upwards [hae_ε] with t ht
          simp only [splitControl_apply, Pi.add_apply, f₀, add_right_inj]; exact ht.symm)
    have hi_s : IntervalIntegrable (fun t ↦ (α / 2) *
        ‖controlledTrajectory J₀ 0 T θ₀ (splitControl Ω₁ Ω₂ u₁ (u₂ + ε • η)) t‖ ^ 2) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
        (((continuousOn_controlledTrajectory J₀ 0 T θ₀ _).norm.pow 2).const_smul
          (α / 2)).integrableOn_Icc
    have hi_c : IntervalIntegrable
        (fun t ↦ (β / 2) * ‖Ω₂.indicator (u₂ + ε • η) t‖ ^ 2) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
        ((((hu₂.add (hη.const_smul ε)).indicator hΩ₂.nullMeasurableSet).integrable_norm_pow
          two_ne_zero).const_mul (β / 2))
    rw [followerReducedCost_apply, intervalIntegral.integral_add hi_s hi_c,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    congr 2
    · rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral_eq_integral_restrict_Icc hT]
      refine integral_congr_ae ?_
      filter_upwards [continuousMapToLp2_coeFn hT (controlledTrajectoryCMap J₀ hT θ₀ f₀ (γ ε)),
        ae_restrict_mem measurableSet_Icc] with t hc ht
      rw [hc, IccExtend_of_mem hT _ ht, controlledTrajectoryCMap_apply,
        real_inner_self_eq_norm_sq, htraj_ε ht]
    · rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral_eq_integral_restrict_Icc hT]
      refine integral_congr_ae ?_
      filter_upwards [hae_ε] with t ht; rw [ht, real_inner_self_eq_norm_sq]
  refine (((hasDerivAt_half_mul_norm_sq_comp α htraj_d).add
    (hasDerivAt_half_mul_norm_sq_comp β hline)).congr_of_eventuallyEq
      (Eventually.of_forall hsum_fn)).congr_deriv ?_
  have hy_eq := eqOn_linearizedTrajectory_of_ae_eq hT
    ((continuous_fderiv_gradient_of_contDiff_two hJ₀).comp_continuousOn
      (continuousOn_controlledTrajectory J₀ 0 T θ₀ (f₀ + w₀)))
    (integrableOn_lp_two w₁) (integrableOn_of_memLp_two hw₁_m) hw₁_m.coeFn_toLp
  have hstate_val : α * inner ℝ
      (continuousMapToLp2 hT (controlledTrajectoryCMap J₀ hT θ₀ f₀ (γ 0)))
      (continuousMapToLp2 hT (linearizedTrajectoryCLM J₀ hT hJ₀ hL
        (continuousOn_controlledTrajectory J₀ 0 T θ₀ (f₀ + γ 0)) w₁)) =
      ∫ t in 0..T, inner ℝ (p₂ t) (Ω₂.indicator η t) := by
    have h1 : α * inner ℝ
        (continuousMapToLp2 hT (controlledTrajectoryCMap J₀ hT θ₀ f₀ (γ 0)))
        (continuousMapToLp2 hT (linearizedTrajectoryCLM J₀ hT hJ₀ hL
          (continuousOn_controlledTrajectory J₀ 0 T θ₀ (f₀ + γ 0)) w₁)) =
        ∫ t in 0..T, inner ℝ (α • controlledTrajectory J₀ 0 T θ₀ (f₀ + w₀) t)
          (linearizedTrajectory J₀ 0 T (controlledTrajectory J₀ 0 T θ₀ (f₀ + w₀))
            (Ω₂.indicator η) t) := by
      rw [L2.inner_def, ← integral_const_mul, intervalIntegral_eq_integral_restrict_Icc hT]
      refine integral_congr_ae ?_
      filter_upwards [continuousMapToLp2_coeFn hT (controlledTrajectoryCMap J₀ hT θ₀ f₀ (γ 0)),
        continuousMapToLp2_coeFn hT (linearizedTrajectoryCLM J₀ hT hJ₀ hL _ w₁),
        ae_restrict_mem measurableSet_Icc] with t h1 h2 ht
      rw [h1, h2, IccExtend_of_mem hT _ ht, IccExtend_of_mem hT _ ht, real_inner_smul_left]
      exact congrArg₂ (fun x z ↦ α * inner ℝ x z) (by simp [hγ0])
        (by simpa [hγ0] using hy_eq ht)
    have hdual := followerAdjoint_duality_integral (α := α) hT hJ₀ hL θ₀
      (hf₀.add (integrableOn_lp_two w₀)) (integrableOn_of_memLp_two hw₁_m)
    rw [h1, hdual]
    exact intervalIntegral.integral_congr fun t ht ↦
      congrArg (fun q ↦ inner ℝ q (Ω₂.indicator η t)) (hp₂_eq (uIcc_of_le hT ▸ ht))
  have hctrl_val : β * inner ℝ (γ 0) w₁ =
      ∫ t in 0..T, inner ℝ (β • Ω₂.indicator u₂ t) (Ω₂.indicator η t) := by
    rw [hγ0, L2.inner_def, ← integral_const_mul, intervalIntegral_eq_integral_restrict_Icc hT]
    refine integral_congr_ae ?_
    filter_upwards [hw₀_m.coeFn_toLp, hw₁_m.coeFn_toLp] with t h₀ h₁
    rw [h₀, h₁, real_inner_smul_left]
  have hi_c : IntervalIntegrable
      (fun t ↦ inner ℝ (β • Ω₂.indicator u₂ t) (Ω₂.indicator η t)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      ((L2.integrable_inner ((hw₀_m.const_smul β).toLp _) w₁).congr (by
        filter_upwards [(hw₀_m.const_smul β).coeFn_toLp, hw₁_m.coeFn_toLp] with t h₀ h₁
        rw [h₀, h₁, Pi.smul_apply]))
  rw [hstate_val, hctrl_val, ← intervalIntegral.integral_add
    (intervalIntegrable_inner_of_continuousOn hT
      (show ContinuousOn p₂ (Icc 0 T) from continuousOn_followerAdjoint J₀ α 0 T θ)
      (integrableOn_of_memLp_two hw₁_m)) hi_c]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [gradient_followerHamiltonian_control]; by_cases ht : t ∈ Ω₂ <;> simp [ht, inner_add_left]

private lemma nonneg_of_hasDerivAt_of_nonneg_Ioc {ϕ : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt ϕ d 0)
    (hle : ∀ ε ∈ Ioc (0 : ℝ) 1, ϕ 0 ≤ ϕ ε) : 0 ≤ d := by
  let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
  have ha_pos (n : ℕ) : 0 < a n := inv_pos.mpr (by positivity)
  have ha_tend : Tendsto a atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
      Eventually.of_forall fun n ↦ (ha_pos n).ne'⟩
  refine ge_of_tendsto' ((hasDerivAt_iff_tendsto_slope.mp hd).comp ha_tend) fun n ↦ ?_
  change 0 ≤ slope ϕ 0 (a n); rw [slope_def_field, sub_zero]
  exact div_nonneg (sub_nonneg.mpr (hle (a n) ⟨ha_pos n,
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩)) (ha_pos n).le

/-- Constrained Pontryagin variational inequality for the follower subproblem, in both integral and
pointwise almost-everywhere form over compact convex `U`. -/
theorem follower_pontryagin_variational_inequality {J₀ : Euc[p] → ℝ} {T α β : ℝ} {L : ℝ≥0}
    {U : Set Euc[p]} {Ω₁ Ω₂ : Set ℝ} {θ₀ : Euc[p]} {u₁ u₂ : ℝ → Euc[p]}
    (hT : 0 ≤ T) (hJ₀ : ContDiff ℝ 2 J₀) (hL : LipschitzWith L (gradient J₀))
    (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂) (hU : IsCompact U) (hU_conv : Convex ℝ U)
    (hu₁ : IntegrableOn u₁ (Icc 0 T) volume) (hu₂ : IsAdmissibleControl T U u₂)
    (hopt : ∀ v, IsAdmissibleControl T U v →
      followerReducedCost J₀ T α β Ω₁ Ω₂ θ₀ u₁ u₂ ≤
        followerReducedCost J₀ T α β Ω₁ Ω₂ θ₀ u₁ v) :
    let θ := controlledTrajectory J₀ 0 T θ₀ (splitControl Ω₁ Ω₂ u₁ u₂)
    let p₂ := followerAdjoint J₀ α 0 T θ
    (∀ v, IsAdmissibleControl T U v →
      0 ≤ ∫ t in 0..T, inner ℝ
        (gradient (fun w ↦ followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t (θ t) (p₂ t) w) (u₂ t))
        (v t - u₂ t)) ∧
    (∀ v₀ ∈ U, ∀ᵐ t ∂volume.restrict (Icc 0 T),
      0 ≤ inner ℝ
        (gradient (fun w ↦ followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t (θ t) (p₂ t) w) (u₂ t))
        (v₀ - u₂ t)) := by
  intro θ p₂; set μ := volume.restrict (Icc 0 T)
  let _ : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  set g : ℝ → Euc[p] := fun t ↦
    gradient (fun w ↦ followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t (θ t) (p₂ t) w) (u₂ t)
  have hu₂_l2 : MemLp u₂ 2 μ := hu₂.memLp_top.mono_exponent le_top
  obtain ⟨Mp, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_followerAdjoint J₀ α 0 T θ)
  have hp₂_l2 : MemLp p₂ 2 μ := MemLp.of_bound
    ((continuousOn_followerAdjoint J₀ α 0 T θ).aestronglyMeasurable measurableSet_Icc) Mp
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; exact hMp t ht)
  have hg_l2 : MemLp g 2 μ := by
    rw [show g = fun t ↦ Ω₂.indicator (fun s ↦ p₂ s + β • u₂ s) t by
      ext t; dsimp only [g]; rw [gradient_followerHamiltonian_control]
      by_cases ht : t ∈ Ω₂ <;> simp [ht]]
    exact (hp₂_l2.add (hu₂_l2.const_smul β)).indicator hΩ₂.nullMeasurableSet
  have hint_vi (v : ℝ → Euc[p]) (hv : IsAdmissibleControl T U v) :
      0 ≤ ∫ t in 0..T, inner ℝ (g t) (v t - u₂ t) := by
    have hv_l2 : MemLp v 2 μ := hv.memLp_top.mono_exponent le_top
    have hd := hasDerivAt_followerReducedCost (α := α) (β := β) (θ₀ := θ₀) (η := v - u₂) hT hJ₀ hL
      hΩ₁ hΩ₂ hu₁ hu₂_l2 (hv_l2.sub hu₂_l2)
    refine nonneg_of_hasDerivAt_of_nonneg_Ioc hd fun ε hε ↦ ?_
    simpa only [zero_smul, add_zero] using hopt (u₂ + ε • (v - u₂))
      (isAdmissibleControl_of_isCompact hU
        (hu₂.aestronglyMeasurable.add ((hv.aestronglyMeasurable.sub
          hu₂.aestronglyMeasurable).const_smul ε)) (by
            filter_upwards [hu₂.ae_mem, hv.ae_mem] with t htu htv
            rw [Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
              show u₂ t + ε • (v t - u₂ t) = (1 - ε) • u₂ t + ε • v t by module]
            exact hU_conv htu htv (sub_nonneg.mpr hε.2) hε.1.le (sub_add_cancel 1 ε)))
  refine ⟨hint_vi, fun v₀ hv₀ ↦ ?_⟩
  set φ : ℝ → ℝ := fun t ↦ inner ℝ (g t) (v₀ - u₂ t)
  have hsub_l2 : MemLp (fun t ↦ v₀ - u₂ t) 2 μ := (memLp_const v₀).sub hu₂_l2
  have hφ_int : Integrable φ μ :=
    (L2.integrable_inner (hg_l2.toLp g) (hsub_l2.toLp _)).congr (by
      filter_upwards [hg_l2.coeFn_toLp, hsub_l2.coeFn_toLp] with t h1 h2; rw [h1, h2])
  set m : ℝ → ℝ := hφ_int.aemeasurable.mk φ
  have hm_ae : φ =ᵐ[μ] m := hφ_int.aemeasurable.ae_eq_mk
  set S : Set ℝ := {t | m t < 0}
  have hS : MeasurableSet S := measurableSet_lt hφ_int.aemeasurable.measurable_mk measurable_const
  set v : ℝ → Euc[p] := fun t ↦ S.indicator (fun _ ↦ v₀) t + Sᶜ.indicator u₂ t
  have hv_adm : IsAdmissibleControl T U v := isAdmissibleControl_of_isCompact hU
    ((aestronglyMeasurable_const.indicator hS).add (hu₂.aestronglyMeasurable.indicator hS.compl))
    (by filter_upwards [hu₂.ae_mem] with t htu; by_cases htS : t ∈ S <;> simp [v, htS, hv₀, htu])
  have hvi_S := hint_vi v hv_adm
  have hind_ae : S.indicator φ =ᵐ[μ] S.indicator m :=
    hm_ae.mono fun t ht ↦ by by_cases htS : t ∈ S <;> simp [htS, ht]
  rw [show (fun t ↦ inner ℝ (g t) (v t - u₂ t)) = S.indicator φ by
      ext t; by_cases htS : t ∈ S <;> simp [v, φ, htS],
    intervalIntegral_eq_integral_restrict_Icc hT, integral_congr_ae hind_ae] at hvi_S
  have hneg_nn (t : ℝ) : 0 ≤ -S.indicator m t := by
    by_cases htS : t ∈ S
    · simp only [indicator_of_mem htS, Left.nonneg_neg_iff]; exact (show m t < 0 from htS).le
    · simp [htS]
  have hzero_ae : (fun t ↦ -S.indicator m t) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hneg_nn)
      (((hφ_int.congr hm_ae).indicator hS).neg)).mp
      (le_antisymm (by rw [integral_neg]; linarith) (integral_nonneg hneg_nn))
  filter_upwards [hm_ae, hzero_ae] with t htm htz
  by_contra hlt; push Not at hlt
  have htS : t ∈ S := by change m t < 0; linarith
  simp only [Pi.zero_apply, indicator_of_mem htS, neg_eq_zero] at htz; linarith

/-- Interior Euler–Lagrange optimality theorem for the follower subproblem: if an optimal
admissible control `u₂` stays uniformly in the interior of `U` almost everywhere on `[0, T]`, then
the state-adjoint-stationarity system holds with almost-everywhere vanishing control gradient of
`followerHamiltonian`. -/
theorem follower_interior_euler_lagrange {J₀ : Euc[p] → ℝ} {T α β : ℝ} {L : ℝ≥0}
    {U : Set Euc[p]} {Ω₁ Ω₂ : Set ℝ} {θ₀ : Euc[p]} {u₁ u₂ : ℝ → Euc[p]}
    (hT : 0 ≤ T) (hJ₀ : ContDiff ℝ 2 J₀) (hL : LipschitzWith L (gradient J₀))
    (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂) (hU : IsCompact U) (hU_conv : Convex ℝ U)
    (hu₁ : IntegrableOn u₁ (Icc 0 T) volume) (hu₂ : IsAdmissibleControl T U u₂)
    (hint : ∃ r > 0, ∀ᵐ t ∂volume.restrict (Icc 0 T), Metric.ball (u₂ t) r ⊆ U)
    (hopt : ∀ v, IsAdmissibleControl T U v →
      followerReducedCost J₀ T α β Ω₁ Ω₂ θ₀ u₁ u₂ ≤
        followerReducedCost J₀ T α β Ω₁ Ω₂ θ₀ u₁ v) :
    let θ := controlledTrajectory J₀ 0 T θ₀ (splitControl Ω₁ Ω₂ u₁ u₂)
    let p₂ := followerAdjoint J₀ α 0 T θ
    IsControlledTrajectoryOn J₀ 0 T θ₀ (splitControl Ω₁ Ω₂ u₁ u₂) θ ∧
      IsFollowerAdjointOn J₀ α 0 T θ p₂ ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        gradient (fun w ↦ followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t (θ t) (p₂ t) w) (u₂ t) = 0 := by
  intro θ p₂; set μ := volume.restrict (Icc 0 T)
  let _ : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  refine ⟨isControlledTrajectoryOn_controlledTrajectory θ₀ hT hL
    ((hu₁.indicator hΩ₁).add (hu₂.integrableOn.indicator hΩ₂)),
    isFollowerAdjointOn_followerAdjoint_of_contDiff hT hJ₀
      (continuousOn_controlledTrajectory J₀ 0 T θ₀ _), ?_⟩
  obtain ⟨r, hr_pos, hr_ball⟩ := hint
  have hvi := (follower_pontryagin_variational_inequality hT hJ₀ hL hΩ₁ hΩ₂ hU hU_conv hu₁ hu₂
    hopt).1
  set g : ℝ → Euc[p] := fun t ↦
    gradient (fun w ↦ followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t (θ t) (p₂ t) w) (u₂ t)
  have hg_int : Integrable g μ := by
    rw [show g = fun t ↦ Ω₂.indicator (fun s ↦ p₂ s + β • u₂ s) t by
      ext t; dsimp only [g]; rw [gradient_followerHamiltonian_control]
      by_cases ht : t ∈ Ω₂ <;> simp [ht]]
    exact (((continuousOn_followerAdjoint J₀ α 0 T θ).integrableOn_Icc).add
      (hu₂.integrableOn.smul β)).indicator hΩ₂
  have hinv_meas : AEStronglyMeasurable (fun t ↦ (‖g t‖ + 1)⁻¹) μ :=
    ((hg_int.aestronglyMeasurable.norm.aemeasurable.add_const 1).inv).aestronglyMeasurable
  set v : ℝ → Euc[p] := fun t ↦ u₂ t - ((r / 2) * (‖g t‖ + 1)⁻¹) • g t
  have hv_adm : IsAdmissibleControl T U v := by
    refine isAdmissibleControl_of_isCompact hU (hu₂.aestronglyMeasurable.sub
      ((hinv_meas.const_mul (r / 2)).smul hg_int.aestronglyMeasurable)) ?_
    filter_upwards [hr_ball] with t ht_sub; refine ht_sub ?_; rw [Metric.mem_ball, dist_eq_norm]
    change ‖(u₂ t - ((r / 2) * (‖g t‖ + 1)⁻¹) • g t) - u₂ t‖ < r
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc ((r / 2) * (‖g t‖ + 1)⁻¹) * ‖g t‖ = (r / 2) * (‖g t‖ / (‖g t‖ + 1)) := by ring
      _ < (r / 2) * 1 := mul_lt_mul_of_pos_left
          ((div_lt_one (by positivity)).mpr (by linarith [norm_nonneg (g t)])) (by positivity)
      _ < r := by linarith
  have hvi_v := hvi v hv_adm
  rw [show (fun t ↦ inner ℝ (g t) (v t - u₂ t)) =
      fun t ↦ -((r / 2) * (‖g t‖ ^ 2 * (‖g t‖ + 1)⁻¹)) by
      ext t; dsimp only [v]
      rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      ring, intervalIntegral_eq_integral_restrict_Icc hT, integral_neg, integral_const_mul] at hvi_v
  have hpsi_int : Integrable (fun t ↦ ‖g t‖ ^ 2 * (‖g t‖ + 1)⁻¹) μ :=
    hg_int.norm.mono' ((hg_int.aestronglyMeasurable.norm.pow 2).mul hinv_meas)
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg (g t)])
  have hzero_ae : (fun t ↦ ‖g t‖ ^ 2 * (‖g t‖ + 1)⁻¹) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ by positivity) hpsi_int).mp
      (le_antisymm (nonpos_of_mul_nonpos_right (by linarith) (by positivity : 0 < r / 2))
        (integral_nonneg fun _ ↦ by positivity))
  filter_upwards [hzero_ae] with t ht
  rcases mul_eq_zero.mp ht with hsq0 | hden0
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · linarith [inv_eq_zero.mp hden0, norm_nonneg (g t)]

/-- Boundary-control counterexample to unconstrained follower Hamiltonian stationarity: on `p = 1`,
`T = 1`, `α = 1`, `β = 1`, and `U = Metric.closedBall (EuclideanSpace.single 0 (1 / 2)) (1 / 2)`,
all standing assumptions hold and `u₂ = 0` globally minimizes `followerReducedCost` over all
admissible `U`-valued controls, yet the control partial gradient of `followerHamiltonian` is
nonzero at every `t ∈ [0, 1)`. -/
theorem errata_follower_extremum_boundary_counterexample :
    let U : Set Euc[1] := Metric.closedBall (EuclideanSpace.single 0 (1 / 2 : ℝ)) (1 / 2)
    let J₀ : Euc[1] → ℝ := empiricalLoss (fun _ _ ↦ (0 : ℝ)) sqErrorLoss
      (fun _ : Fin 1 ↦ ((0 : ℝ), (0 : ℝ)))
    let θ₀ : Euc[1] := EuclideanSpace.single 0 1
    let u₂ : ℝ → Euc[1] := 0
    let θ : ℝ → Euc[1] := controlledTrajectory J₀ 0 1 θ₀ (splitControl ∅ (Icc 0 1) 0 u₂)
    let p₂ : ℝ → Euc[1] := followerAdjoint J₀ 1 0 1 θ
    IsCompact U ∧ U.Nonempty ∧ (0 : ℝ) < 1 ∧ (∀ x : Euc[1], Convex ℝ (velocitySet J₀ U x)) ∧
      (∀ (x₀ : Euc[1]) (u : ℝ → Euc[1]), IsAdmissibleControl 1 U u →
        ∃ x, IsControlledTrajectoryOn J₀ 0 1 x₀ u x ∧
          ∀ x', IsControlledTrajectoryOn J₀ 0 1 x₀ u x' → EqOn x' x (Icc 0 1)) ∧
      IsAdmissibleControl 1 U u₂ ∧
      (∀ v, IsAdmissibleControl 1 U v →
        followerReducedCost J₀ 1 1 1 ∅ (Icc 0 1) θ₀ 0 u₂ ≤
          followerReducedCost J₀ 1 1 1 ∅ (Icc 0 1) θ₀ 0 v) ∧
      (∀ t ∈ Ico (0 : ℝ) 1,
        gradient (fun w ↦ followerHamiltonian J₀ 1 1 ∅ (Icc 0 1) 0 t (θ t) (p₂ t) w)
          (u₂ t) ≠ 0) := by
  intro U J₀ θ₀ u₂ θ p₂
  have hJ₀_zero : J₀ = fun _ ↦ 0 := by ext x; simp [J₀, empiricalLoss_apply, sqErrorLoss_apply]
  have hgrad_zero : gradient J₀ = 0 := by rw [hJ₀_zero]; ext x; simp
  have hL0 : LipschitzWith 0 (gradient J₀) := hgrad_zero ▸ LipschitzWith.const 0
  have hnorm_s (c : ℝ) : ‖EuclideanSpace.single (0 : Fin 1) c‖ = |c| := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_single_left]; simp [← sq, Real.sqrt_sq_eq_abs]
  have hnorm_θ₀ : ‖θ₀‖ = 1 := by rw [hnorm_s]; norm_num
  have h0_mem : (0 : Euc[1]) ∈ U := by rw [Metric.mem_closedBall, dist_zero_left, hnorm_s]; norm_num
  have hU_nn (w : Euc[1]) (hw : w ∈ U) : 0 ≤ inner ℝ θ₀ w := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have h1 := abs_real_inner_le_norm θ₀ (w - EuclideanSpace.single 0 (1 / 2 : ℝ))
    have h2 : inner ℝ θ₀ (EuclideanSpace.single 0 (1 / 2 : ℝ)) = 1 / 2 := by
      dsimp only [θ₀]; rw [EuclideanSpace.inner_single_left]; simp
    rw [inner_sub_right, h2, hnorm_θ₀, one_mul] at h1; linarith [(abs_le.mp (h1.trans hw)).1]
  have hsp0 : splitControl ∅ (Icc 0 1) 0 u₂ = 0 := by ext t; simp [u₂, splitControl_apply]
  have hθ_const : EqOn (fun _ ↦ θ₀) θ (Icc 0 1) :=
    eqOn_controlledTrajectory_of_isControlledTrajectoryOn zero_le_one hL0
      (by rw [hsp0]; exact integrableOn_zero)
      ⟨(LipschitzWith.const θ₀).lipschitzOnWith.absolutelyContinuousOnInterval, rfl,
        Eventually.of_forall fun t ↦ by rw [hgrad_zero, hsp0]; simpa using hasDerivAt_const t θ₀⟩
  have hp₂_exp : EqOn (fun t ↦ (1 - t) • θ₀) p₂ (Icc 0 1) := by
    have hH0 : fderiv ℝ (gradient J₀) = 0 := by rw [hgrad_zero]; ext x v; simp
    have hlip_p : LipschitzWith 1 (fun t : ℝ ↦ (1 - t) • θ₀) :=
      LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
        rw [dist_eq_norm, ← sub_smul, norm_smul, hnorm_θ₀, mul_one, NNReal.coe_one, one_mul,
          Real.dist_eq, Real.norm_eq_abs, show (1 - t₁) - (1 - t₂) = -(t₁ - t₂) by ring, abs_neg]
    refine eqOn_followerAdjoint_of_isFollowerAdjointOn zero_le_one
      (by rw [hH0]; exact continuousOn_const) (continuousOn_controlledTrajectory _ _ _ _ _)
      ⟨hlip_p.lipschitzOnWith.absolutelyContinuousOnInterval, by simp, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [hH0, Pi.zero_apply, map_zero, zero_apply, zero_sub, one_smul, ← hθ_const ht]
    simpa [one_smul] using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const θ₀
  refine ⟨isCompact_closedBall _ _, ⟨0, h0_mem⟩, zero_lt_one,
    fun x ↦ (convex_velocitySet_iff J₀ U x).mpr (convex_closedBall _ _),
    fun x₀ u hu ↦ ⟨controlledTrajectory J₀ 0 1 x₀ u,
      isControlledTrajectoryOn_controlledTrajectory x₀ zero_le_one hL0 hu.integrableOn,
      fun _ hx' ↦ eqOn_controlledTrajectory_of_isControlledTrajectoryOn zero_le_one hL0
        hu.integrableOn hx'⟩,
    isAdmissibleControl_const 1 h0_mem, fun v hv ↦ ?_, fun t ht ↦ ?_⟩
  · set θ_v := controlledTrajectory J₀ 0 1 θ₀ (splitControl ∅ (Icc 0 1) 0 v)
    have hv_int : IntegrableOn (splitControl ∅ (Icc 0 1) 0 v) (Icc 0 1) volume :=
      (integrableOn_zero.indicator MeasurableSet.empty).add
        (hv.integrableOn.indicator measurableSet_Icc)
    have hcost0 : followerReducedCost J₀ 1 1 1 ∅ (Icc 0 1) θ₀ 0 u₂ = 1 / 2 := by
      rw [followerReducedCost_apply]
      have hcongr : EqOn (fun t ↦ (1 / 2 : ℝ) * ‖θ t‖ ^ 2 +
          (1 / 2 : ℝ) * ‖(Icc (0 : ℝ) 1).indicator u₂ t‖ ^ 2) (fun _ ↦ (1 / 2 : ℝ))
          (uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]; intro t ht; dsimp only
        rw [← hθ_const ht, hnorm_θ₀]; simp [u₂]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]; norm_num
    rw [hcost0, followerReducedCost_apply]
    have hi_v : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * ‖θ_v t‖ ^ 2 +
        (1 / 2 : ℝ) * ‖(Icc (0 : ℝ) 1).indicator v t‖ ^ 2) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
        ((((continuousOn_controlledTrajectory J₀ 0 1 θ₀ _).norm.pow 2).const_smul
          (1 / 2 : ℝ)).integrableOn_Icc.add
          ((((hv.memLp_top.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)).indicator
            measurableSet_Icc.nullMeasurableSet).integrable_norm_pow two_ne_zero).const_mul _))
    have h1_le : ∀ t ∈ Icc (0 : ℝ) 1, (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * ‖θ_v t‖ ^ 2 +
        (1 / 2 : ℝ) * ‖(Icc (0 : ℝ) 1).indicator v t‖ ^ 2 := by
      intro t ht
      have h_eq : θ_v t = θ₀ + ∫ s in 0..t,
          (-gradient J₀ (θ_v s) + splitControl ∅ (Icc 0 1) 0 v s) :=
        controlledTrajectory_eq_add_intervalIntegral θ₀ zero_le_one hL0 hv_int t ht
      have hint_sp : IntervalIntegrable
          (fun s ↦ -gradient J₀ (θ_v s) + splitControl ∅ (Icc 0 1) 0 v s) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          ((hv_int.congr_fun (fun s _ ↦ by simp [hgrad_zero]) measurableSet_Icc).mono_set
            (Icc_subset_Icc_right ht.2))
      have hinner : inner ℝ θ₀ (θ_v t) = 1 + ∫ s in 0..t,
          inner ℝ θ₀ ((Icc (0 : ℝ) 1).indicator v s) := by
        have hclm := (innerSL ℝ θ₀).intervalIntegral_comp_comm hint_sp
        rw [h_eq, inner_add_right,
          show inner ℝ θ₀ θ₀ = 1 by dsimp only [θ₀]; rw [EuclideanSpace.inner_single_left]; simp]
        congr 1; rw [← innerSL_apply_apply ℝ, ← hclm]
        exact intervalIntegral.integral_congr fun s _ ↦ by simp [hgrad_zero, splitControl_apply]
      have hint_nn : 0 ≤ ∫ s in 0..t, inner ℝ θ₀ ((Icc (0 : ℝ) 1).indicator v s) := by
        have hae_sub : ∀ᵐ s ∂volume.restrict (Icc 0 t),
            0 ≤ inner ℝ θ₀ ((Icc (0 : ℝ) 1).indicator v s) := by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset
            (Icc_subset_Icc_right ht.2) hv.ae_mem,
            ae_restrict_mem measurableSet_Icc] with s hsv hst
          have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hst.1, hst.2.trans ht.2⟩
          rw [indicator_of_mem hs01]; exact hU_nn (v s) hsv
        have hi_in : IntervalIntegrable
            (fun s ↦ inner ℝ θ₀ ((Icc (0 : ℝ) 1).indicator v s)) volume 0 t :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
            (IntegrableOn.mono_set
              ((innerSL ℝ θ₀).integrable_comp (hv.integrableOn.indicator measurableSet_Icc))
              (Icc_subset_Icc_right ht.2))
        simpa using intervalIntegral.integral_mono_ae_restrict ht.1 intervalIntegrable_const
          hi_in hae_sub
      have hnorm_ge1 : 1 ≤ ‖θ_v t‖ := by
        have hcs := real_inner_le_norm θ₀ (θ_v t); rw [hnorm_θ₀, one_mul] at hcs; linarith
      nlinarith [sq_nonneg ‖(Icc (0 : ℝ) 1).indicator v t‖, norm_nonneg (θ_v t)]
    simpa [intervalIntegral.integral_const] using
      intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hi_v h1_le
  · have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    rw [gradient_followerHamiltonian_control, indicator_of_mem ht_Icc, ← hp₂_exp ht_Icc]
    simp only [u₂, Pi.zero_apply, smul_zero, add_zero]
    exact smul_ne_zero (by linarith [ht.2]) fun h0 ↦ by
      have := congrArg (fun x : Euc[1] ↦ x 0) h0; simp [θ₀] at this

end FollowerOptimality

end Papers.arxiv_2411_15889
