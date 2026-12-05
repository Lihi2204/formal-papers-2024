module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauren Conger, Antoine P. Leeman, Franca
   Hoffmann, "Convex Constrained Controller Synthesis for Evolution Equations",
   arXiv:2410.02658, https://arxiv.org/abs/2410.02658. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2410_02658.Dynamics

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Abel

/-!
# State-Feedback System Level Parameterization for Evolution Equations

This module formalizes the state-feedback System Level Parameterization (SLP-SF) on real Hilbert
spaces under standard Lean axioms for Lauren Conger, Antoine P. Leeman, and Franca Hoffmann,
*Convex Constrained Controller Synthesis for Evolution Equations* (`arXiv:2410.02658`).

Given discrete-time evolution operators $A : \mathscr{D}(A) \subseteq \mathcal{X} \to \mathcal{X}$
and $B : \mathscr{D}(B) \subseteq \mathcal{X} \to \mathcal{U}$ lifted to full-horizon superdiagonal
shift operators $\mathcal{A}, \mathcal{B}$ on $\mathscr{X} = \mathcal{X}^{\otimes (T + 1)}$ and
$\mathscr{U} = \mathcal{U}^{\otimes (T + 1)}$, we formalize the closed-loop trajectory equations,
the weak and operator-level forms of the SLP-SF affine constraint, the constructive
return-difference operator $\mathcal{I} - \mathcal{A} - \mathcal{K}_x \mathcal{B}$ on the joint
test domain $\bar{\mathcal{D}} = \mathscr{D}(\mathcal{A}) \cap \mathscr{D}(\mathcal{B})$, forward
closed-loop map parameterization from causal state-feedback controllers, and converse controller
synthesis $\mathcal{K}_x = \theta_x^{-1} \theta_u$ from causal closed-loop maps.

## Main declarations

* `Papers.arxiv_2410_02658.CLMStateTrajectory`,
  `Papers.arxiv_2410_02658.CLMInputTrajectory`,
  `Papers.arxiv_2410_02658.CLMStateFeedbackTraj`: weak closed-loop state and input trajectory
  equations $\langle x, f \rangle_{\mathscr{X}} = \langle w_x, \theta_x f \rangle_{\mathscr{X}}$
  and $\langle u, h \rangle_{\mathscr{U}} = \langle w_x, \theta_u h \rangle_{\mathscr{X}}$, together
  with existence and uniqueness via Hilbert-space adjoints
  (`existsUnique_clmStateFeedbackTraj_of_dense`, `existsUnique_clmStateFeedbackTraj_toPMap`).
* `Papers.arxiv_2410_02658.SatisfiesSLPSF`,
  `Papers.arxiv_2410_02658.satisfiesSLPSF_iff_apply_eq`: weak inner-product formulation of the
  state-feedback System Level Parameterization constraint and its equivalence with the pointwise
  operator identity $\theta_x \hat{f} = \theta_x \mathcal{A} \hat{f} +
  \theta_u \mathcal{B} \hat{f} + \hat{f}$ on $\bar{\mathcal{D}}$.
* `Papers.arxiv_2410_02658.sfReturnDiff`,
  `Papers.arxiv_2410_02658.sfClosedLoopState`,
  `Papers.arxiv_2410_02658.sfClosedLoopInput`: the closed-loop return-difference operator
  $\mathcal{I} - \mathcal{A} - \mathcal{K}_x \mathcal{B}$ restricted to $\bar{\mathcal{D}}$ and
  the constructively inverted closed-loop maps $\theta_x = (\mathcal{I} - \mathcal{A} -
  \mathcal{K}_x \mathcal{B})^{-1}$ and $\theta_u = \theta_x \mathcal{K}_x$.
* `Papers.arxiv_2410_02658.slp_state_feedback_of_controller`,
  `Papers.arxiv_2410_02658.exists_slp_state_feedback_of_controller`: forward SLP-SF
  parameterization proving causality, domain/range inclusions, SLP-SF satisfaction, controller
  recovery $\theta_x^{-1} \theta_u = \mathcal{K}_x$, and closed-loop trajectory representation.
* `Papers.arxiv_2410_02658.sfSynthesizedController`,
  `Papers.arxiv_2410_02658.slp_diag_eq_self_of_mem_jointDomain`,
  `Papers.arxiv_2410_02658.closed_loop_of_slp_state_feedback_of_ker_eq_bot`,
  `Papers.arxiv_2410_02658.closed_loop_of_slp_state_feedback`,
  `Papers.arxiv_2410_02658.closed_loop_of_slp_state_feedback_of_dense`,
  `Papers.arxiv_2410_02658.closedLoopDynamics_iff_clmStateFeedbackTraj`: automatic identity
  diagonal blocks and injectivity of causal $\theta_x$, synthesized controller
  $\mathcal{K}_x = \theta_x^{-1} \theta_u$, converse closed-loop dynamics and feedback satisfaction,
  and two-way equivalence between closed-loop weak dynamics and CLM trajectories.
* `Papers.arxiv_2410_02658.not_exists_slp_of_literal_range_le_controller_domain`,
  `Papers.arxiv_2410_02658.exists_infiniteDim_slp_state_feedback_witness`: counterexample on
  `EuclideanSpace ℝ (Fin 2)` at horizon `T = 2` when $\mathscr{R}(\mathcal{A}) \subseteq
  \bar{\mathcal{D}}$ is omitted, and infinite-dimensional non-vacuity witness on
  $\ell^2(\mathbb{N}) = \mathrm{lp}(\mathbb{N}, 2)$.

## Source correspondence

* Section 3.1 (`State Feedback`, `arxiv.tex` lines 204–225, equations `(6)`–`(7)`):
  `CLMStateTrajectory`, `CLMInputTrajectory`, `CLMStateFeedbackTraj`,
  `sfClosedLoop_controller_inner_eq`.
* Section 3.1 (`Theorem 1 (I)`, `arxiv.tex` lines 226–238, equation `(8)`) and Appendix A
  (`Proof of Theorem 1 (I)`, lines 497–511): `SatisfiesSLPSF`, `satisfiesSLPSF_iff_apply_eq`,
  `sfReturnDiff`, `sfClosedLoopState`, `sfClosedLoopInput`, `slp_state_feedback_of_controller`,
  `exists_slp_state_feedback_of_controller`.
* Section 3.1 (`Theorem 1 (II)`, `arxiv.tex` lines 239–243) and Appendix A
  (`Proof of Theorem 1 (II)`, lines 512–539): `slp_diag_eq_self_of_mem_jointDomain`,
  `hasIdentityDiag_of_slp_of_domain_eq`, `hasIdentityDiag_of_slp_of_dense_of_continuous`,
  `sfSynthesizedController`, `closed_loop_of_slp_state_feedback_of_ker_eq_bot`,
  `closed_loop_of_slp_state_feedback`, `closed_loop_of_slp_state_feedback_of_dense`,
  `closedLoopDynamics_iff_clmStateFeedbackTraj`.

## Formalization Notes

* In Section 3.1, Theorem 1 (I) (`arxiv.tex` line 229) and Appendix A, Proof of Theorem 1 (I)
  (`arxiv.tex` line 507) of `arXiv:2410.02658`, the hypothesis is written as
  $\mathscr{R}(\mathcal{A}), \mathscr{R}(\mathcal{B}) \subseteq \mathscr{D}(\mathcal{K}_x)$ and
  used at line 507 via $\mathscr{R}(\mathcal{A}) \subseteq \mathscr{D}(\mathcal{K}_x) \subseteq
  \bar{\mathcal{D}}$. Because $\mathscr{R}(\mathcal{A}) \subseteq \mathscr{X}$ whereas
  $\mathscr{D}(\mathcal{K}_x) \subseteq \mathscr{U}$, writing $\mathscr{R}(\mathcal{A}) \subseteq
  \mathscr{D}(\mathcal{K}_x)$ mixes $\mathscr{X}$ and $\mathscr{U}$ when $\mathcal{X} \neq
  \mathcal{U}$; moreover, even when $\mathcal{X} = \mathcal{U}$, $\mathscr{D}(\mathcal{K}_x)$ need
  not be contained in $\bar{\mathcal{D}}$ (for example when $\mathcal{K}_x = 0$ is everywhere
  defined on $\mathscr{U}$ while $\bar{\mathcal{D}} \subsetneq \mathscr{X}$). Replacing
  $\mathscr{R}(\mathcal{A}) \subseteq \mathscr{D}(\mathcal{K}_x)$ by the intended domain invariance
  condition $\mathscr{R}(\mathcal{A}) \subseteq \bar{\mathcal{D}}$ (matching Theorem 2, line 271)
  yields `slp_state_feedback_of_controller`. When $\mathscr{R}(\mathcal{A}) \subseteq
  \bar{\mathcal{D}}$ is omitted and $\mathscr{R}(\mathcal{A}) \subseteq \mathscr{D}(\mathcal{K}_x)$
  is read literally on $\mathcal{X} = \mathcal{U} = \mathbb{R}^2$ at $T = 2$,
  `not_exists_slp_of_literal_range_le_controller_domain` exhibits a weak closed-loop trajectory for
  which no closed-loop maps $(\theta_x, \theta_u)$ satisfy Theorem 1 (I).
-/

@[expose] public section

namespace Papers.arxiv_2410_02658

noncomputable section

open Finset WithLp
open scoped InnerProductSpace ENNReal

/-! ### Closed-loop map (CLM) trajectory equations and adjoint representation -/

section CLMTrajectories

variable {T : ℕ} {X U : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Weak closed-loop state trajectory equation: for all $f \in \mathscr{D}(\theta_x)$,
$\langle x, f \rangle_{\mathscr{X}} = \langle w_x, \theta_x f \rangle_{\mathscr{X}}$. -/
def CLMStateTrajectory (wx x : HorizonSpace T X)
    (θx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X) : Prop :=
  ∀ f : θx.domain, ⟪x, (f : HorizonSpace T X)⟫_ℝ = ⟪wx, θx f⟫_ℝ

/-- Definitional unfolding of `CLMStateTrajectory`. -/
theorem clmStateTrajectory_def (wx x : HorizonSpace T X)
    (θx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X) :
    CLMStateTrajectory wx x θx ↔
      ∀ f : θx.domain, ⟪x, (f : HorizonSpace T X)⟫_ℝ = ⟪wx, θx f⟫_ℝ := Iff.rfl

/-- Weak closed-loop input trajectory equation: for all $h \in \mathscr{D}(\theta_u)$,
$\langle u, h \rangle_{\mathscr{U}} = \langle w_x, \theta_u h \rangle_{\mathscr{X}}$. -/
def CLMInputTrajectory (wx : HorizonSpace T X) (u : HorizonSpace T U)
    (θu : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X) : Prop :=
  ∀ h : θu.domain, ⟪u, (h : HorizonSpace T U)⟫_ℝ = ⟪wx, θu h⟫_ℝ

/-- Definitional unfolding of `CLMInputTrajectory`. -/
theorem clmInputTrajectory_def (wx : HorizonSpace T X) (u : HorizonSpace T U)
    (θu : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X) :
    CLMInputTrajectory wx u θu ↔
      ∀ h : θu.domain, ⟪u, (h : HorizonSpace T U)⟫_ℝ = ⟪wx, θu h⟫_ℝ := Iff.rfl

/-- Combined closed-loop state and input trajectory equations parameterized by $(\theta_x,
\theta_u)$ for a disturbance realization $w_x \in \mathscr{X}$. -/
def CLMStateFeedbackTraj (wx x : HorizonSpace T X) (u : HorizonSpace T U)
    (θx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X)
    (θu : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X) : Prop :=
  CLMStateTrajectory wx x θx ∧ CLMInputTrajectory wx u θu

/-- Definitional unfolding of `CLMStateFeedbackTraj`. -/
theorem clmStateFeedbackTraj_def (wx x : HorizonSpace T X) (u : HorizonSpace T U)
    (θx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X)
    (θu : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X) :
    CLMStateFeedbackTraj wx x u θx θu ↔
      CLMStateTrajectory wx x θx ∧ CLMInputTrajectory wx u θu := Iff.rfl

/-- Any weak closed-loop state trajectory witnesses `wx ∈ θx.adjoint.domain`. -/
theorem CLMStateTrajectory.mem_adjoint_domain [CompleteSpace X]
    {wx x : HorizonSpace T X} {θx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X}
    (hx : CLMStateTrajectory wx x θx) : wx ∈ θx.adjoint.domain :=
  LinearPMap.mem_adjoint_domain_of_exists wx ⟨x, hx⟩

/-- Any weak closed-loop input trajectory witnesses `wx ∈ θu.adjoint.domain`. -/
theorem CLMInputTrajectory.mem_adjoint_domain [CompleteSpace U]
    {wx : HorizonSpace T X} {u : HorizonSpace T U} {θu : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X}
    (hu : CLMInputTrajectory wx u θu) : wx ∈ θu.adjoint.domain :=
  LinearPMap.mem_adjoint_domain_of_exists wx ⟨u, hu⟩

/-- When `θx` is densely defined and `wx ∈ θx.adjoint.domain`, `θx.adjoint ⟨wx, hwx⟩` satisfies
`CLMStateTrajectory wx _ θx`. -/
theorem clmStateTrajectory_adjoint [CompleteSpace X] {θx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X}
    (hDense : Dense (θx.domain : Set (HorizonSpace T X)))
    {wx : HorizonSpace T X} (hwx : wx ∈ θx.adjoint.domain) :
    CLMStateTrajectory wx (θx.adjoint ⟨wx, hwx⟩) θx := fun f ↦
  LinearPMap.adjoint_isFormalAdjoint hDense ⟨wx, hwx⟩ f

/-- When `θu` is densely defined and `wx ∈ θu.adjoint.domain`, `θu.adjoint ⟨wx, hwx⟩` satisfies
`CLMInputTrajectory wx _ θu`. -/
theorem clmInputTrajectory_adjoint [CompleteSpace U] {θu : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X}
    (hDense : Dense (θu.domain : Set (HorizonSpace T U)))
    {wx : HorizonSpace T X} (hwx : wx ∈ θu.adjoint.domain) :
    CLMInputTrajectory wx (θu.adjoint ⟨wx, hwx⟩) θu := fun h ↦
  LinearPMap.adjoint_isFormalAdjoint hDense ⟨wx, hwx⟩ h

/-- Uniqueness of the closed-loop state trajectory when `θx` is densely defined. -/
theorem CLMStateTrajectory.eq_of_dense {θx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X}
    (hDense : Dense (θx.domain : Set (HorizonSpace T X))) {wx x₁ x₂ : HorizonSpace T X}
    (hx₁ : CLMStateTrajectory wx x₁ θx) (hx₂ : CLMStateTrajectory wx x₂ θx) : x₁ = x₂ :=
  hDense.eq_of_inner_left ℝ fun f hf ↦ (hx₁ ⟨f, hf⟩).trans (hx₂ ⟨f, hf⟩).symm

/-- Uniqueness of the closed-loop input trajectory when `θu` is densely defined. -/
theorem CLMInputTrajectory.eq_of_dense {θu : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X}
    (hDense : Dense (θu.domain : Set (HorizonSpace T U)))
    {wx : HorizonSpace T X} {u₁ u₂ : HorizonSpace T U}
    (hu₁ : CLMInputTrajectory wx u₁ θu) (hu₂ : CLMInputTrajectory wx u₂ θu) : u₁ = u₂ :=
  hDense.eq_of_inner_left ℝ fun h hh ↦ (hu₁ ⟨h, hh⟩).trans (hu₂ ⟨h, hh⟩).symm

/-- Explicit adjoint formula for any solution of `CLMStateTrajectory` when `θx` is densely defined.
-/
theorem CLMStateTrajectory.eq_adjoint [CompleteSpace X]
    {θx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X}
    (hDense : Dense (θx.domain : Set (HorizonSpace T X)))
    {wx x : HorizonSpace T X} (hx : CLMStateTrajectory wx x θx)
    (hwx : wx ∈ θx.adjoint.domain := hx.mem_adjoint_domain) : x = θx.adjoint ⟨wx, hwx⟩ :=
  (LinearPMap.adjoint_apply_eq hDense ⟨wx, hwx⟩ hx).symm

/-- Explicit adjoint formula for any solution of `CLMInputTrajectory` when `θu` is densely defined.
-/
theorem CLMInputTrajectory.eq_adjoint [CompleteSpace U]
    {θu : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X}
    (hDense : Dense (θu.domain : Set (HorizonSpace T U)))
    {wx : HorizonSpace T X} {u : HorizonSpace T U} (hu : CLMInputTrajectory wx u θu)
    (hwx : wx ∈ θu.adjoint.domain := hu.mem_adjoint_domain) : u = θu.adjoint ⟨wx, hwx⟩ :=
  (LinearPMap.adjoint_apply_eq hDense ⟨wx, hwx⟩ hu).symm

/-- Existence and uniqueness of `(x, u)` satisfying `CLMStateFeedbackTraj wx x u θx θu` when `θx`
and `θu` are densely defined and `wx` belongs to both adjoint domains. -/
theorem existsUnique_clmStateFeedbackTraj_of_dense [CompleteSpace X] [CompleteSpace U]
    {θx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X} {θu : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X}
    (hDx : Dense (θx.domain : Set (HorizonSpace T X)))
    (hDu : Dense (θu.domain : Set (HorizonSpace T U))) {wx : HorizonSpace T X}
    (hwx_x : wx ∈ θx.adjoint.domain) (hwx_u : wx ∈ θu.adjoint.domain) :
    ∃! xu : HorizonSpace T X × HorizonSpace T U, CLMStateFeedbackTraj wx xu.1 xu.2 θx θu := by
  refine ⟨(θx.adjoint ⟨wx, hwx_x⟩, θu.adjoint ⟨wx, hwx_u⟩),
    ⟨clmStateTrajectory_adjoint hDx hwx_x, clmInputTrajectory_adjoint hDu hwx_u⟩, ?_⟩
  rintro ⟨x, u⟩ ⟨hx, hu⟩
  exact Prod.ext (hx.eq_adjoint hDx hwx_x) (hu.eq_adjoint hDu hwx_u)

/-- For bounded everywhere-defined closed-loop maps `Θx` and `Θu`, `CLMStateFeedbackTraj` holds if
and only if `x = Θx.adjoint wx` and `u = Θu.adjoint wx`. -/
theorem clmStateFeedbackTraj_toPMap_iff [CompleteSpace X] [CompleteSpace U]
    (Θx : HorizonSpace T X →L[ℝ] HorizonSpace T X) (Θu : HorizonSpace T U →L[ℝ] HorizonSpace T X)
    (wx x : HorizonSpace T X) (u : HorizonSpace T U) :
    CLMStateFeedbackTraj wx x u (Θx.toLinearMap.toPMap ⊤) (Θu.toLinearMap.toPMap ⊤) ↔
      x = Θx.adjoint wx ∧ u = Θu.adjoint wx := by
  refine ⟨fun ⟨hx, hu⟩ ↦ ⟨ext_inner_right ℝ fun f ↦ ?_, ext_inner_right ℝ fun h ↦ ?_⟩, ?_⟩
  · rw [ContinuousLinearMap.adjoint_inner_left]; exact hx ⟨f, Submodule.mem_top⟩
  · rw [ContinuousLinearMap.adjoint_inner_left]; exact hu ⟨h, Submodule.mem_top⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨fun f ↦ ContinuousLinearMap.adjoint_inner_left Θx f.1 wx,
      fun h ↦ ContinuousLinearMap.adjoint_inner_left Θu h.1 wx⟩

/-- Unconditional existence and uniqueness of the closed-loop trajectory `(x, u)` for every
disturbance `wx` when `Θx` and `Θu` are continuous linear operators on the full horizon spaces. -/
theorem existsUnique_clmStateFeedbackTraj_toPMap [CompleteSpace X] [CompleteSpace U]
    (Θx : HorizonSpace T X →L[ℝ] HorizonSpace T X) (Θu : HorizonSpace T U →L[ℝ] HorizonSpace T X)
    (wx : HorizonSpace T X) :
    ∃! xu : HorizonSpace T X × HorizonSpace T U,
      CLMStateFeedbackTraj wx xu.1 xu.2 (Θx.toLinearMap.toPMap ⊤) (Θu.toLinearMap.toPMap ⊤) := by
  refine ⟨(Θx.adjoint wx, Θu.adjoint wx),
    (clmStateFeedbackTraj_toPMap_iff Θx Θu wx _ _).mpr ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨x, u⟩ h
  rcases (clmStateFeedbackTraj_toPMap_iff Θx Θu wx x u).mp h with ⟨rfl, rfl⟩
  rfl

end CLMTrajectories

/-! ### Full-horizon state-feedback System Level Parameterization (SLP-SF) equation -/

section SLPSFEquation

variable {T : ℕ} {X U : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Full-horizon state-feedback System Level Parameterization (SLP-SF) constraint: the domain
inclusions $\bar{\mathcal{D}} \subseteq \mathscr{D}(\theta_x)$,
$\mathscr{R}(\mathcal{A}) \subseteq \mathscr{D}(\theta_x)$, and
$\mathscr{R}(\mathcal{B}) \subseteq \mathscr{D}(\theta_u)$ hold together with
$\langle f, \theta_x \hat{f} \rangle_{\mathscr{X}} =
\langle f, \theta_x \mathcal{A} \hat{f} \rangle_{\mathscr{X}} +
\langle f, \theta_u \mathcal{B} \hat{f} \rangle_{\mathscr{X}} +
\langle f, \hat{f} \rangle_{\mathscr{X}}$ for all $f \in \mathscr{X}$ and
$\hat{f} \in \bar{\mathcal{D}}$. -/
def SatisfiesSLPSF (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U)
    (θx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X)
    (θu : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X) : Prop :=
  horizonJointDomain T A B ≤ θx.domain ∧
    (horizonShiftOp T A).range ≤ θx.domain ∧
    (horizonShiftOp T B).range ≤ θu.domain ∧
    ∀ (f : HorizonSpace T X) (fHat : horizonJointDomain T A B)
      (hf0 : fHat.1 ∈ θx.domain) (hfA : horizonShiftOp T A ⟨fHat.1, fHat.2.1⟩ ∈ θx.domain)
      (hfB : horizonShiftOp T B ⟨fHat.1, fHat.2.2⟩ ∈ θu.domain),
      ⟪f, θx ⟨fHat.1, hf0⟩⟫_ℝ =
        ⟪f, θx ⟨horizonShiftOp T A ⟨fHat.1, fHat.2.1⟩, hfA⟩⟫_ℝ +
          ⟪f, θu ⟨horizonShiftOp T B ⟨fHat.1, fHat.2.2⟩, hfB⟩⟫_ℝ + ⟪f, fHat.1⟫_ℝ

/-- Definitional unfolding of `SatisfiesSLPSF`. -/
theorem satisfiesSLPSF_def (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U)
    (θx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X)
    (θu : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X) :
    SatisfiesSLPSF A B θx θu ↔
      horizonJointDomain T A B ≤ θx.domain ∧ (horizonShiftOp T A).range ≤ θx.domain ∧
        (horizonShiftOp T B).range ≤ θu.domain ∧
        ∀ (f : HorizonSpace T X) (fHat : horizonJointDomain T A B)
          (hf0 : fHat.1 ∈ θx.domain) (hfA : horizonShiftOp T A ⟨fHat.1, fHat.2.1⟩ ∈ θx.domain)
          (hfB : horizonShiftOp T B ⟨fHat.1, fHat.2.2⟩ ∈ θu.domain),
          ⟪f, θx ⟨fHat.1, hf0⟩⟫_ℝ =
            ⟪f, θx ⟨horizonShiftOp T A ⟨fHat.1, fHat.2.1⟩, hfA⟩⟫_ℝ +
              ⟪f, θu ⟨horizonShiftOp T B ⟨fHat.1, fHat.2.2⟩, hfB⟩⟫_ℝ + ⟪f, fHat.1⟫_ℝ := Iff.rfl

/-- `SatisfiesSLPSF` implies `horizonJointDomain T A B ≤ θx.domain`. -/
theorem SatisfiesSLPSF.jointDomain_le {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U}
    {θx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X} {θu : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X}
    (h : SatisfiesSLPSF A B θx θu) : horizonJointDomain T A B ≤ θx.domain := h.1

/-- `SatisfiesSLPSF` implies `(horizonShiftOp T A).range ≤ θx.domain`. -/
theorem SatisfiesSLPSF.shiftA_range_le {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U}
    {θx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X} {θu : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X}
    (h : SatisfiesSLPSF A B θx θu) : (horizonShiftOp T A).range ≤ θx.domain := h.2.1

/-- `SatisfiesSLPSF` implies `(horizonShiftOp T B).range ≤ θu.domain`. -/
theorem SatisfiesSLPSF.shiftB_range_le {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U}
    {θx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X} {θu : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X}
    (h : SatisfiesSLPSF A B θx θu) : (horizonShiftOp T B).range ≤ θu.domain := h.2.2.1

/-- Weak inner-product equation extracted from `SatisfiesSLPSF`. -/
theorem SatisfiesSLPSF.inner_eq {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U}
    {θx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X} {θu : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X}
    (h : SatisfiesSLPSF A B θx θu) (f : HorizonSpace T X) (fHat : horizonJointDomain T A B)
    (hf0 : fHat.1 ∈ θx.domain := h.1 fHat.2)
    (hfA : horizonShiftOp T A ⟨fHat.1, fHat.2.1⟩ ∈ θx.domain :=
      h.2.1 (LinearPMap.apply_mem_range _ _))
    (hfB : horizonShiftOp T B ⟨fHat.1, fHat.2.2⟩ ∈ θu.domain :=
      h.2.2.1 (LinearPMap.apply_mem_range _ _)) :
    ⟪f, θx ⟨fHat.1, hf0⟩⟫_ℝ =
      ⟪f, θx ⟨horizonShiftOp T A ⟨fHat.1, fHat.2.1⟩, hfA⟩⟫_ℝ +
        ⟪f, θu ⟨horizonShiftOp T B ⟨fHat.1, fHat.2.2⟩, hfB⟩⟫_ℝ + ⟪f, fHat.1⟫_ℝ :=
  h.2.2.2 f fHat hf0 hfA hfB

/-- By inner-product extensionality on `HorizonSpace T X`, `SatisfiesSLPSF A B θx θu` is equivalent
to the operator-level identity $\theta_x \hat{f} = \theta_x \mathcal{A} \hat{f} +
\theta_u \mathcal{B} \hat{f} + \hat{f}$ for all $\hat{f} \in \bar{\mathcal{D}}$. -/
theorem satisfiesSLPSF_iff_apply_eq (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U)
    (θx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X)
    (θu : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X) :
    SatisfiesSLPSF A B θx θu ↔
      horizonJointDomain T A B ≤ θx.domain ∧ (horizonShiftOp T A).range ≤ θx.domain ∧
        (horizonShiftOp T B).range ≤ θu.domain ∧
        ∀ (fHat : horizonJointDomain T A B) (hf0 : fHat.1 ∈ θx.domain)
          (hfA : horizonShiftOp T A ⟨fHat.1, fHat.2.1⟩ ∈ θx.domain)
          (hfB : horizonShiftOp T B ⟨fHat.1, fHat.2.2⟩ ∈ θu.domain),
          θx ⟨fHat.1, hf0⟩ =
            θx ⟨horizonShiftOp T A ⟨fHat.1, fHat.2.1⟩, hfA⟩ +
              θu ⟨horizonShiftOp T B ⟨fHat.1, fHat.2.2⟩, hfB⟩ + fHat.1 := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro h fHat hf0 hfA hfB
    refine ext_inner_left ℝ fun f ↦ ?_
    rw [inner_add_right, inner_add_right]
    exact h f fHat hf0 hfA hfB
  · intro h f fHat hf0 hfA hfB
    rw [h fHat hf0 hfA hfB, inner_add_right, inner_add_right]

/-- Pointwise operator identity extracted from `SatisfiesSLPSF`. -/
theorem SatisfiesSLPSF.apply_eq {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U}
    {θx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X} {θu : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X}
    (h : SatisfiesSLPSF A B θx θu) (fHat : horizonJointDomain T A B)
    (hf0 : fHat.1 ∈ θx.domain := h.1 fHat.2)
    (hfA : horizonShiftOp T A ⟨fHat.1, fHat.2.1⟩ ∈ θx.domain :=
      h.2.1 (LinearPMap.apply_mem_range _ _))
    (hfB : horizonShiftOp T B ⟨fHat.1, fHat.2.2⟩ ∈ θu.domain :=
      h.2.2.1 (LinearPMap.apply_mem_range _ _)) :
    θx ⟨fHat.1, hf0⟩ =
      θx ⟨horizonShiftOp T A ⟨fHat.1, fHat.2.1⟩, hfA⟩ +
        θu ⟨horizonShiftOp T B ⟨fHat.1, fHat.2.2⟩, hfB⟩ + fHat.1 :=
  ((satisfiesSLPSF_iff_apply_eq A B θx θu).mp h).2.2.2 fHat hf0 hfA hfB

end SLPSFEquation

/-! ### Closed-loop return-difference operator and constructive synthesis maps -/

section ReturnDifference

variable {T : ℕ} {X U : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup U] [Module ℝ U]

private lemma horizonShiftOp_single_eq_zero_of_le {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (L : E →ₗ.[ℝ] F) {t s : Fin (T + 1)} (hts : t ≤ s) (v : E)
    (hv : horizonSingle T t v ∈ (horizonShiftOp T L).domain) :
    horizonShiftOp T L ⟨horizonSingle T t v, hv⟩ s = 0 := by
  rw [horizonShiftOp_def]
  split_ifs with hs
  · have hne : Fin.succ ⟨s.val, hs⟩ ≠ t := by
      intro heq
      have hval := congrArg Fin.val heq
      simp only [Fin.val_succ] at hval
      have : t.val ≤ s.val := hts
      omega
    have hzero :
        (⟨horizonSingle T t v (Fin.succ ⟨s.val, hs⟩),
            (mem_horizonShiftOp_domain.mp hv) ⟨s.val, hs⟩⟩ : L.domain) = 0 :=
      Subtype.ext (horizonSingle_apply_of_ne hne v)
    rw [hzero, LinearPMap.map_zero]
  · rfl

private lemma horizonSingle_mem_horizonJointDomain_of_mem {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U}
    (f : HorizonSpace T X) (t : Fin (T + 1)) (hf : f ∈ horizonJointDomain T A B) :
    horizonSingle T t (f t) ∈ horizonJointDomain T A B := by
  rw [horizonJointDomain_def, Submodule.mem_inf] at hf ⊢
  exact ⟨(isUpperBlockTriangular_horizonShiftOp A).1 f t hf.1,
    (isUpperBlockTriangular_horizonShiftOp B).1 f t hf.2⟩

private lemma domRestrict_apply_mk {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (M : E →ₗ.[ℝ] F) (D : Submodule ℝ E) (x : E)
    (hx : x ∈ (M.domRestrict D).domain) (hxM : x ∈ M.domain) :
    M.domRestrict D ⟨x, hx⟩ = M ⟨x, hxM⟩ :=
  LinearPMap.domRestrict_apply rfl

private lemma isUpperBlockTriangular_domRestrict {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {M : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T F} (hM : IsUpperBlockTriangular M)
    {D : Submodule ℝ (HorizonSpace T E)}
    (hD : ∀ (f : HorizonSpace T E) (t : Fin (T + 1)), f ∈ D → horizonSingle T t (f t) ∈ D) :
    IsUpperBlockTriangular (M.domRestrict D) := by
  rw [isUpperBlockTriangular_def] at hM ⊢
  refine ⟨fun f t hf ↦ ?_, fun s t v hv hts ↦ ?_⟩
  · rw [LinearPMap.domRestrict_domain, Submodule.mem_inf] at hf ⊢
    exact ⟨hD f t hf.1, hM.1 f t hf.2⟩
  · rw [domRestrict_apply_mk M D _ hv hv.2]
    exact hM.2 s t v hv.2 hts

/-- Full-horizon state-feedback return-difference operator
$\mathcal{I} - \mathcal{A} - \mathcal{K}_x \mathcal{B}$ restricted to the joint test domain
$\bar{\mathcal{D}} = \mathscr{D}(\mathcal{A}) \cap \mathscr{D}(\mathcal{B})$. -/
def sfReturnDiff (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U)
    (Kx : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X) :
    HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X :=
  (LinearPMap.id ℝ (HorizonSpace T X)).domRestrict (horizonJointDomain T A B) -
    (horizonShiftOp T A).domRestrict (horizonJointDomain T A B) -
    (Kx.pcomp (horizonShiftOp T B)).domRestrict (horizonJointDomain T A B)

/-- Definitional unfolding of `sfReturnDiff`. -/
theorem sfReturnDiff_def (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U)
    (Kx : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X) :
    sfReturnDiff A B Kx =
      (LinearPMap.id ℝ (HorizonSpace T X)).domRestrict (horizonJointDomain T A B) -
        (horizonShiftOp T A).domRestrict (horizonJointDomain T A B) -
        (Kx.pcomp (horizonShiftOp T B)).domRestrict (horizonJointDomain T A B) := rfl

section ReturnDiffAPI

variable {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U} {Kx : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X}

/-- When `(horizonShiftOp T B).range ≤ Kx.domain`, `(sfReturnDiff A B Kx).domain` equals
`horizonJointDomain T A B`. -/
theorem sfReturnDiff_domain (hB : (horizonShiftOp T B).range ≤ Kx.domain) :
    (sfReturnDiff A B Kx).domain = horizonJointDomain T A B := by
  ext f
  simp only [sfReturnDiff_def, LinearPMap.sub_domain, LinearPMap.domRestrict_domain,
    LinearPMap.id_domain, Submodule.mem_inf, Submodule.mem_top, and_true,
    LinearPMap.mem_pcomp_domain]
  refine ⟨fun h ↦ h.1.1, fun hf ↦ ?_⟩
  have hfAB : f ∈ (horizonShiftOp T A).domain ∧ f ∈ (horizonShiftOp T B).domain := by
    rwa [horizonJointDomain_def, Submodule.mem_inf] at hf
  exact ⟨⟨hf, hf, hfAB.1⟩, hf, hfAB.2, hB (LinearPMap.apply_mem_range _ ⟨f, hfAB.2⟩)⟩

/-- Pointwise evaluation of `sfReturnDiff A B Kx` on `horizonJointDomain T A B`. -/
theorem sfReturnDiff_apply (f : horizonJointDomain T A B)
    (hf : f.1 ∈ (sfReturnDiff A B Kx).domain)
    (hfB : horizonShiftOp T B ⟨f.1, f.2.2⟩ ∈ Kx.domain) :
    sfReturnDiff A B Kx ⟨f.1, hf⟩ =
      f.1 - horizonShiftOp T A ⟨f.1, f.2.1⟩ - Kx ⟨horizonShiftOp T B ⟨f.1, f.2.2⟩, hfB⟩ := by
  let hf' : f.1 ∈ ((LinearPMap.id ℝ (HorizonSpace T X)).domRestrict (horizonJointDomain T A B) -
      (horizonShiftOp T A).domRestrict (horizonJointDomain T A B) -
      (Kx.pcomp (horizonShiftOp T B)).domRestrict (horizonJointDomain T A B)).domain := hf
  change ((LinearPMap.id ℝ (HorizonSpace T X)).domRestrict (horizonJointDomain T A B) -
      (horizonShiftOp T A).domRestrict (horizonJointDomain T A B) -
      (Kx.pcomp (horizonShiftOp T B)).domRestrict (horizonJointDomain T A B)) ⟨f.1, hf'⟩ = _
  rw [LinearPMap.sub_apply, LinearPMap.sub_apply]
  have hmem_id : f.1 ∈ (LinearPMap.id ℝ (HorizonSpace T X)).domain := by
    rw [LinearPMap.id_domain]; exact Submodule.mem_top
  rw [domRestrict_apply_mk _ _ f.1 hf'.1.1 hmem_id, LinearPMap.id_apply,
    domRestrict_apply_mk _ _ f.1 hf'.1.2 f.2.1,
    domRestrict_apply_mk _ _ f.1 hf'.2 hf'.2.2,
    LinearPMap.pcomp_apply_mk f.2.2 hfB]

/-- If `Kx` is upper block-triangular and `(horizonShiftOp T B).range ≤ Kx.domain`, then
`sfReturnDiff A B Kx` is upper block-triangular. -/
theorem isUpperBlockTriangular_sfReturnDiff (hKx : IsUpperBlockTriangular Kx)
    (hB : (horizonShiftOp T B).range ≤ Kx.domain) :
    IsUpperBlockTriangular (sfReturnDiff A B Kx) := by
  rw [sfReturnDiff_def]
  exact ((isUpperBlockTriangular_id_domRestrict horizonSingle_mem_horizonJointDomain_of_mem).sub
    (isUpperBlockTriangular_domRestrict (isUpperBlockTriangular_horizonShiftOp A)
      horizonSingle_mem_horizonJointDomain_of_mem)).sub
    (isUpperBlockTriangular_domRestrict
      (hKx.pcomp_of_range_le (isUpperBlockTriangular_horizonShiftOp B) hB)
      horizonSingle_mem_horizonJointDomain_of_mem)

/-- If `Kx` is upper block-triangular, then `sfReturnDiff A B Kx` has identity diagonal blocks. -/
theorem hasIdentityDiag_sfReturnDiff (hKx : IsUpperBlockTriangular Kx) :
    HasIdentityDiag (sfReturnDiff A B Kx) := by
  rw [sfReturnDiff_def]
  refine ((hasIdentityDiag_id_domRestrict (horizonJointDomain T A B)).sub_of_diag_zero
    ?_).sub_of_diag_zero ?_
  · intro t v hv
    rw [domRestrict_apply_mk _ _ _ hv hv.2]
    exact horizonShiftOp_single_eq_zero_of_le A le_rfl v hv.2
  · intro t v hv
    rcases LinearPMap.mem_pcomp_domain.mp hv.2 with ⟨hvB, hBv⟩
    rw [domRestrict_apply_mk _ _ _ hv hv.2, LinearPMap.pcomp_apply_mk hvB hBv]
    exact hKx.apply_eq_zero_of_forall_ge _ le_rfl fun q htq ↦
      horizonShiftOp_single_eq_zero_of_le B htq v hvB

/-- Under `IsUpperBlockTriangular Kx` and `(horizonShiftOp T B).range ≤ Kx.domain`,
`sfReturnDiff A B Kx` is injective (`ker = ⊥`). -/
theorem sfReturnDiff_ker_eq_bot (hKx : IsUpperBlockTriangular Kx)
    (hB : (horizonShiftOp T B).range ≤ Kx.domain) : (sfReturnDiff A B Kx).ker = ⊥ :=
  (isUpperBlockTriangular_sfReturnDiff hKx hB).ker_eq_bot (hasIdentityDiag_sfReturnDiff hKx)

/-- Under the range invariance assumptions, `(sfReturnDiff A B Kx).range` is contained in
`horizonJointDomain T A B`. -/
theorem sfReturnDiff_range_le_jointDomain
    (hA : (horizonShiftOp T A).range ≤ horizonJointDomain T A B)
    (hB : (horizonShiftOp T B).range ≤ Kx.domain)
    (hKxRange : Kx.range ≤ horizonJointDomain T A B) :
    (sfReturnDiff A B Kx).range ≤ horizonJointDomain T A B := by
  intro y hy
  rcases LinearPMap.mem_range.mp hy with ⟨f, rfl⟩
  have hfD : f.1 ∈ horizonJointDomain T A B := sfReturnDiff_domain hB ▸ f.2
  have hfAB : f.1 ∈ (horizonShiftOp T A).domain ∧ f.1 ∈ (horizonShiftOp T B).domain := by
    rwa [horizonJointDomain_def, Submodule.mem_inf] at hfD
  have hfB : horizonShiftOp T B ⟨f.1, hfAB.2⟩ ∈ Kx.domain :=
    hB (LinearPMap.apply_mem_range _ _)
  rw [sfReturnDiff_apply ⟨f.1, hfD⟩ f.2 hfB]
  exact Submodule.sub_mem _
    (Submodule.sub_mem _ hfD (hA (LinearPMap.apply_mem_range _ _)))
    (hKxRange (LinearPMap.apply_mem_range _ _))

/-- Under causality of `Kx` and the range invariance conditions, `(sfReturnDiff A B Kx).range`
equals `horizonJointDomain T A B`. -/
theorem sfReturnDiff_range (hKx : IsUpperBlockTriangular Kx)
    (hA : (horizonShiftOp T A).range ≤ horizonJointDomain T A B)
    (hB : (horizonShiftOp T B).range ≤ Kx.domain)
    (hKxRange : Kx.range ≤ horizonJointDomain T A B) :
    (sfReturnDiff A B Kx).range = horizonJointDomain T A B := by
  have hdom := sfReturnDiff_domain (A := A) hB
  rw [(isUpperBlockTriangular_sfReturnDiff hKx hB).range_eq_domain
    (hasIdentityDiag_sfReturnDiff hKx)
    (by rw [hdom]; exact sfReturnDiff_range_le_jointDomain hA hB hKxRange), hdom]

end ReturnDiffAPI

/-- Constructive closed-loop state operator $\theta_x := (\mathcal{I} - \mathcal{A} -
\mathcal{K}_x \mathcal{B})^{-1}$ associated with a causal state-feedback controller $\mathcal{K}_x$.
-/
def sfClosedLoopState (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U)
    (Kx : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X) :
    HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X :=
  (sfReturnDiff A B Kx).inverse

/-- Definitional unfolding of `sfClosedLoopState`. -/
theorem sfClosedLoopState_def (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U)
    (Kx : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X) :
    sfClosedLoopState A B Kx = (sfReturnDiff A B Kx).inverse := rfl

/-- Constructive closed-loop input operator $\theta_u := \theta_x \mathcal{K}_x$ associated with a
causal state-feedback controller $\mathcal{K}_x$. -/
def sfClosedLoopInput (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U)
    (Kx : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X) :
    HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X :=
  (sfClosedLoopState A B Kx).pcomp Kx

/-- Definitional unfolding of `sfClosedLoopInput`. -/
theorem sfClosedLoopInput_def (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U)
    (Kx : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X) :
    sfClosedLoopInput A B Kx = (sfClosedLoopState A B Kx).pcomp Kx := rfl

section ClosedLoopAPI

variable {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U} {Kx : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X}

/-- The domain of `sfClosedLoopState A B Kx` equals `horizonJointDomain T A B`. -/
theorem sfClosedLoopState_domain (hKx : IsUpperBlockTriangular Kx)
    (hA : (horizonShiftOp T A).range ≤ horizonJointDomain T A B)
    (hB : (horizonShiftOp T B).range ≤ Kx.domain)
    (hKxRange : Kx.range ≤ horizonJointDomain T A B) :
    (sfClosedLoopState A B Kx).domain = horizonJointDomain T A B := by
  rw [sfClosedLoopState_def, LinearPMap.inverse_domain_eq_range,
    sfReturnDiff_range hKx hA hB hKxRange]

/-- The range of `sfClosedLoopState A B Kx` equals `horizonJointDomain T A B`. -/
theorem sfClosedLoopState_range (hKx : IsUpperBlockTriangular Kx)
    (hB : (horizonShiftOp T B).range ≤ Kx.domain) :
    (sfClosedLoopState A B Kx).range = horizonJointDomain T A B := by
  rw [sfClosedLoopState_def,
    (isUpperBlockTriangular_sfReturnDiff hKx hB).inverse_range_eq_domain
      (hasIdentityDiag_sfReturnDiff hKx), sfReturnDiff_domain hB]

/-- `sfClosedLoopState A B Kx` is upper block-triangular. -/
theorem isUpperBlockTriangular_sfClosedLoopState (hKx : IsUpperBlockTriangular Kx)
    (hA : (horizonShiftOp T A).range ≤ horizonJointDomain T A B)
    (hB : (horizonShiftOp T B).range ≤ Kx.domain)
    (hKxRange : Kx.range ≤ horizonJointDomain T A B) :
    IsUpperBlockTriangular (sfClosedLoopState A B Kx) := by
  rw [sfClosedLoopState_def]
  exact (isUpperBlockTriangular_sfReturnDiff hKx hB).inverse (hasIdentityDiag_sfReturnDiff hKx)
    (by rw [sfReturnDiff_domain hB]; exact sfReturnDiff_range_le_jointDomain hA hB hKxRange)

/-- `sfClosedLoopState A B Kx` has identity blocks on its diagonal. -/
theorem hasIdentityDiag_sfClosedLoopState (hKx : IsUpperBlockTriangular Kx)
    (hA : (horizonShiftOp T A).range ≤ horizonJointDomain T A B)
    (hB : (horizonShiftOp T B).range ≤ Kx.domain)
    (hKxRange : Kx.range ≤ horizonJointDomain T A B) :
    HasIdentityDiag (sfClosedLoopState A B Kx) := by
  rw [sfClosedLoopState_def]
  exact (hasIdentityDiag_sfReturnDiff hKx).inverse (isUpperBlockTriangular_sfReturnDiff hKx hB)
    (by rw [sfReturnDiff_domain hB]; exact sfReturnDiff_range_le_jointDomain hA hB hKxRange)

/-- `sfClosedLoopState A B Kx` is injective (`ker = ⊥`). -/
theorem sfClosedLoopState_ker_eq_bot (hKx : IsUpperBlockTriangular Kx)
    (hA : (horizonShiftOp T A).range ≤ horizonJointDomain T A B)
    (hB : (horizonShiftOp T B).range ≤ Kx.domain)
    (hKxRange : Kx.range ≤ horizonJointDomain T A B) :
    (sfClosedLoopState A B Kx).ker = ⊥ :=
  (isUpperBlockTriangular_sfClosedLoopState hKx hA hB hKxRange).ker_eq_bot
    (hasIdentityDiag_sfClosedLoopState hKx hA hB hKxRange)

/-- The partial inverse of `sfClosedLoopState A B Kx` recovers `sfReturnDiff A B Kx`. -/
theorem sfClosedLoopState_inverse_eq_sfReturnDiff (hKx : IsUpperBlockTriangular Kx)
    (hA : (horizonShiftOp T A).range ≤ horizonJointDomain T A B)
    (hB : (horizonShiftOp T B).range ≤ Kx.domain)
    (hKxRange : Kx.range ≤ horizonJointDomain T A B) :
    (sfClosedLoopState A B Kx).inverse = sfReturnDiff A B Kx := by
  have hdom : (sfClosedLoopState A B Kx).inverse.domain = (sfReturnDiff A B Kx).domain := by
    rw [LinearPMap.inverse_domain_eq_range, sfClosedLoopState_range hKx hB, sfReturnDiff_domain hB]
  refine LinearPMap.ext hdom fun f hf₁ hf₂ ↦ ?_
  have hRf_mem : sfReturnDiff A B Kx ⟨f, hf₂⟩ ∈ (sfClosedLoopState A B Kx).domain := by
    rw [sfClosedLoopState_domain hKx hA hB hKxRange]
    exact sfReturnDiff_range_le_jointDomain hA hB hKxRange (LinearPMap.apply_mem_range _ ⟨f, hf₂⟩)
  exact LinearPMap.inverse_apply_eq (sfClosedLoopState_ker_eq_bot hKx hA hB hKxRange)
    (x := ⟨sfReturnDiff A B Kx ⟨f, hf₂⟩, hRf_mem⟩)
    ((isUpperBlockTriangular_sfReturnDiff hKx hB).inverse_apply_apply
      (hasIdentityDiag_sfReturnDiff hKx) ⟨f, hf₂⟩ hRf_mem)

/-- The domain of `sfClosedLoopInput A B Kx` equals `Kx.domain`. -/
theorem sfClosedLoopInput_domain (hKx : IsUpperBlockTriangular Kx)
    (hA : (horizonShiftOp T A).range ≤ horizonJointDomain T A B)
    (hB : (horizonShiftOp T B).range ≤ Kx.domain)
    (hKxRange : Kx.range ≤ horizonJointDomain T A B) :
    (sfClosedLoopInput A B Kx).domain = Kx.domain := by
  ext h
  rw [sfClosedLoopInput_def, LinearPMap.mem_pcomp_domain]
  refine ⟨fun ⟨hh, _⟩ ↦ hh, fun hh ↦ ⟨hh, ?_⟩⟩
  rw [sfClosedLoopState_domain hKx hA hB hKxRange]
  exact hKxRange (LinearPMap.apply_mem_range Kx ⟨h, hh⟩)

/-- Pointwise evaluation of `sfClosedLoopInput A B Kx` on `Kx.domain`. -/
theorem sfClosedLoopInput_apply (h : Kx.domain)
    (hh : h.1 ∈ (sfClosedLoopInput A B Kx).domain)
    (hKxh : Kx h ∈ (sfClosedLoopState A B Kx).domain) :
    sfClosedLoopInput A B Kx ⟨h.1, hh⟩ = sfClosedLoopState A B Kx ⟨Kx h, hKxh⟩ :=
  LinearPMap.pcomp_apply_mk h.2 hKxh

/-- The range of `sfClosedLoopInput A B Kx` is contained in `horizonJointDomain T A B`. -/
theorem sfClosedLoopInput_range_le_jointDomain (hKx : IsUpperBlockTriangular Kx)
    (hB : (horizonShiftOp T B).range ≤ Kx.domain) :
    (sfClosedLoopInput A B Kx).range ≤ horizonJointDomain T A B := by
  intro y hy
  rcases LinearPMap.mem_range.mp hy with ⟨h, rfl⟩
  let h' : ((sfClosedLoopState A B Kx).pcomp Kx).domain := h
  change ((sfClosedLoopState A B Kx).pcomp Kx) h' ∈ horizonJointDomain T A B
  rw [LinearPMap.pcomp_apply, ← sfClosedLoopState_range hKx hB]
  exact LinearPMap.apply_mem_range _ _

/-- `(sfClosedLoopInput A B Kx).range` is contained in `(sfClosedLoopState A B Kx).inverse.domain`.
-/
theorem sfClosedLoopInput_range_le_inverse_domain (hKx : IsUpperBlockTriangular Kx)
    (hB : (horizonShiftOp T B).range ≤ Kx.domain) :
    (sfClosedLoopInput A B Kx).range ≤ (sfClosedLoopState A B Kx).inverse.domain := by
  rw [LinearPMap.inverse_domain_eq_range, sfClosedLoopState_range hKx hB]
  exact sfClosedLoopInput_range_le_jointDomain hKx hB

/-- `sfClosedLoopInput A B Kx` is upper block-triangular. -/
theorem isUpperBlockTriangular_sfClosedLoopInput (hKx : IsUpperBlockTriangular Kx)
    (hA : (horizonShiftOp T A).range ≤ horizonJointDomain T A B)
    (hB : (horizonShiftOp T B).range ≤ Kx.domain)
    (hKxRange : Kx.range ≤ horizonJointDomain T A B) :
    IsUpperBlockTriangular (sfClosedLoopInput A B Kx) := by
  rw [sfClosedLoopInput_def]
  exact (isUpperBlockTriangular_sfClosedLoopState hKx hA hB hKxRange).pcomp_of_range_le hKx
    (by rw [sfClosedLoopState_domain hKx hA hB hKxRange]; exact hKxRange)

/-- Controller recovery identity: `(sfClosedLoopState A B Kx).inverse.pcomp
(sfClosedLoopInput A B Kx) = Kx`. -/
theorem sfClosedLoop_inverse_pcomp_eq_controller (hKx : IsUpperBlockTriangular Kx)
    (hA : (horizonShiftOp T A).range ≤ horizonJointDomain T A B)
    (hB : (horizonShiftOp T B).range ≤ Kx.domain)
    (hKxRange : Kx.range ≤ horizonJointDomain T A B) :
    (sfClosedLoopState A B Kx).inverse.pcomp (sfClosedLoopInput A B Kx) = Kx := by
  have hdom_u := sfClosedLoopInput_domain hKx hA hB hKxRange
  have hrange_u := sfClosedLoopInput_range_le_inverse_domain (A := A) hKx hB
  have hdom :
      ((sfClosedLoopState A B Kx).inverse.pcomp (sfClosedLoopInput A B Kx)).domain = Kx.domain := by
    ext h
    rw [LinearPMap.mem_pcomp_domain]
    refine ⟨fun ⟨hh, _⟩ ↦ hdom_u ▸ hh, fun hh ↦ ?_⟩
    have hhu : h ∈ (sfClosedLoopInput A B Kx).domain := hdom_u.symm ▸ hh
    exact ⟨hhu, hrange_u (LinearPMap.apply_mem_range _ ⟨h, hhu⟩)⟩
  refine LinearPMap.ext hdom fun h hh₁ hh₂ ↦ ?_
  have hhu : h ∈ (sfClosedLoopInput A B Kx).domain := hdom_u.symm ▸ hh₂
  have hKxh : Kx ⟨h, hh₂⟩ ∈ (sfClosedLoopState A B Kx).domain := by
    rw [sfClosedLoopState_domain hKx hA hB hKxRange]
    exact hKxRange (LinearPMap.apply_mem_range Kx ⟨h, hh₂⟩)
  have hθuh : sfClosedLoopInput A B Kx ⟨h, hhu⟩ ∈ (sfClosedLoopState A B Kx).inverse.domain :=
    hrange_u (LinearPMap.apply_mem_range _ ⟨h, hhu⟩)
  rw [LinearPMap.pcomp_apply_mk hhu hθuh]
  exact LinearPMap.inverse_apply_eq (sfClosedLoopState_ker_eq_bot hKx hA hB hKxRange)
    (x := ⟨Kx ⟨h, hh₂⟩, hKxh⟩) (sfClosedLoopInput_apply ⟨h, hh₂⟩ hhu hKxh).symm

end ClosedLoopAPI

end ReturnDifference

/-! ### Forward SLP-SF parameterization from a causal controller -/

section ForwardSLPSF

variable {T : ℕ} {X U : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U} {Kx : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X}

/-- The constructive closed-loop maps `(sfClosedLoopState A B Kx, sfClosedLoopInput A B Kx)`
satisfy `SatisfiesSLPSF A B`. -/
theorem satisfiesSLPSF_sfClosedLoop (hKx : IsUpperBlockTriangular Kx)
    (hA : (horizonShiftOp T A).range ≤ horizonJointDomain T A B)
    (hB : (horizonShiftOp T B).range ≤ Kx.domain)
    (hKxRange : Kx.range ≤ horizonJointDomain T A B) :
    SatisfiesSLPSF A B (sfClosedLoopState A B Kx) (sfClosedLoopInput A B Kx) := by
  have hdom_x := sfClosedLoopState_domain hKx hA hB hKxRange
  have hdom_u := sfClosedLoopInput_domain hKx hA hB hKxRange
  rw [satisfiesSLPSF_iff_apply_eq]
  refine ⟨by rw [hdom_x], by rw [hdom_x]; exact hA, by rw [hdom_u]; exact hB, ?_⟩
  intro fHat hf0 hfA hfB
  have hfR : fHat.1 ∈ (sfReturnDiff A B Kx).domain := (sfReturnDiff_domain hB).symm ▸ fHat.2
  have hfBK : horizonShiftOp T B ⟨fHat.1, fHat.2.2⟩ ∈ Kx.domain := hdom_u ▸ hfB
  have hK_mem : Kx ⟨horizonShiftOp T B ⟨fHat.1, fHat.2.2⟩, hfBK⟩ ∈
      (sfClosedLoopState A B Kx).domain :=
    hdom_x.symm ▸ hKxRange (LinearPMap.apply_mem_range Kx _)
  have hR_mem : sfReturnDiff A B Kx ⟨fHat.1, hfR⟩ ∈ (sfClosedLoopState A B Kx).domain :=
    hdom_x.symm ▸ sfReturnDiff_range_le_jointDomain hA hB hKxRange
      (LinearPMap.apply_mem_range _ ⟨fHat.1, hfR⟩)
  have hinv : sfClosedLoopState A B Kx ⟨sfReturnDiff A B Kx ⟨fHat.1, hfR⟩, hR_mem⟩ = fHat.1 :=
    (isUpperBlockTriangular_sfReturnDiff hKx hB).inverse_apply_apply
      (hasIdentityDiag_sfReturnDiff hKx) ⟨fHat.1, hfR⟩ hR_mem
  have hsub_eq :
      (⟨sfReturnDiff A B Kx ⟨fHat.1, hfR⟩, hR_mem⟩ : (sfClosedLoopState A B Kx).domain) =
        ⟨fHat.1, hf0⟩ - ⟨horizonShiftOp T A ⟨fHat.1, fHat.2.1⟩, hfA⟩ -
          ⟨Kx ⟨horizonShiftOp T B ⟨fHat.1, fHat.2.2⟩, hfBK⟩, hK_mem⟩ :=
    Subtype.ext (sfReturnDiff_apply fHat hfR hfBK)
  rw [hsub_eq, LinearPMap.map_sub, LinearPMap.map_sub,
    ← sfClosedLoopInput_apply ⟨horizonShiftOp T B ⟨fHat.1, fHat.2.2⟩, hfBK⟩ hfB hK_mem] at hinv
  have halg : ∀ a b c d : HorizonSpace T X, a - b - c = d → a = b + c + d :=
    fun _ _ _ _ h ↦ by rw [← h]; abel
  exact halg _ _ _ _ hinv

/-- Weak inner-product controller recovery equation $\langle f, \theta_x^{-1} \theta_u h
\rangle_{\mathscr{X}} = \langle f, \mathcal{K}_x h \rangle_{\mathscr{X}}$ for all
$f \in \mathscr{X}$ and $h \in \mathscr{D}(\mathcal{K}_x)$. -/
theorem sfClosedLoop_controller_inner_eq (hKx : IsUpperBlockTriangular Kx)
    (hA : (horizonShiftOp T A).range ≤ horizonJointDomain T A B)
    (hB : (horizonShiftOp T B).range ≤ Kx.domain)
    (hKxRange : Kx.range ≤ horizonJointDomain T A B) (f : HorizonSpace T X) (h : Kx.domain)
    (hh : h.1 ∈ ((sfClosedLoopState A B Kx).inverse.pcomp (sfClosedLoopInput A B Kx)).domain := by
      rw [sfClosedLoop_inverse_pcomp_eq_controller hKx hA hB hKxRange]; exact h.2) :
    ⟪f, ((sfClosedLoopState A B Kx).inverse.pcomp (sfClosedLoopInput A B Kx)) ⟨h.1, hh⟩⟫_ℝ =
      ⟪f, Kx h⟫_ℝ := by
  have heq :
      ((sfClosedLoopState A B Kx).inverse.pcomp (sfClosedLoopInput A B Kx)) ⟨h.1, hh⟩ = Kx h :=
    LinearPMap.dExt_iff.mp (sfClosedLoop_inverse_pcomp_eq_controller hKx hA hB hKxRange) |>.2 rfl
  rw [heq]

/-- Every trajectory `(x, u)` satisfying the full-horizon weak state dynamics and weak state
feedback with `Kx` satisfies `CLMStateFeedbackTraj` with `(sfClosedLoopState A B Kx,
sfClosedLoopInput A B Kx)`. -/
theorem clmStateFeedbackTraj_sfClosedLoop (hKx : IsUpperBlockTriangular Kx)
    (hA : (horizonShiftOp T A).range ≤ horizonJointDomain T A B)
    (hB : (horizonShiftOp T B).range ≤ Kx.domain)
    (hKxRange : Kx.range ≤ horizonJointDomain T A B)
    {wx x : HorizonSpace T X} {u : HorizonSpace T U}
    (hdyn : FullHorizonStateDynamics A B wx x u) (hfb : FullHorizonFeedback Kx u x) :
    CLMStateFeedbackTraj wx x u (sfClosedLoopState A B Kx) (sfClosedLoopInput A B Kx) := by
  have hdom_x := sfClosedLoopState_domain hKx hA hB hKxRange
  have hdom_u := sfClosedLoopInput_domain hKx hA hB hKxRange
  have hdom_R := sfReturnDiff_domain (A := A) hB
  have hR_tri := isUpperBlockTriangular_sfReturnDiff (A := A) hKx hB
  have hR_diag := hasIdentityDiag_sfReturnDiff (A := A) (B := B) hKx
  have hR_range : (sfReturnDiff A B Kx).range ≤ (sfReturnDiff A B Kx).domain :=
    hdom_R.symm ▸ sfReturnDiff_range_le_jointDomain hA hB hKxRange
  have hret : ∀ (g : horizonJointDomain T A B) (hg : g.1 ∈ (sfReturnDiff A B Kx).domain),
      ⟪x, sfReturnDiff A B Kx ⟨g.1, hg⟩⟫_ℝ = ⟪wx, g.1⟫_ℝ := by
    intro g hg
    have hgB : horizonShiftOp T B ⟨g.1, g.2.2⟩ ∈ Kx.domain :=
      hB (LinearPMap.apply_mem_range _ _)
    have hd := fullHorizonStateDynamics_def A B wx x u |>.mp hdyn g
    have hf := fullHorizonFeedback_def Kx u x |>.mp hfb ⟨horizonShiftOp T B ⟨g.1, g.2.2⟩, hgB⟩
    rw [sfReturnDiff_apply g hg hgB, inner_sub_right, inner_sub_right, ← hf]
    linarith
  have hx_clm : CLMStateTrajectory wx x (sfClosedLoopState A B Kx) := fun fHat ↦ by
    have hf_R : fHat.1 ∈ (sfReturnDiff A B Kx).domain := hdom_R.symm ▸ hdom_x ▸ fHat.2
    have hθf_D : sfClosedLoopState A B Kx fHat ∈ horizonJointDomain T A B :=
      sfClosedLoopState_range hKx hB ▸ LinearPMap.apply_mem_range _ fHat
    have hθf_R : sfClosedLoopState A B Kx fHat ∈ (sfReturnDiff A B Kx).domain :=
      hdom_R.symm ▸ hθf_D
    have hright : sfReturnDiff A B Kx ⟨sfClosedLoopState A B Kx fHat, hθf_R⟩ = fHat.1 :=
      hR_tri.apply_inverse_apply hR_diag hR_range ⟨fHat.1, hf_R⟩ fHat.2 hθf_R
    have hpair := hret ⟨sfClosedLoopState A B Kx fHat, hθf_D⟩ hθf_R
    change ⟪x, sfReturnDiff A B Kx ⟨sfClosedLoopState A B Kx fHat, hθf_R⟩⟫_ℝ =
      ⟪wx, sfClosedLoopState A B Kx fHat⟫_ℝ at hpair
    rwa [hright] at hpair
  refine ⟨hx_clm, fun h ↦ ?_⟩
  have hhK : h.1 ∈ Kx.domain := hdom_u ▸ h.2
  have hKxh_x : Kx ⟨h.1, hhK⟩ ∈ (sfClosedLoopState A B Kx).domain :=
    hdom_x.symm ▸ hKxRange (LinearPMap.apply_mem_range Kx ⟨h.1, hhK⟩)
  rw [fullHorizonFeedback_def Kx u x |>.mp hfb ⟨h.1, hhK⟩, hx_clm ⟨Kx ⟨h.1, hhK⟩, hKxh_x⟩,
    ← sfClosedLoopInput_apply ⟨h.1, hhK⟩ h.2 hKxh_x]

/-- Forward state-feedback System Level Parameterization: given causal `Kx` satisfying
`(horizonShiftOp T A).range ≤ horizonJointDomain T A B`, `(horizonShiftOp T B).range ≤ Kx.domain`,
and `Kx.range ≤ horizonJointDomain T A B`, `θx := sfClosedLoopState A B Kx` and `θu :=
sfClosedLoopInput A B Kx` are causal, satisfy the domain/range inclusions and `SatisfiesSLPSF`,
recover `Kx` as `θx.inverse.pcomp θu`, and parameterize every weak closed-loop trajectory. -/
theorem slp_state_feedback_of_controller (hKx : IsUpperBlockTriangular Kx)
    (hA : (horizonShiftOp T A).range ≤ horizonJointDomain T A B)
    (hB : (horizonShiftOp T B).range ≤ Kx.domain)
    (hKxRange : Kx.range ≤ horizonJointDomain T A B) :
    let θx := sfClosedLoopState A B Kx
    let θu := sfClosedLoopInput A B Kx
    IsUpperBlockTriangular θx ∧ IsUpperBlockTriangular θu ∧
      θx.domain = horizonJointDomain T A B ∧ θu.domain = Kx.domain ∧
      (horizonShiftOp T A).range ≤ θx.domain ∧ (horizonShiftOp T B).range ≤ θu.domain ∧
      θu.range ≤ θx.inverse.domain ∧ SatisfiesSLPSF A B θx θu ∧ θx.inverse.pcomp θu = Kx ∧
      ∀ (wx x : HorizonSpace T X) (u : HorizonSpace T U),
        FullHorizonStateDynamics A B wx x u → FullHorizonFeedback Kx u x →
        CLMStateFeedbackTraj wx x u θx θu :=
  ⟨isUpperBlockTriangular_sfClosedLoopState hKx hA hB hKxRange,
    isUpperBlockTriangular_sfClosedLoopInput hKx hA hB hKxRange,
    sfClosedLoopState_domain hKx hA hB hKxRange,
    sfClosedLoopInput_domain hKx hA hB hKxRange,
    by rw [sfClosedLoopState_domain hKx hA hB hKxRange]; exact hA,
    by rw [sfClosedLoopInput_domain hKx hA hB hKxRange]; exact hB,
    sfClosedLoopInput_range_le_inverse_domain hKx hB,
    satisfiesSLPSF_sfClosedLoop hKx hA hB hKxRange,
    sfClosedLoop_inverse_pcomp_eq_controller hKx hA hB hKxRange,
    fun _ _ _ hdyn hfb ↦ clmStateFeedbackTraj_sfClosedLoop hKx hA hB hKxRange hdyn hfb⟩

/-- Existential packaging of the forward state-feedback System Level Parameterization. -/
theorem exists_slp_state_feedback_of_controller (hKx : IsUpperBlockTriangular Kx)
    (hA : (horizonShiftOp T A).range ≤ horizonJointDomain T A B)
    (hB : (horizonShiftOp T B).range ≤ Kx.domain)
    (hKxRange : Kx.range ≤ horizonJointDomain T A B) :
    ∃ (θx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X)
      (θu : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X),
      IsUpperBlockTriangular θx ∧ IsUpperBlockTriangular θu ∧
        θx.domain = horizonJointDomain T A B ∧ θu.domain = Kx.domain ∧
        (horizonShiftOp T A).range ≤ θx.domain ∧ (horizonShiftOp T B).range ≤ θu.domain ∧
        θu.range ≤ θx.inverse.domain ∧ SatisfiesSLPSF A B θx θu ∧ θx.inverse.pcomp θu = Kx ∧
        ∀ (wx x : HorizonSpace T X) (u : HorizonSpace T U),
          FullHorizonStateDynamics A B wx x u → FullHorizonFeedback Kx u x →
          CLMStateFeedbackTraj wx x u θx θu :=
  ⟨sfClosedLoopState A B Kx, sfClosedLoopInput A B Kx,
    slp_state_feedback_of_controller hKx hA hB hKxRange⟩

end ForwardSLPSF

/-! ### Converse SLP-SF controller synthesis and closed-loop equivalence -/

section ConverseSLPSF

section DiagonalIdentity

variable {T : ℕ} {X U : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U}
  {θx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X} {θu : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X}

/-- Diagonal-identity property of causal SLP-SF solutions: if `θx` and `θu` are upper
block-triangular and satisfy `SatisfiesSLPSF A B θx θu`, then `θx` acts as the identity at slot `t`
on every single-slot vector `horizonSingle T t v ∈ horizonJointDomain T A B`. -/
theorem slp_diag_eq_self_of_mem_jointDomain (hθx : IsUpperBlockTriangular θx)
    (hθu : IsUpperBlockTriangular θu) (hSLP : SatisfiesSLPSF A B θx θu)
    (t : Fin (T + 1)) (v : X) (hv : horizonSingle T t v ∈ horizonJointDomain T A B)
    (hvθ : horizonSingle T t v ∈ θx.domain := hSLP.jointDomain_le hv) :
    θx ⟨horizonSingle T t v, hvθ⟩ t = v := by
  let fHat : horizonJointDomain T A B := ⟨horizonSingle T t v, hv⟩
  have hfA := hSLP.shiftA_range_le (LinearPMap.apply_mem_range _ ⟨fHat.1, fHat.2.1⟩)
  have hfB := hSLP.shiftB_range_le (LinearPMap.apply_mem_range _ ⟨fHat.1, fHat.2.2⟩)
  have heq := congrArg (horizonProj T t) (hSLP.apply_eq fHat hvθ hfA hfB)
  rw [map_add, map_add, horizonProj_apply, horizonProj_apply, horizonProj_apply,
    horizonProj_apply, horizonSingle_apply_same] at heq
  have hzeroA : θx ⟨horizonShiftOp T A ⟨fHat.1, fHat.2.1⟩, hfA⟩ t = 0 :=
    hθx.apply_eq_zero_of_forall_ge _ le_rfl fun _ htq ↦
      horizonShiftOp_single_eq_zero_of_le A htq v fHat.2.1
  have hzeroB : θu ⟨horizonShiftOp T B ⟨fHat.1, fHat.2.2⟩, hfB⟩ t = 0 :=
    hθu.apply_eq_zero_of_forall_ge _ le_rfl fun _ htq ↦
      horizonShiftOp_single_eq_zero_of_le B htq v fHat.2.2
  rwa [hzeroA, hzeroB, add_zero, zero_add] at heq

/-- Automatic `HasIdentityDiag θx` for causal `(θx, θu)` satisfying `SatisfiesSLPSF A B θx θu`
when `θx.domain = horizonJointDomain T A B`. -/
theorem hasIdentityDiag_of_slp_of_domain_eq (hθx : IsUpperBlockTriangular θx)
    (hθu : IsUpperBlockTriangular θu) (hSLP : SatisfiesSLPSF A B θx θu)
    (hDom : θx.domain = horizonJointDomain T A B) : HasIdentityDiag θx :=
  hasIdentityDiag_def θx |>.mpr fun t v hv ↦
    slp_diag_eq_self_of_mem_jointDomain hθx hθu hSLP t v (hDom ▸ hv) hv

/-- Automatic injectivity (`θx.ker = ⊥`) for causal `(θx, θu)` satisfying `SatisfiesSLPSF A B θx θu`
when `θx.domain = horizonJointDomain T A B`. -/
theorem ker_eq_bot_of_slp_of_domain_eq (hθx : IsUpperBlockTriangular θx)
    (hθu : IsUpperBlockTriangular θu) (hSLP : SatisfiesSLPSF A B θx θu)
    (hDom : θx.domain = horizonJointDomain T A B) : θx.ker = ⊥ :=
  hθx.ker_eq_bot (hasIdentityDiag_of_slp_of_domain_eq hθx hθu hSLP hDom)

/-- Automatic `HasIdentityDiag θx` for arbitrary `θx.domain` whenever `A.domain ⊓ B.domain` is
dense in `X` and every diagonal block `blockEntry θx t t` is continuous on its domain. -/
theorem hasIdentityDiag_of_slp_of_dense_of_continuous (hθx : IsUpperBlockTriangular θx)
    (hθu : IsUpperBlockTriangular θu) (hSLP : SatisfiesSLPSF A B θx θu)
    (hDense : Dense ((A.domain ⊓ B.domain : Submodule ℝ X) : Set X))
    (hCont : ∀ t : Fin (T + 1), Continuous (blockEntry θx t t)) : HasIdentityDiag θx := by
  rw [hasIdentityDiag_def]
  intro t
  refine Fin.cases (fun v hv ↦ slp_diag_eq_self_of_mem_jointDomain hθx hθu hSLP 0 v
    (horizonSingle_zero_mem_horizonJointDomain A B v) hv) (fun r v hv ↦ ?_) t
  have hsub : (A.domain ⊓ B.domain : Submodule ℝ X) ≤ (blockEntry θx r.succ r.succ).domain := by
    intro w hw
    rw [blockEntry_domain, mem_coordDomain]
    exact hSLP.jointDomain_le (horizonSingle_succ_mem_horizonJointDomain r hw.1 hw.2)
  have hDenseS :
      Dense {z : (blockEntry θx r.succ r.succ).domain |
        (z : X) ∈ (A.domain ⊓ B.domain : Submodule ℝ X)} := by
    rw [dense_iff_inter_open]
    rintro U hUopen ⟨z₀, hz₀⟩
    rcases isOpen_induced_iff.mp hUopen with ⟨V, hVopen, rfl⟩
    rcases hDense.inter_open_nonempty V hVopen ⟨z₀.1, hz₀⟩ with ⟨w, hwV, hwAB⟩
    exact ⟨⟨w, hsub hwAB⟩, hwV, hwAB⟩
  have hfun : (fun z : (blockEntry θx r.succ r.succ).domain ↦ blockEntry θx r.succ r.succ z) =
      Subtype.val :=
    Continuous.ext_on hDenseS (hCont r.succ) continuous_subtype_val fun z hz ↦ by
      rw [blockEntry_apply]
      exact slp_diag_eq_self_of_mem_jointDomain hθx hθu hSLP r.succ z.1
        (horizonSingle_succ_mem_horizonJointDomain r hz.1 hz.2) z.2
  exact (blockEntry_apply θx r.succ r.succ ⟨v, hv⟩).symm.trans (congrFun hfun ⟨v, hv⟩)

/-- Automatic injectivity (`θx.ker = ⊥`) for arbitrary `θx.domain` whenever `A.domain ⊓ B.domain`
is dense in `X` and every diagonal block `blockEntry θx t t` is continuous on its domain. -/
theorem ker_eq_bot_of_slp_of_dense_of_continuous (hθx : IsUpperBlockTriangular θx)
    (hθu : IsUpperBlockTriangular θu) (hSLP : SatisfiesSLPSF A B θx θu)
    (hDense : Dense ((A.domain ⊓ B.domain : Submodule ℝ X) : Set X))
    (hCont : ∀ t : Fin (T + 1), Continuous (blockEntry θx t t)) : θx.ker = ⊥ :=
  hθx.ker_eq_bot (hasIdentityDiag_of_slp_of_dense_of_continuous hθx hθu hSLP hDense hCont)

end DiagonalIdentity

section SynthesizedController

variable {T : ℕ} {X U : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup U] [Module ℝ U]

/-- Synthesized full-horizon state-feedback controller $\mathcal{K}_x := \theta_x^{-1} \theta_u$
recovered from closed-loop operators $(\theta_x, \theta_u)$. -/
def sfSynthesizedController (θx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X)
    (θu : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X) :
    HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X :=
  θx.inverse.pcomp θu

/-- Definitional unfolding of `sfSynthesizedController`. -/
theorem sfSynthesizedController_def (θx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X)
    (θu : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X) :
    sfSynthesizedController θx θu = θx.inverse.pcomp θu := rfl

/-- When `θu.range ≤ θx.inverse.domain`, `(sfSynthesizedController θx θu).domain = θu.domain`. -/
theorem sfSynthesizedController_domain {θx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X}
    {θu : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X} (hRange : θu.range ≤ θx.inverse.domain) :
    (sfSynthesizedController θx θu).domain = θu.domain := by
  ext h
  rw [sfSynthesizedController_def, LinearPMap.mem_pcomp_domain]
  exact ⟨fun ⟨hh, _⟩ ↦ hh, fun hh ↦ ⟨hh, hRange (LinearPMap.apply_mem_range θu ⟨h, hh⟩)⟩⟩

/-- When `θx.ker = ⊥`, `(sfSynthesizedController θx θu).range ≤ θx.domain`. -/
theorem sfSynthesizedController_range_le_domain {θx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X}
    {θu : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X} (hker : θx.ker = ⊥) :
    (sfSynthesizedController θx θu).range ≤ θx.domain := by
  intro y hy
  rcases LinearPMap.mem_range.mp hy with ⟨h, rfl⟩
  let h' : (θx.inverse.pcomp θu).domain := h
  change (θx.inverse.pcomp θu) h' ∈ θx.domain
  rw [LinearPMap.pcomp_apply, ← LinearPMap.inverse_range_eq_domain hker]
  exact LinearPMap.apply_mem_range θx.inverse _

/-- When `θx.ker = ⊥` and `θx.domain = horizonJointDomain T A B`,
`(sfSynthesizedController θx θu).range ≤ horizonJointDomain T A B`. -/
theorem sfSynthesizedController_range_le_jointDomain {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U}
    {θx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X} {θu : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X}
    (hker : θx.ker = ⊥) (hDom : θx.domain = horizonJointDomain T A B) :
    (sfSynthesizedController θx θu).range ≤ horizonJointDomain T A B :=
  hDom ▸ sfSynthesizedController_range_le_domain hker

private lemma apply_inverse_of_ker_eq_bot {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {L : E →ₗ.[ℝ] F} (hker : L.ker = ⊥) (y : L.inverse.domain)
    (hLy : L.inverse y ∈ L.domain) : L ⟨L.inverse y, hLy⟩ = y.1 := by
  have hy_range : y.1 ∈ L.range := LinearPMap.inverse_domain_eq_range L ▸ y.2
  rcases LinearPMap.mem_range.mp hy_range with ⟨x, hLx⟩
  have hsub : (⟨L.inverse y, hLy⟩ : L.domain) = x :=
    Subtype.ext (LinearPMap.inverse_apply_eq hker hLx)
  rw [hsub, hLx]

/-- Right-inverse composition law: when `θx.ker = ⊥` and `θu.range ≤ θx.inverse.domain`,
`θx.pcomp (sfSynthesizedController θx θu) = θu`. -/
theorem pcomp_sfSynthesizedController_eq {θx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X}
    {θu : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X}
    (hker : θx.ker = ⊥) (hRange : θu.range ≤ θx.inverse.domain) :
    θx.pcomp (sfSynthesizedController θx θu) = θu := by
  have hdom_K := sfSynthesizedController_domain hRange
  have hrange_K := sfSynthesizedController_range_le_domain (θu := θu) hker
  have hdom : (θx.pcomp (sfSynthesizedController θx θu)).domain = θu.domain := by
    ext h
    rw [LinearPMap.mem_pcomp_domain]
    refine ⟨fun ⟨hh, _⟩ ↦ hdom_K ▸ hh, fun hh ↦ ?_⟩
    have hhK : h ∈ (sfSynthesizedController θx θu).domain := hdom_K.symm ▸ hh
    exact ⟨hhK, hrange_K (LinearPMap.apply_mem_range _ ⟨h, hhK⟩)⟩
  refine LinearPMap.ext hdom fun h hh₁ hh₂ ↦ ?_
  have hhK : h ∈ (sfSynthesizedController θx θu).domain := hdom_K.symm ▸ hh₂
  have hKh_dom : sfSynthesizedController θx θu ⟨h, hhK⟩ ∈ θx.domain :=
    hrange_K (LinearPMap.apply_mem_range _ ⟨h, hhK⟩)
  have hθuh : θu ⟨h, hh₂⟩ ∈ θx.inverse.domain :=
    hRange (LinearPMap.apply_mem_range θu ⟨h, hh₂⟩)
  have hKval : sfSynthesizedController θx θu ⟨h, hhK⟩ = θx.inverse ⟨θu ⟨h, hh₂⟩, hθuh⟩ :=
    LinearPMap.pcomp_apply_mk hh₂ hθuh
  have hsub : (⟨sfSynthesizedController θx θu ⟨h, hhK⟩, hKh_dom⟩ : θx.domain) =
      ⟨θx.inverse ⟨θu ⟨h, hh₂⟩, hθuh⟩, hKval ▸ hKh_dom⟩ := Subtype.ext hKval
  rw [LinearPMap.pcomp_apply_mk hhK hKh_dom, hsub]
  exact apply_inverse_of_ker_eq_bot hker ⟨θu ⟨h, hh₂⟩, hθuh⟩ (hKval ▸ hKh_dom)

end SynthesizedController

section ConverseTheorems

variable {T : ℕ} {X U : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U}
  {θx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X} {θu : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X}

/-- When `(θx, θu)` are upper block-triangular, satisfy `SatisfiesSLPSF A B θx θu`, and satisfy
`θx.domain = horizonJointDomain T A B`, `θx.range ≤ horizonJointDomain T A B`, and
`θu.range ≤ θx.inverse.domain`, `sfSynthesizedController θx θu` is upper block-triangular. -/
theorem isUpperBlockTriangular_sfSynthesizedController (hθx : IsUpperBlockTriangular θx)
    (hθu : IsUpperBlockTriangular θu) (hSLP : SatisfiesSLPSF A B θx θu)
    (hDom : θx.domain = horizonJointDomain T A B)
    (hθxRange : θx.range ≤ horizonJointDomain T A B) (hRange : θu.range ≤ θx.inverse.domain) :
    IsUpperBlockTriangular (sfSynthesizedController θx θu) := by
  rw [sfSynthesizedController_def]
  exact (hθx.inverse (hasIdentityDiag_of_slp_of_domain_eq hθx hθu hSLP hDom)
    (hDom.symm ▸ hθxRange)).pcomp_of_range_le hθu hRange

/-- Any trajectory `(x, u)` satisfying `CLMStateFeedbackTraj wx x u θx θu` for operators
`(θx, θu)` satisfying `SatisfiesSLPSF A B θx θu` solves `FullHorizonStateDynamics A B wx x u`. -/
theorem fullHorizonStateDynamics_of_slp (hSLP : SatisfiesSLPSF A B θx θu)
    {wx x : HorizonSpace T X} {u : HorizonSpace T U} (hTraj : CLMStateFeedbackTraj wx x u θx θu) :
    FullHorizonStateDynamics A B wx x u := by
  rw [fullHorizonStateDynamics_def]
  intro fHat
  have hf0 := hSLP.jointDomain_le fHat.2
  have hfA := hSLP.shiftA_range_le (LinearPMap.apply_mem_range _ ⟨fHat.1, fHat.2.1⟩)
  have hfB := hSLP.shiftB_range_le (LinearPMap.apply_mem_range _ ⟨fHat.1, fHat.2.2⟩)
  have hslp := hSLP.inner_eq wx fHat hf0 hfA hfB
  rwa [← hTraj.1 ⟨fHat.1, hf0⟩, ← hTraj.1 ⟨horizonShiftOp T A ⟨fHat.1, fHat.2.1⟩, hfA⟩,
    ← hTraj.2 ⟨horizonShiftOp T B ⟨fHat.1, fHat.2.2⟩, hfB⟩] at hslp

/-- Whenever `θx.ker = ⊥` and `θu.range ≤ θx.inverse.domain`, any trajectory `(x, u)` satisfying
`CLMStateFeedbackTraj wx x u θx θu` satisfies `FullHorizonFeedback (sfSynthesizedController θx θu)
u x`. -/
theorem fullHorizonFeedback_sfSynthesizedController_of_ker_eq_bot (hker : θx.ker = ⊥)
    (hRange : θu.range ≤ θx.inverse.domain) {wx x : HorizonSpace T X} {u : HorizonSpace T U}
    (hTraj : CLMStateFeedbackTraj wx x u θx θu) :
    FullHorizonFeedback (sfSynthesizedController θx θu) u x := by
  rw [fullHorizonFeedback_def]
  intro h
  have hh_u : h.1 ∈ θu.domain := sfSynthesizedController_domain hRange ▸ h.2
  have hKh_dom : sfSynthesizedController θx θu h ∈ θx.domain :=
    sfSynthesizedController_range_le_domain hker (LinearPMap.apply_mem_range _ h)
  have hpcomp := pcomp_sfSynthesizedController_eq hker hRange
  have hh_p : h.1 ∈ (θx.pcomp (sfSynthesizedController θx θu)).domain :=
    (congrArg LinearPMap.domain hpcomp).symm ▸ hh_u
  have hrec : θx ⟨sfSynthesizedController θx θu h, hKh_dom⟩ = θu ⟨h.1, hh_u⟩ :=
    (LinearPMap.pcomp_apply_mk (hx := hh_p) h.2 hKh_dom).symm.trans
      (LinearPMap.dExt_iff.mp hpcomp |>.2 (x := ⟨h.1, hh_p⟩) (y := ⟨h.1, hh_u⟩) rfl)
  rw [hTraj.2 ⟨h.1, hh_u⟩, hTraj.1 ⟨sfSynthesizedController θx θu h, hKh_dom⟩, hrec]

/-- General converse SLP-SF controller synthesis: for any injective `θx` (`θx.ker = ⊥`) and `θu`
satisfying `SatisfiesSLPSF A B θx θu` and `θu.range ≤ θx.inverse.domain`, the synthesized
controller `Kx := sfSynthesizedController θx θu` has domain `θu.domain`, range contained in
`θx.domain`, satisfies `θx.pcomp Kx = θu`, and renders every closed-loop trajectory `(x, u)` a
solution of both `FullHorizonStateDynamics A B wx x u` and `FullHorizonFeedback Kx u x`. -/
theorem closed_loop_of_slp_state_feedback_of_ker_eq_bot (hker : θx.ker = ⊥)
    (hSLP : SatisfiesSLPSF A B θx θu) (hRange : θu.range ≤ θx.inverse.domain) :
    let Kx := sfSynthesizedController θx θu
    Kx.domain = θu.domain ∧ Kx.range ≤ θx.domain ∧ (horizonShiftOp T B).range ≤ Kx.domain ∧
      θx.pcomp Kx = θu ∧
      ∀ (wx x : HorizonSpace T X) (u : HorizonSpace T U),
        CLMStateFeedbackTraj wx x u θx θu →
        FullHorizonStateDynamics A B wx x u ∧ FullHorizonFeedback Kx u x :=
  ⟨sfSynthesizedController_domain hRange, sfSynthesizedController_range_le_domain hker,
    by rw [sfSynthesizedController_domain hRange]; exact hSLP.shiftB_range_le,
    pcomp_sfSynthesizedController_eq hker hRange,
    fun _ _ _ hTraj ↦ ⟨fullHorizonStateDynamics_of_slp hSLP hTraj,
      fullHorizonFeedback_sfSynthesizedController_of_ker_eq_bot hker hRange hTraj⟩⟩

/-- Converse state-feedback System Level Parameterization for causal upper block-triangular
closed-loop maps on `horizonJointDomain T A B`: `HasIdentityDiag θx` and `θx.ker = ⊥` hold
automatically, and `Kx := sfSynthesizedController θx θu` has domain `θu.domain`, range in
`horizonJointDomain T A B`, is causal whenever `θx.range ≤ horizonJointDomain T A B`, and yields
closed-loop weak dynamics and feedback for every trajectory satisfying `CLMStateFeedbackTraj`. -/
theorem closed_loop_of_slp_state_feedback (hθx : IsUpperBlockTriangular θx)
    (hθu : IsUpperBlockTriangular θu) (hSLP : SatisfiesSLPSF A B θx θu)
    (hDom : θx.domain = horizonJointDomain T A B) (hRange : θu.range ≤ θx.inverse.domain) :
    let Kx := sfSynthesizedController θx θu
    HasIdentityDiag θx ∧ θx.ker = ⊥ ∧ Kx.domain = θu.domain ∧
      Kx.range ≤ horizonJointDomain T A B ∧
      (θx.range ≤ horizonJointDomain T A B → IsUpperBlockTriangular Kx) ∧
      ∀ (wx x : HorizonSpace T X) (u : HorizonSpace T U),
        CLMStateFeedbackTraj wx x u θx θu →
        FullHorizonStateDynamics A B wx x u ∧ FullHorizonFeedback Kx u x := by
  have hdiag := hasIdentityDiag_of_slp_of_domain_eq hθx hθu hSLP hDom
  have hker := hθx.ker_eq_bot hdiag
  exact ⟨hdiag, hker, sfSynthesizedController_domain hRange,
    sfSynthesizedController_range_le_jointDomain hker hDom,
    fun hθxRange ↦ isUpperBlockTriangular_sfSynthesizedController hθx hθu hSLP hDom hθxRange hRange,
    fun _ _ _ hTraj ↦ ⟨fullHorizonStateDynamics_of_slp hSLP hTraj,
      fullHorizonFeedback_sfSynthesizedController_of_ker_eq_bot hker hRange hTraj⟩⟩

/-- Converse state-feedback System Level Parameterization for causal upper block-triangular
closed-loop maps with arbitrary `θx.domain` when `A.domain ⊓ B.domain` is dense in `X` and each
diagonal block `blockEntry θx t t` is continuous on its domain. -/
theorem closed_loop_of_slp_state_feedback_of_dense (hθx : IsUpperBlockTriangular θx)
    (hθu : IsUpperBlockTriangular θu) (hSLP : SatisfiesSLPSF A B θx θu)
    (hDense : Dense ((A.domain ⊓ B.domain : Submodule ℝ X) : Set X))
    (hCont : ∀ t : Fin (T + 1), Continuous (blockEntry θx t t))
    (hRange : θu.range ≤ θx.inverse.domain) :
    let Kx := sfSynthesizedController θx θu
    HasIdentityDiag θx ∧ θx.ker = ⊥ ∧ Kx.domain = θu.domain ∧ Kx.range ≤ θx.domain ∧
      ∀ (wx x : HorizonSpace T X) (u : HorizonSpace T U),
        CLMStateFeedbackTraj wx x u θx θu →
        FullHorizonStateDynamics A B wx x u ∧ FullHorizonFeedback Kx u x := by
  have hdiag := hasIdentityDiag_of_slp_of_dense_of_continuous hθx hθu hSLP hDense hCont
  have hker := hθx.ker_eq_bot hdiag
  exact ⟨hdiag, hker, sfSynthesizedController_domain hRange,
    sfSynthesizedController_range_le_domain hker,
    fun _ _ _ hTraj ↦ ⟨fullHorizonStateDynamics_of_slp hSLP hTraj,
      fullHorizonFeedback_sfSynthesizedController_of_ker_eq_bot hker hRange hTraj⟩⟩

/-- Two-way closed-loop trajectory equivalence: under the causal domain/range hypotheses on `Kx`,
`(x, u)` satisfies the weak closed-loop dynamics and feedback with `Kx` if and only if `(x, u)`
satisfies `CLMStateFeedbackTraj wx x u (sfClosedLoopState A B Kx) (sfClosedLoopInput A B Kx)`. -/
theorem closedLoopDynamics_iff_clmStateFeedbackTraj
    {Kx : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X} (hKx : IsUpperBlockTriangular Kx)
    (hA : (horizonShiftOp T A).range ≤ horizonJointDomain T A B)
    (hB : (horizonShiftOp T B).range ≤ Kx.domain)
    (hKxRange : Kx.range ≤ horizonJointDomain T A B)
    (wx x : HorizonSpace T X) (u : HorizonSpace T U) :
    (FullHorizonStateDynamics A B wx x u ∧ FullHorizonFeedback Kx u x) ↔
      CLMStateFeedbackTraj wx x u (sfClosedLoopState A B Kx) (sfClosedLoopInput A B Kx) := by
  refine ⟨fun ⟨hdyn, hfb⟩ ↦ clmStateFeedbackTraj_sfClosedLoop hKx hA hB hKxRange hdyn hfb,
    fun hTraj ↦ ?_⟩
  have hfb := fullHorizonFeedback_sfSynthesizedController_of_ker_eq_bot
    (sfClosedLoopState_ker_eq_bot hKx hA hB hKxRange)
    (sfClosedLoopInput_range_le_inverse_domain (A := A) hKx hB) hTraj
  rw [sfSynthesizedController_def,
    sfClosedLoop_inverse_pcomp_eq_controller hKx hA hB hKxRange] at hfb
  exact ⟨fullHorizonStateDynamics_of_slp (satisfiesSLPSF_sfClosedLoop hKx hA hB hKxRange) hTraj,
    hfb⟩

end ConverseTheorems

end ConverseSLPSF

/-! ### Source discrepancy counterexample and infinite-dimensional non-vacuity witness -/

section CounterexampleAndWitness

/-- Counterexample on `X = U = EuclideanSpace ℝ (Fin 2)` at horizon `T = 2`: there exist partial
linear operators `A, B`, causal zero controller `Kx = upperBlockTriangularOp 2 (fun _ _ ↦ 0)` with
`Kx.domain = ⊤`, and trajectories `wx = 0`, `x`, `u = 0` satisfying `(horizonShiftOp 2 A).range ≤
Kx.domain`, `(horizonShiftOp 2 B).range ≤ Kx.domain`, `Kx.range ≤ horizonJointDomain 2 A B`,
`FullHorizonStateDynamics A B wx x u`, and `FullHorizonFeedback Kx u x`, while
`¬ (horizonShiftOp 2 A).range ≤ horizonJointDomain 2 A B` and no closed-loop maps `(θx, θu)`
satisfy `SatisfiesSLPSF A B θx θu` and `CLMStateFeedbackTraj wx x u θx θu`. -/
theorem not_exists_slp_of_literal_range_le_controller_domain :
    ∃ (A B : EuclideanSpace ℝ (Fin 2) →ₗ.[ℝ] EuclideanSpace ℝ (Fin 2))
      (Kx : HorizonSpace 2 (EuclideanSpace ℝ (Fin 2)) →ₗ.[ℝ]
        HorizonSpace 2 (EuclideanSpace ℝ (Fin 2)))
      (wx x u : HorizonSpace 2 (EuclideanSpace ℝ (Fin 2))),
      Kx = upperBlockTriangularOp 2 (fun _ _ ↦ 0) ∧ IsUpperBlockTriangular Kx ∧
        (horizonShiftOp 2 A).range ≤ Kx.domain ∧ (horizonShiftOp 2 B).range ≤ Kx.domain ∧
        Kx.range ≤ horizonJointDomain 2 A B ∧
        ¬ (horizonShiftOp 2 A).range ≤ horizonJointDomain 2 A B ∧
        FullHorizonStateDynamics A B wx x u ∧ FullHorizonFeedback Kx u x ∧
        ¬ ∃ (θx θu : HorizonSpace 2 (EuclideanSpace ℝ (Fin 2)) →ₗ.[ℝ]
            HorizonSpace 2 (EuclideanSpace ℝ (Fin 2))),
          SatisfiesSLPSF A B θx θu ∧ CLMStateFeedbackTraj wx x u θx θu := by
  let E := EuclideanSpace ℝ (Fin 2)
  let e₀ : E := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : E := EuclideanSpace.single 1 (1 : ℝ)
  let proj₀ : E →ₗ[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap
  let proj₁ : E →ₗ[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap
  let D₁ : Submodule ℝ E := LinearMap.ker proj₁
  let A_lin : E →ₗ[ℝ] E := LinearMap.smulRight proj₀ e₁
  let A : E →ₗ.[ℝ] E := A_lin.toPMap D₁
  let B : E →ₗ.[ℝ] E := 0
  let Kx : HorizonSpace 2 E →ₗ.[ℝ] HorizonSpace 2 E := upperBlockTriangularOp 2 (fun _ _ ↦ 0)
  let x : HorizonSpace 2 E := WithLp.toLp 2 ![0, e₁, e₀]
  have he₀_D₁ : e₀ ∈ D₁ := by change e₀ 1 = 0; simp [e₀]
  have he₁_not_D₁ : e₁ ∉ D₁ := by change e₁ 1 ≠ 0; simp [e₁]
  have hKx_dom : Kx.domain = ⊤ := by ext; simp [Kx]
  have hKx_zero : ∀ h : Kx.domain, Kx h = 0 := fun h ↦ by ext s; simp [Kx]
  have hKx_range : Kx.range ≤ horizonJointDomain 2 A B := by
    intro y hy
    rcases LinearPMap.mem_range.mp hy with ⟨h, rfl⟩
    rw [hKx_zero h]; exact (horizonJointDomain 2 A B).zero_mem
  have hfHat_mem : horizonSingle 2 2 e₀ ∈ horizonJointDomain 2 A B := by
    rw [mem_horizonJointDomain]; intro t
    refine ⟨?_, Submodule.mem_top⟩
    fin_cases t
    · change (horizonSingle 2 2 e₀ 1) ∈ A.domain
      rw [horizonSingle_apply_of_ne (by decide : (1 : Fin 3) ≠ 2)]; exact D₁.zero_mem
    · change (horizonSingle 2 2 e₀ 2) 1 = 0; rw [horizonSingle_apply_same]; exact he₀_D₁
  refine ⟨A, B, Kx, 0, x, 0, rfl, isUpperBlockTriangular_upperBlockTriangularOp _,
    by rw [hKx_dom]; exact le_top, by rw [hKx_dom]; exact le_top, hKx_range, ?_, ?_, ?_, ?_⟩
  · intro hA_le
    have hslot1 := (mem_horizonJointDomain.mp
      (hA_le (LinearPMap.apply_mem_range _ ⟨horizonSingle 2 2 e₀, hfHat_mem.1⟩))) 0 |>.1
    have hval1 : horizonShiftOp 2 A ⟨horizonSingle 2 2 e₀, hfHat_mem.1⟩ 1 = e₁ := by
      have hcs : ((1 : Fin 2).castSucc : Fin 3) = 1 := rfl
      rw [← hcs, horizonShiftOp_apply_castSucc]
      change A_lin (horizonSingle 2 2 e₀ 2) = e₁
      rw [horizonSingle_apply_same]
      change (e₀ 0) • e₁ = e₁
      simp [e₀]
    rw [show ((0 : Fin 2).succ : Fin 3) = 1 from rfl, hval1] at hslot1
    exact he₁_not_D₁ hslot1
  · rw [fullHorizonStateDynamics_def]; intro f
    have hf1 : f.1 1 1 = 0 := (mem_horizonJointDomain.mp f.2) 0 |>.1
    have hlhs : ⟪x, f.1⟫_ℝ = f.1 2 0 := by
      rw [horizonSpace_inner_apply, Fin.sum_univ_three]
      change ⟪(0 : E), f.1 0⟫_ℝ + ⟪e₁, f.1 1⟫_ℝ + ⟪e₀, f.1 2⟫_ℝ = f.1 2 0
      rw [inner_zero_left, PiLp.inner_apply, Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_two]
      simp [e₀, e₁, hf1]
    have hrhs : ⟪x, horizonShiftOp 2 A ⟨f.1, f.2.1⟩⟫_ℝ = f.1 2 0 := by
      rw [inner_horizonShiftOp, Fin.sum_univ_two]
      change ⟪(0 : E), A ⟨f.1 1, _⟩⟫_ℝ + ⟪e₁, (f.1 2 0) • e₁⟫_ℝ = f.1 2 0
      rw [inner_zero_left, zero_add, inner_smul_right, PiLp.inner_apply, Fin.sum_univ_two]
      simp [e₁]
    rw [hlhs, hrhs, inner_zero_left, inner_zero_left, add_zero, add_zero]
  · rw [fullHorizonFeedback_def]; intro h; rw [hKx_zero h, inner_zero_right, inner_zero_left]
  · rintro ⟨θx, _, hSLP, hTraj⟩
    have hfθ := hSLP.jointDomain_le hfHat_mem
    have h0 := hTraj.1 ⟨horizonSingle 2 2 e₀, hfθ⟩
    rw [inner_zero_left, inner_horizonSingle_right] at h0
    change ⟪e₀, e₀⟫_ℝ = 0 at h0
    rw [PiLp.inner_apply, Fin.sum_univ_two] at h0
    simp [e₀] at h0

/-- The sequence space `lp (fun _ : ℕ ↦ ℝ) 2` ($\ell^2(\mathbb{N})$) is infinite-dimensional over
`ℝ`. -/
theorem not_finiteDimensional_lp_nat_two : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  have hli : LinearIndependent ℝ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)) := by
    rw [linearIndependent_iff']; intro s g hsum i hi
    have heval := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (f : ℕ → ℝ) i) hsum
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
      lp.coeFn_single, smul_eq_mul, lp.coeFn_zero, Pi.zero_apply] at heval
    rw [Finset.sum_eq_single i] at heval
    · simpa using heval
    · intro j _ hji; rw [Pi.single_eq_of_ne hji.symm, mul_zero]
    · exact fun hnot ↦ absurd hi hnot
  exact fun hfd ↦ Infinite.not_finite hli.finite

private def lpLeftShiftCLM : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨fun n ↦ f (n + 1), by
          change Memℓp (fun n : ℕ ↦ f (n + 1)) 2
          rw [memℓp_gen_iff (by norm_num)]
          exact (_root_.summable_nat_add_iff 1).mpr ((lp.memℓp f).summable (by norm_num))⟩
      map_add' := fun _ _ ↦ lp.ext rfl
      map_smul' := fun _ _ ↦ lp.ext rfl }
    1 fun f ↦ by
      have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      rw [one_mul, ← Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg f) hp,
        lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp,
        ← ((lp.memℓp f).summable hp).sum_add_tsum_nat_add 1]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- Infinite-dimensional non-vacuity witness on $\ell^2(\mathbb{N}) = \mathrm{lp}(\mathbb{N}, 2)$
at horizon `T = 1`: there exist non-zero unilateral shift dynamics `A`, non-zero actuation `B`,
non-zero causal controller `Kx`, causal closed-loop maps `(θx, θu)`, and non-zero disturbance,
state, and input trajectories `(wx, x, u)` jointly satisfying all hypotheses and conclusions of
both forward and converse SLP-SF theorems. -/
theorem exists_infiniteDim_slp_state_feedback_witness :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    ¬ FiniteDimensional ℝ H ∧
      ∃ (A B : H →ₗ.[ℝ] H) (Kx θx θu : HorizonSpace 1 H →ₗ.[ℝ] HorizonSpace 1 H)
        (wx x u : HorizonSpace 1 H),
        A ≠ 0 ∧ B ≠ 0 ∧ Kx ≠ 0 ∧ θx ≠ 0 ∧ θu ≠ 0 ∧ wx ≠ 0 ∧ x ≠ 0 ∧ u ≠ 0 ∧
          IsUpperBlockTriangular Kx ∧
          (horizonShiftOp 1 A).range ≤ horizonJointDomain 1 A B ∧
          (horizonShiftOp 1 B).range ≤ Kx.domain ∧ Kx.range ≤ horizonJointDomain 1 A B ∧
          IsUpperBlockTriangular θx ∧ IsUpperBlockTriangular θu ∧
          HasIdentityDiag θx ∧ θx.ker = ⊥ ∧
          θx.domain = horizonJointDomain 1 A B ∧ θx.range ≤ horizonJointDomain 1 A B ∧
          θu.domain = Kx.domain ∧ θu.range ≤ θx.inverse.domain ∧
          SatisfiesSLPSF A B θx θu ∧ sfSynthesizedController θx θu = Kx ∧
          FullHorizonStateDynamics A B wx x u ∧ FullHorizonFeedback Kx u x ∧
          CLMStateFeedbackTraj wx x u θx θu := by
  refine ⟨not_finiteDimensional_lp_nat_two, ?_⟩
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  let e₀ : H := lp.single 2 0 (1 : ℝ)
  let e₁ : H := lp.single 2 1 (1 : ℝ)
  let A_clm : H →L[ℝ] H := lpLeftShiftCLM
  let B_clm : H →L[ℝ] H := ContinuousLinearMap.id ℝ H
  let A : H →ₗ.[ℝ] H := A_clm.toLinearMap.toPMap ⊤
  let B : H →ₗ.[ℝ] H := B_clm.toLinearMap.toPMap ⊤
  let kgain : H →L[ℝ] H := (- (1 / 2 : ℝ)) • ContinuousLinearMap.id ℝ H
  let K_fam : Fin 2 → Fin 2 → (H →ₗ.[ℝ] H) := fun _ _ ↦ kgain.toLinearMap.toPMap ⊤
  let Kx : HorizonSpace 1 H →ₗ.[ℝ] HorizonSpace 1 H := upperBlockTriangularOp 1 K_fam
  have hJoint_top : horizonJointDomain 1 A B = ⊤ := by ext; simp [A, B]
  have hKx_top : Kx.domain = ⊤ := by ext; simp [Kx, K_fam]
  have hKx_tri : IsUpperBlockTriangular Kx := isUpperBlockTriangular_upperBlockTriangularOp K_fam
  have hA_le : (horizonShiftOp 1 A).range ≤ horizonJointDomain 1 A B := hJoint_top ▸ le_top
  have hB_le : (horizonShiftOp 1 B).range ≤ Kx.domain := hKx_top ▸ le_top
  have hKx_range : Kx.range ≤ horizonJointDomain 1 A B := hJoint_top ▸ le_top
  let θx := sfClosedLoopState A B Kx
  let θu := sfClosedLoopInput A B Kx
  let u₀ : H := kgain.adjoint e₀
  let x₁ : H := A_clm.adjoint e₀ + B_clm.adjoint u₀
  let u₁ : H := kgain.adjoint e₀ + kgain.adjoint x₁
  let x : HorizonSpace 1 H := WithLp.toLp 2 ![e₀, x₁]
  let u : HorizonSpace 1 H := WithLp.toLp 2 ![u₀, u₁]
  let wx : HorizonSpace 1 H := packDisturbance e₀ (0 : Fin 1 → H)
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    have := congrArg (fun f : H ↦ (f : ℕ → ℝ) 0) h0; simp [e₀] at this
  have hdyn : FullHorizonStateDynamics A B wx x u := by
    rw [← weakStateDynamics_iff_fullHorizonStateDynamics]
    refine ⟨StrongStateDynamics.weakStateDynamics (by simp [A]) (by simp [B]) fun t ↦ ?_, rfl⟩
    rw [toPMap_top_adjoint_eq, toPMap_top_adjoint_eq]
    refine ⟨Submodule.mem_top, Submodule.mem_top, ?_⟩
    fin_cases t
    exact (add_zero x₁).symm
  have hfb : FullHorizonFeedback Kx u x := by
    rw [fullHorizonFeedback_def]; intro h
    rw [horizonSpace_inner_apply, Fin.sum_univ_two, horizonSpace_inner_apply, Fin.sum_univ_two]
    have hs0 : Kx h 0 = kgain (h.1 0) + kgain (h.1 1) := by
      rw [upperBlockTriangularOp_apply]
      have hat : (Finset.Ici (0 : Fin 2)).attach =
          {⟨0, Finset.mem_Ici.mpr le_rfl⟩, ⟨1, Finset.mem_Ici.mpr (by decide)⟩} := by decide
      rw [hat, Finset.sum_pair (by decide)]; rfl
    have hs1 : Kx h 1 = kgain (h.1 1) := by
      rw [upperBlockTriangularOp_apply]
      have hat : (Finset.Ici (1 : Fin 2)).attach = {⟨1, Finset.mem_Ici.mpr le_rfl⟩} := by decide
      rw [hat, Finset.sum_singleton]; rfl
    rw [hs0, hs1]
    change ⟪u₀, h.1 0⟫_ℝ + ⟪kgain.adjoint e₀ + kgain.adjoint x₁, h.1 1⟫_ℝ =
      ⟪e₀, kgain (h.1 0) + kgain (h.1 1)⟫_ℝ + ⟪x₁, kgain (h.1 1)⟫_ℝ
    rw [inner_add_left, inner_add_right, ContinuousLinearMap.adjoint_inner_left kgain (h.1 0) e₀,
      ContinuousLinearMap.adjoint_inner_left kgain (h.1 1) e₀,
      ContinuousLinearMap.adjoint_inner_left kgain (h.1 1) x₁]
    ring
  have hTraj := clmStateFeedbackTraj_sfClosedLoop hKx_tri hA_le hB_le hKx_range hdyn hfb
  have hA_ne : A ≠ 0 := fun h0 ↦ by
    have heq : A ⟨e₁, Submodule.mem_top⟩ = (0 : H →ₗ.[ℝ] H) ⟨e₁, Submodule.mem_top⟩ :=
      LinearPMap.dExt_iff.mp h0 |>.2 rfl
    have hval := congrArg (fun f : H ↦ (f : ℕ → ℝ) 0) heq
    simp [A, A_clm, lpLeftShiftCLM, e₁] at hval
  have hB_ne : B ≠ 0 := fun h0 ↦ he₀_ne <| by
    simpa [B, B_clm] using
      (LinearPMap.dExt_iff.mp h0 |>.2 (x := ⟨e₀, Submodule.mem_top⟩) (y := ⟨e₀, Submodule.mem_top⟩)
        rfl)
  have hKx_ne : Kx ≠ 0 := fun h0 ↦ by
    have hs_mem : horizonSingle 1 0 e₀ ∈ Kx.domain := hKx_top ▸ Submodule.mem_top
    have heq : Kx ⟨horizonSingle 1 0 e₀, hs_mem⟩ =
        (0 : HorizonSpace 1 H →ₗ.[ℝ] HorizonSpace 1 H) ⟨horizonSingle 1 0 e₀, Submodule.mem_top⟩ :=
      LinearPMap.dExt_iff.mp h0 |>.2 rfl
    have h0_at : Kx ⟨horizonSingle 1 0 e₀, hs_mem⟩ 0 = 0 :=
      congrArg (fun f : HorizonSpace 1 H ↦ f 0) heq
    have hk0 : Kx ⟨horizonSingle 1 0 e₀, hs_mem⟩ 0 = (- (1 / 2 : ℝ)) • e₀ := by
      simpa [Kx, K_fam, kgain] using
        upperBlockTriangularOp_apply_single_of_le K_fam (le_rfl : (0 : Fin 2) ≤ 0) hs_mem
    rw [hk0] at h0_at
    exact absurd h0_at (smul_ne_zero (by norm_num) he₀_ne)
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have hu0_zero : u₀ = 0 := congrArg (fun f : HorizonSpace 1 H ↦ f 0) h0
    have hpair := ContinuousLinearMap.adjoint_inner_left kgain e₀ e₀
    change ⟪u₀, e₀⟫_ℝ = ⟪e₀, (- (1 / 2 : ℝ)) • e₀⟫_ℝ at hpair
    rw [hu0_zero, inner_zero_left, inner_smul_right, real_inner_self_eq_norm_sq] at hpair
    exact absurd hpair.symm
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 (norm_ne_zero_iff.mpr he₀_ne)))
  have hθx_ne : θx ≠ 0 := fun h0 ↦ by
    have hmem : horizonSingle 1 0 e₀ ∈ θx.domain := by
      rw [sfClosedLoopState_domain hKx_tri hA_le hB_le hKx_range]
      exact horizonSingle_zero_mem_horizonJointDomain A B e₀
    have heq : θx ⟨horizonSingle 1 0 e₀, hmem⟩ =
        (0 : HorizonSpace 1 H →ₗ.[ℝ] HorizonSpace 1 H) ⟨horizonSingle 1 0 e₀, Submodule.mem_top⟩ :=
      LinearPMap.dExt_iff.mp h0 |>.2 rfl
    have h1 := hasIdentityDiag_sfClosedLoopState hKx_tri hA_le hB_le hKx_range 0 e₀ hmem
    rw [heq] at h1; exact he₀_ne h1.symm
  have hθu_ne : θu ≠ 0 := fun h0 ↦ hKx_ne <| by
    have hrec := sfClosedLoop_inverse_pcomp_eq_controller hKx_tri hA_le hB_le hKx_range
    change θx.inverse.pcomp θu = Kx at hrec
    rw [h0, LinearPMap.pcomp_zero] at hrec; exact hrec.symm
  refine ⟨A, B, Kx, θx, θu, wx, x, u, hA_ne, hB_ne, hKx_ne, hθx_ne, hθu_ne,
    fun h0 ↦ he₀_ne (congrArg (fun f : HorizonSpace 1 H ↦ f 0) h0),
    fun h0 ↦ he₀_ne (congrArg (fun f : HorizonSpace 1 H ↦ f 0) h0),
    hu_ne, hKx_tri, hA_le, hB_le, hKx_range,
    isUpperBlockTriangular_sfClosedLoopState hKx_tri hA_le hB_le hKx_range,
    isUpperBlockTriangular_sfClosedLoopInput hKx_tri hA_le hB_le hKx_range,
    hasIdentityDiag_sfClosedLoopState hKx_tri hA_le hB_le hKx_range,
    sfClosedLoopState_ker_eq_bot hKx_tri hA_le hB_le hKx_range,
    sfClosedLoopState_domain hKx_tri hA_le hB_le hKx_range,
    by rw [sfClosedLoopState_range hKx_tri hB_le],
    sfClosedLoopInput_domain hKx_tri hA_le hB_le hKx_range,
    sfClosedLoopInput_range_le_inverse_domain hKx_tri hB_le,
    satisfiesSLPSF_sfClosedLoop hKx_tri hA_le hB_le hKx_range,
    sfClosedLoop_inverse_pcomp_eq_controller hKx_tri hA_le hB_le hKx_range,
    hdyn, hfb, hTraj⟩

end CounterexampleAndWitness

end
end Papers.arxiv_2410_02658
