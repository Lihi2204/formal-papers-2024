module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanghui Lan, Tianjiao Li,
   "Auto-conditioned primal-dual hybrid gradient method and alternating direction method of
   multipliers", arXiv:2410.01979v1, https://arxiv.org/abs/2410.01979. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01979.AveragingAndStepsize
public import Papers.arxiv_2410_01979.Basic

import Papers.arxiv_2410_01979.Proximal

/-!
# Auto-Conditioned Primal-Dual Hybrid Gradient Method (AC-PDHG)

Formalization under standard Lean axioms of the auto-conditioned primal-dual hybrid gradient
method (AC-PDHG) for bilinear saddle-point problems on real Hilbert spaces from Section 2.1 of Lan
and Li (`arXiv:2410.01979v1`; Section 2.2 linearly constrained results and the guess-and-check
procedure live in `PDHGLinearConstrained.lean`, and compiled-source discrepancy counterexamples
live in `Errata.lean`):

1. **Trajectory predicate and constructive rollouts**: `IsAcPdhgTraj`, prescribed-parameter
   existence and uniqueness (`acPdhg_existsUnique_traj`), and closed-loop mutually recursive
   adaptive existence and uniqueness (`acPdhg_existsUnique_adaptive_traj`).
2. **Dual three-point inequality and initial dual Lipschitz bound**: `acPdhg_dual_three_point` and
   `acPdhg_norm_dual_step_one_le`.
3. **Stepsize conditions and ergodic gap recurrence**: `acPdhgDelta`, `IsAcPdhgStepCond` (with
   division-form equivalence `isAcPdhgStepCond_iff_div`), and `acPdhg_ergodic_gap_recurrence`.
4. **Main primal-dual gap bounds**: `acPdhgDelta_two_le`, `acPdhgDelta_ge_three_le`,
   `acPdhg_main_gap_bound_sharp`, and `acPdhg_main_gap_bound`.
5. **Line-search-free adaptive stepsize policy**: running operator-norm bound `acPdhgMaxOpEst`,
   inductive stepsize lower bound `acPdhg_adaptive_eta_lower_bound`, adaptive gap bound
   `acPdhg_adaptive_gap_bound`, bounded-domain ergodic rate `acPdhg_bounded_primal_dual_gap` and
   `acPdhg_bounded_saddle_gap_complexity`, and unbounded-domain perturbed saddle-gap bounds
   `acPdhg_unbounded_perturbed_gap_bound` and `acPdhg_unbounded_perturbation_norm_bounds`.

## Source correspondence

- AC-PDHG trajectory and subproblems (Algorithm 1): `\label{alg:ac_primal_dual}`,
  `\label{dual_prox-mapping}`.
- Dual three-point lemma (Lemma 2.1): `\label{dual_three-point_lemma}`, `\label{eq_bound_y_1_y_0}`.
- Ergodic gap recurrence (Proposition 2.2): `\label{proposition_1}`, `\label{def_Delta_t}`.
- Main convergence theorem (Theorem 2.3): `\label{main_theorem}`, `\label{bound_delta_2}`.
- Adaptive stepsize corollary, bounded complexity, and unbounded perturbation (Corollary 2.4):
  `\label{main_corollary_2}`,
  `\label{Q_unbounded_feasible_region}`.

## Formalization Notes

See `README.md#formalization-notes` for full details and counterexamples:

1. In `\label{def_tilde_y_k}`, `\widetilde y_k` omits `\mu_d` in the denominator; the proof's
   Jensen step `\label{use_tilde_y_k}` requires `dualTildeIterate` (divided by
   `\mu_d \sum_{t=1}^k \eta_{t+1}`).
2. In `\label{eq:proposition_1}` and `\label{eq_main_theorem}`, the outer weight is written
   `\sum_{t=1}^k \eta_t` whereas the ergodic averages and proof use `shiftedStepSum η k`
   (`\sum_{t=1}^k \eta_{t+1}`).
3. In `\label{eq:corollary_2}`, bounding `(\sum_{t=1}^k \eta_{t+1})^{-1}` above requires the
   bracketed numerator to be nonnegative (`max (...) 0`).
-/

@[expose] public section

open Filter Finset Set Topology
open scoped InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_01979

/-! ### 1. AC-PDHG Trajectory Predicate and Constructive Rollouts -/

section TrajectoryPredicate

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Trajectory predicate for the auto-conditioned primal-dual hybrid gradient method on `X × Y`
with coupling operator `A : E →L[ℝ] F`, dual regularizer center `yTilde₀`, regularization weight
`μ_d`, prox-center weights `β`, primal stepsizes `η`, and dual proximal weights `τ`. -/
def IsAcPdhgTraj (X : Set E) (Y : Set F) (f : E → ℝ) (g : F → ℝ) (A : E →L[ℝ] F)
    (yTilde₀ : F) (μ_d : ℝ) (β η τ : ℕ → ℝ) (x xBar : ℕ → E) (y : ℕ → F) : Prop :=
  (x 0 ∈ X ∧ xBar 0 = x 0 ∧ yTilde₀ ∈ Y) ∧
  (y 0 ∈ Y ∧
    IsMinOn (fun u ↦ ⟪-(A (x 0)), u⟫_ℝ + g u + (μ_d / 2) * ‖yTilde₀ - u‖ ^ 2) Y (y 0)) ∧
  ∀ t ≥ 1,
    (x t ∈ X ∧
      IsMinOn (fun u ↦
        η t * (⟪(ContinuousLinearMap.adjoint A) (y (t - 1)), u⟫_ℝ + f u) +
          (1 / 2) * ‖xBar (t - 1) - u‖ ^ 2) X (x t)) ∧
    xBar t = (1 - β t) • xBar (t - 1) + β t • x t ∧
    (y t ∈ Y ∧
      IsMinOn (fun u ↦
        ⟪-(A (x t)), u⟫_ℝ + g u + (μ_d / 2) * ‖yTilde₀ - u‖ ^ 2 +
          (τ t / 2) * ‖y (t - 1) - u‖ ^ 2) Y (y t))

/-- Defining formula for `IsAcPdhgTraj`. -/
theorem isAcPdhgTraj_def (X : Set E) (Y : Set F) (f : E → ℝ) (g : F → ℝ) (A : E →L[ℝ] F)
    (yTilde₀ : F) (μ_d : ℝ) (β η τ : ℕ → ℝ) (x xBar : ℕ → E) (y : ℕ → F) :
    IsAcPdhgTraj X Y f g A yTilde₀ μ_d β η τ x xBar y =
      ((x 0 ∈ X ∧ xBar 0 = x 0 ∧ yTilde₀ ∈ Y) ∧
        (y 0 ∈ Y ∧
          IsMinOn (fun u ↦ ⟪-(A (x 0)), u⟫_ℝ + g u + (μ_d / 2) * ‖yTilde₀ - u‖ ^ 2) Y (y 0)) ∧
        ∀ t ≥ 1,
          (x t ∈ X ∧
            IsMinOn (fun u ↦
              η t * (⟪(ContinuousLinearMap.adjoint A) (y (t - 1)), u⟫_ℝ + f u) +
                (1 / 2) * ‖xBar (t - 1) - u‖ ^ 2) X (x t)) ∧
          xBar t = (1 - β t) • xBar (t - 1) + β t • x t ∧
          (y t ∈ Y ∧
            IsMinOn (fun u ↦
              ⟪-(A (x t)), u⟫_ℝ + g u + (μ_d / 2) * ‖yTilde₀ - u‖ ^ 2 +
                (τ t / 2) * ‖y (t - 1) - u‖ ^ 2) Y (y t))) := rfl

/-- Unfolding characterization of `IsAcPdhgTraj`. -/
@[simp, grind =]
theorem isAcPdhgTraj_iff {X : Set E} {Y : Set F} {f : E → ℝ} {g : F → ℝ} {A : E →L[ℝ] F}
    {yTilde₀ : F} {μ_d : ℝ} {β η τ : ℕ → ℝ} {x xBar : ℕ → E} {y : ℕ → F} :
    IsAcPdhgTraj X Y f g A yTilde₀ μ_d β η τ x xBar y ↔
      (x 0 ∈ X ∧ xBar 0 = x 0 ∧ yTilde₀ ∈ Y) ∧
      (y 0 ∈ Y ∧
        IsMinOn (fun u ↦ ⟪-(A (x 0)), u⟫_ℝ + g u + (μ_d / 2) * ‖yTilde₀ - u‖ ^ 2) Y (y 0)) ∧
      ∀ t ≥ 1,
        (x t ∈ X ∧
          IsMinOn (fun u ↦
            η t * (⟪(ContinuousLinearMap.adjoint A) (y (t - 1)), u⟫_ℝ + f u) +
              (1 / 2) * ‖xBar (t - 1) - u‖ ^ 2) X (x t)) ∧
        xBar t = (1 - β t) • xBar (t - 1) + β t • x t ∧
        (y t ∈ Y ∧
          IsMinOn (fun u ↦
            ⟪-(A (x t)), u⟫_ℝ + g u + (μ_d / 2) * ‖yTilde₀ - u‖ ^ 2 +
              (τ t / 2) * ‖y (t - 1) - u‖ ^ 2) Y (y t)) := Iff.rfl

namespace IsAcPdhgTraj

variable {X : Set E} {Y : Set F} {f : E → ℝ} {g : F → ℝ} {A : E →L[ℝ] F}
  {yTilde₀ : F} {μ_d : ℝ} {β η τ : ℕ → ℝ} {x xBar : ℕ → E} {y : ℕ → F}

theorem xBar_zero_eq (h : IsAcPdhgTraj X Y f g A yTilde₀ μ_d β η τ x xBar y) : xBar 0 = x 0 :=
  h.1.2.1

theorem yTilde₀_mem (h : IsAcPdhgTraj X Y f g A yTilde₀ μ_d β η τ x xBar y) : yTilde₀ ∈ Y :=
  h.1.2.2

theorem y_zero_isMinOn (h : IsAcPdhgTraj X Y f g A yTilde₀ μ_d β η τ x xBar y) :
    IsMinOn (fun u ↦ ⟪-(A (x 0)), u⟫_ℝ + g u + (μ_d / 2) * ‖yTilde₀ - u‖ ^ 2) Y (y 0) :=
  h.2.1.2

theorem x_isMinOn (h : IsAcPdhgTraj X Y f g A yTilde₀ μ_d β η τ x xBar y) {t : ℕ} (ht : 1 ≤ t) :
    IsMinOn (fun u ↦
      η t * (⟪(ContinuousLinearMap.adjoint A) (y (t - 1)), u⟫_ℝ + f u) +
        (1 / 2) * ‖xBar (t - 1) - u‖ ^ 2) X (x t) := (h.2.2 t ht).1.2

theorem xBar_eq (h : IsAcPdhgTraj X Y f g A yTilde₀ μ_d β η τ x xBar y) {t : ℕ} (ht : 1 ≤ t) :
    xBar t = (1 - β t) • xBar (t - 1) + β t • x t := (h.2.2 t ht).2.1

theorem y_isMinOn (h : IsAcPdhgTraj X Y f g A yTilde₀ μ_d β η τ x xBar y) {t : ℕ} (ht : 1 ≤ t) :
    IsMinOn (fun u ↦
      ⟪-(A (x t)), u⟫_ℝ + g u + (μ_d / 2) * ‖yTilde₀ - u‖ ^ 2 +
        (τ t / 2) * ‖y (t - 1) - u‖ ^ 2) Y (y t) := (h.2.2 t ht).2.2.2

/-- Every primal iterate `x t` belongs to `X`. -/
theorem x_mem (h : IsAcPdhgTraj X Y f g A yTilde₀ μ_d β η τ x xBar y) : ∀ t, x t ∈ X
  | 0 => h.1.1
  | n + 1 => (h.2.2 (n + 1) (Nat.succ_pos n)).1.1

/-- Every dual iterate `y t` belongs to `Y`. -/
theorem y_mem (h : IsAcPdhgTraj X Y f g A yTilde₀ μ_d β η τ x xBar y) : ∀ t, y t ∈ Y
  | 0 => h.2.1.1
  | n + 1 => (h.2.2 (n + 1) (Nat.succ_pos n)).2.2.1

/-- Every prox-center iterate `xBar t` belongs to `X` when `X` is convex and `β t ∈ [0, 1]`. -/
theorem xBar_mem (h : IsAcPdhgTraj X Y f g A yTilde₀ μ_d β η τ x xBar y) (hX : Convex ℝ X)
    (hβ : ∀ t ≥ 1, 0 ≤ β t ∧ β t ≤ 1) : ∀ t, xBar t ∈ X
  | 0 => h.xBar_zero_eq ▸ h.x_mem 0
  | n + 1 => by
    rw [h.xBar_eq (Nat.succ_pos n)]
    obtain ⟨h0, h1⟩ := hβ (n + 1) (Nat.succ_pos n)
    simpa using hX (h.xBar_mem hX hβ n) (h.x_mem (n + 1)) (sub_nonneg.2 h1) h0
      (sub_add_cancel 1 (β (n + 1)))

theorem xBar_one_eq_x_zero (h : IsAcPdhgTraj X Y f g A yTilde₀ μ_d β η τ x xBar y)
    (hβ₁ : β 1 = 0) : xBar 1 = x 0 := by
  rw [h.xBar_eq le_rfl, hβ₁, sub_zero, one_smul, zero_smul, add_zero, h.xBar_zero_eq]

end IsAcPdhgTraj

omit [CompleteSpace E] [CompleteSpace F] in
/-- Canonical prox-center weight schedule `β_t` for AC-PDHG (`0` for `t ≤ 1`, `β₀` for `t ≥ 2`). -/
def acPdhgBeta (β₀ : ℝ) (t : ℕ) : ℝ := if t ≤ 1 then 0 else β₀

omit [CompleteSpace E] [CompleteSpace F] in
/-- Defining formula for `acPdhgBeta`. -/
theorem acPdhgBeta_def (β₀ : ℝ) (t : ℕ) : acPdhgBeta β₀ t = if t ≤ 1 then 0 else β₀ := rfl

omit [CompleteSpace E] [CompleteSpace F] in
@[simp, grind =] theorem acPdhgBeta_one (β₀ : ℝ) : acPdhgBeta β₀ 1 = 0 := rfl

omit [CompleteSpace E] [CompleteSpace F] in
@[simp, grind =]
theorem acPdhgBeta_of_two_le (β₀ : ℝ) {t : ℕ} (ht : 2 ≤ t) : acPdhgBeta β₀ t = β₀ := by
  rw [acPdhgBeta_def, ite_eq_right_iff]; omega

/-- Parameter predicate for the line-search-free adaptive stepsize policy of AC-PDHG, where `(η, τ)`
are generated from the local adjoint operator-norm estimators along the dual trajectory `y`. -/
def IsAcPdhgAdaptiveParam (A : E →L[ℝ] F) (μ_d β₀ α η₁ : ℝ) (β η τ : ℕ → ℝ) (y : ℕ → F) : Prop :=
  0 < μ_d ∧ 0 < β₀ ∧ β₀ ≤ 1 - Real.sqrt 6 / 3 ∧ 0 < α ∧ α ≤ 1 ∧ 0 < η₁ ∧
    β 1 = 0 ∧ (∀ t ≥ 2, β t = β₀) ∧
    η = adaptiveEta μ_d β₀ α η₁ (fun s ↦ (localOpNormEst A (y (s - 1)) (y s)) ^ 2 / μ_d) ∧
    τ = adaptiveTau μ_d β₀ α η₁ (fun s ↦ (localOpNormEst A (y (s - 1)) (y s)) ^ 2 / μ_d)

/-- Defining formula for `IsAcPdhgAdaptiveParam`. -/
theorem isAcPdhgAdaptiveParam_def (A : E →L[ℝ] F) (μ_d β₀ α η₁ : ℝ) (β η τ : ℕ → ℝ) (y : ℕ → F) :
    IsAcPdhgAdaptiveParam A μ_d β₀ α η₁ β η τ y =
      (0 < μ_d ∧ 0 < β₀ ∧ β₀ ≤ 1 - Real.sqrt 6 / 3 ∧ 0 < α ∧ α ≤ 1 ∧ 0 < η₁ ∧
        β 1 = 0 ∧ (∀ t ≥ 2, β t = β₀) ∧
        η = adaptiveEta μ_d β₀ α η₁ (fun s ↦ (localOpNormEst A (y (s - 1)) (y s)) ^ 2 / μ_d) ∧
        τ = adaptiveTau μ_d β₀ α η₁ (fun s ↦ (localOpNormEst A (y (s - 1)) (y s)) ^ 2 / μ_d)) :=
  rfl

/-- Unfolding characterization of `IsAcPdhgAdaptiveParam`. -/
@[simp, grind =]
theorem isAcPdhgAdaptiveParam_iff {A : E →L[ℝ] F} {μ_d β₀ α η₁ : ℝ} {β η τ : ℕ → ℝ} {y : ℕ → F} :
    IsAcPdhgAdaptiveParam A μ_d β₀ α η₁ β η τ y ↔
      0 < μ_d ∧ 0 < β₀ ∧ β₀ ≤ 1 - Real.sqrt 6 / 3 ∧ 0 < α ∧ α ≤ 1 ∧ 0 < η₁ ∧
        β 1 = 0 ∧ (∀ t ≥ 2, β t = β₀) ∧
        η = adaptiveEta μ_d β₀ α η₁ (fun s ↦ (localOpNormEst A (y (s - 1)) (y s)) ^ 2 / μ_d) ∧
        τ = adaptiveTau μ_d β₀ α η₁ (fun s ↦ (localOpNormEst A (y (s - 1)) (y s)) ^ 2 / μ_d) :=
  Iff.rfl

end TrajectoryPredicate

section Rollouts

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private noncomputable def acPdhgPrimalStep {X : Set E} (hXc : IsClosed X) (hXne : X.Nonempty)
    {f : E → ℝ} (hfc : ConvexOn ℝ X f) (hfl : LowerSemicontinuousOn f X) (ηv : ℝ) (v xb : E) : E :=
  (existsUnique_primalProx_isMinOn hXc hXne hfc hfl (le_max_right ηv 0) v xb).choose

private lemma acPdhgPrimalStep_spec {X : Set E} (hXc : IsClosed X) (hXne : X.Nonempty)
    {f : E → ℝ} (hfc : ConvexOn ℝ X f) (hfl : LowerSemicontinuousOn f X) {ηv : ℝ} (hη : 0 ≤ ηv)
    (v xb : E) :
    (acPdhgPrimalStep hXc hXne hfc hfl ηv v xb ∈ X ∧
      IsMinOn (fun u ↦ ηv * (⟪v, u⟫_ℝ + f u) + (1 / 2) * ‖xb - u‖ ^ 2) X
        (acPdhgPrimalStep hXc hXne hfc hfl ηv v xb)) ∧
    ∀ z : E, z ∈ X ∧ IsMinOn (fun u ↦ ηv * (⟪v, u⟫_ℝ + f u) + (1 / 2) * ‖xb - u‖ ^ 2) X z →
      z = acPdhgPrimalStep hXc hXne hfc hfl ηv v xb := by
  simpa only [acPdhgPrimalStep, max_eq_left hη] using
    (existsUnique_primalProx_isMinOn hXc hXne hfc hfl (le_max_right ηv 0) v xb).choose_spec

private noncomputable def acPdhgDualStep {Y : Set F} (hYc : IsClosed Y) (hYne : Y.Nonempty)
    {g : F → ℝ} (hgc : ConvexOn ℝ Y g) (hgl : LowerSemicontinuousOn g Y) {μ_d : ℝ} (hμ : 0 < μ_d)
    (τv : ℝ) (u y₀ yp : F) : F :=
  (existsUnique_dualDoubleProx_isMinOn hYc hYne hgc hgl
    (add_pos_of_pos_of_nonneg hμ (le_max_right τv 0)) u y₀ yp).choose

private lemma acPdhgDualStep_spec {Y : Set F} (hYc : IsClosed Y) (hYne : Y.Nonempty)
    {g : F → ℝ} (hgc : ConvexOn ℝ Y g) (hgl : LowerSemicontinuousOn g Y) {μ_d : ℝ} (hμ : 0 < μ_d)
    {τv : ℝ} (hτ : 0 ≤ τv) (u y₀ yp : F) :
    (acPdhgDualStep hYc hYne hgc hgl hμ τv u y₀ yp ∈ Y ∧
      IsMinOn (fun v ↦ ⟪u, v⟫_ℝ + g v + (μ_d / 2) * ‖y₀ - v‖ ^ 2 + (τv / 2) * ‖yp - v‖ ^ 2) Y
        (acPdhgDualStep hYc hYne hgc hgl hμ τv u y₀ yp)) ∧
    ∀ z : F, z ∈ Y ∧
      IsMinOn (fun v ↦ ⟪u, v⟫_ℝ + g v + (μ_d / 2) * ‖y₀ - v‖ ^ 2 + (τv / 2) * ‖yp - v‖ ^ 2) Y z →
      z = acPdhgDualStep hYc hYne hgc hgl hμ τv u y₀ yp := by
  simpa only [acPdhgDualStep, max_eq_left hτ] using (existsUnique_dualDoubleProx_isMinOn hYc hYne
    hgc hgl (add_pos_of_pos_of_nonneg hμ (le_max_right τv 0)) u y₀ yp).choose_spec

/-- Constructive existence and uniqueness of the AC-PDHG trajectory for prescribed parameters
`(β, η, τ)` on nonempty closed convex sets `X ⊆ E`, `Y ⊆ F`. -/
theorem acPdhg_existsUnique_traj {X : Set E} (hX_closed : IsClosed X)
    {Y : Set F} (hY_closed : IsClosed Y) {f : E → ℝ} (hf_conv : ConvexOn ℝ X f)
    (hf_lsc : LowerSemicontinuousOn f X) {g : F → ℝ} (hg_conv : ConvexOn ℝ Y g)
    (hg_lsc : LowerSemicontinuousOn g Y) (A : E →L[ℝ] F)
    {x₀ : E} (hx₀ : x₀ ∈ X) {yTilde₀ : F} (hy₀ : yTilde₀ ∈ Y)
    {μ_d : ℝ} (hμ : 0 < μ_d) (β η τ : ℕ → ℝ)
    (hη : ∀ t ≥ 1, 0 ≤ η t) (hτ : ∀ t ≥ 1, 0 ≤ τ t) :
    ∃! traj : (ℕ → E) × (ℕ → E) × (ℕ → F),
      traj.1 0 = x₀ ∧ IsAcPdhgTraj X Y f g A yTilde₀ μ_d β η τ traj.1 traj.2.1 traj.2.2 := by
  let state : ℕ → E × E × F := Nat.rec
    (x₀, x₀, acPdhgDualStep hY_closed ⟨yTilde₀, hy₀⟩ hg_conv hg_lsc hμ 0 (-(A x₀)) yTilde₀ yTilde₀)
    (fun n prev ↦
      let xn := acPdhgPrimalStep hX_closed ⟨x₀, hx₀⟩ hf_conv hf_lsc (η (n + 1))
        ((ContinuousLinearMap.adjoint A) prev.2.2) prev.2.1
      (xn, (1 - β (n + 1)) • prev.2.1 + β (n + 1) • xn,
        acPdhgDualStep hY_closed ⟨yTilde₀, hy₀⟩ hg_conv hg_lsc hμ (τ (n + 1))
          (-(A xn)) yTilde₀ prev.2.2))
  let x : ℕ → E := fun t ↦ (state t).1
  let xBar : ℕ → E := fun t ↦ (state t).2.1
  let y : ℕ → F := fun t ↦ (state t).2.2
  have htraj : IsAcPdhgTraj X Y f g A yTilde₀ μ_d β η τ x xBar y := by
    refine ⟨⟨hx₀, rfl, hy₀⟩, ?_, fun t ht ↦ ?_⟩
    · have hx0 : x 0 = x₀ := rfl
      have hy0 : y 0 = acPdhgDualStep hY_closed ⟨yTilde₀, hy₀⟩ hg_conv hg_lsc hμ 0
          (-(A x₀)) yTilde₀ yTilde₀ := rfl
      rw [hx0, hy0]
      simpa only [zero_div, zero_mul, add_zero] using (acPdhgDualStep_spec hY_closed
        ⟨yTilde₀, hy₀⟩ hg_conv hg_lsc hμ le_rfl (-(A x₀)) yTilde₀ yTilde₀).1
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
      have hxs := (acPdhgPrimalStep_spec hX_closed ⟨x₀, hx₀⟩ hf_conv hf_lsc
        (hη (n + 1) (Nat.le_add_left 1 n)) ((ContinuousLinearMap.adjoint A) (y n)) (xBar n)).1
      have hys := (acPdhgDualStep_spec hY_closed ⟨yTilde₀, hy₀⟩ hg_conv hg_lsc hμ
        (hτ (n + 1) (Nat.le_add_left 1 n)) (-(A (x (n + 1)))) yTilde₀ (y n)).1
      simp only [Nat.add_sub_cancel]
      exact ⟨hxs, rfl, hys⟩
  refine ⟨(x, xBar, y), ⟨rfl, htraj⟩, ?_⟩
  rintro ⟨x', xBar', y'⟩ ⟨hx0', htraj'⟩
  dsimp only at hx0' htraj'
  have hstep : ∀ t : ℕ, x' t = x t ∧ xBar' t = xBar t ∧ y' t = y t := fun t ↦ by
    induction t with
    | zero =>
      exact ⟨hx0', htraj'.xBar_zero_eq.trans hx0',
        (acPdhgDualStep_spec hY_closed ⟨yTilde₀, hy₀⟩ hg_conv hg_lsc hμ le_rfl
          (-(A x₀)) yTilde₀ yTilde₀).2 (y' 0) ⟨htraj'.y_mem 0, by
            have h := htraj'.y_zero_isMinOn; rw [hx0'] at h
            simpa only [zero_div, zero_mul, add_zero] using h⟩⟩
    | succ n ih =>
      obtain ⟨_, ihxBar, ihy⟩ := ih
      have hx_eq : x' (n + 1) = x (n + 1) :=
        (acPdhgPrimalStep_spec hX_closed ⟨x₀, hx₀⟩ hf_conv hf_lsc
          (hη (n + 1) (Nat.le_add_left 1 n)) ((ContinuousLinearMap.adjoint A) (y n)) (xBar n)).2 _
          ⟨htraj'.x_mem (n + 1), by
            simpa only [Nat.add_sub_cancel, ihy, ihxBar] using
              htraj'.x_isMinOn (t := n + 1) (Nat.le_add_left 1 n)⟩
      have hxBar_eq : xBar' (n + 1) = xBar (n + 1) := by
        rw [htraj'.xBar_eq (t := n + 1) (Nat.le_add_left 1 n), Nat.add_sub_cancel, ihxBar, hx_eq]
      have hy_eq : y' (n + 1) = y (n + 1) :=
        (acPdhgDualStep_spec hY_closed ⟨yTilde₀, hy₀⟩ hg_conv hg_lsc hμ
          (hτ (n + 1) (Nat.le_add_left 1 n)) (-(A (x (n + 1)))) yTilde₀ (y n)).2 _
          ⟨htraj'.y_mem (n + 1), by
            simpa only [Nat.add_sub_cancel, hx_eq, ihy] using
              htraj'.y_isMinOn (t := n + 1) (Nat.le_add_left 1 n)⟩
      exact ⟨hx_eq, hxBar_eq, hy_eq⟩
  exact Prod.ext (funext fun t ↦ (hstep t).1)
    (Prod.ext (funext fun t ↦ (hstep t).2.1) (funext fun t ↦ (hstep t).2.2))

private lemma adaptiveEta_tau_congr {μ_d β₀ α η₁ : ℝ} {M₁ M₂ : ℕ → ℝ} :
    ∀ t : ℕ, (∀ s : ℕ, 1 ≤ s → s < t → M₁ s = M₂ s) →
      adaptiveEta μ_d β₀ α η₁ M₁ t = adaptiveEta μ_d β₀ α η₁ M₂ t ∧
        adaptiveTau μ_d β₀ α η₁ M₁ t = adaptiveTau μ_d β₀ α η₁ M₂ t
  | 0, _ | 1, _ => ⟨rfl, rfl⟩
  | 2, h => by simp [h 1 le_rfl (by omega)]
  | n + 3, h => by
    obtain ⟨hη2, hτ2⟩ := adaptiveEta_tau_congr (n + 2) (fun s hs1 hst ↦ h s hs1 (by omega))
    obtain ⟨_, hτ1⟩ := adaptiveEta_tau_congr (n + 1) (fun s hs1 hst ↦ h s hs1 (by omega))
    have hM := h (n + 2) (by omega) (by omega)
    have hη3 : adaptiveEta μ_d β₀ α η₁ M₁ (n + 3) = adaptiveEta μ_d β₀ α η₁ M₂ (n + 3) := by
      rw [adaptiveEta_add_three, adaptiveEta_add_three, hη2, hτ2, hτ1, hM]
    exact ⟨hη3, by rw [adaptiveTau_add_three, adaptiveTau_add_three, hτ2, hη3, hM]⟩

private noncomputable def acPdhgAdaptiveAux {X : Set E} (hXc : IsClosed X) {Y : Set F}
    (hYc : IsClosed Y) {f : E → ℝ} (hfc : ConvexOn ℝ X f) (hfl : LowerSemicontinuousOn f X)
    {g : F → ℝ} (hgc : ConvexOn ℝ Y g) (hgl : LowerSemicontinuousOn g Y) (A : E →L[ℝ] F)
    {x₀ : E} (hx₀ : x₀ ∈ X) {y₀ : F} (hy₀ : y₀ ∈ Y) {μ_d : ℝ} (hμ : 0 < μ_d) (β₀ α η₁ : ℝ) :
    ℕ → (ℕ → E) × (ℕ → E) × (ℕ → F)
  | 0 => (fun _ ↦ x₀, fun _ ↦ x₀,
      fun _ ↦ acPdhgDualStep hYc ⟨y₀, hy₀⟩ hgc hgl hμ 0 (-(A x₀)) y₀ y₀)
  | n + 1 =>
    let p := acPdhgAdaptiveAux hXc hYc hfc hfl hgc hgl A hx₀ hy₀ hμ β₀ α η₁ n
    let Mp : ℕ → ℝ := fun s ↦ (localOpNormEst A (p.2.2 (s - 1)) (p.2.2 s)) ^ 2 / μ_d
    let xc := acPdhgPrimalStep hXc ⟨x₀, hx₀⟩ hfc hfl (adaptiveEta μ_d β₀ α η₁ Mp (n + 1))
      ((ContinuousLinearMap.adjoint A) (p.2.2 n)) (p.2.1 n)
    let xbc := (1 - acPdhgBeta β₀ (n + 1)) • p.2.1 n + acPdhgBeta β₀ (n + 1) • xc
    let yc := acPdhgDualStep hYc ⟨y₀, hy₀⟩ hgc hgl hμ (adaptiveTau μ_d β₀ α η₁ Mp (n + 1))
      (-(A xc)) y₀ (p.2.2 n)
    (fun s ↦ if s = n + 1 then xc else p.1 s,
     fun s ↦ if s = n + 1 then xbc else p.2.1 s,
     fun s ↦ if s = n + 1 then yc else p.2.2 s)

private lemma acPdhgAdaptiveAux_prefix {X : Set E} (hXc : IsClosed X) {Y : Set F}
    (hYc : IsClosed Y) {f : E → ℝ} (hfc : ConvexOn ℝ X f) (hfl : LowerSemicontinuousOn f X)
    {g : F → ℝ} (hgc : ConvexOn ℝ Y g) (hgl : LowerSemicontinuousOn g Y) (A : E →L[ℝ] F)
    {x₀ : E} (hx₀ : x₀ ∈ X) {y₀ : F} (hy₀ : y₀ ∈ Y) {μ_d : ℝ} (hμ : 0 < μ_d) (β₀ α η₁ : ℝ)
    {s n : ℕ} (hsn : s ≤ n) :
    let cur := acPdhgAdaptiveAux hXc hYc hfc hfl hgc hgl A hx₀ hy₀ hμ β₀ α η₁ n
    let atS := acPdhgAdaptiveAux hXc hYc hfc hfl hgc hgl A hx₀ hy₀ hμ β₀ α η₁ s
    cur.1 s = atS.1 s ∧ cur.2.1 s = atS.2.1 s ∧ cur.2.2 s = atS.2.2 s := by
  induction n with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hsn; exact ⟨rfl, rfl, rfl⟩
  | succ m ih =>
    rcases eq_or_lt_of_le hsn with rfl | hlt
    · simp [acPdhgAdaptiveAux]
    · obtain ⟨hx, hxBar, hy⟩ := ih (Nat.lt_succ_iff.1 hlt)
      simp only [acPdhgAdaptiveAux, show s ≠ m + 1 by omega, ↓reduceIte]; exact ⟨hx, hxBar, hy⟩

/-- Constructive existence and uniqueness of the closed-loop adaptive AC-PDHG trajectory and
mutually recursive stepsize sequences `(x, xBar, y, η, τ)`. -/
theorem acPdhg_existsUnique_adaptive_traj {X : Set E} (hX_closed : IsClosed X)
    {Y : Set F} (hY_closed : IsClosed Y) {f : E → ℝ} (hf_conv : ConvexOn ℝ X f)
    (hf_lsc : LowerSemicontinuousOn f X) {g : F → ℝ} (hg_conv : ConvexOn ℝ Y g)
    (hg_lsc : LowerSemicontinuousOn g Y) (A : E →L[ℝ] F)
    {x₀ : E} (hx₀ : x₀ ∈ X) {yTilde₀ : F} (hy₀ : yTilde₀ ∈ Y)
    {μ_d β₀ α η₁ : ℝ} (hμ : 0 < μ_d) (hβ0 : 0 < β₀) (hβ_le : β₀ ≤ 1 - Real.sqrt 6 / 3)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hη₁ : 0 < η₁) :
    ∃! rollout : (ℕ → E) × (ℕ → E) × (ℕ → F) × (ℕ → ℝ) × (ℕ → ℝ),
      let x := rollout.1; let xBar := rollout.2.1; let y := rollout.2.2.1
      let η := rollout.2.2.2.1; let τ := rollout.2.2.2.2
      x 0 = x₀ ∧ IsAcPdhgTraj X Y f g A yTilde₀ μ_d (acPdhgBeta β₀) η τ x xBar y ∧
        IsAcPdhgAdaptiveParam A μ_d β₀ α η₁ (acPdhgBeta β₀) η τ y := by
  have hβ1 : β₀ < 1 := lt_of_le_of_lt hβ_le
    (by linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 6)])
  let aux := acPdhgAdaptiveAux hX_closed hY_closed hf_conv hf_lsc hg_conv hg_lsc A
    hx₀ hy₀ hμ β₀ α η₁
  let x : ℕ → E := fun t ↦ (aux t).1 t
  let xBar : ℕ → E := fun t ↦ (aux t).2.1 t
  let y : ℕ → F := fun t ↦ (aux t).2.2 t
  let M : ℕ → ℝ := fun s ↦ (localOpNormEst A (y (s - 1)) (y s)) ^ 2 / μ_d
  let η := adaptiveEta μ_d β₀ α η₁ M
  let τ := adaptiveTau μ_d β₀ α η₁ M
  have hM_nn : ∀ s, 0 ≤ M s := fun s ↦ div_nonneg (sq_nonneg _) hμ.le
  have hpos := adaptive_pos_and_tau_bounds hμ hβ1 hα0 hα1 hη₁ hM_nn
  have hη_nn : ∀ t ≥ 1, 0 ≤ η t := fun t ht ↦ (hpos.1 t ht).le
  have hτ_nn : ∀ t ≥ 1, 0 ≤ τ t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht2
    · simp [τ]
    · exact hμ.le.trans (hpos.2.1 t ht2).1
  have hparam : IsAcPdhgAdaptiveParam A μ_d β₀ α η₁ (acPdhgBeta β₀) η τ y :=
    ⟨hμ, hβ0, hβ_le, hα0, hα1, hη₁, rfl, fun _ ht ↦ acPdhgBeta_of_two_le β₀ ht, rfl, rfl⟩
  have htraj : IsAcPdhgTraj X Y f g A yTilde₀ μ_d (acPdhgBeta β₀) η τ x xBar y := by
    refine ⟨⟨hx₀, rfl, hy₀⟩, ?_, fun t ht ↦ ?_⟩
    · dsimp only [x, y, aux, acPdhgAdaptiveAux]
      simpa only [zero_div, zero_mul, add_zero] using
        (acPdhgDualStep_spec hY_closed ⟨yTilde₀, hy₀⟩ hg_conv hg_lsc hμ le_rfl
          (-(A x₀)) yTilde₀ yTilde₀).1
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
      let Mn : ℕ → ℝ := fun s ↦ (localOpNormEst A ((aux n).2.2 (s - 1)) ((aux n).2.2 s)) ^ 2 / μ_d
      have hMeq : ∀ s, 1 ≤ s → s < n + 1 → Mn s = M s := fun s _ hsn ↦ by
        dsimp only [Mn, M, y]
        rw [(acPdhgAdaptiveAux_prefix hX_closed hY_closed hf_conv hf_lsc hg_conv hg_lsc A
          hx₀ hy₀ hμ β₀ α η₁ (Nat.lt_succ_iff.1 hsn)).2.2,
          (acPdhgAdaptiveAux_prefix hX_closed hY_closed hf_conv hf_lsc hg_conv hg_lsc A
            hx₀ hy₀ hμ β₀ α η₁ ((Nat.sub_le s 1).trans (Nat.lt_succ_iff.1 hsn))).2.2]
      obtain ⟨hη_eq, hτ_eq⟩ := adaptiveEta_tau_congr (μ_d := μ_d) (β₀ := β₀) (α := α) (η₁ := η₁)
        (n + 1) hMeq
      have hx_def : x (n + 1) = acPdhgPrimalStep hX_closed ⟨x₀, hx₀⟩ hf_conv hf_lsc
          (η (n + 1)) ((ContinuousLinearMap.adjoint A) (y n)) (xBar n) := by
        dsimp only [x, xBar, y, η]; simp only [aux, acPdhgAdaptiveAux, ↓reduceIte]; rw [hη_eq]
      have hy_def : y (n + 1) = acPdhgDualStep hY_closed ⟨yTilde₀, hy₀⟩ hg_conv hg_lsc hμ
          (τ (n + 1)) (-(A (x (n + 1)))) yTilde₀ (y n) := by
        dsimp only [x, y, τ]; simp only [aux, acPdhgAdaptiveAux, ↓reduceIte]; rw [hτ_eq]
      have hxs := (acPdhgPrimalStep_spec hX_closed ⟨x₀, hx₀⟩ hf_conv hf_lsc
        (hη_nn (n + 1) (Nat.le_add_left 1 n)) ((ContinuousLinearMap.adjoint A) (y n)) (xBar n)).1
      have hys := (acPdhgDualStep_spec hY_closed ⟨yTilde₀, hy₀⟩ hg_conv hg_lsc hμ
        (hτ_nn (n + 1) (Nat.le_add_left 1 n)) (-(A (x (n + 1)))) yTilde₀ (y n)).1
      rw [← hx_def] at hxs; rw [← hy_def] at hys
      have hxBar_def : xBar (n + 1) =
          (1 - acPdhgBeta β₀ (n + 1)) • xBar n + acPdhgBeta β₀ (n + 1) • x (n + 1) := by
        dsimp only [x, xBar]; simp only [aux, acPdhgAdaptiveAux, ↓reduceIte]
      simpa only [Nat.add_sub_cancel] using And.intro hxs (And.intro hxBar_def hys)
  refine ⟨(x, xBar, y, η, τ), ⟨rfl, htraj, hparam⟩, ?_⟩
  rintro ⟨x', xBar', y', η', τ'⟩ ⟨hx0', htraj', hparam'⟩
  dsimp only at hx0' htraj' hparam'
  obtain ⟨_, _, _, _, _, _, _, _, hη'_eq, hτ'_eq⟩ := hparam'
  let M' : ℕ → ℝ := fun s ↦ (localOpNormEst A (y' (s - 1)) (y' s)) ^ 2 / μ_d
  have hstep : ∀ n : ℕ, ∀ s ≤ n, x' s = x s ∧ xBar' s = xBar s ∧ y' s = y s := by
    intro n; induction n with
    | zero =>
      intro s hs; obtain rfl := Nat.eq_zero_of_le_zero hs
      exact ⟨hx0', htraj'.xBar_zero_eq.trans hx0',
        (acPdhgDualStep_spec hY_closed ⟨yTilde₀, hy₀⟩ hg_conv hg_lsc hμ le_rfl
          (-(A x₀)) yTilde₀ yTilde₀).2 (y' 0) ⟨htraj'.y_mem 0, by
            have h := htraj'.y_zero_isMinOn; rw [hx0'] at h
            simpa only [zero_div, zero_mul, add_zero] using h⟩⟩
    | succ m ih =>
      intro s hs; rcases eq_or_lt_of_le hs with rfl | hlt
      · obtain ⟨hη_m1, hτ_m1⟩ := adaptiveEta_tau_congr (μ_d := μ_d) (β₀ := β₀) (α := α) (η₁ := η₁)
          (M₁ := M') (M₂ := M) (m + 1) (fun j _ hjm ↦ by
            dsimp only [M', M]
            rw [(ih j (Nat.lt_succ_iff.1 hjm)).2.2,
              (ih (j - 1) ((Nat.sub_le j 1).trans (Nat.lt_succ_iff.1 hjm))).2.2])
        have hη1_eq : η' (m + 1) = η (m + 1) := by rw [hη'_eq]; exact hη_m1
        have hτ1_eq : τ' (m + 1) = τ (m + 1) := by rw [hτ'_eq]; exact hτ_m1
        obtain ⟨_, ihxBar, ihy⟩ := ih m le_rfl
        have hxu := (acPdhgPrimalStep_spec hX_closed ⟨x₀, hx₀⟩ hf_conv hf_lsc
          (hη_nn (m + 1) (Nat.le_add_left 1 m)) ((ContinuousLinearMap.adjoint A) (y m)) (xBar m)).2
        have hx_eq : x' (m + 1) = x (m + 1) :=
          (hxu _ ⟨htraj'.x_mem (m + 1), by
            simpa only [Nat.add_sub_cancel, hη1_eq, ihy, ihxBar] using
              htraj'.x_isMinOn (t := m + 1) (Nat.le_add_left 1 m)⟩).trans
          (hxu _ ⟨htraj.x_mem (m + 1), by
            simpa only [Nat.add_sub_cancel] using
              htraj.x_isMinOn (t := m + 1) (Nat.le_add_left 1 m)⟩).symm
        have hxBar_eq : xBar' (m + 1) = xBar (m + 1) := by
          rw [htraj'.xBar_eq (t := m + 1) (Nat.le_add_left 1 m),
            htraj.xBar_eq (t := m + 1) (Nat.le_add_left 1 m),
            Nat.add_sub_cancel, ihxBar, hx_eq]
        have hyu := (acPdhgDualStep_spec hY_closed ⟨yTilde₀, hy₀⟩ hg_conv hg_lsc hμ
          (hτ_nn (m + 1) (Nat.le_add_left 1 m)) (-(A (x (m + 1)))) yTilde₀ (y m)).2
        have hy_eq : y' (m + 1) = y (m + 1) :=
          (hyu _ ⟨htraj'.y_mem (m + 1), by
            simpa only [Nat.add_sub_cancel, hx_eq, hτ1_eq, ihy] using
              htraj'.y_isMinOn (t := m + 1) (Nat.le_add_left 1 m)⟩).trans
          (hyu _ ⟨htraj.y_mem (m + 1), by
            simpa only [Nat.add_sub_cancel] using
              htraj.y_isMinOn (t := m + 1) (Nat.le_add_left 1 m)⟩).symm
        exact ⟨hx_eq, hxBar_eq, hy_eq⟩
      · exact ih s (Nat.lt_succ_iff.1 hlt)
  have hx_f : x' = x := funext fun t ↦ (hstep t t le_rfl).1
  have hxBar_f : xBar' = xBar := funext fun t ↦ (hstep t t le_rfl).2.1
  have hy_f : y' = y := funext fun t ↦ (hstep t t le_rfl).2.2
  have hη_f : η' = η := by rw [hη'_eq, hy_f]
  have hτ_f : τ' = τ := by rw [hτ'_eq, hy_f]
  exact Prod.ext hx_f (Prod.ext hxBar_f (Prod.ext hy_f (Prod.ext hη_f hτ_f)))

end Rollouts
/-! ### 2. Dual Three-Point Optimality and Step-1 Dual Lipschitz Bound -/

section ConvergenceAnalysis

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {X : Set E} {Y : Set F} {f : E → ℝ} {g : F → ℝ} {A : E →L[ℝ] F}
  {yTilde₀ : F} {μ_d β₀ α η₁ : ℝ} {β η τ : ℕ → ℝ} {x xBar : ℕ → E} {y : ℕ → F}

/-- Initial (`t = 0`) dual three-point inequality for an AC-PDHG trajectory. -/
theorem acPdhg_dual_three_point_zero (hTraj : IsAcPdhgTraj X Y f g A yTilde₀ μ_d β η τ x xBar y)
    (hg : ConvexOn ℝ Y g) {yRef : F} (hyRef : yRef ∈ Y) :
    ⟪-(A (x 0)), y 0 - yRef⟫_ℝ + (μ_d / 2) * ‖yTilde₀ - y 0‖ ^ 2 -
        (μ_d / 2) * ‖yTilde₀ - yRef‖ ^ 2 + g (y 0) - g yRef +
        (μ_d / 2) * ‖y 0 - yRef‖ ^ 2 ≤ 0 := by
  have hmin : IsMinOn (fun v ↦ ⟪-(A (x 0)), v⟫_ℝ + g v + (μ_d / 2) * ‖yTilde₀ - v‖ ^ 2 +
      ((0 : ℝ) / 2) * ‖yTilde₀ - v‖ ^ 2) Y (y 0) := by simpa using hTraj.y_zero_isMinOn
  simpa using dual_double_prox_three_point hg (hTraj.y_mem 0) hmin hyRef

/-- Dual three-point inequality for AC-PDHG iterates `y t` (`t ≥ 1`). -/
theorem acPdhg_dual_three_point (hTraj : IsAcPdhgTraj X Y f g A yTilde₀ μ_d β η τ x xBar y)
    (hg : ConvexOn ℝ Y g) {t : ℕ} (ht : 1 ≤ t) {yRef : F} (hyRef : yRef ∈ Y) :
    ⟪-(A (x t)), y t - yRef⟫_ℝ + (μ_d / 2) * ‖yTilde₀ - y t‖ ^ 2 -
        (μ_d / 2) * ‖yTilde₀ - yRef‖ ^ 2 + g (y t) - g yRef +
        ((μ_d + τ t) / 2) * ‖y t - yRef‖ ^ 2 ≤
      (τ t / 2) * ‖y (t - 1) - yRef‖ ^ 2 - (τ t / 2) * ‖y (t - 1) - y t‖ ^ 2 :=
  dual_double_prox_three_point hg (hTraj.y_mem t) (hTraj.y_isMinOn ht) hyRef

/-- Local Lipschitz bound on `‖y 1 - y 0‖` in terms of `localOpNormEst` and `‖x 1 - x 0‖`. -/
theorem acPdhg_norm_dual_step_one_le (hTraj : IsAcPdhgTraj X Y f g A yTilde₀ μ_d β η τ x xBar y)
    (hg : ConvexOn ℝ Y g) (hμ : 0 < μ_d) (hτ₁ : τ 1 = 0) :
    ‖y 1 - y 0‖ ≤ (localOpNormEst A (y 0) (y 1) / μ_d) * ‖x 1 - x 0‖ := by
  have h1 := acPdhg_dual_three_point hTraj hg le_rfl (hTraj.y_mem 0)
  have h0 := acPdhg_dual_three_point_zero hTraj hg (hTraj.y_mem 1)
  rw [hτ₁] at h1; rw [norm_sub_rev (y 0) (y 1)] at h0
  have hinner : ⟪-(A (x 1)), y 1 - y 0⟫_ℝ + ⟪-(A (x 0)), y 0 - y 1⟫_ℝ =
      -⟪(ContinuousLinearMap.adjoint A) (y 1 - y 0), x 1 - x 0⟫_ℝ := by
    rw [show y 0 - y 1 = -(y 1 - y 0) by abel, inner_neg_right, inner_neg_left, inner_neg_left,
      neg_neg, real_inner_comm (y 1 - y 0) (A (x 1)), real_inner_comm (y 1 - y 0) (A (x 0)),
      ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_left,
      inner_sub_right]; ring
  exact norm_dual_step_le_of_mul_norm_sq_le_inner hμ (by linarith)

/-! ### 3. Stepsize Conditions and Ergodic Gap Recurrence -/

/-- Residual cross-term sequence `Δ_t` in the AC-PDHG primal-dual recurrence. -/
noncomputable def acPdhgDelta (A : E →L[ℝ] F) (η τ : ℕ → ℝ) (x xBar : ℕ → E) (y : ℕ → F)
    (t : ℕ) : ℝ :=
  η t * ⟪(ContinuousLinearMap.adjoint A) (y (t - 1) - y (t - 2)), x (t - 1) - x t⟫_ℝ -
    (η t * τ (t - 1) / 2) * ‖y (t - 2) - y (t - 1)‖ ^ 2 - (1 / 2) * ‖x t - xBar (t - 1)‖ ^ 2

/-- Defining formula for `acPdhgDelta`. -/
theorem acPdhgDelta_def (A : E →L[ℝ] F) (η τ : ℕ → ℝ) (x xBar : ℕ → E) (y : ℕ → F) (t : ℕ) :
    acPdhgDelta A η τ x xBar y t =
      η t * ⟪(ContinuousLinearMap.adjoint A) (y (t - 1) - y (t - 2)), x (t - 1) - x t⟫_ℝ -
        (η t * τ (t - 1) / 2) * ‖y (t - 2) - y (t - 1)‖ ^ 2 -
        (1 / 2) * ‖x t - xBar (t - 1)‖ ^ 2 := rfl

/-- Stepsize condition predicate for AC-PDHG in multiplication-cleared form. -/
def IsAcPdhgStepCond (A : E →L[ℝ] F) (μ_d β₀ : ℝ) (β η τ : ℕ → ℝ) (y : ℕ → F) : Prop :=
  0 < μ_d ∧ 0 < β₀ ∧ β₀ < 1 ∧ τ 1 = 0 ∧ β 1 = 0 ∧ (∀ t ≥ 2, β t = β₀) ∧
  (∀ t ≥ 1, 0 < η t) ∧ (∀ t ≥ 1, 0 ≤ τ t) ∧ η 2 ≤ (1 - β₀) * η 1 ∧
  4 * (localOpNormEst A (y 0) (y 1)) ^ 2 * η 2 ≤ μ_d ∧
  ∀ t ≥ 3, η t ≤ 2 * (1 - β₀) ^ 2 * η (t - 1) ∧
    τ (t - 1) * η t ≤ (τ (t - 2) + μ_d) * η (t - 1) ∧
    4 * (localOpNormEst A (y (t - 2)) (y (t - 1))) ^ 2 * η t ≤ τ (t - 1)

/-- Defining formula for `IsAcPdhgStepCond`. -/
theorem isAcPdhgStepCond_def (A : E →L[ℝ] F) (μ_d β₀ : ℝ) (β η τ : ℕ → ℝ) (y : ℕ → F) :
    IsAcPdhgStepCond A μ_d β₀ β η τ y =
      (0 < μ_d ∧ 0 < β₀ ∧ β₀ < 1 ∧ τ 1 = 0 ∧ β 1 = 0 ∧ (∀ t ≥ 2, β t = β₀) ∧
        (∀ t ≥ 1, 0 < η t) ∧ (∀ t ≥ 1, 0 ≤ τ t) ∧ η 2 ≤ (1 - β₀) * η 1 ∧
        4 * (localOpNormEst A (y 0) (y 1)) ^ 2 * η 2 ≤ μ_d ∧
        ∀ t ≥ 3, η t ≤ 2 * (1 - β₀) ^ 2 * η (t - 1) ∧
          τ (t - 1) * η t ≤ (τ (t - 2) + μ_d) * η (t - 1) ∧
          4 * (localOpNormEst A (y (t - 2)) (y (t - 1))) ^ 2 * η t ≤ τ (t - 1)) := rfl

/-- Unfolding characterization of `IsAcPdhgStepCond`. -/
@[simp, grind =]
theorem isAcPdhgStepCond_iff :
    IsAcPdhgStepCond A μ_d β₀ β η τ y ↔
      0 < μ_d ∧ 0 < β₀ ∧ β₀ < 1 ∧ τ 1 = 0 ∧ β 1 = 0 ∧ (∀ t ≥ 2, β t = β₀) ∧
      (∀ t ≥ 1, 0 < η t) ∧ (∀ t ≥ 1, 0 ≤ τ t) ∧ η 2 ≤ (1 - β₀) * η 1 ∧
      4 * (localOpNormEst A (y 0) (y 1)) ^ 2 * η 2 ≤ μ_d ∧
      ∀ t ≥ 3, η t ≤ 2 * (1 - β₀) ^ 2 * η (t - 1) ∧
        τ (t - 1) * η t ≤ (τ (t - 2) + μ_d) * η (t - 1) ∧
        4 * (localOpNormEst A (y (t - 2)) (y (t - 1))) ^ 2 * η t ≤ τ (t - 1) := Iff.rfl

/-- Equivalence between `IsAcPdhgStepCond` and literal ratio `min` upper bounds when positive. -/
theorem isAcPdhgStepCond_iff_div (hL_pos : ∀ s ≥ 1, 0 < localOpNormEst A (y (s - 1)) (y s))
    (hτ_pos : ∀ s ≥ 2, 0 < τ s) :
    IsAcPdhgStepCond A μ_d β₀ β η τ y ↔
      0 < μ_d ∧ 0 < β₀ ∧ β₀ < 1 ∧ τ 1 = 0 ∧ β 1 = 0 ∧ (∀ t ≥ 2, β t = β₀) ∧
      (∀ t ≥ 1, 0 < η t) ∧ (∀ t ≥ 1, 0 ≤ τ t) ∧
      η 2 ≤ min ((1 - β₀) * η 1) (μ_d / (4 * (localOpNormEst A (y 0) (y 1)) ^ 2)) ∧
      ∀ t ≥ 3, η t ≤ min (2 * (1 - β₀) ^ 2 * η (t - 1))
        (min (((τ (t - 2) + μ_d) / τ (t - 1)) * η (t - 1))
          (τ (t - 1) / (4 * (localOpNormEst A (y (t - 2)) (y (t - 1))) ^ 2))) := by
  rw [isAcPdhgStepCond_iff]
  have h4L1 : 0 < 4 * (localOpNormEst A (y 0) (y 1)) ^ 2 := by have := hL_pos 1 le_rfl; positivity
  have h2_iff : (η 2 ≤ (1 - β₀) * η 1 ∧ 4 * (localOpNormEst A (y 0) (y 1)) ^ 2 * η 2 ≤ μ_d) ↔
      η 2 ≤ min ((1 - β₀) * η 1) (μ_d / (4 * (localOpNormEst A (y 0) (y 1)) ^ 2)) := by
    rw [le_min_iff, le_div_iff₀' h4L1]
  have ht_iff : ∀ t ≥ 3,
      (η t ≤ 2 * (1 - β₀) ^ 2 * η (t - 1) ∧ τ (t - 1) * η t ≤ (τ (t - 2) + μ_d) * η (t - 1) ∧
        4 * (localOpNormEst A (y (t - 2)) (y (t - 1))) ^ 2 * η t ≤ τ (t - 1)) ↔
      η t ≤ min (2 * (1 - β₀) ^ 2 * η (t - 1))
        (min (((τ (t - 2) + μ_d) / τ (t - 1)) * η (t - 1))
          (τ (t - 1) / (4 * (localOpNormEst A (y (t - 2)) (y (t - 1))) ^ 2))) := fun t ht ↦ by
    have hτ1 : 0 < τ (t - 1) := hτ_pos (t - 1) (by omega)
    have hL : 0 < 4 * (localOpNormEst A (y (t - 2)) (y (t - 1))) ^ 2 := by
      rw [show t - 2 = t - 1 - 1 by omega]; have := hL_pos (t - 1) (by omega); positivity
    rw [le_min_iff, le_min_iff, div_mul_eq_mul_div, le_div_iff₀' hτ1, le_div_iff₀' hL]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, ha, hb, hc⟩ ↦
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h2_iff.1 ⟨ha, hb⟩, fun t ht ↦ (ht_iff t ht).1 (hc t ht)⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, ha, hc⟩ ↦
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, (h2_iff.2 ha).1, (h2_iff.2 ha).2,
        fun t ht ↦ (ht_iff t ht).2 (hc t ht)⟩⟩

private lemma acPdhg_bilinear_inner_combine (A : E →L[ℝ] F) (xCurr xRef : E) (yCurr yRef : F) :
    ⟪(ContinuousLinearMap.adjoint A) yCurr, xCurr - xRef⟫_ℝ + ⟪-(A xCurr), yCurr - yRef⟫_ℝ =
      ⟪A xCurr, yRef⟫_ℝ - ⟪A xRef, yCurr⟫_ℝ := by
  rw [ContinuousLinearMap.adjoint_inner_left, map_sub, inner_sub_right, inner_neg_left,
    inner_sub_right, real_inner_comm (A xCurr) yCurr, real_inner_comm (A xRef) yCurr]; ring

/-- Ergodic primal-dual gap recurrence for AC-PDHG (`1 ≤ k`, using `shiftedStepSum η k` and
normalized `dualTildeIterate μ_d η τ y k`). -/
theorem acPdhg_ergodic_gap_recurrence (hTraj : IsAcPdhgTraj X Y f g A yTilde₀ μ_d β η τ x xBar y)
    (hf : ConvexOn ℝ X f) (hg : ConvexOn ℝ Y g) (hStep : IsAcPdhgStepCond A μ_d β₀ β η τ y)
    {k : ℕ} (hk : 1 ≤ k) {z : E × F} (hzX : z.1 ∈ X) (hzY : z.2 ∈ Y) :
    shiftedStepSum η k *
        (primalDualGap f g A (ergodicIterate η x k, ergodicIterate η y k) z -
          (μ_d / 2) * ‖yTilde₀ - z.2‖ ^ 2 +
          (μ_d / 2) * ‖yTilde₀ - ergodicIterate η y k‖ ^ 2 +
          (μ_d / 2) * ‖dualTildeIterate μ_d η τ y k - z.2‖ ^ 2) ≤
      (1 / (2 * β₀)) * ‖x 0 - z.1‖ ^ 2 - (1 / (2 * β₀)) * ‖xBar (k + 1) - z.1‖ ^ 2 -
        (η 2 / (2 * η 1)) * (‖x 1 - xBar 1‖ ^ 2 + ‖x 2 - x 1‖ ^ 2) +
        ∑ t ∈ Finset.Icc 2 (k + 1), acPdhgDelta A η τ x xBar y t := by
  obtain ⟨hμ, hβ0, hβ1, hτ₁, hβ_one, hβ_ge, hη_pos, hτ_nn, hη2_le, _, h3⟩ := hStep
  let xRef := z.1; let yRef := z.2
  let d : ℕ → E := fun s ↦ (ContinuousLinearMap.adjoint A) (y s)
  let Lterm : ℕ → ℝ := fun s ↦
    f (x s) + ⟪A (x s), yRef⟫_ℝ - (μ_d / 2) * ‖yTilde₀ - yRef‖ ^ 2 - g yRef -
      f xRef - ⟪A xRef, y s⟫_ℝ + (μ_d / 2) * ‖yTilde₀ - y s‖ ^ 2 + g (y s)
  have hvi : ∀ s ≥ 1, ∀ u ∈ X,
      η s * (f (x s) - f u) ≤ ⟪η s • d (s - 1) + x s - xBar (s - 1), u - x s⟫_ℝ :=
    fun s hs u hu ↦ primal_prox_three_point hf (hη_pos s hs).le (hTraj.x_mem s)
      (hTraj.x_isMinOn hs) hu
  have hxBar1_0 : xBar 1 = xBar 0 := by
    rw [hTraj.xBar_eq le_rfl, hβ_one, sub_zero, one_smul, zero_smul, add_zero]
  have hxBar1_x0 : xBar 1 = x 0 := hTraj.xBar_one_eq_x_zero hβ_one
  have hstep2 : η 2 * Lterm 1 + (η 2 / (2 * η 1)) * (‖x 1 - xBar 1‖ ^ 2 + ‖x 2 - x 1‖ ^ 2) +
      ((η 2 * (μ_d + τ 1)) / 2) * ‖y 1 - yRef‖ ^ 2 + (1 / (2 * β₀)) * ‖xBar 2 - xRef‖ ^ 2 ≤
      (1 / (2 * β₀)) * ‖x 0 - xRef‖ ^ 2 + acPdhgDelta A η τ x xBar y 2 := by
    have hbar2 : xBar 2 = (1 - β₀) • xBar 1 + β₀ • x 2 := by
      simpa [hβ_ge 2 (by omega)] using hTraj.xBar_eq (t := 2) (by omega)
    have hp2 := primal_prox_center_step_two hβ0 (hη_pos 1 le_rfl) (hη_pos 2 (by omega)).le
      hη2_le hxBar1_0 hbar2 (hvi 1 le_rfl (x 2) (hTraj.x_mem 2)) (hvi 2 (by omega) xRef hzX)
    have hd1 := mul_le_mul_of_nonneg_left (acPdhg_dual_three_point hTraj hg le_rfl hzY)
      (hη_pos 2 (by omega)).le
    have hcomb2 := congrArg (η 2 * ·) (acPdhg_bilinear_inner_combine A (x 1) xRef (y 1) yRef)
    have hdelta2 : acPdhgDelta A η τ x xBar y 2 =
        η 2 * ⟪d 1 - d 0, x 1 - x 2⟫_ℝ - (1 / 2) * ‖x 2 - xBar 1‖ ^ 2 := by
      rw [acPdhgDelta_def]; simp only [show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl, hτ₁,
        mul_zero, zero_div, zero_mul, sub_zero]; rw [map_sub]
    rw [hτ₁] at hd1 ⊢; rw [hdelta2]; rw [hxBar1_x0] at hp2 ⊢
    dsimp only [Lterm, d, xRef, yRef] at hp2 hd1 hcomb2 ⊢
    linarith [show η 2 * ((μ_d + 0) / 2 * ‖y 1 - z.2‖ ^ 2) =
      (η 2 * (μ_d + 0)) / 2 * ‖y 1 - z.2‖ ^ 2 by ring]
  have hstep_ge3 : ∀ s ≥ 2,
      η (s + 1) * Lterm s + (1 / (2 * β₀)) * ‖xBar (s + 1) - xRef‖ ^ 2 +
        ((η (s + 1) * (μ_d + τ s)) / 2) * ‖y s - yRef‖ ^ 2 -
        ((η (s + 1) * τ s) / 2) * ‖y (s - 1) - yRef‖ ^ 2 ≤
      (1 / (2 * β₀)) * ‖xBar s - xRef‖ ^ 2 + acPdhgDelta A η τ x xBar y (s + 1) := fun s hs ↦ by
    have hs1_ge3 : 3 ≤ s + 1 := by omega
    have hbar_prev : xBar s = (1 - β₀) • xBar (s - 1) + β₀ • x s := by
      simpa [hβ_ge s hs] using hTraj.xBar_eq (t := s) (by omega)
    have hbar_curr : xBar (s + 1) = (1 - β₀) • xBar s + β₀ • x (s + 1) := by
      simpa [hβ_ge (s + 1) (by omega)] using hTraj.xBar_eq (t := s + 1) (by omega)
    have hp := primal_prox_center_step_ge_three (φ := f) (d := d) hβ0 hβ1
      (by simpa using hη_pos s (by omega)) (hη_pos (s + 1) (by omega)).le
      (by simpa using (h3 (s + 1) hs1_ge3).1) (by simpa using hbar_prev) (by simpa using hbar_curr)
      (by simpa using hvi s (by omega) (x (s + 1)) (hTraj.x_mem (s + 1)))
      (by simpa using hvi (s + 1) (by omega) xRef hzX)
    simp only [Nat.add_sub_cancel, show s + 1 - 2 = s - 1 by omega] at hp
    have hd := mul_le_mul_of_nonneg_left (acPdhg_dual_three_point hTraj hg (t := s) (by omega) hzY)
      (hη_pos (s + 1) (by omega)).le
    have hcomb' : η (s + 1) * (⟪(ContinuousLinearMap.adjoint A) (y s), x s - xRef⟫_ℝ +
        ⟪-(A (x s)), y s - yRef⟫_ℝ) = η (s + 1) * (⟪A (x s), yRef⟫_ℝ - ⟪A xRef, y s⟫_ℝ) := by
      rw [acPdhg_bilinear_inner_combine]
    have hdelta : acPdhgDelta A η τ x xBar y (s + 1) =
        η (s + 1) * ⟪d s - d (s - 1), x s - x (s + 1)⟫_ℝ -
          (η (s + 1) * τ s / 2) * ‖y (s - 1) - y s‖ ^ 2 - (1 / 2) * ‖x (s + 1) - xBar s‖ ^ 2 := by
      rw [acPdhgDelta_def]; simp only [Nat.add_sub_cancel, show s + 1 - 2 = s - 1 by omega]
      rw [map_sub]
    rw [hdelta]; dsimp only [Lterm, d, xRef, yRef] at hp hd hcomb' ⊢
    linarith [show η (s + 1) * ((μ_d + τ s) / 2 * ‖y s - z.2‖ ^ 2) =
        (η (s + 1) * (μ_d + τ s)) / 2 * ‖y s - z.2‖ ^ 2 by ring,
      show η (s + 1) * (τ s / 2 * ‖y (s - 1) - z.2‖ ^ 2 - τ s / 2 * ‖y (s - 1) - y s‖ ^ 2) =
        (η (s + 1) * τ s) / 2 * ‖y (s - 1) - z.2‖ ^ 2 -
          (η (s + 1) * τ s / 2) * ‖y (s - 1) - y s‖ ^ 2 by ring]
  have htele : ∀ n : ℕ,
      (∑ s ∈ Finset.Icc 1 (n + 1), η (s + 1) * Lterm s) +
        (1 / (2 * β₀)) * ‖xBar (n + 2) - xRef‖ ^ 2 +
        (η 2 / (2 * η 1)) * (‖x 1 - xBar 1‖ ^ 2 + ‖x 2 - x 1‖ ^ 2) +
        ((η (n + 2) * (μ_d + τ (n + 1))) / 2) * ‖y (n + 1) - yRef‖ ^ 2 +
        (∑ s ∈ Finset.Icc 1 n,
          ((η (s + 1) * (μ_d + τ s) - η (s + 2) * τ (s + 1)) / 2) * ‖y s - yRef‖ ^ 2) ≤
      (1 / (2 * β₀)) * ‖x 0 - xRef‖ ^ 2 +
        ∑ t ∈ Finset.Icc 2 (n + 2), acPdhgDelta A η τ x xBar y t := fun n ↦ by
    induction n with
    | zero =>
      simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton,
        show Finset.Icc 1 0 = ∅ from Finset.Icc_eq_empty (by omega), Finset.sum_empty, add_zero]
      linarith
    | succ m ih =>
      have hnext := hstep_ge3 (m + 2) (by omega)
      simp only [show m + 2 + 1 = m + 3 by omega, show m + 2 - 1 = m + 1 by omega] at hnext
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1),
        Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1 + 1),
        Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1 + 2)]
      simp only [show m + 1 + 1 + 1 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega]
      linarith [show ((η (m + 2) * (μ_d + τ (m + 1)) - η (m + 3) * τ (m + 2)) / 2) *
          ‖y (m + 1) - yRef‖ ^ 2 = ((η (m + 2) * (μ_d + τ (m + 1))) / 2) * ‖y (m + 1) - yRef‖ ^ 2 -
          ((η (m + 3) * τ (m + 2)) / 2) * ‖y (m + 1) - yRef‖ ^ 2 by ring]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hfinal := htele m
  have hη_nn_Icc : ∀ s ∈ Finset.Icc 1 (m + 1), 0 ≤ η (s + 1) :=
    fun s _ ↦ (hη_pos (s + 1) (by omega)).le
  have hS_pos : 0 < shiftedStepSum η (m + 1) :=
    shiftedStepSum_pos (Nat.le_add_left 1 m) (fun s _ ↦ hη_pos (s + 1) (by omega))
  have hj_f := shiftedStepSum_mul_le_ergodicIterate hf hη_nn_Icc hS_pos (fun s _ ↦ hTraj.x_mem s)
  have hj_g := shiftedStepSum_mul_le_ergodicIterate hg hη_nn_Icc hS_pos (fun s _ ↦ hTraj.y_mem s)
  have hj_y0 := mul_le_mul_of_nonneg_left
    (shiftedStepSum_mul_norm_sub_sq_le_ergodicIterate (u := y) hη_nn_Icc hS_pos yTilde₀)
    (by positivity : 0 ≤ μ_d / 2)
  have hAx_lin : shiftedStepSum η (m + 1) * ⟪A (ergodicIterate η x (m + 1)), yRef⟫_ℝ =
      ∑ s ∈ Finset.Icc 1 (m + 1), η (s + 1) * ⟪A (x s), yRef⟫_ℝ := by
    rw [map_ergodicIterate, inner_ergodicIterate_left, ← mul_assoc,
      mul_inv_cancel₀ hS_pos.ne', one_mul]
  have hy_lin : shiftedStepSum η (m + 1) * ⟪A xRef, ergodicIterate η y (m + 1)⟫_ℝ =
      ∑ s ∈ Finset.Icc 1 (m + 1), η (s + 1) * ⟪A xRef, y s⟫_ℝ := by
    rw [real_inner_comm, inner_ergodicIterate_left, ← mul_assoc,
      mul_inv_cancel₀ hS_pos.ne', one_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [real_inner_comm]
  have hL_sum : shiftedStepSum η (m + 1) *
      (primalDualGap f g A (ergodicIterate η x (m + 1), ergodicIterate η y (m + 1)) z -
        (μ_d / 2) * ‖yTilde₀ - yRef‖ ^ 2 +
        (μ_d / 2) * ‖yTilde₀ - ergodicIterate η y (m + 1)‖ ^ 2) ≤
      ∑ s ∈ Finset.Icc 1 (m + 1), η (s + 1) * Lterm s := by
    have hsplit : ∑ s ∈ Finset.Icc 1 (m + 1), η (s + 1) * Lterm s =
        (∑ s ∈ Finset.Icc 1 (m + 1), η (s + 1) * f (x s)) +
        (∑ s ∈ Finset.Icc 1 (m + 1), η (s + 1) * ⟪A (x s), yRef⟫_ℝ) -
        shiftedStepSum η (m + 1) * ((μ_d / 2) * ‖yTilde₀ - yRef‖ ^ 2 + g yRef + f xRef) -
        (∑ s ∈ Finset.Icc 1 (m + 1), η (s + 1) * ⟪A xRef, y s⟫_ℝ) +
        (μ_d / 2) * (∑ s ∈ Finset.Icc 1 (m + 1), η (s + 1) * ‖yTilde₀ - y s‖ ^ 2) +
        (∑ s ∈ Finset.Icc 1 (m + 1), η (s + 1) * g (y s)) := by
      rw [shiftedStepSum_def, Finset.sum_mul, Finset.mul_sum]
      simp only [Lterm, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [primalDualGap_def, hsplit, ← hAx_lin, ← hy_lin]; dsimp only [xRef, yRef] at *; linarith
  have hj_tilde := shiftedStepSum_mul_dual_reg_le μ_d η τ y (Nat.le_add_left 1 m) hμ hS_pos
    hτ₁ (hτ_nn (m + 1) (by omega)) (hη_pos (m + 2) (by omega)).le
    (fun s hs ↦ by
      have hs1 : 1 ≤ s := (Finset.mem_Icc.1 hs).1
      have h3s := (h3 (s + 2) (by omega)).2.1
      simp only [show s + 2 - 1 = s + 1 by omega, show s + 2 - 2 = s by omega] at h3s; linarith)
    yRef
  simp only [Nat.add_sub_cancel, show m + 1 + 1 = m + 2 by omega] at hj_tilde ⊢
  dsimp only [xRef, yRef] at hfinal hj_tilde; linarith

/-! ### 4. Bounding `Δ_t` and the Main Primal-Dual Gap Bound -/

/-- Telescoping upper bound on `acPdhgDelta` for `t ≥ 3` under `IsAcPdhgStepCond`. -/
theorem acPdhgDelta_ge_three_le (hTraj : IsAcPdhgTraj X Y f g A yTilde₀ μ_d β η τ x xBar y)
    (hStep : IsAcPdhgStepCond A μ_d β₀ β η τ y) {t : ℕ} (ht : 3 ≤ t) :
    acPdhgDelta A η τ x xBar y t ≤
      (1 / 4) * ‖x (t - 1) - xBar (t - 2)‖ ^ 2 - (1 / 4) * ‖x t - xBar (t - 1)‖ ^ 2 := by
  obtain ⟨_, hβ0, hβ1, _, _, hβ_ge, hη_pos, hτ_nn, _, _, h3⟩ := hStep
  obtain ⟨_, _, hcap⟩ := h3 t ht
  have hηt : 0 < η t := hη_pos t (by omega)
  have hτ_prev : 0 ≤ τ (t - 1) := hτ_nn (t - 1) (by omega)
  set L := localOpNormEst A (y (t - 2)) (y (t - 1))
  set dy := ‖y (t - 1) - y (t - 2)‖
  have hcs : ⟪(ContinuousLinearMap.adjoint A) (y (t - 1) - y (t - 2)), x (t - 1) - x t⟫_ℝ ≤
      L * dy * ‖x (t - 1) - x t‖ :=
    (real_inner_le_norm _ _).trans_eq (by rw [norm_adjoint_sub_eq_localOpNormEst_mul])
  rcases hτ_prev.eq_or_lt with hτ0 | hτ_pos
  · have hL0 : L = 0 := sq_eq_zero_iff.1 (le_antisymm
      (nonpos_of_mul_nonpos_left (show L ^ 2 * (4 * η t) ≤ 0 by linarith) (by positivity))
      (sq_nonneg L))
    rw [acPdhgDelta_def, ← hτ0]
    have h1 : η t * ⟪(ContinuousLinearMap.adjoint A) (y (t - 1) - y (t - 2)), x (t - 1) - x t⟫_ℝ ≤
        0 := mul_nonpos_of_nonneg_of_nonpos hηt.le (by simpa [hL0] using hcs)
    linarith [sq_nonneg ‖x (t - 1) - xBar (t - 2)‖, sq_nonneg ‖x t - xBar (t - 1)‖]
  · have hyoung : η t * (L * dy * ‖x (t - 1) - x t‖) - (η t * τ (t - 1) / 2) * dy ^ 2 ≤
        (η t * L ^ 2 / (2 * τ (t - 1))) * ‖x (t - 1) - x t‖ ^ 2 := by
      have hsq : 0 ≤ (η t / (2 * τ (t - 1))) * (τ (t - 1) * dy - L * ‖x (t - 1) - x t‖) ^ 2 := by
        positivity
      have hid : (η t * L ^ 2 / (2 * τ (t - 1))) * ‖x (t - 1) - x t‖ ^ 2 -
          (η t * (L * dy * ‖x (t - 1) - x t‖) - (η t * τ (t - 1) / 2) * dy ^ 2) =
          (η t / (2 * τ (t - 1))) * (τ (t - 1) * dy - L * ‖x (t - 1) - x t‖) ^ 2 := by
        field_simp [hτ_pos.ne']; ring
      linarith
    have hbar_prev : xBar (t - 1) = (1 - β₀) • xBar (t - 2) + β₀ • x (t - 1) := by
      have h := hTraj.xBar_eq (t := t - 1) (by omega)
      rwa [show t - 1 - 1 = t - 2 by omega, hβ_ge (t - 1) (by omega)] at h
    have hvec : x (t - 1) - x t =
        (1 - β₀) • (x (t - 1) - xBar (t - 2)) + (xBar (t - 1) - x t) := by rw [hbar_prev]; module
    have hsplit_norm : ‖x (t - 1) - x t‖ ^ 2 ≤
        2 * (1 - β₀) ^ 2 * ‖x (t - 1) - xBar (t - 2)‖ ^ 2 + 2 * ‖x t - xBar (t - 1)‖ ^ 2 :=
      (norm_sub_sq_le_two_mul_one_sub_sq_add hvec).trans_eq (by rw [norm_sub_rev (xBar (t - 1))])
    have hratio : η t * L ^ 2 / τ (t - 1) ≤ 1 / 4 := (div_le_iff₀ hτ_pos).2 (by linarith)
    have hc1 : (1 - β₀) ^ 2 * (η t * L ^ 2 / τ (t - 1)) ≤ 1 / 4 := by
      have : (1 - β₀) ^ 2 ≤ 1 := by nlinarith
      have : 0 ≤ η t * L ^ 2 / τ (t - 1) := by positivity
      nlinarith
    rw [acPdhgDelta_def, show ‖y (t - 2) - y (t - 1)‖ = dy from norm_sub_rev _ _]
    have hcs_mul := mul_le_mul_of_nonneg_left hcs hηt.le
    have hsplit_mul := mul_le_mul_of_nonneg_left hsplit_norm
      (by positivity : 0 ≤ η t * L ^ 2 / (2 * τ (t - 1)))
    have hb1 := mul_le_mul_of_nonneg_right hc1 (sq_nonneg ‖x (t - 1) - xBar (t - 2)‖)
    have hb2 := mul_le_mul_of_nonneg_right
      (show η t * L ^ 2 / τ (t - 1) - 1 / 2 ≤ -(1 / 4) by linarith)
      (sq_nonneg ‖x t - xBar (t - 1)‖)
    linarith [show (η t * L ^ 2 / (2 * τ (t - 1))) *
        (2 * (1 - β₀) ^ 2 * ‖x (t - 1) - xBar (t - 2)‖ ^ 2 + 2 * ‖x t - xBar (t - 1)‖ ^ 2) -
        (1 / 2) * ‖x t - xBar (t - 1)‖ ^ 2 =
      ((1 - β₀) ^ 2 * (η t * L ^ 2 / τ (t - 1))) * ‖x (t - 1) - xBar (t - 2)‖ ^ 2 +
        (η t * L ^ 2 / τ (t - 1) - 1 / 2) * ‖x t - xBar (t - 1)‖ ^ 2 by ring]

/-- Initial cross-term bound on `acPdhgDelta` at `t = 2`. -/
theorem acPdhgDelta_two_le (hTraj : IsAcPdhgTraj X Y f g A yTilde₀ μ_d β η τ x xBar y)
    (hg : ConvexOn ℝ Y g) (hStep : IsAcPdhgStepCond A μ_d β₀ β η τ y) :
    acPdhgDelta A η τ x xBar y 2 ≤
      (5 * η 2 * (localOpNormEst A (y 0) (y 1)) ^ 2 / (4 * μ_d)) * ‖x 1 - x 0‖ ^ 2 -
        (1 / 4) * ‖x 2 - xBar 1‖ ^ 2 := by
  obtain ⟨hμ, _, _, hτ₁, hβ_one, _, hη_pos, _, _, hcap2, _⟩ := hStep
  have hη2 : 0 < η 2 := hη_pos 2 (by omega)
  set L₁ := localOpNormEst A (y 0) (y 1)
  have hy10 := acPdhg_norm_dual_step_one_le hTraj hg hμ hτ₁
  have hxBar1 : xBar 1 = x 0 := hTraj.xBar_one_eq_x_zero hβ_one
  have htri : ‖x 1 - x 2‖ ≤ ‖x 1 - x 0‖ + ‖x 2 - xBar 1‖ := by
    rw [hxBar1, show x 1 - x 2 = (x 1 - x 0) + (x 0 - x 2) by abel]
    exact (norm_add_le _ _).trans_eq (by rw [norm_sub_rev (x 0) (x 2)])
  have hL_nn : 0 ≤ L₁ := localOpNormEst_nonneg A (y 0) (y 1)
  have hcs : η 2 * ⟪(ContinuousLinearMap.adjoint A) (y 1 - y 0), x 1 - x 2⟫_ℝ ≤
      (η 2 * L₁ ^ 2 / μ_d) * (‖x 1 - x 0‖ * (‖x 1 - x 0‖ + ‖x 2 - xBar 1‖)) := by
    refine (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hη2.le).trans ?_
    rw [norm_adjoint_sub_eq_localOpNormEst_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hy10 hL_nn) htri
      (norm_nonneg _) (by positivity)) hη2.le).trans_eq (by ring)
  have hyoung : ‖x 1 - x 0‖ * (‖x 1 - x 0‖ + ‖x 2 - xBar 1‖) ≤
      (5 / 4) * ‖x 1 - x 0‖ ^ 2 + ‖x 2 - xBar 1‖ ^ 2 := by
    nlinarith [sq_nonneg ((1 / 2) * ‖x 1 - x 0‖ - ‖x 2 - xBar 1‖)]
  have hcs' := hcs.trans (mul_le_mul_of_nonneg_left hyoung (by positivity : 0 ≤ η 2 * L₁ ^ 2 / μ_d))
  have hratio : η 2 * L₁ ^ 2 / μ_d ≤ 1 / 4 := (div_le_iff₀ hμ).2 (by linarith)
  have hdrop := mul_le_mul_of_nonneg_right (show η 2 * L₁ ^ 2 / μ_d - 1 / 2 ≤ -(1 / 4) by linarith)
    (sq_nonneg ‖x 2 - xBar 1‖)
  rw [acPdhgDelta_def]
  simp only [show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl, hτ₁, mul_zero, zero_div, zero_mul,
    sub_zero]
  linarith [show (η 2 * L₁ ^ 2 / μ_d) * ((5 / 4) * ‖x 1 - x 0‖ ^ 2 + ‖x 2 - xBar 1‖ ^ 2) =
    (5 * η 2 * L₁ ^ 2 / (4 * μ_d)) * ‖x 1 - x 0‖ ^ 2 +
      (η 2 * L₁ ^ 2 / μ_d) * ‖x 2 - xBar 1‖ ^ 2 by ring]

/-- Telescoping sum bound for `∑ t ∈ Finset.Icc 2 (k + 1), acPdhgDelta A η τ x xBar y t` (`1 ≤ k`).
-/
theorem acPdhg_sum_delta_le (hTraj : IsAcPdhgTraj X Y f g A yTilde₀ μ_d β η τ x xBar y)
    (hg : ConvexOn ℝ Y g) (hStep : IsAcPdhgStepCond A μ_d β₀ β η τ y) {k : ℕ} (hk : 1 ≤ k) :
    ∑ t ∈ Finset.Icc 2 (k + 1), acPdhgDelta A η τ x xBar y t ≤
      (5 * η 2 * (localOpNormEst A (y 0) (y 1)) ^ 2 / (4 * μ_d)) * ‖x 1 - x 0‖ ^ 2 -
        (1 / 4) * ‖x (k + 1) - xBar k‖ ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simpa using acPdhgDelta_two_le hTraj hg hStep
  | succ n ih =>
    have hstep := acPdhgDelta_ge_three_le hTraj hStep (t := n + 3) (by omega)
    simp only [show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega] at hstep
    have ih' := ih (Nat.le_add_left 1 n)
    rw [show n + 1 + 1 + 1 = n + 3 by omega, Finset.sum_Icc_succ_top (by omega : 2 ≤ n + 3)]
    rw [show n + 1 + 1 = n + 2 by omega] at ih' ⊢; linarith

/-- Sharp main AC-PDHG primal-dual gap bound retaining `- ‖x (k + 1) - xBar k‖ ^ 2 / 4`. -/
theorem acPdhg_main_gap_bound_sharp (hTraj : IsAcPdhgTraj X Y f g A yTilde₀ μ_d β η τ x xBar y)
    (hf : ConvexOn ℝ X f) (hg : ConvexOn ℝ Y g) (hStep : IsAcPdhgStepCond A μ_d β₀ β η τ y)
    {k : ℕ} (hk : 1 ≤ k) {z : E × F} (hz : z ∈ X ×ˢ Y) :
    primalDualGap f g A (ergodicIterate η x k, ergodicIterate η y k) z -
        (μ_d / 2) * ‖yTilde₀ - z.2‖ ^ 2 +
        (μ_d / 2) * ‖yTilde₀ - ergodicIterate η y k‖ ^ 2 +
        (μ_d / 2) * ‖dualTildeIterate μ_d η τ y k - z.2‖ ^ 2 ≤
      (shiftedStepSum η k)⁻¹ *
        ((1 / (2 * β₀)) * ‖x 0 - z.1‖ ^ 2 +
          ((5 * η 2 * (localOpNormEst A (y 0) (y 1)) ^ 2) / (4 * μ_d) - η 2 / (2 * η 1)) *
            ‖x 1 - x 0‖ ^ 2 -
          ‖x (k + 1) - xBar k‖ ^ 2 / 4 - (1 / (2 * β₀)) * ‖xBar (k + 1) - z.1‖ ^ 2) := by
  have hrec := acPdhg_ergodic_gap_recurrence hTraj hf hg hStep hk hz.1 hz.2
  have hdelta := acPdhg_sum_delta_le hTraj hg hStep hk
  obtain ⟨_, _, _, _, hβ_one, _, hη_pos, _, _, _, _⟩ := hStep
  have hη1 : 0 < η 1 := hη_pos 1 le_rfl
  have hη2 : 0 < η 2 := hη_pos 2 (by omega)
  have hextra : 0 ≤ (η 2 / (2 * η 1)) * ‖x 2 - x 1‖ ^ 2 := by positivity
  have hS_pos : 0 < shiftedStepSum η k :=
    shiftedStepSum_pos hk (fun s _ ↦ hη_pos (s + 1) (by omega))
  rw [hTraj.xBar_one_eq_x_zero hβ_one] at hrec
  rw [le_inv_mul_iff₀ hS_pos]; linarith

/-- Main ergodic primal-dual gap bound for AC-PDHG (`1 ≤ k`, hence in particular for all `k ≥ 2`).
-/
theorem acPdhg_main_gap_bound (hTraj : IsAcPdhgTraj X Y f g A yTilde₀ μ_d β η τ x xBar y)
    (hf : ConvexOn ℝ X f) (hg : ConvexOn ℝ Y g) (hStep : IsAcPdhgStepCond A μ_d β₀ β η τ y)
    {k : ℕ} (hk : 1 ≤ k) {z : E × F} (hz : z ∈ X ×ˢ Y) :
    primalDualGap f g A (ergodicIterate η x k, ergodicIterate η y k) z -
        (μ_d / 2) * ‖yTilde₀ - z.2‖ ^ 2 +
        (μ_d / 2) * ‖yTilde₀ - ergodicIterate η y k‖ ^ 2 +
        (μ_d / 2) * ‖dualTildeIterate μ_d η τ y k - z.2‖ ^ 2 ≤
      (shiftedStepSum η k)⁻¹ *
        ((1 / (2 * β₀)) * ‖x 0 - z.1‖ ^ 2 +
          ((5 * η 2 * (localOpNormEst A (y 0) (y 1)) ^ 2) / (4 * μ_d) - η 2 / (2 * η 1)) *
            ‖x 1 - x 0‖ ^ 2 - (1 / (2 * β₀)) * ‖xBar (k + 1) - z.1‖ ^ 2) := by
  refine (acPdhg_main_gap_bound_sharp hTraj hf hg hStep hk hz).trans ?_
  have hS_pos : 0 < shiftedStepSum η k :=
    shiftedStepSum_pos hk (fun s _ ↦ hStep.2.2.2.2.2.2.1 (s + 1) (by omega))
  have hnn : 0 ≤ ‖x (k + 1) - xBar k‖ ^ 2 / 4 := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hS_pos.le)

/-! ### 5. Line-Search-Free Adaptive Stepsize Policy, Complexity, and Unbounded Perturbation -/

/-- Running operator-norm estimator `\widehat L_{A, t}` along the dual sequence `y`. -/
noncomputable def acPdhgMaxOpEst (A : E →L[ℝ] F) (μ_d β₀ η₁ : ℝ) (y : ℕ → F) (t : ℕ) : ℝ :=
  Real.sqrt (μ_d * adaptiveMaxEst β₀ η₁
    (fun s ↦ (localOpNormEst A (y (s - 1)) (y s)) ^ 2 / μ_d) t)

/-- Defining formula for `acPdhgMaxOpEst`. -/
theorem acPdhgMaxOpEst_def (A : E →L[ℝ] F) (μ_d β₀ η₁ : ℝ) (y : ℕ → F) (t : ℕ) :
    acPdhgMaxOpEst A μ_d β₀ η₁ y t =
      Real.sqrt (μ_d * adaptiveMaxEst β₀ η₁
        (fun s ↦ (localOpNormEst A (y (s - 1)) (y s)) ^ 2 / μ_d) t) := rfl

/-- Nonnegativity of `acPdhgMaxOpEst`. -/
theorem acPdhgMaxOpEst_nonneg (A : E →L[ℝ] F) (μ_d β₀ η₁ : ℝ) (y : ℕ → F) (t : ℕ) :
    0 ≤ acPdhgMaxOpEst A μ_d β₀ η₁ y t := Real.sqrt_nonneg _

/-- Exact square identity `(acPdhgMaxOpEst A μ_d β₀ η₁ y t) ^ 2 = μ_d * adaptiveMaxEst ... t`. -/
theorem acPdhgMaxOpEst_sq (hμ : 0 < μ_d) (hβ1 : β₀ < 1) (hη₁ : 0 < η₁) (y : ℕ → F) (t : ℕ) :
    (acPdhgMaxOpEst A μ_d β₀ η₁ y t) ^ 2 =
      μ_d * adaptiveMaxEst β₀ η₁ (fun s ↦ (localOpNormEst A (y (s - 1)) (y s)) ^ 2 / μ_d) t :=
  Real.sq_sqrt (mul_nonneg hμ.le (adaptiveMaxEst_pos hβ1 hη₁ _ t).le)

/-- Strict positivity of `acPdhgMaxOpEst` when `0 < μ_d`, `β₀ < 1`, and `0 < η₁`. -/
theorem acPdhgMaxOpEst_pos (hμ : 0 < μ_d) (hβ1 : β₀ < 1) (hη₁ : 0 < η₁) (y : ℕ → F) (t : ℕ) :
    0 < acPdhgMaxOpEst A μ_d β₀ η₁ y t :=
  Real.sqrt_pos.2 (mul_pos hμ (adaptiveMaxEst_pos hβ1 hη₁ _ t))

/-- Initial value `acPdhgMaxOpEst A μ_d β₀ η₁ y 0 = √(μ_d / (4 * (1 - β₀) * η₁))`. -/
@[simp, grind =]
theorem acPdhgMaxOpEst_zero (A : E →L[ℝ] F) (μ_d β₀ η₁ : ℝ) (y : ℕ → F) :
    acPdhgMaxOpEst A μ_d β₀ η₁ y 0 = Real.sqrt (μ_d / (4 * (1 - β₀) * η₁)) := by
  rw [acPdhgMaxOpEst_def, adaptiveMaxEst_zero, mul_one_div]

/-- Step-`t + 1` recurrence `acPdhgMaxOpEst ... (t + 1) = max (acPdhgMaxOpEst ... t) L_{A, t + 1}`.
-/
theorem acPdhgMaxOpEst_succ (hμ : 0 < μ_d) (hβ1 : β₀ < 1) (hη₁ : 0 < η₁) (y : ℕ → F) (t : ℕ) :
    acPdhgMaxOpEst A μ_d β₀ η₁ y (t + 1) =
      max (acPdhgMaxOpEst A μ_d β₀ η₁ y t) (localOpNormEst A (y t) (y (t + 1))) := by
  have ha_nn : 0 ≤ acPdhgMaxOpEst A μ_d β₀ η₁ y t := acPdhgMaxOpEst_nonneg _ _ _ _ _ _
  have hb_nn : 0 ≤ localOpNormEst A (y t) (y (t + 1)) := localOpNormEst_nonneg _ _ _
  rw [← Real.sqrt_sq (le_max_of_le_left ha_nn)]
  have hsq_max : (max (acPdhgMaxOpEst A μ_d β₀ η₁ y t) (localOpNormEst A (y t) (y (t + 1)))) ^ 2 =
      max ((acPdhgMaxOpEst A μ_d β₀ η₁ y t) ^ 2) ((localOpNormEst A (y t) (y (t + 1))) ^ 2) := by
    rcases le_total (acPdhgMaxOpEst A μ_d β₀ η₁ y t) (localOpNormEst A (y t) (y (t + 1))) with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ ha_nn h 2)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ hb_nn h 2)]
  rw [acPdhgMaxOpEst_def, adaptiveMaxEst_succ, mul_max_of_nonneg _ _ hμ.le, hsq_max,
    acPdhgMaxOpEst_sq hμ hβ1 hη₁]
  congr 2; simp only [Nat.add_sub_cancel]; exact mul_div_cancel₀ _ hμ.ne'

/-- Explicit running-maximum characterization of `acPdhgMaxOpEst`. -/
theorem acPdhgMaxOpEst_eq_fold_max (hμ : 0 < μ_d) (hβ1 : β₀ < 1) (hη₁ : 0 < η₁) (y : ℕ → F)
    (t : ℕ) :
    acPdhgMaxOpEst A μ_d β₀ η₁ y t =
      (Finset.Icc 1 t).fold max (Real.sqrt (μ_d / (4 * (1 - β₀) * η₁)))
        (fun s ↦ localOpNormEst A (y (s - 1)) (y s)) := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [acPdhgMaxOpEst_succ hμ hβ1 hη₁, ih]
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext s; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hIcc, Finset.fold_insert (by simp), Nat.add_sub_cancel, max_comm]

/-- Uniform upper bound `acPdhgMaxOpEst A μ_d β₀ η₁ y t ≤ max √(μ_d / (4(1 - β₀)η₁)) ‖A‖`. -/
theorem acPdhgMaxOpEst_le_max_opNorm (hμ : 0 < μ_d) (hβ1 : β₀ < 1) (hη₁ : 0 < η₁) (y : ℕ → F)
    (t : ℕ) :
    acPdhgMaxOpEst A μ_d β₀ η₁ y t ≤ max (Real.sqrt (μ_d / (4 * (1 - β₀) * η₁))) ‖A‖ := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [acPdhgMaxOpEst_succ hμ hβ1 hη₁]
    exact max_le ih ((localOpNormEst_le_opNorm A (y n) (y (n + 1))).trans (le_max_right _ _))

/-- The adaptive stepsize policy `IsAcPdhgAdaptiveParam` satisfies `IsAcPdhgStepCond`. -/
theorem acPdhgAdaptiveParam_toStepCond (hAdapt : IsAcPdhgAdaptiveParam A μ_d β₀ α η₁ β η τ y) :
    IsAcPdhgStepCond A μ_d β₀ β η τ y := by
  obtain ⟨hμ, hβ0, hβ_le, hα0, hα1, hη₁, hβ_one, hβ_ge, rfl, rfl⟩ := hAdapt
  have hβ1 : β₀ < 1 := lt_of_le_of_lt hβ_le
    (by linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 6)])
  let M : ℕ → ℝ := fun s ↦ (localOpNormEst A (y (s - 1)) (y s)) ^ 2 / μ_d
  have hM : ∀ s, 0 ≤ M s := fun s ↦ div_nonneg (sq_nonneg _) hμ.le
  have hpos := adaptive_pos_and_tau_bounds hμ hβ1 hα0 hα1 hη₁ hM
  have hsc := adaptive_satisfies_step_conditions hμ hβ_le hα0 hα1 hη₁ hM
  refine ⟨hμ, hβ0, hβ1, hsc.1, hβ_one, hβ_ge, hpos.1, ?_, hsc.2.1, ?_, fun t ht ↦ ?_⟩
  · intro t ht; rcases eq_or_lt_of_le ht with rfl | ht2
    · simp
    · exact hμ.le.trans (hpos.2.1 t ht2).1
  · have hmul := mul_le_mul_of_nonneg_right hsc.2.2.1 hμ.le
    dsimp only [M] at hmul; simp only [Nat.sub_self] at hmul
    exact (by field_simp [hμ.ne'] : 4 * (localOpNormEst A (y 0) (y 1)) ^ 2 *
      adaptiveEta μ_d β₀ α η₁ M 2 =
      (4 * ((localOpNormEst A (y 0) (y 1)) ^ 2 / μ_d) * adaptiveEta μ_d β₀ α η₁ M 2) * μ_d).trans_le
      (hmul.trans_eq (one_mul μ_d))
  · obtain ⟨hc1, hc2, hc3⟩ := hsc.2.2.2 t ht
    have hτp : 0 < adaptiveTau μ_d β₀ α η₁ M (t - 1) :=
      lt_of_lt_of_le hμ (hpos.2.1 (t - 1) (by omega)).1
    have hc2_mul : adaptiveTau μ_d β₀ α η₁ M (t - 1) * adaptiveEta μ_d β₀ α η₁ M t ≤
        (adaptiveTau μ_d β₀ α η₁ M (t - 2) + μ_d) * adaptiveEta μ_d β₀ α η₁ M (t - 1) := by
      have h := mul_le_mul_of_nonneg_left hc2 hτp.le
      rwa [← mul_assoc, mul_div_cancel₀ _ hτp.ne'] at h
    dsimp only [M] at hc3; rw [show t - 1 - 1 = t - 2 by omega] at hc3
    have heq : 4 * μ_d * ((localOpNormEst A (y (t - 2)) (y (t - 1))) ^ 2 / μ_d) *
        adaptiveEta μ_d β₀ α η₁ M t =
        4 * (localOpNormEst A (y (t - 2)) (y (t - 1))) ^ 2 * adaptiveEta μ_d β₀ α η₁ M t := by
      field_simp [hμ.ne']
    exact ⟨hc1, hc2_mul, heq ▸ hc3⟩

/-- Inductive lower bound on the adaptive primal stepsize `η t` (`t ≥ 2`) in terms of
`acPdhgMaxOpEst`. -/
theorem acPdhg_adaptive_eta_lower_bound (hAdapt : IsAcPdhgAdaptiveParam A μ_d β₀ α η₁ β η τ y)
    {t : ℕ} (ht : 2 ≤ t) :
    ((3 + α * ((t : ℝ) - 3)) * μ_d) / (12 * (acPdhgMaxOpEst A μ_d β₀ η₁ y (t - 1)) ^ 2) ≤ η t := by
  obtain ⟨hμ, _, hβ_le, hα0, hα1, hη₁, _, _, rfl, _⟩ := hAdapt
  have hβ1 : β₀ < 1 := lt_of_le_of_lt hβ_le
    (by linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 6)])
  rw [acPdhgMaxOpEst_sq hμ hβ1 hη₁]
  refine (adaptiveEta_ge hμ hβ1 hα0 hα1 hη₁
    (fun s ↦ div_nonneg (sq_nonneg _) hμ.le) t ht).trans_eq' ?_
  field_simp [hμ.ne']

/-- Adaptive ergodic primal-dual gap bound for AC-PDHG (guarded with `max (...) 0` around the
bracketed numerator). -/
theorem acPdhg_adaptive_gap_bound (hTraj : IsAcPdhgTraj X Y f g A yTilde₀ μ_d β η τ x xBar y)
    (hf : ConvexOn ℝ X f) (hg : ConvexOn ℝ Y g)
    (hAdapt : IsAcPdhgAdaptiveParam A μ_d β₀ α η₁ β η τ y)
    {k : ℕ} (hk : 1 ≤ k) {z : E × F} (hz : z ∈ X ×ˢ Y) :
    primalDualGap f g A (ergodicIterate η x k, ergodicIterate η y k) z -
        (μ_d / 2) * ‖yTilde₀ - z.2‖ ^ 2 +
        (μ_d / 2) * ‖yTilde₀ - ergodicIterate η y k‖ ^ 2 +
        (μ_d / 2) * ‖dualTildeIterate μ_d η τ y k - z.2‖ ^ 2 ≤
      (12 * (acPdhgMaxOpEst A μ_d β₀ η₁ y k) ^ 2) /
          (μ_d * (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) *
        max ((‖x 0 - z.1‖ ^ 2 - ‖xBar (k + 1) - z.1‖ ^ 2) / β₀ +
          η 2 * ((5 * (localOpNormEst A (y 0) (y 1)) ^ 2) / (2 * μ_d) - 1 / η₁) *
            ‖x 1 - x 0‖ ^ 2) 0 := by
  have hStep := acPdhgAdaptiveParam_toStepCond hAdapt
  have hmain := acPdhg_main_gap_bound hTraj hf hg hStep hk hz
  obtain ⟨hμ, _, hβ_le, hα0, hα1, hη₁, _, _, hη_eq, _⟩ := hAdapt
  have hβ1 : β₀ < 1 := lt_of_le_of_lt hβ_le
    (by linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 6)])
  let M : ℕ → ℝ := fun s ↦ (localOpNormEst A (y (s - 1)) (y s)) ^ 2 / μ_d
  have hη1_val : η 1 = η₁ := by rw [hη_eq, adaptiveEta_one]
  set B := (‖x 0 - z.1‖ ^ 2 - ‖xBar (k + 1) - z.1‖ ^ 2) / β₀ +
    η 2 * ((5 * (localOpNormEst A (y 0) (y 1)) ^ 2) / (2 * μ_d) - 1 / η₁) * ‖x 1 - x 0‖ ^ 2
  have hnum_eq : (1 / (2 * β₀)) * ‖x 0 - z.1‖ ^ 2 +
      ((5 * η 2 * (localOpNormEst A (y 0) (y 1)) ^ 2) / (4 * μ_d) - η 2 / (2 * η 1)) *
        ‖x 1 - x 0‖ ^ 2 - (1 / (2 * β₀)) * ‖xBar (k + 1) - z.1‖ ^ 2 = (1 / 2) * B := by
    rw [hη1_val]; dsimp only [B]; ring
  have hS_pos : 0 < shiftedStepSum η k :=
    shiftedStepSum_pos hk (fun s _ ↦ hStep.2.2.2.2.2.2.1 (s + 1) (by omega))
  have hle_max : (shiftedStepSum η k)⁻¹ * ((1 / 2) * B) ≤
      ((1 / 2) * max B 0) / shiftedStepSum η k := by
    rw [le_div_iff₀ hS_pos, mul_comm _ (shiftedStepSum η k), ← mul_assoc,
      mul_inv_cancel₀ hS_pos.ne', one_mul]
    exact mul_le_mul_of_nonneg_left (le_max_left B 0) (by positivity)
  have hdiv : ((1 / 2) * max B 0) / shiftedStepSum η k ≤
      (24 * adaptiveMaxEst β₀ η₁ M k / (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) *
        ((1 / 2) * max B 0) := by
    rw [hη_eq]
    exact div_shiftedStepSum_adaptiveEta_le hμ hβ1 hα0 hα1 hη₁
      (fun s ↦ div_nonneg (sq_nonneg _) hμ.le) hk (by positivity)
  rw [hnum_eq] at hmain
  refine (hmain.trans (hle_max.trans hdiv)).trans_eq ?_
  generalize max B 0 = MB
  rw [acPdhgMaxOpEst_sq hμ hβ1 hη₁]; field_simp [hμ.ne']; ring

/-- Un-guarded corollary of `acPdhg_adaptive_gap_bound` when the bracketed numerator is
nonnegative. -/
theorem acPdhg_adaptive_gap_bound_of_nonneg
    (hTraj : IsAcPdhgTraj X Y f g A yTilde₀ μ_d β η τ x xBar y)
    (hf : ConvexOn ℝ X f) (hg : ConvexOn ℝ Y g)
    (hAdapt : IsAcPdhgAdaptiveParam A μ_d β₀ α η₁ β η τ y)
    {k : ℕ} (hk : 1 ≤ k) {z : E × F} (hz : z ∈ X ×ˢ Y)
    (hB_nn : 0 ≤ (‖x 0 - z.1‖ ^ 2 - ‖xBar (k + 1) - z.1‖ ^ 2) / β₀ +
      η 2 * ((5 * (localOpNormEst A (y 0) (y 1)) ^ 2) / (2 * μ_d) - 1 / η₁) * ‖x 1 - x 0‖ ^ 2) :
    primalDualGap f g A (ergodicIterate η x k, ergodicIterate η y k) z -
        (μ_d / 2) * ‖yTilde₀ - z.2‖ ^ 2 +
        (μ_d / 2) * ‖yTilde₀ - ergodicIterate η y k‖ ^ 2 +
        (μ_d / 2) * ‖dualTildeIterate μ_d η τ y k - z.2‖ ^ 2 ≤
      (12 * (acPdhgMaxOpEst A μ_d β₀ η₁ y k) ^ 2) /
          (μ_d * (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) *
        ((‖x 0 - z.1‖ ^ 2 - ‖xBar (k + 1) - z.1‖ ^ 2) / β₀ +
          η 2 * ((5 * (localOpNormEst A (y 0) (y 1)) ^ 2) / (2 * μ_d) - 1 / η₁) *
            ‖x 1 - x 0‖ ^ 2) := by
  simpa only [max_eq_left hB_nn] using acPdhg_adaptive_gap_bound hTraj hf hg hAdapt hk hz

/-- Verbatim bounded-domain ergodic primal-dual gap guarantee for AC-PDHG. -/
theorem acPdhg_bounded_primal_dual_gap {D_X D_Y : ℝ}
    (hTraj : IsAcPdhgTraj X Y f g A yTilde₀ μ_d β η τ x xBar y)
    (hf : ConvexOn ℝ X f) (hg : ConvexOn ℝ Y g)
    (hAdapt : IsAcPdhgAdaptiveParam A μ_d β₀ α η₁ β η τ y)
    (hDX : ∀ x' ∈ X, ‖x' - x 0‖ ^ 2 ≤ D_X ^ 2) (hDY : ∀ y' ∈ Y, ‖y' - yTilde₀‖ ^ 2 ≤ D_Y ^ 2)
    {k : ℕ} (hk : 1 ≤ k) {z : E × F} (hz : z ∈ X ×ˢ Y) :
    primalDualGap f g A (ergodicIterate η x k, ergodicIterate η y k) z ≤
      (12 * (acPdhgMaxOpEst A μ_d β₀ η₁ y k) ^ 2) /
          (μ_d * (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) *
        (1 / β₀ + 5 / 8) * D_X ^ 2 + (μ_d / 2) * D_Y ^ 2 := by
  have hgap := acPdhg_adaptive_gap_bound hTraj hf hg hAdapt hk hz
  have hStep := acPdhgAdaptiveParam_toStepCond hAdapt
  obtain ⟨hμ, hβ0, _, hα0, hα1, hη₁, _, _, _, _⟩ := hAdapt
  have hη2_pos : 0 < η 2 := hStep.2.2.2.2.2.2.1 2 (by omega)
  have hcap2 : 4 * (localOpNormEst A (y 0) (y 1)) ^ 2 * η 2 ≤ μ_d := hStep.2.2.2.2.2.2.2.2.2.1
  have hcoef_le : η 2 * ((5 * (localOpNormEst A (y 0) (y 1)) ^ 2) / (2 * μ_d) - 1 / η₁) ≤ 5 / 8 :=
    (by have : 0 ≤ η 2 * (1 / η₁) := by positivity
        linarith [show η 2 * ((5 * (localOpNormEst A (y 0) (y 1)) ^ 2) / (2 * μ_d) - 1 / η₁) =
          (5 * (localOpNormEst A (y 0) (y 1)) ^ 2 * η 2) / (2 * μ_d) - η 2 * (1 / η₁) by ring] :
      _ ≤ (5 * (localOpNormEst A (y 0) (y 1)) ^ 2 * η 2) / (2 * μ_d)).trans
      ((div_le_iff₀ (by positivity)).2 (by linarith))
  have hx0_z : ‖x 0 - z.1‖ ^ 2 ≤ D_X ^ 2 := by rw [norm_sub_rev]; exact hDX z.1 hz.1
  have hB_le : (‖x 0 - z.1‖ ^ 2 - ‖xBar (k + 1) - z.1‖ ^ 2) / β₀ +
      η 2 * ((5 * (localOpNormEst A (y 0) (y 1)) ^ 2) / (2 * μ_d) - 1 / η₁) *
        ‖x 1 - x 0‖ ^ 2 ≤ (1 / β₀ + 5 / 8) * D_X ^ 2 := by
    have h1 := div_le_div_of_nonneg_right (by linarith [sq_nonneg ‖xBar (k + 1) - z.1‖] :
      ‖x 0 - z.1‖ ^ 2 - ‖xBar (k + 1) - z.1‖ ^ 2 ≤ D_X ^ 2) hβ0.le
    have h2 := (mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hDX (x 1) (hTraj.x_mem 1)) (by norm_num : (0 : ℝ) ≤ 5 / 8))
    linarith [show D_X ^ 2 / β₀ + (5 / 8) * D_X ^ 2 = (1 / β₀ + 5 / 8) * D_X ^ 2 by ring]
  have hden_pos := mul_pos hμ (six_mul_add_alpha_mul_pos hα0 hα1 hk)
  have hmul_max := mul_le_mul_of_nonneg_left (max_le hB_le (by positivity))
    (by positivity : 0 ≤ (12 * (acPdhgMaxOpEst A μ_d β₀ η₁ y k) ^ 2) /
      (μ_d * (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))))
  have hy0_z : (μ_d / 2) * ‖yTilde₀ - z.2‖ ^ 2 ≤ (μ_d / 2) * D_Y ^ 2 := by
    rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_left (hDY z.2 hz.2) (by positivity)
  linarith [show 0 ≤ (μ_d / 2) * ‖yTilde₀ - ergodicIterate η y k‖ ^ 2 by positivity,
    show 0 ≤ (μ_d / 2) * ‖dualTildeIterate μ_d η τ y k - z.2‖ ^ 2 by positivity]

/-- Supremum form of `acPdhg_bounded_primal_dual_gap` over `X ×ˢ Y`. -/
theorem acPdhg_bounded_primal_dual_gap_sSup {D_X D_Y : ℝ}
    (hTraj : IsAcPdhgTraj X Y f g A yTilde₀ μ_d β η τ x xBar y)
    (hf : ConvexOn ℝ X f) (hg : ConvexOn ℝ Y g)
    (hAdapt : IsAcPdhgAdaptiveParam A μ_d β₀ α η₁ β η τ y)
    (hDX : ∀ x' ∈ X, ‖x' - x 0‖ ^ 2 ≤ D_X ^ 2) (hDY : ∀ y' ∈ Y, ‖y' - yTilde₀‖ ^ 2 ≤ D_Y ^ 2)
    {k : ℕ} (hk : 1 ≤ k) :
    sSup ((fun z ↦ primalDualGap f g A (ergodicIterate η x k, ergodicIterate η y k) z) ''
      (X ×ˢ Y)) ≤
      (12 * (acPdhgMaxOpEst A μ_d β₀ η₁ y k) ^ 2) /
          (μ_d * (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) *
        (1 / β₀ + 5 / 8) * D_X ^ 2 + (μ_d / 2) * D_Y ^ 2 := by
  refine csSup_le ((Set.Nonempty.prod ⟨x 0, hTraj.x_mem 0⟩ ⟨yTilde₀, hTraj.yTilde₀_mem⟩).image _) ?_
  rintro _ ⟨z, hz, rfl⟩; exact acPdhg_bounded_primal_dual_gap hTraj hf hg hAdapt hDX hDY hk hz

private lemma alpha_mul_sq_le_six_mul_add (hα1 : α ≤ 1) (k : ℕ) :
    α * (k : ℝ) ^ 2 ≤ 6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3) := by
  have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; nlinarith

/-- Explicit `O(L_bound * D_X * D_Y / ε)` iteration complexity for achieving an `ε`-optimal
saddle-point solution on bounded `X ×ˢ Y` when setting `μ_d = ε / D_Y ^ 2`. -/
theorem acPdhg_bounded_saddle_gap_complexity {D_X D_Y ε : ℝ}
    (hTraj : IsAcPdhgTraj X Y f g A yTilde₀ μ_d β η τ x xBar y)
    (hf : ConvexOn ℝ X f) (hg : ConvexOn ℝ Y g)
    (hAdapt : IsAcPdhgAdaptiveParam A μ_d β₀ α η₁ β η τ y)
    (hDX_nn : 0 ≤ D_X) (hDY_pos : 0 < D_Y) (hε : 0 < ε) (hμ_eq : μ_d = ε / D_Y ^ 2)
    (hDX : ∀ x' ∈ X, ‖x' - x 0‖ ^ 2 ≤ D_X ^ 2) (hDY : ∀ y' ∈ Y, ‖y' - yTilde₀‖ ^ 2 ≤ D_Y ^ 2)
    {k : ℕ} (hk1 : 1 ≤ k)
    (hk_iter : Real.sqrt (24 * (1 / β₀ + 5 / 8) / α) *
      max (Real.sqrt (μ_d / (4 * (1 - β₀) * η₁))) ‖A‖ * D_X * D_Y / ε ≤ (k : ℝ)) :
    ergodicIterate η x k ∈ X ∧ ergodicIterate η y k ∈ Y ∧
      ∀ z ∈ X ×ˢ Y, primalDualGap f g A (ergodicIterate η x k, ergodicIterate η y k) z ≤ ε := by
  have hStep := acPdhgAdaptiveParam_toStepCond hAdapt
  have hS_pos : 0 < shiftedStepSum η k :=
    shiftedStepSum_pos hk1 (fun s _ ↦ hStep.2.2.2.2.2.2.1 (s + 1) (by omega))
  refine ⟨ergodicIterate_mem hf.1 (fun s _ ↦ (hStep.2.2.2.2.2.2.1 (s + 1) (by omega)).le) hS_pos
      (fun s _ ↦ hTraj.x_mem s),
    ergodicIterate_mem hg.1 (fun s _ ↦ (hStep.2.2.2.2.2.2.1 (s + 1) (by omega)).le) hS_pos
      (fun s _ ↦ hTraj.y_mem s), fun z hz ↦ ?_⟩
  refine (acPdhg_bounded_primal_dual_gap hTraj hf hg hAdapt hDX hDY hk1 hz).trans ?_
  obtain ⟨hμ, hβ0, hβ_le, hα0, hα1, hη₁, _, _, _, _⟩ := hAdapt
  have hβ1 : β₀ < 1 := lt_of_le_of_lt hβ_le
    (by linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 6)])
  set L_bnd := max (Real.sqrt (μ_d / (4 * (1 - β₀) * η₁))) ‖A‖
  have hL_le : (acPdhgMaxOpEst A μ_d β₀ η₁ y k) ^ 2 ≤ L_bnd ^ 2 :=
    pow_le_pow_left₀ (acPdhgMaxOpEst_nonneg _ _ _ _ _ _)
      (acPdhgMaxOpEst_le_max_opNorm hμ hβ1 hη₁ y k) 2
  have hden_ge := mul_le_mul_of_nonneg_left (alpha_mul_sq_le_six_mul_add hα1 k) hμ.le
  have hden_pos := mul_pos hμ (six_mul_add_alpha_mul_pos hα0 hα1 hk1)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hterm2 : (μ_d / 2) * D_Y ^ 2 = ε / 2 := by rw [hμ_eq]; field_simp [hDY_pos.ne']
  have hterm1 : (12 * (acPdhgMaxOpEst A μ_d β₀ η₁ y k) ^ 2) /
      (μ_d * (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) *
      (1 / β₀ + 5 / 8) * D_X ^ 2 ≤ ε / 2 := by
    have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 12 * L_bnd ^ 2)
      (by positivity : 0 < μ_d * (α * (k : ℝ) ^ 2)) hden_ge
    have hnum : (12 * (acPdhgMaxOpEst A μ_d β₀ η₁ y k) ^ 2) /
        (μ_d * (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) ≤
        (12 * L_bnd ^ 2) / (μ_d * (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) :=
      div_le_div_of_nonneg_right (by linarith) hden_pos.le
    have h1 := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hnum.trans hdiv) (by positivity : 0 ≤ 1 / β₀ + 5 / 8))
      (sq_nonneg D_X)).trans_eq (by ring : _ =
        (12 * L_bnd ^ 2 * (1 / β₀ + 5 / 8) * D_X ^ 2) / (μ_d * (α * (k : ℝ) ^ 2)))
    refine h1.trans ((div_le_iff₀ (by positivity)).2 ?_)
    have hk_mul : Real.sqrt (24 * (1 / β₀ + 5 / 8) / α) * L_bnd * D_X * D_Y ≤ ε * (k : ℝ) := by
      linarith [(div_le_iff₀ hε).1 hk_iter]
    have hL_nn : 0 ≤ L_bnd := le_max_of_le_right (norm_nonneg A)
    have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk_mul 2) hα0.le
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), mul_pow] at hsq
    have hsimp : α * ((24 * (1 / β₀ + 5 / 8) / α) * L_bnd ^ 2 * D_X ^ 2 * D_Y ^ 2) =
        24 * (1 / β₀ + 5 / 8) * L_bnd ^ 2 * D_X ^ 2 * D_Y ^ 2 := by field_simp [hα0.ne']
    have hμD : μ_d * D_Y ^ 2 = ε := by
      rw [hμ_eq]; exact div_mul_cancel₀ ε (pow_ne_zero 2 hDY_pos.ne')
    have hrhs_eq : ε / 2 * (μ_d * (α * (k : ℝ) ^ 2)) * (2 * D_Y ^ 2) = α * (ε ^ 2 * (k : ℝ) ^ 2) :=
      (by ring : _ = α * (ε * (μ_d * D_Y ^ 2) * (k : ℝ) ^ 2)).trans (by rw [hμD]; ring)
    exact le_of_mul_le_mul_right (by linarith) (by positivity : 0 < 2 * D_Y ^ 2)
  linarith

private lemma acPdhg_step1_term_nonpos (hμ : 0 < μ_d) (hη₁ : 0 < η₁) (hη1_val : η 1 = η₁)
    (hη2 : 0 ≤ η 2) (hη₁_le : 5 * (localOpNormEst A (y 0) (y 1)) ^ 2 * η₁ ≤ 2 * μ_d)
    (x : ℕ → E) :
    ((5 * η 2 * (localOpNormEst A (y 0) (y 1)) ^ 2) / (4 * μ_d) - η 2 / (2 * η 1)) *
      ‖x 1 - x 0‖ ^ 2 ≤ 0 := by
  rw [hη1_val]
  refine mul_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  have heq : (5 * η 2 * (localOpNormEst A (y 0) (y 1)) ^ 2) / (4 * μ_d) - η 2 / (2 * η₁) =
      η 2 * (5 * (localOpNormEst A (y 0) (y 1)) ^ 2 * η₁ - 2 * μ_d) / (4 * μ_d * η₁) := by
    field_simp [hμ.ne', hη₁.ne']; ring
  rw [heq]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hη2 (by linarith))
    (by positivity)

/-- Primal perturbation vector `\delta_{x, k}` for the unbounded-domain AC-PDHG guarantee. -/
noncomputable def acPdhgPerturbX (β₀ : ℝ) (η : ℕ → ℝ) (x xBar : ℕ → E) (k : ℕ) : E :=
  (β₀ * shiftedStepSum η k)⁻¹ • (x 0 - xBar (k + 1))

omit [CompleteSpace E] in
/-- Defining formula for `acPdhgPerturbX`. -/
theorem acPdhgPerturbX_def (β₀ : ℝ) (η : ℕ → ℝ) (x xBar : ℕ → E) (k : ℕ) :
    acPdhgPerturbX β₀ η x xBar k = (β₀ * shiftedStepSum η k)⁻¹ • (x 0 - xBar (k + 1)) := rfl

/-- Dual perturbation vector `\delta_{y, k}` for the unbounded-domain AC-PDHG guarantee. -/
noncomputable def acPdhgPerturbY (μ_d : ℝ) (η τ : ℕ → ℝ) (yTilde₀ : F) (y : ℕ → F) (k : ℕ) : F :=
  μ_d • (yTilde₀ - dualTildeIterate μ_d η τ y k)

omit [CompleteSpace F] in
/-- Defining formula for `acPdhgPerturbY`. -/
theorem acPdhgPerturbY_def (μ_d : ℝ) (η τ : ℕ → ℝ) (yTilde₀ : F) (y : ℕ → F) (k : ℕ) :
    acPdhgPerturbY μ_d η τ yTilde₀ y k = μ_d • (yTilde₀ - dualTildeIterate μ_d η τ y k) := rfl

/-- Perturbed primal-dual gap guarantee for AC-PDHG on potentially unbounded feasible sets `X ×ˢ Y`
under `5 * L_{A, 1}^2 * η₁ ≤ 2 * μ_d`. -/
theorem acPdhg_unbounded_perturbed_gap_bound
    (hTraj : IsAcPdhgTraj X Y f g A yTilde₀ μ_d β η τ x xBar y)
    (hf : ConvexOn ℝ X f) (hg : ConvexOn ℝ Y g)
    (hAdapt : IsAcPdhgAdaptiveParam A μ_d β₀ α η₁ β η τ y)
    (hη₁_le : 5 * (localOpNormEst A (y 0) (y 1)) ^ 2 * η₁ ≤ 2 * μ_d)
    {k : ℕ} (hk : 1 ≤ k) {z : E × F} (hz : z ∈ X ×ˢ Y) :
    primalDualGap f g A (ergodicIterate η x k, ergodicIterate η y k) z +
        ⟪acPdhgPerturbX β₀ η x xBar k, z.1⟫_ℝ +
        ⟪acPdhgPerturbY μ_d η τ yTilde₀ y k, z.2⟫_ℝ ≤
      (12 * (acPdhgMaxOpEst A μ_d β₀ η₁ y k) ^ 2) /
          (β₀ * μ_d * (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) * ‖x 0‖ ^ 2 +
        (μ_d / 2) * ‖yTilde₀‖ ^ 2 := by
  have hStep := acPdhgAdaptiveParam_toStepCond hAdapt
  have hmain := acPdhg_main_gap_bound hTraj hf hg hStep hk hz
  obtain ⟨hμ, hβ0, hβ_le, hα0, hα1, hη₁, _, _, hη_eq, _⟩ := hAdapt
  have hβ1 : β₀ < 1 := lt_of_le_of_lt hβ_le
    (by linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 6)])
  have hη1_val : η 1 = η₁ := by rw [hη_eq, adaptiveEta_one]
  have hη2_pos : 0 < η 2 := hStep.2.2.2.2.2.2.1 2 (by omega)
  have hS_pos : 0 < shiftedStepSum η k :=
    shiftedStepSum_pos hk (fun s _ ↦ hStep.2.2.2.2.2.2.1 (s + 1) (by omega))
  have hstep1_nonpos := acPdhg_step1_term_nonpos hμ hη₁ hη1_val hη2_pos.le hη₁_le x
  have hx_diff : ‖x 0 - z.1‖ ^ 2 - ‖xBar (k + 1) - z.1‖ ^ 2 =
      ‖x 0‖ ^ 2 - ‖xBar (k + 1)‖ ^ 2 - 2 * ⟪x 0 - xBar (k + 1), z.1⟫_ℝ := by
    rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_left]; ring
  set yTilde := dualTildeIterate μ_d η τ y k
  have hy_eq : -(μ_d / 2) * ‖yTilde₀ - z.2‖ ^ 2 + (μ_d / 2) * ‖yTilde - z.2‖ ^ 2 =
      -(μ_d / 2) * ‖yTilde₀‖ ^ 2 + (μ_d / 2) * ‖yTilde‖ ^ 2 + μ_d * ⟪yTilde₀ - yTilde, z.2⟫_ℝ := by
    have hy_diff : ‖yTilde₀ - z.2‖ ^ 2 - ‖yTilde - z.2‖ ^ 2 =
        ‖yTilde₀‖ ^ 2 - ‖yTilde‖ ^ 2 - 2 * ⟪yTilde₀ - yTilde, z.2⟫_ℝ := by
      rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_left]; ring
    linarith [congrArg (fun u ↦ -(μ_d / 2) * u) hy_diff]
  have hraw : primalDualGap f g A (ergodicIterate η x k, ergodicIterate η y k) z +
      ⟪acPdhgPerturbX β₀ η x xBar k, z.1⟫_ℝ + ⟪acPdhgPerturbY μ_d η τ yTilde₀ y k, z.2⟫_ℝ ≤
      ((1 / (2 * β₀)) * ‖x 0‖ ^ 2) / shiftedStepSum η k + (μ_d / 2) * ‖yTilde₀‖ ^ 2 := by
    have h1 : (shiftedStepSum η k)⁻¹ *
        ((1 / (2 * β₀)) * ‖x 0 - z.1‖ ^ 2 +
          ((5 * η 2 * (localOpNormEst A (y 0) (y 1)) ^ 2) / (4 * μ_d) - η 2 / (2 * η 1)) *
            ‖x 1 - x 0‖ ^ 2 - (1 / (2 * β₀)) * ‖xBar (k + 1) - z.1‖ ^ 2) ≤
        ((1 / (2 * β₀)) * ‖x 0‖ ^ 2) / shiftedStepSum η k -
          (β₀ * shiftedStepSum η k)⁻¹ * ⟪x 0 - xBar (k + 1), z.1⟫_ℝ := by
      have hdrop_xBar : 0 ≤ (shiftedStepSum η k)⁻¹ * ((1 / (2 * β₀)) * ‖xBar (k + 1)‖ ^ 2) := by
        positivity
      have hdrop_step1 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hS_pos.le) hstep1_nonpos
      have halg : (shiftedStepSum η k)⁻¹ *
          ((1 / (2 * β₀)) * (‖x 0 - z.1‖ ^ 2 - ‖xBar (k + 1) - z.1‖ ^ 2)) =
          ((1 / (2 * β₀)) * ‖x 0‖ ^ 2) / shiftedStepSum η k -
            (shiftedStepSum η k)⁻¹ * ((1 / (2 * β₀)) * ‖xBar (k + 1)‖ ^ 2) -
            (β₀ * shiftedStepSum η k)⁻¹ * ⟪x 0 - xBar (k + 1), z.1⟫_ℝ := by
        rw [hx_diff]; field_simp [hβ0.ne', hS_pos.ne']
      linarith
    rw [acPdhgPerturbX_def, real_inner_smul_left, acPdhgPerturbY_def, real_inner_smul_left]
    linarith [show 0 ≤ (μ_d / 2) * ‖yTilde₀ - ergodicIterate η y k‖ ^ 2 by positivity,
      show 0 ≤ (μ_d / 2) * ‖yTilde‖ ^ 2 by positivity]
  refine hraw.trans ?_
  have hdiv : ((1 / (2 * β₀)) * ‖x 0‖ ^ 2) / shiftedStepSum η k ≤
      (12 * (acPdhgMaxOpEst A μ_d β₀ η₁ y k) ^ 2) /
        (β₀ * μ_d * (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) * ‖x 0‖ ^ 2 := by
    rw [hη_eq]
    refine (div_shiftedStepSum_adaptiveEta_le hμ hβ1 hα0 hα1 hη₁
      (fun s ↦ div_nonneg (sq_nonneg _) hμ.le) hk (by positivity)).trans_eq ?_
    rw [acPdhgMaxOpEst_sq hμ hβ1 hη₁]; field_simp [hμ.ne', hβ0.ne']; ring
  linarith

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt a + Real.sqrt b)]
  refine Real.sqrt_le_sqrt ?_
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- Explicit `O(1 / k^2)` and `O(1 / k)` convergence bounds on the perturbation norms
`‖acPdhgPerturbX‖` and `‖acPdhgPerturbY‖` whenever a saddle point `zStar` exists. -/
theorem acPdhg_unbounded_perturbation_norm_bounds {zStar : E × F}
    (hTraj : IsAcPdhgTraj X Y f g A yTilde₀ μ_d β η τ x xBar y)
    (hf : ConvexOn ℝ X f) (hg : ConvexOn ℝ Y g)
    (hAdapt : IsAcPdhgAdaptiveParam A μ_d β₀ α η₁ β η τ y)
    (hSaddle : IsBilinearSaddlePoint X Y f g A zStar)
    (hη₁_le : 5 * (localOpNormEst A (y 0) (y 1)) ^ 2 * η₁ ≤ 2 * μ_d) {k : ℕ} (hk : 1 ≤ k) :
    let Ck := (12 * (acPdhgMaxOpEst A μ_d β₀ η₁ y k) ^ 2) /
      (μ_d * (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3)))
    ‖acPdhgPerturbY μ_d η τ yTilde₀ y k‖ ≤
        2 * Real.sqrt (μ_d * Ck / β₀) * ‖x 0 - zStar.1‖ + 2 * μ_d * ‖yTilde₀ - zStar.2‖ ∧
      ‖acPdhgPerturbX β₀ η x xBar k‖ ≤
        (4 * Ck / β₀) * ‖x 0 - zStar.1‖ + 2 * Real.sqrt (μ_d * Ck / β₀) * ‖yTilde₀ - zStar.2‖ := by
  intro Ck
  have hStep := acPdhgAdaptiveParam_toStepCond hAdapt
  obtain ⟨hμ, hβ0, hβ_le, hα0, hα1, hη₁, _, _, hη_eq, _⟩ := hAdapt
  have hβ1 : β₀ < 1 := lt_of_le_of_lt hβ_le
    (by linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 6)])
  have hS_pos : 0 < shiftedStepSum η k :=
    shiftedStepSum_pos hk (fun s _ ↦ hStep.2.2.2.2.2.2.1 (s + 1) (by omega))
  have hmain := acPdhg_main_gap_bound hTraj hf hg hStep hk ⟨hSaddle.1, hSaddle.2.1⟩
  have hQ_nn := primalDualGap_nonneg_of_isBilinearSaddlePoint hSaddle
    (z := (ergodicIterate η x k, ergodicIterate η y k))
    ⟨ergodicIterate_mem hf.1 (fun s _ ↦ (hStep.2.2.2.2.2.2.1 (s + 1) (by omega)).le) hS_pos
      (fun s _ ↦ hTraj.x_mem s),
     ergodicIterate_mem hg.1 (fun s _ ↦ (hStep.2.2.2.2.2.2.1 (s + 1) (by omega)).le) hS_pos
      (fun s _ ↦ hTraj.y_mem s)⟩
  have hstep1_nonpos := acPdhg_step1_term_nonpos hμ hη₁ (by rw [hη_eq, adaptiveEta_one])
    (hStep.2.2.2.2.2.2.1 2 (by omega)).le hη₁_le x
  have henergy : (μ_d / 2) * ‖dualTildeIterate μ_d η τ y k - zStar.2‖ ^ 2 +
      (shiftedStepSum η k)⁻¹ * ((1 / (2 * β₀)) * ‖xBar (k + 1) - zStar.1‖ ^ 2) ≤
      (shiftedStepSum η k)⁻¹ * ((1 / (2 * β₀)) * ‖x 0 - zStar.1‖ ^ 2) +
        (μ_d / 2) * ‖yTilde₀ - zStar.2‖ ^ 2 := by
    have hdrop1 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hS_pos.le) hstep1_nonpos
    linarith [show 0 ≤ (μ_d / 2) * ‖yTilde₀ - ergodicIterate η y k‖ ^ 2 by positivity]
  let M : ℕ → ℝ := fun s ↦ (localOpNormEst A (y (s - 1)) (y s)) ^ 2 / μ_d
  have hM_nn : ∀ s, 0 ≤ M s := fun s ↦ div_nonneg (sq_nonneg _) hμ.le
  have hS_inv_le : (shiftedStepSum η k)⁻¹ ≤ 2 * Ck := by
    have h1 := div_shiftedStepSum_adaptiveEta_le hμ hβ1 hα0 hα1 hη₁ hM_nn hk zero_le_one
    rw [← hη_eq, one_div, mul_one] at h1
    refine h1.trans_eq ?_
    dsimp only [Ck, M]; rw [acPdhgMaxOpEst_sq hμ hβ1 hη₁]; field_simp [hμ.ne']; ring
  have hCk_nn : 0 ≤ Ck :=
    div_nonneg (by positivity) (mul_pos hμ (six_mul_add_alpha_mul_pos hα0 hα1 hk)).le
  constructor
  · have hyTilde_le : (μ_d / 2) * ‖dualTildeIterate μ_d η τ y k - zStar.2‖ ^ 2 ≤
        (Ck / β₀) * ‖x 0 - zStar.1‖ ^ 2 + (μ_d / 2) * ‖yTilde₀ - zStar.2‖ ^ 2 := by
      have hx0_le := (mul_le_mul_of_nonneg_right hS_inv_le
        (by positivity : 0 ≤ (1 / (2 * β₀)) * ‖x 0 - zStar.1‖ ^ 2)).trans_eq
        (by ring : _ = (Ck / β₀) * ‖x 0 - zStar.1‖ ^ 2)
      linarith [show 0 ≤ (shiftedStepSum η k)⁻¹ * ((1 / (2 * β₀)) * ‖xBar (k + 1) - zStar.1‖ ^ 2) by
        positivity]
    have htri_sq : ‖yTilde₀ - dualTildeIterate μ_d η τ y k‖ ^ 2 ≤
        2 * ‖dualTildeIterate μ_d η τ y k - zStar.2‖ ^ 2 + 2 * ‖yTilde₀ - zStar.2‖ ^ 2 := by
      have h := half_norm_sub_sq_le_add_norm_sub_sq yTilde₀ zStar.2 (dualTildeIterate μ_d η τ y k)
      rw [norm_sub_rev zStar.2] at h; linarith
    have hnormY_sq : ‖acPdhgPerturbY μ_d η τ yTilde₀ y k‖ ^ 2 ≤
        (2 * Real.sqrt (μ_d * Ck / β₀) * ‖x 0 - zStar.1‖) ^ 2 +
          (2 * μ_d * ‖yTilde₀ - zStar.2‖) ^ 2 := by
      rw [acPdhgPerturbY_def, norm_smul, Real.norm_of_nonneg hμ.le, mul_pow]
      have hmul := mul_le_mul_of_nonneg_left htri_sq (sq_nonneg μ_d)
      have h4 := mul_le_mul_of_nonneg_left hyTilde_le (by positivity : 0 ≤ 4 * μ_d)
      rw [show (2 * Real.sqrt (μ_d * Ck / β₀) * ‖x 0 - zStar.1‖) ^ 2 =
        (4 * μ_d * (Ck / β₀)) * ‖x 0 - zStar.1‖ ^ 2 by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring]
      linarith
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact (Real.sqrt_le_sqrt hnormY_sq).trans
      ((sqrt_add_le_sqrt_add_sqrt (sq_nonneg _) (sq_nonneg _)).trans_eq
        (by rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]))
  · have hxBar_le : (shiftedStepSum η k)⁻¹ * ((1 / (2 * β₀)) * ‖xBar (k + 1) - zStar.1‖ ^ 2) ≤
        (shiftedStepSum η k)⁻¹ * ((1 / (2 * β₀)) * ‖x 0 - zStar.1‖ ^ 2) +
          (μ_d / 2) * ‖yTilde₀ - zStar.2‖ ^ 2 := by
      linarith [show 0 ≤ (μ_d / 2) * ‖dualTildeIterate μ_d η τ y k - zStar.2‖ ^ 2 by positivity]
    have htri_x : ‖x 0 - xBar (k + 1)‖ ^ 2 ≤
        2 * ‖xBar (k + 1) - zStar.1‖ ^ 2 + 2 * ‖x 0 - zStar.1‖ ^ 2 := by
      have h := half_norm_sub_sq_le_add_norm_sub_sq (x 0) zStar.1 (xBar (k + 1))
      rw [norm_sub_rev zStar.1] at h; linarith
    have hnormX_sq : ‖acPdhgPerturbX β₀ η x xBar k‖ ^ 2 ≤
        ((4 * Ck / β₀) * ‖x 0 - zStar.1‖) ^ 2 +
          (2 * Real.sqrt (μ_d * Ck / β₀) * ‖yTilde₀ - zStar.2‖) ^ 2 := by
      rw [acPdhgPerturbX_def, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
      have hscale := mul_le_mul_of_nonneg_left hxBar_le
        (by positivity : 0 ≤ 4 * (β₀ * shiftedStepSum η k)⁻¹)
      rw [mul_add,
        show 4 * (β₀ * shiftedStepSum η k)⁻¹ *
          ((shiftedStepSum η k)⁻¹ * ((1 / (2 * β₀)) * ‖xBar (k + 1) - zStar.1‖ ^ 2)) =
          (β₀ * shiftedStepSum η k)⁻¹ ^ 2 * (2 * ‖xBar (k + 1) - zStar.1‖ ^ 2) by
            field_simp [hβ0.ne', hS_pos.ne']; ring,
        show 4 * (β₀ * shiftedStepSum η k)⁻¹ *
          ((shiftedStepSum η k)⁻¹ * ((1 / (2 * β₀)) * ‖x 0 - zStar.1‖ ^ 2)) =
          (β₀ * shiftedStepSum η k)⁻¹ ^ 2 * (2 * ‖x 0 - zStar.1‖ ^ 2) by
            field_simp [hβ0.ne', hS_pos.ne']; ring,
        show 4 * (β₀ * shiftedStepSum η k)⁻¹ * ((μ_d / 2) * ‖yTilde₀ - zStar.2‖ ^ 2) =
          (2 * μ_d / β₀) * (shiftedStepSum η k)⁻¹ * ‖yTilde₀ - zStar.2‖ ^ 2 by
            field_simp [hβ0.ne', hS_pos.ne']; ring] at hscale
      have htri_mul := mul_le_mul_of_nonneg_left htri_x (sq_nonneg (β₀ * shiftedStepSum η k)⁻¹)
      have hb1 : (β₀ * shiftedStepSum η k)⁻¹ ≤ 2 * Ck / β₀ := by
        rw [mul_inv_rev]
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right hS_inv_le (inv_nonneg.2 hβ0.le)
      have hb1_sq : 4 * (β₀ * shiftedStepSum η k)⁻¹ ^ 2 ≤ (4 * Ck / β₀) ^ 2 := by
        linarith [pow_le_pow_left₀ (by positivity) hb1 2,
          show 4 * (2 * Ck / β₀) ^ 2 = (4 * Ck / β₀) ^ 2 by ring]
      have hb2 : (2 * μ_d / β₀) * (shiftedStepSum η k)⁻¹ ≤
          (2 * Real.sqrt (μ_d * Ck / β₀)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        linarith [mul_le_mul_of_nonneg_left hS_inv_le (by positivity : 0 ≤ 2 * μ_d / β₀),
          show (2 * μ_d / β₀) * (2 * Ck) = 2 ^ 2 * (μ_d * Ck / β₀) by ring]
      have h1 := mul_le_mul_of_nonneg_right hb1_sq (sq_nonneg ‖x 0 - zStar.1‖)
      have h2 := mul_le_mul_of_nonneg_right hb2 (sq_nonneg ‖yTilde₀ - zStar.2‖)
      linarith [show ((4 * Ck / β₀) * ‖x 0 - zStar.1‖) ^ 2 =
        (4 * Ck / β₀) ^ 2 * ‖x 0 - zStar.1‖ ^ 2 by ring,
        show (2 * Real.sqrt (μ_d * Ck / β₀) * ‖yTilde₀ - zStar.2‖) ^ 2 =
          (2 * Real.sqrt (μ_d * Ck / β₀)) ^ 2 * ‖yTilde₀ - zStar.2‖ ^ 2 by ring]
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact (Real.sqrt_le_sqrt hnormX_sq).trans
      ((sqrt_add_le_sqrt_add_sqrt (sq_nonneg _) (sq_nonneg _)).trans_eq
        (by rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]))

end ConvergenceAnalysis

end Papers.arxiv_2410_01979
