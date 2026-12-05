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
# Auto-Conditioned Accelerated PDHG: Trajectory and Main Convergence Theorem

Core formalization of Section 4.1 of Lan and Li (`arXiv:2410.01979v1`) for the auto-conditioned
accelerated primal-dual hybrid gradient method (AC-APDHG) on smooth convex objectives:

1. **Trajectory and adaptive rollout**: momentum schedule `acApdhgBeta`, trajectory predicate
   `IsAcApdhgTraj` with iterate membership lemmas, combined local smoothness-and-operator-norm
   estimator `acApdhgCombinedEst` and running maximum `acApdhgMaxEst`, and constructive
   closed-loop adaptive rollout existence `acApdhg_exists_adaptive_traj`.
2. **Dual bounds and general step-size condition**: dual three-point inequality
   `acApdhg_dual_three_point`, first-step dual Lipschitz bound `acApdhg_dual_step_one_bound`,
   general stepsize condition `IsAcApdhgStepCond`, verification
   `acApdhg_adaptive_satisfies_stepCond`, and adaptive search-point feasibility
   `adaptive_xTilde_mem_of_smooth`.
3. **Primal telescoping, ergodic recurrence, and main gap bound**: residual `acApdhgDelta`,
   shared smooth primal telescoping bound `smooth_primal_telescope_bound`, cumulative residual
   bound `sum_acApdhgDelta_le`, ergodic gap recurrence `acApdhg_ergodic_gap_recurrence`, and
   main primal-dual gap bound `acApdhg_main_gap_bound`.

## Source correspondence

- Section 4.1: `IsAcApdhgTraj`, `acApdhg_exists_adaptive_traj`,
  `IsAcApdhgStepCond`, `acApdhgDelta`, `acApdhg_ergodic_gap_recurrence`, and
  `acApdhg_main_gap_bound`. Note that `arxiv_version.tex` line 1332 writes
  `\ref{alg:ac_primal_dual}` as a typographical cross-reference for
  `\ref{alg:ac_primal_dual_acce}`.

## Formalization Notes

Two discrepancies in Section 4.1 of `arXiv:2410.01979v1` are repaired in the main statements
here: (i) `dualTildeIterate` includes the normalization factor `\mu_d` in its denominator, and
(ii) `acApdhg_main_gap_bound` divides by `shiftedStepSum η k` (`\sum_{t=1}^k \eta_{t+1}`),
matching the proof's telescoping sum. See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Finset Set Topology
open scoped InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_01979

/-! ### 1. Momentum Schedule, Convexity Helpers, and AC-APDHG Trajectory -/

section AcApdhgCore

/-- Momentum schedule `\beta_t` equal to `0` for `t ≤ 1` and constant `\beta_0` for `t ≥ 2`. -/
def acApdhgBeta (β₀ : ℝ) (t : ℕ) : ℝ :=
  if t ≤ 1 then 0 else β₀

/-- Defining formula for `acApdhgBeta`. -/
theorem acApdhgBeta_def (β₀ : ℝ) (t : ℕ) :
    acApdhgBeta β₀ t = if t ≤ 1 then 0 else β₀ := rfl

@[simp, grind =]
theorem acApdhgBeta_zero (β₀ : ℝ) : acApdhgBeta β₀ 0 = 0 := rfl

@[simp, grind =]
theorem acApdhgBeta_one (β₀ : ℝ) : acApdhgBeta β₀ 1 = 0 := rfl

/-- Evaluation of `acApdhgBeta` for `t ≥ 2`. -/
theorem acApdhgBeta_of_two_le (β₀ : ℝ) {t : ℕ} (ht : 2 ≤ t) :
    acApdhgBeta β₀ t = β₀ :=
  ite_eq_right_iff.2 fun h ↦ absurd ht (by omega)

private lemma convex_mem_of_xTilde_step {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Set E} (hX : Convex ℝ X) {τTilde : ℝ} (hτ : 0 ≤ τTilde)
    {xCurr xTildePrev xTildeCurr : E} (hx : xCurr ∈ X) (hprev : xTildePrev ∈ X)
    (heq : xTildeCurr = (1 + τTilde)⁻¹ • (xCurr + τTilde • xTildePrev)) :
    xTildeCurr ∈ X := by
  have hden : 0 < 1 + τTilde := by linarith
  have hcomb : xTildeCurr =
      (1 + τTilde)⁻¹ • xCurr + ((1 + τTilde)⁻¹ * τTilde) • xTildePrev := by
    rw [heq, smul_add, smul_smul]
  rw [hcomb]
  exact hX hx hprev (by positivity) (by positivity) (by field_simp [hden.ne'])

private lemma smul_xTilde_of_step {E : Type*} [AddCommGroup E] [Module ℝ E]
    {τTilde : ℝ} (hτ : 1 + τTilde ≠ 0) {xCurr xTildePrev xTildeCurr : E}
    (heq : xTildeCurr = (1 + τTilde)⁻¹ • (xCurr + τTilde • xTildePrev)) :
    (1 + τTilde) • xTildeCurr = xCurr + τTilde • xTildePrev ∧
      xTildeCurr - xCurr = τTilde • (xTildePrev - xTildeCurr) := by
  have h1 : (1 + τTilde) • xTildeCurr = xCurr + τTilde • xTildePrev := by
    rw [heq, smul_inv_smul₀ hτ]
  refine ⟨h1, ?_⟩
  calc xTildeCurr - xCurr
      = xTildeCurr - ((1 + τTilde) • xTildeCurr - τTilde • xTildePrev) := by
          rw [h1, add_sub_cancel_right]
    _ = τTilde • (xTildePrev - xTildeCurr) := by module

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Trajectory predicate for the Auto-Conditioned Accelerated Primal-Dual Hybrid Gradient
(AC-APDHG) method on `X × Y` with gradient oracle `gradf` for the smooth primal objective. -/
def IsAcApdhgTraj (X : Set E) (Y : Set F) (gradf : E → E) (g : F → ℝ) (A : E →L[ℝ] F)
    (yTilde₀ : F) (μ_d : ℝ) (β η τ τTilde : ℕ → ℝ) (x xBar xTilde : ℕ → E) (y : ℕ → F) :
    Prop :=
  x 0 ∈ X ∧ xBar 0 = x 0 ∧ xTilde 0 = x 0 ∧ yTilde₀ ∈ Y ∧
  (y 0 ∈ Y ∧
    IsMinOn (fun u ↦ ⟪-(A (x 0)), u⟫_ℝ + g u + (μ_d / 2) * ‖yTilde₀ - u‖ ^ 2) Y (y 0)) ∧
  ∀ t ≥ 1,
    (x t ∈ X ∧
      IsMinOn (fun u ↦ η t * ⟪(ContinuousLinearMap.adjoint A) (y (t - 1)) +
        gradf (xTilde (t - 1)), u⟫_ℝ + (1 / 2) * ‖xBar (t - 1) - u‖ ^ 2) X (x t)) ∧
    xBar t = (1 - β t) • xBar (t - 1) + β t • x t ∧
    xTilde t = (1 + τTilde t)⁻¹ • (x t + τTilde t • xTilde (t - 1)) ∧
    (y t ∈ Y ∧
      IsMinOn (fun u ↦ ⟪-(A (x t)), u⟫_ℝ + g u + (μ_d / 2) * ‖yTilde₀ - u‖ ^ 2 +
        (τ t / 2) * ‖y (t - 1) - u‖ ^ 2) Y (y t))

/-- Defining formula for `IsAcApdhgTraj`. -/
theorem isAcApdhgTraj_def (X : Set E) (Y : Set F) (gradf : E → E) (g : F → ℝ) (A : E →L[ℝ] F)
    (yTilde₀ : F) (μ_d : ℝ) (β η τ τTilde : ℕ → ℝ) (x xBar xTilde : ℕ → E) (y : ℕ → F) :
    IsAcApdhgTraj X Y gradf g A yTilde₀ μ_d β η τ τTilde x xBar xTilde y =
      (x 0 ∈ X ∧ xBar 0 = x 0 ∧ xTilde 0 = x 0 ∧ yTilde₀ ∈ Y ∧
        (y 0 ∈ Y ∧
          IsMinOn (fun u ↦ ⟪-(A (x 0)), u⟫_ℝ + g u + (μ_d / 2) * ‖yTilde₀ - u‖ ^ 2) Y (y 0)) ∧
        ∀ t ≥ 1,
          (x t ∈ X ∧
            IsMinOn (fun u ↦ η t * ⟪(ContinuousLinearMap.adjoint A) (y (t - 1)) +
              gradf (xTilde (t - 1)), u⟫_ℝ + (1 / 2) * ‖xBar (t - 1) - u‖ ^ 2) X (x t)) ∧
          xBar t = (1 - β t) • xBar (t - 1) + β t • x t ∧
          xTilde t = (1 + τTilde t)⁻¹ • (x t + τTilde t • xTilde (t - 1)) ∧
          (y t ∈ Y ∧
            IsMinOn (fun u ↦ ⟪-(A (x t)), u⟫_ℝ + g u + (μ_d / 2) * ‖yTilde₀ - u‖ ^ 2 +
              (τ t / 2) * ‖y (t - 1) - u‖ ^ 2) Y (y t))) := rfl

/-- Unfolding characterization of `IsAcApdhgTraj`. -/
@[simp, grind =]
theorem isAcApdhgTraj_iff {X : Set E} {Y : Set F} {gradf : E → E} {g : F → ℝ} {A : E →L[ℝ] F}
    {yTilde₀ : F} {μ_d : ℝ} {β η τ τTilde : ℕ → ℝ} {x xBar xTilde : ℕ → E} {y : ℕ → F} :
    IsAcApdhgTraj X Y gradf g A yTilde₀ μ_d β η τ τTilde x xBar xTilde y ↔
      x 0 ∈ X ∧ xBar 0 = x 0 ∧ xTilde 0 = x 0 ∧ yTilde₀ ∈ Y ∧
        (y 0 ∈ Y ∧
          IsMinOn (fun u ↦ ⟪-(A (x 0)), u⟫_ℝ + g u + (μ_d / 2) * ‖yTilde₀ - u‖ ^ 2) Y (y 0)) ∧
        ∀ t ≥ 1,
          (x t ∈ X ∧
            IsMinOn (fun u ↦ η t * ⟪(ContinuousLinearMap.adjoint A) (y (t - 1)) +
              gradf (xTilde (t - 1)), u⟫_ℝ + (1 / 2) * ‖xBar (t - 1) - u‖ ^ 2) X (x t)) ∧
          xBar t = (1 - β t) • xBar (t - 1) + β t • x t ∧
          xTilde t = (1 + τTilde t)⁻¹ • (x t + τTilde t • xTilde (t - 1)) ∧
          (y t ∈ Y ∧
            IsMinOn (fun u ↦ ⟪-(A (x t)), u⟫_ℝ + g u + (μ_d / 2) * ‖yTilde₀ - u‖ ^ 2 +
              (τ t / 2) * ‖y (t - 1) - u‖ ^ 2) Y (y t)) := Iff.rfl

namespace IsAcApdhgTraj

/-- Primal iterate membership `x t ∈ X` for all `t`. -/
theorem x_mem {X : Set E} {Y : Set F} {gradf : E → E} {g : F → ℝ} {A : E →L[ℝ] F}
    {yTilde₀ : F} {μ_d : ℝ} {β η τ τTilde : ℕ → ℝ} {x xBar xTilde : ℕ → E} {y : ℕ → F}
    (h : IsAcApdhgTraj X Y gradf g A yTilde₀ μ_d β η τ τTilde x xBar xTilde y) (t : ℕ) :
    x t ∈ X := by
  cases t with
  | zero => exact h.1
  | succ n => exact (h.2.2.2.2.2 (n + 1) (Nat.succ_pos n)).1.1

/-- Dual iterate membership `y t ∈ Y` for all `t`. -/
theorem y_mem {X : Set E} {Y : Set F} {gradf : E → E} {g : F → ℝ} {A : E →L[ℝ] F}
    {yTilde₀ : F} {μ_d : ℝ} {β η τ τTilde : ℕ → ℝ} {x xBar xTilde : ℕ → E} {y : ℕ → F}
    (h : IsAcApdhgTraj X Y gradf g A yTilde₀ μ_d β η τ τTilde x xBar xTilde y) (t : ℕ) :
    y t ∈ Y := by
  cases t with
  | zero => exact h.2.2.2.2.1.1
  | succ n => exact (h.2.2.2.2.2 (n + 1) (Nat.succ_pos n)).2.2.2.1

/-- Dual prox-center membership `yTilde₀ ∈ Y`. -/
theorem yTilde₀_mem {X : Set E} {Y : Set F} {gradf : E → E} {g : F → ℝ} {A : E →L[ℝ] F}
    {yTilde₀ : F} {μ_d : ℝ} {β η τ τTilde : ℕ → ℝ} {x xBar xTilde : ℕ → E} {y : ℕ → F}
    (h : IsAcApdhgTraj X Y gradf g A yTilde₀ μ_d β η τ τTilde x xBar xTilde y) :
    yTilde₀ ∈ Y :=
  h.2.2.2.1

/-- Prox-center iterate membership `xBar t ∈ X` when `X` is convex and `β t ∈ [0, 1]`. -/
theorem xBar_mem {X : Set E} {Y : Set F} {gradf : E → E} {g : F → ℝ} {A : E →L[ℝ] F}
    {yTilde₀ : F} {μ_d : ℝ} {β η τ τTilde : ℕ → ℝ} {x xBar xTilde : ℕ → E} {y : ℕ → F}
    (h : IsAcApdhgTraj X Y gradf g A yTilde₀ μ_d β η τ τTilde x xBar xTilde y)
    (hX : Convex ℝ X) (hβ : ∀ t ≥ 1, 0 ≤ β t ∧ β t ≤ 1) (t : ℕ) :
    xBar t ∈ X := by
  induction t with
  | zero => rw [h.2.1]; exact h.1
  | succ n ih =>
    obtain ⟨hβ0, hβ1⟩ := hβ (n + 1) (Nat.succ_pos n)
    rw [(h.2.2.2.2.2 (n + 1) (Nat.succ_pos n)).2.1]
    exact hX ih (h.x_mem (n + 1)) (by linarith) hβ0 (sub_add_cancel 1 _)

/-- Auxiliary search-point membership `xTilde t ∈ X` when `X` is convex and `0 ≤ τTilde t`. -/
theorem xTilde_mem {X : Set E} {Y : Set F} {gradf : E → E} {g : F → ℝ} {A : E →L[ℝ] F}
    {yTilde₀ : F} {μ_d : ℝ} {β η τ τTilde : ℕ → ℝ} {x xBar xTilde : ℕ → E} {y : ℕ → F}
    (h : IsAcApdhgTraj X Y gradf g A yTilde₀ μ_d β η τ τTilde x xBar xTilde y)
    (hX : Convex ℝ X) (hτ : ∀ t ≥ 1, 0 ≤ τTilde t) (t : ℕ) :
    xTilde t ∈ X := by
  induction t with
  | zero => rw [h.2.2.1]; exact h.1
  | succ n ih =>
    exact convex_mem_of_xTilde_step hX (hτ (n + 1) (Nat.succ_pos n)) (h.x_mem (n + 1)) ih
      (h.2.2.2.2.2 (n + 1) (Nat.succ_pos n)).2.2.1

end IsAcApdhgTraj

/-! ### 2. Dual Bounds, Local Estimators, and Constructive Adaptive Rollout -/

/-- Dual double-proximal three-point inequality along an AC-APDHG trajectory (`t ≥ 1`). -/
theorem acApdhg_dual_three_point {X : Set E} {Y : Set F} {gradf : E → E} {g : F → ℝ}
    {A : E →L[ℝ] F} {yTilde₀ : F} {μ_d : ℝ} {β η τ τTilde : ℕ → ℝ} {x xBar xTilde : ℕ → E}
    {y : ℕ → F} (hg : ConvexOn ℝ Y g)
    (hTraj : IsAcApdhgTraj X Y gradf g A yTilde₀ μ_d β η τ τTilde x xBar xTilde y)
    {t : ℕ} (ht : 1 ≤ t) {yRef : F} (hyRef : yRef ∈ Y) :
    ⟪-(A (x t)), y t - yRef⟫_ℝ + (μ_d / 2) * ‖yTilde₀ - y t‖ ^ 2 -
        (μ_d / 2) * ‖yTilde₀ - yRef‖ ^ 2 + g (y t) - g yRef +
        ((μ_d + τ t) / 2) * ‖y t - yRef‖ ^ 2 ≤
      (τ t / 2) * ‖y (t - 1) - yRef‖ ^ 2 - (τ t / 2) * ‖y (t - 1) - y t‖ ^ 2 :=
  dual_double_prox_three_point hg (hTraj.y_mem t) (hTraj.2.2.2.2.2 t ht).2.2.2.2 hyRef

/-- First-iteration dual step bound
`‖y 1 - y 0‖ ≤ (localOpNormEst A (y 0) (y 1) / μ_d) * ‖x 1 - x 0‖` when `τ 1 = 0` and
`0 < μ_d`. -/
theorem acApdhg_dual_step_one_bound {X : Set E} {Y : Set F} {gradf : E → E} {g : F → ℝ}
    {A : E →L[ℝ] F} {yTilde₀ : F} {μ_d : ℝ} {β η τ τTilde : ℕ → ℝ} {x xBar xTilde : ℕ → E}
    {y : ℕ → F} (hg : ConvexOn ℝ Y g) (hμ : 0 < μ_d) (hτ₁ : τ 1 = 0)
    (hTraj : IsAcApdhgTraj X Y gradf g A yTilde₀ μ_d β η τ τTilde x xBar xTilde y) :
    ‖y 1 - y 0‖ ≤ (localOpNormEst A (y 0) (y 1) / μ_d) * ‖x 1 - x 0‖ := by
  have h1 := acApdhg_dual_three_point hg hTraj le_rfl (hTraj.y_mem 0)
  rw [hτ₁] at h1
  have h0_min : IsMinOn (fun u ↦ ⟪-(A (x 0)), u⟫_ℝ + g u + (μ_d / 2) * ‖yTilde₀ - u‖ ^ 2 +
      ((0 : ℝ) / 2) * ‖y 0 - u‖ ^ 2) Y (y 0) := by
    simpa using hTraj.2.2.2.2.1.2
  have h0 := dual_double_prox_three_point hg (hTraj.y_mem 0) h0_min (hTraj.y_mem 1)
  have hrev : ‖y 0 - y 1‖ = ‖y 1 - y 0‖ := norm_sub_rev _ _
  rw [hrev] at h0
  have hinner : ⟪-(A (x 1)), y 1 - y 0⟫_ℝ + ⟪-(A (x 0)), y 0 - y 1⟫_ℝ =
      -⟪(ContinuousLinearMap.adjoint A) (y 1 - y 0), x 1 - x 0⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left, map_sub,
      real_inner_comm (A (x 1) - A (x 0)) (y 1 - y 0),
      inner_sub_left, inner_neg_left, inner_neg_left, ← neg_sub (y 1) (y 0), inner_neg_right]
    ring
  refine norm_dual_step_le_of_mul_norm_sq_le_inner hμ ?_
  linarith

/-- Combined local smoothness-and-operator-norm estimator
`M_t = L_{A,t}^2 / \mu_d + L_{f,t}` for AC-APDHG. -/
noncomputable def acApdhgCombinedEst (f : E → ℝ) (gradf : E → E) (A : E →L[ℝ] F) (μ_d : ℝ)
    (xTilde : ℕ → E) (y : ℕ → F) (t : ℕ) : ℝ :=
  localOpNormEst A (y (t - 1)) (y t) ^ 2 / μ_d + localSmoothEst f gradf xTilde t

/-- Defining formula for `acApdhgCombinedEst`. -/
theorem acApdhgCombinedEst_def (f : E → ℝ) (gradf : E → E) (A : E →L[ℝ] F) (μ_d : ℝ)
    (xTilde : ℕ → E) (y : ℕ → F) (t : ℕ) :
    acApdhgCombinedEst f gradf A μ_d xTilde y t =
      localOpNormEst A (y (t - 1)) (y t) ^ 2 / μ_d + localSmoothEst f gradf xTilde t := rfl

@[simp, grind =]
theorem acApdhgCombinedEst_zero (f : E → ℝ) (gradf : E → E) (A : E →L[ℝ] F) (μ_d : ℝ)
    (xTilde : ℕ → E) (y : ℕ → F) :
    acApdhgCombinedEst f gradf A μ_d xTilde y 0 = 0 := by
  simp [acApdhgCombinedEst]

/-- Nonnegativity of `acApdhgCombinedEst` along any sequence `xTilde` in `X` when `0 < μ_d`. -/
theorem acApdhgCombinedEst_nonneg {X : Set E} {Lf : ℝ} {f : E → ℝ} {gradf : E → E}
    (hSmooth : IsSmoothConvexOn X Lf f gradf) (A : E →L[ℝ] F) {μ_d : ℝ} (hμ : 0 < μ_d)
    {xTilde : ℕ → E} (hxTilde : ∀ s, xTilde s ∈ X) (y : ℕ → F) (t : ℕ) :
    0 ≤ acApdhgCombinedEst f gradf A μ_d xTilde y t := by
  rw [acApdhgCombinedEst_def]
  exact add_nonneg (div_nonneg (sq_nonneg _) hμ.le)
    (localSmoothEst_nonneg hSmooth (hxTilde (t - 1)) (hxTilde t))

/-- Uniform upper bound `acApdhgCombinedEst ... t ≤ ‖A‖ ^ 2 / μ_d + Lf` when `0 < μ_d`. -/
theorem acApdhgCombinedEst_le {X : Set E} {Lf : ℝ} {f : E → ℝ} {gradf : E → E}
    (hSmooth : IsSmoothConvexOn X Lf f gradf) (A : E →L[ℝ] F) {μ_d : ℝ} (hμ : 0 < μ_d)
    {xTilde : ℕ → E} (hxTilde : ∀ s, xTilde s ∈ X) (y : ℕ → F) (t : ℕ) :
    acApdhgCombinedEst f gradf A μ_d xTilde y t ≤ ‖A‖ ^ 2 / μ_d + Lf := by
  rw [acApdhgCombinedEst_def]
  have hA_le := localOpNormEst_le_opNorm A (y (t - 1)) (y t)
  have hA_nn := localOpNormEst_nonneg A (y (t - 1)) (y t)
  have hsq : localOpNormEst A (y (t - 1)) (y t) ^ 2 ≤ ‖A‖ ^ 2 := by nlinarith
  exact add_le_add (div_le_div_of_nonneg_right hsq hμ.le)
    (localSmoothEst_le hSmooth (hxTilde (t - 1)) (hxTilde t))

/-- Running maximum estimator `\widehat L_t` for AC-APDHG. -/
noncomputable def acApdhgMaxEst (f : E → ℝ) (gradf : E → E) (A : E →L[ℝ] F)
    (μ_d β₀ η₁ : ℝ) (xTilde : ℕ → E) (y : ℕ → F) (t : ℕ) : ℝ :=
  adaptiveMaxEst β₀ η₁ (acApdhgCombinedEst f gradf A μ_d xTilde y) t

/-- Defining formula for `acApdhgMaxEst`. -/
theorem acApdhgMaxEst_def (f : E → ℝ) (gradf : E → E) (A : E →L[ℝ] F)
    (μ_d β₀ η₁ : ℝ) (xTilde : ℕ → E) (y : ℕ → F) (t : ℕ) :
    acApdhgMaxEst f gradf A μ_d β₀ η₁ xTilde y t =
      adaptiveMaxEst β₀ η₁ (acApdhgCombinedEst f gradf A μ_d xTilde y) t := rfl

/-- Uniform upper bound `\widehat L_t ≤ max (1 / (4 * (1 - β₀) * η₁)) (‖A‖ ^ 2 / μ_d + Lf)`. -/
theorem acApdhgMaxEst_le {X : Set E} {Lf : ℝ} {f : E → ℝ} {gradf : E → E}
    (hSmooth : IsSmoothConvexOn X Lf f gradf) (A : E →L[ℝ] F) {μ_d : ℝ} (hμ : 0 < μ_d)
    (β₀ η₁ : ℝ) {xTilde : ℕ → E} (hxTilde : ∀ s, xTilde s ∈ X) (y : ℕ → F) (t : ℕ) :
    acApdhgMaxEst f gradf A μ_d β₀ η₁ xTilde y t ≤
      max (1 / (4 * (1 - β₀) * η₁)) (‖A‖ ^ 2 / μ_d + Lf) := by
  rw [acApdhgMaxEst_def]
  induction t with
  | zero => rw [adaptiveMaxEst_zero]; exact le_max_left _ _
  | succ n ih =>
    rw [adaptiveMaxEst_succ]
    exact max_le ih
      ((acApdhgCombinedEst_le hSmooth A hμ hxTilde y (n + 1)).trans (le_max_right _ _))

private noncomputable def acApdhgNextStepPair (f : E → ℝ) (gradf : E → E) (A : E →L[ℝ] F)
    (μ_d β₀ α η₁ : ℝ) (t : ℕ)
    (st : (E × E × E × E) × (F × F) × (ℝ × ℝ × ℝ)) : ℝ × ℝ :=
  let (_, _, xTildeCurr, xTildePrev) := st.1
  let (yCurr, yPrev) := st.2.1
  let (ηPrev, τCurr, τPrev) := st.2.2
  match t with
  | 0 => (η₁, 0)
  | 1 =>
    let m1 := localOpNormEst A yPrev yCurr ^ 2 / μ_d +
      ‖gradf xTildeCurr - gradf xTildePrev‖ / ‖xTildeCurr - xTildePrev‖
    (capByInvFour ((1 - β₀) * η₁) m1, μ_d)
  | _ + 2 =>
    let mt := localOpNormEst A yPrev yCurr ^ 2 / μ_d +
      ‖gradf xTildeCurr - gradf xTildePrev‖ ^ 2 /
        (2 * (f xTildePrev - f xTildeCurr - ⟪gradf xTildeCurr, xTildePrev - xTildeCurr⟫_ℝ))
    let bound := min ((4 / 3) * ηPrev) (((τPrev + μ_d) / τCurr) * ηPrev)
    let ηCurr := capByRatioFour bound (τCurr / μ_d) mt
    let τNext := τCurr + (μ_d / 2) * (α + (1 - α) * ηCurr * (4 * μ_d * mt / τCurr))
    (ηCurr, τNext)

/-- Constructive closed-loop adaptive rollout existence for AC-APDHG: from any initial points
`x₀ ∈ X` and `yTilde₀ ∈ Y`, there exist iterate sequences `(x, xBar, xTilde, y)` satisfying
`IsAcApdhgTraj` under the adaptive stepsize policy coupled to their own local estimators. -/
theorem acApdhg_exists_adaptive_traj {X : Set E} {Y : Set F} {Lf : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : F → ℝ} {A : E →L[ℝ] F} {x₀ : E} {yTilde₀ : F}
    {μ_d β₀ α η₁ : ℝ}
    (hX_closed : IsClosed X) (hSmooth : IsSmoothConvexOn X Lf f gradf)
    (hY_closed : IsClosed Y) (hg_conv : ConvexOn ℝ Y g) (hg_lsc : LowerSemicontinuousOn g Y)
    (hx₀ : x₀ ∈ X) (hyTilde₀ : yTilde₀ ∈ Y)
    (hμ : 0 < μ_d) (hβ1 : β₀ < 1) (hα0 : 0 < α) (hα1 : α ≤ 1) (hη₁ : 0 < η₁) :
    ∃ (x xBar xTilde : ℕ → E) (y : ℕ → F),
      x 0 = x₀ ∧
      let M := acApdhgCombinedEst f gradf A μ_d xTilde y
      IsAcApdhgTraj X Y gradf g A yTilde₀ μ_d (acApdhgBeta β₀)
        (adaptiveEta μ_d β₀ α η₁ M) (adaptiveTau μ_d β₀ α η₁ M)
        (adaptiveTauTilde μ_d β₀ α η₁ M) x xBar xTilde y := by
  have hX_ne : X.Nonempty := ⟨x₀, hx₀⟩
  have hY_ne : Y.Nonempty := ⟨yTilde₀, hyTilde₀⟩
  have hf0_conv : ConvexOn ℝ X (fun _ : E ↦ (0 : ℝ)) := convexOn_const 0 hSmooth.convex
  have hf0_lsc : LowerSemicontinuousOn (fun _ : E ↦ (0 : ℝ)) X :=
    continuousOn_const.lowerSemicontinuousOn
  have hy₀_ex := existsUnique_dualDoubleProx_isMinOn hY_closed hY_ne hg_conv hg_lsc
    (by linarith : 0 < μ_d + 0) (-(A x₀)) yTilde₀ yTilde₀
  let y₀ := Classical.choose hy₀_ex.exists
  have hy₀_spec : y₀ ∈ Y ∧
      IsMinOn (fun u ↦ ⟪-(A x₀), u⟫_ℝ + g u + (μ_d / 2) * ‖yTilde₀ - u‖ ^ 2 +
        ((0 : ℝ) / 2) * ‖yTilde₀ - u‖ ^ 2) Y y₀ :=
    Classical.choose_spec hy₀_ex.exists
  let roll : ℕ → (E × E × E × E) × (F × F) × (ℝ × ℝ × ℝ) := Nat.rec
    ((x₀, x₀, x₀, x₀), (y₀, y₀), (η₁, 0, 0))
    fun t st ↦
      let p := acApdhgNextStepPair f gradf A μ_d β₀ α η₁ t st
      let ηUse := max p.1 0
      let τUse := max p.2 0
      let τTildeUse := τUse / μ_d
      let βCurr := acApdhgBeta β₀ (t + 1)
      let hx_ex := existsUnique_primalProx_isMinOn hX_closed hX_ne hf0_conv hf0_lsc
        (le_max_right p.1 0)
        ((ContinuousLinearMap.adjoint A) st.2.1.1 + gradf st.1.2.2.1) st.1.2.1
      let xCurr := Classical.choose hx_ex.exists
      let xBarCurr := (1 - βCurr) • st.1.2.1 + βCurr • xCurr
      let xTildeCurr := (1 + τTildeUse)⁻¹ • (xCurr + τTildeUse • st.1.2.2.1)
      let hy_ex := existsUnique_dualDoubleProx_isMinOn hY_closed hY_ne hg_conv hg_lsc
        (add_pos_of_pos_of_nonneg hμ (le_max_right p.2 0)) (-(A xCurr)) yTilde₀ st.2.1.1
      let yCurr := Classical.choose hy_ex.exists
      ((xCurr, xBarCurr, xTildeCurr, st.1.2.2.1), (yCurr, st.2.1.1), (p.1, p.2, st.2.2.2.1))
  let x : ℕ → E := fun t ↦ (roll t).1.1
  let xBar : ℕ → E := fun t ↦ (roll t).1.2.1
  let xTilde : ℕ → E := fun t ↦ (roll t).1.2.2.1
  let y : ℕ → F := fun t ↦ (roll t).2.1.1
  let M : ℕ → ℝ := acApdhgCombinedEst f gradf A μ_d xTilde y
  have hprev_eq : ∀ t : ℕ, (roll (t + 1)).1.2.2.2 = xTilde t ∧
      (roll (t + 1)).2.1.2 = y t ∧ (roll (t + 1)).2.2.2.2 = (roll t).2.2.2.1 :=
    fun _ ↦ ⟨rfl, rfl, rfl⟩
  have hx_mem : ∀ t, x t ∈ X := by
    intro t; cases t with
    | zero => exact hx₀
    | succ n =>
      let p := acApdhgNextStepPair f gradf A μ_d β₀ α η₁ n (roll n)
      let hx_ex := existsUnique_primalProx_isMinOn hX_closed hX_ne hf0_conv hf0_lsc
        (le_max_right p.1 0)
        ((ContinuousLinearMap.adjoint A) (roll n).2.1.1 + gradf (roll n).1.2.2.1) (roll n).1.2.1
      exact (Classical.choose_spec hx_ex.exists).1
  have hxTilde_mem : ∀ t, xTilde t ∈ X := by
    intro t; induction t with
    | zero => exact hx₀
    | succ n ih =>
      let p := acApdhgNextStepPair f gradf A μ_d β₀ α η₁ n (roll n)
      have hτ_nn : 0 ≤ max p.2 0 / μ_d := div_nonneg (le_max_right _ _) hμ.le
      exact convex_mem_of_xTilde_step hSmooth.convex hτ_nn (hx_mem (n + 1)) ih rfl
  have hM_nn : ∀ t, 0 ≤ M t := acApdhgCombinedEst_nonneg hSmooth A hμ hxTilde_mem y
  have hbounds := adaptive_pos_and_tau_bounds hμ hβ1 hα0 hα1 hη₁ hM_nn
  have hpair_eq : ∀ t : ℕ, (roll t).2.2.1 = adaptiveEta μ_d β₀ α η₁ M t ∧
      (roll t).2.2.2.1 = adaptiveTau μ_d β₀ α η₁ M t := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => exact ⟨rfl, rfl⟩
      | 1 => exact ⟨rfl, rfl⟩
      | 2 =>
        have hm1 : localOpNormEst A (roll 1).2.1.2 (roll 1).2.1.1 ^ 2 / μ_d +
            ‖gradf (roll 1).1.2.2.1 - gradf (roll 1).1.2.2.2‖ /
              ‖(roll 1).1.2.2.1 - (roll 1).1.2.2.2‖ = M 1 := by
          dsimp only [M]; rw [acApdhgCombinedEst_def, localSmoothEst_one]; rfl
        change (acApdhgNextStepPair f gradf A μ_d β₀ α η₁ 1 (roll 1)).1 =
            adaptiveEta μ_d β₀ α η₁ M 2 ∧
          (acApdhgNextStepPair f gradf A μ_d β₀ α η₁ 1 (roll 1)).2 =
            adaptiveTau μ_d β₀ α η₁ M 2
        dsimp only [acApdhgNextStepPair]
        rw [hm1, adaptiveEta_two, adaptiveTau_two]
        exact ⟨rfl, rfl⟩
      | m + 3 =>
        obtain ⟨ihη, ihτ⟩ := ih (m + 2) (by omega)
        obtain ⟨_, ihτ_prev⟩ := ih (m + 1) (by omega)
        have hmt : localOpNormEst A (roll (m + 2)).2.1.2 (roll (m + 2)).2.1.1 ^ 2 / μ_d +
            ‖gradf (roll (m + 2)).1.2.2.1 - gradf (roll (m + 2)).1.2.2.2‖ ^ 2 /
              (2 * (f (roll (m + 2)).1.2.2.2 - f (roll (m + 2)).1.2.2.1 -
                ⟪gradf (roll (m + 2)).1.2.2.1,
                  (roll (m + 2)).1.2.2.2 - (roll (m + 2)).1.2.2.1⟫_ℝ)) = M (m + 2) := by
          dsimp only [M]; rw [acApdhgCombinedEst_def, localSmoothEst_add_two]; rfl
        change (acApdhgNextStepPair f gradf A μ_d β₀ α η₁ (m + 2) (roll (m + 2))).1 =
            adaptiveEta μ_d β₀ α η₁ M (m + 3) ∧
          (acApdhgNextStepPair f gradf A μ_d β₀ α η₁ (m + 2) (roll (m + 2))).2 =
            adaptiveTau μ_d β₀ α η₁ M (m + 3)
        dsimp only [acApdhgNextStepPair]
        rw [hmt, (hprev_eq (m + 1)).2.2, ihη, ihτ, ihτ_prev, adaptiveEta_add_three,
          adaptiveTau_add_three]
        exact ⟨rfl, rfl⟩
  refine ⟨x, xBar, xTilde, y, rfl, ?_⟩
  rw [isAcApdhgTraj_iff]
  have hy₀_min : IsMinOn (fun u ↦ ⟪-(A (x 0)), u⟫_ℝ + g u + (μ_d / 2) * ‖yTilde₀ - u‖ ^ 2) Y
      (y 0) := by
    change IsMinOn (fun u ↦ ⟪-(A x₀), u⟫_ℝ + g u + (μ_d / 2) * ‖yTilde₀ - u‖ ^ 2) Y y₀
    simpa only [zero_div, zero_mul, add_zero] using hy₀_spec.2
  refine ⟨hx₀, rfl, rfl, hyTilde₀, ⟨hy₀_spec.1, hy₀_min⟩, fun t ht ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
  let p := acApdhgNextStepPair f gradf A μ_d β₀ α η₁ n (roll n)
  have hp1 : p.1 = adaptiveEta μ_d β₀ α η₁ M (n + 1) := (hpair_eq (n + 1)).1
  have hp2 : p.2 = adaptiveTau μ_d β₀ α η₁ M (n + 1) := (hpair_eq (n + 1)).2
  have hη_pos : 0 < p.1 := hp1 ▸ hbounds.1 (n + 1) (Nat.succ_pos n)
  have hτ_nn : 0 ≤ p.2 := by
    rw [hp2]
    cases n with
    | zero => simp
    | succ m => exact hμ.le.trans (hbounds.2.1 (m + 2) (by omega)).1
  have hmax1 : max p.1 0 = adaptiveEta μ_d β₀ α η₁ M (n + 1) := by
    rw [max_eq_left hη_pos.le, hp1]
  have hmax2 : max p.2 0 = adaptiveTau μ_d β₀ α η₁ M (n + 1) := by
    rw [max_eq_left hτ_nn, hp2]
  let hx_ex := existsUnique_primalProx_isMinOn hX_closed hX_ne hf0_conv hf0_lsc
    (le_max_right p.1 0)
    ((ContinuousLinearMap.adjoint A) (roll n).2.1.1 + gradf (roll n).1.2.2.1) (roll n).1.2.1
  have hx_spec := Classical.choose_spec hx_ex.exists
  let hy_ex := existsUnique_dualDoubleProx_isMinOn hY_closed hY_ne hg_conv hg_lsc
    (add_pos_of_pos_of_nonneg hμ (le_max_right p.2 0)) (-(A (x (n + 1)))) yTilde₀ (roll n).2.1.1
  have hy_spec := Classical.choose_spec hy_ex.exists
  simp only [Nat.add_sub_cancel]
  refine ⟨⟨hx_spec.1, ?_⟩, rfl, ?_, ⟨hy_spec.1, ?_⟩⟩
  · rw [isMinOn_iff]
    intro u hu
    have h := hx_spec.2 hu
    change max p.1 0 * (⟪(ContinuousLinearMap.adjoint A) (y n) + gradf (xTilde n), x (n + 1)⟫_ℝ +
        0) + (1 / 2) * ‖xBar n - x (n + 1)‖ ^ 2 ≤
      max p.1 0 * (⟪(ContinuousLinearMap.adjoint A) (y n) + gradf (xTilde n), u⟫_ℝ + 0) +
        (1 / 2) * ‖xBar n - u‖ ^ 2 at h
    simpa only [add_zero, hmax1] using h
  · change (1 + max p.2 0 / μ_d)⁻¹ • (x (n + 1) + (max p.2 0 / μ_d) • xTilde n) =
      (1 + adaptiveTauTilde μ_d β₀ α η₁ M (n + 1))⁻¹ •
        (x (n + 1) + adaptiveTauTilde μ_d β₀ α η₁ M (n + 1) • xTilde n)
    rw [hmax2, adaptiveTauTilde_def]
  · rw [isMinOn_iff]
    intro u hu
    have h := hy_spec.2 hu
    change ⟪-(A (x (n + 1))), y (n + 1)⟫_ℝ + g (y (n + 1)) +
        (μ_d / 2) * ‖yTilde₀ - y (n + 1)‖ ^ 2 + (max p.2 0 / 2) * ‖y n - y (n + 1)‖ ^ 2 ≤
      ⟪-(A (x (n + 1))), u⟫_ℝ + g u + (μ_d / 2) * ‖yTilde₀ - u‖ ^ 2 +
        (max p.2 0 / 2) * ‖y n - u‖ ^ 2 at h
    simpa only [hmax2] using h

/-! ### 3. General Stepsize Conditions and Search-Point Feasibility -/

/-- General stepsize condition predicate for AC-APDHG. -/
def IsAcApdhgStepCond (f : E → ℝ) (gradf : E → E) (A : E →L[ℝ] F)
    (μ_d β₀ : ℝ) (β η τ τTilde : ℕ → ℝ) (xTilde : ℕ → E) (y : ℕ → F) : Prop :=
  0 < μ_d ∧ 0 < β₀ ∧ β₀ < 1 ∧
  τ 1 = 0 ∧ τTilde 1 = 0 ∧ β 1 = 0 ∧ (∀ t ≥ 2, β t = β₀) ∧
  (∀ t ≥ 1, 0 < η t) ∧ (∀ t ≥ 2, 0 < τ t ∧ 0 < τTilde t) ∧
  η 2 ≤ (1 - β₀) * η 1 ∧
  4 * (localOpNormEst A (y 0) (y 1) ^ 2 / μ_d + localSmoothEst f gradf xTilde 1) * η 2 ≤ 1 ∧
  ∀ t ≥ 3,
    η t ≤ 2 * (1 - β₀) ^ 2 * η (t - 1) ∧
    η t ≤ ((τTilde (t - 2) + 1) / τTilde (t - 1)) * η (t - 1) ∧
    η t ≤ ((τ (t - 2) + μ_d) / τ (t - 1)) * η (t - 1) ∧
    4 * (localOpNormEst A (y (t - 2)) (y (t - 1)) ^ 2 / τ (t - 1) +
      localSmoothEst f gradf xTilde (t - 1) / τTilde (t - 1)) * η t ≤ 1

/-- Defining formula for `IsAcApdhgStepCond`. -/
theorem isAcApdhgStepCond_def (f : E → ℝ) (gradf : E → E) (A : E →L[ℝ] F)
    (μ_d β₀ : ℝ) (β η τ τTilde : ℕ → ℝ) (xTilde : ℕ → E) (y : ℕ → F) :
    IsAcApdhgStepCond f gradf A μ_d β₀ β η τ τTilde xTilde y =
      (0 < μ_d ∧ 0 < β₀ ∧ β₀ < 1 ∧
        τ 1 = 0 ∧ τTilde 1 = 0 ∧ β 1 = 0 ∧ (∀ t ≥ 2, β t = β₀) ∧
        (∀ t ≥ 1, 0 < η t) ∧ (∀ t ≥ 2, 0 < τ t ∧ 0 < τTilde t) ∧
        η 2 ≤ (1 - β₀) * η 1 ∧
        4 * (localOpNormEst A (y 0) (y 1) ^ 2 / μ_d +
          localSmoothEst f gradf xTilde 1) * η 2 ≤ 1 ∧
        ∀ t ≥ 3,
          η t ≤ 2 * (1 - β₀) ^ 2 * η (t - 1) ∧
          η t ≤ ((τTilde (t - 2) + 1) / τTilde (t - 1)) * η (t - 1) ∧
          η t ≤ ((τ (t - 2) + μ_d) / τ (t - 1)) * η (t - 1) ∧
          4 * (localOpNormEst A (y (t - 2)) (y (t - 1)) ^ 2 / τ (t - 1) +
            localSmoothEst f gradf xTilde (t - 1) / τTilde (t - 1)) * η t ≤ 1) := rfl

/-- Unfolding characterization of `IsAcApdhgStepCond`. -/
@[simp, grind =]
theorem isAcApdhgStepCond_iff {f : E → ℝ} {gradf : E → E} {A : E →L[ℝ] F}
    {μ_d β₀ : ℝ} {β η τ τTilde : ℕ → ℝ} {xTilde : ℕ → E} {y : ℕ → F} :
    IsAcApdhgStepCond f gradf A μ_d β₀ β η τ τTilde xTilde y ↔
      0 < μ_d ∧ 0 < β₀ ∧ β₀ < 1 ∧
        τ 1 = 0 ∧ τTilde 1 = 0 ∧ β 1 = 0 ∧ (∀ t ≥ 2, β t = β₀) ∧
        (∀ t ≥ 1, 0 < η t) ∧ (∀ t ≥ 2, 0 < τ t ∧ 0 < τTilde t) ∧
        η 2 ≤ (1 - β₀) * η 1 ∧
        4 * (localOpNormEst A (y 0) (y 1) ^ 2 / μ_d +
          localSmoothEst f gradf xTilde 1) * η 2 ≤ 1 ∧
        ∀ t ≥ 3,
          η t ≤ 2 * (1 - β₀) ^ 2 * η (t - 1) ∧
          η t ≤ ((τTilde (t - 2) + 1) / τTilde (t - 1)) * η (t - 1) ∧
          η t ≤ ((τ (t - 2) + μ_d) / τ (t - 1)) * η (t - 1) ∧
          4 * (localOpNormEst A (y (t - 2)) (y (t - 1)) ^ 2 / τ (t - 1) +
            localSmoothEst f gradf xTilde (t - 1) / τTilde (t - 1)) * η t ≤ 1 := Iff.rfl

/-- The unified adaptive stepsize policy satisfies `IsAcApdhgStepCond` whenever `0 < μ_d`,
`β₀ ∈ (0, 1 - √6 / 3]`, `α ∈ (0, 1]`, `0 < η₁`, and `xTilde s ∈ X` under `IsSmoothConvexOn`. -/
theorem acApdhg_adaptive_satisfies_stepCond {X : Set E} {Lf : ℝ} {f : E → ℝ} {gradf : E → E}
    (hSmooth : IsSmoothConvexOn X Lf f gradf) (A : E →L[ℝ] F) {μ_d β₀ α η₁ : ℝ}
    (hμ : 0 < μ_d) (hβ0 : 0 < β₀) (hβ_le : β₀ ≤ 1 - Real.sqrt 6 / 3)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hη₁ : 0 < η₁)
    {xTilde : ℕ → E} (hxTilde : ∀ s, xTilde s ∈ X) (y : ℕ → F) :
    let M := acApdhgCombinedEst f gradf A μ_d xTilde y
    IsAcApdhgStepCond f gradf A μ_d β₀ (acApdhgBeta β₀)
      (adaptiveEta μ_d β₀ α η₁ M) (adaptiveTau μ_d β₀ α η₁ M)
      (adaptiveTauTilde μ_d β₀ α η₁ M) xTilde y := by
  intro M
  have hsqrt6 : 0 < Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 6)
  have hβ1 : β₀ < 1 := lt_of_le_of_lt hβ_le (by linarith)
  have hM : ∀ t, 0 ≤ M t := acApdhgCombinedEst_nonneg hSmooth A hμ hxTilde y
  have hpos := adaptive_pos_and_tau_bounds hμ hβ1 hα0 hα1 hη₁ hM
  have hsc := adaptive_satisfies_step_conditions hμ hβ_le hα0 hα1 hη₁ hM
  rw [isAcApdhgStepCond_iff]
  refine ⟨hμ, hβ0, hβ1, hsc.1, adaptiveTauTilde_one _ _ _ _ _, acApdhgBeta_one β₀,
    fun t ht ↦ acApdhgBeta_of_two_le β₀ ht, hpos.1, fun t ht ↦ ?_, hsc.2.1, ?_, fun t ht ↦ ?_⟩
  · have hτ : 0 < adaptiveTau μ_d β₀ α η₁ M t :=
      lt_of_lt_of_le hμ (hpos.2.1 t ht).1
    exact ⟨hτ, by rw [adaptiveTauTilde_def]; exact div_pos hτ hμ⟩
  · simpa [M, acApdhgCombinedEst_def] using hsc.2.2.1
  · obtain ⟨hc1, hc2, hc3⟩ := hsc.2.2.2 t ht
    have hτ_pos : 0 < adaptiveTau μ_d β₀ α η₁ M (t - 1) :=
      lt_of_lt_of_le hμ (hpos.2.1 (t - 1) (by omega)).1
    have hratio : (adaptiveTauTilde μ_d β₀ α η₁ M (t - 2) + 1) /
        adaptiveTauTilde μ_d β₀ α η₁ M (t - 1) =
        (adaptiveTau μ_d β₀ α η₁ M (t - 2) + μ_d) / adaptiveTau μ_d β₀ α η₁ M (t - 1) := by
      rw [adaptiveTauTilde_def, adaptiveTauTilde_def]
      field_simp [hμ.ne']
    have hcomb : localOpNormEst A (y (t - 2)) (y (t - 1)) ^ 2 /
          adaptiveTau μ_d β₀ α η₁ M (t - 1) +
        localSmoothEst f gradf xTilde (t - 1) / adaptiveTauTilde μ_d β₀ α η₁ M (t - 1) =
        μ_d * M (t - 1) / adaptiveTau μ_d β₀ α η₁ M (t - 1) := by
      rw [adaptiveTauTilde_def]
      have hm_eq : M (t - 1) = localOpNormEst A (y (t - 2)) (y (t - 1)) ^ 2 / μ_d +
          localSmoothEst f gradf xTilde (t - 1) := by
        dsimp only [M]; rw [acApdhgCombinedEst_def, show t - 1 - 1 = t - 2 by omega]
      rw [hm_eq]
      field_simp [hμ.ne', hτ_pos.ne']
    refine ⟨hc1, hratio ▸ hc2, hc2, ?_⟩
    rw [hcomb]
    have hdiv := (div_le_one hτ_pos).2 hc3
    linarith [show 4 * (μ_d * M (t - 1) / adaptiveTau μ_d β₀ α η₁ M (t - 1)) *
      adaptiveEta μ_d β₀ α η₁ M t =
      (4 * μ_d * M (t - 1) * adaptiveEta μ_d β₀ α η₁ M t) /
        adaptiveTau μ_d β₀ α η₁ M (t - 1) by ring]

private lemma adaptivePair_congr_prefix (μ_d β₀ α η₁ : ℝ) {M₁ M₂ : ℕ → ℝ} {N : ℕ}
    (hM : ∀ r, 1 ≤ r → r ≤ N → M₁ r = M₂ r) :
    ∀ t, t ≤ N + 1 →
      adaptiveEta μ_d β₀ α η₁ M₁ t = adaptiveEta μ_d β₀ α η₁ M₂ t ∧
        adaptiveTau μ_d β₀ α η₁ M₁ t = adaptiveTau μ_d β₀ α η₁ M₂ t := by
  intro t ht
  induction t using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact ⟨rfl, rfl⟩
    | 1 => exact ⟨rfl, rfl⟩
    | 2 =>
      have hm1 : M₁ 1 = M₂ 1 := hM 1 le_rfl (by omega)
      simp [hm1]
    | m + 3 =>
      obtain ⟨ihη, ihτ⟩ := ih (m + 2) (by omega) (by omega)
      obtain ⟨_, ihτ2⟩ := ih (m + 1) (by omega) (by omega)
      have hm : M₁ (m + 2) = M₂ (m + 2) := hM (m + 2) (by omega) (by omega)
      have hη : adaptiveEta μ_d β₀ α η₁ M₁ (m + 3) = adaptiveEta μ_d β₀ α η₁ M₂ (m + 3) := by
        rw [adaptiveEta_add_three, adaptiveEta_add_three, ihη, ihτ, ihτ2, hm]
      refine ⟨hη, ?_⟩
      rw [adaptiveTau_add_three, adaptiveTau_add_three, ihτ, hη, hm]

/-- Inductive feasibility of the auxiliary search points `xTilde s ∈ X` under the closed-loop
adaptive parameter sequence `adaptiveTauTilde` whenever `x t ∈ X` and `f` is smooth convex on
`X`. -/
theorem adaptive_xTilde_mem_of_smooth {X : Set E} {Lf : ℝ} {f : E → ℝ} {gradf : E → E}
    (hSmooth : IsSmoothConvexOn X Lf f gradf) (A : E →L[ℝ] F) {μ_d β₀ α η₁ : ℝ}
    (hμ : 0 < μ_d) (hβ1 : β₀ < 1) (hα0 : 0 < α) (hα1 : α ≤ 1) (hη₁ : 0 < η₁)
    {x xTilde : ℕ → E} {y : ℕ → F}
    (hx_mem : ∀ t, x t ∈ X) (hxTilde0 : xTilde 0 = x 0)
    (hxTilde_step : ∀ t ≥ 1,
      let M := acApdhgCombinedEst f gradf A μ_d xTilde y
      xTilde t = (1 + adaptiveTauTilde μ_d β₀ α η₁ M t)⁻¹ •
        (x t + adaptiveTauTilde μ_d β₀ α η₁ M t • xTilde (t - 1))) :
    ∀ s, xTilde s ∈ X := by
  let M := acApdhgCombinedEst f gradf A μ_d xTilde y
  suffices hall : ∀ N : ℕ, (∀ s ≤ N, xTilde s ∈ X) from fun s ↦ hall s s le_rfl
  intro N
  induction N with
  | zero =>
    intro s hs
    obtain rfl : s = 0 := Nat.eq_zero_of_le_zero hs
    rw [hxTilde0]; exact hx_mem 0
  | succ n ihn =>
    intro s hs
    rcases Nat.of_le_succ hs with hsn | rfl
    · exact ihn s hsn
    · let Mtrunc : ℕ → ℝ := fun r ↦ if r ≤ n then M r else 0
      have hMtrunc_nn : ∀ r, 0 ≤ Mtrunc r := fun r ↦ by
        dsimp only [Mtrunc]
        split_ifs with hr
        · dsimp only [M]
          rw [acApdhgCombinedEst_def]
          exact add_nonneg (div_nonneg (sq_nonneg _) hμ.le)
            (localSmoothEst_nonneg hSmooth (ihn (r - 1) (by omega)) (ihn r hr))
        · exact le_rfl
      have hcongr := adaptivePair_congr_prefix μ_d β₀ α η₁ (M₁ := M) (M₂ := Mtrunc) (N := n)
        (fun r _ hrn ↦ by simp [Mtrunc, hrn]) (n + 1) le_rfl
      have hbounds := adaptive_pos_and_tau_bounds hμ hβ1 hα0 hα1 hη₁ hMtrunc_nn
      have hτ_nn : 0 ≤ adaptiveTauTilde μ_d β₀ α η₁ M (n + 1) := by
        rw [adaptiveTauTilde_def, hcongr.2]
        cases n with
        | zero => simp
        | succ m =>
          exact div_nonneg (hμ.le.trans (hbounds.2.1 (m + 2) (by omega)).1) hμ.le
      exact convex_mem_of_xTilde_step hSmooth.convex hτ_nn (hx_mem (n + 1)) (ihn n le_rfl)
        (hxTilde_step (n + 1) (Nat.succ_pos n))

/-! ### 4. Primal Telescoping, Residual Bounds, and Main Gap Theorem -/

/-- Residual term `\widetilde \Delta_t` in the ergodic gap recurrence of AC-APDHG. -/
noncomputable def acApdhgDelta (f : E → ℝ) (gradf : E → E) (A : E →L[ℝ] F)
    (η τ τTilde : ℕ → ℝ) (x xBar xTilde : ℕ → E) (y : ℕ → F) (t : ℕ) : ℝ :=
  η t * ⟪(ContinuousLinearMap.adjoint A) (y (t - 1) - y (t - 2)), x (t - 1) - x t⟫_ℝ -
    (η t * τ (t - 1) / 2) * ‖y (t - 2) - y (t - 1)‖ ^ 2 +
    η t * ⟪gradf (xTilde (t - 1)) - gradf (xTilde (t - 2)), x (t - 1) - x t⟫_ℝ -
    (η t * τTilde (t - 1) / (2 * localSmoothEst f gradf xTilde (t - 1))) *
      ‖gradf (xTilde (t - 1)) - gradf (xTilde (t - 2))‖ ^ 2 -
    (1 / 2) * ‖x t - xBar (t - 1)‖ ^ 2

/-- Defining formula for `acApdhgDelta`. -/
theorem acApdhgDelta_def (f : E → ℝ) (gradf : E → E) (A : E →L[ℝ] F)
    (η τ τTilde : ℕ → ℝ) (x xBar xTilde : ℕ → E) (y : ℕ → F) (t : ℕ) :
    acApdhgDelta f gradf A η τ τTilde x xBar xTilde y t =
      η t * ⟪(ContinuousLinearMap.adjoint A) (y (t - 1) - y (t - 2)), x (t - 1) - x t⟫_ℝ -
        (η t * τ (t - 1) / 2) * ‖y (t - 2) - y (t - 1)‖ ^ 2 +
        η t * ⟪gradf (xTilde (t - 1)) - gradf (xTilde (t - 2)), x (t - 1) - x t⟫_ℝ -
        (η t * τTilde (t - 1) / (2 * localSmoothEst f gradf xTilde (t - 1))) *
          ‖gradf (xTilde (t - 1)) - gradf (xTilde (t - 2))‖ ^ 2 -
        (1 / 2) * ‖x t - xBar (t - 1)‖ ^ 2 := rfl

private lemma stepCond_nonneg_aux {f : E → ℝ} {gradf : E → E} {A : E →L[ℝ] F}
    {μ_d β₀ : ℝ} {β η τ τTilde : ℕ → ℝ} {xTilde : ℕ → E} {y : ℕ → F}
    (hStep : IsAcApdhgStepCond f gradf A μ_d β₀ β η τ τTilde xTilde y) :
    (∀ t ≥ 1, 0 ≤ β t ∧ β t ≤ 1) ∧ (∀ t ≥ 1, 0 ≤ τ t) ∧ (∀ t ≥ 1, 0 ≤ τTilde t) := by
  rw [isAcApdhgStepCond_iff] at hStep
  obtain ⟨_, hβ0, hβ1, hτ1, hτT1, hβ_one, hβ_ge, _, hτ_ge, _⟩ := hStep
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rcases eq_or_lt_of_le ht with rfl | ht2
    · rw [hβ_one]; exact ⟨le_rfl, zero_le_one⟩
    · rw [hβ_ge t ht2]; exact ⟨hβ0.le, hβ1.le⟩
  · rcases eq_or_lt_of_le ht with rfl | ht2
    · rw [hτ1]
    · exact (hτ_ge t ht2).1.le
  · rcases eq_or_lt_of_le ht with rfl | ht2
    · rw [hτT1]
    · exact (hτ_ge t ht2).2.le

/-- Smooth primal telescoping and Jensen inequality for accelerated proximal-center updates
along `x, xBar, xTilde`, valid whenever the primal updates satisfy linearized proximal
optimality and the general stepsize condition `IsAcApdhgStepCond`. -/
theorem smooth_primal_telescope_bound {X : Set E} {Lf : ℝ} {f : E → ℝ} {gradf : E → E}
    (hSmooth : IsSmoothConvexOn X Lf f gradf) (A : E →L[ℝ] F)
    {μ_d β₀ : ℝ} {β η τ τTilde : ℕ → ℝ} {x xBar xTilde : ℕ → E} {y : ℕ → F}
    (hx0 : x 0 ∈ X) (hxBar0 : xBar 0 = x 0) (hxTilde0 : xTilde 0 = x 0)
    (hPrimal : ∀ t ≥ 1,
      (x t ∈ X ∧
        IsMinOn (fun u ↦ η t * ⟪(ContinuousLinearMap.adjoint A) (y (t - 1)) +
          gradf (xTilde (t - 1)), u⟫_ℝ + (1 / 2) * ‖xBar (t - 1) - u‖ ^ 2) X (x t)) ∧
      xBar t = (1 - β t) • xBar (t - 1) + β t • x t ∧
      xTilde t = (1 + τTilde t)⁻¹ • (x t + τTilde t • xTilde (t - 1)))
    (hStep : IsAcApdhgStepCond f gradf A μ_d β₀ β η τ τTilde xTilde y)
    {k : ℕ} (hk : 1 ≤ k) {xRef : E} (hxRef : xRef ∈ X) :
    (∑ t ∈ Finset.Icc 1 k, η (t + 1) * ⟪(ContinuousLinearMap.adjoint A) (y t), x t - xRef⟫_ℝ) +
        shiftedStepSum η k * (f (ergodicIterate η x k) - f xRef) +
        (η 2 / (2 * η 1)) * (‖x 1 - xBar 1‖ ^ 2 + ‖x 2 - x 1‖ ^ 2) +
        ‖xBar (k + 1) - xRef‖ ^ 2 / (2 * β₀) -
        ∑ t ∈ Finset.Icc 1 k, (η (t + 1) * τ t / 2) * ‖y (t - 1) - y t‖ ^ 2 ≤
      ‖x 0 - xRef‖ ^ 2 / (2 * β₀) +
        ∑ t ∈ Finset.Icc 2 (k + 1), acApdhgDelta f gradf A η τ τTilde x xBar xTilde y t := by
  have haux := stepCond_nonneg_aux hStep
  rw [isAcApdhgStepCond_iff] at hStep
  obtain ⟨_, hβ0, hβ1, hτ1, hτT1, hβ_one, hβ_ge, hη_pos, hτ_ge, hη2_le, _, hge3⟩ := hStep
  have hx_mem : ∀ t, x t ∈ X := fun t ↦ by
    cases t with
    | zero => exact hx0
    | succ n => exact (hPrimal (n + 1) (Nat.succ_pos n)).1.1
  have hxTilde_mem : ∀ t, xTilde t ∈ X := by
    intro t; induction t with
    | zero => rw [hxTilde0]; exact hx0
    | succ n ih =>
      exact convex_mem_of_xTilde_step hSmooth.convex (haux.2.2 (n + 1) (Nat.succ_pos n))
        (hx_mem (n + 1)) ih (hPrimal (n + 1) (Nat.succ_pos n)).2.2
  let d : ℕ → E := fun s ↦ (ContinuousLinearMap.adjoint A) (y s) + gradf (xTilde s)
  have hvi : ∀ t ≥ 1, ∀ u ∈ X, 0 ≤ ⟪η t • d (t - 1) + x t - xBar (t - 1), u - x t⟫_ℝ :=
    fun t ht u hu ↦ primal_linearized_prox_vi hSmooth.convex (hη_pos t ht).le (hx_mem t)
      (hPrimal t ht).1.2 hu
  have hxBar1 : xBar 1 = xBar 0 := by
    rw [(hPrimal 1 le_rfl).2.1, hβ_one, sub_zero, one_smul, zero_smul, add_zero]
  have hxTilde1 : xTilde 1 = x 1 := by
    rw [(hPrimal 1 le_rfl).2.2, hτT1, add_zero, inv_one, zero_smul, add_zero, one_smul]
  have hstep_s : ∀ s ∈ Finset.Icc 1 k,
      η (s + 1) * ⟪(ContinuousLinearMap.adjoint A) (y s), x s - xRef⟫_ℝ +
        η (s + 1) * ((τTilde s + 1) * (f (xTilde s) - f xRef) -
          τTilde s * (f (xTilde (s - 1)) - f xRef)) +
        (if s = 1 then (η 2 / (2 * η 1)) * (‖x 1 - xBar 1‖ ^ 2 + ‖x 2 - x 1‖ ^ 2) else 0) +
        (‖xBar (s + 1) - xRef‖ ^ 2 / (2 * β₀) - ‖xBar s - xRef‖ ^ 2 / (2 * β₀)) -
        (η (s + 1) * τ s / 2) * ‖y (s - 1) - y s‖ ^ 2 ≤
      acApdhgDelta f gradf A η τ τTilde x xBar xTilde y (s + 1) := by
    intro s hs
    have hs1 : 1 ≤ s := (Finset.mem_Icc.1 hs).1
    rcases eq_or_lt_of_le hs1 with rfl | hs2
    · have hp2 := primal_prox_center_step_two (φ := fun _ ↦ (0 : ℝ)) hβ0 (hη_pos 1 le_rfl)
        (hη_pos 2 (by omega)).le hη2_le hxBar1
        ((hPrimal 2 (by omega)).2.1.trans (by rw [hβ_ge 2 le_rfl]))
        (by simpa using hvi 1 le_rfl (x 2) (hx_mem 2))
        (by simpa using hvi 2 (by omega) xRef hxRef)
      have hconv1 : f (xTilde 1) - f xRef ≤ ⟪gradf (xTilde 1), x 1 - xRef⟫_ℝ := by
        have h := hSmooth.add_inner_le (hxTilde_mem 1) hxRef
        rw [← neg_sub (xTilde 1) xRef, inner_neg_right] at h
        rw [← hxTilde1]
        linarith
      have hη2_f : η 2 * (f (xTilde 1) - f xRef) ≤ η 2 * ⟪gradf (xTilde 1), x 1 - xRef⟫_ℝ :=
        mul_le_mul_of_nonneg_left hconv1 (hη_pos 2 (by omega)).le
      have hd1 : ⟪d 1, x 1 - xRef⟫_ℝ = ⟪(ContinuousLinearMap.adjoint A) (y 1), x 1 - xRef⟫_ℝ +
          ⟪gradf (xTilde 1), x 1 - xRef⟫_ℝ := inner_add_left _ _ _
      have hd10 : ⟪d 1 - d 0, x 1 - x 2⟫_ℝ =
          ⟪(ContinuousLinearMap.adjoint A) (y 1 - y 0), x 1 - x 2⟫_ℝ +
            ⟪gradf (xTilde 1) - gradf (xTilde 0), x 1 - x 2⟫_ℝ := by
        dsimp only [d]
        rw [show (ContinuousLinearMap.adjoint A) (y 1) + gradf (xTilde 1) -
            ((ContinuousLinearMap.adjoint A) (y 0) + gradf (xTilde 0)) =
            (ContinuousLinearMap.adjoint A) (y 1 - y 0) + (gradf (xTilde 1) - gradf (xTilde 0)) by
          rw [map_sub]; abel, inner_add_left]
      simp only [↓reduceIte, sub_self, mul_zero, add_zero, hτ1, hτT1, zero_add, one_mul, zero_mul,
        sub_zero, zero_div, acApdhgDelta_def, show (1 + 1 : ℕ) = 2 from rfl,
        show (2 - 2 : ℕ) = 0 from rfl] at hp2 ⊢
      rw [hd1, hd10] at hp2
      have hdiv1 (u : E) : (1 / (2 * β₀)) * ‖u‖ ^ 2 = ‖u‖ ^ 2 / (2 * β₀) := by ring
      rw [hdiv1, hdiv1] at hp2
      linarith
    · have ht3 : 3 ≤ s + 1 := by omega
      have hp3 := primal_prox_center_step_ge_three (φ := fun _ ↦ (0 : ℝ)) hβ0 hβ1 (t := s + 1)
        (hη_pos s (by omega)) (hη_pos (s + 1) (by omega)).le (hge3 (s + 1) ht3).1
        (by simpa only [Nat.add_sub_cancel, show s + 1 - 2 = s - 1 by omega] using
          (hPrimal s (by omega)).2.1.trans (by rw [hβ_ge s hs2]))
        ((hPrimal (s + 1) (by omega)).2.1.trans (by rw [hβ_ge (s + 1) (by omega)]))
        (by simpa [show s + 1 - 1 = s from rfl, show s + 1 - 2 = s - 1 by omega] using
          hvi s (by omega) (x (s + 1)) (hx_mem (s + 1)))
        (by simpa using hvi (s + 1) (by omega) xRef hxRef)
      simp only [Nat.add_sub_cancel, show s + 1 - 2 = s - 1 by omega, sub_self, mul_zero,
        add_zero] at hp3
      have hτs_pos : 0 < 1 + τTilde s := by linarith [(hτ_ge s hs2).2]
      have hxT_sub := (smul_xTilde_of_step hτs_pos.ne' (hPrimal s (by omega)).2.2).2
      have hbreg := bregman_eq_norm_grad_sub_sq_div_two_mul_localSmoothEst hSmooth hs2
        (hxTilde_mem (s - 1)) (hxTilde_mem s)
      have hident : ⟪gradf (xTilde s), x s - xRef⟫_ℝ =
          ⟪gradf (xTilde s), xTilde s - xRef⟫_ℝ +
            τTilde s * (f (xTilde s) - f (xTilde (s - 1))) +
            (τTilde s / (2 * localSmoothEst f gradf xTilde s)) *
              ‖gradf (xTilde s) - gradf (xTilde (s - 1))‖ ^ 2 := by
        have hsplit : x s - xRef = (xTilde s - xRef) - (xTilde s - x s) := by abel
        rw [hsplit, inner_sub_right, hxT_sub, real_inner_smul_right]
        have hmul_breg : τTilde s * (f (xTilde (s - 1)) - f (xTilde s) -
            ⟪gradf (xTilde s), xTilde (s - 1) - xTilde s⟫_ℝ) =
            (τTilde s / (2 * localSmoothEst f gradf xTilde s)) *
              ‖gradf (xTilde s) - gradf (xTilde (s - 1))‖ ^ 2 := by
          rw [hbreg]; ring
        linarith
      have hconv_s : f (xTilde s) - f xRef ≤ ⟪gradf (xTilde s), xTilde s - xRef⟫_ℝ := by
        have h := hSmooth.add_inner_le (hxTilde_mem s) hxRef
        rw [← neg_sub (xTilde s) xRef, inner_neg_right] at h
        linarith
      have hgrad_lb : (τTilde s + 1) * (f (xTilde s) - f xRef) -
            τTilde s * (f (xTilde (s - 1)) - f xRef) +
            (τTilde s / (2 * localSmoothEst f gradf xTilde s)) *
              ‖gradf (xTilde s) - gradf (xTilde (s - 1))‖ ^ 2 ≤
          ⟪gradf (xTilde s), x s - xRef⟫_ℝ := by
        rw [hident]; linarith
      have hη_grad := mul_le_mul_of_nonneg_left hgrad_lb (hη_pos (s + 1) (by omega)).le
      have hds : ⟪d s, x s - xRef⟫_ℝ = ⟪(ContinuousLinearMap.adjoint A) (y s), x s - xRef⟫_ℝ +
          ⟪gradf (xTilde s), x s - xRef⟫_ℝ := inner_add_left _ _ _
      have hds_sub : ⟪d s - d (s - 1), x s - x (s + 1)⟫_ℝ =
          ⟪(ContinuousLinearMap.adjoint A) (y s - y (s - 1)), x s - x (s + 1)⟫_ℝ +
            ⟪gradf (xTilde s) - gradf (xTilde (s - 1)), x s - x (s + 1)⟫_ℝ := by
        dsimp only [d]
        rw [show (ContinuousLinearMap.adjoint A) (y s) + gradf (xTilde s) -
            ((ContinuousLinearMap.adjoint A) (y (s - 1)) + gradf (xTilde (s - 1))) =
            (ContinuousLinearMap.adjoint A) (y s - y (s - 1)) +
              (gradf (xTilde s) - gradf (xTilde (s - 1))) by
          rw [map_sub]; abel, inner_add_left]
      have hs_ne1 : s ≠ 1 := by omega
      rw [ite_eq_right_iff.2 (fun h ↦ absurd h hs_ne1), acApdhgDelta_def]
      simp only [Nat.add_sub_cancel, show s + 1 - 2 = s - 1 by omega]
      rw [hds, hds_sub] at hp3
      have hmul_div : η (s + 1) * ((τTilde s / (2 * localSmoothEst f gradf xTilde s)) *
            ‖gradf (xTilde s) - gradf (xTilde (s - 1))‖ ^ 2) =
          (η (s + 1) * τTilde s / (2 * localSmoothEst f gradf xTilde s)) *
            ‖gradf (xTilde s) - gradf (xTilde (s - 1))‖ ^ 2 := by ring
      have hdiv1 (u : E) : (1 / (2 * β₀)) * ‖u‖ ^ 2 = ‖u‖ ^ 2 / (2 * β₀) := by ring
      rw [hdiv1, hdiv1] at hp3
      linarith
  have hsum_le := Finset.sum_le_sum hstep_s
  have hdelta_shift : ∑ s ∈ Finset.Icc 1 k,
      acApdhgDelta f gradf A η τ τTilde x xBar xTilde y (s + 1) =
      ∑ t ∈ Finset.Icc 2 (k + 1), acApdhgDelta f gradf A η τ τTilde x xBar xTilde y t := by
    have himg : Finset.Icc 2 (k + 1) = (Finset.Icc 1 k).image (· + 1) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_image]; constructor
      · intro ⟨h1, h2⟩; exact ⟨t - 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨s, ⟨h1, h2⟩, rfl⟩; omega
    rw [himg, Finset.sum_image (fun a _ b _ h ↦ by omega)]
  have hite_sum : ∑ s ∈ Finset.Icc 1 k,
      (if s = 1 then (η 2 / (2 * η 1)) * (‖x 1 - xBar 1‖ ^ 2 + ‖x 2 - x 1‖ ^ 2) else 0) =
      (η 2 / (2 * η 1)) * (‖x 1 - xBar 1‖ ^ 2 + ‖x 2 - x 1‖ ^ 2) := by
    rw [Finset.sum_ite_eq' (Finset.Icc 1 k) 1]
    simp [Finset.mem_Icc, hk]
  have hbar_tele : ∑ s ∈ Finset.Icc 1 k,
      (‖xBar (s + 1) - xRef‖ ^ 2 / (2 * β₀) - ‖xBar s - xRef‖ ^ 2 / (2 * β₀)) =
      ‖xBar (k + 1) - xRef‖ ^ 2 / (2 * β₀) - ‖x 0 - xRef‖ ^ 2 / (2 * β₀) := by
    have htele : ∀ n : ℕ, ∑ s ∈ Finset.Icc 1 (n + 1),
        (‖xBar (s + 1) - xRef‖ ^ 2 / (2 * β₀) - ‖xBar s - xRef‖ ^ 2 / (2 * β₀)) =
        ‖xBar (n + 2) - xRef‖ ^ 2 / (2 * β₀) - ‖xBar 1 - xRef‖ ^ 2 / (2 * β₀) := by
      intro n; induction n with
      | zero => simp
      | succ r ihr =>
        rw [Finset.sum_Icc_succ_top (by omega), ihr]
        ring
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [htele m, hxBar1, hxBar0]
  have hf_sum_eq : ∑ s ∈ Finset.Icc 1 k,
      η (s + 1) * ((τTilde s + 1) * (f (xTilde s) - f xRef) -
        τTilde s * (f (xTilde (s - 1)) - f xRef)) =
      (∑ t ∈ Finset.Icc 1 (k - 1),
        ((τTilde t + 1) * η (t + 1) - τTilde (t + 1) * η (t + 2)) * (f (xTilde t) - f xRef)) +
        ((τTilde k + 1) * η (k + 1)) * (f (xTilde k) - f xRef) := by
    have htele : ∀ n : ℕ, ∑ s ∈ Finset.Icc 1 (n + 1),
        η (s + 1) * ((τTilde s + 1) * (f (xTilde s) - f xRef) -
          τTilde s * (f (xTilde (s - 1)) - f xRef)) =
        (∑ t ∈ Finset.Icc 1 n,
          ((τTilde t + 1) * η (t + 1) - τTilde (t + 1) * η (t + 2)) * (f (xTilde t) - f xRef)) +
          ((τTilde (n + 1) + 1) * η (n + 2)) * (f (xTilde (n + 1)) - f xRef) := by
      intro n; induction n with
      | zero => simp [hτT1]
      | succ r ihr =>
        rw [Finset.sum_Icc_succ_top (by omega), ihr, Finset.sum_Icc_succ_top (by omega)]
        simp only [Nat.add_sub_cancel]
        ring
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simpa only [Nat.add_sub_cancel] using htele m
  have hsum_η_pos : 0 < shiftedStepSum η k :=
    shiftedStepSum_pos hk fun t ht ↦ hη_pos (t + 1) (by have := (Finset.mem_Icc.1 ht).1; omega)
  have hf_jensen : shiftedStepSum η k * (f (ergodicIterate η x k) - f xRef) ≤
      (∑ t ∈ Finset.Icc 1 (k - 1),
        ((τTilde t + 1) * η (t + 1) - τTilde (t + 1) * η (t + 2)) * (f (xTilde t) - f xRef)) +
        ((τTilde k + 1) * η (k + 1)) * (f (xTilde k) - f xRef) := by
    refine shiftedStepSum_mul_sub_le_xTilde_sum hSmooth.convexOn hk hsum_η_pos hτT1
      (haux.2.2 k hk) (hη_pos (k + 1) (by omega)).le (fun t ht ↦ ?_)
      (fun t ht ↦ ?_) (fun t _ ↦ hxTilde_mem t) xRef
    · have ht1 : 1 ≤ t := (Finset.mem_Icc.1 ht).1
      have hstep_t := (hge3 (t + 2) (by omega)).2.1
      simp only [Nat.add_sub_cancel, show t + 2 - 1 = t + 1 by omega] at hstep_t
      have hτ_pos : 0 < τTilde (t + 1) := (hτ_ge (t + 1) (by omega)).2
      rw [div_mul_eq_mul_div, le_div_iff₀ hτ_pos] at hstep_t
      linarith
    · have ht1 : 1 ≤ t := (Finset.mem_Icc.1 ht).1
      have hpos1 : 0 < 1 + τTilde t := by linarith [haux.2.2 t ht1]
      exact (smul_xTilde_of_step hpos1.ne' (hPrimal t ht1).2.2).1
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum_le
  rw [Finset.sum_sub_distrib] at hbar_tele
  rw [hf_sum_eq, hite_sum, hbar_tele, hdelta_shift] at hsum_le
  linarith

/-- Ergodic primal-dual gap recurrence for AC-APDHG. -/
theorem acApdhg_ergodic_gap_recurrence {X : Set E} {Y : Set F} {Lf : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : F → ℝ} {A : E →L[ℝ] F} {yTilde₀ : F} {μ_d β₀ : ℝ}
    {β η τ τTilde : ℕ → ℝ} {x xBar xTilde : ℕ → E} {y : ℕ → F}
    (hSmooth : IsSmoothConvexOn X Lf f gradf) (hg : ConvexOn ℝ Y g)
    (hTraj : IsAcApdhgTraj X Y gradf g A yTilde₀ μ_d β η τ τTilde x xBar xTilde y)
    (hStep : IsAcApdhgStepCond f gradf A μ_d β₀ β η τ τTilde xTilde y)
    {k : ℕ} (hk : 1 ≤ k) {z : E × F} (hz : z ∈ X ×ˢ Y) :
    shiftedStepSum η k *
        (primalDualGap f g A (ergodicIterate η x k, ergodicIterate η y k) z -
          (μ_d / 2) * ‖yTilde₀ - z.2‖ ^ 2 +
          (μ_d / 2) * ‖yTilde₀ - ergodicIterate η y k‖ ^ 2 +
          (μ_d / 2) * ‖dualTildeIterate μ_d η τ y k - z.2‖ ^ 2) +
      (η 2 / (2 * η 1)) * (‖x 1 - xBar 1‖ ^ 2 + ‖x 2 - x 1‖ ^ 2) ≤
    ‖x 0 - z.1‖ ^ 2 / (2 * β₀) - ‖xBar (k + 1) - z.1‖ ^ 2 / (2 * β₀) +
      ∑ t ∈ Finset.Icc 2 (k + 1), acApdhgDelta f gradf A η τ τTilde x xBar xTilde y t := by
  have haux := stepCond_nonneg_aux hStep
  have hstep_copy := hStep
  rw [isAcApdhgStepCond_iff] at hstep_copy
  obtain ⟨hμ, _, _, hτ1, _, _, _, hη_pos, hτ_ge, _, _, hge3⟩ := hstep_copy
  have hprimal := smooth_primal_telescope_bound hSmooth A hTraj.1 hTraj.2.1 hTraj.2.2.1
    (fun t ht ↦ ⟨(hTraj.2.2.2.2.2 t ht).1, (hTraj.2.2.2.2.2 t ht).2.1,
      (hTraj.2.2.2.2.2 t ht).2.2.1⟩) hStep hk hz.1
  have hdual_s : ∀ s ∈ Finset.Icc 1 k,
      η (s + 1) * (⟪A (x s), z.2⟫_ℝ - (μ_d / 2) * ‖yTilde₀ - z.2‖ ^ 2 - g z.2 -
        ⟪A z.1, y s⟫_ℝ + (μ_d / 2) * ‖yTilde₀ - y s‖ ^ 2 + g (y s) -
        ⟪(ContinuousLinearMap.adjoint A) (y s), x s - z.1⟫_ℝ) +
        ((η (s + 1) * (μ_d + τ s) / 2) * ‖y s - z.2‖ ^ 2 -
          (η (s + 1) * τ s / 2) * ‖y (s - 1) - z.2‖ ^ 2) +
        (η (s + 1) * τ s / 2) * ‖y (s - 1) - y s‖ ^ 2 ≤ 0 := by
    intro s hs
    have hs1 : 1 ≤ s := (Finset.mem_Icc.1 hs).1
    have h3p := acApdhg_dual_three_point hg hTraj hs1 hz.2
    have hmul := mul_le_mul_of_nonneg_left h3p (hη_pos (s + 1) (by omega)).le
    have hadj : ⟪-(A (x s)), y s - z.2⟫_ℝ =
        ⟪A (x s), z.2⟫_ℝ - ⟪A z.1, y s⟫_ℝ -
          ⟪(ContinuousLinearMap.adjoint A) (y s), x s - z.1⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_left, map_sub, inner_neg_left, inner_sub_right,
        inner_sub_right, real_inner_comm (y s) (A (x s)), real_inner_comm (y s) (A z.1)]
      ring
    rw [hadj] at hmul
    linarith
  have hdual_sum := Finset.sum_nonpos hdual_s
  have hy_tele : ∑ s ∈ Finset.Icc 1 k,
      ((η (s + 1) * (μ_d + τ s) / 2) * ‖y s - z.2‖ ^ 2 -
        (η (s + 1) * τ s / 2) * ‖y (s - 1) - z.2‖ ^ 2) =
      ((η (k + 1) * (μ_d + τ k)) / 2) * ‖y k - z.2‖ ^ 2 +
        ∑ t ∈ Finset.Icc 1 (k - 1),
          ((η (t + 1) * (μ_d + τ t) - η (t + 2) * τ (t + 1)) / 2) * ‖y t - z.2‖ ^ 2 := by
    have htele : ∀ n : ℕ, ∑ s ∈ Finset.Icc 1 (n + 1),
        ((η (s + 1) * (μ_d + τ s) / 2) * ‖y s - z.2‖ ^ 2 -
          (η (s + 1) * τ s / 2) * ‖y (s - 1) - z.2‖ ^ 2) =
        ((η (n + 2) * (μ_d + τ (n + 1))) / 2) * ‖y (n + 1) - z.2‖ ^ 2 +
          ∑ t ∈ Finset.Icc 1 n,
            ((η (t + 1) * (μ_d + τ t) - η (t + 2) * τ (t + 1)) / 2) * ‖y t - z.2‖ ^ 2 := by
      intro n; induction n with
      | zero => simp [hτ1]
      | succ r ihr =>
        rw [Finset.sum_Icc_succ_top (by omega), ihr, Finset.sum_Icc_succ_top (by omega)]
        simp only [Nat.add_sub_cancel]
        ring
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simpa only [Nat.add_sub_cancel] using htele m
  have hsum_pos : 0 < shiftedStepSum η k :=
    shiftedStepSum_pos hk fun t ht ↦ hη_pos (t + 1) (by have := (Finset.mem_Icc.1 ht).1; omega)
  have hη_nn : ∀ t ∈ Finset.Icc 1 k, 0 ≤ η (t + 1) :=
    fun t ht ↦ (hη_pos (t + 1) (by have := (Finset.mem_Icc.1 ht).1; omega)).le
  have hg_jensen : shiftedStepSum η k * g (ergodicIterate η y k) ≤
      ∑ s ∈ Finset.Icc 1 k, η (s + 1) * g (y s) :=
    shiftedStepSum_mul_le_ergodicIterate hg hη_nn hsum_pos fun s _ ↦ hTraj.y_mem s
  have hnorm_jensen : shiftedStepSum η k * ((μ_d / 2) * ‖yTilde₀ - ergodicIterate η y k‖ ^ 2) ≤
      ∑ s ∈ Finset.Icc 1 k, η (s + 1) * ((μ_d / 2) * ‖yTilde₀ - y s‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left
      (shiftedStepSum_mul_norm_sub_sq_le_ergodicIterate (u := y) hη_nn hsum_pos yTilde₀)
      (by positivity : 0 ≤ μ_d / 2)
    refine (le_trans (by ring_nf; exact le_rfl) hmul).trans_eq ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  have hdualTilde := shiftedStepSum_mul_dual_reg_le μ_d η τ y hk hμ hsum_pos hτ1 (haux.2.1 k hk)
    (hη_pos (k + 1) (by omega)).le (fun t ht ↦ by
      have ht1 : 1 ≤ t := (Finset.mem_Icc.1 ht).1
      have hst := (hge3 (t + 2) (by omega)).2.2.1
      simp only [Nat.add_sub_cancel, show t + 2 - 1 = t + 1 by omega] at hst
      have hτ_pos : 0 < τ (t + 1) := (hτ_ge (t + 1) (by omega)).1
      rw [div_mul_eq_mul_div, le_div_iff₀ hτ_pos] at hst
      linarith) z.2
  have hlin_x : ∑ s ∈ Finset.Icc 1 k, η (s + 1) * ⟪A (x s), z.2⟫_ℝ =
      shiftedStepSum η k * ⟪A (ergodicIterate η x k), z.2⟫_ℝ := by
    rw [map_ergodicIterate, inner_ergodicIterate_left, ← mul_assoc,
      mul_inv_cancel₀ hsum_pos.ne', one_mul]
  have hlin_y : ∑ s ∈ Finset.Icc 1 k, η (s + 1) * ⟪A z.1, y s⟫_ℝ =
      shiftedStepSum η k * ⟪A z.1, ergodicIterate η y k⟫_ℝ := by
    have hcomm : ∀ u : F, ⟪A z.1, u⟫_ℝ = ⟪u, A z.1⟫_ℝ := fun u ↦ real_inner_comm _ _
    simp_rw [hcomm]
    rw [inner_ergodicIterate_left, ← mul_assoc, mul_inv_cancel₀ hsum_pos.ne', one_mul]
  have hconst_sum (c : ℝ) : ∑ s ∈ Finset.Icc 1 k, η (s + 1) * c = shiftedStepSum η k * c := by
    rw [← Finset.sum_mul, shiftedStepSum_def]
  have hdual_expand : ∑ s ∈ Finset.Icc 1 k,
      η (s + 1) * (⟪A (x s), z.2⟫_ℝ - (μ_d / 2) * ‖yTilde₀ - z.2‖ ^ 2 - g z.2 -
        ⟪A z.1, y s⟫_ℝ + (μ_d / 2) * ‖yTilde₀ - y s‖ ^ 2 + g (y s) -
        ⟪(ContinuousLinearMap.adjoint A) (y s), x s - z.1⟫_ℝ) =
      (∑ s ∈ Finset.Icc 1 k, η (s + 1) * ⟪A (x s), z.2⟫_ℝ) -
        (∑ s ∈ Finset.Icc 1 k, η (s + 1) * ((μ_d / 2) * ‖yTilde₀ - z.2‖ ^ 2)) -
        (∑ s ∈ Finset.Icc 1 k, η (s + 1) * g z.2) -
        (∑ s ∈ Finset.Icc 1 k, η (s + 1) * ⟪A z.1, y s⟫_ℝ) +
        (∑ s ∈ Finset.Icc 1 k, η (s + 1) * ((μ_d / 2) * ‖yTilde₀ - y s‖ ^ 2)) +
        (∑ s ∈ Finset.Icc 1 k, η (s + 1) * g (y s)) -
        ∑ s ∈ Finset.Icc 1 k, η (s + 1) *
          ⟪(ContinuousLinearMap.adjoint A) (y s), x s - z.1⟫_ℝ := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  simp only [Finset.sum_add_distrib] at hdual_sum
  rw [hy_tele, hdual_expand, hlin_x, hlin_y, hconst_sum, hconst_sum] at hdual_sum
  rw [primalDualGap_mk]
  linarith

/-- Cumulative upper bound on the accelerated residual sum `\sum_{t=2}^{k+1} acApdhgDelta ... t`
under `IsAcApdhgStepCond` and the first-step dual Lipschitz bound. -/
theorem sum_acApdhgDelta_le {X : Set E} {Lf : ℝ} {f : E → ℝ} {gradf : E → E}
    (hSmooth : IsSmoothConvexOn X Lf f gradf) (A : E →L[ℝ] F)
    {μ_d β₀ : ℝ} {β η τ τTilde : ℕ → ℝ} {x xBar xTilde : ℕ → E} {y : ℕ → F}
    (hx0 : x 0 ∈ X) (hxBar0 : xBar 0 = x 0) (hxTilde0 : xTilde 0 = x 0)
    (hx_mem : ∀ t, x t ∈ X)
    (hxBar_step : ∀ t ≥ 1, xBar t = (1 - β t) • xBar (t - 1) + β t • x t)
    (hxTilde_step : ∀ t ≥ 1, xTilde t = (1 + τTilde t)⁻¹ • (x t + τTilde t • xTilde (t - 1)))
    (hStep : IsAcApdhgStepCond f gradf A μ_d β₀ β η τ τTilde xTilde y)
    (hy10 : ‖y 1 - y 0‖ ≤ (localOpNormEst A (y 0) (y 1) / μ_d) * ‖x 1 - x 0‖)
    {k : ℕ} (hk : 1 ≤ k) :
    ∑ t ∈ Finset.Icc 2 (k + 1), acApdhgDelta f gradf A η τ τTilde x xBar xTilde y t ≤
      (5 / 4) * η 2 *
          (localOpNormEst A (y 0) (y 1) ^ 2 / μ_d + localSmoothEst f gradf xTilde 1) *
          ‖x 1 - x 0‖ ^ 2 -
        (1 / 4) * ‖x (k + 1) - xBar k‖ ^ 2 := by
  have haux := stepCond_nonneg_aux hStep
  rw [isAcApdhgStepCond_iff] at hStep
  obtain ⟨hμ, hβ0, hβ1, hτ1, hτT1, hβ_one, hβ_ge, hη_pos, hτ_ge, _, hcap2, hge3⟩ := hStep
  have hxTilde_mem : ∀ t, xTilde t ∈ X := by
    intro t; induction t with
    | zero => rw [hxTilde0]; exact hx0
    | succ n ih =>
      exact convex_mem_of_xTilde_step hSmooth.convex (haux.2.2 (n + 1) (Nat.succ_pos n))
        (hx_mem (n + 1)) ih (hxTilde_step (n + 1) (Nat.succ_pos n))
  have hxBar1 : xBar 1 = x 0 := by
    rw [hxBar_step 1 le_rfl, hβ_one, sub_zero, one_smul, zero_smul, add_zero, hxBar0]
  have hxTilde1 : xTilde 1 = x 1 := by
    rw [hxTilde_step 1 le_rfl, hτT1, add_zero, inv_one, zero_smul, add_zero, one_smul]
  have hdelta2 : acApdhgDelta f gradf A η τ τTilde x xBar xTilde y 2 ≤
      (5 / 4) * η 2 *
          (localOpNormEst A (y 0) (y 1) ^ 2 / μ_d + localSmoothEst f gradf xTilde 1) *
          ‖x 1 - x 0‖ ^ 2 -
        (1 / 4) * ‖x 2 - xBar 1‖ ^ 2 := by
    rw [acApdhgDelta_def]
    simp only [show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl, hτ1, hτT1, mul_zero, zero_div,
      zero_mul, sub_zero]
    have hη2_nn : 0 ≤ η 2 := (hη_pos 2 (by omega)).le
    have hLA_nn : 0 ≤ localOpNormEst A (y 0) (y 1) := localOpNormEst_nonneg A (y 0) (y 1)
    have hLf1_nn : 0 ≤ localSmoothEst f gradf xTilde 1 :=
      localSmoothEst_nonneg hSmooth (hxTilde_mem 0) (hxTilde_mem 1)
    have hcsA : ⟪(ContinuousLinearMap.adjoint A) (y 1 - y 0), x 1 - x 2⟫_ℝ ≤
        (localOpNormEst A (y 0) (y 1) ^ 2 / μ_d) * ‖x 1 - x 0‖ * ‖x 1 - x 2‖ := by
      calc ⟪(ContinuousLinearMap.adjoint A) (y 1 - y 0), x 1 - x 2⟫_ℝ
          ≤ ‖(ContinuousLinearMap.adjoint A) (y 1 - y 0)‖ * ‖x 1 - x 2‖ :=
            real_inner_le_norm _ _
        _ = localOpNormEst A (y 0) (y 1) * ‖y 1 - y 0‖ * ‖x 1 - x 2‖ := by
            rw [norm_adjoint_sub_eq_localOpNormEst_mul]
        _ ≤ localOpNormEst A (y 0) (y 1) *
              ((localOpNormEst A (y 0) (y 1) / μ_d) * ‖x 1 - x 0‖) * ‖x 1 - x 2‖ := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hy10 hLA_nn) (norm_nonneg _)
        _ = (localOpNormEst A (y 0) (y 1) ^ 2 / μ_d) * ‖x 1 - x 0‖ * ‖x 1 - x 2‖ := by ring
    have hcsf : ⟪gradf (xTilde 1) - gradf (xTilde 0), x 1 - x 2⟫_ℝ ≤
        localSmoothEst f gradf xTilde 1 * ‖x 1 - x 0‖ * ‖x 1 - x 2‖ := by
      calc ⟪gradf (xTilde 1) - gradf (xTilde 0), x 1 - x 2⟫_ℝ
          ≤ ‖gradf (xTilde 1) - gradf (xTilde 0)‖ * ‖x 1 - x 2‖ := real_inner_le_norm _ _
        _ = localSmoothEst f gradf xTilde 1 * ‖x 1 - x 0‖ * ‖x 1 - x 2‖ := by
            rw [norm_grad_sub_one_eq_localSmoothEst_mul hSmooth (hxTilde_mem 0) (hxTilde_mem 1),
              hxTilde1, hxTilde0]
    set C₂ := η 2 * (localOpNormEst A (y 0) (y 1) ^ 2 / μ_d + localSmoothEst f gradf xTilde 1)
    have hC₂_nn : 0 ≤ C₂ := by positivity
    have hC₂_le : C₂ ≤ 1 / 4 := by dsimp only [C₂]; linarith
    have htri : ‖x 1 - x 2‖ ≤ ‖x 1 - x 0‖ + ‖x 2 - x 0‖ := by
      calc ‖x 1 - x 2‖ = ‖(x 1 - x 0) - (x 2 - x 0)‖ := by congr 1; abel
        _ ≤ ‖x 1 - x 0‖ + ‖x 2 - x 0‖ := norm_sub_le _ _
    have hyoung : ‖x 1 - x 0‖ * (‖x 1 - x 0‖ + ‖x 2 - x 0‖) ≤
        (5 / 4) * ‖x 1 - x 0‖ ^ 2 + ‖x 2 - x 0‖ ^ 2 := by
      have hsq : 0 ≤ ((1 / 2 : ℝ) * ‖x 1 - x 0‖ - ‖x 2 - x 0‖) ^ 2 := sq_nonneg _
      nlinarith
    have hstep1 : η 2 * ⟪(ContinuousLinearMap.adjoint A) (y 1 - y 0), x 1 - x 2⟫_ℝ +
        η 2 * ⟪gradf (xTilde 1) - gradf (xTilde 0), x 1 - x 2⟫_ℝ ≤
        C₂ * (‖x 1 - x 0‖ * ‖x 1 - x 2‖) := by
      have hA_mul := mul_le_mul_of_nonneg_left hcsA hη2_nn
      have hf_mul := mul_le_mul_of_nonneg_left hcsf hη2_nn
      have hsum_eq : η 2 * ((localOpNormEst A (y 0) (y 1) ^ 2 / μ_d) * ‖x 1 - x 0‖ *
            ‖x 1 - x 2‖) +
          η 2 * (localSmoothEst f gradf xTilde 1 * ‖x 1 - x 0‖ * ‖x 1 - x 2‖) =
          C₂ * (‖x 1 - x 0‖ * ‖x 1 - x 2‖) := by
        dsimp only [C₂]; ring
      linarith
    have hstep2 : C₂ * (‖x 1 - x 0‖ * ‖x 1 - x 2‖) ≤
        C₂ * ((5 / 4) * ‖x 1 - x 0‖ ^ 2 + ‖x 2 - x 0‖ ^ 2) :=
      mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left htri (norm_nonneg _)).trans hyoung) hC₂_nn
    rw [hxBar1]
    have hdrop : (1 / 4 - C₂) * ‖x 2 - x 0‖ ^ 2 ≥ 0 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have hC₂_eq : C₂ * ((5 / 4) * ‖x 1 - x 0‖ ^ 2 + ‖x 2 - x 0‖ ^ 2) =
        (5 / 4) * η 2 *
          (localOpNormEst A (y 0) (y 1) ^ 2 / μ_d + localSmoothEst f gradf xTilde 1) *
          ‖x 1 - x 0‖ ^ 2 + C₂ * ‖x 2 - x 0‖ ^ 2 := by
      dsimp only [C₂]; ring
    linarith
  have hdelta_ge3 : ∀ t : ℕ, 3 ≤ t →
      acApdhgDelta f gradf A η τ τTilde x xBar xTilde y t ≤
        (1 / 4) * ‖x (t - 1) - xBar (t - 2)‖ ^ 2 - (1 / 4) * ‖x t - xBar (t - 1)‖ ^ 2 := by
    intro t ht
    set s := t - 1
    have hs2 : 2 ≤ s := by omega
    have hηt_nn : 0 ≤ η t := (hη_pos t (by omega)).le
    obtain ⟨hτs_pos, hτTs_pos⟩ := hτ_ge s hs2
    have hcap_t := (hge3 t ht).2.2.2
    have hy_part : η t * ⟪(ContinuousLinearMap.adjoint A) (y s - y (s - 1)), x s - x t⟫_ℝ -
        (η t * τ s / 2) * ‖y (s - 1) - y s‖ ^ 2 ≤
        (η t * localOpNormEst A (y (s - 1)) (y s) ^ 2 / (2 * τ s)) * ‖x s - x t‖ ^ 2 := by
      have hcs : ⟪(ContinuousLinearMap.adjoint A) (y s - y (s - 1)), x s - x t⟫_ℝ ≤
          localOpNormEst A (y (s - 1)) (y s) * ‖y s - y (s - 1)‖ * ‖x s - x t‖ := by
        calc ⟪(ContinuousLinearMap.adjoint A) (y s - y (s - 1)), x s - x t⟫_ℝ
            ≤ ‖(ContinuousLinearMap.adjoint A) (y s - y (s - 1))‖ * ‖x s - x t‖ :=
              real_inner_le_norm _ _
          _ = localOpNormEst A (y (s - 1)) (y s) * ‖y s - y (s - 1)‖ * ‖x s - x t‖ := by
              rw [norm_adjoint_sub_eq_localOpNormEst_mul]
      have hrev : ‖y (s - 1) - y s‖ = ‖y s - y (s - 1)‖ := norm_sub_rev _ _
      rw [hrev]
      have hmul_cs := mul_le_mul_of_nonneg_left hcs hηt_nn
      have hsq : 0 ≤ η t / (2 * τ s) *
          (τ s * ‖y s - y (s - 1)‖ - localOpNormEst A (y (s - 1)) (y s) * ‖x s - x t‖) ^ 2 := by
        positivity
      have hid : (η t * localOpNormEst A (y (s - 1)) (y s) ^ 2 / (2 * τ s)) * ‖x s - x t‖ ^ 2 -
          (η t * (localOpNormEst A (y (s - 1)) (y s) * ‖y s - y (s - 1)‖ * ‖x s - x t‖) -
            (η t * τ s / 2) * ‖y s - y (s - 1)‖ ^ 2) =
          η t / (2 * τ s) *
            (τ s * ‖y s - y (s - 1)‖ - localOpNormEst A (y (s - 1)) (y s) * ‖x s - x t‖) ^ 2 := by
        field_simp [hτs_pos.ne']; ring
      linarith
    have hf_part : η t * ⟪gradf (xTilde s) - gradf (xTilde (s - 1)), x s - x t⟫_ℝ -
        (η t * τTilde s / (2 * localSmoothEst f gradf xTilde s)) *
          ‖gradf (xTilde s) - gradf (xTilde (s - 1))‖ ^ 2 ≤
        (η t * localSmoothEst f gradf xTilde s / (2 * τTilde s)) * ‖x s - x t‖ ^ 2 := by
      have hcs : η t * ⟪gradf (xTilde s) - gradf (xTilde (s - 1)), x s - x t⟫_ℝ ≤
          η t * ‖gradf (xTilde s) - gradf (xTilde (s - 1))‖ * ‖x s - x t‖ := by
        have h1 := mul_le_mul_of_nonneg_left (real_inner_le_norm
          (gradf (xTilde s) - gradf (xTilde (s - 1))) (x s - x t)) hηt_nn
        linarith
      linarith [mul_norm_grad_sub_sub_div_localSmoothEst_le hSmooth (by omega : 1 ≤ s)
        (hxTilde_mem (s - 1)) (hxTilde_mem s) hηt_nn hτTs_pos (x s - x t)]
    set Ct := η t * (localOpNormEst A (y (s - 1)) (y s) ^ 2 / τ s +
      localSmoothEst f gradf xTilde s / τTilde s)
    have hCt_nn : 0 ≤ Ct := by
      dsimp only [Ct]
      have hL_nn := localSmoothEst_nonneg hSmooth (hxTilde_mem (s - 1)) (hxTilde_mem s)
      positivity
    have hCt_le : Ct ≤ 1 / 4 := by
      dsimp only [Ct]
      have hcap' : 4 * (localOpNormEst A (y (s - 1)) (y s) ^ 2 / τ s +
          localSmoothEst f gradf xTilde s / τTilde s) * η t ≤ 1 := by
        simpa [s, show t - 2 = t - 1 - 1 by omega] using hcap_t
      linarith
    have hx_split : x s - x t = (1 - β₀) • (x s - xBar (s - 1)) + (xBar s - x t) := by
      rw [hxBar_step s (by omega), hβ_ge s hs2]; module
    have hnorm_split : ‖x s - x t‖ ^ 2 ≤
        2 * (1 - β₀) ^ 2 * ‖x s - xBar (s - 1)‖ ^ 2 + 2 * ‖x t - xBar s‖ ^ 2 := by
      refine (norm_sub_sq_le_two_mul_one_sub_sq_add hx_split).trans_eq ?_
      rw [norm_sub_rev (xBar s) (x t)]
    have h1β_sq : (1 - β₀) ^ 2 ≤ 1 := by nlinarith
    have hCt_beta : Ct * (1 - β₀) ^ 2 ≤ 1 / 4 := by
      calc Ct * (1 - β₀) ^ 2 ≤ Ct * 1 := mul_le_mul_of_nonneg_left h1β_sq hCt_nn
        _ ≤ 1 / 4 := by linarith
    have hquad_le : (Ct / 2) * ‖x s - x t‖ ^ 2 ≤
        (1 / 4) * ‖x s - xBar (s - 1)‖ ^ 2 + (1 / 4) * ‖x t - xBar s‖ ^ 2 := by
      have hmul_split := mul_le_mul_of_nonneg_left hnorm_split (show 0 ≤ Ct / 2 by positivity)
      have hdist : (Ct / 2) * (2 * (1 - β₀) ^ 2 * ‖x s - xBar (s - 1)‖ ^ 2 +
            2 * ‖x t - xBar s‖ ^ 2) =
          (Ct * (1 - β₀) ^ 2) * ‖x s - xBar (s - 1)‖ ^ 2 + Ct * ‖x t - xBar s‖ ^ 2 := by ring
      have h1 := mul_le_mul_of_nonneg_right hCt_beta (sq_nonneg ‖x s - xBar (s - 1)‖)
      have h2 := mul_le_mul_of_nonneg_right hCt_le (sq_nonneg ‖x t - xBar s‖)
      linarith
    have hCt_eq : (η t * localOpNormEst A (y (s - 1)) (y s) ^ 2 / (2 * τ s)) * ‖x s - x t‖ ^ 2 +
        (η t * localSmoothEst f gradf xTilde s / (2 * τTilde s)) * ‖x s - x t‖ ^ 2 =
        (Ct / 2) * ‖x s - x t‖ ^ 2 := by
      dsimp only [Ct]; ring
    rw [acApdhgDelta_def, show t - 2 = s - 1 by omega]
    change η t * ⟪(ContinuousLinearMap.adjoint A) (y s - y (s - 1)), x s - x t⟫_ℝ -
        (η t * τ s / 2) * ‖y (s - 1) - y s‖ ^ 2 +
        η t * ⟪gradf (xTilde s) - gradf (xTilde (s - 1)), x s - x t⟫_ℝ -
        (η t * τTilde s / (2 * localSmoothEst f gradf xTilde s)) *
          ‖gradf (xTilde s) - gradf (xTilde (s - 1))‖ ^ 2 -
        (1 / 2) * ‖x t - xBar s‖ ^ 2 ≤
      (1 / 4) * ‖x s - xBar (s - 1)‖ ^ 2 - (1 / 4) * ‖x t - xBar s‖ ^ 2
    linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simpa using hdelta2
  | succ r ihr =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hprev := ihr (Nat.succ_pos r)
    have htop := hdelta_ge3 (r + 1 + 1 + 1) (by omega)
    simp only [Nat.add_sub_cancel, show r + 1 + 1 + 1 - 2 = r + 1 by omega] at htop
    linarith

/-- Main primal-dual gap convergence bound for AC-APDHG under the general stepsize conditions. -/
theorem acApdhg_main_gap_bound {X : Set E} {Y : Set F} {Lf : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : F → ℝ} {A : E →L[ℝ] F} {yTilde₀ : F} {μ_d β₀ : ℝ}
    {β η τ τTilde : ℕ → ℝ} {x xBar xTilde : ℕ → E} {y : ℕ → F}
    (hSmooth : IsSmoothConvexOn X Lf f gradf) (hg : ConvexOn ℝ Y g)
    (hTraj : IsAcApdhgTraj X Y gradf g A yTilde₀ μ_d β η τ τTilde x xBar xTilde y)
    (hStep : IsAcApdhgStepCond f gradf A μ_d β₀ β η τ τTilde xTilde y)
    {k : ℕ} (hk : 1 ≤ k) {z : E × F} (hz : z ∈ X ×ˢ Y) :
    primalDualGap f g A (ergodicIterate η x k, ergodicIterate η y k) z -
        (μ_d / 2) * ‖yTilde₀ - z.2‖ ^ 2 +
        (μ_d / 2) * ‖yTilde₀ - ergodicIterate η y k‖ ^ 2 +
        (μ_d / 2) * ‖dualTildeIterate μ_d η τ y k - z.2‖ ^ 2 ≤
      (shiftedStepSum η k)⁻¹ *
        (‖x 0 - z.1‖ ^ 2 / (2 * β₀) +
          (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (4 * μ_d) +
            5 * η 2 * localSmoothEst f gradf xTilde 1 / 4 - η 2 / (2 * η 1)) *
            ‖x 1 - x 0‖ ^ 2 -
          ‖x (k + 1) - xBar k‖ ^ 2 / 4 - ‖xBar (k + 1) - z.1‖ ^ 2 / (2 * β₀)) := by
  have hrec := acApdhg_ergodic_gap_recurrence hSmooth hg hTraj hStep hk hz
  have hstep_copy := hStep
  rw [isAcApdhgStepCond_iff] at hstep_copy
  obtain ⟨hμ, _, _, hτ1, _, hβ_one, _, hη_pos, _⟩ := hstep_copy
  have hy10 := acApdhg_dual_step_one_bound hg hμ hτ1 hTraj
  have hdelta := sum_acApdhgDelta_le hSmooth A hTraj.1 hTraj.2.1 hTraj.2.2.1 hTraj.x_mem
    (fun t ht ↦ (hTraj.2.2.2.2.2 t ht).2.1) (fun t ht ↦ (hTraj.2.2.2.2.2 t ht).2.2.1)
    hStep hy10 hk
  have hxBar1 : xBar 1 = x 0 := by
    rw [(hTraj.2.2.2.2.2 1 le_rfl).2.1, hβ_one, sub_zero, one_smul, zero_smul, add_zero, hTraj.2.1]
  have hdrop : (η 2 / (2 * η 1)) * ‖x 1 - x 0‖ ^ 2 ≤
      (η 2 / (2 * η 1)) * (‖x 1 - xBar 1‖ ^ 2 + ‖x 2 - x 1‖ ^ 2) := by
    rw [hxBar1]
    have hpos : 0 ≤ η 2 / (2 * η 1) := div_nonneg (hη_pos 2 (by omega)).le
      (mul_nonneg zero_le_two (hη_pos 1 le_rfl).le)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hpos
  have hsum_pos : 0 < shiftedStepSum η k :=
    shiftedStepSum_pos hk fun t ht ↦ hη_pos (t + 1) (by have := (Finset.mem_Icc.1 ht).1; omega)
  have hcoef : (5 / 4) * η 2 *
        (localOpNormEst A (y 0) (y 1) ^ 2 / μ_d + localSmoothEst f gradf xTilde 1) *
        ‖x 1 - x 0‖ ^ 2 - (η 2 / (2 * η 1)) * ‖x 1 - x 0‖ ^ 2 =
      (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (4 * μ_d) +
        5 * η 2 * localSmoothEst f gradf xTilde 1 / 4 - η 2 / (2 * η 1)) * ‖x 1 - x 0‖ ^ 2 := by
    ring
  have hmul : shiftedStepSum η k *
      (primalDualGap f g A (ergodicIterate η x k, ergodicIterate η y k) z -
        (μ_d / 2) * ‖yTilde₀ - z.2‖ ^ 2 +
        (μ_d / 2) * ‖yTilde₀ - ergodicIterate η y k‖ ^ 2 +
        (μ_d / 2) * ‖dualTildeIterate μ_d η τ y k - z.2‖ ^ 2) ≤
      ‖x 0 - z.1‖ ^ 2 / (2 * β₀) +
        (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (4 * μ_d) +
          5 * η 2 * localSmoothEst f gradf xTilde 1 / 4 - η 2 / (2 * η 1)) *
          ‖x 1 - x 0‖ ^ 2 -
        ‖x (k + 1) - xBar k‖ ^ 2 / 4 - ‖xBar (k + 1) - z.1‖ ^ 2 / (2 * β₀) := by
    linarith
  exact (le_inv_mul_iff₀ hsum_pos).2 hmul

end AcApdhgCore

end Papers.arxiv_2410_01979
