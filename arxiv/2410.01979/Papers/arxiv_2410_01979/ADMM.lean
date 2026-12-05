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

public import Papers.arxiv_2410_01979.Basic
public import Papers.arxiv_2410_01979.AveragingAndStepsize

import Papers.arxiv_2410_01979.Proximal
import PaperLib.Optimization.Minimax.ParametricEnvelope

/-!
# Auto-Conditioned Alternating Direction Method of Multipliers (AC-ADMM)

Formalization of the core AC-ADMM method and convergence analysis of Section 3 of Lan and Li
(`arXiv:2410.01979v1`), treating the two-block linearly constrained convex optimization problem
`\min_{x \in X, w \in W} \{F(x) + G(w) : B w - K x = b\}` on real Hilbert spaces `E`, `F`, `G`:

1. **Algorithm 2 (AC-ADMM)**: trajectory predicate `IsAcAdmmTraj`, equivalent dual proximal
   formulation `acAdmm_dual_update_iff_isMinOn`, and constructive existence and uniqueness for
   prescribed parameters (`acAdmm_existsUnique_traj`) and for the closed-loop adaptive stepsize
   policy (`acAdmm_existsUnique_adaptive_rollout`).
2. **Subproblem optimality and first-step dual bound**: `acAdmm_w_optimality`,
   `acAdmm_dual_three_point_eq`, and `acAdmm_norm_dual_step_one_le`.
3. **Convergence guarantees**: step conditions `IsAcAdmmStepCond`, intermediate ergodic
   saddle-gap bound `acAdmm_ergodic_gap_bound`, and optimality-gap / constraint-violation bounds
   `acAdmm_convergence_bounds`.

## Source correspondence

- Algorithm 2 and dual proximal equivalence: `\label{alg:ac_admm}`,
  `\label{eq:ADMM_equivalent_dual}`.
- Lemma 3.1: `\label{lemma_optimality_conditions}`, `\label{eq_bound_y_1_y_0_K}`.
- Theorem 3.2: `\label{theorem_admm}`, `\label{def_hat_x_k_y_k_admm}`.

## Formalization Notes

The ergodic convergence bounds (`acAdmm_ergodic_gap_bound` and `acAdmm_convergence_bounds`) use
the shifted step-weight sum `shiftedStepSum η k` rather than the literal unshifted denominator
`\sum_{t=1}^k \eta_t` printed in `\eqref{eq:opt_gap}`, and take the nonnegative part
`max (...) 0` under the square root in `\eqref{eq:const_vio}`. See
`README.md#formalization-notes`.
-/

@[expose] public section

open Filter Finset Set Topology
open scoped InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_01979

/-! ### 1. Algorithm 2: AC-ADMM Trajectory, Dual Prox Equivalence, and Rollout Existence -/

section Algorithm2

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Trajectory predicate for the auto-conditioned alternating direction method of multipliers
(AC-ADMM) on real inner product spaces (`[CompleteSpace E]` and `[CompleteSpace F]` supply
`ContinuousLinearMap.adjoint K`). -/
def IsAcAdmmTraj [CompleteSpace E] [CompleteSpace F]
    (X : Set E) (W : Set G) (fF : E → ℝ) (gG : G → ℝ)
    (K : E →L[ℝ] F) (B : G →L[ℝ] F) (b : F) (μ_d : ℝ) (β η τ : ℕ → ℝ)
    (x xBar : ℕ → E) (w : ℕ → G) (y : ℕ → F) : Prop :=
  x 0 ∈ X ∧ xBar 0 = x 0 ∧
  w 0 ∈ W ∧ IsMinOn (fun u ↦ gG u + (1 / (2 * μ_d)) * ‖B u - K (x 0) - b‖ ^ 2) W (w 0) ∧
  y 0 = μ_d⁻¹ • (K (x 0) - B (w 0) + b) ∧
  ∀ t ≥ 1,
    x t ∈ X ∧
    IsMinOn (fun u ↦ η t * (⟪(ContinuousLinearMap.adjoint K) (y (t - 1)), u⟫_ℝ + fF u) +
      (1 / 2) * ‖xBar (t - 1) - u‖ ^ 2) X (x t) ∧
    xBar t = (1 - β t) • xBar (t - 1) + β t • x t ∧
    w t ∈ W ∧
    IsMinOn (fun u ↦ gG u + (τ t + μ_d)⁻¹ *
      (-τ t * ⟪y (t - 1), B u⟫_ℝ + (1 / 2) * ‖B u - K (x t) - b‖ ^ 2)) W (w t) ∧
    y t = (τ t + μ_d)⁻¹ • (τ t • y (t - 1) - (B (w t) - K (x t) - b))

/-- Defining formula for `IsAcAdmmTraj`. -/
theorem isAcAdmmTraj_def [CompleteSpace E] [CompleteSpace F]
    (X : Set E) (W : Set G) (fF : E → ℝ) (gG : G → ℝ)
    (K : E →L[ℝ] F) (B : G →L[ℝ] F) (b : F) (μ_d : ℝ) (β η τ : ℕ → ℝ)
    (x xBar : ℕ → E) (w : ℕ → G) (y : ℕ → F) :
    IsAcAdmmTraj X W fF gG K B b μ_d β η τ x xBar w y =
      (x 0 ∈ X ∧ xBar 0 = x 0 ∧
      w 0 ∈ W ∧ IsMinOn (fun u ↦ gG u + (1 / (2 * μ_d)) * ‖B u - K (x 0) - b‖ ^ 2) W (w 0) ∧
      y 0 = μ_d⁻¹ • (K (x 0) - B (w 0) + b) ∧
      ∀ t ≥ 1,
        x t ∈ X ∧
        IsMinOn (fun u ↦ η t * (⟪(ContinuousLinearMap.adjoint K) (y (t - 1)), u⟫_ℝ + fF u) +
          (1 / 2) * ‖xBar (t - 1) - u‖ ^ 2) X (x t) ∧
        xBar t = (1 - β t) • xBar (t - 1) + β t • x t ∧
        w t ∈ W ∧
        IsMinOn (fun u ↦ gG u + (τ t + μ_d)⁻¹ *
          (-τ t * ⟪y (t - 1), B u⟫_ℝ + (1 / 2) * ‖B u - K (x t) - b‖ ^ 2)) W (w t) ∧
        y t = (τ t + μ_d)⁻¹ • (τ t • y (t - 1) - (B (w t) - K (x t) - b))) := rfl

/-- Unfolding characterization of `IsAcAdmmTraj`. -/
@[simp, grind =]
theorem isAcAdmmTraj_iff [CompleteSpace E] [CompleteSpace F]
    {X : Set E} {W : Set G} {fF : E → ℝ} {gG : G → ℝ}
    {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F} {μ_d : ℝ} {β η τ : ℕ → ℝ}
    {x xBar : ℕ → E} {w : ℕ → G} {y : ℕ → F} :
    IsAcAdmmTraj X W fF gG K B b μ_d β η τ x xBar w y ↔
      x 0 ∈ X ∧ xBar 0 = x 0 ∧
      w 0 ∈ W ∧ IsMinOn (fun u ↦ gG u + (1 / (2 * μ_d)) * ‖B u - K (x 0) - b‖ ^ 2) W (w 0) ∧
      y 0 = μ_d⁻¹ • (K (x 0) - B (w 0) + b) ∧
      ∀ t ≥ 1,
        x t ∈ X ∧
        IsMinOn (fun u ↦ η t * (⟪(ContinuousLinearMap.adjoint K) (y (t - 1)), u⟫_ℝ + fF u) +
          (1 / 2) * ‖xBar (t - 1) - u‖ ^ 2) X (x t) ∧
        xBar t = (1 - β t) • xBar (t - 1) + β t • x t ∧
        w t ∈ W ∧
        IsMinOn (fun u ↦ gG u + (τ t + μ_d)⁻¹ *
          (-τ t * ⟪y (t - 1), B u⟫_ℝ + (1 / 2) * ‖B u - K (x t) - b‖ ^ 2)) W (w t) ∧
        y t = (τ t + μ_d)⁻¹ • (τ t • y (t - 1) - (B (w t) - K (x t) - b)) := Iff.rfl

namespace IsAcAdmmTraj

/-- Every iterate `x t` of an AC-ADMM trajectory belongs to `X`. -/
theorem x_mem [CompleteSpace E] [CompleteSpace F]
    {X : Set E} {W : Set G} {fF : E → ℝ} {gG : G → ℝ}
    {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F} {μ_d : ℝ} {β η τ : ℕ → ℝ}
    {x xBar : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    (h : IsAcAdmmTraj X W fF gG K B b μ_d β η τ x xBar w y) (t : ℕ) : x t ∈ X := by
  cases t with
  | zero => exact h.1
  | succ m => exact (h.2.2.2.2.2 (m + 1) (Nat.succ_pos m)).1

/-- Every iterate `w t` of an AC-ADMM trajectory belongs to `W`. -/
theorem w_mem [CompleteSpace E] [CompleteSpace F]
    {X : Set E} {W : Set G} {fF : E → ℝ} {gG : G → ℝ}
    {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F} {μ_d : ℝ} {β η τ : ℕ → ℝ}
    {x xBar : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    (h : IsAcAdmmTraj X W fF gG K B b μ_d β η τ x xBar w y) (t : ℕ) : w t ∈ W := by
  cases t with
  | zero => exact h.2.2.1
  | succ m => exact (h.2.2.2.2.2 (m + 1) (Nat.succ_pos m)).2.2.2.1

/-- When `X` is convex and `∀ t ≥ 1, 0 ≤ β t ∧ β t ≤ 1`, every prox-center `xBar t` belongs to
`X`. -/
theorem xBar_mem [CompleteSpace E] [CompleteSpace F]
    {X : Set E} {W : Set G} {fF : E → ℝ} {gG : G → ℝ}
    {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F} {μ_d : ℝ} {β η τ : ℕ → ℝ}
    {x xBar : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    (h : IsAcAdmmTraj X W fF gG K B b μ_d β η τ x xBar w y)
    (hX : Convex ℝ X) (hβ : ∀ t ≥ 1, 0 ≤ β t ∧ β t ≤ 1) (t : ℕ) : xBar t ∈ X := by
  induction t with
  | zero => rw [h.2.1]; exact h.1
  | succ m ih =>
    have hstep := h.2.2.2.2.2 (m + 1) (Nat.succ_pos m)
    rw [hstep.2.2.1]
    have hβm := hβ (m + 1) (Nat.succ_pos m)
    exact hX ih (h.x_mem (m + 1)) (sub_nonneg.2 hβm.2) hβm.1 (sub_add_cancel 1 (β (m + 1)))

end IsAcAdmmTraj

/-- Equivalent unconstrained quadratic dual proximal characterization of the AC-ADMM dual update
when `0 < μ_d + τ`. -/
theorem acAdmm_dual_update_iff_isMinOn {μ_d τ : ℝ} (hμτ : 0 < μ_d + τ)
    (B : G →L[ℝ] F) (K : E →L[ℝ] F) (b : F) (xCurr : E) (wCurr : G) (yPrev z : F) :
    IsMinOn (fun y ↦ ⟪B wCurr - K xCurr - b, y⟫_ℝ + (μ_d / 2) * ‖y‖ ^ 2 +
        (τ / 2) * ‖yPrev - y‖ ^ 2) Set.univ z ↔
      z = (τ + μ_d)⁻¹ • (τ • yPrev - (B wCurr - K xCurr - b)) :=
  quad_dual_prox_isMinOn_iff hμτ (B wCurr - K xCurr - b) yPrev z

private lemma existsUnique_admmWSubproblem_on_sub [CompleteSpace G] {W : Set G}
    (hW_closed : IsClosed W) (hW_ne : W.Nonempty) {gG : G → ℝ} (hgG_conv : ConvexOn ℝ W gG)
    (hgG_lsc : LowerSemicontinuousOn gG W) {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {m : ℝ} (hm : 0 < m) (hB : ∀ w₁ ∈ W, ∀ w₂ ∈ W, m * ‖w₁ - w₂‖ ≤ ‖B (w₁ - w₂)‖)
    {μ_d τ : ℝ} (hτμ : 0 < τ + μ_d) (xCurr : E) (yPrev : F) :
    ∃! wStar : G, wStar ∈ W ∧
      IsMinOn (fun w ↦ gG w + (τ + μ_d)⁻¹ *
        (-τ * ⟪yPrev, B w⟫_ℝ + (1 / 2) * ‖B w - K xCurr - b‖ ^ 2)) W wStar := by
  let μW := (τ + μ_d)⁻¹ * m ^ 2
  have hμW : 0 < μW := by positivity
  have hsc : StrongConvexOn W μW (fun w ↦ gG w + (τ + μ_d)⁻¹ *
      (-τ * ⟪yPrev, B w⟫_ℝ + (1 / 2) * ‖B w - K xCurr - b‖ ^ 2)) := by
    refine ⟨hgG_conv.1, fun w₁ hw₁ w₂ hw₂ p q hp hq hpq ↦ ?_⟩
    have hg := hgG_conv.2 hw₁ hw₂ hp hq hpq
    simp only [smul_eq_mul] at hg ⊢
    have hBw : B (p • w₁ + q • w₂) - K xCurr - b =
        p • (B w₁ - K xCurr - b) + q • (B w₂ - K xCurr - b) := by
      rw [map_add, map_smul, map_smul]
      calc p • B w₁ + q • B w₂ - K xCurr - b
          = p • B w₁ + q • B w₂ - (p + q) • K xCurr - (p + q) • b := by
              rw [hpq, one_smul, one_smul]
        _ = p • (B w₁ - K xCurr - b) + q • (B w₂ - K xCurr - b) := by module
    have hnorm := norm_combo_sq hpq (B w₁ - K xCurr - b) (B w₂ - K xCurr - b)
    have hsub : (B w₁ - K xCurr - b) - (B w₂ - K xCurr - b) = B (w₁ - w₂) := by
      rw [map_sub]; abel
    have hB_sq : m ^ 2 * ‖w₁ - w₂‖ ^ 2 ≤ ‖B (w₁ - w₂)‖ ^ 2 := by
      have h1 := hB w₁ hw₁ w₂ hw₂
      have hnn : 0 ≤ m * ‖w₁ - w₂‖ := mul_nonneg hm.le (norm_nonneg _)
      have hsq : (m * ‖w₁ - w₂‖) ^ 2 ≤ ‖B (w₁ - w₂)‖ ^ 2 :=
        sq_le_sq' (by linarith [hnn, norm_nonneg (B (w₁ - w₂))]) h1
      linarith
    have hlin : ⟪yPrev, B (p • w₁ + q • w₂)⟫_ℝ = p * ⟪yPrev, B w₁⟫_ℝ + q * ⟪yPrev, B w₂⟫_ℝ := by
      rw [map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right,
        real_inner_smul_right]
    have hpq_nn : 0 ≤ (τ + μ_d)⁻¹ * (p * q / 2) := by positivity
    have hpen_le := mul_le_mul_of_nonneg_left hB_sq hpq_nn
    rw [hBw, hnorm, hsub, hlin]
    dsimp only [μW]
    have hpen_le' : (τ + μ_d)⁻¹ * (p * q / 2 * (m ^ 2 * ‖w₁ - w₂‖ ^ 2)) ≤
        (τ + μ_d)⁻¹ * (p * q / 2 * ‖B (w₁ - w₂)‖ ^ 2) := by
      calc (τ + μ_d)⁻¹ * (p * q / 2 * (m ^ 2 * ‖w₁ - w₂‖ ^ 2))
          = (τ + μ_d)⁻¹ * (p * q / 2) * (m ^ 2 * ‖w₁ - w₂‖ ^ 2) := by ring
        _ ≤ (τ + μ_d)⁻¹ * (p * q / 2) * ‖B (w₁ - w₂)‖ ^ 2 := hpen_le
        _ = (τ + μ_d)⁻¹ * (p * q / 2 * ‖B (w₁ - w₂)‖ ^ 2) := by ring
    change gG (p • w₁ + q • w₂) + (τ + μ_d)⁻¹ *
        (-τ * (p * ⟪yPrev, B w₁⟫_ℝ + q * ⟪yPrev, B w₂⟫_ℝ) +
          1 / 2 * (p * ‖B w₁ - K xCurr - b‖ ^ 2 + q * ‖B w₂ - K xCurr - b‖ ^ 2 -
            p * q * ‖B (w₁ - w₂)‖ ^ 2)) ≤
        p * (gG w₁ + (τ + μ_d)⁻¹ * (-τ * ⟪yPrev, B w₁⟫_ℝ + 1 / 2 * ‖B w₁ - K xCurr - b‖ ^ 2)) +
        q * (gG w₂ + (τ + μ_d)⁻¹ * (-τ * ⟪yPrev, B w₂⟫_ℝ + 1 / 2 * ‖B w₂ - K xCurr - b‖ ^ 2)) -
        p * q * (((τ + μ_d)⁻¹ * m ^ 2) / 2 * ‖w₁ - w₂‖ ^ 2)
    linarith
  have hlsc : LowerSemicontinuousOn (fun w ↦ gG w + (τ + μ_d)⁻¹ *
      (-τ * ⟪yPrev, B w⟫_ℝ + (1 / 2) * ‖B w - K xCurr - b‖ ^ 2)) W :=
    hgG_lsc.add ((by fun_prop : Continuous _).continuousOn.lowerSemicontinuousOn)
  exact PaperLib.Optimization.existsUnique_isMinOn_of_strongConvexOn_closed hW_closed hW_ne
    hμW hsc hlsc

private lemma existsUnique_admmWSubproblem_zero [CompleteSpace G] {W : Set G}
    (hW_closed : IsClosed W) (hW_ne : W.Nonempty) {gG : G → ℝ} (hgG_conv : ConvexOn ℝ W gG)
    (hgG_lsc : LowerSemicontinuousOn gG W) {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {m : ℝ} (hm : 0 < m) (hB : ∀ w₁ ∈ W, ∀ w₂ ∈ W, m * ‖w₁ - w₂‖ ≤ ‖B (w₁ - w₂)‖)
    {μ_d : ℝ} (hμ : 0 < μ_d) (x₀ : E) :
    ∃! wStar : G, wStar ∈ W ∧
      IsMinOn (fun u ↦ gG u + (1 / (2 * μ_d)) * ‖B u - K x₀ - b‖ ^ 2) W wStar := by
  have heq : (fun u ↦ gG u + (0 + μ_d)⁻¹ * (-0 * ⟪(0 : F), B u⟫_ℝ +
      (1 / 2) * ‖B u - K x₀ - b‖ ^ 2)) =
      fun u ↦ gG u + (1 / (2 * μ_d)) * ‖B u - K x₀ - b‖ ^ 2 := by
    ext u; ring
  have hex := existsUnique_admmWSubproblem_on_sub (K := K) (B := B) (b := b)
    hW_closed hW_ne hgG_conv hgG_lsc hm hB (by linarith : 0 < (0 : ℝ) + μ_d) x₀ (0 : F)
  simpa only [heq] using hex

/-- Constructive existence and uniqueness of the AC-ADMM trajectory for prescribed stepsize
sequences `(β, η, τ)` on nonempty closed convex sets `X ⊆ E`, `W ⊆ G` when `fF`, `gG` are
convex and lower semicontinuous, `0 < μ_d`, `η t ≥ 0`, `τ t ≥ 0`, and `B` is bounded below on
`W - W`. -/
theorem acAdmm_existsUnique_traj [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]
    {X : Set E} (hX_closed : IsClosed X) {W : Set G} (hW_closed : IsClosed W) (hW_ne : W.Nonempty)
    {fF : E → ℝ} (hfF_conv : ConvexOn ℝ X fF) (hfF_lsc : LowerSemicontinuousOn fF X)
    {gG : G → ℝ} (hgG_conv : ConvexOn ℝ W gG) (hgG_lsc : LowerSemicontinuousOn gG W)
    (K : E →L[ℝ] F) (B : G →L[ℝ] F) (b : F)
    {m : ℝ} (hm : 0 < m) (hB : ∀ w₁ ∈ W, ∀ w₂ ∈ W, m * ‖w₁ - w₂‖ ≤ ‖B (w₁ - w₂)‖)
    {μ_d : ℝ} (hμ : 0 < μ_d) {β η τ : ℕ → ℝ}
    (hη : ∀ t ≥ 1, 0 ≤ η t) (hτ : ∀ t ≥ 1, 0 ≤ τ t) {x₀ : E} (hx₀ : x₀ ∈ X) :
    ∃! traj : (ℕ → E) × (ℕ → E) × (ℕ → G) × (ℕ → F),
      traj.1 0 = x₀ ∧
      IsAcAdmmTraj X W fF gG K B b μ_d β η τ traj.1 traj.2.1 traj.2.2.1 traj.2.2.2 := by
  classical
  have hX_ne : X.Nonempty := ⟨x₀, hx₀⟩
  have hw0_ex : ∃! w₀ : G, w₀ ∈ W ∧
      IsMinOn (fun u ↦ gG u + (1 / (2 * μ_d)) * ‖B u - K x₀ - b‖ ^ 2) W w₀ :=
    existsUnique_admmWSubproblem_zero hW_closed hW_ne hgG_conv hgG_lsc hm hB hμ x₀
  let w₀ : G := Classical.choose hw0_ex.exists
  let y₀ : F := μ_d⁻¹ • (K x₀ - B w₀ + b)
  let step : ℕ → E × E × G × F → E × E × G × F := fun idx st ↦
    let t := idx + 1
    let xBarPrev := st.2.1
    let yPrev := st.2.2.2
    let hx_ex := existsUnique_primalProx_isMinOn hX_closed hX_ne hfF_conv hfF_lsc
      (hη t (Nat.succ_pos idx)) ((ContinuousLinearMap.adjoint K) yPrev) xBarPrev
    let xCurr := Classical.choose hx_ex.exists
    let xBarCurr := (1 - β t) • xBarPrev + β t • xCurr
    let hw_ex := existsUnique_admmWSubproblem_on_sub (K := K) (B := B) (b := b)
      hW_closed hW_ne hgG_conv hgG_lsc hm hB
      (add_pos_of_nonneg_of_pos (hτ t (Nat.succ_pos idx)) hμ) xCurr yPrev
    let wCurr := Classical.choose hw_ex.exists
    let yCurr := (τ t + μ_d)⁻¹ • (τ t • yPrev - (B wCurr - K xCurr - b))
    (xCurr, xBarCurr, wCurr, yCurr)
  let seq : ℕ → E × E × G × F := Nat.rec (x₀, x₀, w₀, y₀) step
  let x : ℕ → E := fun t ↦ (seq t).1
  let xBar : ℕ → E := fun t ↦ (seq t).2.1
  let w : ℕ → G := fun t ↦ (seq t).2.2.1
  let y : ℕ → F := fun t ↦ (seq t).2.2.2
  have hw0_spec := Classical.choose_spec hw0_ex.exists
  have htraj : x 0 = x₀ ∧ IsAcAdmmTraj X W fF gG K B b μ_d β η τ x xBar w y := by
    refine ⟨rfl, hx₀, rfl, hw0_spec.1, hw0_spec.2, rfl, fun t ht ↦ ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
    have hx_ex := existsUnique_primalProx_isMinOn hX_closed hX_ne hfF_conv hfF_lsc
      (hη (n + 1) (Nat.succ_pos n)) ((ContinuousLinearMap.adjoint K) (y n)) (xBar n)
    have hx_spec := Classical.choose_spec hx_ex.exists
    have hw_ex := existsUnique_admmWSubproblem_on_sub (K := K) (B := B) (b := b)
      (τ := τ (n + 1)) hW_closed hW_ne hgG_conv hgG_lsc hm hB
      (add_pos_of_nonneg_of_pos (hτ (n + 1) (Nat.succ_pos n)) hμ) (x (n + 1)) (y n)
    have hw_spec := Classical.choose_spec hw_ex.exists
    refine ⟨hx_spec.1, hx_spec.2, rfl, hw_spec.1, ?_, rfl⟩
    simpa only [Nat.add_sub_cancel] using hw_spec.2
  refine ⟨(x, xBar, w, y), htraj, ?_⟩
  rintro ⟨x', xBar', w', y'⟩ ⟨hx'0, htraj'⟩
  dsimp only at hx'0 htraj'
  have hpt : ∀ t : ℕ, (x' t, xBar' t, w' t, y' t) = (x t, xBar t, w t, y t) := by
    intro t
    induction t with
    | zero =>
      have hx_eq : x' 0 = x 0 := hx'0.trans htraj.1.symm
      have hxb_eq : xBar' 0 = xBar 0 := (htraj'.2.1.trans hx'0).trans htraj.2.2.1.symm
      have hw'_mem : w' 0 ∈ W := htraj'.2.2.1
      have hw'_min : IsMinOn (fun u ↦ gG u + (1 / (2 * μ_d)) * ‖B u - K x₀ - b‖ ^ 2) W (w' 0) :=
        hx'0 ▸ htraj'.2.2.2.1
      have hw_eq : w' 0 = w 0 := hw0_ex.unique ⟨hw'_mem, hw'_min⟩ hw0_spec
      have hy_eq : y' 0 = y 0 := by
        have h1 : y' 0 = μ_d⁻¹ • (K x₀ - B (w 0) + b) := by
          rw [htraj'.2.2.2.2.1, hx'0, hw_eq]
        exact h1.trans htraj.2.2.2.2.2.1.symm
      simp [hx_eq, hxb_eq, hw_eq, hy_eq]
    | succ m ih =>
      have hpm : x' m = x m ∧ xBar' m = xBar m ∧ w' m = w m ∧ y' m = y m := by
        simpa [Prod.ext_iff] using ih
      have hs' := htraj'.2.2.2.2.2 (m + 1) (Nat.succ_pos m)
      have hs := htraj.2.2.2.2.2.2 (m + 1) (Nat.succ_pos m)
      have hx_ex := existsUnique_primalProx_isMinOn hX_closed hX_ne hfF_conv hfF_lsc
        (hη (m + 1) (Nat.succ_pos m)) ((ContinuousLinearMap.adjoint K) (y m)) (xBar m)
      have hx_eq : x' (m + 1) = x (m + 1) := by
        refine hx_ex.unique ⟨hs'.1, ?_⟩ ⟨hs.1, ?_⟩
        · simpa only [Nat.add_sub_cancel, hpm.2.1, hpm.2.2.2] using hs'.2.1
        · simpa only [Nat.add_sub_cancel] using hs.2.1
      have hxb_eq : xBar' (m + 1) = xBar (m + 1) := by
        have h1 := hs'.2.2.1
        have h2 := hs.2.2.1
        simp only [Nat.add_sub_cancel] at h1 h2
        rw [h1, h2, hpm.2.1, hx_eq]
      have hw_ex := existsUnique_admmWSubproblem_on_sub (K := K) (B := B) (b := b)
        (τ := τ (m + 1)) hW_closed hW_ne hgG_conv hgG_lsc hm hB
        (add_pos_of_nonneg_of_pos (hτ (m + 1) (Nat.succ_pos m)) hμ) (x (m + 1)) (y m)
      have hw_eq : w' (m + 1) = w (m + 1) := by
        refine hw_ex.unique ⟨hs'.2.2.2.1, ?_⟩ ⟨hs.2.2.2.1, ?_⟩
        · simpa only [Nat.add_sub_cancel, hx_eq, hpm.2.2.2] using hs'.2.2.2.2.1
        · simpa only [Nat.add_sub_cancel] using hs.2.2.2.2.1
      have hy_eq : y' (m + 1) = y (m + 1) := by
        have h1 := hs'.2.2.2.2.2
        have h2 := hs.2.2.2.2.2
        simp only [Nat.add_sub_cancel] at h1 h2
        rw [h1, h2, hpm.2.2.2, hw_eq, hx_eq]
      simp [hx_eq, hxb_eq, hw_eq, hy_eq]
  ext t
  · exact congrArg (fun q ↦ q.1) (hpt t)
  · exact congrArg (fun q ↦ q.2.1) (hpt t)
  · exact congrArg (fun q ↦ q.2.2.1) (hpt t)
  · exact congrArg (fun q ↦ q.2.2.2) (hpt t)

/-- Piecewise step-averaging sequence `β_1 = 0` and `β_t = β₀` for `t ≥ 2`. -/
def acAdmmBeta (β₀ : ℝ) (t : ℕ) : ℝ :=
  if t ≤ 1 then 0 else β₀

/-- Defining formula for `acAdmmBeta`. -/
theorem acAdmmBeta_def (β₀ : ℝ) (t : ℕ) :
    acAdmmBeta β₀ t = if t ≤ 1 then 0 else β₀ := rfl

@[simp, grind =]
theorem acAdmmBeta_zero (β₀ : ℝ) : acAdmmBeta β₀ 0 = 0 := by simp [acAdmmBeta_def]

@[simp, grind =]
theorem acAdmmBeta_one (β₀ : ℝ) : acAdmmBeta β₀ 1 = 0 := by simp [acAdmmBeta_def]

@[simp, grind =]
theorem acAdmmBeta_of_two_le (β₀ : ℝ) {t : ℕ} (ht : 2 ≤ t) :
    acAdmmBeta β₀ t = β₀ := by
  simp [acAdmmBeta_def, show ¬t ≤ 1 by omega]

/-- Local estimator sequence `M t = (localOpNormEst K (y (t - 1)) (y t)) ^ 2 / μ_d` used by the
unified adaptive stepsize policy for AC-ADMM. -/
noncomputable def acAdmmEstSeq [CompleteSpace E] [CompleteSpace F]
    (K : E →L[ℝ] F) (μ_d : ℝ) (y : ℕ → F) (t : ℕ) : ℝ :=
  (localOpNormEst K (y (t - 1)) (y t)) ^ 2 / μ_d

/-- Defining formula for `acAdmmEstSeq`. -/
theorem acAdmmEstSeq_def [CompleteSpace E] [CompleteSpace F]
    (K : E →L[ℝ] F) (μ_d : ℝ) (y : ℕ → F) (t : ℕ) :
    acAdmmEstSeq K μ_d y t = (localOpNormEst K (y (t - 1)) (y t)) ^ 2 / μ_d := rfl

theorem acAdmmEstSeq_nonneg [CompleteSpace E] [CompleteSpace F]
    (K : E →L[ℝ] F) {μ_d : ℝ} (hμ : 0 < μ_d) (y : ℕ → F) (t : ℕ) :
    0 ≤ acAdmmEstSeq K μ_d y t :=
  div_nonneg (sq_nonneg _) hμ.le

private lemma adaptivePair_congr {μ_d β₀ α η₁ : ℝ} {M₁ M₂ : ℕ → ℝ} :
    ∀ t : ℕ, (∀ i, 1 ≤ i → i + 1 ≤ t → M₁ i = M₂ i) →
      adaptiveEta μ_d β₀ α η₁ M₁ t = adaptiveEta μ_d β₀ α η₁ M₂ t ∧
      adaptiveTau μ_d β₀ α η₁ M₁ t = adaptiveTau μ_d β₀ α η₁ M₂ t
  | 0, _ => ⟨by simp, by simp⟩
  | 1, _ => ⟨by simp, by simp⟩
  | 2, hM => ⟨by simp [hM 1 le_rfl (by omega)], by simp⟩
  | n + 3, hM => by
    have ih1 := adaptivePair_congr (μ_d := μ_d) (β₀ := β₀) (α := α) (η₁ := η₁)
      (n + 2) (fun i hi1 hi2 ↦ hM i hi1 (by omega))
    have ih2 := adaptivePair_congr (μ_d := μ_d) (β₀ := β₀) (α := α) (η₁ := η₁)
      (n + 1) (fun i hi1 hi2 ↦ hM i hi1 (by omega))
    have hMn : M₁ (n + 2) = M₂ (n + 2) := hM (n + 2) (by omega) (by omega)
    have hη : adaptiveEta μ_d β₀ α η₁ M₁ (n + 3) = adaptiveEta μ_d β₀ α η₁ M₂ (n + 3) := by
      rw [adaptiveEta_add_three, adaptiveEta_add_three, ih1.1, ih1.2, ih2.2, hMn]
    have hτ : adaptiveTau μ_d β₀ α η₁ M₁ (n + 3) = adaptiveTau μ_d β₀ α η₁ M₂ (n + 3) := by
      rw [adaptiveTau_add_three, adaptiveTau_add_three, ih1.2, hη, hMn]
    exact ⟨hη, hτ⟩

private lemma adaptiveTau_nonneg_of_pos_bounds {μ_d β₀ α η₁ : ℝ} {M : ℕ → ℝ}
    (hμ : 0 < μ_d) (hβ1 : β₀ < 1) (hα0 : 0 < α) (hα1 : α ≤ 1) (hη₁ : 0 < η₁)
    (hM : ∀ j, 0 ≤ M j) (t : ℕ) : 0 ≤ adaptiveTau μ_d β₀ α η₁ M (t + 1) := by
  have hpos := adaptive_pos_and_tau_bounds hμ hβ1 hα0 hα1 hη₁ hM
  cases t with
  | zero => simp
  | succ m => exact le_trans hμ.le (hpos.2.1 (m + 2) (by omega)).1

/-- Constructive existence and uniqueness of the closed-loop adaptive AC-ADMM rollout where `η`
and `τ` depend mutually recursively on the dual iterates `y` through
`localOpNormEst K (y (t - 1)) (y t)`. -/
theorem acAdmm_existsUnique_adaptive_rollout [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]
    {X : Set E} (hX_closed : IsClosed X) {W : Set G} (hW_closed : IsClosed W) (hW_ne : W.Nonempty)
    {fF : E → ℝ} (hfF_conv : ConvexOn ℝ X fF) (hfF_lsc : LowerSemicontinuousOn fF X)
    {gG : G → ℝ} (hgG_conv : ConvexOn ℝ W gG) (hgG_lsc : LowerSemicontinuousOn gG W)
    (K : E →L[ℝ] F) (B : G →L[ℝ] F) (b : F)
    {m : ℝ} (hm : 0 < m) (hB : ∀ w₁ ∈ W, ∀ w₂ ∈ W, m * ‖w₁ - w₂‖ ≤ ‖B (w₁ - w₂)‖)
    {μ_d β₀ α η₁ : ℝ} (hμ : 0 < μ_d) (hβ1 : β₀ < 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hη₁ : 0 < η₁) {x₀ : E} (hx₀ : x₀ ∈ X) :
    ∃! traj : (ℕ → E) × (ℕ → E) × (ℕ → G) × (ℕ → F),
      traj.1 0 = x₀ ∧
      IsAcAdmmTraj X W fF gG K B b μ_d (acAdmmBeta β₀)
        (adaptiveEta μ_d β₀ α η₁ (acAdmmEstSeq K μ_d traj.2.2.2))
        (adaptiveTau μ_d β₀ α η₁ (acAdmmEstSeq K μ_d traj.2.2.2))
        traj.1 traj.2.1 traj.2.2.1 traj.2.2.2 := by
  classical
  have hX_ne : X.Nonempty := ⟨x₀, hx₀⟩
  have hw0_ex : ∃! w₀ : G, w₀ ∈ W ∧
      IsMinOn (fun u ↦ gG u + (1 / (2 * μ_d)) * ‖B u - K x₀ - b‖ ^ 2) W w₀ :=
    existsUnique_admmWSubproblem_zero hW_closed hW_ne hgG_conv hgG_lsc hm hB hμ x₀
  let w₀ : G := Classical.choose hw0_ex.exists
  let y₀ : F := μ_d⁻¹ • (K x₀ - B w₀ + b)
  let stepFn : ∀ n : ℕ, (ℕ → E × E × G × F) → E × E × G × F := fun n prev ↦
    let t := n + 1
    let yHist : ℕ → F := fun j ↦ (prev j).2.2.2
    let MHist := acAdmmEstSeq K μ_d yHist
    let ηt := adaptiveEta μ_d β₀ α η₁ MHist t
    let τt := adaptiveTau μ_d β₀ α η₁ MHist t
    have hMnn : ∀ j, 0 ≤ MHist j := acAdmmEstSeq_nonneg K hμ yHist
    have hpos := adaptive_pos_and_tau_bounds hμ hβ1 hα0 hα1 hη₁ hMnn
    have hηt_nn : 0 ≤ ηt := (hpos.1 t (Nat.succ_pos n)).le
    have hτt_nn : 0 ≤ τt := adaptiveTau_nonneg_of_pos_bounds hμ hβ1 hα0 hα1 hη₁ hMnn n
    let xBarPrev := (prev n).2.1
    let yPrev := (prev n).2.2.2
    let hx_ex := existsUnique_primalProx_isMinOn hX_closed hX_ne hfF_conv hfF_lsc
      hηt_nn ((ContinuousLinearMap.adjoint K) yPrev) xBarPrev
    let xCurr := Classical.choose hx_ex.exists
    let xBarCurr := (1 - acAdmmBeta β₀ t) • xBarPrev + acAdmmBeta β₀ t • xCurr
    let hw_ex := existsUnique_admmWSubproblem_on_sub (K := K) (B := B) (b := b) (τ := τt)
      hW_closed hW_ne hgG_conv hgG_lsc hm hB (add_pos_of_nonneg_of_pos hτt_nn hμ) xCurr yPrev
    let wCurr := Classical.choose hw_ex.exists
    let yCurr := (τt + μ_d)⁻¹ • (τt • yPrev - (B wCurr - K xCurr - b))
    (xCurr, xBarCurr, wCurr, yCurr)
  let hist : ℕ → (ℕ → E × E × G × F) := Nat.rec
    (fun _ ↦ (x₀, x₀, w₀, y₀))
    (fun n prev j ↦ if j ≤ n then prev j else stepFn n prev)
  have hist_stable : ∀ n j : ℕ, j ≤ n → hist n j = hist j j := by
    intro n
    induction n with
    | zero => intro j hj; obtain rfl : j = 0 := Nat.le_zero.1 hj; rfl
    | succ m ih =>
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · rfl
      · have hjm : j ≤ m := Nat.lt_succ_iff.1 hlt
        change (if j ≤ m then hist m j else stepFn m (hist m)) = hist j j
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hjm h, ih j hjm]
  let seq : ℕ → E × E × G × F := fun t ↦ hist t t
  let x : ℕ → E := fun t ↦ (seq t).1
  let xBar : ℕ → E := fun t ↦ (seq t).2.1
  let w : ℕ → G := fun t ↦ (seq t).2.2.1
  let y : ℕ → F := fun t ↦ (seq t).2.2.2
  have hseq_succ : ∀ n : ℕ, seq (n + 1) = stepFn n (hist n) := fun n ↦ by
    change (if n + 1 ≤ n then hist n (n + 1) else stepFn n (hist n)) = stepFn n (hist n)
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  have hhist_eq : ∀ n j : ℕ, j ≤ n → hist n j = seq j := fun n j hj ↦ hist_stable n j hj
  have hM_congr : ∀ n : ℕ,
      adaptiveEta μ_d β₀ α η₁ (acAdmmEstSeq K μ_d (fun j ↦ (hist n j).2.2.2)) (n + 1) =
        adaptiveEta μ_d β₀ α η₁ (acAdmmEstSeq K μ_d y) (n + 1) ∧
      adaptiveTau μ_d β₀ α η₁ (acAdmmEstSeq K μ_d (fun j ↦ (hist n j).2.2.2)) (n + 1) =
        adaptiveTau μ_d β₀ α η₁ (acAdmmEstSeq K μ_d y) (n + 1) := by
    intro n
    refine adaptivePair_congr (n + 1) fun i hi1 hi2 ↦ ?_
    have hi_le : i ≤ n := by omega
    have hi1_le : i - 1 ≤ n := by omega
    simp only [acAdmmEstSeq_def, hhist_eq n i hi_le, hhist_eq n (i - 1) hi1_le]; rfl
  have hw0_spec := Classical.choose_spec hw0_ex.exists
  have htraj : x 0 = x₀ ∧ IsAcAdmmTraj X W fF gG K B b μ_d (acAdmmBeta β₀)
      (adaptiveEta μ_d β₀ α η₁ (acAdmmEstSeq K μ_d y))
      (adaptiveTau μ_d β₀ α η₁ (acAdmmEstSeq K μ_d y)) x xBar w y := by
    refine ⟨rfl, hx₀, rfl, hw0_spec.1, hw0_spec.2, rfl, fun t ht ↦ ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
    have hMnn : ∀ j, 0 ≤ acAdmmEstSeq K μ_d (fun k ↦ (hist n k).2.2.2) j :=
      acAdmmEstSeq_nonneg K hμ _
    have hpos := adaptive_pos_and_tau_bounds hμ hβ1 hα0 hα1 hη₁ hMnn
    have hη_nn : 0 ≤ adaptiveEta μ_d β₀ α η₁
        (acAdmmEstSeq K μ_d (fun k ↦ (hist n k).2.2.2)) (n + 1) :=
      (hpos.1 (n + 1) (Nat.succ_pos n)).le
    have hτ_nn : 0 ≤ adaptiveTau μ_d β₀ α η₁
        (acAdmmEstSeq K μ_d (fun k ↦ (hist n k).2.2.2)) (n + 1) :=
      adaptiveTau_nonneg_of_pos_bounds hμ hβ1 hα0 hα1 hη₁ hMnn n
    have hhist_n : hist n n = seq n := hhist_eq n n le_rfl
    have hx_ex := existsUnique_primalProx_isMinOn hX_closed hX_ne hfF_conv hfF_lsc hη_nn
      ((ContinuousLinearMap.adjoint K) (hist n n).2.2.2) (hist n n).2.1
    have hx_spec := Classical.choose_spec hx_ex.exists
    have hw_ex := existsUnique_admmWSubproblem_on_sub (K := K) (B := B) (b := b)
      (τ := adaptiveTau μ_d β₀ α η₁ (acAdmmEstSeq K μ_d (fun k ↦ (hist n k).2.2.2)) (n + 1))
      hW_closed hW_ne hgG_conv hgG_lsc hm hB (add_pos_of_nonneg_of_pos hτ_nn hμ)
      (Classical.choose hx_ex.exists) (hist n n).2.2.2
    have hw_spec := Classical.choose_spec hw_ex.exists
    have hstep := hseq_succ n
    have hc := hM_congr n
    have hx_val : x (n + 1) = Classical.choose hx_ex.exists := by
      dsimp only [x]; rw [hstep]
    have hxb_val : xBar (n + 1) = (1 - acAdmmBeta β₀ (n + 1)) • xBar n +
        acAdmmBeta β₀ (n + 1) • x (n + 1) := by
      dsimp only [xBar, x]; rw [hstep]
    have hw_val : w (n + 1) = Classical.choose hw_ex.exists := by
      dsimp only [w]; rw [hstep]
    have hy_val : y (n + 1) = (adaptiveTau μ_d β₀ α η₁ (acAdmmEstSeq K μ_d y) (n + 1) + μ_d)⁻¹ •
        (adaptiveTau μ_d β₀ α η₁ (acAdmmEstSeq K μ_d y) (n + 1) • y n -
          (B (w (n + 1)) - K (x (n + 1)) - b)) := by
      have h1 : y (n + 1) =
          (adaptiveTau μ_d β₀ α η₁ (acAdmmEstSeq K μ_d (fun j ↦ (hist n j).2.2.2)) (n + 1) +
            μ_d)⁻¹ •
          (adaptiveTau μ_d β₀ α η₁ (acAdmmEstSeq K μ_d (fun j ↦ (hist n j).2.2.2)) (n + 1) • y n -
            (B (w (n + 1)) - K (x (n + 1)) - b)) := by
        rw [hw_val, hx_val]; dsimp only [y]; rw [hstep]
      rwa [hc.2] at h1
    refine ⟨hx_val ▸ hx_spec.1, ?_, hxb_val, hw_val ▸ hw_spec.1, ?_, hy_val⟩
    · simp only [Nat.add_sub_cancel]
      simpa only [hx_val, hc.1, hhist_n] using hx_spec.2
    · simp only [Nat.add_sub_cancel]
      simpa only [hw_val, hc.2, hx_val, hhist_n] using hw_spec.2
  refine ⟨(x, xBar, w, y), htraj, ?_⟩
  rintro ⟨x', xBar', w', y'⟩ ⟨hx'0, htraj'⟩
  dsimp only at hx'0 htraj'
  have hpt : ∀ t : ℕ, (x' t, xBar' t, w' t, y' t) = (x t, xBar t, w t, y t) := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      cases t with
      | zero =>
        have hx_eq : x' 0 = x 0 := hx'0.trans htraj.1.symm
        have hxb_eq : xBar' 0 = xBar 0 := (htraj'.2.1.trans hx'0).trans htraj.2.2.1.symm
        have hw'_min : IsMinOn (fun u ↦ gG u + (1 / (2 * μ_d)) * ‖B u - K x₀ - b‖ ^ 2) W (w' 0) :=
          hx'0 ▸ htraj'.2.2.2.1
        have hw_eq : w' 0 = w 0 := hw0_ex.unique ⟨htraj'.2.2.1, hw'_min⟩ hw0_spec
        have hy_eq : y' 0 = y 0 := by
          have h1 : y' 0 = μ_d⁻¹ • (K x₀ - B (w 0) + b) := by
            rw [htraj'.2.2.2.2.1, hx'0, hw_eq]
          exact h1.trans htraj.2.2.2.2.2.1.symm
        simp [hx_eq, hxb_eq, hw_eq, hy_eq]
      | succ m =>
        have hprev : ∀ j ≤ m, x' j = x j ∧ xBar' j = xBar j ∧ w' j = w j ∧ y' j = y j := by
          intro j hj
          simpa [Prod.ext_iff] using ih j (Nat.lt_succ_of_le hj)
        have hc' : adaptiveEta μ_d β₀ α η₁ (acAdmmEstSeq K μ_d y') (m + 1) =
            adaptiveEta μ_d β₀ α η₁ (acAdmmEstSeq K μ_d y) (m + 1) ∧
          adaptiveTau μ_d β₀ α η₁ (acAdmmEstSeq K μ_d y') (m + 1) =
            adaptiveTau μ_d β₀ α η₁ (acAdmmEstSeq K μ_d y) (m + 1) := by
          refine adaptivePair_congr (m + 1) fun i hi1 hi2 ↦ ?_
          have hi_le : i ≤ m := by omega
          have hi1_le : i - 1 ≤ m := by omega
          simp only [acAdmmEstSeq_def, (hprev i hi_le).2.2.2, (hprev (i - 1) hi1_le).2.2.2]
        have hMnn : ∀ j, 0 ≤ acAdmmEstSeq K μ_d y j := acAdmmEstSeq_nonneg K hμ y
        have hpos := adaptive_pos_and_tau_bounds hμ hβ1 hα0 hα1 hη₁ hMnn
        have hη_nn : 0 ≤ adaptiveEta μ_d β₀ α η₁ (acAdmmEstSeq K μ_d y) (m + 1) :=
          (hpos.1 (m + 1) (Nat.succ_pos m)).le
        have hτ_nn : 0 ≤ adaptiveTau μ_d β₀ α η₁ (acAdmmEstSeq K μ_d y) (m + 1) :=
          adaptiveTau_nonneg_of_pos_bounds hμ hβ1 hα0 hα1 hη₁ hMnn m
        have hs' := htraj'.2.2.2.2.2 (m + 1) (Nat.succ_pos m)
        have hs := htraj.2.2.2.2.2.2 (m + 1) (Nat.succ_pos m)
        have hm_eq := hprev m le_rfl
        have hx_ex := existsUnique_primalProx_isMinOn hX_closed hX_ne hfF_conv hfF_lsc hη_nn
          ((ContinuousLinearMap.adjoint K) (y m)) (xBar m)
        have hx_eq : x' (m + 1) = x (m + 1) := by
          refine hx_ex.unique ⟨hs'.1, ?_⟩ ⟨hs.1, ?_⟩
          · simpa only [Nat.add_sub_cancel, hc'.1, hm_eq.2.1, hm_eq.2.2.2] using hs'.2.1
          · simpa only [Nat.add_sub_cancel] using hs.2.1
        have hxb_eq : xBar' (m + 1) = xBar (m + 1) := by
          have h1 := hs'.2.2.1
          have h2 := hs.2.2.1
          simp only [Nat.add_sub_cancel] at h1 h2
          rw [h1, h2, hm_eq.2.1, hx_eq]
        have hw_ex := existsUnique_admmWSubproblem_on_sub (K := K) (B := B) (b := b)
          (τ := adaptiveTau μ_d β₀ α η₁ (acAdmmEstSeq K μ_d y) (m + 1))
          hW_closed hW_ne hgG_conv hgG_lsc hm hB (add_pos_of_nonneg_of_pos hτ_nn hμ)
          (x (m + 1)) (y m)
        have hw_eq : w' (m + 1) = w (m + 1) := by
          refine hw_ex.unique ⟨hs'.2.2.2.1, ?_⟩ ⟨hs.2.2.2.1, ?_⟩
          · simpa only [Nat.add_sub_cancel, hc'.2, hx_eq, hm_eq.2.2.2] using hs'.2.2.2.2.1
          · simpa only [Nat.add_sub_cancel] using hs.2.2.2.2.1
        have hy_eq : y' (m + 1) = y (m + 1) := by
          have h1 := hs'.2.2.2.2.2
          have h2 := hs.2.2.2.2.2
          simp only [Nat.add_sub_cancel] at h1 h2
          rw [h1, h2, hc'.2, hm_eq.2.2.2, hw_eq, hx_eq]
        simp [hx_eq, hxb_eq, hw_eq, hy_eq]
  ext t
  · exact congrArg (fun q ↦ q.1) (hpt t)
  · exact congrArg (fun q ↦ q.2.1) (hpt t)
  · exact congrArg (fun q ↦ q.2.2.1) (hpt t)
  · exact congrArg (fun q ↦ q.2.2.2) (hpt t)

end Algorithm2

/-! ### 2. Lemma 3.1: Subproblem Optimality and First-Step Dual Bound -/

section Lemma31

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Inner-product form of the ADMM `w`-subproblem optimality inequality (`t ≥ 0`), without
requiring `[CompleteSpace G]`. -/
theorem acAdmm_w_optimality_inner [CompleteSpace E] [CompleteSpace F]
    {X : Set E} {W : Set G} {fF : E → ℝ} {gG : G → ℝ}
    (hgG : ConvexOn ℝ W gG) {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {μ_d : ℝ} {β η τ : ℕ → ℝ}
    {x xBar : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    (htraj : IsAcAdmmTraj X W fF gG K B b μ_d β η τ x xBar w y)
    (t : ℕ) {wRef : G} (hwRef : wRef ∈ W) :
    0 ≤ gG wRef - gG (w t) - ⟪y t, B (wRef - w t)⟫_ℝ := by
  cases t with
  | zero =>
    have heq : (fun u ↦ gG u + ((0 : ℝ) + μ_d)⁻¹ *
        (-(0 : ℝ) * ⟪(0 : F), B u⟫_ℝ + (1 / 2) * ‖B u - K (x 0) - b‖ ^ 2)) =
        fun u ↦ gG u + (1 / (2 * μ_d)) * ‖B u - K (x 0) - b‖ ^ 2 := by
      ext u; ring
    have hmin : IsMinOn (fun u ↦ gG u + ((0 : ℝ) + μ_d)⁻¹ *
        (-(0 : ℝ) * ⟪(0 : F), B u⟫_ℝ + (1 / 2) * ‖B u - K (x 0) - b‖ ^ 2)) W (w 0) := by
      rw [heq]; exact htraj.2.2.2.1
    have hopt := admm_w_subproblem_optimality_inner hgG htraj.2.2.1 hmin hwRef
    dsimp only at hopt
    have hy0 : ((0 : ℝ) + μ_d)⁻¹ • ((0 : ℝ) • (0 : F) - (B (w 0) - K (x 0) - b)) = y 0 := by
      rw [htraj.2.2.2.2.1, zero_add, zero_smul, zero_sub]
      congr 1; abel
    rwa [hy0] at hopt
  | succ m =>
    have hs := htraj.2.2.2.2.2 (m + 1) (Nat.succ_pos m)
    have hopt := admm_w_subproblem_optimality_inner hgG hs.2.2.2.1 hs.2.2.2.2.1 hwRef
    dsimp only at hopt
    rwa [← hs.2.2.2.2.2] at hopt

/-- First-order variational optimality of the `w`-subproblem along an AC-ADMM trajectory:
for all `t ≥ 0` and `wRef ∈ W`,
`0 ≤ gG wRef - gG (w t) - ⟪(ContinuousLinearMap.adjoint B) (y t), wRef - w t⟫_ℝ`. -/
theorem acAdmm_w_optimality [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]
    {X : Set E} {W : Set G} {fF : E → ℝ} {gG : G → ℝ}
    (hgG : ConvexOn ℝ W gG) {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {μ_d : ℝ} {β η τ : ℕ → ℝ}
    {x xBar : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    (htraj : IsAcAdmmTraj X W fF gG K B b μ_d β η τ x xBar w y)
    (t : ℕ) {wRef : G} (hwRef : wRef ∈ W) :
    0 ≤ gG wRef - gG (w t) - ⟪(ContinuousLinearMap.adjoint B) (y t), wRef - w t⟫_ℝ := by
  simpa only [ContinuousLinearMap.adjoint_inner_left] using
    acAdmm_w_optimality_inner hgG htraj t hwRef

/-- Three-point identity for the initial dual update (`t = 0`) of an AC-ADMM trajectory. -/
theorem acAdmm_dual_three_point_zero_eq [CompleteSpace E] [CompleteSpace F]
    {X : Set E} {W : Set G} {fF : E → ℝ} {gG : G → ℝ}
    {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {μ_d : ℝ} (hμ : 0 < μ_d) {β η τ : ℕ → ℝ}
    {x xBar : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    (htraj : IsAcAdmmTraj X W fF gG K B b μ_d β η τ x xBar w y)
    (yRef : F) :
    ⟪B (w 0) - K (x 0) - b, y 0 - yRef⟫_ℝ + (μ_d / 2) * ‖y 0‖ ^ 2 - (μ_d / 2) * ‖yRef‖ ^ 2 +
        (μ_d / 2) * ‖y 0 - yRef‖ ^ 2 = 0 := by
  have heq := quad_dual_prox_three_point_eq (by linarith : (0 : ℝ) + μ_d ≠ 0)
    (B (w 0) - K (x 0) - b) (0 : F) yRef
  dsimp only at heq
  have hy0 : ((0 : ℝ) + μ_d)⁻¹ • ((0 : ℝ) • (0 : F) - (B (w 0) - K (x 0) - b)) = y 0 := by
    rw [htraj.2.2.2.2.1, zero_add, zero_smul, zero_sub]
    congr 1; abel
  rw [hy0] at heq
  simpa using heq

/-- Three-point identity for the dual proximal update (`t ≥ 1`) of an AC-ADMM trajectory. -/
theorem acAdmm_dual_three_point_eq [CompleteSpace E] [CompleteSpace F]
    {X : Set E} {W : Set G} {fF : E → ℝ} {gG : G → ℝ}
    {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {μ_d : ℝ} (hμ : 0 < μ_d) {β η τ : ℕ → ℝ} (hτ : ∀ t ≥ 1, 0 ≤ τ t)
    {x xBar : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    (htraj : IsAcAdmmTraj X W fF gG K B b μ_d β η τ x xBar w y)
    {t : ℕ} (ht : 1 ≤ t) (yRef : F) :
    ⟪B (w t) - K (x t) - b, y t - yRef⟫_ℝ + (μ_d / 2) * ‖y t‖ ^ 2 - (μ_d / 2) * ‖yRef‖ ^ 2 +
        ((μ_d + τ t) / 2) * ‖y t - yRef‖ ^ 2 =
      (τ t / 2) * ‖y (t - 1) - yRef‖ ^ 2 - (τ t / 2) * ‖y (t - 1) - y t‖ ^ 2 := by
  have hs := htraj.2.2.2.2.2 t ht
  have hne : τ t + μ_d ≠ 0 := by linarith [hτ t ht]
  have heq := quad_dual_prox_three_point_eq hne (B (w t) - K (x t) - b) (y (t - 1)) yRef
  dsimp only at heq
  rwa [← hs.2.2.2.2.2] at heq

/-- First-step dual norm bound along an AC-ADMM trajectory: when `τ 1 = 0`,
`‖y 1 - y 0‖ ≤ (localOpNormEst K (y 0) (y 1) / μ_d) * ‖x 1 - x 0‖`. -/
theorem acAdmm_norm_dual_step_one_le [CompleteSpace E] [CompleteSpace F]
    {X : Set E} {W : Set G} {fF : E → ℝ} {gG : G → ℝ}
    (hgG : ConvexOn ℝ W gG) {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {μ_d : ℝ} (hμ : 0 < μ_d) {β η τ : ℕ → ℝ} (hτ : ∀ t ≥ 1, 0 ≤ τ t) (hτ₁ : τ 1 = 0)
    {x xBar : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    (htraj : IsAcAdmmTraj X W fF gG K B b μ_d β η τ x xBar w y) :
    ‖y 1 - y 0‖ ≤ (localOpNormEst K (y 0) (y 1) / μ_d) * ‖x 1 - x 0‖ := by
  have hd1 := acAdmm_dual_three_point_eq hμ hτ htraj le_rfl (y 0)
  rw [hτ₁] at hd1
  have hd0 := acAdmm_dual_three_point_zero_eq hμ htraj (y 1)
  have hw01 := acAdmm_w_optimality_inner hgG htraj 1 (htraj.w_mem 0)
  have hw10 := acAdmm_w_optimality_inner hgG htraj 0 (htraj.w_mem 1)
  have hw_inner : 0 ≤ ⟪y 1 - y 0, B (w 1 - w 0)⟫_ℝ := by
    have h0' : 0 ≤ gG (w 0) - gG (w 1) + ⟪y 1, B (w 1 - w 0)⟫_ℝ := by
      have hneg : w 0 - w 1 = -(w 1 - w 0) := by abel
      rw [hneg, map_neg, inner_neg_right] at hw01
      linarith
    have heq : ⟪y 1 - y 0, B (w 1 - w 0)⟫_ℝ = ⟪y 1, B (w 1 - w 0)⟫_ℝ - ⟪y 0, B (w 1 - w 0)⟫_ℝ :=
      inner_sub_left _ _ _
    linarith
  have hd_sum : μ_d * ‖y 1 - y 0‖ ^ 2 ≤
      ⟪(K (x 1) - B (w 1)) - (K (x 0) - B (w 0)), y 1 - y 0⟫_ℝ := by
    have hrev : ‖y 0 - y 1‖ = ‖y 1 - y 0‖ := norm_sub_rev _ _
    have hneg_y : y 0 - y 1 = -(y 1 - y 0) := by abel
    have h0_eq : ⟪B (w 0) - K (x 0) - b, y 0 - y 1⟫_ℝ =
        -⟪B (w 0) - K (x 0) - b, y 1 - y 0⟫_ℝ := by
      rw [hneg_y, inner_neg_right]
    have hsub_eq : ⟪(K (x 1) - B (w 1)) - (K (x 0) - B (w 0)), y 1 - y 0⟫_ℝ =
        -(⟪B (w 1) - K (x 1) - b, y 1 - y 0⟫_ℝ - ⟪B (w 0) - K (x 0) - b, y 1 - y 0⟫_ℝ) := by
      have hv : (K (x 1) - B (w 1)) - (K (x 0) - B (w 0)) =
          -((B (w 1) - K (x 1) - b) - (B (w 0) - K (x 0) - b)) := by abel
      rw [hv, inner_neg_left, inner_sub_left]
    rw [hrev] at hd0
    linarith
  have hK_le : μ_d * ‖y 1 - y 0‖ ^ 2 ≤
      ⟪(ContinuousLinearMap.adjoint K) (y 1 - y 0), x 1 - x 0⟫_ℝ := by
    have hsplit : ⟪(K (x 1) - B (w 1)) - (K (x 0) - B (w 0)), y 1 - y 0⟫_ℝ =
        ⟪K (x 1 - x 0), y 1 - y 0⟫_ℝ - ⟪y 1 - y 0, B (w 1 - w 0)⟫_ℝ := by
      have hv : (K (x 1) - B (w 1)) - (K (x 0) - B (w 0)) = K (x 1 - x 0) - B (w 1 - w 0) := by
        rw [map_sub, map_sub]; abel
      rw [hv, inner_sub_left, real_inner_comm (B (w 1 - w 0)) (y 1 - y 0)]
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
    linarith
  exact norm_dual_step_le_of_mul_norm_sq_le_inner hμ hK_le

end Lemma31

/-! ### 3. Theorem 3.2: Step Conditions, Ergodic Gap Bound, and Convergence Guarantees -/

section Theorem32

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Per-iteration cross-term remainder `\Delta_t` in the ergodic Lyapunov analysis of AC-ADMM. -/
noncomputable def acAdmmDelta [CompleteSpace E] [CompleteSpace F]
    (K : E →L[ℝ] F) (η τ : ℕ → ℝ) (x xBar : ℕ → E) (y : ℕ → F) (t : ℕ) : ℝ :=
  η t * ⟪(ContinuousLinearMap.adjoint K) (y (t - 1) - y (t - 2)), x (t - 1) - x t⟫_ℝ -
    (η t * τ (t - 1) / 2) * ‖y (t - 2) - y (t - 1)‖ ^ 2 - (1 / 2) * ‖x t - xBar (t - 1)‖ ^ 2

/-- Defining formula for `acAdmmDelta`. -/
theorem acAdmmDelta_def [CompleteSpace E] [CompleteSpace F]
    (K : E →L[ℝ] F) (η τ : ℕ → ℝ) (x xBar : ℕ → E) (y : ℕ → F) (t : ℕ) :
    acAdmmDelta K η τ x xBar y t =
      η t * ⟪(ContinuousLinearMap.adjoint K) (y (t - 1) - y (t - 2)), x (t - 1) - x t⟫_ℝ -
      (η t * τ (t - 1) / 2) * ‖y (t - 2) - y (t - 1)‖ ^ 2 - (1 / 2) * ‖x t - xBar (t - 1)‖ ^ 2 :=
  rfl

/-- Unfolding `acAdmmDelta` at any index `t`. -/
@[simp, grind =]
theorem acAdmmDelta_apply [CompleteSpace E] [CompleteSpace F]
    (K : E →L[ℝ] F) (η τ : ℕ → ℝ) (x xBar : ℕ → E) (y : ℕ → F) (t : ℕ) :
    acAdmmDelta K η τ x xBar y t =
      η t * ⟪(ContinuousLinearMap.adjoint K) (y (t - 1) - y (t - 2)), x (t - 1) - x t⟫_ℝ -
      (η t * τ (t - 1) / 2) * ‖y (t - 2) - y (t - 1)‖ ^ 2 - (1 / 2) * ‖x t - xBar (t - 1)‖ ^ 2 :=
  rfl

/-- Stepsize and averaging conditions for AC-ADMM, written in multiplication-cleared form so that
zero local operator-norm estimates and `τ 1 = 0` are handled without division by zero. -/
def IsAcAdmmStepCond [CompleteSpace E] [CompleteSpace F]
    (K : E →L[ℝ] F) (μ_d β₀ : ℝ) (β η τ : ℕ → ℝ) (y : ℕ → F) : Prop :=
  0 < μ_d ∧ 0 < β₀ ∧ β₀ < 1 ∧
  τ 1 = 0 ∧ β 1 = 0 ∧ (∀ t ≥ 2, β t = β₀) ∧
  (∀ t ≥ 1, 0 < η t) ∧ (∀ t ≥ 1, 0 ≤ τ t) ∧
  η 2 ≤ (1 - β₀) * η 1 ∧
  4 * (localOpNormEst K (y 0) (y 1)) ^ 2 * η 2 ≤ μ_d ∧
  ∀ t ≥ 3,
    η t ≤ 2 * (1 - β₀) ^ 2 * η (t - 1) ∧
    η t * τ (t - 1) ≤ (τ (t - 2) + μ_d) * η (t - 1) ∧
    4 * (localOpNormEst K (y (t - 2)) (y (t - 1))) ^ 2 * η t ≤ τ (t - 1)

/-- Defining formula for `IsAcAdmmStepCond`. -/
theorem isAcAdmmStepCond_def [CompleteSpace E] [CompleteSpace F]
    (K : E →L[ℝ] F) (μ_d β₀ : ℝ) (β η τ : ℕ → ℝ) (y : ℕ → F) :
    IsAcAdmmStepCond K μ_d β₀ β η τ y =
      (0 < μ_d ∧ 0 < β₀ ∧ β₀ < 1 ∧
      τ 1 = 0 ∧ β 1 = 0 ∧ (∀ t ≥ 2, β t = β₀) ∧
      (∀ t ≥ 1, 0 < η t) ∧ (∀ t ≥ 1, 0 ≤ τ t) ∧
      η 2 ≤ (1 - β₀) * η 1 ∧
      4 * (localOpNormEst K (y 0) (y 1)) ^ 2 * η 2 ≤ μ_d ∧
      ∀ t ≥ 3,
        η t ≤ 2 * (1 - β₀) ^ 2 * η (t - 1) ∧
        η t * τ (t - 1) ≤ (τ (t - 2) + μ_d) * η (t - 1) ∧
        4 * (localOpNormEst K (y (t - 2)) (y (t - 1))) ^ 2 * η t ≤ τ (t - 1)) := rfl

/-- Unfolding characterization of `IsAcAdmmStepCond`. -/
@[simp, grind =]
theorem isAcAdmmStepCond_iff [CompleteSpace E] [CompleteSpace F]
    {K : E →L[ℝ] F} {μ_d β₀ : ℝ} {β η τ : ℕ → ℝ} {y : ℕ → F} :
    IsAcAdmmStepCond K μ_d β₀ β η τ y ↔
      0 < μ_d ∧ 0 < β₀ ∧ β₀ < 1 ∧
      τ 1 = 0 ∧ β 1 = 0 ∧ (∀ t ≥ 2, β t = β₀) ∧
      (∀ t ≥ 1, 0 < η t) ∧ (∀ t ≥ 1, 0 ≤ τ t) ∧
      η 2 ≤ (1 - β₀) * η 1 ∧
      4 * (localOpNormEst K (y 0) (y 1)) ^ 2 * η 2 ≤ μ_d ∧
      ∀ t ≥ 3,
        η t ≤ 2 * (1 - β₀) ^ 2 * η (t - 1) ∧
        η t * τ (t - 1) ≤ (τ (t - 2) + μ_d) * η (t - 1) ∧
        4 * (localOpNormEst K (y (t - 2)) (y (t - 1))) ^ 2 * η t ≤ τ (t - 1) := Iff.rfl

/-- Equivalence between `IsAcAdmmStepCond` and the division-form stepsize inequalities when all
local operator-norm estimates and dual prox weights `τ (t - 1)` (`t ≥ 3`) are positive. -/
theorem isAcAdmmStepCond_iff_div [CompleteSpace E] [CompleteSpace F]
    {K : E →L[ℝ] F} {μ_d β₀ : ℝ} {β η τ : ℕ → ℝ} {y : ℕ → F}
    (hL1 : 0 < localOpNormEst K (y 0) (y 1))
    (hden : ∀ t ≥ 3, 0 < τ (t - 1) ∧ 0 < localOpNormEst K (y (t - 2)) (y (t - 1))) :
    IsAcAdmmStepCond K μ_d β₀ β η τ y ↔
      0 < μ_d ∧ 0 < β₀ ∧ β₀ < 1 ∧
      τ 1 = 0 ∧ β 1 = 0 ∧ (∀ t ≥ 2, β t = β₀) ∧
      (∀ t ≥ 1, 0 < η t) ∧ (∀ t ≥ 1, 0 ≤ τ t) ∧
      η 2 ≤ min ((1 - β₀) * η 1) (μ_d / (4 * (localOpNormEst K (y 0) (y 1)) ^ 2)) ∧
      ∀ t ≥ 3,
        η t ≤ min (2 * (1 - β₀) ^ 2 * η (t - 1))
          (min (((τ (t - 2) + μ_d) / τ (t - 1)) * η (t - 1))
            (τ (t - 1) / (4 * (localOpNormEst K (y (t - 2)) (y (t - 1))) ^ 2))) := by
  rw [isAcAdmmStepCond_iff]
  refine ⟨fun ⟨hμ, hβ0, hβ1, hτ1, hβ_1, hβt, hη, hτ, h2a, h2b, ht⟩ ↦
    ⟨hμ, hβ0, hβ1, hτ1, hβ_1, hβt, hη, hτ, le_min h2a ?_, fun t ht3 ↦ ?_⟩,
    fun ⟨hμ, hβ0, hβ1, hτ1, hβ_1, hβt, hη, hτ, h2, ht⟩ ↦
    ⟨hμ, hβ0, hβ1, hτ1, hβ_1, hβt, hη, hτ, (le_min_iff.1 h2).1, ?_, fun t ht3 ↦ ?_⟩⟩
  · rw [le_div_iff₀' (by positivity)]; exact h2b
  · obtain ⟨hτp, hLp⟩ := hden t ht3
    obtain ⟨ht1, ht2, ht3'⟩ := ht t ht3
    refine le_min ht1 (le_min ?_ ?_)
    · rw [div_mul_eq_mul_div, le_div_iff₀ hτp]; exact ht2
    · rw [le_div_iff₀' (by positivity)]; exact ht3'
  · exact (le_div_iff₀' (by positivity)).1 (le_min_iff.1 h2).2
  · obtain ⟨hτp, hLp⟩ := hden t ht3
    have hti := ht t ht3
    refine ⟨(le_min_iff.1 hti).1, ?_, ?_⟩
    · have h2' := (le_min_iff.1 (le_min_iff.1 hti).2).1
      rw [div_mul_eq_mul_div, le_div_iff₀ hτp] at h2'
      exact h2'
    · exact (le_div_iff₀' (by positivity)).1 (le_min_iff.1 (le_min_iff.1 hti).2).2

private lemma acAdmm_step_two_ineq [CompleteSpace E] [CompleteSpace F]
    {X : Set E} {W : Set G} {fF : E → ℝ} {gG : G → ℝ}
    (hfF : ConvexOn ℝ X fF) (hgG : ConvexOn ℝ W gG)
    {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {μ_d β₀ : ℝ} {β η τ : ℕ → ℝ} {x xBar : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    (htraj : IsAcAdmmTraj X W fF gG K B b μ_d β η τ x xBar w y)
    (hstep : IsAcAdmmStepCond K μ_d β₀ β η τ y)
    {xRef : E} (hxRef : xRef ∈ X) {wRef : G} (hwRef : wRef ∈ W) (yRef : F) :
    η 2 * (fF (x 1) + gG (w 1) + ⟪K (x 1) - B (w 1) + b, yRef⟫_ℝ - (μ_d / 2) * ‖yRef‖ ^ 2 -
        (fF xRef + gG wRef + ⟪K xRef - B wRef + b, y 1⟫_ℝ - (μ_d / 2) * ‖y 1‖ ^ 2)) +
      (1 / (2 * β₀)) * ‖xBar 2 - xRef‖ ^ 2 + (η 2 * μ_d / 2) * ‖y 1 - yRef‖ ^ 2 +
      (η 2 / (2 * η 1)) * (‖x 1 - xBar 1‖ ^ 2 + ‖x 2 - x 1‖ ^ 2) ≤
      (1 / (2 * β₀)) * ‖x 0 - xRef‖ ^ 2 + acAdmmDelta K η τ x xBar y 2 := by
  obtain ⟨hμ, hβ0, _, hτ1, hβ1, hβt, hη, hτ, hη2_le, _, _⟩ := hstep
  have hs1 := htraj.2.2.2.2.2 1 (by omega)
  have hs2 := htraj.2.2.2.2.2 2 (by omega)
  have hvi1 := primal_prox_three_point hfF (hη 1 le_rfl).le hs1.1 hs1.2.1 (htraj.x_mem 2)
  have hvi2 := primal_prox_three_point hfF (hη 2 (by omega)).le hs2.1 hs2.2.1 hxRef
  simp only [Nat.sub_self, show (2 : ℕ) - 1 = 1 from rfl] at hvi1 hvi2
  have hbar1 : xBar 1 = xBar 0 := by rw [hs1.2.2.1, hβ1, sub_zero, one_smul, zero_smul, add_zero]
  have hbar2 : xBar 2 = (1 - β₀) • xBar 1 + β₀ • x 2 := by rw [hs2.2.2.1, hβt 2 le_rfl]
  have hp := primal_prox_center_step_two (d := fun j ↦ (ContinuousLinearMap.adjoint K) (y j))
    hβ0 (hη 1 le_rfl) (hη 2 (by omega)).le hη2_le hbar1 hbar2 hvi1 hvi2
  have hw1 := acAdmm_w_optimality_inner hgG htraj 1 hwRef
  have hd1 := acAdmm_dual_three_point_eq hμ hτ htraj le_rfl yRef
  rw [hτ1] at hd1
  have hη2_nn : 0 ≤ η 2 := (hη 2 (by omega)).le
  have hK1 : ⟪(ContinuousLinearMap.adjoint K) (y 1), x 1 - xRef⟫_ℝ = ⟪K (x 1 - xRef), y 1⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
  have hB1 : ⟪y 1, B (wRef - w 1)⟫_ℝ = -⟪B (w 1 - wRef), y 1⟫_ℝ := by
    have hsub : wRef - w 1 = -(w 1 - wRef) := by abel
    rw [hsub, map_neg, inner_neg_right, real_inner_comm]
  have hlin_id : ⟪K (x 1) - B (w 1) + b, yRef⟫_ℝ - ⟪K xRef - B wRef + b, y 1⟫_ℝ =
      ⟪K (x 1 - xRef), y 1⟫_ℝ - ⟪B (w 1 - wRef), y 1⟫_ℝ +
        ⟪B (w 1) - K (x 1) - b, y 1 - yRef⟫_ℝ := by
    simp only [map_sub, inner_add_left, inner_sub_left, inner_sub_right]
    ring
  have hw1_mul : 0 ≤ η 2 * (gG wRef - gG (w 1)) + η 2 * ⟪B (w 1 - wRef), y 1⟫_ℝ := by
    have hmul := mul_nonneg hη2_nn hw1
    rw [hB1] at hmul
    linarith
  have hd1_mul : η 2 * ⟪B (w 1) - K (x 1) - b, y 1 - yRef⟫_ℝ + (η 2 * μ_d / 2) * ‖y 1‖ ^ 2 -
      (η 2 * μ_d / 2) * ‖yRef‖ ^ 2 + (η 2 * μ_d / 2) * ‖y 1 - yRef‖ ^ 2 = 0 := by
    have hmul := congrArg (η 2 * ·) hd1
    linarith
  have hxbar_eq : xBar 1 = x 0 := by rw [hbar1, htraj.2.1]
  have hdelta2 : acAdmmDelta K η τ x xBar y 2 =
      η 2 * ⟪(ContinuousLinearMap.adjoint K) (y 1 - y 0), x 1 - x 2⟫_ℝ -
        (1 / 2) * ‖x 2 - xBar 1‖ ^ 2 := by
    rw [acAdmmDelta_def]
    simp only [show (2 : ℕ) - 1 = 1 from rfl, show (2 : ℕ) - 2 = 0 from rfl, hτ1, mul_zero,
      zero_div, zero_mul, sub_zero]
  have hAdjointSub :
      (ContinuousLinearMap.adjoint K) (y 1) - (ContinuousLinearMap.adjoint K) (y 0) =
      (ContinuousLinearMap.adjoint K) (y 1 - y 0) := (map_sub _ _ _).symm
  rw [hK1] at hp
  rw [hAdjointSub] at hp
  rw [hxbar_eq] at hp
  have hmul_f : η 2 * (fF (x 1) + gG (w 1) + ⟪K (x 1) - B (w 1) + b, yRef⟫_ℝ -
        (μ_d / 2) * ‖yRef‖ ^ 2 -
        (fF xRef + gG wRef + ⟪K xRef - B wRef + b, y 1⟫_ℝ - (μ_d / 2) * ‖y 1‖ ^ 2)) =
      η 2 * (fF (x 1) - fF xRef) - η 2 * (gG wRef - gG (w 1)) +
        η 2 * ⟪K (x 1 - xRef), y 1⟫_ℝ - η 2 * ⟪B (w 1 - wRef), y 1⟫_ℝ +
        η 2 * ⟪B (w 1) - K (x 1) - b, y 1 - yRef⟫_ℝ +
        (η 2 * μ_d / 2) * ‖y 1‖ ^ 2 - (η 2 * μ_d / 2) * ‖yRef‖ ^ 2 := by
    have hsep : fF (x 1) + gG (w 1) + ⟪K (x 1) - B (w 1) + b, yRef⟫_ℝ -
          (μ_d / 2) * ‖yRef‖ ^ 2 -
          (fF xRef + gG wRef + ⟪K xRef - B wRef + b, y 1⟫_ℝ - (μ_d / 2) * ‖y 1‖ ^ 2) =
        (fF (x 1) - fF xRef) - (gG wRef - gG (w 1)) +
          (⟪K (x 1) - B (w 1) + b, yRef⟫_ℝ - ⟪K xRef - B wRef + b, y 1⟫_ℝ) +
          (μ_d / 2) * ‖y 1‖ ^ 2 - (μ_d / 2) * ‖yRef‖ ^ 2 := by ring
    rw [hsep, hlin_id]; ring
  have hx0_term : ‖x 1 - xBar 1‖ ^ 2 = ‖x 1 - x 0‖ ^ 2 := by rw [hxbar_eq]
  have hcomb : η 2 * (fF (x 1) - fF xRef) - η 2 * (gG wRef - gG (w 1)) +
        η 2 * ⟪K (x 1 - xRef), y 1⟫_ℝ - η 2 * ⟪B (w 1 - wRef), y 1⟫_ℝ +
        η 2 * ⟪B (w 1) - K (x 1) - b, y 1 - yRef⟫_ℝ +
        (η 2 * μ_d / 2) * ‖y 1‖ ^ 2 - (η 2 * μ_d / 2) * ‖yRef‖ ^ 2 +
        (1 / (2 * β₀)) * ‖xBar 2 - xRef‖ ^ 2 + (η 2 * μ_d / 2) * ‖y 1 - yRef‖ ^ 2 +
        (η 2 / (2 * η 1)) * (‖x 1 - x 0‖ ^ 2 + ‖x 2 - x 1‖ ^ 2) ≤
      (1 / (2 * β₀)) * ‖x 0 - xRef‖ ^ 2 +
        (η 2 * ⟪(ContinuousLinearMap.adjoint K) (y 1 - y 0), x 1 - x 2⟫_ℝ -
          (1 / 2) * ‖x 2 - x 0‖ ^ 2) := by
    linarith [hp, hw1_mul, hd1_mul]
  rw [hmul_f, hdelta2, hx0_term, hxbar_eq]
  exact hcomb

private lemma acAdmm_step_ge_three_ineq [CompleteSpace E] [CompleteSpace F]
    {X : Set E} {W : Set G} {fF : E → ℝ} {gG : G → ℝ}
    (hfF : ConvexOn ℝ X fF) (hgG : ConvexOn ℝ W gG)
    {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {μ_d β₀ : ℝ} {β η τ : ℕ → ℝ} {x xBar : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    (htraj : IsAcAdmmTraj X W fF gG K B b μ_d β η τ x xBar w y)
    (hstep : IsAcAdmmStepCond K μ_d β₀ β η τ y)
    {t : ℕ} (ht : 3 ≤ t) {xRef : E} (hxRef : xRef ∈ X) {wRef : G} (hwRef : wRef ∈ W) (yRef : F) :
    η t * (fF (x (t - 1)) + gG (w (t - 1)) + ⟪K (x (t - 1)) - B (w (t - 1)) + b, yRef⟫_ℝ -
        (μ_d / 2) * ‖yRef‖ ^ 2 -
        (fF xRef + gG wRef + ⟪K xRef - B wRef + b, y (t - 1)⟫_ℝ - (μ_d / 2) * ‖y (t - 1)‖ ^ 2)) +
      (1 / (2 * β₀)) * ‖xBar t - xRef‖ ^ 2 +
      (η t * (μ_d + τ (t - 1)) / 2) * ‖y (t - 1) - yRef‖ ^ 2 -
      (η t * τ (t - 1) / 2) * ‖y (t - 2) - yRef‖ ^ 2 ≤
      (1 / (2 * β₀)) * ‖xBar (t - 1) - xRef‖ ^ 2 + acAdmmDelta K η τ x xBar y t := by
  obtain ⟨hμ, hβ0, hβ1, _, _, hβt, hη, hτ, _, _, ht_cond⟩ := hstep
  obtain ⟨hη_le, _, _⟩ := ht_cond t ht
  have hs_prev := htraj.2.2.2.2.2 (t - 1) (by omega)
  have hs_curr := htraj.2.2.2.2.2 t (by omega)
  have hvi_prev := primal_prox_three_point hfF (hη (t - 1) (by omega)).le
    hs_prev.1 hs_prev.2.1 (htraj.x_mem t)
  have hvi_curr := primal_prox_three_point hfF (hη t (by omega)).le
    hs_curr.1 hs_curr.2.1 hxRef
  have hbar_prev : xBar (t - 1) = (1 - β₀) • xBar (t - 2) + β₀ • x (t - 1) := by
    have h1 := hs_prev.2.2.1
    rw [show (t - 1) - 1 = t - 2 by omega, hβt (t - 1) (by omega)] at h1
    exact h1
  have hbar_curr : xBar t = (1 - β₀) • xBar (t - 1) + β₀ • x t := by
    rw [hs_curr.2.2.1, hβt t (by omega)]
  have hvi_prev' : η (t - 1) * (fF (x (t - 1)) - fF (x t)) ≤
      ⟪η (t - 1) • (ContinuousLinearMap.adjoint K) (y (t - 2)) + x (t - 1) - xBar (t - 2),
        x t - x (t - 1)⟫_ℝ := by
    rwa [show (t - 1) - 1 = t - 2 by omega] at hvi_prev
  have hp := primal_prox_center_step_ge_three (d := fun j ↦ (ContinuousLinearMap.adjoint K) (y j))
    hβ0 hβ1 (hη (t - 1) (by omega)) (hη t (by omega)).le hη_le hbar_prev hbar_curr
    hvi_prev' hvi_curr
  have hw_prev := acAdmm_w_optimality_inner hgG htraj (t - 1) hwRef
  have hd_prev := acAdmm_dual_three_point_eq hμ hτ htraj (by omega : 1 ≤ t - 1) yRef
  rw [show (t - 1) - 1 = t - 2 by omega] at hd_prev
  have hηt_nn : 0 ≤ η t := (hη t (by omega)).le
  have hKt : ⟪(ContinuousLinearMap.adjoint K) (y (t - 1)), x (t - 1) - xRef⟫_ℝ =
      ⟪K (x (t - 1) - xRef), y (t - 1)⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
  have hBt : ⟪y (t - 1), B (wRef - w (t - 1))⟫_ℝ = -⟪B (w (t - 1) - wRef), y (t - 1)⟫_ℝ := by
    have hsub : wRef - w (t - 1) = -(w (t - 1) - wRef) := by abel
    rw [hsub, map_neg, inner_neg_right, real_inner_comm]
  have hlin_id : ⟪K (x (t - 1)) - B (w (t - 1)) + b, yRef⟫_ℝ -
        ⟪K xRef - B wRef + b, y (t - 1)⟫_ℝ =
      ⟪K (x (t - 1) - xRef), y (t - 1)⟫_ℝ - ⟪B (w (t - 1) - wRef), y (t - 1)⟫_ℝ +
        ⟪B (w (t - 1)) - K (x (t - 1)) - b, y (t - 1) - yRef⟫_ℝ := by
    simp only [map_sub, inner_add_left, inner_sub_left, inner_sub_right]
    ring
  have hw_mul : 0 ≤ η t * (gG wRef - gG (w (t - 1))) +
      η t * ⟪B (w (t - 1) - wRef), y (t - 1)⟫_ℝ := by
    have hmul := mul_nonneg hηt_nn hw_prev
    rw [hBt] at hmul
    linarith
  have hd_mul : η t * ⟪B (w (t - 1)) - K (x (t - 1)) - b, y (t - 1) - yRef⟫_ℝ +
      (η t * μ_d / 2) * ‖y (t - 1)‖ ^ 2 - (η t * μ_d / 2) * ‖yRef‖ ^ 2 +
      (η t * (μ_d + τ (t - 1)) / 2) * ‖y (t - 1) - yRef‖ ^ 2 =
      (η t * τ (t - 1) / 2) * ‖y (t - 2) - yRef‖ ^ 2 -
        (η t * τ (t - 1) / 2) * ‖y (t - 2) - y (t - 1)‖ ^ 2 := by
    have hmul := congrArg (η t * ·) hd_prev
    linarith
  have hAdjointSub : (ContinuousLinearMap.adjoint K) (y (t - 1)) -
      (ContinuousLinearMap.adjoint K) (y (t - 2)) =
      (ContinuousLinearMap.adjoint K) (y (t - 1) - y (t - 2)) := (map_sub _ _ _).symm
  rw [hKt, hAdjointSub] at hp
  have hmul_f : η t * (fF (x (t - 1)) + gG (w (t - 1)) +
        ⟪K (x (t - 1)) - B (w (t - 1)) + b, yRef⟫_ℝ - (μ_d / 2) * ‖yRef‖ ^ 2 -
        (fF xRef + gG wRef + ⟪K xRef - B wRef + b, y (t - 1)⟫_ℝ - (μ_d / 2) * ‖y (t - 1)‖ ^ 2)) =
      η t * (fF (x (t - 1)) - fF xRef) - η t * (gG wRef - gG (w (t - 1))) +
        η t * ⟪K (x (t - 1) - xRef), y (t - 1)⟫_ℝ - η t * ⟪B (w (t - 1) - wRef), y (t - 1)⟫_ℝ +
        η t * ⟪B (w (t - 1)) - K (x (t - 1)) - b, y (t - 1) - yRef⟫_ℝ +
        (η t * μ_d / 2) * ‖y (t - 1)‖ ^ 2 - (η t * μ_d / 2) * ‖yRef‖ ^ 2 := by
    have hsep : fF (x (t - 1)) + gG (w (t - 1)) + ⟪K (x (t - 1)) - B (w (t - 1)) + b, yRef⟫_ℝ -
          (μ_d / 2) * ‖yRef‖ ^ 2 -
          (fF xRef + gG wRef + ⟪K xRef - B wRef + b, y (t - 1)⟫_ℝ - (μ_d / 2) * ‖y (t - 1)‖ ^ 2) =
        (fF (x (t - 1)) - fF xRef) - (gG wRef - gG (w (t - 1))) +
          (⟪K (x (t - 1)) - B (w (t - 1)) + b, yRef⟫_ℝ - ⟪K xRef - B wRef + b, y (t - 1)⟫_ℝ) +
          (μ_d / 2) * ‖y (t - 1)‖ ^ 2 - (μ_d / 2) * ‖yRef‖ ^ 2 := by ring
    rw [hsep, hlin_id]; ring
  rw [hmul_f, acAdmmDelta_def]
  linarith [hp, hw_mul, hd_mul]

private lemma acAdmm_delta_two_le [CompleteSpace E] [CompleteSpace F]
    {X : Set E} {W : Set G} {fF : E → ℝ} {gG : G → ℝ}
    (hgG : ConvexOn ℝ W gG) {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {μ_d β₀ : ℝ} {β η τ : ℕ → ℝ} {x xBar : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    (htraj : IsAcAdmmTraj X W fF gG K B b μ_d β η τ x xBar w y)
    (hstep : IsAcAdmmStepCond K μ_d β₀ β η τ y) :
    acAdmmDelta K η τ x xBar y 2 ≤
      ((5 * η 2 * (localOpNormEst K (y 0) (y 1)) ^ 2) / (4 * μ_d)) * ‖x 1 - x 0‖ ^ 2 -
        (1 / 4) * ‖x 2 - xBar 1‖ ^ 2 := by
  obtain ⟨hμ, _, _, hτ1, hβ1, _, hη, hτ, _, hL2, _⟩ := hstep
  have hη2_nn : 0 ≤ η 2 := (hη 2 (by omega)).le
  have hdy : ‖y 1 - y 0‖ ≤ (localOpNormEst K (y 0) (y 1) / μ_d) * ‖x 1 - x 0‖ :=
    acAdmm_norm_dual_step_one_le hgG hμ hτ hτ1 htraj
  have hs1 := htraj.2.2.2.2.2 1 le_rfl
  have hxbar1 : xBar 1 = x 0 := by
    rw [hs1.2.2.1, hβ1, sub_zero, one_smul, zero_smul, add_zero, htraj.2.1]
  have hdelta2 : acAdmmDelta K η τ x xBar y 2 =
      η 2 * ⟪(ContinuousLinearMap.adjoint K) (y 1 - y 0), x 1 - x 2⟫_ℝ -
        (1 / 2) * ‖x 2 - x 0‖ ^ 2 := by
    rw [acAdmmDelta_def, hxbar1]
    simp only [show (2 : ℕ) - 1 = 1 from rfl, show (2 : ℕ) - 2 = 0 from rfl, hτ1, mul_zero,
      zero_div, zero_mul, sub_zero]
  set L1 := localOpNormEst K (y 0) (y 1)
  have hL1_nn : 0 ≤ L1 := localOpNormEst_nonneg K (y 0) (y 1)
  have hcs : ⟪(ContinuousLinearMap.adjoint K) (y 1 - y 0), x 1 - x 2⟫_ℝ ≤
      L1 * ‖y 1 - y 0‖ * ‖x 1 - x 2‖ := by
    calc ⟪(ContinuousLinearMap.adjoint K) (y 1 - y 0), x 1 - x 2⟫_ℝ
        ≤ ‖(ContinuousLinearMap.adjoint K) (y 1 - y 0)‖ * ‖x 1 - x 2‖ :=
          real_inner_le_norm _ _
      _ = L1 * ‖y 1 - y 0‖ * ‖x 1 - x 2‖ := by rw [norm_adjoint_sub_eq_localOpNormEst_mul]
  have htri : ‖x 1 - x 2‖ ≤ ‖x 1 - x 0‖ + ‖x 2 - x 0‖ := by
    have hsplit : x 1 - x 2 = (x 1 - x 0) - (x 2 - x 0) := by abel
    rw [hsplit]
    exact norm_sub_le (x 1 - x 0) (x 2 - x 0)
  have hprod1 : η 2 * ⟪(ContinuousLinearMap.adjoint K) (y 1 - y 0), x 1 - x 2⟫_ℝ ≤
      (η 2 * L1 ^ 2 / μ_d) * ‖x 1 - x 0‖ * (‖x 1 - x 0‖ + ‖x 2 - x 0‖) := by
    have h1 : L1 * ‖y 1 - y 0‖ ≤ (L1 ^ 2 / μ_d) * ‖x 1 - x 0‖ := by
      calc L1 * ‖y 1 - y 0‖ ≤ L1 * ((L1 / μ_d) * ‖x 1 - x 0‖) :=
            mul_le_mul_of_nonneg_left hdy hL1_nn
        _ = (L1 ^ 2 / μ_d) * ‖x 1 - x 0‖ := by ring
    have h2 : L1 * ‖y 1 - y 0‖ * ‖x 1 - x 2‖ ≤
        (L1 ^ 2 / μ_d) * ‖x 1 - x 0‖ * (‖x 1 - x 0‖ + ‖x 2 - x 0‖) :=
      mul_le_mul h1 htri (norm_nonneg _) (by positivity)
    calc η 2 * ⟪(ContinuousLinearMap.adjoint K) (y 1 - y 0), x 1 - x 2⟫_ℝ
        ≤ η 2 * (L1 * ‖y 1 - y 0‖ * ‖x 1 - x 2‖) := mul_le_mul_of_nonneg_left hcs hη2_nn
      _ ≤ η 2 * ((L1 ^ 2 / μ_d) * ‖x 1 - x 0‖ * (‖x 1 - x 0‖ + ‖x 2 - x 0‖)) :=
          mul_le_mul_of_nonneg_left h2 hη2_nn
      _ = (η 2 * L1 ^ 2 / μ_d) * ‖x 1 - x 0‖ * (‖x 1 - x 0‖ + ‖x 2 - x 0‖) := by ring
  have hyoung : ‖x 1 - x 0‖ * ‖x 2 - x 0‖ ≤ (1 / 4) * ‖x 1 - x 0‖ ^ 2 + ‖x 2 - x 0‖ ^ 2 := by
    have hsq : 0 ≤ ((1 / 2) * ‖x 1 - x 0‖ - ‖x 2 - x 0‖) ^ 2 := sq_nonneg _
    linarith
  have hc_nn : 0 ≤ η 2 * L1 ^ 2 / μ_d := by positivity
  have hprod2 : (η 2 * L1 ^ 2 / μ_d) * ‖x 1 - x 0‖ * (‖x 1 - x 0‖ + ‖x 2 - x 0‖) ≤
      (5 * η 2 * L1 ^ 2 / (4 * μ_d)) * ‖x 1 - x 0‖ ^ 2 +
        (η 2 * L1 ^ 2 / μ_d) * ‖x 2 - x 0‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hyoung hc_nn
    have hl : (η 2 * L1 ^ 2 / μ_d) * ‖x 1 - x 0‖ * (‖x 1 - x 0‖ + ‖x 2 - x 0‖) =
        (η 2 * L1 ^ 2 / μ_d) * ‖x 1 - x 0‖ ^ 2 +
          (η 2 * L1 ^ 2 / μ_d) * (‖x 1 - x 0‖ * ‖x 2 - x 0‖) := by ring
    have hr : (5 * η 2 * L1 ^ 2 / (4 * μ_d)) * ‖x 1 - x 0‖ ^ 2 +
          (η 2 * L1 ^ 2 / μ_d) * ‖x 2 - x 0‖ ^ 2 =
        (η 2 * L1 ^ 2 / μ_d) * ‖x 1 - x 0‖ ^ 2 +
          (η 2 * L1 ^ 2 / μ_d) * ((1 / 4) * ‖x 1 - x 0‖ ^ 2 + ‖x 2 - x 0‖ ^ 2) := by ring
    linarith
  have hcoef : η 2 * L1 ^ 2 / μ_d ≤ 1 / 4 := by
    rw [div_le_iff₀ hμ]; linarith
  have htail : (η 2 * L1 ^ 2 / μ_d - 1 / 2) * ‖x 2 - x 0‖ ^ 2 ≤ -(1 / 4) * ‖x 2 - x 0‖ ^ 2 := by
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  rw [hdelta2, hxbar1]
  linarith

private lemma acAdmm_delta_ge_three_le [CompleteSpace E] [CompleteSpace F]
    {X : Set E} {W : Set G} {fF : E → ℝ} {gG : G → ℝ}
    {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {μ_d β₀ : ℝ} {β η τ : ℕ → ℝ} {x xBar : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    (htraj : IsAcAdmmTraj X W fF gG K B b μ_d β η τ x xBar w y)
    (hstep : IsAcAdmmStepCond K μ_d β₀ β η τ y) {t : ℕ} (ht : 3 ≤ t) :
    acAdmmDelta K η τ x xBar y t ≤
      (1 / 4) * ‖x (t - 1) - xBar (t - 2)‖ ^ 2 - (1 / 4) * ‖x t - xBar (t - 1)‖ ^ 2 := by
  obtain ⟨_, hβ0, hβ1, _, _, hβt, hη, hτ, _, _, ht_cond⟩ := hstep
  obtain ⟨_, _, hL_cond⟩ := ht_cond t ht
  set L := localOpNormEst K (y (t - 2)) (y (t - 1))
  have hηt_nn : 0 ≤ η t := (hη t (by omega)).le
  have hτ_nn : 0 ≤ τ (t - 1) := hτ (t - 1) (by omega)
  have hL_nn : 0 ≤ L := localOpNormEst_nonneg K (y (t - 2)) (y (t - 1))
  have hinner : η t * ⟪ContinuousLinearMap.adjoint K (y (t - 1) - y (t - 2)), x (t - 1) - x t⟫_ℝ -
      (η t * τ (t - 1) / 2) * ‖y (t - 2) - y (t - 1)‖ ^ 2 ≤
      (1 / 8) * ‖x (t - 1) - x t‖ ^ 2 := by
    rcases eq_or_lt_of_le hL_nn with hL0 | hL_pos
    · have hadj : (ContinuousLinearMap.adjoint K) (y (t - 1) - y (t - 2)) = 0 := by
        rw [← norm_eq_zero, norm_adjoint_sub_eq_localOpNormEst_mul]
        change L * ‖y (t - 1) - y (t - 2)‖ = 0
        rw [← hL0, zero_mul]
      rw [hadj, inner_zero_left, mul_zero, zero_sub]
      have h1 : 0 ≤ (η t * τ (t - 1) / 2) * ‖y (t - 2) - y (t - 1)‖ ^ 2 := by positivity
      have h2 : 0 ≤ (1 / 8 : ℝ) * ‖x (t - 1) - x t‖ ^ 2 := by positivity
      linarith
    · have hτ_pos : 0 < τ (t - 1) := by
        have hη_pos : 0 < η t := hη t (by omega)
        have hpos : 0 < 4 * L ^ 2 * η t := by positivity
        linarith
      have hcs : ⟪(ContinuousLinearMap.adjoint K) (y (t - 1) - y (t - 2)), x (t - 1) - x t⟫_ℝ ≤
          L * ‖y (t - 1) - y (t - 2)‖ * ‖x (t - 1) - x t‖ := by
        calc ⟪(ContinuousLinearMap.adjoint K) (y (t - 1) - y (t - 2)), x (t - 1) - x t⟫_ℝ
            ≤ ‖(ContinuousLinearMap.adjoint K) (y (t - 1) - y (t - 2))‖ * ‖x (t - 1) - x t‖ :=
              real_inner_le_norm _ _
          _ = L * ‖y (t - 1) - y (t - 2)‖ * ‖x (t - 1) - x t‖ := by
              rw [norm_adjoint_sub_eq_localOpNormEst_mul]
      have hrev : ‖y (t - 2) - y (t - 1)‖ = ‖y (t - 1) - y (t - 2)‖ := norm_sub_rev _ _
      have hyoung : L * ‖y (t - 1) - y (t - 2)‖ * ‖x (t - 1) - x t‖ -
          (τ (t - 1) / 2) * ‖y (t - 1) - y (t - 2)‖ ^ 2 ≤
          (L ^ 2 / (2 * τ (t - 1))) * ‖x (t - 1) - x t‖ ^ 2 := by
        have hsq : 0 ≤ (1 / (2 * τ (t - 1))) *
            (τ (t - 1) * ‖y (t - 1) - y (t - 2)‖ - L * ‖x (t - 1) - x t‖) ^ 2 := by positivity
        have hid : (L ^ 2 / (2 * τ (t - 1))) * ‖x (t - 1) - x t‖ ^ 2 -
            (L * ‖y (t - 1) - y (t - 2)‖ * ‖x (t - 1) - x t‖ -
              (τ (t - 1) / 2) * ‖y (t - 1) - y (t - 2)‖ ^ 2) =
            (1 / (2 * τ (t - 1))) *
              (τ (t - 1) * ‖y (t - 1) - y (t - 2)‖ - L * ‖x (t - 1) - x t‖) ^ 2 := by
          field_simp [hτ_pos.ne']; ring
        linarith
      have hbound : η t * L ^ 2 / (2 * τ (t - 1)) ≤ 1 / 8 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have hscaled := mul_le_mul_of_nonneg_left hyoung hηt_nn
      have hrew1 : η t * (L * ‖y (t - 1) - y (t - 2)‖ * ‖x (t - 1) - x t‖ -
          (τ (t - 1) / 2) * ‖y (t - 1) - y (t - 2)‖ ^ 2) =
          η t * (L * ‖y (t - 1) - y (t - 2)‖ * ‖x (t - 1) - x t‖) -
            (η t * τ (t - 1) / 2) * ‖y (t - 1) - y (t - 2)‖ ^ 2 := by ring
      have hrew2 : η t * ((L ^ 2 / (2 * τ (t - 1))) * ‖x (t - 1) - x t‖ ^ 2) =
          (η t * L ^ 2 / (2 * τ (t - 1))) * ‖x (t - 1) - x t‖ ^ 2 := by ring
      have hcs_mul := mul_le_mul_of_nonneg_left hcs hηt_nn
      have h1 : η t * ⟪ContinuousLinearMap.adjoint K (y (t - 1) - y (t - 2)), x (t - 1) - x t⟫_ℝ -
          (η t * τ (t - 1) / 2) * ‖y (t - 2) - y (t - 1)‖ ^ 2 ≤
          (η t * L ^ 2 / (2 * τ (t - 1))) * ‖x (t - 1) - x t‖ ^ 2 := by rw [hrev]; linarith
      exact h1.trans (mul_le_mul_of_nonneg_right hbound (sq_nonneg _))
  have hs_prev := htraj.2.2.2.2.2 (t - 1) (by omega)
  have hsplit : x (t - 1) - x t =
      (1 - β₀) • (x (t - 1) - xBar (t - 2)) + (xBar (t - 1) - x t) := by
    have hbar := hs_prev.2.2.1
    rw [show (t - 1) - 1 = t - 2 by omega, hβt (t - 1) (by omega)] at hbar
    rw [hbar]; module
  have hnorm_sq := norm_sub_sq_le_two_mul_one_sub_sq_add hsplit
  have h1β_le : (1 - β₀) ^ 2 ≤ 1 := by nlinarith
  rw [norm_sub_rev (xBar (t - 1)) (x t)] at hnorm_sq
  have hnorm_le : (1 / 8) * ‖x (t - 1) - x t‖ ^ 2 ≤
      (1 / 4) * ‖x (t - 1) - xBar (t - 2)‖ ^ 2 + (1 / 4) * ‖x t - xBar (t - 1)‖ ^ 2 := by
    have hsq1 : (1 - β₀) ^ 2 * ‖x (t - 1) - xBar (t - 2)‖ ^ 2 ≤
        ‖x (t - 1) - xBar (t - 2)‖ ^ 2 := by
      simpa using mul_le_mul_of_nonneg_right h1β_le (sq_nonneg ‖x (t - 1) - xBar (t - 2)‖)
    linarith
  rw [acAdmmDelta_def]; linarith

private lemma acAdmm_sum_delta_le [CompleteSpace E] [CompleteSpace F]
    {X : Set E} {W : Set G} {fF : E → ℝ} {gG : G → ℝ}
    (hgG : ConvexOn ℝ W gG) {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {μ_d β₀ : ℝ} {β η τ : ℕ → ℝ} {x xBar : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    (htraj : IsAcAdmmTraj X W fF gG K B b μ_d β η τ x xBar w y)
    (hstep : IsAcAdmmStepCond K μ_d β₀ β η τ y) {k : ℕ} (hk : 1 ≤ k) :
    ∑ t ∈ Finset.Icc 2 (k + 1), acAdmmDelta K η τ x xBar y t ≤
      ((5 * η 2 * (localOpNormEst K (y 0) (y 1)) ^ 2) / (4 * μ_d)) * ‖x 1 - x 0‖ ^ 2 -
        (1 / 4) * ‖x (k + 1) - xBar k‖ ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    simp only [Nat.zero_add, Nat.reduceAdd, Finset.Icc_self, Finset.sum_singleton]
    exact acAdmm_delta_two_le hgG htraj hstep
  | succ r ihr =>
    have hsum := Finset.sum_Icc_succ_top (f := fun t ↦ acAdmmDelta K η τ x xBar y t)
      (by omega : 2 ≤ r + 1 + 1 + 1)
    have hih := ihr (by omega)
    have h3 := acAdmm_delta_ge_three_le htraj hstep (by omega : 3 ≤ r + 1 + 1 + 1)
    rw [show r + 1 + 1 + 1 - 1 = r + 1 + 1 by omega,
      show r + 1 + 1 + 1 - 2 = r + 1 by omega] at h3
    rw [hsum]
    linarith

private lemma acAdmm_ergodic_sum_step [CompleteSpace E] [CompleteSpace F]
    {X : Set E} {W : Set G} {fF : E → ℝ} {gG : G → ℝ}
    (hfF : ConvexOn ℝ X fF) (hgG : ConvexOn ℝ W gG)
    {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {μ_d β₀ : ℝ} {β η τ : ℕ → ℝ} {x xBar : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    (htraj : IsAcAdmmTraj X W fF gG K B b μ_d β η τ x xBar w y)
    (hstep : IsAcAdmmStepCond K μ_d β₀ β η τ y)
    {k : ℕ} (hk : 1 ≤ k) {xRef : E} (hxRef : xRef ∈ X) {wRef : G} (hwRef : wRef ∈ W)
    (yRef : F) :
    ∑ t ∈ Finset.Icc 1 k,
        (η (t + 1) * (fF (x t) + gG (w t) + ⟪K (x t) - B (w t) + b, yRef⟫_ℝ -
          (μ_d / 2) * ‖yRef‖ ^ 2 -
          (fF xRef + gG wRef + ⟪K xRef - B wRef + b, y t⟫_ℝ - (μ_d / 2) * ‖y t‖ ^ 2))) +
      (1 / (2 * β₀)) * ‖xBar (k + 1) - xRef‖ ^ 2 +
      (η (k + 1) * (μ_d + τ k) / 2) * ‖y k - yRef‖ ^ 2 +
      (η 2 / (2 * η 1)) * (‖x 1 - xBar 1‖ ^ 2 + ‖x 2 - x 1‖ ^ 2) +
      ∑ t ∈ Finset.Icc 1 (k - 1),
        ((η (t + 1) * (μ_d + τ t) - η (t + 2) * τ (t + 1)) / 2) * ‖y t - yRef‖ ^ 2 ≤
      (1 / (2 * β₀)) * ‖x 0 - xRef‖ ^ 2 +
        ∑ t ∈ Finset.Icc 2 (k + 1), acAdmmDelta K η τ x xBar y t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hrec : ∀ n : ℕ,
      ∑ t ∈ Finset.Icc 2 (n + 2),
        (η t * (fF (x (t - 1)) + gG (w (t - 1)) + ⟪K (x (t - 1)) - B (w (t - 1)) + b, yRef⟫_ℝ -
            (μ_d / 2) * ‖yRef‖ ^ 2 -
            (fF xRef + gG wRef + ⟪K xRef - B wRef + b, y (t - 1)⟫_ℝ -
              (μ_d / 2) * ‖y (t - 1)‖ ^ 2))) +
      (1 / (2 * β₀)) * ‖xBar (n + 2) - xRef‖ ^ 2 +
      (η (n + 2) * (μ_d + τ (n + 1)) / 2) * ‖y (n + 1) - yRef‖ ^ 2 +
      (η 2 / (2 * η 1)) * (‖x 1 - xBar 1‖ ^ 2 + ‖x 2 - x 1‖ ^ 2) +
      ∑ t ∈ Finset.Icc 1 n,
        ((η (t + 1) * (μ_d + τ t) - η (t + 2) * τ (t + 1)) / 2) * ‖y t - yRef‖ ^ 2 ≤
      (1 / (2 * β₀)) * ‖x 0 - xRef‖ ^ 2 +
        ∑ t ∈ Finset.Icc 2 (n + 2), acAdmmDelta K η τ x xBar y t := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton,
        show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty, add_zero, hstep.2.2.2.1]
      exact acAdmm_step_two_ineq hfF hgG htraj hstep hxRef hwRef yRef
    | succ s _ =>
      have hstep_s := acAdmm_step_ge_three_ineq hfF hgG htraj hstep
        (by omega : 3 ≤ s + 3) hxRef hwRef yRef
      rw [show s + 3 - 1 = s + 2 by omega, show s + 3 - 2 = s + 1 by omega] at hstep_s
      rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ s + 3),
        Finset.sum_Icc_succ_top (by omega : 2 ≤ s + 3),
        Finset.sum_Icc_succ_top (by omega : 1 ≤ s + 1)]
      have hrew_add : s + 1 + 2 = s + 3 := by omega
      rw [hrew_add, show s + 3 - 1 = s + 2 by omega]
      linarith [show (η (s + 2) * (μ_d + τ (s + 1)) / 2) * ‖y (s + 1) - yRef‖ ^ 2 -
          (η (s + 3) * τ (s + 2) / 2) * ‖y (s + 1) - yRef‖ ^ 2 =
          ((η (s + 2) * (μ_d + τ (s + 1)) - η (s + 3) * τ (s + 2)) / 2) *
            ‖y (s + 1) - yRef‖ ^ 2 by ring]
  have hshift : ∀ f : ℕ → ℝ, ∑ t ∈ Finset.Icc 2 (m + 2), f t =
      ∑ t ∈ Finset.Icc 1 (m + 1), f (t + 1) := fun f ↦ by
    have hImg : Finset.Icc 2 (m + 2) = (Finset.Icc 1 (m + 1)).image (· + 1) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_image]
      exact ⟨fun ⟨h2, hk1⟩ ↦ ⟨t - 1, ⟨by omega, by omega⟩, by omega⟩,
        fun ⟨s, ⟨h1, hsk⟩, hs⟩ ↦ by omega⟩
    rw [hImg, Finset.sum_image (fun a _ b _ h ↦ by omega)]
  have hm_rec := hrec m; rw [hshift] at hm_rec
  simpa only [Nat.add_sub_cancel, show m + 2 = m + 1 + 1 by omega] using hm_rec

/-- Ergodic saddle-gap bound along an AC-ADMM trajectory using the shifted step-weight sum
`shiftedStepSum η k` and normalized dual average `dualTildeIterate μ_d η τ y k`. -/
theorem acAdmm_ergodic_gap_bound [CompleteSpace E] [CompleteSpace F]
    {X : Set E} {W : Set G} {fF : E → ℝ} {gG : G → ℝ}
    (hfF : ConvexOn ℝ X fF) (hgG : ConvexOn ℝ W gG)
    {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {μ_d β₀ : ℝ} {β η τ : ℕ → ℝ} {x xBar : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    (htraj : IsAcAdmmTraj X W fF gG K B b μ_d β η τ x xBar w y)
    (hstep : IsAcAdmmStepCond K μ_d β₀ β η τ y)
    {k : ℕ} (hk : 1 ≤ k) {xRef : E} (hxRef : xRef ∈ X) {wRef : G} (hwRef : wRef ∈ W)
    (yRef : F) :
    admmGap fF gG K B b
        (ergodicIterate η x k, ergodicIterate η w k, ergodicIterate η y k)
        (xRef, wRef, yRef) -
      (μ_d / 2) * ‖yRef‖ ^ 2 + (μ_d / 2) * ‖ergodicIterate η y k‖ ^ 2 +
      (μ_d / 2) * ‖dualTildeIterate μ_d η τ y k - yRef‖ ^ 2 ≤
      (shiftedStepSum η k)⁻¹ *
        (‖x 0 - xRef‖ ^ 2 / (2 * β₀) +
          ((5 * η 2 * (localOpNormEst K (y 0) (y 1)) ^ 2) / (4 * μ_d) -
            η 2 / (2 * η 1)) * ‖x 1 - x 0‖ ^ 2 -
          ‖x (k + 1) - xBar k‖ ^ 2 / 4 - ‖xBar (k + 1) - xRef‖ ^ 2 / (2 * β₀)) := by
  have hstep_copy := hstep
  obtain ⟨hμ, hβ0, _, hτ1, hβ1, _, hη, hτ, _, _, ht_cond⟩ := hstep_copy
  have hη_nn : ∀ t ∈ Finset.Icc 1 k, 0 ≤ η (t + 1) := fun t ht ↦
    (hη (t + 1) (by have := (Finset.mem_Icc.1 ht).1; omega)).le
  have hsum_pos : 0 < shiftedStepSum η k :=
    shiftedStepSum_pos hk fun t ht ↦ hη (t + 1) (by have := (Finset.mem_Icc.1 ht).1; omega)
  have hmain' := acAdmm_ergodic_sum_step hfF hgG htraj hstep hk hxRef hwRef yRef
  have hs1 := htraj.2.2.2.2.2 1 le_rfl
  have hxbar1 : xBar 1 = x 0 := by
    rw [hs1.2.2.1, hβ1, sub_zero, one_smul, zero_smul, add_zero, htraj.2.1]
  have hdrop_x1 : (η 2 / (2 * η 1)) * ‖x 1 - x 0‖ ^ 2 ≤
      (η 2 / (2 * η 1)) * (‖x 1 - xBar 1‖ ^ 2 + ‖x 2 - x 1‖ ^ 2) := by
    have hnx : ‖x 1 - x 0‖ ^ 2 ≤ ‖x 1 - xBar 1‖ ^ 2 + ‖x 2 - x 1‖ ^ 2 := by
      rw [hxbar1]; exact le_add_of_nonneg_right (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left hnx
      (div_nonneg (hη 2 (by omega)).le (by linarith [hη 1 le_rfl]))
  have hdelta_sum := acAdmm_sum_delta_le hgG htraj hstep hk
  have hj_f := shiftedStepSum_mul_le_ergodicIterate hfF hη_nn hsum_pos fun t _ ↦ htraj.x_mem t
  have hj_g := shiftedStepSum_mul_le_ergodicIterate hgG hη_nn hsum_pos fun t _ ↦ htraj.w_mem t
  have hj_y : shiftedStepSum η k * ((1 : ℝ) * ‖(0 : F) - ergodicIterate η y k‖ ^ 2) ≤
      ∑ t ∈ Finset.Icc 1 k, η (t + 1) * ‖(0 : F) - y t‖ ^ 2 := by
    simpa using shiftedStepSum_mul_norm_sub_sq_le_ergodicIterate hη_nn hsum_pos (0 : F)
  have hj_y_sq : shiftedStepSum η k * ((μ_d / 2) * ‖ergodicIterate η y k‖ ^ 2) ≤
      ∑ t ∈ Finset.Icc 1 k, η (t + 1) * ((μ_d / 2) * ‖y t‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hj_y (by positivity : 0 ≤ μ_d / 2)
    have hl : (μ_d / 2) *
          (shiftedStepSum η k * ((1 : ℝ) * ‖(0 : F) - ergodicIterate η y k‖ ^ 2)) =
        shiftedStepSum η k * ((μ_d / 2) * ‖ergodicIterate η y k‖ ^ 2) := by
      rw [zero_sub, norm_neg]; ring
    have hr : (μ_d / 2) * ∑ t ∈ Finset.Icc 1 k, η (t + 1) * ‖(0 : F) - y t‖ ^ 2 =
        ∑ t ∈ Finset.Icc 1 k, η (t + 1) * ((μ_d / 2) * ‖y t‖ ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [zero_sub, norm_neg]; ring
    linarith
  have hstep_y : ∀ t ∈ Finset.Icc 1 (k - 1),
      η (t + 2) * τ (t + 1) ≤ η (t + 1) * (μ_d + τ t) := fun t ht ↦ by
    have ht1 : 1 ≤ t := (Finset.mem_Icc.1 ht).1
    have h2 := (ht_cond (t + 2) (by omega)).2.1
    rw [show (t + 2) - 1 = t + 1 by omega, show (t + 2) - 2 = t by omega] at h2; linarith
  have hj_ytilde := shiftedStepSum_mul_dual_reg_le μ_d η τ y hk hμ hsum_pos hτ1
    (hτ k hk) (hη (k + 1) (by omega)).le hstep_y yRef
  have hlin_erg1 : ∑ t ∈ Finset.Icc 1 k, η (t + 1) * ⟪K (x t) - B (w t) + b, yRef⟫_ℝ =
      shiftedStepSum η k *
        ⟪K (ergodicIterate η x k) - B (ergodicIterate η w k) + b, yRef⟫_ℝ := by
    rw [map_ergodicIterate K, map_ergodicIterate B, inner_add_left, inner_sub_left,
      inner_ergodicIterate_left, inner_ergodicIterate_left]
    have hsum_eq : shiftedStepSum η k * ((shiftedStepSum η k)⁻¹ *
          ∑ t ∈ Finset.Icc 1 k, η (t + 1) * ⟪K (x t), yRef⟫_ℝ -
        (shiftedStepSum η k)⁻¹ *
          ∑ t ∈ Finset.Icc 1 k, η (t + 1) * ⟪B (w t), yRef⟫_ℝ + ⟪b, yRef⟫_ℝ) =
        ∑ t ∈ Finset.Icc 1 k, η (t + 1) * ⟪K (x t), yRef⟫_ℝ -
          ∑ t ∈ Finset.Icc 1 k, η (t + 1) * ⟪B (w t), yRef⟫_ℝ +
          shiftedStepSum η k * ⟪b, yRef⟫_ℝ := by field_simp [hsum_pos.ne']
    rw [hsum_eq, shiftedStepSum_def, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [inner_add_left, inner_sub_left]; ring
  have hlin_erg2 : ∑ t ∈ Finset.Icc 1 k, η (t + 1) * ⟪K xRef - B wRef + b, y t⟫_ℝ =
      shiftedStepSum η k * ⟪K xRef - B wRef + b, ergodicIterate η y k⟫_ℝ := by
    have hcomm : ⟪K xRef - B wRef + b, ergodicIterate η y k⟫_ℝ =
        ⟪ergodicIterate η y k, K xRef - B wRef + b⟫_ℝ := real_inner_comm _ _
    rw [hcomm, inner_ergodicIterate_left, ← mul_assoc, mul_inv_cancel₀ hsum_pos.ne', one_mul]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [real_inner_comm]
  have hconst_sum : ∑ t ∈ Finset.Icc 1 k, η (t + 1) *
      (-((μ_d / 2) * ‖yRef‖ ^ 2) - (fF xRef + gG wRef)) =
      shiftedStepSum η k * (-((μ_d / 2) * ‖yRef‖ ^ 2) - (fF xRef + gG wRef)) := by
    rw [shiftedStepSum_def, Finset.sum_mul]
  have hgap_sum : shiftedStepSum η k *
      (admmGap fF gG K B b
          (ergodicIterate η x k, ergodicIterate η w k, ergodicIterate η y k) (xRef, wRef, yRef) -
        (μ_d / 2) * ‖yRef‖ ^ 2 + (μ_d / 2) * ‖ergodicIterate η y k‖ ^ 2) ≤
      ∑ t ∈ Finset.Icc 1 k,
        (η (t + 1) * (fF (x t) + gG (w t) + ⟪K (x t) - B (w t) + b, yRef⟫_ℝ -
          (μ_d / 2) * ‖yRef‖ ^ 2 -
          (fF xRef + gG wRef + ⟪K xRef - B wRef + b, y t⟫_ℝ - (μ_d / 2) * ‖y t‖ ^ 2))) := by
    have hsplit_sum : ∑ t ∈ Finset.Icc 1 k,
        (η (t + 1) * (fF (x t) + gG (w t) + ⟪K (x t) - B (w t) + b, yRef⟫_ℝ -
          (μ_d / 2) * ‖yRef‖ ^ 2 -
          (fF xRef + gG wRef + ⟪K xRef - B wRef + b, y t⟫_ℝ - (μ_d / 2) * ‖y t‖ ^ 2))) =
        (∑ t ∈ Finset.Icc 1 k, η (t + 1) * fF (x t)) +
        (∑ t ∈ Finset.Icc 1 k, η (t + 1) * gG (w t)) +
        (∑ t ∈ Finset.Icc 1 k, η (t + 1) * ⟪K (x t) - B (w t) + b, yRef⟫_ℝ) +
        (∑ t ∈ Finset.Icc 1 k, η (t + 1) * (-((μ_d / 2) * ‖yRef‖ ^ 2) - (fF xRef + gG wRef))) -
        (∑ t ∈ Finset.Icc 1 k, η (t + 1) * ⟪K xRef - B wRef + b, y t⟫_ℝ) +
        (∑ t ∈ Finset.Icc 1 k, η (t + 1) * ((μ_d / 2) * ‖y t‖ ^ 2)) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    rw [admmGap_mk] at *; rw [hsplit_sum, hlin_erg1, hlin_erg2, hconst_sum]
    linarith [hj_f, hj_g, hj_y_sq]
  have hmain_erg : shiftedStepSum η k *
      (admmGap fF gG K B b
          (ergodicIterate η x k, ergodicIterate η w k, ergodicIterate η y k) (xRef, wRef, yRef) -
        (μ_d / 2) * ‖yRef‖ ^ 2 + (μ_d / 2) * ‖ergodicIterate η y k‖ ^ 2 +
        (μ_d / 2) * ‖dualTildeIterate μ_d η τ y k - yRef‖ ^ 2) ≤
      ‖x 0 - xRef‖ ^ 2 / (2 * β₀) +
        ((5 * η 2 * (localOpNormEst K (y 0) (y 1)) ^ 2) / (4 * μ_d) -
          η 2 / (2 * η 1)) * ‖x 1 - x 0‖ ^ 2 -
        ‖x (k + 1) - xBar k‖ ^ 2 / 4 - ‖xBar (k + 1) - xRef‖ ^ 2 / (2 * β₀) := by
    have hmul_split := mul_add (shiftedStepSum η k)
      (admmGap fF gG K B b
          (ergodicIterate η x k, ergodicIterate η w k, ergodicIterate η y k) (xRef, wRef, yRef) -
        (μ_d / 2) * ‖yRef‖ ^ 2 + (μ_d / 2) * ‖ergodicIterate η y k‖ ^ 2)
      ((μ_d / 2) * ‖dualTildeIterate μ_d η τ y k - yRef‖ ^ 2)
    have h1 : (η (k + 1) * (μ_d + τ k) / 2) * ‖y k - yRef‖ ^ 2 =
        ((η (k + 1) * (μ_d + τ k)) / 2) * ‖y k - yRef‖ ^ 2 := by ring
    linarith [hmul_split, hmain', hgap_sum, hj_ytilde, h1, hdrop_x1, hdelta_sum,
      show (1 / (2 * β₀)) * ‖x 0 - xRef‖ ^ 2 +
          ((5 * η 2 * (localOpNormEst K (y 0) (y 1)) ^ 2) / (4 * μ_d)) * ‖x 1 - x 0‖ ^ 2 -
          (1 / 4) * ‖x (k + 1) - xBar k‖ ^ 2 - (η 2 / (2 * η 1)) * ‖x 1 - x 0‖ ^ 2 -
          (1 / (2 * β₀)) * ‖xBar (k + 1) - xRef‖ ^ 2 =
        ‖x 0 - xRef‖ ^ 2 / (2 * β₀) +
          ((5 * η 2 * (localOpNormEst K (y 0) (y 1)) ^ 2) / (4 * μ_d) -
            η 2 / (2 * η 1)) * ‖x 1 - x 0‖ ^ 2 -
          ‖x (k + 1) - xBar k‖ ^ 2 / 4 - ‖xBar (k + 1) - xRef‖ ^ 2 / (2 * β₀) by ring]
  exact (le_inv_mul_iff₀ hsum_pos).2 hmain_erg

/-- Ergodic primal optimality-gap and constraint-violation bounds for AC-ADMM at any saddle point
`(xStar, wStar, yStar)`, together with the residual identity relating the ergodic constraint
residual to `dualTildeIterate μ_d η τ y k`. -/
theorem acAdmm_convergence_bounds [CompleteSpace E] [CompleteSpace F]
    {X : Set E} {W : Set G} {fF : E → ℝ} {gG : G → ℝ}
    (hfF : ConvexOn ℝ X fF) (hgG : ConvexOn ℝ W gG)
    {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {μ_d β₀ : ℝ} {β η τ : ℕ → ℝ} {x xBar : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    (htraj : IsAcAdmmTraj X W fF gG K B b μ_d β η τ x xBar w y)
    (hstep : IsAcAdmmStepCond K μ_d β₀ β η τ y)
    {xStar : E} {wStar : G} {yStar : F}
    (hsaddle : IsAdmmBilinearSaddlePoint X W fF gG K B b xStar wStar yStar)
    {k : ℕ} (hk : 1 ≤ k) :
    K (ergodicIterate η x k) - B (ergodicIterate η w k) + b =
        μ_d • dualTildeIterate μ_d η τ y k ∧
      fF (ergodicIterate η x k) + gG (ergodicIterate η w k) - (fF xStar + gG wStar) ≤
        (shiftedStepSum η k)⁻¹ *
          (‖x 0 - xStar‖ ^ 2 / (2 * β₀) +
            ((5 * η 2 * (localOpNormEst K (y 0) (y 1)) ^ 2) / (4 * μ_d) -
              η 2 / (2 * η 1)) * ‖x 1 - x 0‖ ^ 2) ∧
      ‖K (ergodicIterate η x k) - B (ergodicIterate η w k) + b‖ ≤
        2 * μ_d * ‖yStar‖ +
          2 * Real.sqrt (max ((μ_d / shiftedStepSum η k) *
            (‖x 0 - xStar‖ ^ 2 / (2 * β₀) +
              ((5 * η 2 * (localOpNormEst K (y 0) (y 1)) ^ 2) / (4 * μ_d) -
                η 2 / (2 * η 1)) * ‖x 1 - x 0‖ ^ 2)) 0) := by
  have hstep_copy := hstep
  obtain ⟨hμ, hβ0, _, _, _, _, hη, _, _, _, _⟩ := hstep_copy
  have hsum_pos : 0 < shiftedStepSum η k :=
    shiftedStepSum_pos hk fun t ht ↦ hη (t + 1) (by have := (Finset.mem_Icc.1 ht).1; omega)
  have hη_nn : ∀ t ∈ Finset.Icc 1 k, 0 ≤ η (t + 1) := fun t ht ↦
    (hη (t + 1) (by have := (Finset.mem_Icc.1 ht).1; omega)).le
  have hxhat_mem := ergodicIterate_mem hfF.1 hη_nn hsum_pos fun t _ ↦ htraj.x_mem t
  have hwhat_mem := ergodicIterate_mem hgG.1 hη_nn hsum_pos fun t _ ↦ htraj.w_mem t
  set R : ℝ := (shiftedStepSum η k)⁻¹ *
    (‖x 0 - xStar‖ ^ 2 / (2 * β₀) +
      ((5 * η 2 * (localOpNormEst K (y 0) (y 1)) ^ 2) / (4 * μ_d) -
        η 2 / (2 * η 1)) * ‖x 1 - x 0‖ ^ 2)
  have hreg : ∀ yRef : F,
      (fF (ergodicIterate η x k) + gG (ergodicIterate η w k) - (fF xStar + gG wStar)) +
        ⟪K (ergodicIterate η x k) - B (ergodicIterate η w k) + b, yRef⟫_ℝ -
        (μ_d / 2) * ‖yRef‖ ^ 2 + (μ_d / 2) * ‖ergodicIterate η y k‖ ^ 2 +
        (μ_d / 2) * ‖dualTildeIterate μ_d η τ y k - yRef‖ ^ 2 ≤ R := by
    intro yRef
    have hgap :=
      acAdmm_ergodic_gap_bound hfF hgG htraj hstep hk hsaddle.fst_mem hsaddle.snd_mem yRef
    rw [admmGap_mk, hsaddle.constraint_eq.1, inner_zero_left, add_zero] at hgap
    have htail_nn : 0 ≤ ‖x (k + 1) - xBar k‖ ^ 2 / 4 + ‖xBar (k + 1) - xStar‖ ^ 2 / (2 * β₀) := by
      positivity
    have hle_R : (shiftedStepSum η k)⁻¹ *
        (‖x 0 - xStar‖ ^ 2 / (2 * β₀) +
          ((5 * η 2 * (localOpNormEst K (y 0) (y 1)) ^ 2) / (4 * μ_d) -
            η 2 / (2 * η 1)) * ‖x 1 - x 0‖ ^ 2 -
          ‖x (k + 1) - xBar k‖ ^ 2 / 4 - ‖xBar (k + 1) - xStar‖ ^ 2 / (2 * β₀)) ≤ R := by
      refine mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hsum_pos.le)
    linarith
  have hsad_lb : 0 ≤ (fF (ergodicIterate η x k) + gG (ergodicIterate η w k) -
      (fF xStar + gG wStar)) +
      ⟪K (ergodicIterate η x k) - B (ergodicIterate η w k) + b, yStar⟫_ℝ := by
    linarith [hsaddle.lagrangian_le hxhat_mem hwhat_mem]
  obtain ⟨hres, _, hgap, _, hvio⟩ := gap_and_violation_of_forall_reg_lagrangian_le hμ hreg hsad_lb
  refine ⟨hres, hgap, ?_⟩
  have hmul : μ_d * R = (μ_d / shiftedStepSum η k) *
      (‖x 0 - xStar‖ ^ 2 / (2 * β₀) +
        ((5 * η 2 * (localOpNormEst K (y 0) (y 1)) ^ 2) / (4 * μ_d) -
          η 2 / (2 * η 1)) * ‖x 1 - x 0‖ ^ 2) := by dsimp only [R]; ring
  rwa [← hmul]

end Theorem32
end Papers.arxiv_2410_01979
