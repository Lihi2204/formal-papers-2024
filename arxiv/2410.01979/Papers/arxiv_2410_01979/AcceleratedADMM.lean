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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2410_01979.AcceleratedPDHG
public import Papers.arxiv_2410_01979.AveragingAndStepsize
public import Papers.arxiv_2410_01979.Basic

import PaperLib.Optimization.Minimax.ParametricEnvelope
import Papers.arxiv_2410_01979.AcceleratedPDHGAdaptive
import Papers.arxiv_2410_01979.Proximal

/-!
# Auto-Conditioned Accelerated ADMM (AC-AADMM)

Formalization of Section 4.3 of Lan and Li (`arXiv:2410.01979v1`) for the auto-conditioned
accelerated alternating direction method of multipliers (AC-AADMM) applied to the two-block
linearly constrained problem `\min_{x \in X, w \in W} \{F(x) + G(w) : B w - K x = b\}` with
smooth convex first-block objective `F`:

1. **Trajectory and constructive adaptive rollout**: `IsAcAadmmTraj` (with iterate membership
   lemmas `x_mem`, `w_mem`, `xBar_mem`, `xTilde_mem`) and constructive closed-loop existence and
   uniqueness `acAadmm_existsUnique_adaptive_traj`.
2. **Subproblem optimality and first-step dual bound**: `acAadmm_w_optimality_inner`,
   `acAadmm_w_optimality`, `acAadmm_dual_three_point_zero_eq`, `acAadmm_dual_three_point_eq`,
   and `acAadmm_norm_dual_step_one_le`.
3. **General step-condition convergence**: ergodic gap recurrence
   `acAadmm_ergodic_gap_recurrence`, ergodic gap bound `acAadmm_ergodic_gap_bound`, and
   optimality-gap / constraint-violation bounds `acAadmm_convergence_bounds` reusing
   `IsAcApdhgStepCond` and `acApdhgDelta`.
4. **Adaptive stepsize policy and `K`-only complexity**: `acAadmm_adaptive_eta_lower_bound`,
   `acAadmm_adaptive_bounds`, `acAadmm_adaptive_bounds_of_nonneg`,
   `acAadmm_adaptive_bounds_of_init`, general `(ε₁, ε₂)` complexity `acAadmm_complexity`, and
   balanced `(ε, ε / D_y)` specialization `acAadmm_complexity_balanced` achieving
   `O(√(L_F D_x^2 / ε) + ‖K‖ D_x D_y / ε)` independently of `‖B‖`.

## Source correspondence

- Algorithm 4 (`\label{alg:ac_admm_acce}`, `\label{primal_update_0_acce}`–
  `\label{dual_update_acce}`): `IsAcAadmmTraj`, `acAadmm_existsUnique_adaptive_traj`.
- Subproblem optimality:
  `acAadmm_w_optimality_inner`, `acAadmm_w_optimality`, `acAadmm_dual_three_point_zero_eq`,
  `acAadmm_dual_three_point_eq`, `acAadmm_norm_dual_step_one_le`.
- Convergence theorem:
  `acAadmm_ergodic_gap_recurrence`, `acAadmm_ergodic_gap_bound`, `acAadmm_convergence_bounds`.
  Note that `arxiv_version.tex` line 1636 writes `\ref{alg:ac_admm}` as a typographical
  cross-reference for `\ref{alg:ac_admm_acce}`.
- Adaptive corollary and `K`-only complexity (`\label{main_corollary_admm_acce}`,
  `\label{def_eta_t_admm_acce}`–`\label{constraint_violation_admm_acce}`):
  `acAadmm_adaptive_eta_lower_bound`, `acAadmm_adaptive_bounds`,
  `acAadmm_adaptive_bounds_of_nonneg`, `acAadmm_adaptive_bounds_of_init`, `acAadmm_complexity`,
  and `acAadmm_complexity_balanced`.

## Formalization Notes

Consistent with the rest of `arXiv:2410.01979v1`, the ergodic convergence bounds divide by
`shiftedStepSum η k` (`\sum_{t=1}^k \eta_{t+1}`), normalize `dualTildeIterate` by `\mu_d`, and
guard the adaptive numerator bracket with `max (...) 0` (while
`acAadmm_adaptive_bounds_of_nonneg` recovers the un-guarded inequality whenever the bracket is
nonnegative). See `README.md#formalization-notes`.
-/

@[expose] public section

open Finset Set
open scoped InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_01979

private lemma convex_mem_of_xTilde_step {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Set E} (hX : Convex ℝ X) {τTilde : ℝ} (hτ : 0 ≤ τTilde)
    {xCurr xTildePrev xTildeCurr : E} (hx : xCurr ∈ X) (hprev : xTildePrev ∈ X)
    (heq : xTildeCurr = (1 + τTilde)⁻¹ • (xCurr + τTilde • xTildePrev)) :
    xTildeCurr ∈ X := by
  have hden : 0 < 1 + τTilde := by linarith
  rw [heq, smul_add, smul_smul]
  exact hX hx hprev (by positivity) (by positivity) (by field_simp [hden.ne'])

private lemma localSmoothEst_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (gradf : E → E) {u v : ℕ → E} {i : ℕ}
    (h1 : u (i - 1) = v (i - 1)) (h2 : u i = v i) :
    localSmoothEst f gradf u i = localSmoothEst f gradf v i := by
  match i with
  | 0 => rfl
  | 1 => simp only [localSmoothEst_one, h1, h2]
  | m + 2 =>
    simp only [localSmoothEst_add_two]
    rw [show m + 2 - 1 = m + 1 by omega] at h1
    rw [h1, h2]

private lemma adaptivePair_congr {μ_d β₀ α η₁ : ℝ} {M₁ M₂ : ℕ → ℝ} :
    ∀ t : ℕ, (∀ i, 1 ≤ i → i + 1 ≤ t → M₁ i = M₂ i) →
      adaptiveEta μ_d β₀ α η₁ M₁ t = adaptiveEta μ_d β₀ α η₁ M₂ t ∧
      adaptiveTau μ_d β₀ α η₁ M₁ t = adaptiveTau μ_d β₀ α η₁ M₂ t
  | 0, _ => ⟨by simp, by simp⟩
  | 1, _ => ⟨by simp, by simp⟩
  | 2, hM => ⟨by simp [hM 1 le_rfl (by omega)], by simp⟩
  | n + 3, hM => by
    have ih1 := adaptivePair_congr (μ_d := μ_d) (β₀ := β₀) (α := α) (η₁ := η₁)
      (n + 2) fun i hi1 hi2 ↦ hM i hi1 (by omega)
    have ih2 := adaptivePair_congr (μ_d := μ_d) (β₀ := β₀) (α := α) (η₁ := η₁)
      (n + 1) fun i hi1 hi2 ↦ hM i hi1 (by omega)
    have hMn : M₁ (n + 2) = M₂ (n + 2) := hM (n + 2) (by omega) (by omega)
    have hη : adaptiveEta μ_d β₀ α η₁ M₁ (n + 3) = adaptiveEta μ_d β₀ α η₁ M₂ (n + 3) := by
      rw [adaptiveEta_add_three, adaptiveEta_add_three, ih1.1, ih1.2, ih2.2, hMn]
    have hτ : adaptiveTau μ_d β₀ α η₁ M₁ (n + 3) = adaptiveTau μ_d β₀ α η₁ M₂ (n + 3) := by
      rw [adaptiveTau_add_three, adaptiveTau_add_three, ih1.2, hη, hMn]
    exact ⟨hη, hτ⟩

private lemma adaptiveTau_nonneg_of_nonneg {μ_d β₀ α η₁ : ℝ} {M : ℕ → ℝ}
    (hμ : 0 < μ_d) (hβ1 : β₀ < 1) (hα0 : 0 < α) (hα1 : α ≤ 1) (hη₁ : 0 < η₁)
    (hM : ∀ j, 0 ≤ M j) (n : ℕ) : 0 ≤ adaptiveTau μ_d β₀ α η₁ M (n + 1) := by
  have hpos := adaptive_pos_and_tau_bounds hμ hβ1 hα0 hα1 hη₁ hM
  cases n with
  | zero => simp
  | succ m => exact le_trans hμ.le (hpos.2.1 (m + 2) (by omega)).1

/-! ### 1. AC-AADMM Trajectory and Constructive Adaptive Rollout -/

section AcAadmmTrajectory

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Trajectory predicate for the Auto-Conditioned Accelerated Alternating Direction Method of
Multipliers (AC-AADMM) on `X × W` with gradient oracle `gradF` for the smooth convex first-block
objective `F`. -/
def IsAcAadmmTraj (X : Set E) (W : Set G) (gradF : E → E) (gG : G → ℝ)
    (K : E →L[ℝ] F) (B : G →L[ℝ] F) (b : F) (μ_d : ℝ) (β η τ τTilde : ℕ → ℝ)
    (x xBar xTilde : ℕ → E) (w : ℕ → G) (y : ℕ → F) : Prop :=
  x 0 ∈ X ∧ xBar 0 = x 0 ∧ xTilde 0 = x 0 ∧
  (w 0 ∈ W ∧ IsMinOn (fun u ↦ gG u + (1 / (2 * μ_d)) * ‖B u - K (x 0) - b‖ ^ 2) W (w 0)) ∧
  y 0 = μ_d⁻¹ • (K (x 0) - B (w 0) + b) ∧
  ∀ t ≥ 1,
    (x t ∈ X ∧
      IsMinOn (fun u ↦ η t * ⟪(ContinuousLinearMap.adjoint K) (y (t - 1)) +
        gradF (xTilde (t - 1)), u⟫_ℝ + (1 / 2) * ‖xBar (t - 1) - u‖ ^ 2) X (x t)) ∧
    xBar t = (1 - β t) • xBar (t - 1) + β t • x t ∧
    xTilde t = (1 + τTilde t)⁻¹ • (x t + τTilde t • xTilde (t - 1)) ∧
    (w t ∈ W ∧
      IsMinOn (fun u ↦ gG u + (τ t + μ_d)⁻¹ *
        (-τ t * ⟪y (t - 1), B u⟫_ℝ + (1 / 2) * ‖B u - K (x t) - b‖ ^ 2)) W (w t)) ∧
    y t = (τ t + μ_d)⁻¹ • (τ t • y (t - 1) - (B (w t) - K (x t) - b))

/-- Defining formula for `IsAcAadmmTraj`. -/
theorem isAcAadmmTraj_def (X : Set E) (W : Set G) (gradF : E → E) (gG : G → ℝ)
    (K : E →L[ℝ] F) (B : G →L[ℝ] F) (b : F) (μ_d : ℝ) (β η τ τTilde : ℕ → ℝ)
    (x xBar xTilde : ℕ → E) (w : ℕ → G) (y : ℕ → F) :
    IsAcAadmmTraj X W gradF gG K B b μ_d β η τ τTilde x xBar xTilde w y =
      (x 0 ∈ X ∧ xBar 0 = x 0 ∧ xTilde 0 = x 0 ∧
        (w 0 ∈ W ∧ IsMinOn (fun u ↦ gG u + (1 / (2 * μ_d)) * ‖B u - K (x 0) - b‖ ^ 2) W (w 0)) ∧
        y 0 = μ_d⁻¹ • (K (x 0) - B (w 0) + b) ∧
        ∀ t ≥ 1,
          (x t ∈ X ∧
            IsMinOn (fun u ↦ η t * ⟪(ContinuousLinearMap.adjoint K) (y (t - 1)) +
              gradF (xTilde (t - 1)), u⟫_ℝ + (1 / 2) * ‖xBar (t - 1) - u‖ ^ 2) X (x t)) ∧
          xBar t = (1 - β t) • xBar (t - 1) + β t • x t ∧
          xTilde t = (1 + τTilde t)⁻¹ • (x t + τTilde t • xTilde (t - 1)) ∧
          (w t ∈ W ∧
            IsMinOn (fun u ↦ gG u + (τ t + μ_d)⁻¹ *
              (-τ t * ⟪y (t - 1), B u⟫_ℝ + (1 / 2) * ‖B u - K (x t) - b‖ ^ 2)) W (w t)) ∧
          y t = (τ t + μ_d)⁻¹ • (τ t • y (t - 1) - (B (w t) - K (x t) - b))) := rfl

/-- Unfolding characterization of `IsAcAadmmTraj`. -/
@[simp, grind =]
theorem isAcAadmmTraj_iff {X : Set E} {W : Set G} {gradF : E → E} {gG : G → ℝ}
    {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F} {μ_d : ℝ} {β η τ τTilde : ℕ → ℝ}
    {x xBar xTilde : ℕ → E} {w : ℕ → G} {y : ℕ → F} :
    IsAcAadmmTraj X W gradF gG K B b μ_d β η τ τTilde x xBar xTilde w y ↔
      x 0 ∈ X ∧ xBar 0 = x 0 ∧ xTilde 0 = x 0 ∧
        (w 0 ∈ W ∧ IsMinOn (fun u ↦ gG u + (1 / (2 * μ_d)) * ‖B u - K (x 0) - b‖ ^ 2) W (w 0)) ∧
        y 0 = μ_d⁻¹ • (K (x 0) - B (w 0) + b) ∧
        ∀ t ≥ 1,
          (x t ∈ X ∧
            IsMinOn (fun u ↦ η t * ⟪(ContinuousLinearMap.adjoint K) (y (t - 1)) +
              gradF (xTilde (t - 1)), u⟫_ℝ + (1 / 2) * ‖xBar (t - 1) - u‖ ^ 2) X (x t)) ∧
          xBar t = (1 - β t) • xBar (t - 1) + β t • x t ∧
          xTilde t = (1 + τTilde t)⁻¹ • (x t + τTilde t • xTilde (t - 1)) ∧
          (w t ∈ W ∧
            IsMinOn (fun u ↦ gG u + (τ t + μ_d)⁻¹ *
              (-τ t * ⟪y (t - 1), B u⟫_ℝ + (1 / 2) * ‖B u - K (x t) - b‖ ^ 2)) W (w t)) ∧
          y t = (τ t + μ_d)⁻¹ • (τ t • y (t - 1) - (B (w t) - K (x t) - b)) := Iff.rfl

namespace IsAcAadmmTraj

/-- Every first-block primal iterate `x t` belongs to `X`. -/
theorem x_mem {X : Set E} {W : Set G} {gradF : E → E} {gG : G → ℝ}
    {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F} {μ_d : ℝ} {β η τ τTilde : ℕ → ℝ}
    {x xBar xTilde : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    (h : IsAcAadmmTraj X W gradF gG K B b μ_d β η τ τTilde x xBar xTilde w y) (t : ℕ) :
    x t ∈ X := by
  cases t with
  | zero => exact h.1
  | succ m => exact (h.2.2.2.2.2 (m + 1) (Nat.succ_pos m)).1.1

/-- Every second-block primal iterate `w t` belongs to `W`. -/
theorem w_mem {X : Set E} {W : Set G} {gradF : E → E} {gG : G → ℝ}
    {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F} {μ_d : ℝ} {β η τ τTilde : ℕ → ℝ}
    {x xBar xTilde : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    (h : IsAcAadmmTraj X W gradF gG K B b μ_d β η τ τTilde x xBar xTilde w y) (t : ℕ) :
    w t ∈ W := by
  cases t with
  | zero => exact h.2.2.2.1.1
  | succ m => exact (h.2.2.2.2.2 (m + 1) (Nat.succ_pos m)).2.2.2.1.1

/-- Every prox-center iterate `xBar t` belongs to `X` when `X` is convex and `β t ∈ [0, 1]`. -/
theorem xBar_mem {X : Set E} {W : Set G} {gradF : E → E} {gG : G → ℝ}
    {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F} {μ_d : ℝ} {β η τ τTilde : ℕ → ℝ}
    {x xBar xTilde : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    (h : IsAcAadmmTraj X W gradF gG K B b μ_d β η τ τTilde x xBar xTilde w y)
    (hX : Convex ℝ X) (hβ : ∀ t ≥ 1, 0 ≤ β t ∧ β t ≤ 1) (t : ℕ) :
    xBar t ∈ X := by
  induction t with
  | zero => rw [h.2.1]; exact h.1
  | succ m ih =>
    obtain ⟨hβ0, hβ1⟩ := hβ (m + 1) (Nat.succ_pos m)
    rw [(h.2.2.2.2.2 (m + 1) (Nat.succ_pos m)).2.1]
    exact hX ih (h.x_mem (m + 1)) (by linarith) hβ0 (sub_add_cancel 1 _)

/-- Every auxiliary search point `xTilde t` belongs to `X` when `X` is convex and
`0 ≤ τTilde t`. -/
theorem xTilde_mem {X : Set E} {W : Set G} {gradF : E → E} {gG : G → ℝ}
    {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F} {μ_d : ℝ} {β η τ τTilde : ℕ → ℝ}
    {x xBar xTilde : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    (h : IsAcAadmmTraj X W gradF gG K B b μ_d β η τ τTilde x xBar xTilde w y)
    (hX : Convex ℝ X) (hτ : ∀ t ≥ 1, 0 ≤ τTilde t) (t : ℕ) :
    xTilde t ∈ X := by
  induction t with
  | zero => rw [h.2.2.1]; exact h.1
  | succ m ih =>
    exact convex_mem_of_xTilde_step hX (hτ (m + 1) (Nat.succ_pos m)) (h.x_mem (m + 1)) ih
      (h.2.2.2.2.2 (m + 1) (Nat.succ_pos m)).2.2.1

end IsAcAadmmTraj

private lemma existsUnique_linearizedPrimalProx {X : Set E} (hX_closed : IsClosed X)
    (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X) {η : ℝ} (hη : 0 ≤ η) (v xBar : E) :
    ∃! xStar : E, xStar ∈ X ∧
      IsMinOn (fun u ↦ η * ⟪v, u⟫_ℝ + (1 / 2) * ‖xBar - u‖ ^ 2) X xStar := by
  simpa only [add_zero] using existsUnique_primalProx_isMinOn hX_closed hX_ne
    (convexOn_const (0 : ℝ) hX_conv) continuousOn_const.lowerSemicontinuousOn hη v xBar

omit [CompleteSpace E] [CompleteSpace F] in
private lemma existsUnique_admmWSubproblem_on_W [CompleteSpace G] {W : Set G}
    (hW_closed : IsClosed W) (hW_ne : W.Nonempty) {gG : G → ℝ} (hgG_conv : ConvexOn ℝ W gG)
    (hgG_lsc : LowerSemicontinuousOn gG W) {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {m : ℝ} (hm : 0 < m) (hB : ∀ w₁ ∈ W, ∀ w₂ ∈ W, m * ‖w₁ - w₂‖ ≤ ‖B (w₁ - w₂)‖)
    {μ_d τ : ℝ} (hτμ : 0 < τ + μ_d) (xCurr : E) (yPrev : F) :
    ∃! wStar : G, wStar ∈ W ∧
      IsMinOn (fun u ↦ gG u + (τ + μ_d)⁻¹ *
        (-τ * ⟪yPrev, B u⟫_ℝ + (1 / 2) * ‖B u - K xCurr - b‖ ^ 2)) W wStar := by
  let μW := (τ + μ_d)⁻¹ * m ^ 2
  have hsc : StrongConvexOn W μW (fun u ↦ gG u + (τ + μ_d)⁻¹ *
      (-τ * ⟪yPrev, B u⟫_ℝ + (1 / 2) * ‖B u - K xCurr - b‖ ^ 2)) := by
    refine ⟨hgG_conv.1, fun w₁ hw₁ w₂ hw₂ p q hp hq hpq ↦ ?_⟩
    have hg := hgG_conv.2 hw₁ hw₂ hp hq hpq
    simp only [smul_eq_mul] at hg ⊢
    have hBw : B (p • w₁ + q • w₂) - K xCurr - b =
        p • (B w₁ - K xCurr - b) + q • (B w₂ - K xCurr - b) := by
      rw [map_add, map_smul, map_smul]
      calc p • B w₁ + q • B w₂ - K xCurr - b
          = p • B w₁ + q • B w₂ - (p + q) • K xCurr - (p + q) • b := by rw [hpq, one_smul, one_smul]
        _ = p • (B w₁ - K xCurr - b) + q • (B w₂ - K xCurr - b) := by module
    have hsub : (B w₁ - K xCurr - b) - (B w₂ - K xCurr - b) = B (w₁ - w₂) := by rw [map_sub]; abel
    have hB_sq : m ^ 2 * ‖w₁ - w₂‖ ^ 2 ≤ ‖B (w₁ - w₂)‖ ^ 2 := by
      have hnn : 0 ≤ m * ‖w₁ - w₂‖ := mul_nonneg hm.le (norm_nonneg _)
      have hsq := sq_le_sq' (by linarith [hnn, norm_nonneg (B (w₁ - w₂))]) (hB w₁ hw₁ w₂ hw₂)
      linarith
    have hlin : ⟪yPrev, B (p • w₁ + q • w₂)⟫_ℝ = p * ⟪yPrev, B w₁⟫_ℝ + q * ⟪yPrev, B w₂⟫_ℝ := by
      rw [map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right,
        real_inner_smul_right]
    have hpen := mul_le_mul_of_nonneg_left hB_sq
      (show 0 ≤ (τ + μ_d)⁻¹ * (p * q / 2) by positivity)
    rw [hBw, norm_combo_sq hpq, hsub, hlin]
    dsimp only [μW]
    have hpen' : (τ + μ_d)⁻¹ * (p * q / 2 * (m ^ 2 * ‖w₁ - w₂‖ ^ 2)) ≤
        (τ + μ_d)⁻¹ * (p * q / 2 * ‖B (w₁ - w₂)‖ ^ 2) := by
      linarith [show (τ + μ_d)⁻¹ * (p * q / 2 * (m ^ 2 * ‖w₁ - w₂‖ ^ 2)) =
          (τ + μ_d)⁻¹ * (p * q / 2) * (m ^ 2 * ‖w₁ - w₂‖ ^ 2) by ring,
        show (τ + μ_d)⁻¹ * (p * q / 2 * ‖B (w₁ - w₂)‖ ^ 2) =
          (τ + μ_d)⁻¹ * (p * q / 2) * ‖B (w₁ - w₂)‖ ^ 2 by ring]
    change gG (p • w₁ + q • w₂) + (τ + μ_d)⁻¹ *
        (-τ * (p * ⟪yPrev, B w₁⟫_ℝ + q * ⟪yPrev, B w₂⟫_ℝ) +
          1 / 2 * (p * ‖B w₁ - K xCurr - b‖ ^ 2 + q * ‖B w₂ - K xCurr - b‖ ^ 2 -
            p * q * ‖B (w₁ - w₂)‖ ^ 2)) ≤
        p * (gG w₁ + (τ + μ_d)⁻¹ * (-τ * ⟪yPrev, B w₁⟫_ℝ + 1 / 2 * ‖B w₁ - K xCurr - b‖ ^ 2)) +
        q * (gG w₂ + (τ + μ_d)⁻¹ * (-τ * ⟪yPrev, B w₂⟫_ℝ + 1 / 2 * ‖B w₂ - K xCurr - b‖ ^ 2)) -
        p * q * (((τ + μ_d)⁻¹ * m ^ 2) / 2 * ‖w₁ - w₂‖ ^ 2)
    linarith
  have hlsc : LowerSemicontinuousOn (fun u ↦ gG u + (τ + μ_d)⁻¹ *
      (-τ * ⟪yPrev, B u⟫_ℝ + (1 / 2) * ‖B u - K xCurr - b‖ ^ 2)) W :=
    hgG_lsc.add ((by fun_prop : Continuous _).continuousOn.lowerSemicontinuousOn)
  exact PaperLib.Optimization.existsUnique_isMinOn_of_strongConvexOn_closed hW_closed hW_ne
    (by positivity : 0 < μW) hsc hlsc

omit [CompleteSpace E] [CompleteSpace F] in
private lemma existsUnique_admmWSubproblem_zero_on_W [CompleteSpace G] {W : Set G}
    (hW_closed : IsClosed W) (hW_ne : W.Nonempty) {gG : G → ℝ} (hgG_conv : ConvexOn ℝ W gG)
    (hgG_lsc : LowerSemicontinuousOn gG W) {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {m : ℝ} (hm : 0 < m) (hB : ∀ w₁ ∈ W, ∀ w₂ ∈ W, m * ‖w₁ - w₂‖ ≤ ‖B (w₁ - w₂)‖)
    {μ_d : ℝ} (hμ : 0 < μ_d) (x₀ : E) :
    ∃! wStar : G, wStar ∈ W ∧
      IsMinOn (fun u ↦ gG u + (1 / (2 * μ_d)) * ‖B u - K x₀ - b‖ ^ 2) W wStar := by
  have heq : (fun u ↦ gG u + ((0 : ℝ) + μ_d)⁻¹ * (-(0 : ℝ) * ⟪(0 : F), B u⟫_ℝ +
      (1 / 2) * ‖B u - K x₀ - b‖ ^ 2)) =
      fun u ↦ gG u + (1 / (2 * μ_d)) * ‖B u - K x₀ - b‖ ^ 2 := by ext u; ring
  simpa only [heq] using existsUnique_admmWSubproblem_on_W (K := K) (B := B) (b := b)
    hW_closed hW_ne hgG_conv hgG_lsc hm hB (by linarith : 0 < (0 : ℝ) + μ_d) x₀ (0 : F)

/-- Constructive existence and uniqueness of the closed-loop adaptive AC-AADMM trajectory from
any initial point `x₀ ∈ X`, with stepsizes coupled to the trajectory's own combined local
smoothness and `K`-operator-norm estimators. -/
theorem acAadmm_existsUnique_adaptive_traj [CompleteSpace G]
    {X : Set E} (hX_closed : IsClosed X) {W : Set G} (hW_closed : IsClosed W) (hW_ne : W.Nonempty)
    {LF : ℝ} {fF : E → ℝ} {gradF : E → E} (hSmooth : IsSmoothConvexOn X LF fF gradF)
    {gG : G → ℝ} (hgG_conv : ConvexOn ℝ W gG) (hgG_lsc : LowerSemicontinuousOn gG W)
    (K : E →L[ℝ] F) (B : G →L[ℝ] F) (b : F)
    {m : ℝ} (hm : 0 < m) (hB : ∀ w₁ ∈ W, ∀ w₂ ∈ W, m * ‖w₁ - w₂‖ ≤ ‖B (w₁ - w₂)‖)
    {μ_d β₀ α η₁ : ℝ} (hμ : 0 < μ_d) (hβ1 : β₀ < 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hη₁ : 0 < η₁) {x₀ : E} (hx₀ : x₀ ∈ X) :
    ∃! traj : (ℕ → E) × (ℕ → E) × (ℕ → E) × (ℕ → G) × (ℕ → F),
      traj.1 0 = x₀ ∧
      let M := acApdhgCombinedEst fF gradF K μ_d traj.2.2.1 traj.2.2.2.2
      IsAcAadmmTraj X W gradF gG K B b μ_d (acApdhgBeta β₀)
        (adaptiveEta μ_d β₀ α η₁ M) (adaptiveTau μ_d β₀ α η₁ M)
        (adaptiveTauTilde μ_d β₀ α η₁ M)
        traj.1 traj.2.1 traj.2.2.1 traj.2.2.2.1 traj.2.2.2.2 := by
  classical
  have hX_ne : X.Nonempty := ⟨x₀, hx₀⟩
  have hw0_ex := existsUnique_admmWSubproblem_zero_on_W (K := K) (B := B) (b := b)
    hW_closed hW_ne hgG_conv hgG_lsc hm hB hμ x₀
  let w₀ : G := Classical.choose hw0_ex.exists
  let y₀ : F := μ_d⁻¹ • (K x₀ - B w₀ + b)
  let MHistOf (prev : ℕ → E × E × E × G × F) (j : ℕ) : ℝ :=
    max (acApdhgCombinedEst fF gradF K μ_d (fun r ↦ (prev r).2.2.1)
      (fun r ↦ (prev r).2.2.2.2) j) 0
  have hMHist_nn (prev : ℕ → E × E × E × G × F) (j : ℕ) : 0 ≤ MHistOf prev j := le_max_right _ _
  let stepFn : ∀ n : ℕ, (ℕ → E × E × E × G × F) → E × E × E × G × F := fun n prev ↦
    let t := n + 1
    let MH := MHistOf prev
    let ηt := adaptiveEta μ_d β₀ α η₁ MH t
    let τt := adaptiveTau μ_d β₀ α η₁ MH t
    let τTt := adaptiveTauTilde μ_d β₀ α η₁ MH t
    have hηt_nn : 0 ≤ ηt :=
      ((adaptive_pos_and_tau_bounds hμ hβ1 hα0 hα1 hη₁ (hMHist_nn prev)).1 t (Nat.succ_pos n)).le
    have hτt_nn : 0 ≤ τt := adaptiveTau_nonneg_of_nonneg hμ hβ1 hα0 hα1 hη₁ (hMHist_nn prev) n
    let hx_ex := existsUnique_linearizedPrimalProx hX_closed hX_ne hSmooth.convex hηt_nn
      ((ContinuousLinearMap.adjoint K) (prev n).2.2.2.2 + gradF (prev n).2.2.1) (prev n).2.1
    let xCurr := Classical.choose hx_ex.exists
    let xBarCurr := (1 - acApdhgBeta β₀ t) • (prev n).2.1 + acApdhgBeta β₀ t • xCurr
    let xTildeCurr := (1 + τTt)⁻¹ • (xCurr + τTt • (prev n).2.2.1)
    let hw_ex := existsUnique_admmWSubproblem_on_W (K := K) (B := B) (b := b) (τ := τt)
      hW_closed hW_ne hgG_conv hgG_lsc hm hB (add_pos_of_nonneg_of_pos hτt_nn hμ) xCurr
      (prev n).2.2.2.2
    let wCurr := Classical.choose hw_ex.exists
    let yCurr := (τt + μ_d)⁻¹ • (τt • (prev n).2.2.2.2 - (B wCurr - K xCurr - b))
    (xCurr, xBarCurr, xTildeCurr, wCurr, yCurr)
  let hist : ℕ → (ℕ → E × E × E × G × F) := Nat.rec
    (fun _ ↦ (x₀, x₀, x₀, w₀, y₀)) (fun n prev j ↦ if j ≤ n then prev j else stepFn n prev)
  have hist_stable : ∀ n j : ℕ, j ≤ n → hist n j = hist j j := by
    intro n; induction n with
    | zero => intro j hj; obtain rfl : j = 0 := Nat.le_zero.1 hj; rfl
    | succ m ih =>
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · rfl
      · have hjm : j ≤ m := Nat.lt_succ_iff.1 hlt
        change (if j ≤ m then hist m j else stepFn m (hist m)) = hist j j
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hjm h, ih j hjm]
  let seq : ℕ → E × E × E × G × F := fun t ↦ hist t t
  let x : ℕ → E := fun t ↦ (seq t).1
  let xBar : ℕ → E := fun t ↦ (seq t).2.1
  let xTilde : ℕ → E := fun t ↦ (seq t).2.2.1
  let w : ℕ → G := fun t ↦ (seq t).2.2.2.1
  let y : ℕ → F := fun t ↦ (seq t).2.2.2.2
  have hseq_succ : ∀ n : ℕ, seq (n + 1) = stepFn n (hist n) := fun n ↦ by
    change (if n + 1 ≤ n then hist n (n + 1) else stepFn n (hist n)) = stepFn n (hist n)
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  have hx_mem : ∀ t, x t ∈ X := fun t ↦ by
    cases t with
    | zero => exact hx₀
    | succ n =>
      have hη_nn := ((adaptive_pos_and_tau_bounds hμ hβ1 hα0 hα1 hη₁
        (hMHist_nn (hist n))).1 (n + 1) (Nat.succ_pos n)).le
      let hx_ex := existsUnique_linearizedPrimalProx hX_closed hX_ne hSmooth.convex hη_nn
        ((ContinuousLinearMap.adjoint K) (hist n n).2.2.2.2 + gradF (hist n n).2.2.1)
        (hist n n).2.1
      have hval : x (n + 1) = Classical.choose hx_ex.exists := by dsimp only [x]; rw [hseq_succ]
      exact hval ▸ (Classical.choose_spec hx_ex.exists).1
  have hxTilde_mem : ∀ t, xTilde t ∈ X := fun t ↦ by
    induction t with
    | zero => exact hx₀
    | succ n ih =>
      have hτT_nn : 0 ≤ adaptiveTauTilde μ_d β₀ α η₁ (MHistOf (hist n)) (n + 1) := by
        rw [adaptiveTauTilde_def]
        exact div_nonneg (adaptiveTau_nonneg_of_nonneg hμ hβ1 hα0 hα1 hη₁
          (hMHist_nn (hist n)) n) hμ.le
      exact convex_mem_of_xTilde_step hSmooth.convex hτT_nn (hx_mem (n + 1)) ih
        (by dsimp only [xTilde, x]; rw [hseq_succ])
  let M : ℕ → ℝ := acApdhgCombinedEst fF gradF K μ_d xTilde y
  have hM_nn : ∀ t, 0 ≤ M t := acApdhgCombinedEst_nonneg hSmooth K hμ hxTilde_mem y
  have hM_congr : ∀ n : ℕ,
      adaptiveEta μ_d β₀ α η₁ (MHistOf (hist n)) (n + 1) = adaptiveEta μ_d β₀ α η₁ M (n + 1) ∧
      adaptiveTau μ_d β₀ α η₁ (MHistOf (hist n)) (n + 1) = adaptiveTau μ_d β₀ α η₁ M (n + 1) := by
    intro n
    refine adaptivePair_congr (n + 1) fun i hi1 hi2 ↦ ?_
    have hx1 : (hist n (i - 1)).2.2.1 = xTilde (i - 1) :=
      congrArg (fun q ↦ q.2.2.1) (hist_stable n (i - 1) (by omega))
    have hx2 : (hist n i).2.2.1 = xTilde i :=
      congrArg (fun q ↦ q.2.2.1) (hist_stable n i (by omega))
    have hy1 : (hist n (i - 1)).2.2.2.2 = y (i - 1) :=
      congrArg (fun q ↦ q.2.2.2.2) (hist_stable n (i - 1) (by omega))
    have hy2 : (hist n i).2.2.2.2 = y i :=
      congrArg (fun q ↦ q.2.2.2.2) (hist_stable n i (by omega))
    have hcomb : acApdhgCombinedEst fF gradF K μ_d (fun r ↦ (hist n r).2.2.1)
        (fun r ↦ (hist n r).2.2.2.2) i = M i := by
      dsimp only [M]; rw [acApdhgCombinedEst_def, acApdhgCombinedEst_def, hy1, hy2,
        localSmoothEst_congr fF gradF hx1 hx2]
    dsimp only [MHistOf]; rw [hcomb, max_eq_left (hM_nn i)]
  have hw0_spec := Classical.choose_spec hw0_ex.exists
  have htraj : x 0 = x₀ ∧
      IsAcAadmmTraj X W gradF gG K B b μ_d (acApdhgBeta β₀)
        (adaptiveEta μ_d β₀ α η₁ M) (adaptiveTau μ_d β₀ α η₁ M)
        (adaptiveTauTilde μ_d β₀ α η₁ M) x xBar xTilde w y := by
    refine ⟨rfl, hx₀, rfl, rfl, ⟨hw0_spec.1, hw0_spec.2⟩, rfl, fun t ht ↦ ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
    have hη_nn := ((adaptive_pos_and_tau_bounds hμ hβ1 hα0 hα1 hη₁
      (hMHist_nn (hist n))).1 (n + 1) (Nat.succ_pos n)).le
    have hτ_nn := adaptiveTau_nonneg_of_nonneg hμ hβ1 hα0 hα1 hη₁ (hMHist_nn (hist n)) n
    have hx_ex := existsUnique_linearizedPrimalProx hX_closed hX_ne hSmooth.convex hη_nn
      ((ContinuousLinearMap.adjoint K) (hist n n).2.2.2.2 + gradF (hist n n).2.2.1)
      (hist n n).2.1
    have hx_spec := Classical.choose_spec hx_ex.exists
    have hw_ex := existsUnique_admmWSubproblem_on_W (K := K) (B := B) (b := b)
      (τ := adaptiveTau μ_d β₀ α η₁ (MHistOf (hist n)) (n + 1)) hW_closed hW_ne hgG_conv hgG_lsc
      hm hB (add_pos_of_nonneg_of_pos hτ_nn hμ) (Classical.choose hx_ex.exists) (hist n n).2.2.2.2
    have hw_spec := Classical.choose_spec hw_ex.exists
    have hc := hM_congr n
    have hx_val : x (n + 1) = Classical.choose hx_ex.exists := by dsimp only [x]; rw [hseq_succ]
    have hw_val : w (n + 1) = Classical.choose hw_ex.exists := by dsimp only [w]; rw [hseq_succ]
    have hxb_val : xBar (n + 1) = (1 - acApdhgBeta β₀ (n + 1)) • xBar n +
        acApdhgBeta β₀ (n + 1) • x (n + 1) := by dsimp only [xBar, x]; rw [hseq_succ]
    have hxT_val : xTilde (n + 1) = (1 + adaptiveTauTilde μ_d β₀ α η₁ M (n + 1))⁻¹ •
        (x (n + 1) + adaptiveTauTilde μ_d β₀ α η₁ M (n + 1) • xTilde n) := by
      have h1 : xTilde (n + 1) = (1 + adaptiveTauTilde μ_d β₀ α η₁ (MHistOf (hist n)) (n + 1))⁻¹ •
          (x (n + 1) + adaptiveTauTilde μ_d β₀ α η₁ (MHistOf (hist n)) (n + 1) • xTilde n) := by
        dsimp only [xTilde, x]; rw [hseq_succ]
      rwa [adaptiveTauTilde_def, hc.2, ← adaptiveTauTilde_def] at h1
    have hy_val : y (n + 1) = (adaptiveTau μ_d β₀ α η₁ M (n + 1) + μ_d)⁻¹ •
        (adaptiveTau μ_d β₀ α η₁ M (n + 1) • y n - (B (w (n + 1)) - K (x (n + 1)) - b)) := by
      have h1 : y (n + 1) = (adaptiveTau μ_d β₀ α η₁ (MHistOf (hist n)) (n + 1) + μ_d)⁻¹ •
          (adaptiveTau μ_d β₀ α η₁ (MHistOf (hist n)) (n + 1) • y n -
            (B (w (n + 1)) - K (x (n + 1)) - b)) := by
        rw [hw_val, hx_val]; dsimp only [y]; rw [hseq_succ]
      rwa [hc.2] at h1
    simp only [Nat.add_sub_cancel]
    refine ⟨⟨hx_val ▸ hx_spec.1, ?_⟩, hxb_val, hxT_val, ⟨hw_val ▸ hw_spec.1, ?_⟩, hy_val⟩
    · simpa only [hx_val, hc.1] using hx_spec.2
    · simpa only [hw_val, hc.2, hx_val] using hw_spec.2
  refine ⟨(x, xBar, xTilde, w, y), htraj, ?_⟩
  rintro ⟨x', xBar', xTilde', w', y'⟩ ⟨hx'0, htraj'⟩
  dsimp only at hx'0 htraj'
  have hpt : ∀ t : ℕ,
      (x' t, xBar' t, xTilde' t, w' t, y' t) = (x t, xBar t, xTilde t, w t, y t) := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      cases t with
      | zero =>
        have hx_eq : x' 0 = x 0 := hx'0.trans htraj.1.symm
        have hxb_eq : xBar' 0 = xBar 0 := (htraj'.2.1.trans hx'0).trans htraj.2.2.1.symm
        have hxT_eq : xTilde' 0 = xTilde 0 := (htraj'.2.2.1.trans hx'0).trans htraj.2.2.2.1.symm
        have hw_eq : w' 0 = w 0 :=
          hw0_ex.unique ⟨htraj'.2.2.2.1.1, hx'0 ▸ htraj'.2.2.2.1.2⟩ hw0_spec
        have hy_eq : y' 0 = y 0 :=
          (by rw [htraj'.2.2.2.2.1, hx'0, hw_eq] : y' 0 = μ_d⁻¹ • (K x₀ - B (w 0) + b)).trans
            htraj.2.2.2.2.2.1.symm
        simp [hx_eq, hxb_eq, hxT_eq, hw_eq, hy_eq]
      | succ n =>
        have hprev : ∀ j ≤ n, x' j = x j ∧ xBar' j = xBar j ∧ xTilde' j = xTilde j ∧
            w' j = w j ∧ y' j = y j := fun j hj ↦ by
          simpa [Prod.ext_iff] using ih j (Nat.lt_succ_of_le hj)
        have hc' : adaptiveEta μ_d β₀ α η₁ (acApdhgCombinedEst fF gradF K μ_d xTilde' y') (n + 1) =
              adaptiveEta μ_d β₀ α η₁ M (n + 1) ∧
            adaptiveTau μ_d β₀ α η₁ (acApdhgCombinedEst fF gradF K μ_d xTilde' y') (n + 1) =
              adaptiveTau μ_d β₀ α η₁ M (n + 1) := by
          refine adaptivePair_congr (n + 1) fun i hi1 hi2 ↦ ?_
          dsimp only [M]
          rw [acApdhgCombinedEst_def, acApdhgCombinedEst_def, (hprev (i - 1) (by omega)).2.2.2.2,
            (hprev i (by omega)).2.2.2.2,
            localSmoothEst_congr fF gradF (hprev (i - 1) (by omega)).2.2.1
              (hprev i (by omega)).2.2.1]
        have hcT' : adaptiveTauTilde μ_d β₀ α η₁
              (acApdhgCombinedEst fF gradF K μ_d xTilde' y') (n + 1) =
            adaptiveTauTilde μ_d β₀ α η₁ M (n + 1) := by
          rw [adaptiveTauTilde_def, adaptiveTauTilde_def, hc'.2]
        have hη_nn := ((adaptive_pos_and_tau_bounds hμ hβ1 hα0 hα1 hη₁ hM_nn).1
          (n + 1) (Nat.succ_pos n)).le
        have hτ_nn := adaptiveTau_nonneg_of_nonneg hμ hβ1 hα0 hα1 hη₁ hM_nn n
        have hs' := htraj'.2.2.2.2.2 (n + 1) (Nat.succ_pos n)
        have hs := htraj.2.2.2.2.2.2 (n + 1) (Nat.succ_pos n)
        have hn_eq := hprev n le_rfl
        have hx_ex := existsUnique_linearizedPrimalProx hX_closed hX_ne hSmooth.convex hη_nn
          ((ContinuousLinearMap.adjoint K) (y n) + gradF (xTilde n)) (xBar n)
        have hx_eq : x' (n + 1) = x (n + 1) := hx_ex.unique
          ⟨hs'.1.1, by simpa only [Nat.add_sub_cancel, hc'.1, hn_eq.2.1, hn_eq.2.2.1,
            hn_eq.2.2.2.2] using hs'.1.2⟩
          ⟨hs.1.1, by simpa only [Nat.add_sub_cancel] using hs.1.2⟩
        have hxb_eq : xBar' (n + 1) = xBar (n + 1) := by
          have h1 := hs'.2.1; have h2 := hs.2.1
          simp only [Nat.add_sub_cancel] at h1 h2; rw [h1, h2, hn_eq.2.1, hx_eq]
        have hxT_eq : xTilde' (n + 1) = xTilde (n + 1) := by
          have h1 := hs'.2.2.1; have h2 := hs.2.2.1
          simp only [Nat.add_sub_cancel] at h1 h2; rw [h1, h2, hcT', hn_eq.2.2.1, hx_eq]
        have hw_ex := existsUnique_admmWSubproblem_on_W (K := K) (B := B) (b := b)
          (τ := adaptiveTau μ_d β₀ α η₁ M (n + 1)) hW_closed hW_ne hgG_conv hgG_lsc hm hB
          (add_pos_of_nonneg_of_pos hτ_nn hμ) (x (n + 1)) (y n)
        have hw_eq : w' (n + 1) = w (n + 1) := hw_ex.unique
          ⟨hs'.2.2.2.1.1, by simpa only [Nat.add_sub_cancel, hc'.2, hx_eq, hn_eq.2.2.2.2] using
            hs'.2.2.2.1.2⟩
          ⟨hs.2.2.2.1.1, by simpa only [Nat.add_sub_cancel] using hs.2.2.2.1.2⟩
        have hy_eq : y' (n + 1) = y (n + 1) := by
          have h1 := hs'.2.2.2.2; have h2 := hs.2.2.2.2
          simp only [Nat.add_sub_cancel] at h1 h2
          rw [h1, h2, hc'.2, hn_eq.2.2.2.2, hw_eq, hx_eq]
        simp [hx_eq, hxb_eq, hxT_eq, hw_eq, hy_eq]
  ext t
  · exact congrArg (fun q ↦ q.1) (hpt t)
  · exact congrArg (fun q ↦ q.2.1) (hpt t)
  · exact congrArg (fun q ↦ q.2.2.1) (hpt t)
  · exact congrArg (fun q ↦ q.2.2.2.1) (hpt t)
  · exact congrArg (fun q ↦ q.2.2.2.2) (hpt t)

end AcAadmmTrajectory

/-! ### 2. Subproblem Optimality and First-Step Dual Bound -/

section AcAadmmOptimality

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Inner-product form of the `w`-subproblem variational optimality inequality along an AC-AADMM
trajectory (`t ≥ 0`), without requiring completeness of `G`. -/
theorem acAadmm_w_optimality_inner {X : Set E} {W : Set G} {gradF : E → E} {gG : G → ℝ}
    (hgG : ConvexOn ℝ W gG) {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {μ_d : ℝ} {β η τ τTilde : ℕ → ℝ} {x xBar xTilde : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    (hTraj : IsAcAadmmTraj X W gradF gG K B b μ_d β η τ τTilde x xBar xTilde w y)
    (t : ℕ) {wRef : G} (hwRef : wRef ∈ W) :
    0 ≤ gG wRef - gG (w t) - ⟪y t, B (wRef - w t)⟫_ℝ := by
  cases t with
  | zero =>
    have heq : (fun u ↦ gG u + ((0 : ℝ) + μ_d)⁻¹ *
        (-(0 : ℝ) * ⟪(0 : F), B u⟫_ℝ + (1 / 2) * ‖B u - K (x 0) - b‖ ^ 2)) =
        fun u ↦ gG u + (1 / (2 * μ_d)) * ‖B u - K (x 0) - b‖ ^ 2 := by ext u; ring
    have hopt := admm_w_subproblem_optimality_inner hgG hTraj.2.2.2.1.1
      (heq.symm ▸ hTraj.2.2.2.1.2) hwRef
    dsimp only at hopt
    have hy0 : ((0 : ℝ) + μ_d)⁻¹ • ((0 : ℝ) • (0 : F) - (B (w 0) - K (x 0) - b)) = y 0 := by
      rw [hTraj.2.2.2.2.1, zero_add, zero_smul, zero_sub]; congr 1; abel
    rwa [hy0] at hopt
  | succ m =>
    have hs := hTraj.2.2.2.2.2 (m + 1) (Nat.succ_pos m)
    have hopt := admm_w_subproblem_optimality_inner hgG hs.2.2.2.1.1 hs.2.2.2.1.2 hwRef
    dsimp only at hopt
    rwa [← hs.2.2.2.2] at hopt

/-- First-order variational optimality of the `w`-subproblem along an AC-AADMM trajectory:
`0 ≤ gG wRef - gG (w t) - ⟪(ContinuousLinearMap.adjoint B) (y t), wRef - w t⟫_ℝ` for all
`t ≥ 0` and `wRef ∈ W`. -/
theorem acAadmm_w_optimality [CompleteSpace G] {X : Set E} {W : Set G} {gradF : E → E}
    {gG : G → ℝ} (hgG : ConvexOn ℝ W gG) {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {μ_d : ℝ} {β η τ τTilde : ℕ → ℝ} {x xBar xTilde : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    (hTraj : IsAcAadmmTraj X W gradF gG K B b μ_d β η τ τTilde x xBar xTilde w y)
    (t : ℕ) {wRef : G} (hwRef : wRef ∈ W) :
    0 ≤ gG wRef - gG (w t) - ⟪(ContinuousLinearMap.adjoint B) (y t), wRef - w t⟫_ℝ := by
  simpa only [ContinuousLinearMap.adjoint_inner_left] using
    acAadmm_w_optimality_inner hgG hTraj t hwRef

/-- Three-point identity for the initial dual update (`t = 0`) of an AC-AADMM trajectory. -/
theorem acAadmm_dual_three_point_zero_eq {X : Set E} {W : Set G} {gradF : E → E} {gG : G → ℝ}
    {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F} {μ_d : ℝ} (hμ : 0 < μ_d)
    {β η τ τTilde : ℕ → ℝ} {x xBar xTilde : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    (hTraj : IsAcAadmmTraj X W gradF gG K B b μ_d β η τ τTilde x xBar xTilde w y) (yRef : F) :
    ⟪B (w 0) - K (x 0) - b, y 0 - yRef⟫_ℝ + (μ_d / 2) * ‖y 0‖ ^ 2 - (μ_d / 2) * ‖yRef‖ ^ 2 +
        (μ_d / 2) * ‖y 0 - yRef‖ ^ 2 = 0 := by
  have heq := quad_dual_prox_three_point_eq (by linarith : (0 : ℝ) + μ_d ≠ 0)
    (B (w 0) - K (x 0) - b) (0 : F) yRef
  dsimp only at heq
  have hy0 : ((0 : ℝ) + μ_d)⁻¹ • ((0 : ℝ) • (0 : F) - (B (w 0) - K (x 0) - b)) = y 0 := by
    rw [hTraj.2.2.2.2.1, zero_add, zero_smul, zero_sub]; congr 1; abel
  rw [hy0] at heq
  simpa using heq

/-- Three-point identity for the dual proximal update (`t ≥ 1`) of an AC-AADMM trajectory. -/
theorem acAadmm_dual_three_point_eq {X : Set E} {W : Set G} {gradF : E → E} {gG : G → ℝ}
    {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F} {μ_d : ℝ} (hμ : 0 < μ_d)
    {β η τ τTilde : ℕ → ℝ} {x xBar xTilde : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    (hTraj : IsAcAadmmTraj X W gradF gG K B b μ_d β η τ τTilde x xBar xTilde w y)
    {t : ℕ} (ht : 1 ≤ t) (hτt : 0 ≤ τ t) (yRef : F) :
    ⟪B (w t) - K (x t) - b, y t - yRef⟫_ℝ + (μ_d / 2) * ‖y t‖ ^ 2 - (μ_d / 2) * ‖yRef‖ ^ 2 +
        ((μ_d + τ t) / 2) * ‖y t - yRef‖ ^ 2 =
      (τ t / 2) * ‖y (t - 1) - yRef‖ ^ 2 - (τ t / 2) * ‖y (t - 1) - y t‖ ^ 2 := by
  have heq := quad_dual_prox_three_point_eq (by linarith : τ t + μ_d ≠ 0)
    (B (w t) - K (x t) - b) (y (t - 1)) yRef
  dsimp only at heq
  rwa [← (hTraj.2.2.2.2.2 t ht).2.2.2.2] at heq

/-- First-step dual norm bound along an AC-AADMM trajectory: when `τ 1 = 0` and `0 < μ_d`,
`‖y 1 - y 0‖ ≤ (localOpNormEst K (y 0) (y 1) / μ_d) * ‖x 1 - x 0‖`. -/
theorem acAadmm_norm_dual_step_one_le {X : Set E} {W : Set G} {gradF : E → E} {gG : G → ℝ}
    (hgG : ConvexOn ℝ W gG) {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {μ_d : ℝ} (hμ : 0 < μ_d) {β η τ τTilde : ℕ → ℝ} (hτ₁ : τ 1 = 0)
    {x xBar xTilde : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    (hTraj : IsAcAadmmTraj X W gradF gG K B b μ_d β η τ τTilde x xBar xTilde w y) :
    ‖y 1 - y 0‖ ≤ (localOpNormEst K (y 0) (y 1) / μ_d) * ‖x 1 - x 0‖ := by
  have hd1 := acAadmm_dual_three_point_eq hμ hTraj le_rfl (by rw [hτ₁]) (y 0)
  rw [hτ₁] at hd1
  have hd0 := acAadmm_dual_three_point_zero_eq hμ hTraj (y 1)
  have hw01 := acAadmm_w_optimality_inner hgG hTraj 1 (hTraj.w_mem 0)
  have hw10 := acAadmm_w_optimality_inner hgG hTraj 0 (hTraj.w_mem 1)
  have hw_inner : 0 ≤ ⟪y 1 - y 0, B (w 1 - w 0)⟫_ℝ := by
    rw [show w 0 - w 1 = -(w 1 - w 0) by abel, map_neg, inner_neg_right] at hw01
    rw [inner_sub_left]; linarith
  have h0_eq : ⟪B (w 0) - K (x 0) - b, y 0 - y 1⟫_ℝ = -⟪B (w 0) - K (x 0) - b, y 1 - y 0⟫_ℝ := by
    rw [show y 0 - y 1 = -(y 1 - y 0) by abel, inner_neg_right]
  have hsub_eq : ⟪K (x 1 - x 0), y 1 - y 0⟫_ℝ - ⟪y 1 - y 0, B (w 1 - w 0)⟫_ℝ =
      -(⟪B (w 1) - K (x 1) - b, y 1 - y 0⟫_ℝ - ⟪B (w 0) - K (x 0) - b, y 1 - y 0⟫_ℝ) := by
    rw [real_inner_comm (B (w 1 - w 0)) (y 1 - y 0), ← inner_sub_left, ← inner_sub_left,
      ← inner_neg_left]
    congr 1; rw [map_sub, map_sub]; abel
  rw [norm_sub_rev (y 0) (y 1)] at hd0
  refine norm_dual_step_le_of_mul_norm_sq_le_inner hμ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
  linarith

end AcAadmmOptimality

/-! ### 3. General Step-Condition Ergodic Convergence Bounds -/

section AcAadmmConvergence

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Ergodic saddle-gap recurrence for AC-AADMM under the general accelerated stepsize condition
`IsAcApdhgStepCond`. -/
theorem acAadmm_ergodic_gap_recurrence {X : Set E} {W : Set G} {LF : ℝ} {fF : E → ℝ}
    {gradF : E → E} {gG : G → ℝ} {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {μ_d β₀ : ℝ} {β η τ τTilde : ℕ → ℝ} {x xBar xTilde : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    (hSmooth : IsSmoothConvexOn X LF fF gradF) (hgG : ConvexOn ℝ W gG)
    (hTraj : IsAcAadmmTraj X W gradF gG K B b μ_d β η τ τTilde x xBar xTilde w y)
    (hStep : IsAcApdhgStepCond fF gradF K μ_d β₀ β η τ τTilde xTilde y)
    {k : ℕ} (hk : 1 ≤ k) {xRef : E} (hxRef : xRef ∈ X) {wRef : G} (hwRef : wRef ∈ W) (yRef : F) :
    shiftedStepSum η k *
        (admmGap fF gG K B b
            (ergodicIterate η x k, ergodicIterate η w k, ergodicIterate η y k)
            (xRef, wRef, yRef) -
          (μ_d / 2) * ‖yRef‖ ^ 2 +
          (μ_d / 2) * ‖ergodicIterate η y k‖ ^ 2 +
          (μ_d / 2) * ‖dualTildeIterate μ_d η τ y k - yRef‖ ^ 2) +
      (η 2 / (2 * η 1)) * (‖x 1 - xBar 1‖ ^ 2 + ‖x 2 - x 1‖ ^ 2) ≤
    ‖x 0 - xRef‖ ^ 2 / (2 * β₀) - ‖xBar (k + 1) - xRef‖ ^ 2 / (2 * β₀) +
      ∑ t ∈ Finset.Icc 2 (k + 1), acApdhgDelta fF gradF K η τ τTilde x xBar xTilde y t := by
  have hstep_copy := hStep
  rw [isAcApdhgStepCond_iff] at hstep_copy
  obtain ⟨hμ, _, _, hτ1, _, _, _, hη_pos, hτ_ge, _, _, hge3⟩ := hstep_copy
  have hτ_nn : ∀ s ≥ 1, 0 ≤ τ s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs with rfl | hs2
    · rw [hτ1]
    · exact (hτ_ge s hs2).1.le
  have hprimal := smooth_primal_telescope_bound hSmooth K hTraj.1 hTraj.2.1 hTraj.2.2.1
    (fun t ht ↦ ⟨(hTraj.2.2.2.2.2 t ht).1, (hTraj.2.2.2.2.2 t ht).2.1,
      (hTraj.2.2.2.2.2 t ht).2.2.1⟩) hStep hk hxRef
  have hdual_s : ∀ s ∈ Finset.Icc 1 k,
      η (s + 1) * (gG (w s) - gG wRef + ⟪K (x s) - B (w s) + b, yRef⟫_ℝ -
        ⟪K xRef - B wRef + b, y s⟫_ℝ - (μ_d / 2) * ‖yRef‖ ^ 2 + (μ_d / 2) * ‖y s‖ ^ 2 -
        ⟪(ContinuousLinearMap.adjoint K) (y s), x s - xRef⟫_ℝ) +
        ((η (s + 1) * (μ_d + τ s) / 2) * ‖y s - yRef‖ ^ 2 -
          (η (s + 1) * τ s / 2) * ‖y (s - 1) - yRef‖ ^ 2) +
        (η (s + 1) * τ s / 2) * ‖y (s - 1) - y s‖ ^ 2 ≤ 0 := by
    intro s hs
    have hs1 : 1 ≤ s := (Finset.mem_Icc.1 hs).1
    have hηs : 0 ≤ η (s + 1) := (hη_pos (s + 1) (by omega)).le
    have hw := acAadmm_w_optimality_inner hgG hTraj s hwRef
    rw [show wRef - w s = -(w s - wRef) by abel, map_neg, inner_neg_right, real_inner_comm] at hw
    have hw_mul := mul_nonneg hηs hw
    have hd_mul := congrArg (η (s + 1) * ·)
      (acAadmm_dual_three_point_eq hμ hTraj hs1 (hτ_nn s hs1) yRef)
    have hlin_mul : η (s + 1) * (⟪K (x s) - B (w s) + b, yRef⟫_ℝ - ⟪K xRef - B wRef + b, y s⟫_ℝ) =
        η (s + 1) * (⟪K (x s - xRef), y s⟫_ℝ - ⟪B (w s - wRef), y s⟫_ℝ +
          ⟪B (w s) - K (x s) - b, y s - yRef⟫_ℝ) := by
      congr 1; simp only [map_sub, inner_add_left, inner_sub_left, inner_sub_right]; ring
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm (K (x s - xRef)) (y s)]
    linarith
  have hdual_sum := Finset.sum_nonpos hdual_s
  have hy_tele : ∑ s ∈ Finset.Icc 1 k,
      ((η (s + 1) * (μ_d + τ s) / 2) * ‖y s - yRef‖ ^ 2 -
        (η (s + 1) * τ s / 2) * ‖y (s - 1) - yRef‖ ^ 2) =
      ((η (k + 1) * (μ_d + τ k)) / 2) * ‖y k - yRef‖ ^ 2 +
        ∑ t ∈ Finset.Icc 1 (k - 1),
          ((η (t + 1) * (μ_d + τ t) - η (t + 2) * τ (t + 1)) / 2) * ‖y t - yRef‖ ^ 2 := by
    have htele : ∀ n : ℕ, ∑ s ∈ Finset.Icc 1 (n + 1),
        ((η (s + 1) * (μ_d + τ s) / 2) * ‖y s - yRef‖ ^ 2 -
          (η (s + 1) * τ s / 2) * ‖y (s - 1) - yRef‖ ^ 2) =
        ((η (n + 2) * (μ_d + τ (n + 1))) / 2) * ‖y (n + 1) - yRef‖ ^ 2 +
          ∑ t ∈ Finset.Icc 1 n,
            ((η (t + 1) * (μ_d + τ t) - η (t + 2) * τ (t + 1)) / 2) * ‖y t - yRef‖ ^ 2 := by
      intro n; induction n with
      | zero => simp [hτ1]
      | succ r ihr =>
        rw [Finset.sum_Icc_succ_top (by omega), ihr, Finset.sum_Icc_succ_top (by omega)]
        simp only [Nat.add_sub_cancel]; ring
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simpa only [Nat.add_sub_cancel] using htele m
  have hsum_pos : 0 < shiftedStepSum η k :=
    shiftedStepSum_pos hk fun t ht ↦ hη_pos (t + 1) (by have := (Finset.mem_Icc.1 ht).1; omega)
  have hη_nn : ∀ t ∈ Finset.Icc 1 k, 0 ≤ η (t + 1) :=
    fun t ht ↦ (hη_pos (t + 1) (by have := (Finset.mem_Icc.1 ht).1; omega)).le
  have hg_jensen := shiftedStepSum_mul_le_ergodicIterate hgG hη_nn hsum_pos fun s _ ↦ hTraj.w_mem s
  have hnorm_jensen : shiftedStepSum η k * ((μ_d / 2) * ‖ergodicIterate η y k‖ ^ 2) ≤
      ∑ s ∈ Finset.Icc 1 k, η (s + 1) * ((μ_d / 2) * ‖y s‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left
      (shiftedStepSum_mul_norm_sub_sq_le_ergodicIterate (u := y) hη_nn hsum_pos (0 : F))
      (by positivity : 0 ≤ μ_d / 2)
    have hl : (μ_d / 2) * (shiftedStepSum η k * ‖(0 : F) - ergodicIterate η y k‖ ^ 2) =
        shiftedStepSum η k * ((μ_d / 2) * ‖ergodicIterate η y k‖ ^ 2) := by
      rw [zero_sub, norm_neg]; ring
    have hr : (μ_d / 2) * ∑ s ∈ Finset.Icc 1 k, η (s + 1) * ‖(0 : F) - y s‖ ^ 2 =
        ∑ s ∈ Finset.Icc 1 k, η (s + 1) * ((μ_d / 2) * ‖y s‖ ^ 2) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by rw [zero_sub, norm_neg]; ring
    linarith
  have hdualTilde := shiftedStepSum_mul_dual_reg_le μ_d η τ y hk hμ hsum_pos hτ1 (hτ_nn k hk)
    (hη_pos (k + 1) (by omega)).le (fun t ht ↦ by
      have ht1 : 1 ≤ t := (Finset.mem_Icc.1 ht).1
      have hst := (hge3 (t + 2) (by omega)).2.2.1
      simp only [Nat.add_sub_cancel, show t + 2 - 1 = t + 1 by omega] at hst
      rw [div_mul_eq_mul_div, le_div_iff₀ (hτ_ge (t + 1) (by omega)).1] at hst
      linarith) yRef
  have hlin_erg1 : ∑ s ∈ Finset.Icc 1 k, η (s + 1) * ⟪K (x s) - B (w s) + b, yRef⟫_ℝ =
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
    exact Finset.sum_congr rfl fun t _ ↦ by rw [inner_add_left, inner_sub_left]; ring
  have hlin_erg2 : ∑ s ∈ Finset.Icc 1 k, η (s + 1) * ⟪K xRef - B wRef + b, y s⟫_ℝ =
      shiftedStepSum η k * ⟪K xRef - B wRef + b, ergodicIterate η y k⟫_ℝ := by
    rw [← real_inner_comm (K xRef - B wRef + b) (ergodicIterate η y k), inner_ergodicIterate_left,
      ← mul_assoc, mul_inv_cancel₀ hsum_pos.ne', one_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [real_inner_comm]
  have hconst_sum (c : ℝ) : ∑ s ∈ Finset.Icc 1 k, η (s + 1) * c = shiftedStepSum η k * c := by
    rw [← Finset.sum_mul, shiftedStepSum_def]
  have hdual_expand : ∑ s ∈ Finset.Icc 1 k,
      η (s + 1) * (gG (w s) - gG wRef + ⟪K (x s) - B (w s) + b, yRef⟫_ℝ -
        ⟪K xRef - B wRef + b, y s⟫_ℝ - (μ_d / 2) * ‖yRef‖ ^ 2 + (μ_d / 2) * ‖y s‖ ^ 2 -
        ⟪(ContinuousLinearMap.adjoint K) (y s), x s - xRef⟫_ℝ) =
      (∑ s ∈ Finset.Icc 1 k, η (s + 1) * gG (w s)) -
        (∑ s ∈ Finset.Icc 1 k, η (s + 1) * gG wRef) +
        (∑ s ∈ Finset.Icc 1 k, η (s + 1) * ⟪K (x s) - B (w s) + b, yRef⟫_ℝ) -
        (∑ s ∈ Finset.Icc 1 k, η (s + 1) * ⟪K xRef - B wRef + b, y s⟫_ℝ) -
        (∑ s ∈ Finset.Icc 1 k, η (s + 1) * ((μ_d / 2) * ‖yRef‖ ^ 2)) +
        (∑ s ∈ Finset.Icc 1 k, η (s + 1) * ((μ_d / 2) * ‖y s‖ ^ 2)) -
        ∑ s ∈ Finset.Icc 1 k, η (s + 1) *
          ⟪(ContinuousLinearMap.adjoint K) (y s), x s - xRef⟫_ℝ := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  simp only [Finset.sum_add_distrib] at hdual_sum
  rw [hy_tele, hdual_expand, hlin_erg1, hlin_erg2, hconst_sum, hconst_sum] at hdual_sum
  rw [admmGap_mk]
  linarith

/-- Ergodic saddle-gap bound for AC-AADMM using `shiftedStepSum η k` and the normalized dual
average `dualTildeIterate μ_d η τ y k`. -/
theorem acAadmm_ergodic_gap_bound {X : Set E} {W : Set G} {LF : ℝ} {fF : E → ℝ}
    {gradF : E → E} {gG : G → ℝ} {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {μ_d β₀ : ℝ} {β η τ τTilde : ℕ → ℝ} {x xBar xTilde : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    (hSmooth : IsSmoothConvexOn X LF fF gradF) (hgG : ConvexOn ℝ W gG)
    (hTraj : IsAcAadmmTraj X W gradF gG K B b μ_d β η τ τTilde x xBar xTilde w y)
    (hStep : IsAcApdhgStepCond fF gradF K μ_d β₀ β η τ τTilde xTilde y)
    {k : ℕ} (hk : 1 ≤ k) {xRef : E} (hxRef : xRef ∈ X) {wRef : G} (hwRef : wRef ∈ W) (yRef : F) :
    admmGap fF gG K B b
        (ergodicIterate η x k, ergodicIterate η w k, ergodicIterate η y k)
        (xRef, wRef, yRef) -
      (μ_d / 2) * ‖yRef‖ ^ 2 + (μ_d / 2) * ‖ergodicIterate η y k‖ ^ 2 +
      (μ_d / 2) * ‖dualTildeIterate μ_d η τ y k - yRef‖ ^ 2 ≤
    (shiftedStepSum η k)⁻¹ *
      (‖x 0 - xRef‖ ^ 2 / (2 * β₀) +
        (5 * η 2 * localOpNormEst K (y 0) (y 1) ^ 2 / (4 * μ_d) +
          5 * η 2 * localSmoothEst fF gradF xTilde 1 / 4 - η 2 / (2 * η 1)) *
          ‖x 1 - x 0‖ ^ 2 -
        ‖x (k + 1) - xBar k‖ ^ 2 / 4 - ‖xBar (k + 1) - xRef‖ ^ 2 / (2 * β₀)) := by
  have hrec := acAadmm_ergodic_gap_recurrence hSmooth hgG hTraj hStep hk hxRef hwRef yRef
  have hstep_copy := hStep
  rw [isAcApdhgStepCond_iff] at hstep_copy
  obtain ⟨hμ, _, _, hτ1, _, hβ_one, _, hη_pos, _⟩ := hstep_copy
  have hdelta := sum_acApdhgDelta_le hSmooth K hTraj.1 hTraj.2.1 hTraj.2.2.1 hTraj.x_mem
    (fun t ht ↦ (hTraj.2.2.2.2.2 t ht).2.1) (fun t ht ↦ (hTraj.2.2.2.2.2 t ht).2.2.1)
    hStep (acAadmm_norm_dual_step_one_le hgG hμ hτ1 hTraj) hk
  have hxBar1 : xBar 1 = x 0 := by
    rw [(hTraj.2.2.2.2.2 1 le_rfl).2.1, hβ_one, sub_zero, one_smul, zero_smul, add_zero, hTraj.2.1]
  have hdrop : (η 2 / (2 * η 1)) * ‖x 1 - x 0‖ ^ 2 ≤
      (η 2 / (2 * η 1)) * (‖x 1 - xBar 1‖ ^ 2 + ‖x 2 - x 1‖ ^ 2) := by
    rw [hxBar1]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
      (div_nonneg (hη_pos 2 (by omega)).le (mul_nonneg zero_le_two (hη_pos 1 le_rfl).le))
  have hsum_pos : 0 < shiftedStepSum η k :=
    shiftedStepSum_pos hk fun t ht ↦ hη_pos (t + 1) (by have := (Finset.mem_Icc.1 ht).1; omega)
  have hcoef : (5 / 4) * η 2 *
        (localOpNormEst K (y 0) (y 1) ^ 2 / μ_d + localSmoothEst fF gradF xTilde 1) *
        ‖x 1 - x 0‖ ^ 2 - (η 2 / (2 * η 1)) * ‖x 1 - x 0‖ ^ 2 =
      (5 * η 2 * localOpNormEst K (y 0) (y 1) ^ 2 / (4 * μ_d) +
        5 * η 2 * localSmoothEst fF gradF xTilde 1 / 4 - η 2 / (2 * η 1)) * ‖x 1 - x 0‖ ^ 2 := by
    ring
  exact (le_inv_mul_iff₀ hsum_pos).2 (by linarith)

/-- General step-condition optimality-gap and constraint-violation bounds for AC-AADMM at any
two-block saddle point `(xStar, wStar, yStar)`, together with the residual identities relating the
ergodic constraint residual to `dualTildeIterate μ_d η τ y k`. -/
theorem acAadmm_convergence_bounds {X : Set E} {W : Set G} {LF : ℝ} {fF : E → ℝ}
    {gradF : E → E} {gG : G → ℝ} {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {xStar : E} {wStar : G} {yStar : F} {μ_d β₀ : ℝ}
    {β η τ τTilde : ℕ → ℝ} {x xBar xTilde : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    (hSmooth : IsSmoothConvexOn X LF fF gradF) (hgG : ConvexOn ℝ W gG)
    (hSaddle : IsAdmmBilinearSaddlePoint X W fF gG K B b xStar wStar yStar)
    (hTraj : IsAcAadmmTraj X W gradF gG K B b μ_d β η τ τTilde x xBar xTilde w y)
    (hStep : IsAcApdhgStepCond fF gradF K μ_d β₀ β η τ τTilde xTilde y)
    {k : ℕ} (hk : 1 ≤ k) :
    let R := (shiftedStepSum η k)⁻¹ *
      (‖x 0 - xStar‖ ^ 2 / (2 * β₀) +
        (5 * η 2 * localOpNormEst K (y 0) (y 1) ^ 2 / (4 * μ_d) +
          5 * η 2 * localSmoothEst fF gradF xTilde 1 / 4 - η 2 / (2 * η 1)) *
          ‖x 1 - x 0‖ ^ 2)
    K (ergodicIterate η x k) - B (ergodicIterate η w k) + b =
        μ_d • dualTildeIterate μ_d η τ y k ∧
      fF (ergodicIterate η x k) + gG (ergodicIterate η w k) - (fF xStar + gG wStar) ≤ R ∧
      ‖K (ergodicIterate η x k) - B (ergodicIterate η w k) + b‖ =
        μ_d * ‖dualTildeIterate μ_d η τ y k‖ ∧
      ‖K (ergodicIterate η x k) - B (ergodicIterate η w k) + b‖ ≤
        2 * μ_d * ‖yStar‖ + 2 * Real.sqrt (max (μ_d * R) 0) := by
  intro R
  have hstep_copy := hStep
  rw [isAcApdhgStepCond_iff] at hstep_copy
  obtain ⟨hμ, hβ0, _, _, _, _, _, hη_pos, _⟩ := hstep_copy
  have hsum_pos : 0 < shiftedStepSum η k :=
    shiftedStepSum_pos hk fun t ht ↦ hη_pos (t + 1) (by have := (Finset.mem_Icc.1 ht).1; omega)
  have hη_nn : ∀ t ∈ Finset.Icc 1 k, 0 ≤ η (t + 1) :=
    fun t ht ↦ (hη_pos (t + 1) (by have := (Finset.mem_Icc.1 ht).1; omega)).le
  have hxHat_mem := ergodicIterate_mem hSmooth.convex hη_nn hsum_pos fun t _ ↦ hTraj.x_mem t
  have hwHat_mem := ergodicIterate_mem hgG.1 hη_nn hsum_pos fun t _ ↦ hTraj.w_mem t
  have hreg : ∀ u : F,
      (fF (ergodicIterate η x k) + gG (ergodicIterate η w k) - (fF xStar + gG wStar)) +
        ⟪K (ergodicIterate η x k) - B (ergodicIterate η w k) + b, u⟫_ℝ -
        (μ_d / 2) * ‖u‖ ^ 2 + (μ_d / 2) * ‖ergodicIterate η y k‖ ^ 2 +
        (μ_d / 2) * ‖dualTildeIterate μ_d η τ y k - u‖ ^ 2 ≤ R := by
    intro u
    have hgap := acAadmm_ergodic_gap_bound hSmooth hgG hTraj hStep hk hSaddle.fst_mem
      hSaddle.snd_mem u
    rw [admmGap_mk, hSaddle.constraint_eq.1, inner_zero_left, add_zero] at hgap
    have hnn : 0 ≤ ‖x (k + 1) - xBar k‖ ^ 2 / 4 + ‖xBar (k + 1) - xStar‖ ^ 2 / (2 * β₀) := by
      positivity
    have hdrop : (shiftedStepSum η k)⁻¹ *
        (‖x 0 - xStar‖ ^ 2 / (2 * β₀) +
          (5 * η 2 * localOpNormEst K (y 0) (y 1) ^ 2 / (4 * μ_d) +
            5 * η 2 * localSmoothEst fF gradF xTilde 1 / 4 - η 2 / (2 * η 1)) *
            ‖x 1 - x 0‖ ^ 2 -
          ‖x (k + 1) - xBar k‖ ^ 2 / 4 - ‖xBar (k + 1) - xStar‖ ^ 2 / (2 * β₀)) ≤ R := by
      dsimp only [R]
      refine mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hsum_pos.le)
    linarith
  have hsad_lb : 0 ≤ (fF (ergodicIterate η x k) + gG (ergodicIterate η w k) -
      (fF xStar + gG wStar)) +
      ⟪K (ergodicIterate η x k) - B (ergodicIterate η w k) + b, yStar⟫_ℝ := by
    linarith [hSaddle.lagrangian_le hxHat_mem hwHat_mem]
  have hres := gap_and_violation_of_forall_reg_lagrangian_le hμ hreg hsad_lb
  exact ⟨hres.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2⟩

end AcAadmmConvergence

/-! ### 4. Adaptive Policy Rates and `K`-Only Iteration Complexity -/

section AcAadmmAdaptive

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

private lemma acAadmm_adaptive_setup {X : Set E} {W : Set G} {LF : ℝ} {fF : E → ℝ}
    {gradF : E → E} {gG : G → ℝ} {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {μ_d β₀ α η₁ : ℝ} {x xBar xTilde : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    (hSmooth : IsSmoothConvexOn X LF fF gradF) (hμ : 0 < μ_d) (hβ0 : 0 < β₀)
    (hβ_le : β₀ ≤ 1 - Real.sqrt 6 / 3) (hα0 : 0 < α) (hα1 : α ≤ 1) (hη₁ : 0 < η₁)
    (hTraj :
      let M := acApdhgCombinedEst fF gradF K μ_d xTilde y
      IsAcAadmmTraj X W gradF gG K B b μ_d (acApdhgBeta β₀)
        (adaptiveEta μ_d β₀ α η₁ M) (adaptiveTau μ_d β₀ α η₁ M)
        (adaptiveTauTilde μ_d β₀ α η₁ M) x xBar xTilde w y) :
    let M := acApdhgCombinedEst fF gradF K μ_d xTilde y
    β₀ < 1 ∧ (∀ s, xTilde s ∈ X) ∧ (∀ t, 0 ≤ M t) ∧
      IsAcApdhgStepCond fF gradF K μ_d β₀ (acApdhgBeta β₀)
        (adaptiveEta μ_d β₀ α η₁ M) (adaptiveTau μ_d β₀ α η₁ M)
        (adaptiveTauTilde μ_d β₀ α η₁ M) xTilde y := by
  intro M
  have hβ1 : β₀ < 1 := lt_of_le_of_lt hβ_le
    (by linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 6)])
  have hxTilde_mem : ∀ s, xTilde s ∈ X :=
    adaptive_xTilde_mem_of_smooth hSmooth K hμ hβ1 hα0 hα1 hη₁ hTraj.x_mem hTraj.2.2.1
      fun t ht ↦ (hTraj.2.2.2.2.2 t ht).2.2.1
  exact ⟨hβ1, hxTilde_mem, acApdhgCombinedEst_nonneg hSmooth K hμ hxTilde_mem y,
    acApdhg_adaptive_satisfies_stepCond hSmooth K hμ hβ0 hβ_le hα0 hα1 hη₁ hxTilde_mem y⟩

/-- Adaptive primal stepsize lower bound
`\eta_t \ge (3 + \alpha (t - 3)) / (12 \widetilde L_{t-1})` along an adaptive AC-AADMM trajectory
(`t ≥ 2`), depending only on `F` and `K` (independent of `B`). -/
theorem acAadmm_adaptive_eta_lower_bound {X : Set E} {W : Set G} {LF : ℝ} {fF : E → ℝ}
    {gradF : E → E} {gG : G → ℝ} {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {μ_d β₀ α η₁ : ℝ} {x xBar xTilde : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    (hSmooth : IsSmoothConvexOn X LF fF gradF) (hμ : 0 < μ_d) (hβ1 : β₀ < 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hη₁ : 0 < η₁)
    (hTraj :
      let M := acApdhgCombinedEst fF gradF K μ_d xTilde y
      IsAcAadmmTraj X W gradF gG K B b μ_d (acApdhgBeta β₀)
        (adaptiveEta μ_d β₀ α η₁ M) (adaptiveTau μ_d β₀ α η₁ M)
        (adaptiveTauTilde μ_d β₀ α η₁ M) x xBar xTilde w y)
    {t : ℕ} (ht : 2 ≤ t) :
    (3 + α * ((t : ℝ) - 3)) / (12 * acApdhgMaxEst fF gradF K μ_d β₀ η₁ xTilde y (t - 1)) ≤
      adaptiveEta μ_d β₀ α η₁ (acApdhgCombinedEst fF gradF K μ_d xTilde y) t :=
  acApdhg_adaptive_eta_lower_bound hSmooth K hμ hβ1 hα0 hα1 hη₁
    (adaptive_xTilde_mem_of_smooth hSmooth K hμ hβ1 hα0 hα1 hη₁ hTraj.x_mem hTraj.2.2.1
      fun s hs ↦ (hTraj.2.2.2.2.2 s hs).2.2.1) y ht

/-- Adaptive optimality-gap and constraint-violation bounds for AC-AADMM, proving both the sharper
`- η 2 / η₁` and looser `- η 2 / (2 * η₁)` brackets guarded with `max (...) 0`, completely
independently of `‖B‖`. -/
theorem acAadmm_adaptive_bounds {X : Set E} {W : Set G} {LF : ℝ} {fF : E → ℝ} {gradF : E → E}
    {gG : G → ℝ} {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {xStar : E} {wStar : G} {yStar : F} {μ_d β₀ α η₁ : ℝ}
    {x xBar xTilde : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    (hSmooth : IsSmoothConvexOn X LF fF gradF) (hgG : ConvexOn ℝ W gG)
    (hSaddle : IsAdmmBilinearSaddlePoint X W fF gG K B b xStar wStar yStar)
    (hμ : 0 < μ_d) (hβ0 : 0 < β₀) (hβ_le : β₀ ≤ 1 - Real.sqrt 6 / 3)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hη₁ : 0 < η₁)
    (hTraj :
      let M := acApdhgCombinedEst fF gradF K μ_d xTilde y
      IsAcAadmmTraj X W gradF gG K B b μ_d (acApdhgBeta β₀)
        (adaptiveEta μ_d β₀ α η₁ M) (adaptiveTau μ_d β₀ α η₁ M)
        (adaptiveTauTilde μ_d β₀ α η₁ M) x xBar xTilde w y)
    {k : ℕ} (hk : 1 ≤ k) :
    let M := acApdhgCombinedEst fF gradF K μ_d xTilde y
    let η := adaptiveEta μ_d β₀ α η₁ M
    let Lhat := acApdhgMaxEst fF gradF K μ_d β₀ η₁ xTilde y k
    let R_sharp := (12 * Lhat / (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) *
      max (‖x 0 - xStar‖ ^ 2 / β₀ +
        (5 * η 2 * localOpNormEst K (y 0) (y 1) ^ 2 / (2 * μ_d) +
          5 * η 2 * localSmoothEst fF gradF xTilde 1 / 2 - η 2 / η₁) * ‖x 1 - x 0‖ ^ 2) 0
    let R_paper := (12 * Lhat / (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) *
      max (‖x 0 - xStar‖ ^ 2 / β₀ +
        (5 * η 2 * localOpNormEst K (y 0) (y 1) ^ 2 / (2 * μ_d) +
          5 * η 2 * localSmoothEst fF gradF xTilde 1 / 2 - η 2 / (2 * η₁)) * ‖x 1 - x 0‖ ^ 2) 0
    fF (ergodicIterate η x k) + gG (ergodicIterate η w k) - (fF xStar + gG wStar) ≤ R_sharp ∧
      ‖K (ergodicIterate η x k) - B (ergodicIterate η w k) + b‖ ≤
        2 * μ_d * ‖yStar‖ + 2 * Real.sqrt (μ_d * R_sharp) ∧
      fF (ergodicIterate η x k) + gG (ergodicIterate η w k) - (fF xStar + gG wStar) ≤ R_paper ∧
      ‖K (ergodicIterate η x k) - B (ergodicIterate η w k) + b‖ ≤
        2 * μ_d * ‖yStar‖ + 2 * Real.sqrt (μ_d * R_paper) := by
  obtain ⟨_, hxTilde, _, hStep⟩ := acAadmm_adaptive_setup hSmooth hμ hβ0 hβ_le hα0 hα1 hη₁ hTraj
  have hgen := acAadmm_convergence_bounds hSmooth hgG hSaddle hTraj hStep hk
  exact acApdhg_adaptive_rate_sharp_and_paper hSmooth K hμ hβ_le hα0 hα1 hη₁ hxTilde hk
    ⟨hgen.2.1, hgen.2.2.2⟩

/-- Un-guarded adaptive optimality-gap and constraint-violation bounds for AC-AADMM whenever the
numerator bracket with `- η 2 / (2 * η₁)` is nonnegative. -/
theorem acAadmm_adaptive_bounds_of_nonneg {X : Set E} {W : Set G} {LF : ℝ} {fF : E → ℝ}
    {gradF : E → E} {gG : G → ℝ} {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {xStar : E} {wStar : G} {yStar : F} {μ_d β₀ α η₁ : ℝ}
    {x xBar xTilde : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    (hSmooth : IsSmoothConvexOn X LF fF gradF) (hgG : ConvexOn ℝ W gG)
    (hSaddle : IsAdmmBilinearSaddlePoint X W fF gG K B b xStar wStar yStar)
    (hμ : 0 < μ_d) (hβ0 : 0 < β₀) (hβ_le : β₀ ≤ 1 - Real.sqrt 6 / 3)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hη₁ : 0 < η₁)
    (hTraj :
      let M := acApdhgCombinedEst fF gradF K μ_d xTilde y
      IsAcAadmmTraj X W gradF gG K B b μ_d (acApdhgBeta β₀)
        (adaptiveEta μ_d β₀ α η₁ M) (adaptiveTau μ_d β₀ α η₁ M)
        (adaptiveTauTilde μ_d β₀ α η₁ M) x xBar xTilde w y)
    {k : ℕ} (hk : 1 ≤ k)
    (hB_nn :
      let M := acApdhgCombinedEst fF gradF K μ_d xTilde y
      let η := adaptiveEta μ_d β₀ α η₁ M
      0 ≤ ‖x 0 - xStar‖ ^ 2 / β₀ +
        (5 * η 2 * localOpNormEst K (y 0) (y 1) ^ 2 / (2 * μ_d) +
          5 * η 2 * localSmoothEst fF gradF xTilde 1 / 2 - η 2 / (2 * η₁)) * ‖x 1 - x 0‖ ^ 2) :
    let M := acApdhgCombinedEst fF gradF K μ_d xTilde y
    let η := adaptiveEta μ_d β₀ α η₁ M
    let Lhat := acApdhgMaxEst fF gradF K μ_d β₀ η₁ xTilde y k
    let R_raw := (12 * Lhat / (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) *
      (‖x 0 - xStar‖ ^ 2 / β₀ +
        (5 * η 2 * localOpNormEst K (y 0) (y 1) ^ 2 / (2 * μ_d) +
          5 * η 2 * localSmoothEst fF gradF xTilde 1 / 2 - η 2 / (2 * η₁)) * ‖x 1 - x 0‖ ^ 2)
    fF (ergodicIterate η x k) + gG (ergodicIterate η w k) - (fF xStar + gG wStar) ≤ R_raw ∧
      ‖K (ergodicIterate η x k) - B (ergodicIterate η w k) + b‖ ≤
        2 * μ_d * ‖yStar‖ + 2 * Real.sqrt (μ_d * R_raw) := by
  intro M η Lhat R_raw
  have h := acAadmm_adaptive_bounds hSmooth hgG hSaddle hμ hβ0 hβ_le hα0 hα1 hη₁ hTraj hk
  have h1 := h.2.2.1; have h2 := h.2.2.2
  rw [max_eq_left hB_nn] at h1 h2
  exact ⟨h1, h2⟩

/-- Simplified adaptive optimality-gap and constraint-violation bounds for AC-AADMM after
eliminating the first-step term via the initial line-search condition
`5 * L_{K,1}^2 / (2 * μ_d) + 5 * L_{F,1} / 2 ≤ 1 / η₁` and `‖x 0 - xStar‖ ≤ D_x`. -/
theorem acAadmm_adaptive_bounds_of_init {X : Set E} {W : Set G} {LF : ℝ} {fF : E → ℝ}
    {gradF : E → E} {gG : G → ℝ} {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {xStar : E} {wStar : G} {yStar : F} {μ_d β₀ α η₁ D_x : ℝ}
    {x xBar xTilde : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    (hSmooth : IsSmoothConvexOn X LF fF gradF) (hgG : ConvexOn ℝ W gG)
    (hSaddle : IsAdmmBilinearSaddlePoint X W fF gG K B b xStar wStar yStar)
    (hμ : 0 < μ_d) (hβ0 : 0 < β₀) (hβ_le : β₀ ≤ 1 - Real.sqrt 6 / 3)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hη₁ : 0 < η₁)
    (hTraj :
      let M := acApdhgCombinedEst fF gradF K μ_d xTilde y
      IsAcAadmmTraj X W gradF gG K B b μ_d (acApdhgBeta β₀)
        (adaptiveEta μ_d β₀ α η₁ M) (adaptiveTau μ_d β₀ α η₁ M)
        (adaptiveTauTilde μ_d β₀ α η₁ M) x xBar xTilde w y)
    (hInit : 5 * localOpNormEst K (y 0) (y 1) ^ 2 / (2 * μ_d) +
      5 * localSmoothEst fF gradF xTilde 1 / 2 ≤ 1 / η₁)
    (hDx : ‖x 0 - xStar‖ ≤ D_x) {k : ℕ} (hk : 1 ≤ k) :
    let M := acApdhgCombinedEst fF gradF K μ_d xTilde y
    let η := adaptiveEta μ_d β₀ α η₁ M
    let Lhat := acApdhgMaxEst fF gradF K μ_d β₀ η₁ xTilde y k
    let R_init := (12 * Lhat / (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) * (D_x ^ 2 / β₀)
    fF (ergodicIterate η x k) + gG (ergodicIterate η w k) - (fF xStar + gG wStar) ≤ R_init ∧
      ‖K (ergodicIterate η x k) - B (ergodicIterate η w k) + b‖ ≤
        2 * μ_d * ‖yStar‖ + 2 * Real.sqrt (μ_d * R_init) := by
  intro M η Lhat R_init
  obtain ⟨hβ1, _, hM_nn, _⟩ := acAadmm_adaptive_setup hSmooth hμ hβ0 hβ_le hα0 hα1 hη₁ hTraj
  have hη2_nn : 0 ≤ η 2 :=
    ((adaptive_pos_and_tau_bounds hμ hβ1 hα0 hα1 hη₁ hM_nn).1 2 (by omega)).le
  have hLhat_nn : 0 ≤ Lhat := by
    dsimp only [Lhat]; rw [acApdhgMaxEst_def]; exact (adaptiveMaxEst_pos hβ1 hη₁ M k).le
  have hden_pos := six_mul_add_alpha_mul_pos hα0 hα1 hk
  have hbracket : max (‖x 0 - xStar‖ ^ 2 / β₀ +
      (5 * η 2 * localOpNormEst K (y 0) (y 1) ^ 2 / (2 * μ_d) +
        5 * η 2 * localSmoothEst fF gradF xTilde 1 / 2 - η 2 / η₁) * ‖x 1 - x 0‖ ^ 2) 0 ≤
      D_x ^ 2 / β₀ := by
    refine max_le ?_ (by positivity)
    have hfac : 5 * η 2 * localOpNormEst K (y 0) (y 1) ^ 2 / (2 * μ_d) +
        5 * η 2 * localSmoothEst fF gradF xTilde 1 / 2 - η 2 / η₁ =
        η 2 * (5 * localOpNormEst K (y 0) (y 1) ^ 2 / (2 * μ_d) +
          5 * localSmoothEst fF gradF xTilde 1 / 2 - 1 / η₁) := by ring
    have hinit_mul : (5 * η 2 * localOpNormEst K (y 0) (y 1) ^ 2 / (2 * μ_d) +
        5 * η 2 * localSmoothEst fF gradF xTilde 1 / 2 - η 2 / η₁) * ‖x 1 - x 0‖ ^ 2 ≤ 0 := by
      rw [hfac]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hη2_nn (by linarith)) (sq_nonneg _)
    have hDx_sq := sq_le_sq' (by linarith [norm_nonneg (x 0 - xStar)]) hDx
    linarith [div_le_div_of_nonneg_right hDx_sq hβ0.le]
  have hadapt := acAadmm_adaptive_bounds hSmooth hgG hSaddle hμ hβ0 hβ_le hα0 hα1 hη₁ hTraj hk
  have hR_le := mul_le_mul_of_nonneg_left hbracket
    (show 0 ≤ 12 * Lhat / (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3)) by positivity)
  exact ⟨hadapt.1.trans hR_le, hadapt.2.1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hR_le hμ.le)) zero_le_two))⟩

/-- Explicit `K`-only `(ε₁, ε₂)` iteration complexity for AC-AADMM when `μ_d = ε₂ / (4 * D_y)`
(`‖yStar‖ ≤ D_y`, `‖x 0 - xStar‖ ≤ D_x`) and the first-step line-search condition
`5 * L_{K,1}^2 / (2 * μ_d) + 5 * L_{F,1} / 2 ≤ 1 / η₁` holds, independent of `‖B‖`. -/
theorem acAadmm_complexity {X : Set E} {W : Set G} {LF : ℝ} {fF : E → ℝ} {gradF : E → E}
    {gG : G → ℝ} {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {xStar : E} {wStar : G} {yStar : F}
    {β₀ α η₁ D_x D_y ε₁ ε₂ : ℝ} {x xBar xTilde : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    (hSmooth : IsSmoothConvexOn X LF fF gradF) (hgG : ConvexOn ℝ W gG)
    (hSaddle : IsAdmmBilinearSaddlePoint X W fF gG K B b xStar wStar yStar)
    (hβ0 : 0 < β₀) (hβ_le : β₀ ≤ 1 - Real.sqrt 6 / 3)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hη₁ : 0 < η₁)
    (hDy_pos : 0 < D_y) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hDx : ‖x 0 - xStar‖ ≤ D_x) (hDy : ‖yStar‖ ≤ D_y)
    (hTraj :
      let μ_d := ε₂ / (4 * D_y)
      let M := acApdhgCombinedEst fF gradF K μ_d xTilde y
      IsAcAadmmTraj X W gradF gG K B b μ_d (acApdhgBeta β₀)
        (adaptiveEta μ_d β₀ α η₁ M) (adaptiveTau μ_d β₀ α η₁ M)
        (adaptiveTauTilde μ_d β₀ α η₁ M) x xBar xTilde w y)
    (hInit :
      let μ_d := ε₂ / (4 * D_y)
      5 * localOpNormEst K (y 0) (y 1) ^ 2 / (2 * μ_d) +
        5 * localSmoothEst fF gradF xTilde 1 / 2 ≤ 1 / η₁)
    {k : ℕ} (hk1 : 1 ≤ k)
    (hk_rate :
      let μ_d := ε₂ / (4 * D_y)
      let Lbound := max (1 / (4 * (1 - β₀) * η₁)) (‖K‖ ^ 2 / μ_d + LF)
      Real.sqrt (12 * Lbound * D_x ^ 2 / (α * β₀ * ε₁)) +
        Real.sqrt (192 * μ_d * Lbound * D_x ^ 2 / (α * β₀ * ε₂ ^ 2)) ≤ (k : ℝ)) :
    let μ_d := ε₂ / (4 * D_y)
    let M := acApdhgCombinedEst fF gradF K μ_d xTilde y
    let η := adaptiveEta μ_d β₀ α η₁ M
    ergodicIterate η x k ∈ X ∧ ergodicIterate η w k ∈ W ∧
      fF (ergodicIterate η x k) + gG (ergodicIterate η w k) - (fF xStar + gG wStar) ≤ ε₁ ∧
      ‖K (ergodicIterate η x k) - B (ergodicIterate η w k) + b‖ ≤ ε₂ := by
  intro μ_d M η
  have hμ : 0 < μ_d := div_pos hε₂ (by positivity)
  obtain ⟨hβ1, hxTilde, hM_nn, _⟩ :=
    acAadmm_adaptive_setup hSmooth hμ hβ0 hβ_le hα0 hα1 hη₁ hTraj
  have hpos := (adaptive_pos_and_tau_bounds hμ hβ1 hα0 hα1 hη₁ hM_nn).1
  have hsum_pos : 0 < shiftedStepSum η k :=
    shiftedStepSum_pos hk1 fun t ht ↦ hpos (t + 1) (by have := (Finset.mem_Icc.1 ht).1; omega)
  have hη_nn : ∀ t ∈ Finset.Icc 1 k, 0 ≤ η (t + 1) :=
    fun t ht ↦ (hpos (t + 1) (by have := (Finset.mem_Icc.1 ht).1; omega)).le
  have hadapt := acAadmm_adaptive_bounds hSmooth hgG hSaddle hμ hβ0 hβ_le hα0 hα1 hη₁ hTraj hk1
  have hc := acApdhg_complexity_of_adaptive_rate hSmooth K hβ0 hβ_le hα0 hα1 hη₁ hDy_pos hε₁ hε₂
    hDx hDy hxTilde hInit hk1 hk_rate ⟨hadapt.1, hadapt.2.1⟩
  exact ⟨ergodicIterate_mem hSmooth.convex hη_nn hsum_pos fun t _ ↦ hTraj.x_mem t,
    ergodicIterate_mem hgG.1 hη_nn hsum_pos fun t _ ↦ hTraj.w_mem t, hc.1, hc.2⟩

/-- Balanced `(ε, ε / D_y)` specialization of `acAadmm_complexity`: choosing
`μ_d = ε / (4 * D_y ^ 2)` achieves `F(\widehat x_k) + G(\widehat w_k) - (F(x^*) + G(w^*)) ≤ ε`
and `‖K \widehat x_k - B \widehat w_k + b‖ ≤ ε / D_y` in
`O(√(L_F D_x^2 / ε) + ‖K‖ D_x D_y / ε)` iterations, independently of `‖B‖`. -/
theorem acAadmm_complexity_balanced {X : Set E} {W : Set G} {LF : ℝ} {fF : E → ℝ}
    {gradF : E → E} {gG : G → ℝ} {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {xStar : E} {wStar : G} {yStar : F}
    {β₀ α η₁ D_x D_y ε : ℝ} {x xBar xTilde : ℕ → E} {w : ℕ → G} {y : ℕ → F}
    (hSmooth : IsSmoothConvexOn X LF fF gradF) (hgG : ConvexOn ℝ W gG)
    (hSaddle : IsAdmmBilinearSaddlePoint X W fF gG K B b xStar wStar yStar)
    (hβ0 : 0 < β₀) (hβ_le : β₀ ≤ 1 - Real.sqrt 6 / 3)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hη₁ : 0 < η₁)
    (hDy_pos : 0 < D_y) (hε : 0 < ε)
    (hDx : ‖x 0 - xStar‖ ≤ D_x) (hDy : ‖yStar‖ ≤ D_y)
    (hTraj :
      let μ_d := ε / (4 * D_y ^ 2)
      let M := acApdhgCombinedEst fF gradF K μ_d xTilde y
      IsAcAadmmTraj X W gradF gG K B b μ_d (acApdhgBeta β₀)
        (adaptiveEta μ_d β₀ α η₁ M) (adaptiveTau μ_d β₀ α η₁ M)
        (adaptiveTauTilde μ_d β₀ α η₁ M) x xBar xTilde w y)
    (hInit :
      let μ_d := ε / (4 * D_y ^ 2)
      5 * localOpNormEst K (y 0) (y 1) ^ 2 / (2 * μ_d) +
        5 * localSmoothEst fF gradF xTilde 1 / 2 ≤ 1 / η₁)
    {k : ℕ} (hk1 : 1 ≤ k)
    (hk_rate :
      6 * Real.sqrt (3 / (α * β₀)) *
        (Real.sqrt (D_x ^ 2 / (4 * (1 - β₀) * η₁ * ε)) +
          Real.sqrt (LF * D_x ^ 2 / ε) + 2 * ‖K‖ * D_x * D_y / ε) ≤ (k : ℝ)) :
    let μ_d := ε / (4 * D_y ^ 2)
    let M := acApdhgCombinedEst fF gradF K μ_d xTilde y
    let η := adaptiveEta μ_d β₀ α η₁ M
    ergodicIterate η x k ∈ X ∧ ergodicIterate η w k ∈ W ∧
      fF (ergodicIterate η x k) + gG (ergodicIterate η w k) - (fF xStar + gG wStar) ≤ ε ∧
      ‖K (ergodicIterate η x k) - B (ergodicIterate η w k) + b‖ ≤ ε / D_y := by
  have hμ_eq : ε / D_y / (4 * D_y) = ε / (4 * D_y ^ 2) := by
    rw [div_div, show D_y * (4 * D_y) = 4 * D_y ^ 2 by ring]
  have hDx_nn : 0 ≤ D_x := (norm_nonneg _).trans hDx
  have h1β_pos : 0 < 1 - β₀ := by linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 6)]
  have hrate :
      let μ_d := ε / D_y / (4 * D_y)
      let Lbound := max (1 / (4 * (1 - β₀) * η₁)) (‖K‖ ^ 2 / μ_d + LF)
      Real.sqrt (12 * Lbound * D_x ^ 2 / (α * β₀ * ε)) +
        Real.sqrt (192 * μ_d * Lbound * D_x ^ 2 / (α * β₀ * (ε / D_y) ^ 2)) ≤ (k : ℝ) := by
    intro μ_d Lbound
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have h192 : 192 * μ_d * Lbound * D_x ^ 2 / (α * β₀ * (ε / D_y) ^ 2) =
        4 * (12 * Lbound * D_x ^ 2 / (α * β₀ * ε)) := by
      dsimp only [μ_d]; rw [hμ_eq]; field_simp [hDy_pos.ne', hε.ne', hα0.ne', hβ0.ne']; ring
    have hlhs : Real.sqrt (12 * Lbound * D_x ^ 2 / (α * β₀ * ε)) +
        Real.sqrt (192 * μ_d * Lbound * D_x ^ 2 / (α * β₀ * (ε / D_y) ^ 2)) =
        6 * Real.sqrt (3 / (α * β₀)) * Real.sqrt (Lbound * D_x ^ 2 / ε) := by
      rw [h192, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4,
        show 12 * Lbound * D_x ^ 2 / (α * β₀ * ε) =
          4 * ((3 / (α * β₀)) * (Lbound * D_x ^ 2 / ε)) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4,
        Real.sqrt_mul (by positivity : 0 ≤ 3 / (α * β₀))]; ring
    have hLbound_le : Lbound ≤ 1 / (4 * (1 - β₀) * η₁) + LF + 4 * ‖K‖ ^ 2 * D_y ^ 2 / ε := by
      dsimp only [Lbound, μ_d]; rw [hμ_eq]
      rw [show ‖K‖ ^ 2 / (ε / (4 * D_y ^ 2)) = 4 * ‖K‖ ^ 2 * D_y ^ 2 / ε by
        field_simp [hDy_pos.ne', hε.ne']]
      have := hSmooth.pos
      exact max_le (by linarith [show 0 ≤ LF + 4 * ‖K‖ ^ 2 * D_y ^ 2 / ε by positivity])
        (by linarith [show 0 ≤ 1 / (4 * (1 - β₀) * η₁) by positivity])
    set s1 := Real.sqrt (D_x ^ 2 / (4 * (1 - β₀) * η₁ * ε))
    set s2 := Real.sqrt (LF * D_x ^ 2 / ε)
    set s3 := 2 * ‖K‖ * D_x * D_y / ε
    have hs_nn : 0 ≤ s1 ∧ 0 ≤ s2 ∧ 0 ≤ s3 := ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _, by positivity⟩
    have hL_sq : Lbound * D_x ^ 2 / ε ≤ (s1 + s2 + s3) ^ 2 := by
      have hmul := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hLbound_le (sq_nonneg D_x)) hε.le
      have hexp : (1 / (4 * (1 - β₀) * η₁) + LF + 4 * ‖K‖ ^ 2 * D_y ^ 2 / ε) * D_x ^ 2 / ε =
          s1 ^ 2 + s2 ^ 2 + s3 ^ 2 := by
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by have := hSmooth.pos; positivity)]
        dsimp only [s3]; field_simp [h1β_pos.ne', hη₁.ne', hε.ne']; ring
      rw [hexp] at hmul; nlinarith [hs_nn.1, hs_nn.2.1, hs_nn.2.2]
    rw [hlhs]
    exact (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_iff.2 ⟨by linarith [hs_nn.1, hs_nn.2.1, hs_nn.2.2], hL_sq⟩)
      (by positivity)).trans hk_rate
  simpa only [hμ_eq] using acAadmm_complexity hSmooth hgG hSaddle hβ0 hβ_le hα0 hα1 hη₁
    hDy_pos hε (div_pos hε hDy_pos) hDx hDy (by simpa only [hμ_eq] using hTraj)
    (by simpa only [hμ_eq] using hInit) hk1 hrate

end AcAadmmAdaptive

/-! ### 5. Intended-Domain Joint-Satisfiability Witness -/

section NonVacuity

/-- Diagonal scaling operator `(x₀, x₁) ↦ (x₀, c * x₁)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def acAadmmDiagCLM (c : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ !₂[x 0, c * x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }

/-- Defining application formula for `acAadmmDiagCLM`. -/
@[simp]
theorem acAadmmDiagCLM_apply (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    acAadmmDiagCLM c x = !₂[x 0, c * x 1] := rfl

private lemma acAadmm_fin2_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma acAadmm_fin2_inner (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma acAadmm_fin2_box_closed :
    IsClosed {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc (-2 : ℝ) 2 ∧ x 1 ∈ Set.Icc (-2 : ℝ) 2} :=
  IsClosed.inter
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0))
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))

private lemma acAadmm_fin2_box_convex :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc (-2 : ℝ) 2 ∧ x 1 ∈ Set.Icc (-2 : ℝ) 2} :=
  fun u hu v hv p q hp hq hpq ↦ by
    change (p • u + q • v) 0 ∈ Set.Icc (-2 : ℝ) 2 ∧ (p • u + q • v) 1 ∈ Set.Icc (-2 : ℝ) 2
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Set.mem_Icc]
    exact ⟨⟨by nlinarith [hu.1.1, hv.1.1], by nlinarith [hu.1.2, hv.1.2]⟩,
      ⟨by nlinarith [hu.2.1, hv.2.1], by nlinarith [hu.2.2, hv.2.2]⟩⟩

private lemma acAadmm_fin2_half_sq_cont :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2) * (x 0 ^ 2 + x 1 ^ 2)) :=
  continuous_const.mul
    (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).pow 2).add
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).pow 2))

/-- Intended-domain joint-satisfiability witness for AC-AADMM in `EuclideanSpace ℝ (Fin 2)` on
the two-block smooth quadratic problem `\min_{x, w \in [-2,2]^2} \{\tfrac{1}{2}\|x\|^2 +
\tfrac{1}{2}\|w\|^2 : B w - K x = !₂[1, 2]\}` with anisotropic operators
`K = diag(1, 1/2)`, `B = diag(1, 2)`, curvature `L_F = 1`, and saddle point
`(x^*, w^*, y^*) = (!₂[-1/2, -4/17], !₂[1/2, 16/17], !₂[1/2, 8/17])`, invoking
`acAadmm_existsUnique_adaptive_traj` and `acAadmm_complexity_balanced`. -/
theorem nonvacuity_acAadmm :
    let X : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Set.Icc (-2 : ℝ) 2 ∧ x 1 ∈ Set.Icc (-2 : ℝ) 2}
    let fF : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2) * (x 0 ^ 2 + x 1 ^ 2)
    let gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ !₂[x 0, x 1]
    let gG : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ (1 / 2) * (w 0 ^ 2 + w 1 ^ 2)
    let K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := acAadmmDiagCLM (1 / 2)
    let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := acAadmmDiagCLM 2
    let b : EuclideanSpace ℝ (Fin 2) := !₂[1, 2]
    let xStar : EuclideanSpace ℝ (Fin 2) := !₂[-1 / 2, -4 / 17]
    let wStar : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 16 / 17]
    let yStar : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 8 / 17]
    ∃ (x xBar xTilde w y : ℕ → EuclideanSpace ℝ (Fin 2)) (k : ℕ),
      1 ≤ k ∧ K ≠ 0 ∧ B ≠ 0 ∧
      IsSmoothConvexOn X 1 fF gradF ∧
      IsAdmmBilinearSaddlePoint X X fF gG K B b xStar wStar yStar ∧
      (let M := acApdhgCombinedEst fF gradF K (1 / 4) xTilde y
        let η := adaptiveEta (1 / 4) (1 / 6) 1 (1 / 15) M
        let τ := adaptiveTau (1 / 4) (1 / 6) 1 (1 / 15) M
        let τT := adaptiveTauTilde (1 / 4) (1 / 6) 1 (1 / 15) M
        IsAcAadmmTraj X X gradF gG K B b (1 / 4) (acApdhgBeta (1 / 6)) η τ τT x xBar xTilde w y ∧
        IsAcApdhgStepCond fF gradF K (1 / 4) (1 / 6) (acApdhgBeta (1 / 6)) η τ τT xTilde y ∧
        ergodicIterate η x k ∈ X ∧ ergodicIterate η w k ∈ X ∧
        fF (ergodicIterate η x k) + gG (ergodicIterate η w k) - (fF xStar + gG wStar) ≤ 1 ∧
        ‖K (ergodicIterate η x k) - B (ergodicIterate η w k) + b‖ ≤ 1) := by
  intro X fF gradF gG K B b xStar wStar yStar
  have hK_ne : K ≠ 0 := by
    intro h; have h1 : K !₂[1, 0] 0 = 0 := by rw [h]; rfl
    norm_num [K, acAadmmDiagCLM_apply] at h1
  have hB_ne : B ≠ 0 := by
    intro h; have h1 : B !₂[1, 0] 0 = 0 := by rw [h]; rfl
    norm_num [B, acAadmmDiagCLM_apply] at h1
  have hSmooth : IsSmoothConvexOn X 1 fF gradF := by
    refine ⟨acAadmm_fin2_box_convex, zero_lt_one, fun u _ v _ ↦ ?_⟩
    rw [acAadmm_fin2_inner, acAadmm_fin2_norm_sq, acAadmm_fin2_norm_sq]
    simp only [fF, gradF, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor <;> nlinarith
  have hgG : ConvexOn ℝ X gG := by
    refine ⟨acAadmm_fin2_box_convex, fun u _ v _ p q hp hq hpq ↦ ?_⟩
    simp only [gG, smul_eq_mul, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply]
    nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1), mul_nonneg hp hq]
  have hSaddle : IsAdmmBilinearSaddlePoint X X fF gG K B b xStar wStar yStar := by
    refine ⟨⟨⟨by norm_num [xStar], by norm_num [xStar]⟩,
        ⟨by norm_num [xStar], by norm_num [xStar]⟩⟩,
      ⟨⟨by norm_num [wStar], by norm_num [wStar]⟩,
        ⟨by norm_num [wStar], by norm_num [wStar]⟩⟩, fun v ↦ ?_, fun u _ v _ ↦ ?_⟩
    · dsimp only [fF, gG, K, B, b, xStar, wStar, yStar]
      rw [acAadmm_fin2_inner, acAadmm_fin2_inner]
      simp only [acAadmmDiagCLM_apply, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    · dsimp only [fF, gG, K, B, b, xStar, wStar, yStar]
      rw [acAadmm_fin2_inner, acAadmm_fin2_inner]
      simp only [acAadmmDiagCLM_apply, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith [sq_nonneg (u 0 + 1 / 2), sq_nonneg (u 1 + 4 / 17),
        sq_nonneg (v 0 - 1 / 2), sq_nonneg (v 1 - 16 / 17)]
  have hB_coer : ∀ w₁ ∈ X, ∀ w₂ ∈ X, (1 : ℝ) * ‖w₁ - w₂‖ ≤ ‖B (w₁ - w₂)‖ := by
    intro w₁ _ w₂ _
    rw [one_mul, ← Real.sqrt_sq (norm_nonneg (w₁ - w₂)),
      ← Real.sqrt_sq (norm_nonneg (B (w₁ - w₂)))]
    refine Real.sqrt_le_sqrt ?_
    dsimp only [B]
    rw [acAadmmDiagCLM_apply, acAadmm_fin2_norm_sq, acAadmm_fin2_norm_sq]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg ((w₁ - w₂) 1)]
  have hK_norm : ‖K‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    rw [← Real.sqrt_sq (norm_nonneg (K x)), ← Real.sqrt_sq (mul_nonneg zero_le_one (norm_nonneg x))]
    refine Real.sqrt_le_sqrt ?_
    dsimp only [K]
    rw [acAadmmDiagCLM_apply, acAadmm_fin2_norm_sq, mul_pow, acAadmm_fin2_norm_sq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hβ_le : (1 / 6 : ℝ) ≤ 1 - Real.sqrt 6 / 3 := by
    have hsq : Real.sqrt 6 ≤ 5 / 2 := by
      rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by norm_num⟩
    linarith
  have h0X : (0 : EuclideanSpace ℝ (Fin 2)) ∈ X :=
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨⟨x, xBar, xTilde, w, y⟩, ⟨hx0, hTraj⟩, _⟩ :=
    acAadmm_existsUnique_adaptive_traj (m := 1) (μ_d := (1 / 4 : ℝ)) (β₀ := (1 / 6 : ℝ))
      (α := 1) (η₁ := (1 / 15 : ℝ)) acAadmm_fin2_box_closed acAadmm_fin2_box_closed ⟨0, h0X⟩
      hSmooth hgG acAadmm_fin2_half_sq_cont.continuousOn.lowerSemicontinuousOn
      K B b zero_lt_one hB_coer (by norm_num) (by norm_num) zero_lt_one le_rfl (by norm_num) h0X
  dsimp only at hx0 hTraj
  have hxT : ∀ s, xTilde s ∈ X :=
    adaptive_xTilde_mem_of_smooth (μ_d := (1 / 4 : ℝ)) (β₀ := (1 / 6 : ℝ)) (α := 1)
      (η₁ := (1 / 15 : ℝ)) hSmooth K (by norm_num) (by norm_num) zero_lt_one le_rfl (by norm_num)
      hTraj.x_mem hTraj.2.2.1 (fun t ht ↦ (hTraj.2.2.2.2.2 t ht).2.2.1)
  have hStep := acApdhg_adaptive_satisfies_stepCond (μ_d := (1 / 4 : ℝ)) (β₀ := (1 / 6 : ℝ))
    (α := 1) (η₁ := (1 / 15 : ℝ)) hSmooth K (by norm_num) (by norm_num) hβ_le zero_lt_one le_rfl
    (by norm_num) hxT y
  have hInit : 5 * localOpNormEst K (y 0) (y 1) ^ 2 / (2 * (1 / 4 : ℝ)) +
      5 * localSmoothEst fF gradF xTilde 1 / 2 ≤ 1 / (1 / 15 : ℝ) := by
    have hK_le : localOpNormEst K (y 0) (y 1) ≤ 1 :=
      (localOpNormEst_le_opNorm K (y 0) (y 1)).trans hK_norm
    have hK_sq : localOpNormEst K (y 0) (y 1) ^ 2 ≤ 1 := by
      have hnn := localOpNormEst_nonneg K (y 0) (y 1); nlinarith
    have hLf_le : localSmoothEst fF gradF xTilde 1 ≤ 1 :=
      localSmoothEst_le hSmooth (hxT 0) (hxT 1)
    calc 5 * localOpNormEst K (y 0) (y 1) ^ 2 / (2 * (1 / 4 : ℝ)) +
          5 * localSmoothEst fF gradF xTilde 1 / 2
        ≤ 5 * 1 / (2 * (1 / 4 : ℝ)) + 5 * 1 / 2 := by gcongr
      _ ≤ 1 / (1 / 15 : ℝ) := by norm_num
  set T : ℝ := 6 * Real.sqrt (3 / (1 * (1 / 6 : ℝ))) *
    (Real.sqrt ((3 : ℝ) ^ 2 / (4 * (1 - 1 / 6) * (1 / 15) * 1)) +
      Real.sqrt (1 * (3 : ℝ) ^ 2 / 1) + 2 * ‖K‖ * 3 * 1 / 1)
  have hμ_eq : (1 : ℝ) / (4 * (1 : ℝ) ^ 2) = 1 / 4 := by norm_num
  have hDx : ‖x 0 - xStar‖ ≤ 3 := by
    rw [hx0, zero_sub, norm_neg, ← Real.sqrt_sq (norm_nonneg _), Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    dsimp only [xStar]; rw [acAadmm_fin2_norm_sq]; norm_num
  have hDy : ‖yStar‖ ≤ 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    dsimp only [yStar]; rw [acAadmm_fin2_norm_sq]; norm_num
  obtain ⟨hxH, hwH, hgap, hviol⟩ := acAadmm_complexity_balanced
    (x := x) (xBar := xBar) (xTilde := xTilde) (w := w) (y := y)
    hSmooth hgG hSaddle (by norm_num) hβ_le zero_lt_one le_rfl (by norm_num)
    zero_lt_one zero_lt_one hDx hDy (by simpa only [hμ_eq] using hTraj)
    (by simpa only [hμ_eq] using hInit) (le_max_left 1 ⌈T⌉₊)
    ((Nat.le_ceil T).trans (Nat.cast_le.2 (le_max_right 1 ⌈T⌉₊)))
  rw [hμ_eq] at hxH hwH hgap hviol
  rw [div_one] at hviol
  exact ⟨x, xBar, xTilde, w, y, max 1 ⌈T⌉₊, le_max_left 1 ⌈T⌉₊, hK_ne, hB_ne, hSmooth, hSaddle,
    hTraj, hStep, hxH, hwH, hgap, hviol⟩

end NonVacuity

end Papers.arxiv_2410_01979
