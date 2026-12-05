module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Travis E. Gibson, Sawal Acharya, Anjali Parashar, Joseph E. Gaudio, and Anuradha M. Annaswamy,
"On the stability of gradient descent with second order dynamics for time-varying cost
functions", arXiv:2405.13765 (v1), https://arxiv.org/abs/2405.13765. Original paper copyright
(c) 2024-2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.FirstOrder.StrongSmooth

/-!
# Preliminaries: High-Order Tuner Dynamics, Assumptions, and Convexity Lemmas

Formalization of the discrete-time High-Order Tuner (HT) dynamics, standing smoothness,
convexity, and common-minimizer assumptions, Appendix A convex optimization lemmas, and
shared Lyapunov functions and one-step quadratic expansion from Gibson, Acharya, Parashar,
Gaudio, and Annaswamy (*On the stability of gradient descent with second order dynamics for
time-varying cost functions*, `arXiv:2405.13765v1`, Section 2 and Appendix A).

## Main declarations

- **High-Order Tuner dynamics**: `Papers.arxiv_2405_13765.IsHighOrderTuner`,
  `Papers.arxiv_2405_13765.isHighOrderTuner_def`,
  `Papers.arxiv_2405_13765.isHighOrderTuner_iff`,
  `Papers.arxiv_2405_13765.IsHighOrderTuner.x_eq`,
  `Papers.arxiv_2405_13765.IsHighOrderTuner.y_succ`,
  `Papers.arxiv_2405_13765.IsHighOrderTuner.z_succ`,
  `Papers.arxiv_2405_13765.IsHighOrderTuner.x_sub_z`,
  `Papers.arxiv_2405_13765.IsHighOrderTuner.y_sub_z_succ`,
  `Papers.arxiv_2405_13765.IsHighOrderTuner.shift`,
  `Papers.arxiv_2405_13765.htPair`, `Papers.arxiv_2405_13765.htPair_def`,
  `Papers.arxiv_2405_13765.htPair_zero`, `Papers.arxiv_2405_13765.htPair_succ`,
  `Papers.arxiv_2405_13765.htY`, `Papers.arxiv_2405_13765.htY_def`,
  `Papers.arxiv_2405_13765.htY_zero`, `Papers.arxiv_2405_13765.htY_succ`,
  `Papers.arxiv_2405_13765.htZ`, `Papers.arxiv_2405_13765.htZ_def`,
  `Papers.arxiv_2405_13765.htZ_zero`, `Papers.arxiv_2405_13765.htZ_succ`,
  `Papers.arxiv_2405_13765.htX`, `Papers.arxiv_2405_13765.htX_def`,
  `Papers.arxiv_2405_13765.htX_eq`,
  `Papers.arxiv_2405_13765.isHighOrderTuner_ht`,
  `Papers.arxiv_2405_13765.eq_htY_of_isHighOrderTuner`,
  `Papers.arxiv_2405_13765.eq_htZ_of_isHighOrderTuner`,
  `Papers.arxiv_2405_13765.eq_htX_of_isHighOrderTuner`.
- **Definitions and standing assumptions**:
  `Papers.arxiv_2405_13765.strongConvexOn_iff_forall_add_inner_add_half_le`,
  `Papers.arxiv_2405_13765.IsSmoothConvexBounded`,
  `Papers.arxiv_2405_13765.isSmoothConvexBounded_def`,
  `Papers.arxiv_2405_13765.isSmoothConvexBounded_iff`,
  `Papers.arxiv_2405_13765.IsSmoothConvexBounded.convexOn`,
  `Papers.arxiv_2405_13765.IsSmoothConvexBounded.hasLipschitzGrad`,
  `Papers.arxiv_2405_13765.IsSmoothConvexBounded.exists_upperBound`,
  `Papers.arxiv_2405_13765.IsSmoothConvexBounded.shift`,
  `Papers.arxiv_2405_13765.HasCommonMinimizer`,
  `Papers.arxiv_2405_13765.hasCommonMinimizer_def`,
  `Papers.arxiv_2405_13765.hasCommonMinimizer_iff`,
  `Papers.arxiv_2405_13765.HasCommonMinimizer.isMinOn`,
  `Papers.arxiv_2405_13765.HasCommonMinimizer.grad_eq_zero`,
  `Papers.arxiv_2405_13765.HasCommonMinimizer.shift`,
  `Papers.arxiv_2405_13765.IsSmoothnessUpperBound`,
  `Papers.arxiv_2405_13765.isSmoothnessUpperBound_def`,
  `Papers.arxiv_2405_13765.isSmoothnessUpperBound_iff`,
  `Papers.arxiv_2405_13765.IsSmoothnessUpperBound.le`,
  `Papers.arxiv_2405_13765.IsSmoothnessUpperBound.exists_upperBound`,
  `Papers.arxiv_2405_13765.IsSmoothnessUpperBound.shift`.
- **Appendix A convex and smooth inequalities**:
  `Papers.arxiv_2405_13765.convexOn_first_order_condition`,
  `Papers.arxiv_2405_13765.hasLipschitzGrad_iff_quad_upper_bound`,
  `Papers.arxiv_2405_13765.strongConvexOn_grad_mono`,
  `Papers.arxiv_2405_13765.smoothConvex_cocoercive`,
  `Papers.arxiv_2405_13765.strongSmooth_cocoercive`,
  `Papers.arxiv_2405_13765.smoothConvex_dist_min`,
  `Papers.arxiv_2405_13765.strongConvex_dist_min`,
  `Papers.arxiv_2405_13765.bubeck_smooth_convex_ineq`,
  `Papers.arxiv_2405_13765.bubeck_minimizer_ineq`,
  `Papers.arxiv_2405_13765.bubeck_lambda_ineq`,
  `Papers.arxiv_2405_13765.bubeck_lambda_normP_ineq`.
- **Lyapunov candidates, coefficients, and one-step expansion**:
  `Papers.arxiv_2405_13765.lyapV`, `Papers.arxiv_2405_13765.lyapV_def`,
  `Papers.arxiv_2405_13765.lyapV_nonneg`, `Papers.arxiv_2405_13765.lyapV_shift`,
  `Papers.arxiv_2405_13765.norm_x_sub_sq_le_two_mul_lyapV`,
  `Papers.arxiv_2405_13765.lyapW`, `Papers.arxiv_2405_13765.lyapW_def`,
  `Papers.arxiv_2405_13765.lyapW_one_eq_lyapV`,
  `Papers.arxiv_2405_13765.lyapW_nonneg`, `Papers.arxiv_2405_13765.lyapW_shift`,
  `Papers.arxiv_2405_13765.thm2C5`, `Papers.arxiv_2405_13765.thm2C5_def`,
  `Papers.arxiv_2405_13765.thm2C6`, `Papers.arxiv_2405_13765.thm2C6_def`,
  `Papers.arxiv_2405_13765.thm2C7`, `Papers.arxiv_2405_13765.thm2C7_def`,
  `Papers.arxiv_2405_13765.thm2D7`, `Papers.arxiv_2405_13765.thm2D7_def`,
  `Papers.arxiv_2405_13765.thm2QuadCond`,
  `Papers.arxiv_2405_13765.thm2QuadCond_def`,
  `Papers.arxiv_2405_13765.thm2QuadCond_iff`,
  `Papers.arxiv_2405_13765.thm2QuadCond.c5_neg`,
  `Papers.arxiv_2405_13765.thm2QuadCond.ineq`,
  `Papers.arxiv_2405_13765.thm2QuadCond_iff_of_beta_ne_one`,
  `Papers.arxiv_2405_13765.thm2QuadCond.four_mul_c5_mul_d7_ge`,
  `Papers.arxiv_2405_13765.thm2QuadCond.beta_ne_one`,
  `Papers.arxiv_2405_13765.prop2Rho`, `Papers.arxiv_2405_13765.prop2Rho_def`,
  `Papers.arxiv_2405_13765.prop2Rho_nonneg`,
  `Papers.arxiv_2405_13765.prop2Rho_pos`,
  `Papers.arxiv_2405_13765.prop2Omega`, `Papers.arxiv_2405_13765.prop2Omega_def`,
  `Papers.arxiv_2405_13765.prop2Omega_nonneg`,
  `Papers.arxiv_2405_13765.prop2Omega_le_one`,
  `Papers.arxiv_2405_13765.prop2Omega_pos_of_pos`,
  `Papers.arxiv_2405_13765.lyapW_succ_sub_lyapW_le`,
  `Papers.arxiv_2405_13765.IsHighOrderTuner.lyapW_succ_sub_lyapW_le`,
  `Papers.arxiv_2405_13765.quadForm_nonpos_of_four_mul_le`,
  `Papers.arxiv_2405_13765.quadForm_nonpos_of_nonpos`.

## Source correspondence

From `main.tex` (`arXiv:2405.13765v1`):

- Section 2, `\eqref{eq:hot}`, `\eqref{eq:hota}`–`\eqref{eq:hotc}`, `\eqref{eq:hyperparameters}`:
  `Papers.arxiv_2405_13765.IsHighOrderTuner`, `Papers.arxiv_2405_13765.htPair`,
  `Papers.arxiv_2405_13765.htY`, `Papers.arxiv_2405_13765.htZ`,
  `Papers.arxiv_2405_13765.htX`.
- Section 2, `\label{def:convex}`, `\label{def:smooth}`, `\label{strongly_convex_defi}`:
  `ConvexOn`, `TauCeti.HasLipschitzGrad`,
  `Papers.arxiv_2405_13765.strongConvexOn_iff_forall_add_inner_add_half_le`.
- Section 2, `\label{assump:1}`–`\label{assump:3}`:
  `Papers.arxiv_2405_13765.IsSmoothConvexBounded`,
  `Papers.arxiv_2405_13765.HasCommonMinimizer`,
  `Papers.arxiv_2405_13765.IsSmoothnessUpperBound`.
- Appendix A, `\label{focc_property}`:
  `Papers.arxiv_2405_13765.convexOn_first_order_condition`.
- Appendix A, `\label{lem:smooth}`:
  `Papers.arxiv_2405_13765.hasLipschitzGrad_iff_quad_upper_bound`.
- Appendix A, `\label{lem:strong}`:
  `Papers.arxiv_2405_13765.strongConvexOn_grad_mono`.
- Appendix A, `\label{lem:coercivity}`:
  `Papers.arxiv_2405_13765.smoothConvex_cocoercive`.
- Appendix A, `\label{lem:coercivity_strong}`:
  `Papers.arxiv_2405_13765.strongSmooth_cocoercive`.
- Appendix A, `\label{lem:dist_min}`:
  `Papers.arxiv_2405_13765.smoothConvex_dist_min`.
- Appendix A, `\label{lem:dist_min_strong}`:
  `Papers.arxiv_2405_13765.strongConvex_dist_min`.
- Appendix A, `\label{lem:bubeck}`:
  `Papers.arxiv_2405_13765.bubeck_smooth_convex_ineq`.
- Appendix A, `\label{cor:bubeck}`:
  `Papers.arxiv_2405_13765.bubeck_minimizer_ineq`.
- Appendix A, `\label{lem:bubeck_lambda}`:
  `Papers.arxiv_2405_13765.bubeck_lambda_ineq`,
  `Papers.arxiv_2405_13765.bubeck_lambda_normP_ineq`.
- Section 2.1–2.3, `\eqref{eq:thm1_lyap}`, `\eqref{eq:thm2:conditions}`,
  `\eqref{eq:thm2:c5-c7}`, `\eqref{eq:thm2:lyap}`, `\eqref{eq:rho_t}`:
  `Papers.arxiv_2405_13765.lyapV`, `Papers.arxiv_2405_13765.lyapW`,
  `Papers.arxiv_2405_13765.thm2C5`, `Papers.arxiv_2405_13765.thm2C6`,
  `Papers.arxiv_2405_13765.thm2C7`, `Papers.arxiv_2405_13765.thm2D7`,
  `Papers.arxiv_2405_13765.thm2QuadCond`,
  `Papers.arxiv_2405_13765.prop2Rho`, `Papers.arxiv_2405_13765.prop2Omega`,
  `Papers.arxiv_2405_13765.lyapW_succ_sub_lyapW_le`,
  `Papers.arxiv_2405_13765.quadForm_nonpos_of_four_mul_le`.
-/

@[expose] public section

noncomputable section

open Set
open scoped InnerProductSpace

namespace Papers.arxiv_2405_13765

/-! ### High-Order Tuner (HT) dynamics -/

section HighOrderTuner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Discrete-time High-Order Tuner (HT) dynamics with time-varying objective gradients `g t`,
design hyperparameters `γ t`, `μ t`, `β t`, and normalization sequence `normP t`:
`x_t = β_t z_t + (1 - β_t) y_t`,
`y_{t+1} = x_t - (μ_t / normP_t) g_t(x_t)`,
`z_{t+1} = z_t - (γ_t / normP_t) g_t(x_t)`. -/
def IsHighOrderTuner (g : ℕ → E → E) (γ μ β normP : ℕ → ℝ) (x y z : ℕ → E) : Prop :=
  ∀ t : ℕ,
    x t = β t • z t + (1 - β t) • y t ∧
    y (t + 1) = x t - (μ t / normP t) • g t (x t) ∧
    z (t + 1) = z t - (γ t / normP t) • g t (x t)

/-- Defining predicate for `Optimization.HighOrderTuner.IsHighOrderTuner`. -/
theorem isHighOrderTuner_def (g : ℕ → E → E) (γ μ β normP : ℕ → ℝ) (x y z : ℕ → E) :
    IsHighOrderTuner g γ μ β normP x y z =
      (∀ t : ℕ,
        x t = β t • z t + (1 - β t) • y t ∧
        y (t + 1) = x t - (μ t / normP t) • g t (x t) ∧
        z (t + 1) = z t - (γ t / normP t) • g t (x t)) := rfl

/-- Characterization of `Optimization.HighOrderTuner.IsHighOrderTuner`. -/
@[simp, grind =]
theorem isHighOrderTuner_iff {g : ℕ → E → E} {γ μ β normP : ℕ → ℝ} {x y z : ℕ → E} :
    IsHighOrderTuner g γ μ β normP x y z ↔
      ∀ t : ℕ,
        x t = β t • z t + (1 - β t) • y t ∧
        y (t + 1) = x t - (μ t / normP t) • g t (x t) ∧
        z (t + 1) = z t - (γ t / normP t) • g t (x t) := Iff.rfl

namespace IsHighOrderTuner

/-- Extrapolation step `x_t = β_t z_t + (1 - β_t) y_t` of a High-Order Tuner trajectory. -/
theorem x_eq {g : ℕ → E → E} {γ μ β normP : ℕ → ℝ} {x y z : ℕ → E}
    (h : IsHighOrderTuner g γ μ β normP x y z) (t : ℕ) :
    x t = β t • z t + (1 - β t) • y t := (h t).1

/-- Primary gradient update `y_{t+1} = x_t - (μ_t / normP_t) g_t(x_t)`. -/
theorem y_succ {g : ℕ → E → E} {γ μ β normP : ℕ → ℝ} {x y z : ℕ → E}
    (h : IsHighOrderTuner g γ μ β normP x y z) (t : ℕ) :
    y (t + 1) = x t - (μ t / normP t) • g t (x t) := (h t).2.1

/-- Momentum state update `z_{t+1} = z_t - (γ_t / normP_t) g_t(x_t)`. -/
theorem z_succ {g : ℕ → E → E} {γ μ β normP : ℕ → ℝ} {x y z : ℕ → E}
    (h : IsHighOrderTuner g γ μ β normP x y z) (t : ℕ) :
    z (t + 1) = z t - (γ t / normP t) • g t (x t) := (h t).2.2

/-- Difference identity `x_t - z_t = (1 - β_t) (y_t - z_t)`. -/
theorem x_sub_z {g : ℕ → E → E} {γ μ β normP : ℕ → ℝ} {x y z : ℕ → E}
    (h : IsHighOrderTuner g γ μ β normP x y z) (t : ℕ) :
    x t - z t = (1 - β t) • (y t - z t) := by
  rw [h.x_eq t]
  module

/-- One-step difference update
`y_{t+1} - z_{t+1} = (x_t - z_t) - ((μ_t - γ_t) / normP_t) g_t(x_t)`. -/
theorem y_sub_z_succ {g : ℕ → E → E} {γ μ β normP : ℕ → ℝ} {x y z : ℕ → E}
    (h : IsHighOrderTuner g γ μ β normP x y z) (t : ℕ) :
    y (t + 1) - z (t + 1) = (x t - z t) - ((μ t - γ t) / normP t) • g t (x t) := by
  rw [h.y_succ t, h.z_succ t, sub_div, sub_smul]
  abel

/-- Time-shift invariance of High-Order Tuner dynamics starting at time `T`. -/
theorem shift {g : ℕ → E → E} {γ μ β normP : ℕ → ℝ} {x y z : ℕ → E}
    (h : IsHighOrderTuner g γ μ β normP x y z) (T : ℕ) :
    IsHighOrderTuner (fun t ↦ g (t + T)) (fun t ↦ γ (t + T)) (fun t ↦ μ (t + T))
      (fun t ↦ β (t + T)) (fun t ↦ normP (t + T))
      (fun t ↦ x (t + T)) (fun t ↦ y (t + T)) (fun t ↦ z (t + T)) := by
  intro t
  refine ⟨h.x_eq (t + T), ?_, ?_⟩
  · simpa [Nat.succ_add] using h.y_succ (t + T)
  · simpa [Nat.succ_add] using h.z_succ (t + T)

end IsHighOrderTuner

/-- Constructive pair `(y_t, z_t)` generated by the High-Order Tuner recurrence from initial
conditions `(y₀, z₀)`. -/
def htPair (g : ℕ → E → E) (γ μ β normP : ℕ → ℝ) (y₀ z₀ : E) : ℕ → E × E :=
  Nat.rec (y₀, z₀) fun t p ↦
    let x := β t • p.2 + (1 - β t) • p.1
    (x - (μ t / normP t) • g t x, p.2 - (γ t / normP t) • g t x)

/-- Defining formula for `Optimization.HighOrderTuner.htPair`. -/
theorem htPair_def (g : ℕ → E → E) (γ μ β normP : ℕ → ℝ) (y₀ z₀ : E) (t : ℕ) :
    htPair g γ μ β normP y₀ z₀ t =
      Nat.rec (y₀, z₀) (fun s p ↦
        let x := β s • p.2 + (1 - β s) • p.1
        (x - (μ s / normP s) • g s x, p.2 - (γ s / normP s) • g s x)) t := rfl

/-- Initial pair `htPair g γ μ β normP y₀ z₀ 0 = (y₀, z₀)`. -/
@[simp]
theorem htPair_zero (g : ℕ → E → E) (γ μ β normP : ℕ → ℝ) (y₀ z₀ : E) :
    htPair g γ μ β normP y₀ z₀ 0 = (y₀, z₀) := rfl

/-- Recursive step for `htPair g γ μ β normP y₀ z₀ (t + 1)`. -/
@[simp]
theorem htPair_succ (g : ℕ → E → E) (γ μ β normP : ℕ → ℝ) (y₀ z₀ : E) (t : ℕ) :
    htPair g γ μ β normP y₀ z₀ (t + 1) =
      let p := htPair g γ μ β normP y₀ z₀ t
      let x := β t • p.2 + (1 - β t) • p.1
      (x - (μ t / normP t) • g t x, p.2 - (γ t / normP t) • g t x) := rfl

/-- Constructive `y_t` trajectory sequence starting from `(y₀, z₀)`. -/
def htY (g : ℕ → E → E) (γ μ β normP : ℕ → ℝ) (y₀ z₀ : E) (t : ℕ) : E :=
  (htPair g γ μ β normP y₀ z₀ t).1

/-- Defining formula for `Optimization.HighOrderTuner.htY`. -/
theorem htY_def (g : ℕ → E → E) (γ μ β normP : ℕ → ℝ) (y₀ z₀ : E) (t : ℕ) :
    htY g γ μ β normP y₀ z₀ t = (htPair g γ μ β normP y₀ z₀ t).1 := rfl

/-- Initial value `htY g γ μ β normP y₀ z₀ 0 = y₀`. -/
@[simp]
theorem htY_zero (g : ℕ → E → E) (γ μ β normP : ℕ → ℝ) (y₀ z₀ : E) :
    htY g γ μ β normP y₀ z₀ 0 = y₀ := rfl

/-- Constructive `z_t` trajectory sequence starting from `(y₀, z₀)`. -/
def htZ (g : ℕ → E → E) (γ μ β normP : ℕ → ℝ) (y₀ z₀ : E) (t : ℕ) : E :=
  (htPair g γ μ β normP y₀ z₀ t).2

/-- Defining formula for `Optimization.HighOrderTuner.htZ`. -/
theorem htZ_def (g : ℕ → E → E) (γ μ β normP : ℕ → ℝ) (y₀ z₀ : E) (t : ℕ) :
    htZ g γ μ β normP y₀ z₀ t = (htPair g γ μ β normP y₀ z₀ t).2 := rfl

/-- Initial value `htZ g γ μ β normP y₀ z₀ 0 = z₀`. -/
@[simp]
theorem htZ_zero (g : ℕ → E → E) (γ μ β normP : ℕ → ℝ) (y₀ z₀ : E) :
    htZ g γ μ β normP y₀ z₀ 0 = z₀ := rfl

/-- Constructive `x_t` trajectory sequence starting from `(y₀, z₀)`. -/
def htX (g : ℕ → E → E) (γ μ β normP : ℕ → ℝ) (y₀ z₀ : E) (t : ℕ) : E :=
  β t • htZ g γ μ β normP y₀ z₀ t + (1 - β t) • htY g γ μ β normP y₀ z₀ t

/-- Defining formula for `Optimization.HighOrderTuner.htX`. -/
theorem htX_def (g : ℕ → E → E) (γ μ β normP : ℕ → ℝ) (y₀ z₀ : E) (t : ℕ) :
    htX g γ μ β normP y₀ z₀ t =
      β t • htZ g γ μ β normP y₀ z₀ t + (1 - β t) • htY g γ μ β normP y₀ z₀ t := rfl

/-- Extrapolation formula `htX_t = β_t htZ_t + (1 - β_t) htY_t`. -/
theorem htX_eq (g : ℕ → E → E) (γ μ β normP : ℕ → ℝ) (y₀ z₀ : E) (t : ℕ) :
    htX g γ μ β normP y₀ z₀ t =
      β t • htZ g γ μ β normP y₀ z₀ t + (1 - β t) • htY g γ μ β normP y₀ z₀ t := rfl

/-- Primary update formula `htY_{t+1} = htX_t - (μ_t / normP_t) g_t(htX_t)`. -/
theorem htY_succ (g : ℕ → E → E) (γ μ β normP : ℕ → ℝ) (y₀ z₀ : E) (t : ℕ) :
    htY g γ μ β normP y₀ z₀ (t + 1) =
      htX g γ μ β normP y₀ z₀ t - (μ t / normP t) • g t (htX g γ μ β normP y₀ z₀ t) := rfl

/-- Momentum update formula `htZ_{t+1} = htZ_t - (γ_t / normP_t) g_t(htX_t)`. -/
theorem htZ_succ (g : ℕ → E → E) (γ μ β normP : ℕ → ℝ) (y₀ z₀ : E) (t : ℕ) :
    htZ g γ μ β normP y₀ z₀ (t + 1) =
      htZ g γ μ β normP y₀ z₀ t - (γ t / normP t) • g t (htX g γ μ β normP y₀ z₀ t) := rfl

/-- The constructive sequence `(htX, htY, htZ)` satisfies `IsHighOrderTuner`. -/
theorem isHighOrderTuner_ht (g : ℕ → E → E) (γ μ β normP : ℕ → ℝ) (y₀ z₀ : E) :
    IsHighOrderTuner g γ μ β normP
      (htX g γ μ β normP y₀ z₀) (htY g γ μ β normP y₀ z₀) (htZ g γ μ β normP y₀ z₀) :=
  fun t ↦ ⟨htX_eq g γ μ β normP y₀ z₀ t, htY_succ g γ μ β normP y₀ z₀ t,
    htZ_succ g γ μ β normP y₀ z₀ t⟩

private theorem eq_htPair_of_isHighOrderTuner {g : ℕ → E → E} {γ μ β normP : ℕ → ℝ}
    {x y z : ℕ → E} (h : IsHighOrderTuner g γ μ β normP x y z) (t : ℕ) :
    (y t, z t) = htPair g γ μ β normP (y 0) (z 0) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [htPair_succ, ← ih]
    dsimp only
    rw [← h.x_eq t, ← h.y_succ t, ← h.z_succ t]

/-- Uniqueness of the `y_t` trajectory for any solution of `IsHighOrderTuner`. -/
theorem eq_htY_of_isHighOrderTuner {g : ℕ → E → E} {γ μ β normP : ℕ → ℝ} {x y z : ℕ → E}
    (h : IsHighOrderTuner g γ μ β normP x y z) (t : ℕ) :
    y t = htY g γ μ β normP (y 0) (z 0) t :=
  congrArg Prod.fst (eq_htPair_of_isHighOrderTuner h t)

/-- Uniqueness of the `z_t` trajectory for any solution of `IsHighOrderTuner`. -/
theorem eq_htZ_of_isHighOrderTuner {g : ℕ → E → E} {γ μ β normP : ℕ → ℝ} {x y z : ℕ → E}
    (h : IsHighOrderTuner g γ μ β normP x y z) (t : ℕ) :
    z t = htZ g γ μ β normP (y 0) (z 0) t :=
  congrArg Prod.snd (eq_htPair_of_isHighOrderTuner h t)

/-- Uniqueness of the `x_t` trajectory for any solution of `IsHighOrderTuner`. -/
theorem eq_htX_of_isHighOrderTuner {g : ℕ → E → E} {γ μ β normP : ℕ → ℝ} {x y z : ℕ → E}
    (h : IsHighOrderTuner g γ μ β normP x y z) (t : ℕ) :
    x t = htX g γ μ β normP (y 0) (z 0) t := by
  rw [h.x_eq t, eq_htY_of_isHighOrderTuner h t, eq_htZ_of_isHighOrderTuner h t, htX_eq]

end HighOrderTuner

/-! ### Definitions and standing assumptions -/

section Assumptions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First-order tangent-paraboloid characterization of `σ`-strong convexity on `Set.univ` for
differentiable functions: `StrongConvexOn Set.univ σ f` iff
`f x + ⟪g x, y - x⟫_ℝ + (σ / 2) * ‖y - x‖ ^ 2 ≤ f y` for all `x, y : E`. -/
theorem strongConvexOn_iff_forall_add_inner_add_half_le {σ : ℝ} {f : E → ℝ} {g : E → E}
    (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z) :
    StrongConvexOn Set.univ σ f ↔
      ∀ x y : E, f x + ⟪g x, y - x⟫_ℝ + σ / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  refine ⟨fun hf x y ↦ hf.add_inner_add_half_le_of_hasFDerivAt (hd x) y, fun hquad ↦ ?_⟩
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z : E := a • x + b • y
  have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
  subst hb_eq
  have h1 := hquad z x
  have h2 := hquad z y
  have hxz : x - z = (1 - a) • (x - y) := by
    dsimp only [z]
    module
  have hyz : y - z = (-a) • (x - y) := by
    dsimp only [z]
    module
  have hnorm_x : ‖x‖ ^ 2 = ‖z‖ ^ 2 + 2 * ⟪z, x - z⟫_ℝ + ‖x - z‖ ^ 2 := by
    simpa only [add_sub_cancel] using norm_add_sq_real z (x - z)
  have hnorm_y : ‖y‖ ^ 2 = ‖z‖ ^ 2 + 2 * ⟪z, y - z⟫_ℝ + ‖y - z‖ ^ 2 := by
    simpa only [add_sub_cancel] using norm_add_sq_real z (y - z)
  have hcomb : a • (x - z) + (1 - a) • (y - z) = 0 := by
    rw [hxz, hyz]
    module
  have hlin_g : a * ⟪g z, x - z⟫_ℝ + (1 - a) * ⟪g z, y - z⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb,
      inner_zero_right]
  have hlin_z : a * ⟪z, x - z⟫_ℝ + (1 - a) * ⟪z, y - z⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb,
      inner_zero_right]
  have hmul1 : a * f z + a * ⟪g z, x - z⟫_ℝ + a * (σ / 2 * ‖x - z‖ ^ 2) ≤ a * f x := by
    simpa only [mul_add] using mul_le_mul_of_nonneg_left h1 ha
  have hmul2 :
      (1 - a) * f z + (1 - a) * ⟪g z, y - z⟫_ℝ + (1 - a) * (σ / 2 * ‖y - z‖ ^ 2) ≤
        (1 - a) * f y := by
    simpa only [mul_add] using mul_le_mul_of_nonneg_left h2 hb
  have hnorm_comb :
      a * ‖x‖ ^ 2 + (1 - a) * ‖y‖ ^ 2 =
        ‖z‖ ^ 2 + a * ‖x - z‖ ^ 2 + (1 - a) * ‖y - z‖ ^ 2 := by
    rw [hnorm_x, hnorm_y]
    linear_combination 2 * hlin_z
  have hquad_norm :
      a * (σ / 2 * ‖x - z‖ ^ 2) + (1 - a) * (σ / 2 * ‖y - z‖ ^ 2) =
        σ / 2 * (a * ‖x‖ ^ 2 + (1 - a) * ‖y‖ ^ 2 - ‖z‖ ^ 2) := by
    rw [hnorm_comb]
    ring
  simp only [smul_eq_mul]
  linarith

/-- Assumption 1: each time-varying cost `f t` is globally convex and `L t`-smooth with gradient
`g t`, and the smoothness sequence `L` is uniformly bounded (`L ∈ ℓ_∞`). -/
def IsSmoothConvexBounded (f : ℕ → E → ℝ) (g : ℕ → E → E) (L : ℕ → ℝ) : Prop :=
  (∀ t : ℕ, ConvexOn ℝ Set.univ (f t) ∧ TauCeti.HasLipschitzGrad (L t) (f t) (g t)) ∧
    BddAbove (Set.range L)

/-- Defining predicate for `Optimization.HighOrderTuner.IsSmoothConvexBounded`. -/
theorem isSmoothConvexBounded_def (f : ℕ → E → ℝ) (g : ℕ → E → E) (L : ℕ → ℝ) :
    IsSmoothConvexBounded f g L =
      ((∀ t : ℕ, ConvexOn ℝ Set.univ (f t) ∧ TauCeti.HasLipschitzGrad (L t) (f t) (g t)) ∧
        BddAbove (Set.range L)) := rfl

/-- Characterization of `Optimization.HighOrderTuner.IsSmoothConvexBounded`. -/
@[simp, grind =]
theorem isSmoothConvexBounded_iff {f : ℕ → E → ℝ} {g : ℕ → E → E} {L : ℕ → ℝ} :
    IsSmoothConvexBounded f g L ↔
      (∀ t : ℕ, ConvexOn ℝ Set.univ (f t) ∧ TauCeti.HasLipschitzGrad (L t) (f t) (g t)) ∧
        BddAbove (Set.range L) := Iff.rfl

namespace IsSmoothConvexBounded

/-- Global convexity of `f t` at time `t`. -/
theorem convexOn {f : ℕ → E → ℝ} {g : ℕ → E → E} {L : ℕ → ℝ}
    (h : IsSmoothConvexBounded f g L) (t : ℕ) : ConvexOn ℝ Set.univ (f t) :=
  (h.1 t).1

/-- `L t`-smoothness of `(f t, g t)` at time `t`. -/
theorem hasLipschitzGrad {f : ℕ → E → ℝ} {g : ℕ → E → E} {L : ℕ → ℝ}
    (h : IsSmoothConvexBounded f g L) (t : ℕ) : TauCeti.HasLipschitzGrad (L t) (f t) (g t) :=
  (h.1 t).2

/-- Existence of a uniform upper bound `L t ≤ LMax` for all `t : ℕ`. -/
theorem exists_upperBound {f : ℕ → E → ℝ} {g : ℕ → E → E} {L : ℕ → ℝ}
    (h : IsSmoothConvexBounded f g L) : ∃ LMax : ℝ, ∀ t : ℕ, L t ≤ LMax := by
  obtain ⟨M, hM⟩ := h.2
  exact ⟨M, fun t ↦ hM (Set.mem_range_self t)⟩

/-- Time-shift invariance of `IsSmoothConvexBounded` starting at time `T`. -/
theorem shift {f : ℕ → E → ℝ} {g : ℕ → E → E} {L : ℕ → ℝ}
    (h : IsSmoothConvexBounded f g L) (T : ℕ) :
    IsSmoothConvexBounded (fun t ↦ f (t + T)) (fun t ↦ g (t + T)) (fun t ↦ L (t + T)) := by
  obtain ⟨M, hM⟩ := h.exists_upperBound
  exact ⟨fun t ↦ h.1 (t + T), ⟨M, by rintro _ ⟨t, rfl⟩; exact hM (t + T)⟩⟩

end IsSmoothConvexBounded

end Assumptions

section CommonMinimizerAndUpperBound

/-- Assumption 2: `xStar` is a common global minimizer of `f t` for every `t : ℕ`. -/
def HasCommonMinimizer {E : Type*} (f : ℕ → E → ℝ) (xStar : E) : Prop :=
  ∀ t : ℕ, IsMinOn (f t) Set.univ xStar

/-- Defining predicate for `Optimization.HighOrderTuner.HasCommonMinimizer`. -/
theorem hasCommonMinimizer_def {E : Type*} (f : ℕ → E → ℝ) (xStar : E) :
    HasCommonMinimizer f xStar = (∀ t : ℕ, IsMinOn (f t) Set.univ xStar) := rfl

/-- Characterization of `Optimization.HighOrderTuner.HasCommonMinimizer`. -/
@[simp, grind =]
theorem hasCommonMinimizer_iff {E : Type*} {f : ℕ → E → ℝ} {xStar : E} :
    HasCommonMinimizer f xStar ↔ ∀ t : ℕ, IsMinOn (f t) Set.univ xStar := Iff.rfl

namespace HasCommonMinimizer

/-- Global minimality of `xStar` for `f t` at time `t`. -/
theorem isMinOn {E : Type*} {f : ℕ → E → ℝ} {xStar : E} (h : HasCommonMinimizer f xStar) (t : ℕ) :
    IsMinOn (f t) Set.univ xStar := h t

/-- Time-shift invariance of `HasCommonMinimizer` starting at time `T`. -/
theorem shift {E : Type*} {f : ℕ → E → ℝ} {xStar : E} (h : HasCommonMinimizer f xStar) (T : ℕ) :
    HasCommonMinimizer (fun t ↦ f (t + T)) xStar := fun t ↦ h (t + T)

end HasCommonMinimizer

/-- Vanishing of the gradient `g xStar = 0` at a common minimizer when `(f t, g)` is smooth. -/
theorem HasCommonMinimizer.grad_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ℕ → E → ℝ} {xStar : E} (h : HasCommonMinimizer f xStar)
    {L : ℝ} {g : E → E} {t : ℕ} (hsmooth : TauCeti.HasLipschitzGrad L (f t) g) :
    g xStar = 0 :=
  hsmooth.grad_eq_zero_of_isMin (h t)

/-- Assumption 3: `normP t` upper-bounds `L t` at every step `t`, and `normP` is uniformly bounded
above (`normP ∈ ℓ_∞`). -/
def IsSmoothnessUpperBound (L normP : ℕ → ℝ) : Prop :=
  (∀ t : ℕ, L t ≤ normP t) ∧ BddAbove (Set.range normP)

/-- Defining predicate for `Optimization.HighOrderTuner.IsSmoothnessUpperBound`. -/
theorem isSmoothnessUpperBound_def (L normP : ℕ → ℝ) :
    IsSmoothnessUpperBound L normP =
      ((∀ t : ℕ, L t ≤ normP t) ∧ BddAbove (Set.range normP)) := rfl

/-- Characterization of `Optimization.HighOrderTuner.IsSmoothnessUpperBound`. -/
@[simp, grind =]
theorem isSmoothnessUpperBound_iff {L normP : ℕ → ℝ} :
    IsSmoothnessUpperBound L normP ↔
      (∀ t : ℕ, L t ≤ normP t) ∧ BddAbove (Set.range normP) := Iff.rfl

namespace IsSmoothnessUpperBound

/-- Pointwise smoothness upper bound `L t ≤ normP t`. -/
theorem le {L normP : ℕ → ℝ} (h : IsSmoothnessUpperBound L normP) (t : ℕ) :
    L t ≤ normP t := h.1 t

/-- Existence of a uniform upper bound `normP t ≤ normPMax` for all `t : ℕ`. -/
theorem exists_upperBound {L normP : ℕ → ℝ} (h : IsSmoothnessUpperBound L normP) :
    ∃ normPMax : ℝ, ∀ t : ℕ, normP t ≤ normPMax := by
  obtain ⟨M, hM⟩ := h.2
  exact ⟨M, fun t ↦ hM (Set.mem_range_self t)⟩

/-- Time-shift invariance of `IsSmoothnessUpperBound` starting at time `T`. -/
theorem shift {L normP : ℕ → ℝ} (h : IsSmoothnessUpperBound L normP) (T : ℕ) :
    IsSmoothnessUpperBound (fun t ↦ L (t + T)) (fun t ↦ normP (t + T)) := by
  obtain ⟨M, hM⟩ := h.exists_upperBound
  exact ⟨fun t ↦ h.1 (t + T), ⟨M, by rintro _ ⟨t, rfl⟩; exact hM (t + T)⟩⟩

end IsSmoothnessUpperBound

end CommonMinimizerAndUpperBound

/-! ### Technical lemmas for convex, smooth, and strongly convex functions -/

section TechnicalLemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First-order convexity condition: for a globally convex differentiable function `f` with
gradient `g`, `f x + ⟪g x, y - x⟫_ℝ ≤ f y` for all `x, y : E`. -/
theorem convexOn_first_order_condition {f : E → ℝ} {g : E → E}
    (hf : ConvexOn ℝ Set.univ f) (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z)
    (x y : E) :
    f x + ⟪g x, y - x⟫_ℝ ≤ f y :=
  hf.add_inner_le_of_hasFDerivAt (hd x) y

/-- Quadratic upper-bound equivalence for convex differentiable functions (`0 ≤ L`, including
`L = 0`): `HasLipschitzGrad L f g` iff `f y ≤ f x + ⟪g x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2`
for all `x, y : E`. -/
theorem hasLipschitzGrad_iff_quad_upper_bound {L : ℝ} {f : E → ℝ} {g : E → E}
    (hL : 0 ≤ L) (hf : ConvexOn ℝ Set.univ f)
    (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z) :
    TauCeti.HasLipschitzGrad L f g ↔
      ∀ x y : E, f y ≤ f x + ⟪g x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2 := by
  refine ⟨fun h x y ↦ h.apply_le_add_inner_add_div_norm_sq x y, fun hub ↦ ⟨hL, hd, fun x y ↦ ?_⟩⟩
  rcases hL.eq_or_lt with rfl | hLpos
  · set w : E := g x - g y
    set v : E := y + w
    have h1 := hub y v
    have h2 := hf.add_inner_le_of_hasFDerivAt (hd x) v
    have h4 := hub x y
    have hvy : v - y = w := by dsimp only [v]; abel
    have hsplit : ⟪g x, v - x⟫_ℝ = ⟪g x, y - x⟫_ℝ + ⟪g x, w⟫_ℝ := by
      rw [← inner_add_right, show (y - x) + w = v - x by dsimp only [v]; abel]
    have hw_sq : ⟪g x, w⟫_ℝ - ⟪g y, w⟫_ℝ = ‖w‖ ^ 2 := by
      rw [← inner_sub_left, real_inner_self_eq_norm_sq]
    rw [hvy] at h1
    rw [hsplit] at h2
    simp only [zero_div, zero_mul, add_zero] at h1 h4
    have hw0 : w = 0 :=
      norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg _)))
    simp [hw0]
  · have hbh := TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound hLpos hf hd hub x y
    have hcs := real_inner_le_norm (g x - g y) (x - y)
    have hsq : ‖g x - g y‖ ^ 2 ≤ (L * ‖x - y‖) * ‖g x - g y‖ := by
      have hmul := mul_le_mul_of_nonneg_left hcs hLpos.le
      nlinarith
    rcases eq_or_ne ‖g x - g y‖ 0 with h0 | hne
    · rw [h0]
      exact mul_nonneg hLpos.le (norm_nonneg _)
    · exact le_of_mul_le_mul_right (by simpa [sq] using hsq)
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne))

/-- Strong gradient monotonicity for `σ`-strongly convex differentiable functions:
`σ * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ`. -/
theorem strongConvexOn_grad_mono {σ : ℝ} {f : E → ℝ} {g : E → E}
    (hf : StrongConvexOn Set.univ σ f)
    (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z) (x y : E) :
    σ * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ :=
  TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hf hd x y

/-- Baillon–Haddad cocoercivity for `L`-smooth convex functions (valid for all `L ≥ 0`, including
`L = 0` via totalized division `1 / 0 = 0`):
`(1 / L) * ‖g x - g y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ`. -/
theorem smoothConvex_cocoercive {L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) (x y : E) :
    (1 / L) * ‖g x - g y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ := by
  rcases hsmooth.nonneg.eq_or_lt with hL0 | hLpos
  · rw [← hL0, div_zero, zero_mul]
    have h1 := hf.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt x) y
    have h2 := hf.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt y) x
    have hin : ⟪g x - g y, x - y⟫_ℝ = -⟪g x, y - x⟫_ℝ - ⟪g y, x - y⟫_ℝ := by
      rw [inner_sub_left, show y - x = -(x - y) by abel, inner_neg_right]
      ring
    linarith
  · have hbh := TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound hLpos hf
      hsmooth.hasFDerivAt hsmooth.apply_le_add_inner_add_div_norm_sq x y
    rw [one_div_mul_eq_div, div_le_iff₀ hLpos]
    linarith

/-- Nesterov cocoercivity for `σ`-strongly convex `L`-smooth functions (`0 ≤ σ`, including
`σ = 0` or `L = 0`):
`(σ * L / (σ + L)) * ‖x - y‖ ^ 2 + (1 / (σ + L)) * ‖g x - g y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ`. -/
theorem strongSmooth_cocoercive {σ L : ℝ} {f : E → ℝ} {g : E → E}
    (hσ : 0 ≤ σ) (hf : StrongConvexOn Set.univ σ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (x y : E) :
    (σ * L / (σ + L)) * ‖x - y‖ ^ 2 + (1 / (σ + L)) * ‖g x - g y‖ ^ 2 ≤
      ⟪g x - g y, x - y⟫_ℝ := by
  have hconv : ConvexOn ℝ Set.univ f := strongConvexOn_zero.1 (hf.mono hσ)
  rcases hσ.eq_or_lt with rfl | hσpos
  · simpa using smoothConvex_cocoercive hconv hsmooth x y
  · rcases hsmooth.nonneg.eq_or_lt with hL0 | hLpos
    · have hlip := hsmooth.lipschitz x y
      rw [← hL0, zero_mul, norm_le_zero_iff] at hlip
      have hmono := strongConvexOn_grad_mono hf hsmooth.hasFDerivAt x y
      rw [hlip, inner_zero_left] at hmono
      rw [hlip]
      simp only [← hL0, mul_zero, zero_div, zero_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_add, inner_zero_left]
      exact (mul_nonneg hσpos.le (sq_nonneg _)).trans hmono
    · exact TauCeti.nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad
        hσpos hLpos hf hsmooth x y

/-- Distance-to-minimizer bounds for `L`-smooth convex functions:
`(1 / (2 * L)) * ‖g x‖ ^ 2 ≤ f x - f xStar` and `f x - f xStar ≤ (L / 2) * ‖x - xStar‖ ^ 2`. -/
theorem smoothConvex_dist_min {L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {xStar : E} (hmin : IsMinOn f Set.univ xStar) (x : E) :
    (1 / (2 * L)) * ‖g x‖ ^ 2 ≤ f x - f xStar ∧ f x - f xStar ≤ (L / 2) * ‖x - xStar‖ ^ 2 := by
  refine ⟨?_, hsmooth.sub_le_half_mul_norm_sub_sq_of_isMin hmin x⟩
  rcases hsmooth.nonneg.eq_or_lt with hL0 | hLpos
  · rw [← hL0, mul_zero, div_zero, zero_mul]
    exact sub_nonneg.2 (hmin (Set.mem_univ x))
  · have hbh := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hLpos hf
      hsmooth.hasFDerivAt hsmooth.apply_le_add_inner_add_div_norm_sq xStar x
    rw [hsmooth.grad_eq_zero_of_isMin hmin, sub_zero, inner_zero_left, sub_zero] at hbh
    exact hbh

/-- Distance-to-minimizer bounds for `σ`-strongly convex functions (`0 < σ`):
`(σ / 2) * ‖x - xStar‖ ^ 2 ≤ f x - f xStar` and `f x - f xStar ≤ (1 / (2 * σ)) * ‖g x‖ ^ 2`. -/
theorem strongConvex_dist_min {σ : ℝ} {f : E → ℝ} {g : E → E}
    (hσ : 0 < σ) (hf : StrongConvexOn Set.univ σ f)
    (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z)
    {xStar : E} (hmin : IsMinOn f Set.univ xStar) (x : E) :
    (σ / 2) * ‖x - xStar‖ ^ 2 ≤ f x - f xStar ∧ f x - f xStar ≤ (1 / (2 * σ)) * ‖g x‖ ^ 2 := by
  refine ⟨hf.half_mul_norm_sub_sq_le_of_isMin hmin x, ?_⟩
  have hle := hf.add_inner_add_half_le_of_hasFDerivAt (hd x) xStar
  have hsq_nonneg : 0 ≤ σ / 2 * ‖(x - xStar) - (1 / σ) • g x‖ ^ 2 :=
    mul_nonneg (div_nonneg hσ.le zero_le_two) (sq_nonneg _)
  have hexp : σ / 2 * ‖(x - xStar) - (1 / σ) • g x‖ ^ 2 =
      σ / 2 * ‖xStar - x‖ ^ 2 + ⟪g x, xStar - x⟫_ℝ + 1 / (2 * σ) * ‖g x‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_of_nonneg (one_div_nonneg.2 hσ.le),
      real_inner_smul_right, real_inner_comm, norm_sub_rev x xStar,
      show xStar - x = -(x - xStar) by abel, inner_neg_right]
    have hσ0 : σ ≠ 0 := hσ.ne'
    field_simp
    ring
  linarith

/-- Bubeck's smooth convex inequality:
`f x - f y ≤ ⟪g x, x - y⟫_ℝ - (1 / (2 * L)) * ‖g x - g y‖ ^ 2`. -/
theorem bubeck_smooth_convex_ineq {L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) (x y : E) :
    f x - f y ≤ ⟪g x, x - y⟫_ℝ - (1 / (2 * L)) * ‖g x - g y‖ ^ 2 := by
  have hin : ⟪g x, x - y⟫_ℝ = -⟪g x, y - x⟫_ℝ := by
    rw [show x - y = -(y - x) by abel, inner_neg_right]
  rcases hsmooth.nonneg.eq_or_lt with hL0 | hLpos
  · rw [← hL0, mul_zero, div_zero, zero_mul, sub_zero]
    linarith [hf.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt x) y]
  · have hbh := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hLpos hf
      hsmooth.hasFDerivAt hsmooth.apply_le_add_inner_add_div_norm_sq x y
    rw [norm_sub_rev (g y) (g x)] at hbh
    linarith

/-- Bubeck's minimizer inequality at a global minimizer `xStar`:
`⟪g x, xStar - x⟫_ℝ ≤ (f xStar - f x) - (1 / (2 * L)) * ‖g x‖ ^ 2`. -/
theorem bubeck_minimizer_ineq {L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {xStar : E} (hmin : IsMinOn f Set.univ xStar) (x : E) :
    ⟪g x, xStar - x⟫_ℝ ≤ (f xStar - f x) - (1 / (2 * L)) * ‖g x‖ ^ 2 := by
  have hb := bubeck_smooth_convex_ineq hf hsmooth x xStar
  rw [hsmooth.grad_eq_zero_of_isMin hmin, sub_zero] at hb
  have hin : ⟪g x, xStar - x⟫_ℝ = -⟪g x, x - xStar⟫_ℝ := by
    rw [show xStar - x = -(x - xStar) by abel, inner_neg_right]
  linarith

/-- Interpolated `λ`-Bubeck inequality at a global minimizer `xStar` (`0 ≤ lam`):
`⟪g x, xStar - x⟫_ℝ ≤ (1 - lam) * (f xStar - f x) - ((1 + lam) / (2 * L)) * ‖g x‖ ^ 2`. -/
theorem bubeck_lambda_ineq {L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {xStar : E} (hmin : IsMinOn f Set.univ xStar) {lam : ℝ} (hlam : 0 ≤ lam) (x : E) :
    ⟪g x, xStar - x⟫_ℝ ≤ (1 - lam) * (f xStar - f x) - ((1 + lam) / (2 * L)) * ‖g x‖ ^ 2 := by
  have hb := bubeck_minimizer_ineq hf hsmooth hmin x
  have hd := (smoothConvex_dist_min hf hsmooth hmin x).1
  have hmul : lam * ((1 / (2 * L)) * ‖g x‖ ^ 2) ≤ lam * (f x - f xStar) :=
    mul_le_mul_of_nonneg_left hd hlam
  have hsplit : (1 - lam) * (f xStar - f x) = (f xStar - f x) + lam * (f x - f xStar) := by ring
  have hcoeff : ((1 + lam) / (2 * L)) * ‖g x‖ ^ 2 =
      (1 / (2 * L)) * ‖g x‖ ^ 2 + lam * ((1 / (2 * L)) * ‖g x‖ ^ 2) := by ring
  linarith

/-- Cleared-denominator `λ`-Bubeck inequality with smoothness upper bound `L ≤ normP` (`0 < normP`,
`0 ≤ lam`, including `L = 0`):
`⟪g x, xStar - x⟫_ℝ ≤ (1 - lam) * (f xStar - f x) - ((1 + lam) / (2 * normP)) * ‖g x‖ ^ 2`. -/
theorem bubeck_lambda_normP_ineq {L normP lam : ℝ} {f : E → ℝ} {g : E → E}
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {xStar : E} (hmin : IsMinOn f Set.univ xStar)
    (hLN : L ≤ normP) (hN : 0 < normP) (hlam : 0 ≤ lam) (x : E) :
    ⟪g x, xStar - x⟫_ℝ ≤
      (1 - lam) * (f xStar - f x) - ((1 + lam) / (2 * normP)) * ‖g x‖ ^ 2 := by
  have hb := bubeck_minimizer_ineq hf (hsmooth.mono hLN) hmin x
  have hsg := hsmooth.norm_grad_sq_le_two_mul_sub_of_isMin hmin x
  have hfx : 0 ≤ f x - f xStar := sub_nonneg.2 (hmin (Set.mem_univ x))
  have hle_N : ‖g x‖ ^ 2 ≤ 2 * normP * (f x - f xStar) :=
    hsg.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLN zero_le_two) hfx)
  have hd : (1 / (2 * normP)) * ‖g x‖ ^ 2 ≤ f x - f xStar := by
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  have hmul : lam * ((1 / (2 * normP)) * ‖g x‖ ^ 2) ≤ lam * (f x - f xStar) :=
    mul_le_mul_of_nonneg_left hd hlam
  have hsplit : (1 - lam) * (f xStar - f x) = (f xStar - f x) + lam * (f x - f xStar) := by ring
  have hcoeff : ((1 + lam) / (2 * normP)) * ‖g x‖ ^ 2 =
      (1 / (2 * normP)) * ‖g x‖ ^ 2 + lam * ((1 / (2 * normP)) * ‖g x‖ ^ 2) := by ring
  linarith

end TechnicalLemmas

/-! ### Shared Lyapunov functions, coefficients, and one-step expansion -/

section LyapunovScalars

/-- Coefficient `c_5 := γ_t ^ 2 + ξ_{t+1} (γ_t - μ_t) ^ 2 - (1 + λ_t) γ_t`. -/
def thm2C5 (γ μ ξ lam : ℕ → ℝ) (t : ℕ) : ℝ :=
  γ t ^ 2 + ξ (t + 1) * (γ t - μ t) ^ 2 - (1 + lam t) * γ t

/-- Defining formula for `Optimization.HighOrderTuner.thm2C5`. -/
theorem thm2C5_def (γ μ ξ lam : ℕ → ℝ) (t : ℕ) :
    thm2C5 γ μ ξ lam t = γ t ^ 2 + ξ (t + 1) * (γ t - μ t) ^ 2 - (1 + lam t) * γ t := rfl

/-- Coefficient `c_6 := 2 (ξ_{t+1} (γ_t - μ_t) + γ_t)`. -/
def thm2C6 (γ μ ξ : ℕ → ℝ) (t : ℕ) : ℝ :=
  2 * (ξ (t + 1) * (γ t - μ t) + γ t)

/-- Defining formula for `Optimization.HighOrderTuner.thm2C6`. -/
theorem thm2C6_def (γ μ ξ : ℕ → ℝ) (t : ℕ) :
    thm2C6 γ μ ξ t = 2 * (ξ (t + 1) * (γ t - μ t) + γ t) := rfl

/-- Coefficient `c_7 := ξ_{t+1} - ξ_t / (1 - β_t) ^ 2`. -/
def thm2C7 (ξ β : ℕ → ℝ) (t : ℕ) : ℝ :=
  ξ (t + 1) - ξ t / (1 - β t) ^ 2

/-- Defining formula for `Optimization.HighOrderTuner.thm2C7`. -/
theorem thm2C7_def (ξ β : ℕ → ℝ) (t : ℕ) :
    thm2C7 ξ β t = ξ (t + 1) - ξ t / (1 - β t) ^ 2 := rfl

/-- Cleared-denominator coefficient `d_7 := ξ_{t+1} (1 - β_t) ^ 2 - ξ_t`. -/
def thm2D7 (ξ β : ℕ → ℝ) (t : ℕ) : ℝ :=
  ξ (t + 1) * (1 - β t) ^ 2 - ξ t

/-- Defining formula for `Optimization.HighOrderTuner.thm2D7`. -/
theorem thm2D7_def (ξ β : ℕ → ℝ) (t : ℕ) :
    thm2D7 ξ β t = ξ (t + 1) * (1 - β t) ^ 2 - ξ t := rfl

/-- Quadratic stability condition `c_5 < 0` and `c_7 - c_6 ^ 2 / (4 c_5) ≤ 0`. -/
def thm2QuadCond (γ μ β ξ lam : ℕ → ℝ) (t : ℕ) : Prop :=
  thm2C5 γ μ ξ lam t < 0 ∧ thm2C7 ξ β t - thm2C6 γ μ ξ t ^ 2 / (4 * thm2C5 γ μ ξ lam t) ≤ 0

/-- Defining predicate for `Optimization.HighOrderTuner.thm2QuadCond`. -/
theorem thm2QuadCond_def (γ μ β ξ lam : ℕ → ℝ) (t : ℕ) :
    thm2QuadCond γ μ β ξ lam t =
      (thm2C5 γ μ ξ lam t < 0 ∧
        thm2C7 ξ β t - thm2C6 γ μ ξ t ^ 2 / (4 * thm2C5 γ μ ξ lam t) ≤ 0) := rfl

/-- Characterization of `Optimization.HighOrderTuner.thm2QuadCond`. -/
@[simp, grind =]
theorem thm2QuadCond_iff {γ μ β ξ lam : ℕ → ℝ} {t : ℕ} :
    thm2QuadCond γ μ β ξ lam t ↔
      thm2C5 γ μ ξ lam t < 0 ∧
        thm2C7 ξ β t - thm2C6 γ μ ξ t ^ 2 / (4 * thm2C5 γ μ ξ lam t) ≤ 0 := Iff.rfl

/-- Strict negativity `c_5 < 0` from `thm2QuadCond`. -/
theorem thm2QuadCond.c5_neg {γ μ β ξ lam : ℕ → ℝ} {t : ℕ}
    (h : thm2QuadCond γ μ β ξ lam t) : thm2C5 γ μ ξ lam t < 0 := h.1

/-- Discriminant inequality `c_7 - c_6 ^ 2 / (4 c_5) ≤ 0` from `thm2QuadCond`. -/
theorem thm2QuadCond.ineq {γ μ β ξ lam : ℕ → ℝ} {t : ℕ}
    (h : thm2QuadCond γ μ β ξ lam t) :
    thm2C7 ξ β t - thm2C6 γ μ ξ t ^ 2 / (4 * thm2C5 γ μ ξ lam t) ≤ 0 := h.2

/-- Cleared-denominator equivalence for `thm2QuadCond` when `c_5 < 0` and `β_t ≠ 1`:
`thm2QuadCond γ μ β ξ lam t ↔ c_6 ^ 2 (1 - β_t) ^ 2 ≤ 4 c_5 d_7`. -/
theorem thm2QuadCond_iff_of_beta_ne_one {γ μ β ξ lam : ℕ → ℝ} {t : ℕ}
    (hc5 : thm2C5 γ μ ξ lam t < 0) (hβ : β t ≠ 1) :
    thm2QuadCond γ μ β ξ lam t ↔
      thm2C6 γ μ ξ t ^ 2 * (1 - β t) ^ 2 ≤ 4 * thm2C5 γ μ ξ lam t * thm2D7 ξ β t := by
  rw [thm2QuadCond_iff, and_iff_right hc5, thm2C7_def, thm2D7_def]
  set c5 := thm2C5 γ μ ξ lam t
  set c6 := thm2C6 γ μ ξ t
  set b := 1 - β t
  have hb0 : b ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb0
  have h4c5 : 4 * c5 < 0 := by linarith
  have hd7_eq : ξ (t + 1) * b ^ 2 - ξ t = (ξ (t + 1) - ξ t / b ^ 2) * b ^ 2 := by
    field_simp
  rw [sub_nonpos, le_div_iff_of_neg h4c5, hd7_eq]
  constructor
  · intro h
    have hmul := mul_le_mul_of_nonneg_right h hb2.le
    linarith
  · intro h
    have hmul : c6 ^ 2 * b ^ 2 ≤ ((ξ (t + 1) - ξ t / b ^ 2) * (4 * c5)) * b ^ 2 := by linarith
    exact le_of_mul_le_mul_right hmul hb2

/-- Cleared-denominator discriminant bound `c_6 ^ 2 (1 - β_t) ^ 2 ≤ 4 c_5 d_7` when `β_t ≠ 1`. -/
theorem thm2QuadCond.four_mul_c5_mul_d7_ge {γ μ β ξ lam : ℕ → ℝ} {t : ℕ}
    (h : thm2QuadCond γ μ β ξ lam t) (hβ : β t ≠ 1) :
    thm2C6 γ μ ξ t ^ 2 * (1 - β t) ^ 2 ≤ 4 * thm2C5 γ μ ξ lam t * thm2D7 ξ β t :=
  (thm2QuadCond_iff_of_beta_ne_one h.c5_neg hβ).1 h

/-- Whenever `0 < ξ_{t+1}`, `thm2QuadCond` forces `β_t ≠ 1`. -/
theorem thm2QuadCond.beta_ne_one {γ μ β ξ lam : ℕ → ℝ} {t : ℕ}
    (h : thm2QuadCond γ μ β ξ lam t) (hξ : 0 < ξ (t + 1)) : β t ≠ 1 := by
  intro hβ
  have hineq := h.ineq
  rw [thm2C7_def, hβ, sub_self, zero_pow two_ne_zero, div_zero, sub_zero] at hineq
  have hden : 4 * thm2C5 γ μ ξ lam t < 0 := by linarith [h.c5_neg]
  have hdiv : thm2C6 γ μ ξ t ^ 2 / (4 * thm2C5 γ μ ξ lam t) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hden.le
  linarith

/-- Strong-convexity step ratio `ρ_t := (μ_t / 2) * (σ_t / normP_t)`. -/
def prop2Rho (μ σ normP : ℕ → ℝ) (t : ℕ) : ℝ :=
  (μ t / 2) * (σ t / normP t)

/-- Defining formula for `Optimization.HighOrderTuner.prop2Rho`. -/
theorem prop2Rho_def (μ σ normP : ℕ → ℝ) (t : ℕ) :
    prop2Rho μ σ normP t = (μ t / 2) * (σ t / normP t) := rfl

/-- Nonnegativity of `prop2Rho` when `0 ≤ μ t`, `0 ≤ σ t`, and `0 ≤ normP t`. -/
theorem prop2Rho_nonneg {μ σ normP : ℕ → ℝ} {t : ℕ}
    (hμ : 0 ≤ μ t) (hσ : 0 ≤ σ t) (hN : 0 ≤ normP t) :
    0 ≤ prop2Rho μ σ normP t :=
  mul_nonneg (div_nonneg hμ zero_le_two) (div_nonneg hσ hN)

/-- Positivity of `prop2Rho` when `0 < μ t`, `0 < σ t`, and `0 < normP t`. -/
theorem prop2Rho_pos {μ σ normP : ℕ → ℝ} {t : ℕ}
    (hμ : 0 < μ t) (hσ : 0 < σ t) (hN : 0 < normP t) :
    0 < prop2Rho μ σ normP t :=
  mul_pos (div_pos hμ zero_lt_two) (div_pos hσ hN)

/-- Exponential contraction rate `ω_t` for strongly convex High-Order Tuner dynamics. -/
def prop2Omega (μ β ν σ normP : ℕ → ℝ) (t : ℕ) : ℝ :=
  min ((1 - ν t) * (1 - (1 - β t) ^ 2))
    ((prop2Rho μ σ normP t * ν t * (1 - (1 - β t) ^ 2)) /
      (prop2Rho μ σ normP t * (1 - β t) ^ 2 + ν t * (1 - (1 - β t) ^ 2)))

/-- Defining formula for `Optimization.HighOrderTuner.prop2Omega`. -/
theorem prop2Omega_def (μ β ν σ normP : ℕ → ℝ) (t : ℕ) :
    prop2Omega μ β ν σ normP t =
      min ((1 - ν t) * (1 - (1 - β t) ^ 2))
        ((prop2Rho μ σ normP t * ν t * (1 - (1 - β t) ^ 2)) /
          (prop2Rho μ σ normP t * (1 - β t) ^ 2 + ν t * (1 - (1 - β t) ^ 2))) := rfl

/-- Nonnegativity of `prop2Omega` under `β_t ∈ [0, 1]`, `ν_t ∈ [0, 1]`, and `0 ≤ μ_t, σ_t, normP_t`.
-/
theorem prop2Omega_nonneg {μ β ν σ normP : ℕ → ℝ} {t : ℕ}
    (hβ : β t ∈ Set.Icc (0 : ℝ) 1) (hν : ν t ∈ Set.Icc (0 : ℝ) 1)
    (hμ : 0 ≤ μ t) (hσ : 0 ≤ σ t) (hN : 0 ≤ normP t) :
    0 ≤ prop2Omega μ β ν σ normP t := by
  have h1β0 : 0 ≤ 1 - β t := sub_nonneg.2 hβ.2
  have h1β1 : 1 - β t ≤ 1 := sub_le_self 1 hβ.1
  have hsq1 : (1 - β t) ^ 2 ≤ 1 := by nlinarith
  have h1m : 0 ≤ 1 - (1 - β t) ^ 2 := sub_nonneg.2 hsq1
  have h1ν : 0 ≤ 1 - ν t := sub_nonneg.2 hν.2
  have hρ : 0 ≤ prop2Rho μ σ normP t := prop2Rho_nonneg hμ hσ hN
  rw [prop2Omega_def]
  exact le_min (mul_nonneg h1ν h1m)
    (div_nonneg (mul_nonneg (mul_nonneg hρ hν.1) h1m)
      (add_nonneg (mul_nonneg hρ (sq_nonneg _)) (mul_nonneg hν.1 h1m)))

/-- Upper bound `prop2Omega ≤ 1` whenever `β_t ∈ [0, 1]` and `ν_t ∈ [0, 1]`. -/
theorem prop2Omega_le_one (μ : ℕ → ℝ) {β ν : ℕ → ℝ} (σ normP : ℕ → ℝ) {t : ℕ}
    (hβ : β t ∈ Set.Icc (0 : ℝ) 1) (hν : ν t ∈ Set.Icc (0 : ℝ) 1) :
    prop2Omega μ β ν σ normP t ≤ 1 := by
  have h1β0 : 0 ≤ 1 - β t := sub_nonneg.2 hβ.2
  have h1β1 : 1 - β t ≤ 1 := sub_le_self 1 hβ.1
  have hsq1 : (1 - β t) ^ 2 ≤ 1 := by nlinarith
  have h1m0 : 0 ≤ 1 - (1 - β t) ^ 2 := sub_nonneg.2 hsq1
  have h1m1 : 1 - (1 - β t) ^ 2 ≤ 1 := sub_le_self 1 (sq_nonneg _)
  have h1ν1 : 1 - ν t ≤ 1 := sub_le_self 1 hν.1
  rw [prop2Omega_def]
  refine (min_le_left _ _).trans ((mul_le_mul_of_nonneg_right h1ν1 h1m0).trans ?_)
  simpa using h1m1

/-- Strict positivity `0 < prop2Omega` when `β_t ∈ (0, 1]`, `ν_t ∈ (0, 1)`, and
`0 < μ_t, σ_t, normP_t`. -/
theorem prop2Omega_pos_of_pos {μ β ν σ normP : ℕ → ℝ} {t : ℕ}
    (hβ0 : 0 < β t) (hβ1 : β t ≤ 1) (hν0 : 0 < ν t) (hν1 : ν t < 1)
    (hμ : 0 < μ t) (hσ : 0 < σ t) (hN : 0 < normP t) :
    0 < prop2Omega μ β ν σ normP t := by
  have h1β0 : 0 ≤ 1 - β t := sub_nonneg.2 hβ1
  have h1β1 : 1 - β t < 1 := sub_lt_self 1 hβ0
  have hsq1 : (1 - β t) ^ 2 < 1 := by nlinarith
  have h1m : 0 < 1 - (1 - β t) ^ 2 := sub_pos.2 hsq1
  have h1ν : 0 < 1 - ν t := sub_pos.2 hν1
  have hρ : 0 < prop2Rho μ σ normP t := prop2Rho_pos hμ hσ hN
  have hden : 0 < prop2Rho μ σ normP t * (1 - β t) ^ 2 + ν t * (1 - (1 - β t) ^ 2) :=
    add_pos_of_nonneg_of_pos (mul_nonneg hρ.le (sq_nonneg _)) (mul_pos hν0 h1m)
  rw [prop2Omega_def]
  exact lt_min (mul_pos h1ν h1m) (div_pos (mul_pos (mul_pos hρ hν0) h1m) hden)

end LyapunovScalars

section LyapunovNormed

variable {E : Type*} [NormedAddCommGroup E]

/-- Primary Lyapunov candidate `V_t = ‖z_t - xStar‖ ^ 2 + ‖y_t - z_t‖ ^ 2`. -/
def lyapV (xStar : E) (y z : ℕ → E) (t : ℕ) : ℝ :=
  ‖z t - xStar‖ ^ 2 + ‖y t - z t‖ ^ 2

/-- Defining formula for `Optimization.HighOrderTuner.lyapV`. -/
theorem lyapV_def (xStar : E) (y z : ℕ → E) (t : ℕ) :
    lyapV xStar y z t = ‖z t - xStar‖ ^ 2 + ‖y t - z t‖ ^ 2 := rfl

/-- Nonnegativity of `lyapV xStar y z t`. -/
theorem lyapV_nonneg (xStar : E) (y z : ℕ → E) (t : ℕ) :
    0 ≤ lyapV xStar y z t :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Time-shift identity for `lyapV` starting at time `T`. -/
@[simp]
theorem lyapV_shift (xStar : E) (y z : ℕ → E) (T t : ℕ) :
    lyapV xStar (fun s ↦ y (s + T)) (fun s ↦ z (s + T)) t = lyapV xStar y z (t + T) := rfl

/-- Weighted Lyapunov candidate `W_t = ‖z_t - xStar‖ ^ 2 + ξ_t ‖y_t - z_t‖ ^ 2`. -/
def lyapW (ξ : ℕ → ℝ) (xStar : E) (y z : ℕ → E) (t : ℕ) : ℝ :=
  ‖z t - xStar‖ ^ 2 + ξ t * ‖y t - z t‖ ^ 2

/-- Defining formula for `Optimization.HighOrderTuner.lyapW`. -/
theorem lyapW_def (ξ : ℕ → ℝ) (xStar : E) (y z : ℕ → E) (t : ℕ) :
    lyapW ξ xStar y z t = ‖z t - xStar‖ ^ 2 + ξ t * ‖y t - z t‖ ^ 2 := rfl

/-- Specialization `W_t = V_t` when `ξ_t = 1` for all `t`. -/
@[simp, grind =]
theorem lyapW_one_eq_lyapV (xStar : E) (y z : ℕ → E) (t : ℕ) :
    lyapW (fun _ ↦ 1) xStar y z t = lyapV xStar y z t := by
  simp [lyapW_def, lyapV_def]

/-- Nonnegativity of `lyapW ξ xStar y z t` when `0 ≤ ξ t`. -/
theorem lyapW_nonneg {ξ : ℕ → ℝ} (xStar : E) (y z : ℕ → E) {t : ℕ} (hξ : 0 ≤ ξ t) :
    0 ≤ lyapW ξ xStar y z t :=
  add_nonneg (sq_nonneg _) (mul_nonneg hξ (sq_nonneg _))

/-- Time-shift identity for `lyapW` starting at time `T`. -/
@[simp]
theorem lyapW_shift (ξ : ℕ → ℝ) (xStar : E) (y z : ℕ → E) (T t : ℕ) :
    lyapW (fun s ↦ ξ (s + T)) xStar (fun s ↦ y (s + T)) (fun s ↦ z (s + T)) t =
      lyapW ξ xStar y z (t + T) := rfl

end LyapunovNormed

section LyapunovSpaces

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Bounding `‖x_t - xStar‖ ^ 2 ≤ 2 * V_t` when `x_t = β_t z_t + (1 - β_t) y_t` and
`β_t ∈ [0, 1]`. -/
theorem norm_x_sub_sq_le_two_mul_lyapV {β : ℕ → ℝ} {x y z : ℕ → E} {xStar : E} {t : ℕ}
    (hx : x t = β t • z t + (1 - β t) • y t) (hβ : β t ∈ Set.Icc (0 : ℝ) 1) :
    ‖x t - xStar‖ ^ 2 ≤ 2 * lyapV xStar y z t := by
  have hdecomp : x t - xStar = (z t - xStar) + (1 - β t) • (y t - z t) := by
    rw [hx]
    module
  have hpara : ‖(z t - xStar) + (1 - β t) • (y t - z t)‖ ^ 2 ≤
      2 * ‖z t - xStar‖ ^ 2 + 2 * ‖(1 - β t) • (y t - z t)‖ ^ 2 := by
    have h1 := norm_add_sq_real (z t - xStar) ((1 - β t) • (y t - z t))
    have h2 := norm_sub_sq_real (z t - xStar) ((1 - β t) • (y t - z t))
    linarith [sq_nonneg ‖(z t - xStar) - (1 - β t) • (y t - z t)‖]
  have h1β_nonneg : 0 ≤ 1 - β t := sub_nonneg.2 hβ.2
  have h1β_le : 1 - β t ≤ 1 := sub_le_self 1 hβ.1
  have hsq_le : (1 - β t) ^ 2 ≤ 1 := by nlinarith
  have hsmul : ‖(1 - β t) • (y t - z t)‖ ^ 2 ≤ ‖y t - z t‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg h1β_nonneg, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) hsq_le
  rw [hdecomp, lyapV_def]
  linarith

/-- Completing-the-square quadratic form bound on a real inner product space: if `A < 0` and
`B ^ 2 ≤ 4 * A * C`, then `A * ‖a‖ ^ 2 + B * ⟪a, u⟫_ℝ + C * ‖u‖ ^ 2 ≤ 0` for all `a, u : E`. -/
theorem quadForm_nonpos_of_four_mul_le {A B C : ℝ} (hA : A < 0) (hdisc : B ^ 2 ≤ 4 * A * C)
    (a u : E) :
    A * ‖a‖ ^ 2 + B * ⟪a, u⟫_ℝ + C * ‖u‖ ^ 2 ≤ 0 := by
  have hsq : 0 ≤ ‖(2 * A) • a + B • u‖ ^ 2 := sq_nonneg _
  have hrem : 0 ≤ (4 * A * C - B ^ 2) * ‖u‖ ^ 2 :=
    mul_nonneg (sub_nonneg.2 hdisc) (sq_nonneg _)
  have hid : ‖(2 * A) • a + B • u‖ ^ 2 + (4 * A * C - B ^ 2) * ‖u‖ ^ 2 =
      4 * A * (A * ‖a‖ ^ 2 + B * ⟪a, u⟫_ℝ + C * ‖u‖ ^ 2) := by
    rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring
  have h4A_pos : 0 < -(4 * A) := by linarith
  have hprod : 0 ≤ -(4 * A) * -(A * ‖a‖ ^ 2 + B * ⟪a, u⟫_ℝ + C * ‖u‖ ^ 2) := by
    linarith
  linarith [nonneg_of_mul_nonneg_right hprod h4A_pos]

/-- Degenerate-inclusive completing-the-square quadratic form bound: if `A ≤ 0`, `C ≤ 0`, and
`B ^ 2 ≤ 4 * A * C`, then `A * ‖a‖ ^ 2 + B * ⟪a, u⟫_ℝ + C * ‖u‖ ^ 2 ≤ 0` for all `a, u : E`. -/
theorem quadForm_nonpos_of_nonpos {A B C : ℝ} (hA : A ≤ 0) (hC : C ≤ 0)
    (hdisc : B ^ 2 ≤ 4 * A * C) (a u : E) :
    A * ‖a‖ ^ 2 + B * ⟪a, u⟫_ℝ + C * ‖u‖ ^ 2 ≤ 0 := by
  rcases hA.eq_or_lt with rfl | hAlt
  · have hB : B = 0 := sq_eq_zero_iff.1 (le_antisymm (by simpa using hdisc) (sq_nonneg B))
    simp only [hB, zero_mul, zero_add]
    exact mul_nonpos_of_nonpos_of_nonneg hC (sq_nonneg _)
  · exact quadForm_nonpos_of_four_mul_le hAlt hdisc a u

/-- Unified one-step expansion and upper bound for `lyapW ξ xStar y z (t + 1) - lyapW ξ xStar y z t`
along a High-Order Tuner step at time `t`. -/
theorem lyapW_succ_sub_lyapW_le {f : ℕ → E → ℝ} {g : ℕ → E → E}
    {L γ μ β normP ξ lam : ℕ → ℝ} {x y z : ℕ → E} {xStar : E} {t : ℕ}
    (hf : ConvexOn ℝ Set.univ (f t)) (hsmooth : TauCeti.HasLipschitzGrad (L t) (f t) (g t))
    (hmin : IsMinOn (f t) Set.univ xStar) (hLN : L t ≤ normP t) (hN : 0 < normP t)
    (hγ : 0 ≤ γ t) (hlam : 0 ≤ lam t)
    (hx : x t = β t • z t + (1 - β t) • y t)
    (hy : y (t + 1) = x t - (μ t / normP t) • g t (x t))
    (hz : z (t + 1) = z t - (γ t / normP t) • g t (x t)) :
    lyapW ξ xStar y z (t + 1) - lyapW ξ xStar y z t ≤
      thm2C5 γ μ ξ lam t * ‖(1 / normP t) • g t (x t)‖ ^ 2 +
        (thm2C6 γ μ ξ t * (1 - β t)) * ⟪(1 / normP t) • g t (x t), y t - z t⟫_ℝ +
        thm2D7 ξ β t * ‖y t - z t‖ ^ 2 +
        2 * (1 - lam t) * γ t / normP t * (f t xStar - f t (x t)) := by
  set a : E := (1 / normP t) • g t (x t)
  set u : E := y t - z t
  set w : E := z t - xStar
  have hμ_smul : (μ t / normP t) • g t (x t) = μ t • a := by
    dsimp only [a]
    rw [smul_smul, mul_one_div]
  have hγ_smul : (γ t / normP t) • g t (x t) = γ t • a := by
    dsimp only [a]
    rw [smul_smul, mul_one_div]
  have hxz : x t - z t = (1 - β t) • u := by
    dsimp only [u]
    rw [hx]
    module
  have hz_succ : z (t + 1) - xStar = w - γ t • a := by
    dsimp only [w]
    rw [hz, hγ_smul]
    abel
  have hyz_succ : y (t + 1) - z (t + 1) = (1 - β t) • u + (γ t - μ t) • a := by
    dsimp only [u]
    rw [hy, hz, hμ_smul, hγ_smul, hx]
    module
  have hnorm_z : ‖z (t + 1) - xStar‖ ^ 2 =
      ‖w‖ ^ 2 - 2 * γ t * ⟪a, w⟫_ℝ + γ t ^ 2 * ‖a‖ ^ 2 := by
    rw [hz_succ, norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right, real_inner_comm w a]
    ring
  have hnorm_yz : ‖y (t + 1) - z (t + 1)‖ ^ 2 =
      (1 - β t) ^ 2 * ‖u‖ ^ 2 + 2 * (γ t - μ t) * (1 - β t) * ⟪a, u⟫_ℝ +
        (γ t - μ t) ^ 2 * ‖a‖ ^ 2 := by
    rw [hyz_succ, norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm u a]
    ring
  have hw_decomp : w = -(1 - β t) • u - (xStar - x t) := by
    dsimp only [w]
    rw [neg_smul, ← hxz]
    abel
  have hin_aw : -2 * γ t * ⟪a, w⟫_ℝ =
      2 * γ t * (1 - β t) * ⟪a, u⟫_ℝ + (2 * γ t / normP t) * ⟪g t (x t), xStar - x t⟫_ℝ := by
    rw [hw_decomp, inner_sub_right, real_inner_smul_right]
    have hin_ax : ⟪a, xStar - x t⟫_ℝ = (1 / normP t) * ⟪g t (x t), xStar - x t⟫_ℝ := by
      dsimp only [a]
      rw [real_inner_smul_left]
    rw [hin_ax]
    ring
  have hbubeck := bubeck_lambda_normP_ineq hf hsmooth hmin hLN hN hlam (x t)
  have h2γN_nonneg : 0 ≤ 2 * γ t / normP t := div_nonneg (mul_nonneg zero_le_two hγ) hN.le
  have hmul_bubeck := mul_le_mul_of_nonneg_left hbubeck h2γN_nonneg
  have hnorm_a_sq : ‖a‖ ^ 2 = (1 / normP t) ^ 2 * ‖g t (x t)‖ ^ 2 := by
    dsimp only [a]
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hN.le), mul_pow]
  have hN0 : normP t ≠ 0 := hN.ne'
  have hterm1 : (2 * γ t / normP t) * ((1 - lam t) * (f t xStar - f t (x t))) =
      2 * (1 - lam t) * γ t / normP t * (f t xStar - f t (x t)) := by
    ring
  have hterm2 : (2 * γ t / normP t) * (((1 + lam t) / (2 * normP t)) * ‖g t (x t)‖ ^ 2) =
      (1 + lam t) * γ t * ‖a‖ ^ 2 := by
    rw [hnorm_a_sq]
    field_simp
  have hW1 : lyapW ξ xStar y z (t + 1) =
      ‖w‖ ^ 2 + 2 * γ t * (1 - β t) * ⟪a, u⟫_ℝ +
        (2 * γ t / normP t) * ⟪g t (x t), xStar - x t⟫_ℝ + γ t ^ 2 * ‖a‖ ^ 2 +
        (ξ (t + 1) * (1 - β t) ^ 2 * ‖u‖ ^ 2 +
          2 * ξ (t + 1) * (γ t - μ t) * (1 - β t) * ⟪a, u⟫_ℝ +
          ξ (t + 1) * (γ t - μ t) ^ 2 * ‖a‖ ^ 2) := by
    rw [lyapW_def, hnorm_z, hnorm_yz]
    dsimp only [w, u]
    linear_combination hin_aw
  rw [hW1, lyapW_def, thm2C5_def, thm2C6_def, thm2D7_def]
  dsimp only [w, u]
  linarith [hmul_bubeck, hterm1, hterm2]

/-- One-step expansion and upper bound for `lyapW ξ xStar y z (t + 1) - lyapW ξ xStar y z t`
from `IsHighOrderTuner`. -/
theorem IsHighOrderTuner.lyapW_succ_sub_lyapW_le {f : ℕ → E → ℝ} {g : ℕ → E → E}
    {L γ μ β normP ξ lam : ℕ → ℝ} {x y z : ℕ → E} {xStar : E}
    (hht : IsHighOrderTuner g γ μ β normP x y z) {t : ℕ}
    (hf : ConvexOn ℝ Set.univ (f t)) (hsmooth : TauCeti.HasLipschitzGrad (L t) (f t) (g t))
    (hmin : IsMinOn (f t) Set.univ xStar) (hLN : L t ≤ normP t) (hN : 0 < normP t)
    (hγ : 0 ≤ γ t) (hlam : 0 ≤ lam t) :
    lyapW ξ xStar y z (t + 1) - lyapW ξ xStar y z t ≤
      thm2C5 γ μ ξ lam t * ‖(1 / normP t) • g t (x t)‖ ^ 2 +
        (thm2C6 γ μ ξ t * (1 - β t)) * ⟪(1 / normP t) • g t (x t), y t - z t⟫_ℝ +
        thm2D7 ξ β t * ‖y t - z t‖ ^ 2 +
        2 * (1 - lam t) * γ t / normP t * (f t xStar - f t (x t)) :=
  Papers.arxiv_2405_13765.lyapW_succ_sub_lyapW_le hf hsmooth hmin hLN hN hγ hlam
    (hht.x_eq t) (hht.y_succ t) (hht.z_succ t)

end LyapunovSpaces

end Papers.arxiv_2405_13765
