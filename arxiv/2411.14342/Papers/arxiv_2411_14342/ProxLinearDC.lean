module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao Yao, Qihang Lin, and Tianbao Yang,
   "A Note on Complexity for Two Classes of Structured Non-Smooth Non-Convex Compositional
   Optimization", arXiv:2411.14342 (v1), https://arxiv.org/abs/2411.14342. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2411_14342.WeakConvexProximal

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Prox-Linear Approximate Gradient Method for Compositional DC Optimization

Formalizes the prox-linear subproblem, one-step proximal contraction, and iteration complexity of
the Prox-Linear Approximate Gradient Method (PAGM) in Section 5 of Yao, Lin, and Yang
(`arXiv:2411.14342v1`) for compositional difference-of-convex (DC) optimization
`min_x (h₂(g₂(x)) - h₁(g₁(x)))`, building on the weak-convexity, nearly-criticality, and DC
Moreau-envelope API in `Papers.arxiv_2411_14342.WeakConvexProximal`.

## Main declarations

- `Papers.arxiv_2411_14342.linearizedComp` and
  `Papers.arxiv_2411_14342.abs_comp_sub_linearizedComp_le`: linearized composite model and
  quadratic Taylor approximation bound (`\ref{lemma:linear}`).
- `Papers.arxiv_2411_14342.pagmSubproblemObj`,
  `Papers.arxiv_2411_14342.pagmSubproblemObj_strongConvex_of_isMinOn`, and
  `Papers.arxiv_2411_14342.existsUnique_isMinOn_pagmSubproblemObj`: prox-linear subproblem
  objective, `(1 / t)`-strong convexity, and unique solvability (`\ref{alg:plm}`).
- `Papers.arxiv_2411_14342.IsPAGMIterates`, `Papers.arxiv_2411_14342.exists_pagmIterates`,
  and `Papers.arxiv_2411_14342.pagm_prox_contraction`: PAGM iterate trajectory and one-step
  contraction toward `x_i^*(z^k)` (`\ref{proposition}`).
- `Papers.arxiv_2411_14342.pagm_stochastic_nearly_critical` and
  `Papers.arxiv_2411_14342.pagm_stochastic_nearly_critical_of_two_lt_inv_mu`: Lyapunov
  convergence and `O(ε⁻²)` complexity of PAGM (`Theorem 5.8`).

## Source correspondence

Anchored to Yao Yao, Qihang Lin, and Tianbao Yang, *A Note on Complexity for Two Classes of
Structured Non-Smooth Non-Convex Compositional Optimization*, `arXiv:2411.14342v1`, Section 5
(`Algorithm and convergence analysis`, lines 531–839):

- Lemma `\ref{lemma:linear}`, Algorithm `\ref{alg:plm}`, & Proposition `\ref{proposition}`
  (lines 538–682): `linearizedComp`, `abs_comp_sub_linearizedComp_le`, `pagmSubproblemObj`,
  `existsUnique_isMinOn_pagmSubproblemObj`, `IsPAGMIterates`, `exists_pagmIterates`,
  `pagm_prox_contraction`.
- Theorem 5.8 (lines 685–839): `pagm_stochastic_nearly_critical`,
  `pagm_stochastic_nearly_critical_of_two_lt_inv_mu`.

## Formalization Notes

In `arXiv:2411.14342v1` Section 5 (Theorem 5.8, lines 686–819), squaring `σ = (μ * c)⁻¹`
yields `σ ^ 2 = (μ * c)⁻²` (rather than `σ` in lines 729–745), giving the step-size bound
`γ ≤ √(t ^ 3 * c ^ 5 * μ ^ 4 / (48 * (1 - t ^ 2 * c ^ 2)))`, and multiplying `(32 * μ ^ 2 / γ) * C`
by `4` gives `128 * μ ^ 2 * C / γ` (rather than `96 * μ ^ 2 * C / γ` in line 819).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2411_14342

/-! ### 1. Linearized Composite Subproblem and PAGM Contraction
(`\ref{lemma:linear}`, `\ref{proposition}`) -/

section PAGMSubproblem

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Linearized composite model `f_i(z, y) = h(g(y) + fderiv ℝ g y (z - y))`
(Lemma `\ref{lemma:linear}`). -/
@[expose] noncomputable def linearizedComp (h : F → ℝ) (g : E → F) (z y : E) : ℝ :=
  h (g y + fderiv ℝ g y (z - y))

/-- Definitional unfolding of `linearizedComp`. -/
theorem linearizedComp_def (h : F → ℝ) (g : E → F) (z y : E) :
    linearizedComp h g z y = h (g y + fderiv ℝ g y (z - y)) := rfl

@[simp, grind =]
theorem linearizedComp_apply (h : F → ℝ) (g : E → F) (z y : E) :
    linearizedComp h g z y = h (g y + fderiv ℝ g y (z - y)) := rfl

/-- **Linearization approximation bound (`\ref{lemma:linear}`)**:
`|h (g z) - linearizedComp h g z y| ≤ ((L * β) / 2) * ‖z - y‖ ^ 2`. -/
theorem abs_comp_sub_linearizedComp_le {h : F → ℝ} {g : E → F} {L β : ℝ}
    (hL : 0 ≤ L) (hh_lip : ∀ y₁ y₂, |h y₁ - h y₂| ≤ L * ‖y₁ - y₂‖)
    (hg_c1 : ContDiff ℝ 1 g) (hβ : 0 ≤ β)
    (hg_jac : ∀ x₁ x₂, ‖fderiv ℝ g x₁ - fderiv ℝ g x₂‖ ≤ β * ‖x₁ - x₂‖)
    (z y : E) :
    |h (g z) - linearizedComp h g z y| ≤ ((L * β) / 2) * ‖z - y‖ ^ 2 := by
  calc |h (g z) - linearizedComp h g z y|
      ≤ L * ‖g z - (g y + fderiv ℝ g y (z - y))‖ := hh_lip _ _
    _ = L * ‖g z - g y - fderiv ℝ g y (z - y)‖ := by rw [sub_add_eq_sub_sub]
    _ ≤ L * ((β / 2) * ‖z - y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (norm_sub_fderiv_le_half_mul_norm_sq hg_c1 hβ hg_jac z y) hL
    _ = ((L * β) / 2) * ‖z - y‖ ^ 2 := by ring

/-- Prox-linear subproblem objective `F_t(xBar; x)` in Algorithm `\ref{alg:plm}`. -/
@[expose] noncomputable def pagmSubproblemObj (h : F → ℝ) (g : E → F) (μ t : ℝ)
    (xBar z x : E) : ℝ :=
  linearizedComp h g x xBar + (1 / μ) * ⟪xBar - z, x - xBar⟫_ℝ + (1 / (2 * t)) * ‖x - xBar‖ ^ 2

/-- Definitional unfolding of `pagmSubproblemObj`. -/
theorem pagmSubproblemObj_def (h : F → ℝ) (g : E → F) (μ t : ℝ) (xBar z x : E) :
    pagmSubproblemObj h g μ t xBar z x =
      linearizedComp h g x xBar + (1 / μ) * ⟪xBar - z, x - xBar⟫_ℝ +
        (1 / (2 * t)) * ‖x - xBar‖ ^ 2 := rfl

@[simp, grind =]
theorem pagmSubproblemObj_apply (h : F → ℝ) (g : E → F) (μ t : ℝ) (xBar z x : E) :
    pagmSubproblemObj h g μ t xBar z x =
      linearizedComp h g x xBar + (1 / μ) * ⟪xBar - z, x - xBar⟫_ℝ +
        (1 / (2 * t)) * ‖x - xBar‖ ^ 2 := rfl

private lemma convexOn_pagmSubproblemBase {h : F → ℝ} (hh_conv : ConvexOn ℝ Set.univ h)
    (g : E → F) (μ : ℝ) (xBar z : E) :
    ConvexOn ℝ Set.univ
      (fun x ↦ linearizedComp h g x xBar + (1 / μ) * ⟪xBar - z, x - xBar⟫_ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [linearizedComp_apply]
  have hxbar : (a • x + b • y) - xBar = a • (x - xBar) + b • (y - xBar) := by
    calc (a • x + b • y) - xBar = (a • x + b • y) - (a + b) • xBar := by rw [hab, one_smul]
      _ = a • (x - xBar) + b • (y - xBar) := by module
  have haff : g xBar + fderiv ℝ g xBar ((a • x + b • y) - xBar) =
      a • (g xBar + fderiv ℝ g xBar (x - xBar)) +
        b • (g xBar + fderiv ℝ g xBar (y - xBar)) := by
    have hgx : g xBar = a • g xBar + b • g xBar := by rw [← add_smul, hab, one_smul]
    rw [hxbar, map_add, map_smul, map_smul]
    conv_lhs => rw [hgx]
    module
  have hh_ineq := hh_conv.2
    (x := g xBar + fderiv ℝ g xBar (x - xBar))
    (y := g xBar + fderiv ℝ g xBar (y - xBar))
    (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  rw [← haff] at hh_ineq
  simp only [smul_eq_mul] at hh_ineq ⊢
  have hlin : (1 / μ) * ⟪xBar - z, (a • x + b • y) - xBar⟫_ℝ =
      a * ((1 / μ) * ⟪xBar - z, x - xBar⟫_ℝ) +
        b * ((1 / μ) * ⟪xBar - z, y - xBar⟫_ℝ) := by
    rw [hxbar, inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring
  linarith only [hh_ineq, hlin]

/-- `(1 / t)`-strong-convexity quadratic growth of `pagmSubproblemObj h g μ t xBar z` around any
global minimizer `xF`. -/
theorem pagmSubproblemObj_strongConvex_of_isMinOn {h : F → ℝ} (hh_conv : ConvexOn ℝ Set.univ h)
    {g : E → F} {μ t : ℝ} (ht : 0 < t) {xBar z xF : E}
    (hmin : IsMinOn (pagmSubproblemObj h g μ t xBar z) Set.univ xF) (x : E) :
    pagmSubproblemObj h g μ t xBar z xF + (1 / (2 * t)) * ‖x - xF‖ ^ 2 ≤
      pagmSubproblemObj h g μ t xBar z x := by
  have hid : ∀ w : E, pagmSubproblemObj h g μ t xBar z w =
      (linearizedComp h g w xBar + (1 / μ) * ⟪xBar - z, w - xBar⟫_ℝ) +
        ((1 / t) / 2) * ‖w - xBar‖ ^ 2 := fun w ↦ by simp only [pagmSubproblemObj_apply]; ring
  have hg := convexOn_add_half_norm_sq_growth (convexOn_pagmSubproblemBase hh_conv g μ xBar z)
    (one_div_pos.2 ht) (fun y ↦ by simpa only [hid] using isMinOn_univ_iff.1 hmin y) x
  rw [hid xF, hid x]
  linarith only [hg, show ((1 / t) / 2) * ‖x - xF‖ ^ 2 = (1 / (2 * t)) * ‖x - xF‖ ^ 2 by ring]

/-- Existence and uniqueness of a global minimizer of `pagmSubproblemObj h g μ t xBar z` on a
finite-dimensional real inner product space `E` when `h` is convex and continuous and `0 < t`. -/
theorem existsUnique_isMinOn_pagmSubproblemObj [FiniteDimensional ℝ E] {h : F → ℝ}
    (hh_conv : ConvexOn ℝ Set.univ h) (hh_cont : Continuous h)
    {g : E → F} {μ t : ℝ} (ht : 0 < t) (xBar z : E) :
    ∃! xF : E, IsMinOn (pagmSubproblemObj h g μ t xBar z) Set.univ xF := by
  let ψ : E → ℝ := fun w ↦ linearizedComp h g w xBar + (1 / μ) * ⟪xBar - z, w - xBar⟫_ℝ
  have hψ_conv := convexOn_pagmSubproblemBase hh_conv g μ xBar z
  have hψ_cont : Continuous ψ :=
    (hh_cont.comp (continuous_const.add
      ((fderiv ℝ g xBar).continuous.comp (continuous_id.sub continuous_const)))).add
      (continuous_const.mul (continuous_const.inner (continuous_id.sub continuous_const)))
  have hΦ_cont : Continuous (pagmSubproblemObj h g μ t xBar z) :=
    hψ_cont.add (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  obtain ⟨v, hv⟩ := NonsmoothOptimization.nonempty_clarkeGradSet_of_isLocallyLipschitzAt
    (VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt hψ_conv
      (x := xBar) hψ_cont.continuousAt)
  rw [NonsmoothOptimization.clarkeGradSet_eq_subdifferential_of_convexOn hψ_conv
    hψ_cont.continuousAt, TauCeti.mem_subdifferential_coe_iff] at hv
  have hψbar : ψ xBar = linearizedComp h g xBar xBar := by simp [ψ]
  have hsub : ∀ x : E, ψ xBar - ‖v‖ * ‖x - xBar‖ ≤ ψ x := fun x ↦ by
    have h1 := hv x
    simp only [innerₗ_apply_apply, sub_self, inner_zero_right, mul_zero, add_zero] at h1
    rw [real_inner_comm] at h1
    have hcs : -⟪v, x - xBar⟫_ℝ ≤ ‖v‖ * ‖x - xBar‖ := by
      rw [← inner_neg_left]; exact (real_inner_le_norm _ _).trans_eq (by rw [norm_neg])
    linarith only [h1, hcs, hψbar]
  let R : ℝ := 2 * t * ‖v‖ + 1
  have hR_pos : 0 < R := by positivity
  obtain ⟨xF, _, hxF_min⟩ := (isCompact_closedBall xBar R).exists_isMinOn
    ⟨xBar, Metric.mem_closedBall_self hR_pos.le⟩ hΦ_cont.continuousOn
  have hxF_univ : IsMinOn (pagmSubproblemObj h g μ t xBar z) Set.univ xF := by
    refine isMinOn_univ_iff.2 fun x ↦ ?_
    by_cases hx : x ∈ Metric.closedBall xBar R
    · exact isMinOn_iff.1 hxF_min x hx
    · have hgt : R < ‖x - xBar‖ := by
        simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hx
      have hxF_le := isMinOn_iff.1 hxF_min xBar (Metric.mem_closedBall_self hR_pos.le)
      have hbar_eq : pagmSubproblemObj h g μ t xBar z xBar = ψ xBar := by
        simp [pagmSubproblemObj, ψ]
      have hdiv := mul_lt_mul_of_pos_left
        (mul_lt_mul_of_pos_right (show 2 * t * ‖v‖ < ‖x - xBar‖ by linarith only [hgt])
          (hR_pos.trans hgt))
        (show (0 : ℝ) < 1 / (2 * t) by positivity)
      have hcancel : (1 / (2 * t)) * (2 * t * ‖v‖ * ‖x - xBar‖) = ‖v‖ * ‖x - xBar‖ := by
        field_simp [ht.ne']
      have hgx : ψ xBar < pagmSubproblemObj h g μ t xBar z x := by
        change ψ xBar < ψ x + (1 / (2 * t)) * ‖x - xBar‖ ^ 2
        linarith only [hsub x, hdiv, hcancel, sq ‖x - xBar‖]
      linarith only [hxF_le, hbar_eq, hgx]
  refine ⟨xF, hxF_univ, fun xF' hxF' ↦ ?_⟩
  have h1 := pagmSubproblemObj_strongConvex_of_isMinOn hh_conv ht hxF_univ xF'
  have h2 := isMinOn_univ_iff.1 hxF' xF
  have hsq_le : (1 / (2 * t)) * ‖xF' - xF‖ ^ 2 ≤ 0 := by linarith only [h1, h2]
  have h0 : ‖xF' - xF‖ ^ 2 ≤ 0 := by
    have hpos : (0 : ℝ) < 1 / (2 * t) := by positivity
    exact le_of_mul_le_mul_left (by simpa using hsq_le) hpos
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm h0 (sq_nonneg _))))

/-- Iterate trajectory predicate for `K` steps of Algorithm `\ref{alg:plm}`. -/
@[expose] def IsPAGMIterates (h₁ h₂ : F → ℝ) (g₁ g₂ : E → F) (μ t γ : ℝ) (K : ℕ)
    (x₁ x₂ z : ℕ → E) : Prop :=
  ∀ k < K,
    IsMinOn (pagmSubproblemObj h₁ g₁ μ t (x₁ k) (z k)) Set.univ (x₁ (k + 1)) ∧
    IsMinOn (pagmSubproblemObj h₂ g₂ μ t (x₂ k) (z k)) Set.univ (x₂ (k + 1)) ∧
    z (k + 1) = z k - (γ / μ) • (x₁ (k + 1) - x₂ (k + 1))

/-- Definitional unfolding of `IsPAGMIterates`. -/
theorem isPAGMIterates_def (h₁ h₂ : F → ℝ) (g₁ g₂ : E → F) (μ t γ : ℝ) (K : ℕ)
    (x₁ x₂ z : ℕ → E) :
    IsPAGMIterates h₁ h₂ g₁ g₂ μ t γ K x₁ x₂ z =
      (∀ k < K,
        IsMinOn (pagmSubproblemObj h₁ g₁ μ t (x₁ k) (z k)) Set.univ (x₁ (k + 1)) ∧
        IsMinOn (pagmSubproblemObj h₂ g₂ μ t (x₂ k) (z k)) Set.univ (x₂ (k + 1)) ∧
        z (k + 1) = z k - (γ / μ) • (x₁ (k + 1) - x₂ (k + 1))) := rfl

@[simp, grind =]
theorem isPAGMIterates_iff {h₁ h₂ : F → ℝ} {g₁ g₂ : E → F} {μ t γ : ℝ} {K : ℕ}
    {x₁ x₂ z : ℕ → E} :
    IsPAGMIterates h₁ h₂ g₁ g₂ μ t γ K x₁ x₂ z ↔
      ∀ k < K,
        IsMinOn (pagmSubproblemObj h₁ g₁ μ t (x₁ k) (z k)) Set.univ (x₁ (k + 1)) ∧
        IsMinOn (pagmSubproblemObj h₂ g₂ μ t (x₂ k) (z k)) Set.univ (x₂ (k + 1)) ∧
        z (k + 1) = z k - (γ / μ) • (x₁ (k + 1) - x₂ (k + 1)) := Iff.rfl

/-- Existence of a PAGM iterate trajectory starting from any initial triple `(x₁₀, x₂₀, z₀)` on
a finite-dimensional inner product space `E` under `IsDCCompositionalObj` and `0 < t`. -/
theorem exists_pagmIterates [FiniteDimensional ℝ E] {h₁ h₂ : F → ℝ} {g₁ g₂ : E → F}
    {L β C_g : ℝ} (hdc : IsDCCompositionalObj h₁ h₂ g₁ g₂ L β C_g) (μ : ℝ) {t : ℝ}
    (ht : 0 < t) (γ : ℝ) (K : ℕ) (x₁₀ x₂₀ z₀ : E) :
    ∃ (x₁ x₂ z : ℕ → E),
      x₁ 0 = x₁₀ ∧ x₂ 0 = x₂₀ ∧ z 0 = z₀ ∧ IsPAGMIterates h₁ h₂ g₁ g₂ μ t γ K x₁ x₂ z := by
  have hh₁_cont : Continuous h₁ :=
    (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun y₁ y₂ ↦ by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L hdc.1]
      exact hdc.2.2.2.1 y₁ y₂).continuous
  have hh₂_cont : Continuous h₂ :=
    (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun y₁ y₂ ↦ by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L hdc.1]
      exact hdc.2.2.2.2.1 y₁ y₂).continuous
  let step₁ : E → E → E := fun xBar zk ↦
    (existsUnique_isMinOn_pagmSubproblemObj hdc.2.1 hh₁_cont (g := g₁) (μ := μ) ht xBar zk
      ).exists.choose
  let step₂ : E → E → E := fun xBar zk ↦
    (existsUnique_isMinOn_pagmSubproblemObj hdc.2.2.1 hh₂_cont (g := g₂) (μ := μ) ht xBar zk
      ).exists.choose
  have hstep₁ : ∀ xBar zk, IsMinOn (pagmSubproblemObj h₁ g₁ μ t xBar zk) Set.univ (step₁ xBar zk) :=
    fun xBar zk ↦ (existsUnique_isMinOn_pagmSubproblemObj
      hdc.2.1 hh₁_cont (g := g₁) (μ := μ) ht xBar zk).exists.choose_spec
  have hstep₂ : ∀ xBar zk, IsMinOn (pagmSubproblemObj h₂ g₂ μ t xBar zk) Set.univ (step₂ xBar zk) :=
    fun xBar zk ↦ (existsUnique_isMinOn_pagmSubproblemObj
      hdc.2.2.1 hh₂_cont (g := g₂) (μ := μ) ht xBar zk).exists.choose_spec
  let state : ℕ → E × E × E := Nat.rec (x₁₀, x₂₀, z₀) fun _ s ↦
    let x₁' := step₁ s.1 s.2.2
    let x₂' := step₂ s.2.1 s.2.2
    (x₁', x₂', s.2.2 - (γ / μ) • (x₁' - x₂'))
  refine ⟨fun k ↦ (state k).1, fun k ↦ (state k).2.1, fun k ↦ (state k).2.2,
    rfl, rfl, rfl, fun k _ ↦ ⟨hstep₁ _ _, hstep₂ _ _, rfl⟩⟩

/-- **One-step proximal contraction (`\ref{proposition}`)**:
`‖xF - weakProximalPoint (fun w ↦ h (g w)) μ z‖ ^ 2 ≤
  (1 - t * (1 / μ - ρ)) * ‖xBar - weakProximalPoint (fun w ↦ h (g w)) μ z‖ ^ 2`. -/
theorem pagm_prox_contraction [CompleteSpace E] {h : F → ℝ} {g : E → F} {L β μ t ρ : ℝ}
    (hL : 0 ≤ L) (hh_conv : ConvexOn ℝ Set.univ h)
    (hh_lip : ∀ y₁ y₂, |h y₁ - h y₂| ≤ L * ‖y₁ - y₂‖)
    (hg_c1 : ContDiff ℝ 1 g) (hβ : 0 ≤ β)
    (hg_jac : ∀ x₁ x₂, ‖fderiv ℝ g x₁ - fderiv ℝ g x₂‖ ≤ β * ‖x₁ - x₂‖)
    (hμ : 0 < μ) (ht : 0 < t) (hρ_eq : L * β ≤ ρ)
    (hρ_lt : ρ < 1 / μ) (ht_inv : 1 / μ + ρ ≤ 1 / t)
    {xBar z xF : E} (hxF : IsMinOn (pagmSubproblemObj h g μ t xBar z) Set.univ xF) :
    ‖xF - weakProximalPoint (fun w ↦ h (g w)) μ z‖ ^ 2 ≤
      (1 - t * (1 / μ - ρ)) * ‖xBar - weakProximalPoint (fun w ↦ h (g w)) μ z‖ ^ 2 := by
  have hf_wc0 := isWeaklyConvex_comp_of_convexOn_lipschitz hL hh_conv hh_lip hg_c1 hβ hg_jac
  have hf_wc : NonsmoothOptimization.IsWeaklyConvex ρ (fun w ↦ h (g w)) := by
    refine NonsmoothOptimization.isWeaklyConvex_iff_secant.2 fun x y a b ha hb hab ↦ ?_
    have hbase := (NonsmoothOptimization.isWeaklyConvex_iff_secant.1 hf_wc0)
      (x := x) (y := y) ha hb hab
    have hquad : ((L * β) / 2) * a * b * ‖x - y‖ ^ 2 ≤ (ρ / 2) * a * b * ‖x - y‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hρ_eq zero_le_two) ha) hb) (sq_nonneg _)
    linarith only [hbase, hquad]
  have hf_cont : Continuous (fun w ↦ h (g w)) :=
    (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun y₁ y₂ ↦ by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L hL]
      exact hh_lip y₁ y₂).continuous.comp hg_c1.continuous
  have hμρ : μ * ρ < 1 := (lt_div_iff₀' hμ).1 hρ_lt
  set xStar : E := weakProximalPoint (fun w ↦ h (g w)) μ z
  let gF : E := (1 / t) • (xBar - xF)
  have hmiddle : pagmSubproblemObj h g μ t xBar z xF + ⟪gF, xStar - xBar⟫_ℝ + (t / 2) * ‖gF‖ ^ 2 ≤
      linearizedComp h g xStar xBar + (1 / μ) * ⟪xBar - z, xStar - xBar⟫_ℝ := by
    have hsc := pagmSubproblemObj_strongConvex_of_isMinOn hh_conv ht hxF xStar
    have hsq1 : ‖xStar - xF‖ ^ 2 =
        ‖xStar - xBar‖ ^ 2 + 2 * ⟪xBar - xF, xStar - xBar⟫_ℝ + ‖xBar - xF‖ ^ 2 := by
      rw [show xStar - xF = (xStar - xBar) + (xBar - xF) by module, norm_add_sq_real,
        real_inner_comm (xStar - xBar) (xBar - xF)]
    have hsq2 : ‖gF‖ ^ 2 = (1 / t) ^ 2 * ‖xBar - xF‖ ^ 2 := by
      simp only [gF, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / t), mul_pow]
    have hid : (1 / (2 * t)) * ‖xStar - xF‖ ^ 2 - (1 / (2 * t)) * ‖xStar - xBar‖ ^ 2 =
        ⟪gF, xStar - xBar⟫_ℝ + (t / 2) * ‖gF‖ ^ 2 := by
      rw [hsq1, hsq2]; simp only [gF, real_inner_smul_left]; field_simp [ht.ne']; ring
    linarith only [hsc, hid, show pagmSubproblemObj h g μ t xBar z xStar =
      linearizedComp h g xStar xBar + (1 / μ) * ⟪xBar - z, xStar - xBar⟫_ℝ +
        (1 / (2 * t)) * ‖xStar - xBar‖ ^ 2 from rfl]
  have htail : h (g xF) + (1 / (2 * μ)) * ‖xF - z‖ ^ 2 - (1 / (2 * μ)) * ‖xBar - z‖ ^ 2 ≤
      pagmSubproblemObj h g μ t xBar z xF := by
    have h1 : h (g xF) - linearizedComp h g xF xBar ≤ ((L * β) / 2) * ‖xF - xBar‖ ^ 2 :=
      (le_abs_self _).trans (abs_comp_sub_linearizedComp_le hL hh_lip hg_c1 hβ hg_jac xF xBar)
    have h2 := mul_le_mul_of_nonneg_right (show (L * β) / 2 ≤ ρ / 2 by linarith only [hρ_eq])
      (sq_nonneg ‖xF - xBar‖)
    have hquad : (1 / μ) * ⟪xBar - z, xF - xBar⟫_ℝ =
        (1 / (2 * μ)) * ‖xF - z‖ ^ 2 - (1 / (2 * μ)) * ‖xBar - z‖ ^ 2 -
          (1 / (2 * μ)) * ‖xF - xBar‖ ^ 2 := by
      rw [show xF - z = (xF - xBar) + (xBar - z) by module, norm_add_sq_real, real_inner_comm]
      field_simp [hμ.ne']; ring
    have hcoef : 0 ≤ (1 / (2 * t) - ρ / 2 - 1 / (2 * μ)) * ‖xF - xBar‖ ^ 2 :=
      mul_nonneg (by linarith only [ht_inv, show 1 / (2 * t) = (1 / t) / 2 by ring,
        show 1 / (2 * μ) = (1 / μ) / 2 by ring]) (sq_nonneg _)
    change _ ≤ linearizedComp h g xF xBar + (1 / μ) * ⟪xBar - z, xF - xBar⟫_ℝ +
      (1 / (2 * t)) * ‖xF - xBar‖ ^ 2
    linarith only [h1, h2, hquad, hcoef]
  have hhead : linearizedComp h g xStar xBar + (1 / μ) * ⟪xBar - z, xStar - xBar⟫_ℝ +
      (1 / (2 * μ)) * ‖xBar - z‖ ^ 2 + ((1 / μ - ρ) / 2) * ‖xStar - xBar‖ ^ 2 ≤
        h (g xStar) + (1 / (2 * μ)) * ‖xStar - z‖ ^ 2 := by
    have h1 : linearizedComp h g xStar xBar - h (g xStar) ≤ ((L * β) / 2) * ‖xStar - xBar‖ ^ 2 := by
      calc linearizedComp h g xStar xBar - h (g xStar)
          ≤ |linearizedComp h g xStar xBar - h (g xStar)| := le_abs_self _
        _ = |h (g xStar) - linearizedComp h g xStar xBar| := abs_sub_comm _ _
        _ ≤ ((L * β) / 2) * ‖xStar - xBar‖ ^ 2 :=
            abs_comp_sub_linearizedComp_le hL hh_lip hg_c1 hβ hg_jac xStar xBar
    have h2 := mul_le_mul_of_nonneg_right (show (L * β) / 2 ≤ ρ / 2 by linarith only [hρ_eq])
      (sq_nonneg ‖xStar - xBar‖)
    have hquad : (1 / (2 * μ)) * ‖xStar - z‖ ^ 2 =
        (1 / (2 * μ)) * ‖xBar - z‖ ^ 2 + (1 / μ) * ⟪xBar - z, xStar - xBar⟫_ℝ +
          (1 / (2 * μ)) * ‖xStar - xBar‖ ^ 2 := by
      rw [show xStar - z = (xStar - xBar) + (xBar - z) by module, norm_add_sq_real, real_inner_comm]
      field_simp [hμ.ne']; ring
    linarith only [h1, h2, hquad, show ((1 / μ - ρ) / 2) * ‖xStar - xBar‖ ^ 2 =
      (1 / (2 * μ)) * ‖xStar - xBar‖ ^ 2 - (ρ / 2) * ‖xStar - xBar‖ ^ 2 by
      field_simp [hμ.ne']]
  have hF_opt : h (g xStar) + (1 / (2 * μ)) * ‖xStar - z‖ ^ 2 ≤
      h (g xF) + (1 / (2 * μ)) * ‖xF - z‖ ^ 2 :=
    (mem_realProximalSet_iff hμ).1 (weakProximalPoint_mem_realProximalSet hf_wc hf_cont hμ hμρ z) xF
  have hneg : ⟪gF, xStar - xBar⟫_ℝ = -⟪gF, xBar - xStar⟫_ℝ := by
    rw [show xStar - xBar = -(xBar - xStar) by module, inner_neg_right]
  rw [norm_sub_rev xStar xBar] at hhead
  have hinner_lb : (t / 2) * ‖gF‖ ^ 2 + ((1 / μ - ρ) / 2) * ‖xBar - xStar‖ ^ 2 ≤
      ⟪gF, xBar - xStar⟫_ℝ := by linarith only [hmiddle, htail, hhead, hF_opt, hneg]
  have hdiff_eq : xF - xStar = (xBar - xStar) - t • gF := by
    have htg : t • gF = xBar - xF := by
      simp only [gF, smul_smul]; rw [mul_one_div_cancel ht.ne', one_smul]
    rw [htg]; module
  rw [hdiff_eq, norm_sub_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg ht.le, real_inner_comm]
  have hmul := mul_le_mul_of_nonneg_left hinner_lb (show (0 : ℝ) ≤ 2 * t by positivity)
  nlinarith only [hmul, sq_nonneg ‖gF‖]

end PAGMSubproblem

/-! ### 5. Convergence and Iteration Complexity of PAGM (`Theorem 5.8`) -/

section PAGMConvergence

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma young_sq_add {α : ℝ} (hα : 0 < α) (a b : E) :
    ‖a + b‖ ^ 2 ≤ (1 + α) * ‖a‖ ^ 2 + (1 + 1 / α) * ‖b‖ ^ 2 := by
  rw [norm_add_sq_real]
  have hdiv : 0 ≤ (α * ‖a‖ - ‖b‖) ^ 2 / α := div_nonneg (sq_nonneg _) hα.le
  have hid : (1 + α) * ‖a‖ ^ 2 + (1 + 1 / α) * ‖b‖ ^ 2 -
      (‖a‖ ^ 2 + 2 * (‖a‖ * ‖b‖) + ‖b‖ ^ 2) = (α * ‖a‖ - ‖b‖) ^ 2 / α := by
    field_simp [hα.ne']; ring
  linarith only [real_inner_le_norm a b, hdiv, hid]

private lemma norm_sub_sq_le_two_mul (a b : E) : ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  rw [norm_sub_sq_real]
  have hcs : -⟪a, b⟫_ℝ ≤ ‖a‖ * ‖b‖ := by
    rw [← inner_neg_left]; exact (real_inner_le_norm _ _).trans_eq (by rw [norm_neg])
  linarith only [sq_nonneg (‖a‖ - ‖b‖), hcs,
    show (‖a‖ - ‖b‖) ^ 2 = ‖a‖ ^ 2 - 2 * (‖a‖ * ‖b‖) + ‖b‖ ^ 2 by ring]

private lemma norm_add_sq_le_two_mul (a b : E) : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  rw [norm_add_sq_real]
  linarith only [sq_nonneg (‖a‖ - ‖b‖), real_inner_le_norm a b,
    show (‖a‖ - ‖b‖) ^ 2 = ‖a‖ ^ 2 - 2 * (‖a‖ * ‖b‖) + ‖b‖ ^ 2 by ring]

private lemma sum_Ico_one_sub (u : ℕ → ℝ) {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Ico 1 K, (u (k - 1) - u k) = u 0 - u (K - 1) := by
  have hshift : ∑ k ∈ Finset.Ico 1 K, (u (k - 1) - u k) =
      ∑ j ∈ Finset.range (K - 1), (u j - u (j + 1)) := by
    refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
    · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; rw [Finset.mem_Ico] at hk; rw [Nat.sub_add_cancel hk.1]
  rw [hshift, Finset.sum_range_sub']

private lemma pagm_env_descent_step [CompleteSpace E] {f₁ f₂ : E → ℝ} {ρ μ γ : ℝ}
    (hwc₁ : NonsmoothOptimization.IsWeaklyConvex ρ f₁) (hc₁ : Continuous f₁)
    (hwc₂ : NonsmoothOptimization.IsWeaklyConvex ρ f₂) (hc₂ : Continuous f₂)
    (hμ : 0 < μ) (hμρ : μ * ρ < 1)
    (hγ_pos : 0 < γ) (hγ_lip : γ ≤ 1 / (4 * (2 / (μ - μ ^ 2 * ρ))))
    {x₁' x₂' z₀ z₁ : E} (hz : z₁ = z₀ - (γ / μ) • (x₁' - x₂')) :
    (γ / (4 * μ ^ 2)) * ‖weakProximalPoint f₁ μ z₀ - weakProximalPoint f₂ μ z₀‖ ^ 2 ≤
      (3 * γ / (2 * μ ^ 2)) *
        (‖x₁' - weakProximalPoint f₁ μ z₀‖ ^ 2 + ‖x₂' - weakProximalPoint f₂ μ z₀‖ ^ 2) +
        (dcMoreauEnvelope f₁ f₂ μ z₀ - dcMoreauEnvelope f₁ f₂ μ z₁) := by
  set Lμ : ℝ := 2 / (μ - μ ^ 2 * ρ)
  have hden_pos : 0 < μ - μ ^ 2 * ρ := by nlinarith only [hμ, hμρ]
  have hLμ_pos : 0 < Lμ := div_pos (by norm_num) hden_pos
  have hz_step : z₁ - z₀ = -((γ / μ) • (x₁' - x₂')) := by rw [hz]; module
  have hdesc := dcMoreauEnvelope_sub_le_of_isWeaklyConvex hwc₁ hc₁ hwc₂ hc₂ hμ hμρ z₀ z₁
  set u : E := weakProximalPoint f₁ μ z₀ - weakProximalPoint f₂ μ z₀
  set v : E := (x₁' - x₂') - u
  have hxu : x₁' - x₂' = u + v := by simp only [v]; module
  have hinner_eq : ⟪(1 / μ) • u, z₁ - z₀⟫_ℝ = -(γ / μ ^ 2) * (‖u‖ ^ 2 + ⟪u, v⟫_ℝ) := by
    rw [hz_step, hxu, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
      inner_add_right, real_inner_self_eq_norm_sq]
    field_simp [hμ.ne']
  have hnorm_eq : (Lμ / 2) * ‖z₁ - z₀‖ ^ 2 = (γ ^ 2 * Lμ / (2 * μ ^ 2)) * ‖u + v‖ ^ 2 := by
    rw [hz_step, hxu, norm_neg, norm_smul, Real.norm_of_nonneg (div_nonneg hγ_pos.le hμ.le),
      mul_pow]
    field_simp [hμ.ne']
  have huv_inner : -(1 / 2) * ‖u‖ ^ 2 - (1 / 2) * ‖v‖ ^ 2 ≤ ⟪u, v⟫_ℝ := by
    have hcs : -⟪u, v⟫_ℝ ≤ ‖u‖ * ‖v‖ := by
      rw [← inner_neg_left]; exact (real_inner_le_norm _ _).trans_eq (by rw [norm_neg])
    linarith only [hcs, sq_nonneg (‖u‖ - ‖v‖),
      show (‖u‖ - ‖v‖) ^ 2 = ‖u‖ ^ 2 - 2 * (‖u‖ * ‖v‖) + ‖v‖ ^ 2 by ring]
  have hγL : γ * Lμ ≤ 1 / 4 := by
    have h1 := mul_le_mul_of_nonneg_right hγ_lip hLμ_pos.le
    rwa [show (1 / (4 * Lμ)) * Lμ = 1 / 4 by field_simp [hLμ_pos.ne']] at h1
  have hquad_le : γ ^ 2 * Lμ / μ ^ 2 ≤ γ / (4 * μ ^ 2) := by
    have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hγL hγ_pos.le) (sq_nonneg μ)
    linarith only [hdiv, show γ * (γ * Lμ) / μ ^ 2 = γ ^ 2 * Lμ / μ ^ 2 by ring,
      show γ * (1 / 4) / μ ^ 2 = γ / (4 * μ ^ 2) by ring]
  have hc1 : γ / (4 * μ ^ 2) ≤ γ / (2 * μ ^ 2) - γ ^ 2 * Lμ / μ ^ 2 := by
    linarith only [hquad_le, show γ / (2 * μ ^ 2) - γ / (4 * μ ^ 2) = γ / (4 * μ ^ 2) by ring]
  have hc2 : γ / (2 * μ ^ 2) + γ ^ 2 * Lμ / μ ^ 2 ≤ 3 * γ / (4 * μ ^ 2) := by
    linarith only [hquad_le, show γ / (2 * μ ^ 2) + γ / (4 * μ ^ 2) = 3 * γ / (4 * μ ^ 2) by ring]
  have hv_bound : ‖v‖ ^ 2 ≤
      2 * (‖x₁' - weakProximalPoint f₁ μ z₀‖ ^ 2 + ‖x₂' - weakProximalPoint f₂ μ z₀‖ ^ 2) := by
    rw [show v = (x₁' - weakProximalPoint f₁ μ z₀) - (x₂' - weakProximalPoint f₂ μ z₀) by
      simp only [v, u]; module]
    exact norm_sub_sq_le_two_mul _ _
  have h1 : (γ / (2 * μ ^ 2) - γ ^ 2 * Lμ / μ ^ 2) * ‖u‖ ^ 2 -
      (γ / (2 * μ ^ 2) + γ ^ 2 * Lμ / μ ^ 2) * ‖v‖ ^ 2 ≤
        dcMoreauEnvelope f₁ f₂ μ z₀ - dcMoreauEnvelope f₁ f₂ μ z₁ := by
    rw [hinner_eq, hnorm_eq] at hdesc
    have hm1 := mul_le_mul_of_nonneg_left huv_inner (show 0 ≤ γ / μ ^ 2 by positivity)
    have hm2 := mul_le_mul_of_nonneg_left (norm_add_sq_le_two_mul u v)
      (show 0 ≤ γ ^ 2 * Lμ / (2 * μ ^ 2) by positivity)
    linarith only [hdesc, hm1, hm2,
      show (γ / μ ^ 2) * (‖u‖ ^ 2 + (-(1 / 2) * ‖u‖ ^ 2 - (1 / 2) * ‖v‖ ^ 2)) -
          (γ ^ 2 * Lμ / (2 * μ ^ 2)) * (2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)) =
        (γ / (2 * μ ^ 2) - γ ^ 2 * Lμ / μ ^ 2) * ‖u‖ ^ 2 -
          (γ / (2 * μ ^ 2) + γ ^ 2 * Lμ / μ ^ 2) * ‖v‖ ^ 2 by ring]
  have hm_u := mul_le_mul_of_nonneg_right hc1 (sq_nonneg ‖u‖)
  have hm_v := mul_le_mul_of_nonneg_right hc2 (sq_nonneg ‖v‖)
  have hm_vv := mul_le_mul_of_nonneg_left hv_bound (show 0 ≤ 3 * γ / (4 * μ ^ 2) by positivity)
  linarith only [h1, hm_u, hm_v, hm_vv,
    show (3 * γ / (4 * μ ^ 2)) *
        (2 * (‖x₁' - weakProximalPoint f₁ μ z₀‖ ^ 2 + ‖x₂' - weakProximalPoint f₂ μ z₀‖ ^ 2)) =
      (3 * γ / (2 * μ ^ 2)) *
        (‖x₁' - weakProximalPoint f₁ μ z₀‖ ^ 2 + ‖x₂' - weakProximalPoint f₂ μ z₀‖ ^ 2) by ring]

private lemma pagm_prox_err_step [CompleteSpace E] {f₁ f₂ : E → ℝ} {ρ μ t γ : ℝ}
    (hwc₁ : NonsmoothOptimization.IsWeaklyConvex ρ f₁) (hc₁ : Continuous f₁)
    (hwc₂ : NonsmoothOptimization.IsWeaklyConvex ρ f₂) (hc₂ : Continuous f₂)
    (hμ : 0 < μ) (hρ : 0 ≤ ρ) (hρ_lt : ρ < 1 / μ) (ht : 0 < t) (ht_inv : 1 / μ + ρ ≤ 1 / t)
    (hγ_pos : 0 < γ)
    (hγ_sq : γ ^ 2 * (48 * (1 - (t * (1 / μ - ρ)) ^ 2)) ≤
      (t * (1 / μ - ρ)) ^ 3 * (1 / μ - ρ) ^ 2 * μ ^ 4)
    {x₁₀ x₂₀ z₀ x₁₁ x₂₁ z₁ : E}
    (hz : z₁ = z₀ - (γ / μ) • (x₁₀ - x₂₀))
    (hcontr₁ : ‖x₁₁ - weakProximalPoint f₁ μ z₁‖ ^ 2 ≤
      (1 - t * (1 / μ - ρ)) * ‖x₁₀ - weakProximalPoint f₁ μ z₁‖ ^ 2)
    (hcontr₂ : ‖x₂₁ - weakProximalPoint f₂ μ z₁‖ ^ 2 ≤
      (1 - t * (1 / μ - ρ)) * ‖x₂₀ - weakProximalPoint f₂ μ z₁‖ ^ 2) :
    let θ : ℝ := t * (1 / μ - ρ)
    let δ₀ : ℝ := ‖x₁₀ - weakProximalPoint f₁ μ z₀‖ ^ 2 + ‖x₂₀ - weakProximalPoint f₂ μ z₀‖ ^ 2
    let δ₁ : ℝ := ‖x₁₁ - weakProximalPoint f₁ μ z₁‖ ^ 2 + ‖x₂₁ - weakProximalPoint f₂ μ z₁‖ ^ 2
    let Δ₀ : ℝ := ‖weakProximalPoint f₁ μ z₀ - weakProximalPoint f₂ μ z₀‖ ^ 2
    δ₁ ≤ (1 - θ ^ 2 / 3) * δ₀ + (θ ^ 2 / 21) * Δ₀ := by
  intro θ δ₀ δ₁ Δ₀
  set c : ℝ := 1 / μ - ρ
  have hμρ : μ * ρ < 1 := (lt_div_iff₀' hμ).1 hρ_lt
  have hc_pos : 0 < c := sub_pos.2 hρ_lt
  have hθ_pos : 0 < θ := mul_pos ht hc_pos
  have hθ_le_one : θ ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left
      (show c ≤ 1 / t by dsimp only [c]; linarith only [ht_inv, hρ]) ht.le
    rwa [mul_one_div_cancel ht.ne'] at hmul
  have hz_prev : z₀ - z₁ = (γ / μ) • (x₁₀ - x₂₀) := by rw [hz]; module
  have hprox_diff_sq :
      ‖weakProximalPoint f₁ μ z₀ - weakProximalPoint f₁ μ z₁‖ ^ 2 +
        ‖weakProximalPoint f₂ μ z₀ - weakProximalPoint f₂ μ z₁‖ ^ 2 ≤
          2 * (1 - μ * ρ)⁻¹ ^ 2 * (γ ^ 2 / μ ^ 2) * (16 * δ₀ + (8 / 7) * Δ₀) := by
    have hp₁_sq : ‖weakProximalPoint f₁ μ z₀ - weakProximalPoint f₁ μ z₁‖ ^ 2 ≤
        (1 - μ * ρ)⁻¹ ^ 2 * ‖z₀ - z₁‖ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
        (norm_weakProximalPoint_sub_le hwc₁ hc₁ hμ hμρ z₀ z₁) 2
    have hp₂_sq : ‖weakProximalPoint f₂ μ z₀ - weakProximalPoint f₂ μ z₁‖ ^ 2 ≤
        (1 - μ * ρ)⁻¹ ^ 2 * ‖z₀ - z₁‖ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
        (norm_weakProximalPoint_sub_le hwc₂ hc₂ hμ hμρ z₀ z₁) 2
    have hz_norm : ‖z₀ - z₁‖ ^ 2 = (γ ^ 2 / μ ^ 2) * ‖x₁₀ - x₂₀‖ ^ 2 := by
      rw [hz_prev, norm_smul, Real.norm_of_nonneg (div_nonneg hγ_pos.le hμ.le), mul_pow]; ring
    have hy7 := young_sq_add (by norm_num : (0 : ℝ) < 7)
      ((x₁₀ - weakProximalPoint f₁ μ z₀) - (x₂₀ - weakProximalPoint f₂ μ z₀))
      (weakProximalPoint f₁ μ z₀ - weakProximalPoint f₂ μ z₀)
    have hsub2 := norm_sub_sq_le_two_mul
      (x₁₀ - weakProximalPoint f₁ μ z₀) (x₂₀ - weakProximalPoint f₂ μ z₀)
    have hxk_sq : ‖x₁₀ - x₂₀‖ ^ 2 ≤ 16 * δ₀ + (8 / 7) * Δ₀ := by
      rw [show x₁₀ - x₂₀ = ((x₁₀ - weakProximalPoint f₁ μ z₀) - (x₂₀ - weakProximalPoint f₂ μ z₀)) +
        (weakProximalPoint f₁ μ z₀ - weakProximalPoint f₂ μ z₀) by module]
      dsimp only [δ₀, Δ₀]; linarith only [hy7, hsub2]
    have hmul := mul_le_mul_of_nonneg_left hxk_sq
      (show 0 ≤ 2 * (1 - μ * ρ)⁻¹ ^ 2 * (γ ^ 2 / μ ^ 2) by positivity)
    rw [hz_norm] at hp₁_sq hp₂_sq
    linarith only [hp₁_sq, hp₂_sq, hmul,
      show (1 - μ * ρ)⁻¹ ^ 2 * ((γ ^ 2 / μ ^ 2) * ‖x₁₀ - x₂₀‖ ^ 2) +
          (1 - μ * ρ)⁻¹ ^ 2 * ((γ ^ 2 / μ ^ 2) * ‖x₁₀ - x₂₀‖ ^ 2) =
        2 * (1 - μ * ρ)⁻¹ ^ 2 * (γ ^ 2 / μ ^ 2) * ‖x₁₀ - x₂₀‖ ^ 2 by ring]
  have hyθ₁ := young_sq_add hθ_pos
    (x₁₀ - weakProximalPoint f₁ μ z₀) (weakProximalPoint f₁ μ z₀ - weakProximalPoint f₁ μ z₁)
  have hyθ₂ := young_sq_add hθ_pos
    (x₂₀ - weakProximalPoint f₂ μ z₀) (weakProximalPoint f₂ μ z₀ - weakProximalPoint f₂ μ z₁)
  rw [show x₁₀ - weakProximalPoint f₁ μ z₁ =
    (x₁₀ - weakProximalPoint f₁ μ z₀) + (weakProximalPoint f₁ μ z₀ - weakProximalPoint f₁ μ z₁) by
    module] at hcontr₁
  rw [show x₂₀ - weakProximalPoint f₂ μ z₁ =
    (x₂₀ - weakProximalPoint f₂ μ z₀) + (weakProximalPoint f₂ μ z₀ - weakProximalPoint f₂ μ z₁) by
    module] at hcontr₂
  have h1mθ2_nn : 0 ≤ (1 - θ ^ 2) / θ :=
    div_nonneg (by nlinarith only [hθ_pos, hθ_le_one]) hθ_pos.le
  set K₀ : ℝ := ((1 - θ ^ 2) / θ) * (2 * (1 - μ * ρ)⁻¹ ^ 2 * (γ ^ 2 / μ ^ 2) * 16)
  have hstep1 : δ₁ ≤ (1 - θ ^ 2) * δ₀ + K₀ * δ₀ + (1 / 14) * K₀ * Δ₀ := by
    have hmul₁ := mul_le_mul_of_nonneg_left hyθ₁ (sub_nonneg.2 hθ_le_one)
    have hmul₂ := mul_le_mul_of_nonneg_left hyθ₂ (sub_nonneg.2 hθ_le_one)
    have hmul₃ := mul_le_mul_of_nonneg_left hprox_diff_sq h1mθ2_nn
    have hid : (1 - θ) * ((1 + θ) * ‖x₁₀ - weakProximalPoint f₁ μ z₀‖ ^ 2 +
          (1 + 1 / θ) * ‖weakProximalPoint f₁ μ z₀ - weakProximalPoint f₁ μ z₁‖ ^ 2) +
        (1 - θ) * ((1 + θ) * ‖x₂₀ - weakProximalPoint f₂ μ z₀‖ ^ 2 +
          (1 + 1 / θ) * ‖weakProximalPoint f₂ μ z₀ - weakProximalPoint f₂ μ z₁‖ ^ 2) =
      (1 - θ ^ 2) * (‖x₁₀ - weakProximalPoint f₁ μ z₀‖ ^ 2 +
        ‖x₂₀ - weakProximalPoint f₂ μ z₀‖ ^ 2) +
      ((1 - θ ^ 2) / θ) * (‖weakProximalPoint f₁ μ z₀ - weakProximalPoint f₁ μ z₁‖ ^ 2 +
        ‖weakProximalPoint f₂ μ z₀ - weakProximalPoint f₂ μ z₁‖ ^ 2) := by
      field_simp [hθ_pos.ne']; ring
    have hsplit : ((1 - θ ^ 2) / θ) *
        (2 * (1 - μ * ρ)⁻¹ ^ 2 * (γ ^ 2 / μ ^ 2) * (16 * δ₀ + (8 / 7) * Δ₀)) =
        K₀ * δ₀ + (1 / 14) * K₀ * Δ₀ := by
      dsimp only [K₀]; ring
    dsimp only [δ₁, δ₀] at hcontr₁ hcontr₂ hid hsplit ⊢
    linarith only [hcontr₁, hcontr₂, hmul₁, hmul₂, hmul₃, hid, hsplit]
  have h1m_eq : 1 - μ * ρ = μ * c := by simp only [c]; field_simp [hμ.ne']
  have hgam_bound : K₀ ≤ 2 * θ ^ 2 / 3 := by
    have hden_pos : 0 < 3 * (θ * μ ^ 4 * c ^ 2) := by positivity
    dsimp only [K₀]
    rw [h1m_eq, show ((1 - θ ^ 2) / θ) * (2 * (μ * c)⁻¹ ^ 2 * (γ ^ 2 / μ ^ 2) * 16) =
        (γ ^ 2 * (48 * (1 - θ ^ 2))) * 2 / (3 * (θ * μ ^ 4 * c ^ 2)) by
      field_simp [hθ_pos.ne', hμ.ne', hc_pos.ne']; ring,
      div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 3)]
    have hmul := mul_le_mul_of_nonneg_right hγ_sq (by norm_num : (0 : ℝ) ≤ 2)
    have hθ_cube : θ ^ 3 * c ^ 2 * μ ^ 4 * 2 * 3 = 2 * θ ^ 2 * (3 * (θ * μ ^ 4 * c ^ 2)) := by ring
    linarith only [hmul, hθ_cube]
  have hδ₀_nn : 0 ≤ δ₀ := by dsimp only [δ₀]; positivity
  have hmδ := mul_le_mul_of_nonneg_right hgam_bound hδ₀_nn
  have hmΔ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hgam_bound
      (sq_nonneg ‖weakProximalPoint f₁ μ z₀ - weakProximalPoint f₂ μ z₀‖))
    (show (0 : ℝ) ≤ 1 / 14 by norm_num)
  dsimp only [Δ₀] at hstep1 hmΔ ⊢
  linarith only [hstep1, hmδ, hmΔ,
    show (1 - θ ^ 2) * δ₀ + (2 * θ ^ 2 / 3) * δ₀ +
        (1 / 14) * ((2 * θ ^ 2 / 3) *
          ‖weakProximalPoint f₁ μ z₀ - weakProximalPoint f₂ μ z₀‖ ^ 2) =
      (1 - θ ^ 2 / 3) * δ₀ +
        (θ ^ 2 / 21) * ‖weakProximalPoint f₁ μ z₀ - weakProximalPoint f₂ μ z₀‖ ^ 2 by ring]

private lemma pagm_lyapunov_sum [CompleteSpace E] {h₁ h₂ : F → ℝ} {g₁ g₂ : E → F}
    {L β C_g μ t γ : ℝ}
    (hdc : IsDCCompositionalObj h₁ h₂ g₁ g₂ L β C_g)
    (hμ_inv : max 1 (L * β) < 1 / μ) (ht : 0 < t) (ht_inv : 1 / μ + L * β ≤ 1 / t)
    (hγ_pos : 0 < γ) (hγ_lip : γ ≤ 1 / (4 * (2 / (μ - μ ^ 2 * (L * β)))))
    (hγ_sq : γ ^ 2 * (48 * (1 - (t * (1 / μ - L * β)) ^ 2)) ≤
      (t * (1 / μ - L * β)) ^ 3 * (1 / μ - L * β) ^ 2 * μ ^ 4)
    {K : ℕ} (hK : 1 ≤ K) {x₁ x₂ z : ℕ → E}
    (hiter : IsPAGMIterates h₁ h₂ g₁ g₂ μ t γ K x₁ x₂ z) :
    let f₁ : E → ℝ := fun x ↦ h₁ (g₁ x)
    let f₂ : E → ℝ := fun x ↦ h₂ (g₂ x)
    let θ : ℝ := t * (1 / μ - L * β)
    let δ : ℕ → ℝ := fun j ↦
      ‖x₁ (j + 1) - weakProximalPoint f₁ μ (z j)‖ ^ 2 +
        ‖x₂ (j + 1) - weakProximalPoint f₂ μ (z j)‖ ^ 2
    let Δ : ℕ → ℝ := fun j ↦
      ‖weakProximalPoint f₁ μ (z j) - weakProximalPoint f₂ μ (z j)‖ ^ 2
    ∑ k ∈ Finset.range K, (Δ k + δ k) ≤
      (147 / θ ^ 2) * δ 0 + 14 * Δ 0 +
        (32 * μ ^ 2 / γ) * (dcMoreauEnvelope f₁ f₂ μ (z 0) - dcMoreauEnvelope f₁ f₂ μ (z K)) := by
  intro f₁ f₂ θ δ Δ
  set ρ : ℝ := L * β
  have hwc₁ := hdc.isWeaklyConvex_left
  have hwc₂ := hdc.isWeaklyConvex_right
  have hc₁ := hdc.continuous_left
  have hc₂ := hdc.continuous_right
  have hρ_nn : 0 ≤ ρ := mul_nonneg hdc.1 hdc.2.2.2.2.2.2.2.1
  have h1_lt : 1 < 1 / μ := lt_of_le_of_lt (le_max_left _ _) hμ_inv
  have hρ_lt : ρ < 1 / μ := lt_of_le_of_lt (le_max_right _ _) hμ_inv
  have hμ : 0 < μ := one_div_pos.1 (zero_lt_one.trans h1_lt)
  have hμρ : μ * ρ < 1 := (lt_div_iff₀' hμ).1 hρ_lt
  have hθ_pos : 0 < θ := mul_pos ht (sub_pos.2 hρ_lt)
  have hθ_le_one : θ ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left
      (show 1 / μ - ρ ≤ 1 / t by linarith only [ht_inv, hρ_nn]) ht.le
    rwa [mul_one_div_cancel ht.ne'] at hmul
  have hθ_sq_le : θ ^ 2 ≤ 1 := by nlinarith only [hθ_pos, hθ_le_one]
  have h0_desc :=
    pagm_env_descent_step hwc₁ hc₁ hwc₂ hc₂ hμ hμρ hγ_pos hγ_lip (hiter 0 (show 0 < K from hK)).2.2
  rw [zero_add] at h0_desc
  have h0_bound : (γ / μ ^ 2) * ((1 / 32) * Δ 0) ≤
      (γ / μ ^ 2) * ((7 / 32) * Δ 0 + (3 / 2) * δ 0) +
        (dcMoreauEnvelope f₁ f₂ μ (z 0) - dcMoreauEnvelope f₁ f₂ μ (z 1)) := by
    have h1 : (γ / μ ^ 2) * ((1 / 32) * Δ 0) = (1 / 8) * ((γ / (4 * μ ^ 2)) * Δ 0) := by
      dsimp only [Δ]; ring
    have h2 : (γ / μ ^ 2) * ((7 / 32) * Δ 0 + (3 / 2) * δ 0) =
        (7 / 8) * ((γ / (4 * μ ^ 2)) * Δ 0) + (3 * γ / (2 * μ ^ 2)) * δ 0 := by
      dsimp only [Δ, δ]; ring
    dsimp only [f₁, f₂, δ, Δ] at h0_desc h1 h2 ⊢
    rw [zero_add]
    have hX_nn : 0 ≤ (γ / (4 * μ ^ 2)) *
        ‖weakProximalPoint (fun x ↦ h₁ (g₁ x)) μ (z 0) -
          weakProximalPoint (fun x ↦ h₂ (g₂ x)) μ (z 0)‖ ^ 2 := by positivity
    linarith only [h0_desc, h1, h2, hX_nn]
  have hk_bound : ∀ k ∈ Finset.Ico 1 K,
      (γ / μ ^ 2) * ((1 / 32) * (Δ k + δ (k - 1))) ≤
        (γ / μ ^ 2) * ((7 / 32) * (Δ (k - 1) - Δ k) +
          (147 / (32 * θ ^ 2) - 3 / 2) * (δ (k - 1) - δ k)) +
          (dcMoreauEnvelope f₁ f₂ μ (z k) - dcMoreauEnvelope f₁ f₂ μ (z (k + 1))) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk_prev : k - 1 + 1 = k := Nat.sub_add_cancel hk.1
    have hd := pagm_env_descent_step hwc₁ hc₁ hwc₂ hc₂ hμ hμρ hγ_pos hγ_lip (hiter k hk.2).2.2
    have hcontr₁ := pagm_prox_contraction hdc.1 hdc.2.1 hdc.2.2.2.1 hdc.2.2.2.2.2.1
      hdc.2.2.2.2.2.2.2.1 hdc.2.2.2.2.2.2.2.2.1 hμ ht le_rfl hρ_lt ht_inv (hiter k hk.2).1
    have hcontr₂ := pagm_prox_contraction hdc.1 hdc.2.2.1 hdc.2.2.2.2.1 hdc.2.2.2.2.2.2.1
      hdc.2.2.2.2.2.2.2.1 hdc.2.2.2.2.2.2.2.2.2.1 hμ ht le_rfl hρ_lt ht_inv (hiter k hk.2).2.1
    have hz_prev := (hiter (k - 1) (lt_of_le_of_lt (Nat.sub_le k 1) hk.2)).2.2
    rw [hk_prev] at hz_prev
    have he := pagm_prox_err_step hwc₁ hc₁ hwc₂ hc₂ hμ hρ_nn hρ_lt ht ht_inv hγ_pos hγ_sq
      hz_prev hcontr₁ hcontr₂
    have he' : δ k ≤ (1 - θ ^ 2 / 3) * δ (k - 1) + (θ ^ 2 / 21) * Δ (k - 1) := by
      simpa only [δ, Δ, hk_prev] using he
    have hmul := mul_le_mul_of_nonneg_left he'
      (show 0 ≤ (147 * γ) / (32 * μ ^ 2 * θ ^ 2) by positivity)
    have hid : ((147 * γ) / (32 * μ ^ 2 * θ ^ 2)) *
        ((1 - θ ^ 2 / 3) * δ (k - 1) + (θ ^ 2 / 21) * Δ (k - 1) - δ k) +
        (3 * γ / (2 * μ ^ 2)) * δ k - (γ / (4 * μ ^ 2)) * Δ k =
        (γ / μ ^ 2) * ((7 / 32) * (Δ (k - 1) - Δ k) +
          (147 / (32 * θ ^ 2) - 3 / 2) * (δ (k - 1) - δ k)) -
        (γ / μ ^ 2) * ((1 / 32) * (Δ k + δ (k - 1))) := by
      field_simp [hμ.ne', hθ_pos.ne']; ring
    dsimp only [f₁, f₂, δ, Δ] at hd hmul hid ⊢
    linarith only [hd, hmul, hid]
  have hsum_Ico := Finset.sum_le_sum hk_bound
  have hdecomp : Finset.range K = insert 0 (Finset.Ico 1 K) := by
    ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hΔ_split : ∑ k ∈ Finset.range K, Δ k = Δ 0 + ∑ k ∈ Finset.Ico 1 K, Δ k := by
    rw [hdecomp, Finset.sum_insert (by simp)]
  have hδ_prev_eq : ∑ k ∈ Finset.Ico 1 K, δ (k - 1) = ∑ j ∈ Finset.range (K - 1), δ j := by
    refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
    · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  have hδ_split : ∑ k ∈ Finset.range K, δ k = ∑ k ∈ Finset.Ico 1 K, δ (k - 1) + δ (K - 1) := by
    rw [hδ_prev_eq, ← Finset.sum_range_succ, Nat.sub_add_cancel hK]
  have htel_Δ : (7 / 32) * Δ 0 + ∑ k ∈ Finset.Ico 1 K, (7 / 32) * (Δ (k - 1) - Δ k) ≤
      (14 / 32) * Δ 0 := by
    rw [← Finset.mul_sum, sum_Ico_one_sub Δ hK]
    have hΔK_nn : 0 ≤ (7 / 32) * Δ (K - 1) := by positivity
    linarith only [hΔK_nn,
      show (7 / 32) * Δ 0 + (7 / 32) * (Δ 0 - Δ (K - 1)) =
        (14 / 32) * Δ 0 - (7 / 32) * Δ (K - 1) by ring]
  have hcoef_ge : 1 / 32 ≤ 147 / (32 * θ ^ 2) - 3 / 2 := by
    have h147 : 147 / 32 ≤ 147 / (32 * θ ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith only [hθ_sq_le]
    linarith only [h147]
  have htel_δ : (3 / 2) * δ 0 +
      ∑ k ∈ Finset.Ico 1 K, (147 / (32 * θ ^ 2) - 3 / 2) * (δ (k - 1) - δ k) +
        (1 / 32) * δ (K - 1) ≤ (147 / (32 * θ ^ 2)) * δ 0 := by
    rw [← Finset.mul_sum, sum_Ico_one_sub δ hK]
    have hδK_nn : 0 ≤ δ (K - 1) := by dsimp only [δ]; positivity
    have hm := mul_le_mul_of_nonneg_right hcoef_ge hδK_nn
    linarith only [hm,
      show (3 / 2) * δ 0 + (147 / (32 * θ ^ 2) - 3 / 2) * (δ 0 - δ (K - 1)) =
        (147 / (32 * θ ^ 2)) * δ 0 - (147 / (32 * θ ^ 2) - 3 / 2) * δ (K - 1) by ring]
  have htel_env : (dcMoreauEnvelope f₁ f₂ μ (z 0) - dcMoreauEnvelope f₁ f₂ μ (z 1)) +
      ∑ k ∈ Finset.Ico 1 K,
        (dcMoreauEnvelope f₁ f₂ μ (z k) - dcMoreauEnvelope f₁ f₂ μ (z (k + 1))) =
        dcMoreauEnvelope f₁ f₂ μ (z 0) - dcMoreauEnvelope f₁ f₂ μ (z K) := by
    have hsum := Finset.sum_range_sub' (fun k ↦ dcMoreauEnvelope f₁ f₂ μ (z k)) K
    rwa [hdecomp, Finset.sum_insert (by simp)] at hsum
  have hcomb : (γ / μ ^ 2) * ((1 / 32) * ∑ k ∈ Finset.range K, (Δ k + δ k)) ≤
      (γ / μ ^ 2) * ((147 / (32 * θ ^ 2)) * δ 0 + (14 / 32) * Δ 0) +
        (dcMoreauEnvelope f₁ f₂ μ (z 0) - dcMoreauEnvelope f₁ f₂ μ (z K)) := by
    have hgam_nn : 0 ≤ γ / μ ^ 2 := by positivity
    have hm1 := mul_le_mul_of_nonneg_left htel_Δ hgam_nn
    have hm2 := mul_le_mul_of_nonneg_left htel_δ hgam_nn
    have hΔ_sc := congrArg (fun x ↦ ((γ / μ ^ 2) * (1 / 32)) * x) hΔ_split
    have hδ_sc := congrArg (fun x ↦ ((γ / μ ^ 2) * (1 / 32)) * x) hδ_split
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← mul_assoc]
      at h0_bound hsum_Ico hΔ_sc hδ_sc hm1 hm2 htel_env ⊢
    linarith only [h0_bound, hsum_Ico, hΔ_sc, hδ_sc, hm1, hm2, htel_env]
  have hmul := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ (32 * μ ^ 2) / γ by positivity)
  have hlhs : ((32 * μ ^ 2) / γ) *
      ((γ / μ ^ 2) * ((1 / 32) * ∑ k ∈ Finset.range K, (Δ k + δ k))) =
        ∑ k ∈ Finset.range K, (Δ k + δ k) := by field_simp [hμ.ne', hγ_pos.ne']
  have hrhs : ((32 * μ ^ 2) / γ) *
      ((γ / μ ^ 2) * ((147 / (32 * θ ^ 2)) * δ 0 + (14 / 32) * Δ 0) +
        (dcMoreauEnvelope f₁ f₂ μ (z 0) - dcMoreauEnvelope f₁ f₂ μ (z K))) =
      (147 / θ ^ 2) * δ 0 + 14 * Δ 0 +
        (32 * μ ^ 2 / γ) * (dcMoreauEnvelope f₁ f₂ μ (z 0) - dcMoreauEnvelope f₁ f₂ μ (z K)) := by
    field_simp [hμ.ne', hγ_pos.ne']
  linarith only [hmul, hlhs, hrhs]

private lemma pagm_terminal_prox_diff_sq_le [CompleteSpace E] {h₁ h₂ : F → ℝ} {g₁ g₂ : E → F}
    {L β C_g μ C₁ : ℝ} (hdc : IsDCCompositionalObj h₁ h₂ g₁ g₂ L β C_g)
    (hμ : 0 < μ) (hμρ : μ * (L * β) < 1) {z_last : E}
    (hC₁_1 : h₁ (g₁ z_last) - sInf (Set.range fun x ↦ h₁ (g₁ x)) ≤ C₁)
    (hC₁_2 : h₂ (g₂ z_last) - sInf (Set.range fun x ↦ h₂ (g₂ x)) ≤ C₁) :
    ‖weakProximalPoint (fun x ↦ h₁ (g₁ x)) μ z_last -
      weakProximalPoint (fun x ↦ h₂ (g₂ x)) μ z_last‖ ^ 2 ≤ 8 * μ * C₁ := by
  let f₁ : E → ℝ := fun x ↦ h₁ (g₁ x)
  let f₂ : E → ℝ := fun x ↦ h₂ (g₂ x)
  have hdec₁ := add_norm_sub_sq_le_self_of_mem_realProximalSet hμ
    (weakProximalPoint_mem_realProximalSet
      hdc.isWeaklyConvex_left hdc.continuous_left hμ hμρ z_last)
  have hdec₂ := add_norm_sub_sq_le_self_of_mem_realProximalSet hμ
    (weakProximalPoint_mem_realProximalSet
      hdc.isWeaklyConvex_right hdc.continuous_right hμ hμρ z_last)
  have hinf₁ : sInf (Set.range f₁) ≤ f₁ (weakProximalPoint f₁ μ z_last) :=
    csInf_le (bddBelow_range_comp_of_lipschitz_bounded hdc.1 hdc.2.2.2.1
      hdc.2.2.2.2.2.2.2.2.2.2.2.1) ⟨_, rfl⟩
  have hinf₂ : sInf (Set.range f₂) ≤ f₂ (weakProximalPoint f₂ μ z_last) :=
    csInf_le (bddBelow_range_comp_of_lipschitz_bounded hdc.1 hdc.2.2.2.2.1
      hdc.2.2.2.2.2.2.2.2.2.2.2.2) ⟨_, rfl⟩
  have hsq₁ : ‖weakProximalPoint f₁ μ z_last - z_last‖ ^ 2 ≤ 2 * μ * C₁ := by
    have h2 := mul_le_mul_of_nonneg_left (show (1 / (2 * μ)) *
      ‖weakProximalPoint f₁ μ z_last - z_last‖ ^ 2 ≤ C₁ by linarith only [hdec₁, hinf₁, hC₁_1])
      (show (0 : ℝ) ≤ 2 * μ by positivity)
    rwa [show (2 * μ) * ((1 / (2 * μ)) * ‖weakProximalPoint f₁ μ z_last - z_last‖ ^ 2) =
      ‖weakProximalPoint f₁ μ z_last - z_last‖ ^ 2 by field_simp [hμ.ne']] at h2
  have hsq₂ : ‖weakProximalPoint f₂ μ z_last - z_last‖ ^ 2 ≤ 2 * μ * C₁ := by
    have h2 := mul_le_mul_of_nonneg_left (show (1 / (2 * μ)) *
      ‖weakProximalPoint f₂ μ z_last - z_last‖ ^ 2 ≤ C₁ by linarith only [hdec₂, hinf₂, hC₁_2])
      (show (0 : ℝ) ≤ 2 * μ by positivity)
    rwa [show (2 * μ) * ((1 / (2 * μ)) * ‖weakProximalPoint f₂ μ z_last - z_last‖ ^ 2) =
      ‖weakProximalPoint f₂ μ z_last - z_last‖ ^ 2 by field_simp [hμ.ne']] at h2
  rw [show weakProximalPoint f₁ μ z_last - weakProximalPoint f₂ μ z_last =
    (weakProximalPoint f₁ μ z_last - z_last) - (weakProximalPoint f₂ μ z_last - z_last) by module]
  linarith only [hsq₁, hsq₂, norm_sub_sq_le_two_mul
    (weakProximalPoint f₁ μ z_last - z_last) (weakProximalPoint f₂ μ z_last - z_last)]

private theorem pagm_stochastic_nearly_critical_max_mu [CompleteSpace E] {h₁ h₂ : F → ℝ}
    {g₁ g₂ : E → F} {L β C_g μ t γ C₁ C ε : ℝ} {K : ℕ} {x₁ x₂ z : ℕ → E}
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {τ : Ω → Fin K}
    (hdc : IsDCCompositionalObj h₁ h₂ g₁ g₂ L β C_g)
    (hμ_inv : max 1 (L * β) < 1 / μ) (ht : 0 < t) (ht_inv : 1 / μ + L * β ≤ 1 / t)
    (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ min (1 / (4 * (2 / (μ - μ ^ 2 * (L * β)))))
      (Real.sqrt (t ^ 3 * (1 / μ - L * β) ^ 5 * μ ^ 4 /
        (48 * (1 - t ^ 2 * (1 / μ - L * β) ^ 2)))))
    (hiter : IsPAGMIterates h₁ h₂ g₁ g₂ μ t γ K x₁ x₂ z)
    (hK : 1 ≤ K)
    (hC₁_1 : h₁ (g₁ (z (K - 1))) - sInf (Set.range fun x ↦ h₁ (g₁ x)) ≤ C₁)
    (hC₁_2 : h₂ (g₂ (z (K - 1))) - sInf (Set.range fun x ↦ h₂ (g₂ x)) ≤ C₁)
    (hC : dcMoreauEnvelope (fun x ↦ h₁ (g₁ x)) (fun x ↦ h₂ (g₂ x)) μ (z 0) -
      dcMoreauEnvelope (fun x ↦ h₁ (g₁ x)) (fun x ↦ h₂ (g₂ x)) μ (z K) ≤ C)
    (hε : 0 < ε)
    (hK_ge :
      let f₁ : E → ℝ := fun x ↦ h₁ (g₁ x)
      let f₂ : E → ℝ := fun x ↦ h₂ (g₂ x)
      let θ : ℝ := t * (1 / μ - L * β)
      let δ₀ : ℝ := ‖x₁ 1 - weakProximalPoint f₁ μ (z 0)‖ ^ 2 +
        ‖x₂ 1 - weakProximalPoint f₂ μ (z 0)‖ ^ 2
      let Δ₀ : ℝ := ‖weakProximalPoint f₁ μ (z 0) - weakProximalPoint f₂ μ (z 0)‖ ^ 2
      max (784 * δ₀ / θ ^ 2)
        (max (56 * Δ₀) (max (1568 * μ * C₁) (128 * μ ^ 2 * C / γ))) /
          (μ ^ 2 * ε ^ 2) ≤ (K : ℝ))
    (hτ : IsUniformFinSample ℙ τ) :
    IsStochasticNearlyCritical ℙ (fun x ↦ h₁ (g₁ x)) (fun x ↦ h₂ (g₂ x))
      (max ε (2 * μ * ε)) (fun ω ↦ x₁ ((τ ω).val + 1)) := by
  let f₁ : E → ℝ := fun x ↦ h₁ (g₁ x)
  let f₂ : E → ℝ := fun x ↦ h₂ (g₂ x)
  set ρ : ℝ := L * β
  set c : ℝ := 1 / μ - ρ
  set θ : ℝ := t * c
  have h1_lt : 1 < 1 / μ := lt_of_le_of_lt (le_max_left _ _) hμ_inv
  have hρ_lt : ρ < 1 / μ := lt_of_le_of_lt (le_max_right _ _) hμ_inv
  have hμ : 0 < μ := one_div_pos.1 (zero_lt_one.trans h1_lt)
  have hμρ : μ * ρ < 1 := (lt_div_iff₀' hμ).1 hρ_lt
  have hθ_pos : 0 < θ := mul_pos ht (sub_pos.2 hρ_lt)
  have hθ_le_one : θ ≤ 1 := by
    have hρ_nn : 0 ≤ ρ := mul_nonneg hdc.1 hdc.2.2.2.2.2.2.2.1
    have hmul := mul_le_mul_of_nonneg_left
      (show c ≤ 1 / t by dsimp only [c]; linarith only [ht_inv, hρ_nn]) ht.le
    rwa [mul_one_div_cancel ht.ne'] at hmul
  have hden_ne : 48 * (1 - t ^ 2 * c ^ 2) ≠ 0 := by
    intro h0
    have hγ_sqrt := hγ_le.trans (min_le_right _ _)
    rw [h0, div_zero, Real.sqrt_zero] at hγ_sqrt
    linarith only [hγ_pos, hγ_sqrt]
  have hden_pos : 0 < 48 * (1 - t ^ 2 * c ^ 2) := by
    have hnn : 0 ≤ 48 * (1 - t ^ 2 * c ^ 2) := by
      have : t ^ 2 * c ^ 2 ≤ 1 := by nlinarith only [hθ_pos, hθ_le_one, show t * c = θ from rfl]
      linarith only [this]
    exact lt_of_le_of_ne hnn (Ne.symm hden_ne)
  have hγ_sq : γ ^ 2 * (48 * (1 - θ ^ 2)) ≤ θ ^ 3 * c ^ 2 * μ ^ 4 := by
    have hsq := pow_le_pow_left₀ hγ_pos.le (hγ_le.trans (min_le_right _ _)) 2
    have hnum_nn : 0 ≤ t ^ 3 * c ^ 5 * μ ^ 4 := by
      have : 0 < c := sub_pos.2 hρ_lt; positivity
    rw [Real.sq_sqrt (div_nonneg hnum_nn hden_pos.le), le_div_iff₀ hden_pos] at hsq
    rw [show 48 * (1 - θ ^ 2) = 48 * (1 - t ^ 2 * c ^ 2) by simp only [θ]; ring,
      show θ ^ 3 * c ^ 2 * μ ^ 4 = t ^ 3 * c ^ 5 * μ ^ 4 by simp only [θ]; ring]
    exact hsq
  let δ : ℕ → ℝ := fun j ↦
    ‖x₁ (j + 1) - weakProximalPoint f₁ μ (z j)‖ ^ 2 +
      ‖x₂ (j + 1) - weakProximalPoint f₂ μ (z j)‖ ^ 2
  let Δ : ℕ → ℝ := fun j ↦
    ‖weakProximalPoint f₁ μ (z j) - weakProximalPoint f₂ μ (z j)‖ ^ 2
  have hlyap := pagm_lyapunov_sum hdc hμ_inv ht ht_inv hγ_pos
    (hγ_le.trans (min_le_left _ _)) hγ_sq hK hiter
  have hΔK := pagm_terminal_prox_diff_sq_le hdc hμ hμρ hC₁_1 hC₁_2
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K from hK)
  have havg_bound : (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, (Δ k + δ k) ≤ (μ * ε) ^ 2 := by
    set M : ℝ := max (784 * δ 0 / θ ^ 2)
      (max (56 * Δ 0) (max (1568 * μ * C₁) (128 * μ ^ 2 * C / γ)))
    have hδ0_nn : 0 ≤ δ 0 := by dsimp only [δ]; positivity
    have hΔ0_nn : 0 ≤ Δ 0 := sq_nonneg _
    have hM1 : 147 / θ ^ 2 * δ 0 ≤ M / 4 := by
      have h147 : 147 / θ ^ 2 * δ 0 ≤ 196 / θ ^ 2 * δ 0 :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg θ)) hδ0_nn
      linarith only [h147, show 784 * δ 0 / θ ^ 2 ≤ M from le_max_left _ _,
        show 196 / θ ^ 2 * δ 0 = (784 * δ 0 / θ ^ 2) / 4 by ring]
    have hM2 : 14 * Δ 0 ≤ M / 4 := by
      linarith only [show 56 * Δ 0 ≤ M from (le_max_left _ _).trans (le_max_right _ _)]
    have hM3 : 392 * μ * C₁ ≤ M / 4 := by
      linarith only [show 1568 * μ * C₁ ≤ M from
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))]
    have hM4 : (32 * μ ^ 2 / γ) * C ≤ M / 4 := by
      linarith only [show 128 * μ ^ 2 * C / γ ≤ M from
        (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
        show (32 * μ ^ 2 / γ) * C = (128 * μ ^ 2 * C / γ) / 4 by ring]
    have hC_mul := mul_le_mul_of_nonneg_left hC (show (0 : ℝ) ≤ 32 * μ ^ 2 / γ by positivity)
    have hΔK_nn : 0 ≤ Δ (K - 1) := sq_nonneg _
    have hsum_le_M : ∑ k ∈ Finset.range K, (Δ k + δ k) ≤ M := by
      dsimp only [f₁, f₂, θ, δ, Δ] at hlyap hΔK hM1 hM2 hM3 hM4 hC_mul hΔK_nn ⊢
      linarith only [hlyap, hΔK, hM1, hM2, hM3, hM4, hC_mul, hΔK_nn]
    have hM_le_K : M ≤ (K : ℝ) * (μ ^ 2 * ε ^ 2) := (div_le_iff₀ (by positivity)).1 hK_ge
    have hdiv := mul_le_mul_of_nonneg_left (hsum_le_M.trans hM_le_K)
      (show (0 : ℝ) ≤ 1 / (K : ℝ) by positivity)
    rwa [show (1 / (K : ℝ)) * ((K : ℝ) * (μ ^ 2 * ε ^ 2)) = (μ * ε) ^ 2 by
      field_simp [hK_pos.ne']] at hdiv
  let ψ₁ : Fin K → ℝ := fun k ↦ ‖x₁ (k.val + 1) - weakProximalPoint f₁ μ (z k.val)‖
  let ψ₃ : Fin K → ℝ := fun k ↦
    ‖weakProximalPoint f₁ μ (z k.val) - weakProximalPoint f₂ μ (z k.val)‖
  have hE₁ : (∫ ω, ψ₁ (τ ω) ∂ℙ) ≤ μ * ε := by
    have hcs := integral_comp_le_sqrt_integral_sq_of_isUniformFinSample hK hτ ψ₁
    have hsq_le : (∫ ω, (ψ₁ (τ ω)) ^ 2 ∂ℙ) ≤ (μ * ε) ^ 2 := by
      rw [integral_comp_of_isUniformFinSample hK hτ (fun k ↦ (ψ₁ k) ^ 2)]
      have hsum : ∑ k : Fin K, (ψ₁ k) ^ 2 ≤ ∑ k ∈ Finset.range K, (Δ k + δ k) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hΔ_nn : 0 ≤ Δ k.val := sq_nonneg _
        have hδ₂_nn : 0 ≤ ‖x₂ (k.val + 1) - weakProximalPoint f₂ μ (z k.val)‖ ^ 2 := sq_nonneg _
        dsimp only [ψ₁, Δ, δ]; linarith only [hΔ_nn, hδ₂_nn]
      exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans havg_bound
    exact hcs.trans ((Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity)))
  have hE₃ : (∫ ω, ψ₃ (τ ω) ∂ℙ) ≤ μ * ε := by
    have hcs := integral_comp_le_sqrt_integral_sq_of_isUniformFinSample hK hτ ψ₃
    have hsq_le : (∫ ω, (ψ₃ (τ ω)) ^ 2 ∂ℙ) ≤ (μ * ε) ^ 2 := by
      rw [integral_comp_of_isUniformFinSample hK hτ (fun k ↦ (ψ₃ k) ^ 2)]
      have hsum : ∑ k : Fin K, (ψ₃ k) ^ 2 ≤ ∑ k ∈ Finset.range K, (Δ k + δ k) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hδ_nn : 0 ≤ δ k.val := by dsimp only [δ]; positivity
        dsimp only [ψ₃, Δ]; linarith only [hδ_nn]
      exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans havg_bound
    exact hcs.trans ((Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity)))
  have hfn : (fun ω ↦ ‖(1 / μ) • (z (τ ω).val - weakProximalPoint f₁ μ (z (τ ω).val)) -
        (1 / μ) • (z (τ ω).val - weakProximalPoint f₂ μ (z (τ ω).val))‖) =
      fun ω ↦ (1 / μ) * ψ₃ (τ ω) := by
    ext ω
    rw [show (1 / μ) • (z (τ ω).val - weakProximalPoint f₁ μ (z (τ ω).val)) -
        (1 / μ) • (z (τ ω).val - weakProximalPoint f₂ μ (z (τ ω).val)) =
          -((1 / μ) • (weakProximalPoint f₁ μ (z (τ ω).val) -
            weakProximalPoint f₂ μ (z (τ ω).val))) by module,
      norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hint_diff : Integrable (fun ω ↦
      ‖(1 / μ) • (z (τ ω).val - weakProximalPoint f₁ μ (z (τ ω).val)) -
        (1 / μ) • (z (τ ω).val - weakProximalPoint f₂ μ (z (τ ω).val))‖) ℙ := by
    rw [hfn]
    exact (integrable_comp_of_isUniformFinSample hτ ψ₃).const_mul (1 / μ)
  have hint_x₂ : Integrable (fun ω ↦
      ‖x₁ ((τ ω).val + 1) - weakProximalPoint f₂ μ (z (τ ω).val)‖) ℙ :=
    integrable_comp_of_isUniformFinSample hτ
      (fun k : Fin K ↦ ‖x₁ (k.val + 1) - weakProximalPoint f₂ μ (z k.val)‖)
  refine ⟨fun ω ↦ (1 / μ) • (z (τ ω).val - weakProximalPoint f₁ μ (z (τ ω).val)),
    fun ω ↦ (1 / μ) • (z (τ ω).val - weakProximalPoint f₂ μ (z (τ ω).val)),
    fun ω ↦ weakProximalPoint f₁ μ (z (τ ω).val),
    fun ω ↦ weakProximalPoint f₂ μ (z (τ ω).val),
    fun ω ↦ smul_sub_weakProximalPoint_mem_realLimitingSubdiff
      hdc.isWeaklyConvex_left hdc.continuous_left hμ hμρ _,
    fun ω ↦ smul_sub_weakProximalPoint_mem_realLimitingSubdiff
      hdc.isWeaklyConvex_right hdc.continuous_right hμ hμρ _,
    hint_diff, integrable_comp_of_isUniformFinSample hτ ψ₁, hint_x₂, ?_, ?_, ?_⟩
  · rw [hfn, integral_const_mul]
    have hmul := mul_le_mul_of_nonneg_left hE₃ (show (0 : ℝ) ≤ 1 / μ by positivity)
    rw [show (1 / μ) * (μ * ε) = ε by field_simp [hμ.ne']] at hmul
    exact hmul.trans (le_max_left _ _)
  · change (∫ ω, ψ₁ (τ ω) ∂ℙ) ≤ max ε (2 * μ * ε)
    have hnn : 0 ≤ μ * ε := by positivity
    exact (by linarith only [hE₁, hnn] : (∫ ω, ψ₁ (τ ω) ∂ℙ) ≤ 2 * μ * ε).trans (le_max_right _ _)
  · have htri : ∀ ω,
        ‖x₁ ((τ ω).val + 1) - weakProximalPoint f₂ μ (z (τ ω).val)‖ ≤
          ψ₁ (τ ω) + ψ₃ (τ ω) := fun ω ↦ by
      rw [show x₁ ((τ ω).val + 1) - weakProximalPoint f₂ μ (z (τ ω).val) =
          (x₁ ((τ ω).val + 1) - weakProximalPoint f₁ μ (z (τ ω).val)) +
            (weakProximalPoint f₁ μ (z (τ ω).val) - weakProximalPoint f₂ μ (z (τ ω).val)) by
          module]
      exact norm_add_le _ _
    have hint_le : (∫ ω, ‖x₁ ((τ ω).val + 1) - weakProximalPoint f₂ μ (z (τ ω).val)‖ ∂ℙ) ≤
        ∫ ω, (ψ₁ (τ ω) + ψ₃ (τ ω)) ∂ℙ :=
      integral_mono hint_x₂ ((integrable_comp_of_isUniformFinSample hτ ψ₁).add
        (integrable_comp_of_isUniformFinSample hτ ψ₃)) htri
    rw [integral_add (integrable_comp_of_isUniformFinSample hτ ψ₁)
      (integrable_comp_of_isUniformFinSample hτ ψ₃)] at hint_le
    exact (by linarith only [hint_le, hE₁, hE₃] :
      (∫ ω, ‖x₁ ((τ ω).val + 1) - weakProximalPoint f₂ μ (z (τ ω).val)‖ ∂ℙ) ≤
        2 * μ * ε).trans (le_max_right _ _)

/-- **Iteration complexity of PAGM (`Theorem 5.8`)**: under `IsDCCompositionalObj`, with
`1 / μ > max 1 (L * β)`, `0 < t`, `1 / t ≥ 1 / μ + L * β`, `c = 1 / μ - L * β`,
`θ = t * c`, `L_μ = 2 / (μ - μ ^ 2 * (L * β))`,
`0 < γ ≤ min (1 / (4 * L_μ)) (Real.sqrt (t ^ 3 * c ^ 5 * μ ^ 4 / (48 * (1 - t ^ 2 * c ^ 2))))`,
and `K ≥ max (784 * δ₀ / θ ^ 2) (max (56 * Δ₀) (max (1568 * μ * C₁) (128 * μ ^ 2 * C / γ))) /
(μ ^ 2 * ε ^ 2)`, the uniformly sampled iterate `x₁ ((τ ω).val + 1)` is a stochastic nearly
`2ε`-critical point of `h₂ ∘ g₂ - h₁ ∘ g₁`. -/
theorem pagm_stochastic_nearly_critical [CompleteSpace E] {h₁ h₂ : F → ℝ} {g₁ g₂ : E → F}
    {L β C_g μ t γ C₁ C ε : ℝ} {K : ℕ} {x₁ x₂ z : ℕ → E}
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {τ : Ω → Fin K}
    (hdc : IsDCCompositionalObj h₁ h₂ g₁ g₂ L β C_g)
    (hμ_inv : max 1 (L * β) < 1 / μ) (ht : 0 < t) (ht_inv : 1 / μ + L * β ≤ 1 / t)
    (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ min (1 / (4 * (2 / (μ - μ ^ 2 * (L * β)))))
      (Real.sqrt (t ^ 3 * (1 / μ - L * β) ^ 5 * μ ^ 4 /
        (48 * (1 - t ^ 2 * (1 / μ - L * β) ^ 2)))))
    (hiter : IsPAGMIterates h₁ h₂ g₁ g₂ μ t γ K x₁ x₂ z)
    (hK : 1 ≤ K)
    (hC₁_1 : h₁ (g₁ (z (K - 1))) - sInf (Set.range fun x ↦ h₁ (g₁ x)) ≤ C₁)
    (hC₁_2 : h₂ (g₂ (z (K - 1))) - sInf (Set.range fun x ↦ h₂ (g₂ x)) ≤ C₁)
    (hC : dcMoreauEnvelope (fun x ↦ h₁ (g₁ x)) (fun x ↦ h₂ (g₂ x)) μ (z 0) -
      dcMoreauEnvelope (fun x ↦ h₁ (g₁ x)) (fun x ↦ h₂ (g₂ x)) μ (z K) ≤ C)
    (hε : 0 < ε)
    (hK_ge :
      let f₁ : E → ℝ := fun x ↦ h₁ (g₁ x)
      let f₂ : E → ℝ := fun x ↦ h₂ (g₂ x)
      let θ : ℝ := t * (1 / μ - L * β)
      let δ₀ : ℝ := ‖x₁ 1 - weakProximalPoint f₁ μ (z 0)‖ ^ 2 +
        ‖x₂ 1 - weakProximalPoint f₂ μ (z 0)‖ ^ 2
      let Δ₀ : ℝ := ‖weakProximalPoint f₁ μ (z 0) - weakProximalPoint f₂ μ (z 0)‖ ^ 2
      max (784 * δ₀ / θ ^ 2)
        (max (56 * Δ₀) (max (1568 * μ * C₁) (128 * μ ^ 2 * C / γ))) /
          (μ ^ 2 * ε ^ 2) ≤ (K : ℝ))
    (hτ : IsUniformFinSample ℙ τ) :
    IsStochasticNearlyCritical ℙ (fun x ↦ h₁ (g₁ x)) (fun x ↦ h₂ (g₂ x)) (2 * ε)
      (fun ω ↦ x₁ ((τ ω).val + 1)) := by
  have h1_lt : 1 < 1 / μ := lt_of_le_of_lt (le_max_left _ _) hμ_inv
  have hμ : 0 < μ := one_div_pos.1 (zero_lt_one.trans h1_lt)
  have hμ_lt_one : μ < 1 := (one_lt_div hμ).1 h1_lt
  have hbound : max ε (2 * μ * ε) ≤ 2 * ε :=
    max_le (by linarith only [hε]) (by nlinarith only [hμ_lt_one, hε])
  exact (pagm_stochastic_nearly_critical_max_mu hdc hμ_inv ht ht_inv hγ_pos hγ_le hiter hK
    hC₁_1 hC₁_2 hC hε hK_ge hτ).mono hbound

/-- Sharper `ε`-criticality corollary when `2 < 1 / μ` (so `max ε (2 * μ * ε) ≤ ε`). -/
theorem pagm_stochastic_nearly_critical_of_two_lt_inv_mu [CompleteSpace E] {h₁ h₂ : F → ℝ}
    {g₁ g₂ : E → F} {L β C_g μ t γ C₁ C ε : ℝ} {K : ℕ} {x₁ x₂ z : ℕ → E}
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {τ : Ω → Fin K}
    (hdc : IsDCCompositionalObj h₁ h₂ g₁ g₂ L β C_g)
    (hμ_inv : max 2 (L * β) < 1 / μ) (ht : 0 < t) (ht_inv : 1 / μ + L * β ≤ 1 / t)
    (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ min (1 / (4 * (2 / (μ - μ ^ 2 * (L * β)))))
      (Real.sqrt (t ^ 3 * (1 / μ - L * β) ^ 5 * μ ^ 4 /
        (48 * (1 - t ^ 2 * (1 / μ - L * β) ^ 2)))))
    (hiter : IsPAGMIterates h₁ h₂ g₁ g₂ μ t γ K x₁ x₂ z)
    (hK : 1 ≤ K)
    (hC₁_1 : h₁ (g₁ (z (K - 1))) - sInf (Set.range fun x ↦ h₁ (g₁ x)) ≤ C₁)
    (hC₁_2 : h₂ (g₂ (z (K - 1))) - sInf (Set.range fun x ↦ h₂ (g₂ x)) ≤ C₁)
    (hC : dcMoreauEnvelope (fun x ↦ h₁ (g₁ x)) (fun x ↦ h₂ (g₂ x)) μ (z 0) -
      dcMoreauEnvelope (fun x ↦ h₁ (g₁ x)) (fun x ↦ h₂ (g₂ x)) μ (z K) ≤ C)
    (hε : 0 < ε)
    (hK_ge :
      let f₁ : E → ℝ := fun x ↦ h₁ (g₁ x)
      let f₂ : E → ℝ := fun x ↦ h₂ (g₂ x)
      let θ : ℝ := t * (1 / μ - L * β)
      let δ₀ : ℝ := ‖x₁ 1 - weakProximalPoint f₁ μ (z 0)‖ ^ 2 +
        ‖x₂ 1 - weakProximalPoint f₂ μ (z 0)‖ ^ 2
      let Δ₀ : ℝ := ‖weakProximalPoint f₁ μ (z 0) - weakProximalPoint f₂ μ (z 0)‖ ^ 2
      max (784 * δ₀ / θ ^ 2)
        (max (56 * Δ₀) (max (1568 * μ * C₁) (128 * μ ^ 2 * C / γ))) /
          (μ ^ 2 * ε ^ 2) ≤ (K : ℝ))
    (hτ : IsUniformFinSample ℙ τ) :
    IsStochasticNearlyCritical ℙ (fun x ↦ h₁ (g₁ x)) (fun x ↦ h₂ (g₂ x)) ε
      (fun ω ↦ x₁ ((τ ω).val + 1)) := by
  have h2_lt : 2 < 1 / μ := lt_of_le_of_lt (le_max_left _ _) hμ_inv
  have hμ_inv1 : max 1 (L * β) < 1 / μ :=
    max_lt (by linarith only [h2_lt]) (lt_of_le_of_lt (le_max_right _ _) hμ_inv)
  have hμ : 0 < μ := one_div_pos.1 (by linarith only [h2_lt])
  have h2μ_lt_one : 2 * μ < 1 := by
    have := (lt_div_iff₀ hμ).1 h2_lt
    linarith only [this]
  have hbound : max ε (2 * μ * ε) ≤ ε := max_le le_rfl (by nlinarith only [h2μ_lt_one, hε])
  exact (pagm_stochastic_nearly_critical_max_mu hdc hμ_inv1 ht ht_inv hγ_pos hγ_le hiter hK
    hC₁_1 hC₁_2 hC hε hK_ge hτ).mono hbound

end PAGMConvergence

end Papers.arxiv_2411_14342
