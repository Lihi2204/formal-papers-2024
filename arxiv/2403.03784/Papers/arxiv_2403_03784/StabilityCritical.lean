/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqing Wang, Yuan Zhou, "A quantitative
   second order Sobolev regularity for (inhmogeneous) normalized $p(\cdot)$-Laplace equations",
   arXiv:2403.03784v1, https://arxiv.org/abs/2403.03784. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.NormalizedPLaplace.Viscosity

import PaperLib.Analysis.Viscosity.Semijet
import Papers.arxiv_2403_03784.StabilityCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Crandall–Lions Stability: Noncritical, Easy-Critical, and $p(x_0) > 2$ Regimes

Touching-point passage from classical regularized solutions to viscosity supersolutions of
$-\Delta^N_{p(\cdot)} u = g - u$ in the noncritical case $\nabla \varphi(x_0) \ne 0$, the easy
critical-point regimes ($p(x_0) = 2$, $p(x_0) > 2$ with $\lambda_{\min}(X) \le 0$, or
$p(x_0) < 2$ with $\lambda_{\max}(X) \ge 0$), and the positive-definite critical-point regime
$p(x_0) > 2$ with $\lambda_{\min}(X) > 0$.

## Main declarations

* `Papers.arxiv_2403_03784.touches_sub_pow_four_seq`.
* `Papers.arxiv_2403_03784.perturbed_min_seq_nonzero_grad_step`.

## Source correspondence

* Section 4 stability step (`\label{vvv}`, `main.tex` L1604–1606) of `arXiv:2403.03784v1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_03784

open Filter InnerProductSpace MeasureTheory Metric PaperLib.NormalizedPLaplace Set TauCeti
  TauCeti.PDE Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

section StabilityRegimes

private lemma tendsto_comp_of_tendstoLocallyUniformlyOn {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {F : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : TendstoLocallyUniformlyOn F f atTop Ω) (hf : ContinuousOn f Ω)
    {xs : ℕ → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω)
    (hxs : Tendsto xs atTop (𝓝 x₀)) :
    Tendsto (fun k ↦ F k (xs k)) atTop (𝓝 (f x₀)) :=
  hF.tendsto_comp (hf.continuousWithinAt hx₀) hx₀
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within xs hxs
      (hxs.eventually (hΩ.mem_nhds hx₀)))

/-- Strict quartic perturbation and touching-sequence extraction for classical regularized
solutions converging locally uniformly on open `Ω`. -/
lemma touches_sub_pow_four_seq {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k)
    {p_k g_k v_k : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {p g u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp_conv : TendstoLocallyUniformlyOn p_k p atTop Ω) (hp_cont : ContinuousOn p Ω)
    (hp_gt1 : ∀ x ∈ Ω, 1 < p x)
    (hg_conv : TendstoLocallyUniformlyOn g_k g atTop Ω) (hg_cont : ContinuousOn g Ω)
    (hv_conv : TendstoLocallyUniformlyOn v_k u atTop Ω)
    (hv_sol : ∀ k, IsClassicalRegNormalizedPLaplaceSolution Ω (p_k k) (g_k k) (ε k) (v_k k))
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : y₀ ∈ Ω)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiffOn ℝ 2 ψ Ω)
    (htouch : TouchesFromBelowOn Ω u ψ y₀) :
    ∃ (ψ_tilde : EuclideanSpace ℝ (Fin n) → ℝ) (xs : ℕ → EuclideanSpace ℝ (Fin n)),
      Tendsto xs atTop (𝓝 y₀) ∧
      Tendsto (fun k ↦ p_k k (xs k)) atTop (𝓝 (p y₀)) ∧
      Tendsto (fun k ↦ g_k k (xs k) - v_k k (xs k)) atTop (𝓝 (g y₀ - u y₀)) ∧
      Tendsto (fun k ↦ ∇ ψ_tilde (xs k)) atTop (𝓝 (∇ ψ y₀)) ∧
      Tendsto (fun k ↦ TauCeti.hessianOperator ψ_tilde (xs k)) atTop
        (𝓝 (TauCeti.hessianOperator ψ y₀)) ∧
      ∀ᶠ k in atTop,
        g_k k (xs k) - v_k k (xs k) ≤
          regNormalizedPLaplaceOp (p_k k (xs k)) (ε k) (∇ ψ_tilde (xs k))
            (TauCeti.hessianOperator ψ_tilde (xs k)) := by
  have hv_cont : ∀ k, ContinuousOn (v_k k) Ω := fun k ↦
    (isClassicalRegNormalizedPLaplaceSolution_iff.mp (hv_sol k)).1.continuousOn
  have hu_cont : ContinuousOn u Ω := hv_conv.continuousOn (.of_forall hv_cont)
  obtain ⟨hc₀_cd, hc₀_grad0, hc₀_hess0⟩ := norm_sub_pow_four_props y₀
  let ψ_tilde : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ψ y - ‖y - y₀‖ ^ 4
  have hψt_cd : ContDiffOn ℝ 2 ψ_tilde Ω :=
    hψ.sub ((hc₀_cd.of_le (by simp)).contDiffOn)
  have hstrict : StrictTouchesFromBelowOn Ω u ψ_tilde y₀ := by
    rw [touchesFromBelowOn_iff] at htouch
    rw [strictTouchesFromBelowOn_iff]
    refine ⟨hy₀, by simp [ψ_tilde, htouch.2.1], htouch.2.2.mono fun y hy hne ↦ ?_⟩
    have hpos : 0 < ‖y - y₀‖ ^ 4 := pow_pos (norm_sub_pos_iff.mpr hne) 4
    dsimp [ψ_tilde]
    linarith
  have hψt_cont : ∀ᶠ x in 𝓝 y₀, ContinuousAt ψ_tilde x :=
    Filter.Eventually.mono (hΩ.mem_nhds hy₀) fun x hx ↦
      hψt_cd.continuousOn.continuousAt (hΩ.mem_nhds hx)
  obtain ⟨N₁, xs, hxs_lim, hxs_touch⟩ :=
    exists_touchesFromBelowOn_of_tendstoLocallyUniformlyOn hΩ hv_cont hv_conv hψt_cont hstrict
  have hp_xs := tendsto_comp_of_tendstoLocallyUniformlyOn hΩ hp_conv hp_cont hy₀ hxs_lim
  have hg_xs := tendsto_comp_of_tendstoLocallyUniformlyOn hΩ hg_conv hg_cont hy₀ hxs_lim
  have hv_xs := tendsto_comp_of_tendstoLocallyUniformlyOn hΩ hv_conv hu_cont hy₀ hxs_lim
  have hψt_at : ContDiffAt ℝ 2 ψ_tilde y₀ := hψt_cd.contDiffAt (hΩ.mem_nhds hy₀)
  have hgrad_at : ∇ ψ_tilde y₀ = ∇ ψ y₀ := by
    have hd1 : DifferentiableAt ℝ ψ y₀ :=
      (hψ.contDiffAt (hΩ.mem_nhds hy₀)).differentiableAt (by norm_num)
    have hd2 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - y₀‖ ^ 4) y₀ :=
      hc₀_cd.differentiable (by simp) y₀
    rw [show ψ_tilde = ψ - fun y ↦ ‖y - y₀‖ ^ 4 from rfl,
      TauCeti.gradient_sub hd1 hd2, hc₀_grad0, sub_zero]
  have hhess_at : TauCeti.hessianOperator ψ_tilde y₀ = TauCeti.hessianOperator ψ y₀ := by
    have h_ev : ∇ ψ_tilde =ᶠ[𝓝 y₀]
        ∇ ψ - ∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - y₀‖ ^ 4) := by
      filter_upwards [hΩ.mem_nhds hy₀] with y hy
      exact TauCeti.gradient_sub
        ((hψ.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num))
        (hc₀_cd.differentiable (by simp) y)
    have hd1 : DifferentiableAt ℝ (∇ ψ) y₀ :=
      ((hψ.contDiffAt (hΩ.mem_nhds hy₀)).gradient_right (m := 1) le_rfl).differentiableAt
        one_ne_zero
    have hd2 : DifferentiableAt ℝ (∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - y₀‖ ^ 4)) y₀ :=
      ((hc₀_cd.contDiffAt (x := y₀)).gradient_right (m := 1)
        (by simp)).differentiableAt one_ne_zero
    rw [← TauCeti.fderiv_gradient, h_ev.fderiv_eq, fderiv_sub hd1 hd2, TauCeti.fderiv_gradient,
      TauCeti.fderiv_gradient, hc₀_hess0, sub_zero]
  have hgrad_xs : Tendsto (fun k ↦ ∇ ψ_tilde (xs k)) atTop (𝓝 (∇ ψ y₀)) := by
    rw [← hgrad_at]
    exact (hψt_at.gradient_right (m := 1) le_rfl).continuousAt.tendsto.comp hxs_lim
  have hhess_xs : Tendsto (fun k ↦ TauCeti.hessianOperator ψ_tilde (xs k)) atTop
      (𝓝 (TauCeti.hessianOperator ψ y₀)) := by
    rw [← hhess_at, show TauCeti.hessianOperator ψ_tilde = fderiv ℝ (∇ ψ_tilde) from
      funext fun y ↦ (TauCeti.fderiv_gradient ψ_tilde y).symm]
    exact (hψt_at.continuousAt_fderiv_gradient le_rfl).tendsto.comp hxs_lim
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hp_xs.eventually (Ioi_mem_nhds (hp_gt1 y₀ hy₀)))
  refine ⟨ψ_tilde, xs, hxs_lim, hp_xs, hg_xs.sub hv_xs, hgrad_xs, hhess_xs, ?_⟩
  rw [eventually_atTop]
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  obtain ⟨hxk_Ω, htouch_k⟩ := hxs_touch k ((le_max_left N₁ N₂).trans hk)
  let ψ_k : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ψ_tilde y + (v_k k (xs k) - ψ_tilde (xs k))
  have hψk_at : ContDiffAt ℝ 2 ψ_k (xs k) :=
    (hψt_cd.contDiffAt (hΩ.mem_nhds hxk_Ω)).add contDiffAt_const
  have hvk_at : ContDiffAt ℝ 2 (v_k k) (xs k) :=
    (isClassicalRegNormalizedPLaplaceSolution_iff.mp (hv_sol k)).1.contDiffAt (hΩ.mem_nhds hxk_Ω)
  obtain ⟨hgrad_k, hhess_k⟩ := eq_gradient_and_hessianOperator_le_of_mem_lowerSemijet hΩ hvk_at
    (mem_lowerSemijet_of_touchesFromBelowOn hψk_at htouch_k)
  have hgrad_ψk : ∇ ψ_k = ∇ ψ_tilde := by funext y; simp [ψ_k, gradient, fderiv_add_const]
  have hhess_ψk : TauCeti.hessianOperator ψ_k (xs k) =
      TauCeti.hessianOperator ψ_tilde (xs k) := by
    rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient, hgrad_ψk]
  have hgrad_eq : ∇ ψ_tilde (xs k) = ∇ (v_k k) (xs k) := by rw [← hgrad_ψk]; exact hgrad_k
  have hhess_le : ∀ v, ⟪TauCeti.hessianOperator ψ_tilde (xs k) v, v⟫_ℝ ≤
      ⟪TauCeti.hessianOperator (v_k k) (xs k) v, v⟫_ℝ := fun v ↦ by
    rw [← hhess_ψk]; exact hhess_k v
  have hpde := (isClassicalRegNormalizedPLaplaceSolution_iff.mp (hv_sol k)).2 (xs k) hxk_Ω
  rw [← hgrad_eq] at hpde
  have hmono := regNormalizedPLaplaceOp_antitone hn
    (hN₂ k ((le_max_right N₁ N₂).trans hk)) (hε k) (∇ ψ_tilde (xs k)) hhess_le
  linarith

/-- Noncritical touching-point stability when $\nabla \psi(y_0) \ne 0$. -/
lemma negNormalizedPLaplaceUpper_touch_of_grad_ne_zero {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0))
    {p_k g_k v_k : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {p g u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp_conv : TendstoLocallyUniformlyOn p_k p atTop Ω) (hp_cont : ContinuousOn p Ω)
    (hp_gt1 : ∀ x ∈ Ω, 1 < p x)
    (hg_conv : TendstoLocallyUniformlyOn g_k g atTop Ω) (hg_cont : ContinuousOn g Ω)
    (hv_conv : TendstoLocallyUniformlyOn v_k u atTop Ω)
    (hv_sol : ∀ k, IsClassicalRegNormalizedPLaplaceSolution Ω (p_k k) (g_k k) (ε k) (v_k k))
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : y₀ ∈ Ω)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiffOn ℝ 2 ψ Ω)
    (htouch : TouchesFromBelowOn Ω u ψ y₀) (hgrad_ne : ∇ ψ y₀ ≠ 0) :
    g y₀ - u y₀ ≤ negNormalizedPLaplaceUpper (p y₀) (∇ ψ y₀) (TauCeti.hessianOperator ψ y₀) := by
  obtain ⟨ψ_tilde, xs, _, hp_xs, hlhs_lim, hgrad_xs, hhess_xs, hev⟩ :=
    touches_sub_pow_four_seq hn hΩ hε hp_conv hp_cont hp_gt1 hg_conv hg_cont hv_conv hv_sol
      hy₀ hψ htouch
  have hrhs_lim : Tendsto (fun k ↦
      regNormalizedPLaplaceOp (p_k k (xs k)) (ε k) (∇ ψ_tilde (xs k))
        (TauCeti.hessianOperator ψ_tilde (xs k))) atTop
      (𝓝 (negNormalizedPLaplaceUpper (p y₀) (∇ ψ y₀) (TauCeti.hessianOperator ψ y₀))) := by
    rw [negNormalizedPLaplaceUpper_of_ne_zero _ hgrad_ne, regNormalizedPLaplaceOp_def, add_zero]
    simp_rw [regNormalizedPLaplaceOp_def]
    have htr_lim : Tendsto (fun k ↦
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
          (TauCeti.hessianOperator ψ_tilde (xs k)).toLinearMap) atTop
        (𝓝 (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
          (TauCeti.hessianOperator ψ y₀).toLinearMap)) :=
      (continuous_trace_clm n).continuousAt.tendsto.comp hhess_xs
    have hinner_lim : Tendsto (fun k ↦
        ⟪TauCeti.hessianOperator ψ_tilde (xs k) (∇ ψ_tilde (xs k)), ∇ ψ_tilde (xs k)⟫_ℝ) atTop
        (𝓝 ⟪TauCeti.hessianOperator ψ y₀ (∇ ψ y₀), ∇ ψ y₀⟫_ℝ) :=
      ((continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
        (hhess_xs.prodMk_nhds hgrad_xs)).inner hgrad_xs
    have hden_lim : Tendsto (fun k ↦ ‖∇ ψ_tilde (xs k)‖ ^ 2 + ε k) atTop (𝓝 (‖∇ ψ y₀‖ ^ 2)) := by
      simpa using (hgrad_xs.norm.pow 2).add hε_lim
    have hden_nz : ‖∇ ψ y₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hgrad_ne)
    exact htr_lim.neg.sub ((hp_xs.sub tendsto_const_nhds).mul (hinner_lim.div hden_lim hden_nz))
  exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hev

/-- Critical-point stability in the easy sign regimes: $p(x_0) = 2$, $p(x_0) > 2$ with
$\lambda_{\min}(D^2\varphi(x_0)) \le 0$, or $p(x_0) < 2$ with
$\lambda_{\max}(D^2\varphi(x_0)) \ge 0$. -/
lemma negNormalizedPLaplaceUpper_touch_of_easy_crit {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k)
    {p_k g_k v_k : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {p g u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp_conv : TendstoLocallyUniformlyOn p_k p atTop Ω) (hp_cont : ContinuousOn p Ω)
    (hp_gt1 : ∀ x ∈ Ω, 1 < p x)
    (hg_conv : TendstoLocallyUniformlyOn g_k g atTop Ω) (hg_cont : ContinuousOn g Ω)
    (hv_conv : TendstoLocallyUniformlyOn v_k u atTop Ω)
    (hv_sol : ∀ k, IsClassicalRegNormalizedPLaplaceSolution Ω (p_k k) (g_k k) (ε k) (v_k k))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω)
    (htouch : TouchesFromBelowOn Ω u φ x₀)
    (hcrit : p x₀ = 2 ∨ (2 < p x₀ ∧ symmMinEigenvalue (TauCeti.hessianOperator φ x₀) ≤ 0) ∨
      (p x₀ < 2 ∧ 0 ≤ symmMaxEigenvalue (TauCeti.hessianOperator φ x₀))) :
    g x₀ - u x₀ ≤
      negNormalizedPLaplaceUpper (p x₀) (0 : EuclideanSpace ℝ (Fin n))
        (TauCeti.hessianOperator φ x₀) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; omega)
  let X := TauCeti.hessianOperator φ x₀
  obtain ⟨ψ_tilde, xs, _, hp_xs, hlhs_lim, _, hhess_xs, hev⟩ :=
    touches_sub_pow_four_seq hn hΩ hε hp_conv hp_cont hp_gt1 hg_conv hg_cont hv_conv hv_sol
      hx₀ hφ htouch
  have htr_lim : Tendsto (fun k ↦
      -(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
        (TauCeti.hessianOperator ψ_tilde (xs k)).toLinearMap)) atTop
      (𝓝 (-(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) X.toLinearMap))) :=
    ((continuous_trace_clm n).continuousAt.tendsto.comp hhess_xs).neg
  have hmin_lim : Tendsto (fun k ↦ symmMinEigenvalue (TauCeti.hessianOperator ψ_tilde (xs k)))
      atTop (𝓝 (symmMinEigenvalue X)) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [(Metric.tendsto_nhds.mp hhess_xs) δ hδ] with k hk
    rw [Real.dist_eq]
    rw [dist_eq_norm] at hk
    exact (abs_symmMinEigenvalue_sub_le _ _).trans_lt hk
  have hmax_lim : Tendsto (fun k ↦ symmMaxEigenvalue (TauCeti.hessianOperator ψ_tilde (xs k)))
      atTop (𝓝 (symmMaxEigenvalue X)) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [(Metric.tendsto_nhds.mp hhess_xs) δ hδ] with k hk
    rw [Real.dist_eq]
    rw [dist_eq_norm] at hk
    exact (abs_symmMaxEigenvalue_sub_le _ _).trans_lt hk
  rcases hcrit with hp2 | ⟨hp_gt2, hmin0⟩ | ⟨hp_lt2, hmax0⟩
  · rw [negNormalizedPLaplaceUpper_zero_of_two_le (by linarith)]
    have hev2 : ∀ᶠ k in atTop,
        g_k k (xs k) - v_k k (xs k) ≤
          -(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
            (TauCeti.hessianOperator ψ_tilde (xs k)).toLinearMap) +
            |p_k k (xs k) - 2| * ‖TauCeti.hessianOperator ψ_tilde (xs k)‖ := by
      filter_upwards [hev] with k hk
      have hrb := (rayleigh_quotient_bound hn (TauCeti.hessianOperator ψ_tilde (xs k))
        (∇ ψ_tilde (xs k)) (hε k)).2.2
      rw [regNormalizedPLaplaceOp_def] at hk
      have hsub_le : -(p_k k (xs k) - 2) *
          (⟪TauCeti.hessianOperator ψ_tilde (xs k) (∇ ψ_tilde (xs k)), ∇ ψ_tilde (xs k)⟫_ℝ /
            (‖∇ ψ_tilde (xs k)‖ ^ 2 + ε k)) ≤
          |p_k k (xs k) - 2| * ‖TauCeti.hessianOperator ψ_tilde (xs k)‖ := by
        have hmul := mul_le_mul_of_nonneg_left hrb (abs_nonneg (p_k k (xs k) - 2))
        calc
          -(p_k k (xs k) - 2) *
              (⟪TauCeti.hessianOperator ψ_tilde (xs k) (∇ ψ_tilde (xs k)), ∇ ψ_tilde (xs k)⟫_ℝ /
                (‖∇ ψ_tilde (xs k)‖ ^ 2 + ε k)) ≤
              |-(p_k k (xs k) - 2) *
                (⟪TauCeti.hessianOperator ψ_tilde (xs k) (∇ ψ_tilde (xs k)), ∇ ψ_tilde (xs k)⟫_ℝ /
                  (‖∇ ψ_tilde (xs k)‖ ^ 2 + ε k))| := le_abs_self _
          _ = |p_k k (xs k) - 2| *
              |⟪TauCeti.hessianOperator ψ_tilde (xs k) (∇ ψ_tilde (xs k)), ∇ ψ_tilde (xs k)⟫_ℝ /
                (‖∇ ψ_tilde (xs k)‖ ^ 2 + ε k)| := by rw [abs_mul, abs_neg]
          _ ≤ |p_k k (xs k) - 2| * ‖TauCeti.hessianOperator ψ_tilde (xs k)‖ := hmul
      linarith
    have hlim_rhs : Tendsto (fun k ↦
        -(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
          (TauCeti.hessianOperator ψ_tilde (xs k)).toLinearMap) +
          |p_k k (xs k) - 2| * ‖TauCeti.hessianOperator ψ_tilde (xs k)‖) atTop
        (𝓝 (-(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) X.toLinearMap) -
          (p x₀ - 2) * symmMinEigenvalue X)) := by
      have hp_zero : Tendsto (fun k ↦ |p_k k (xs k) - 2|) atTop (𝓝 0) := by
        simpa [hp2] using (hp_xs.sub (tendsto_const_nhds (x := (2 : ℝ)))).abs
      have h2 := htr_lim.add (hp_zero.mul hhess_xs.norm)
      simpa [hp2] using h2
    exact le_of_tendsto_of_tendsto hlhs_lim hlim_rhs hev2
  · rw [negNormalizedPLaplaceUpper_zero_of_two_le hp_gt2.le]
    have hp_ev : ∀ᶠ k in atTop, 2 ≤ p_k k (xs k) :=
      (hp_xs.eventually (Ioi_mem_nhds hp_gt2)).mono fun _ h ↦ h.le
    have hev2 : ∀ᶠ k in atTop,
        g_k k (xs k) - v_k k (xs k) ≤
          -(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
            (TauCeti.hessianOperator ψ_tilde (xs k)).toLinearMap) -
            (p_k k (xs k) - 2) *
              min (symmMinEigenvalue (TauCeti.hessianOperator ψ_tilde (xs k))) 0 := by
      filter_upwards [hev, hp_ev] with k hk hpk
      have hrb := (rayleigh_quotient_bound hn (TauCeti.hessianOperator ψ_tilde (xs k))
        (∇ ψ_tilde (xs k)) (hε k)).1
      rw [regNormalizedPLaplaceOp_def] at hk
      have hmul : (p_k k (xs k) - 2) * min (symmMinEigenvalue _) 0 ≤ (p_k k (xs k) - 2) * _ :=
        mul_le_mul_of_nonneg_left hrb (sub_nonneg.mpr hpk)
      linarith
    have hlim_rhs : Tendsto (fun k ↦
        -(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
          (TauCeti.hessianOperator ψ_tilde (xs k)).toLinearMap) -
          (p_k k (xs k) - 2) *
            min (symmMinEigenvalue (TauCeti.hessianOperator ψ_tilde (xs k))) 0) atTop
        (𝓝 (-(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) X.toLinearMap) -
          (p x₀ - 2) * symmMinEigenvalue X)) := by
      have hm : min (symmMinEigenvalue X) 0 = symmMinEigenvalue X := min_eq_left hmin0
      simpa [hm] using htr_lim.sub
        ((hp_xs.sub (tendsto_const_nhds (x := (2 : ℝ)))).mul
          (hmin_lim.min (tendsto_const_nhds (x := (0 : ℝ)))))
    exact le_of_tendsto_of_tendsto hlhs_lim hlim_rhs hev2
  · rw [negNormalizedPLaplaceUpper_zero_of_lt_two hp_lt2]
    have hp_ev : ∀ᶠ k in atTop, p_k k (xs k) ≤ 2 :=
      (hp_xs.eventually (Iio_mem_nhds hp_lt2)).mono fun _ h ↦ h.le
    have hev2 : ∀ᶠ k in atTop,
        g_k k (xs k) - v_k k (xs k) ≤
          -(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
            (TauCeti.hessianOperator ψ_tilde (xs k)).toLinearMap) -
            (p_k k (xs k) - 2) *
              max (symmMaxEigenvalue (TauCeti.hessianOperator ψ_tilde (xs k))) 0 := by
      filter_upwards [hev, hp_ev] with k hk hpk
      have hrb := (rayleigh_quotient_bound hn (TauCeti.hessianOperator ψ_tilde (xs k))
        (∇ ψ_tilde (xs k)) (hε k)).2.1
      rw [regNormalizedPLaplaceOp_def] at hk
      have hmul : (p_k k (xs k) - 2) * max (symmMaxEigenvalue _) 0 ≤ (p_k k (xs k) - 2) * _ :=
        mul_le_mul_of_nonpos_left hrb (sub_nonpos.mpr hpk)
      linarith
    have hlim_rhs : Tendsto (fun k ↦
        -(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
          (TauCeti.hessianOperator ψ_tilde (xs k)).toLinearMap) -
          (p_k k (xs k) - 2) *
            max (symmMaxEigenvalue (TauCeti.hessianOperator ψ_tilde (xs k))) 0) atTop
        (𝓝 (-(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) X.toLinearMap) -
          (p x₀ - 2) * symmMaxEigenvalue X)) := by
      have hm : max (symmMaxEigenvalue X) 0 = symmMaxEigenvalue X := max_eq_left hmax0
      simpa [hm] using htr_lim.sub
        ((hp_xs.sub (tendsto_const_nhds (x := (2 : ℝ)))).mul
          (hmax_lim.max (tendsto_const_nhds (x := (0 : ℝ)))))
    exact le_of_tendsto_of_tendsto hlhs_lim hlim_rhs hev2

/-- Perturbed local-minimum step with nonzero tilted gradient $\nabla \Phi(y) + z \ne 0$. -/
lemma perturbed_min_seq_nonzero_grad_step {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0))
    {p_k g_k v_k : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {p g u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp_conv : TendstoLocallyUniformlyOn p_k p atTop Ω) (hp_cont : ContinuousOn p Ω)
    (hp_gt1 : ∀ x ∈ Ω, 1 < p x)
    (hg_conv : TendstoLocallyUniformlyOn g_k g atTop Ω) (hg_cont : ContinuousOn g Ω)
    (hv_conv : TendstoLocallyUniformlyOn v_k u atTop Ω)
    (hv_sol : ∀ k, IsClassicalRegNormalizedPLaplaceSolution Ω (p_k k) (g_k k) (ε k) (v_k k))
    {x₀ : EuclideanSpace ℝ (Fin n)} {Φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ_cd : ContDiffOn ℝ 2 Φ Ω)
    {r : ℝ} (hrΩ : closedBall x₀ r ⊆ Ω)
    {y z : EuclideanSpace ℝ (Fin n)} (hy : y ∈ ball x₀ r)
    (hmin : IsMinOn (fun t ↦ u t - Φ t - ⟪z, t - x₀⟫_ℝ) (closedBall x₀ r) y)
    (hgrad_ne : ∇ Φ y + z ≠ 0) :
    g y - u y ≤ negNormalizedPLaplaceUpper (p y) (∇ Φ y + z) (TauCeti.hessianOperator Φ y) := by
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun t ↦ Φ t + ⟪z, t - x₀⟫_ℝ + (u y - Φ y - ⟪z, y - x₀⟫_ℝ)
  have hlin_cd : ContDiff ℝ ∞ (fun t : EuclideanSpace ℝ (Fin n) ↦ ⟪z, t - x₀⟫_ℝ) :=
    (innerSL ℝ z).contDiff.comp (contDiff_id.sub contDiff_const)
  have hψ_cd : ContDiffOn ℝ 2 ψ Ω :=
    (hΦ_cd.add ((hlin_cd.of_le (by simp)).contDiffOn)).add contDiffOn_const
  have htouch : TouchesFromBelowOn Ω u ψ y := by
    rw [touchesFromBelowOn_iff]
    refine ⟨hrΩ (ball_subset_closedBall hy), by ring, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (s := Ω) (isOpen_ball.mem_nhds hy)] with t ht
    have hm := hmin (ball_subset_closedBall ht)
    dsimp [ψ] at hm ⊢
    linarith
  have hψ_grad : ∇ ψ y = ∇ Φ y + z := by
    have hd1 : DifferentiableAt ℝ Φ y :=
      (hΦ_cd.contDiffAt (hΩ.mem_nhds (hrΩ (ball_subset_closedBall hy)))).differentiableAt
        (by norm_num)
    have hlin : HasFDerivAt (fun t : EuclideanSpace ℝ (Fin n) ↦ ⟪z, t - x₀⟫_ℝ)
        (innerSL ℝ z) y := by
      have hf := (innerSL ℝ z).hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x₀)
      refine hf.congr_fderiv ?_
      ext v; simp
    have hf : HasFDerivAt ψ (fderiv ℝ Φ y + innerSL ℝ z) y :=
      ((hd1.hasFDerivAt.add hlin).add (hasFDerivAt_const _ y)).congr_fderiv (by rw [add_zero])
    have hg : HasGradientAt ψ (∇ Φ y + z) y := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hf.congr_fderiv ?_
      rw [← toDual_gradient, map_add]
      rfl
    exact hg.gradient
  have hψ_hess : TauCeti.hessianOperator ψ y = TauCeti.hessianOperator Φ y := by
    have hev : ∇ ψ =ᶠ[𝓝 y] fun t ↦ ∇ Φ t + z := by
      filter_upwards [isOpen_ball.mem_nhds hy] with t ht
      have hd1 :=
        (hΦ_cd.contDiffAt (hΩ.mem_nhds (hrΩ (ball_subset_closedBall ht)))).differentiableAt
          (by norm_num)
      have hlin : HasFDerivAt (fun s : EuclideanSpace ℝ (Fin n) ↦ ⟪z, s - x₀⟫_ℝ)
          (innerSL ℝ z) t := by
        have hf := (innerSL ℝ z).hasFDerivAt.comp t ((hasFDerivAt_id (𝕜 := ℝ) t).sub_const x₀)
        refine hf.congr_fderiv ?_
        ext v; simp
      have hf : HasFDerivAt ψ (fderiv ℝ Φ t + innerSL ℝ z) t :=
        ((hd1.hasFDerivAt.add hlin).add (hasFDerivAt_const _ t)).congr_fderiv (by rw [add_zero])
      have hg : HasGradientAt ψ (∇ Φ t + z) t := by
        rw [hasGradientAt_iff_hasFDerivAt]
        refine hf.congr_fderiv ?_
        rw [← toDual_gradient, map_add]
        rfl
      exact hg.gradient
    have hdΦ : DifferentiableAt ℝ (∇ Φ) y :=
      ((hΦ_cd.contDiffAt (hΩ.mem_nhds (hrΩ (ball_subset_closedBall hy)))).gradient_right
        (m := 1) le_rfl).differentiableAt one_ne_zero
    rw [← TauCeti.fderiv_gradient, hev.fderiv_eq,
      (hdΦ.hasFDerivAt.add_const z).fderiv, TauCeti.fderiv_gradient]
  have hres := negNormalizedPLaplaceUpper_touch_of_grad_ne_zero hn hΩ hε hε_lim hp_conv hp_cont
    hp_gt1 hg_conv hg_cont hv_conv hv_sol (hrΩ (ball_subset_closedBall hy)) hψ_cd htouch
    (by rwa [hψ_grad])
  rwa [hψ_grad, hψ_hess] at hres

/-- Critical-point stability when $\nabla \varphi(x_0) = 0$, $p(x_0) > 2$, and
$\lambda_{\min}(D^2 \varphi(x_0)) > 0$. -/
lemma negNormalizedPLaplaceUpper_touch_of_gt_two_pos_minEig {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0))
    {p_k g_k v_k : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {p g u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp_conv : TendstoLocallyUniformlyOn p_k p atTop Ω) (hp_cont : ContinuousOn p Ω)
    (hp_gt1 : ∀ x ∈ Ω, 1 < p x)
    (hg_conv : TendstoLocallyUniformlyOn g_k g atTop Ω) (hg_cont : ContinuousOn g Ω)
    (hv_conv : TendstoLocallyUniformlyOn v_k u atTop Ω)
    (hv_sol : ∀ k, IsClassicalRegNormalizedPLaplaceSolution Ω (p_k k) (g_k k) (ε k) (v_k k))
    (hu_cont : ContinuousOn u Ω)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω)
    (htouch : TouchesFromBelowOn Ω u φ x₀) (hgrad : ∇ φ x₀ = 0)
    (hp_gt2 : 2 < p x₀)
    (hlam_pos : 0 < symmMinEigenvalue (TauCeti.hessianOperator φ x₀)) :
    g x₀ - u x₀ ≤
      negNormalizedPLaplaceUpper (p x₀) (0 : EuclideanSpace ℝ (Fin n))
        (TauCeti.hessianOperator φ x₀) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; omega)
  let X := TauCeti.hessianOperator φ x₀
  let lam0 := symmMinEigenvalue X
  let δ_seq : ℕ → ℝ := fun j ↦ (min (1 / 2) (lam0 / 2)) / ((j : ℝ) + 1)
  have hδ_step : ∀ j : ℕ, g x₀ - u x₀ ≤
      -(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
        (X - δ_seq j • ContinuousLinearMap.id ℝ _).toLinearMap) -
        (p x₀ - 2) * (lam0 - δ_seq j) := fun j ↦ by
    let δ := δ_seq j
    have hδ_pos : 0 < δ := by dsimp [δ, δ_seq]; positivity
    have hδ_le : δ ≤ lam0 / 2 := by
      dsimp [δ, δ_seq]
      exact (div_le_self (by positivity) (by linarith)).trans (min_le_right _ _)
    obtain ⟨hΦ_cd', hΦ_grad', hΦ_hess'⟩ := phi_delta_props hΩ hφ x₀ δ
    let Φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ φ y - (δ / 2) * ‖y - x₀‖ ^ 2
    have hΦ_cd : ContDiffOn ℝ 2 Φ Ω := hΦ_cd'
    have hΦ_grad : ∀ y ∈ Ω, ∇ Φ y = ∇ φ y - δ • (y - x₀) := hΦ_grad'
    have hΦ_hess : ∀ y ∈ Ω, TauCeti.hessianOperator Φ y =
        TauCeti.hessianOperator φ y - δ • ContinuousLinearMap.id ℝ _ := hΦ_hess'
    have hΦ_at : ContDiffAt ℝ 2 Φ x₀ := hΦ_cd.contDiffAt (hΩ.mem_nhds hx₀)
    have hhess_cont : ContinuousAt (TauCeti.hessianOperator Φ) x₀ := by
      rw [show TauCeti.hessianOperator Φ = fderiv ℝ (∇ Φ) from
        funext fun y ↦ (TauCeti.fderiv_gradient Φ y).symm]
      exact hΦ_at.continuousAt_fderiv_gradient le_rfl
    have hΦ_x0_hess : TauCeti.hessianOperator Φ x₀ =
        X - δ • ContinuousLinearMap.id ℝ _ := hΦ_hess x₀ hx₀
    have htouch_ev : ∀ᶠ y in 𝓝 x₀, φ y ≤ u y := by
      rw [touchesFromBelowOn_iff] at htouch
      exact (nhdsWithin_eq_nhds.mpr (hΩ.mem_nhds hx₀)) ▸ htouch.2.2
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.eventually_nhds_iff.mp
      ((show ∀ᶠ y in 𝓝 x₀, y ∈ Ω from hΩ.mem_nhds hx₀).and (htouch_ev.and
        (hhess_cont.eventually (Metric.ball_mem_nhds (TauCeti.hessianOperator Φ x₀)
          (by linarith : 0 < lam0 / 4)))))
    let r := r₀ / 2
    have hr : 0 < r := half_pos hr₀
    have hr_cl : closedBall x₀ r ⊆ Ω := fun y hy ↦
      (hr₀_sub (lt_of_le_of_lt hy (half_lt_self hr₀))).1
    have hstrong : ∀ y₁ ∈ closedBall x₀ (r / 2), ∀ y₂ ∈ closedBall x₀ (r / 2),
        (lam0 / 4) * ‖y₂ - y₁‖ ^ 2 ≤ ⟪∇ Φ y₂ - ∇ Φ y₁, y₂ - y₁⟫_ℝ := by
      intro y₁ hy₁ y₂ hy₂
      refine inner_gradient_sub_ge_of_hessian_ge hr
        (hΦ_cd.mono fun y hy ↦ hr_cl (ball_subset_closedBall hy)) (fun y hy v ↦ ?_) hy₁ hy₂
      have hy_mem : dist y x₀ < r₀ := by
        calc
          dist y x₀ ≤ r / 2 := hy
          _ < r₀ := by dsimp [r]; linarith
      have hnorm := (hr₀_sub hy_mem).2.2
      rw [dist_eq_norm, hΦ_x0_hess] at hnorm
      by_cases hv : v = 0
      · subst hv; simp
      · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let η := ‖v‖⁻¹ • v
        have hη : ‖η‖ = 1 := by
          simp [η, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le), inv_mul_cancel₀ hvn.ne']
        have hmin_diff := abs_symmMinEigenvalue_sub_le (TauCeti.hessianOperator Φ y)
          (X - δ • ContinuousLinearMap.id ℝ _)
        rw [symmMinEigenvalue_sub_smul_id hn] at hmin_diff
        have hlam_y : lam0 / 4 ≤ symmMinEigenvalue (TauCeti.hessianOperator Φ y) := by
          have := (abs_sub_le_iff.mp hmin_diff).2
          linarith
        have hv' : v = ‖v‖ • η := by simp [η, smul_smul, mul_inv_cancel₀ hvn.ne']
        conv_rhs => rw [hv', map_smul, real_inner_smul_left, real_inner_smul_right]
        nlinarith [symmMinEigenvalue_le_inner_of_mem_sphere (TauCeti.hessianOperator Φ y)
          (mem_sphere_zero_iff_norm.mpr hη), sq_nonneg ‖v‖]
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    let z_seq : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦
      (min (1 / 2) (δ * r / 16) / ((m : ℝ) + 1)) • e₀
    have hz_ne : ∀ m, z_seq m ≠ 0 := fun m ↦ by
      refine smul_ne_zero (div_pos (lt_min (by norm_num) (by positivity)) (by positivity)).ne' ?_
      intro h; rw [h, norm_zero] at he₀_norm; exact zero_ne_one he₀_norm
    have hz_lim : Tendsto z_seq atTop (𝓝 0) := by
      have hc : Tendsto (fun m : ℕ ↦ min (1 / 2) (δ * r / 16) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [z_seq] using hc.smul_const e₀
    have hmin_ex : ∀ m, ∃ y ∈ closedBall x₀ (r / 2),
        IsMinOn (fun t ↦ u t - Φ t - ⟪z_seq m, t - x₀⟫_ℝ) (closedBall x₀ (r / 2)) y := fun m ↦
      (isCompact_closedBall x₀ (r / 2)).exists_isMinOn ⟨x₀, mem_closedBall_self (by positivity)⟩
        (((hu_cont.mono fun y hy ↦ hr_cl (closedBall_subset_closedBall (by linarith) hy)).sub
          (hΦ_cd.continuousOn.mono fun y hy ↦
            hr_cl (closedBall_subset_closedBall (by linarith) hy))).sub
          ((innerSL ℝ (z_seq m)).continuous.continuousOn.comp
            (continuousOn_id.sub continuousOn_const) fun _ _ ↦ mem_univ _))
    choose y_seq hy_cl hy_min using hmin_ex
    have hy_rad : ∀ m, ‖y_seq m - x₀‖ ≤ (2 / δ) * ‖z_seq m‖ := fun m ↦ by
      have hm0 : u (y_seq m) - Φ (y_seq m) - ⟪z_seq m, y_seq m - x₀⟫_ℝ ≤
          u x₀ - Φ x₀ - ⟪z_seq m, x₀ - x₀⟫_ℝ :=
        hy_min m (mem_closedBall_self (by positivity : 0 ≤ r / 2))
      have hx0_uφ : u x₀ - Φ x₀ - ⟪z_seq m, x₀ - x₀⟫_ℝ = 0 := by
        rw [touchesFromBelowOn_iff] at htouch
        simp [Φ, htouch.2.1]
      rw [hx0_uφ] at hm0
      have hφ_le : φ (y_seq m) ≤ u (y_seq m) := by
        have hd : dist (y_seq m) x₀ < r₀ := by
          have := hy_cl m
          rw [mem_closedBall] at this
          calc
            dist (y_seq m) x₀ ≤ r / 2 := this
            _ < r₀ := by dsimp [r]; linarith
        exact (hr₀_sub hd).2.1
      have hquad : (δ / 2) * ‖y_seq m - x₀‖ ^ 2 ≤ ‖z_seq m‖ * ‖y_seq m - x₀‖ := by
        calc
          (δ / 2) * ‖y_seq m - x₀‖ ^ 2 = (φ (y_seq m) - Φ (y_seq m)) := by dsimp [Φ]; ring
          _ ≤ u (y_seq m) - Φ (y_seq m) := by linarith
          _ ≤ ⟪z_seq m, y_seq m - x₀⟫_ℝ := by linarith
          _ ≤ ‖z_seq m‖ * ‖y_seq m - x₀‖ := real_inner_le_norm _ _
      rcases eq_or_lt_of_le (norm_nonneg (y_seq m - x₀)) with h0 | hpos
      · rw [← h0]; positivity
      · rw [sq] at hquad
        have := le_of_mul_le_mul_right (by linarith :
          (δ / 2) * ‖y_seq m - x₀‖ * ‖y_seq m - x₀‖ ≤ ‖z_seq m‖ * ‖y_seq m - x₀‖) hpos
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ_pos]
        linarith
    have hy_lim : Tendsto y_seq atTop (𝓝 x₀) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hy_rad ?_
      simpa using (tendsto_const_nhds.mul hz_lim.norm)
    have hy_ball : ∀ m, y_seq m ∈ ball x₀ (r / 2) := fun m ↦ by
      rw [mem_ball, dist_eq_norm]
      have hz_le : ‖z_seq m‖ ≤ δ * r / 16 := by
        have : ‖z_seq m‖ = min (1 / 2) (δ * r / 16) / ((m : ℝ) + 1) := by
          rw [norm_smul, Real.norm_of_nonneg
            (div_nonneg (le_min (by norm_num) (by positivity)) (by positivity)),
            he₀_norm, mul_one]
        rw [this]
        exact (div_le_self (le_min (by norm_num) (by positivity))
          (by linarith)).trans (min_le_right _ _)
      calc
        ‖y_seq m - x₀‖ ≤ (2 / δ) * ‖z_seq m‖ := hy_rad m
        _ ≤ (2 / δ) * (δ * r / 16) := by gcongr
        _ = r / 8 := by field_simp [hδ_pos.ne']; ring
        _ < r / 2 := by linarith
    have hy_grad_ne : ∀ m, ∇ Φ (y_seq m) + z_seq m ≠ 0 := fun m h0 ↦ by
      have hgrad_Phi_0 : ∇ Φ x₀ = 0 := by rw [hΦ_grad x₀ hx₀]; simp [hgrad]
      have h1 := hstrong x₀ (mem_closedBall_self (by positivity)) (y_seq m) (hy_cl m)
      have hgrad_ym : ∇ Φ (y_seq m) = -z_seq m := eq_neg_of_add_eq_zero_left h0
      rw [hgrad_Phi_0, hgrad_ym, sub_zero, inner_neg_left] at h1
      have h2 : (δ / 2) * ‖y_seq m - x₀‖ ^ 2 ≤ ⟪z_seq m, y_seq m - x₀⟫_ℝ := by
        have hm0 : u (y_seq m) - Φ (y_seq m) - ⟪z_seq m, y_seq m - x₀⟫_ℝ ≤
            u x₀ - Φ x₀ - ⟪z_seq m, x₀ - x₀⟫_ℝ :=
          hy_min m (mem_closedBall_self (by positivity : 0 ≤ r / 2))
        have hx0_uφ : u x₀ - Φ x₀ - ⟪z_seq m, x₀ - x₀⟫_ℝ = 0 := by
          rw [touchesFromBelowOn_iff] at htouch; simp [Φ, htouch.2.1]
        rw [hx0_uφ] at hm0
        have hφ_le : φ (y_seq m) ≤ u (y_seq m) := by
          have hd : dist (y_seq m) x₀ < r₀ := by
            calc dist (y_seq m) x₀ ≤ r / 2 := hy_cl m
              _ < r₀ := by dsimp [r]; linarith
          exact (hr₀_sub hd).2.1
        dsimp [Φ] at hm0 ⊢
        linarith
      have hsq0 : ‖y_seq m - x₀‖ ^ 2 = 0 := by nlinarith
      have hy_eq : y_seq m = x₀ := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
      rw [hy_eq, hgrad_Phi_0, zero_add] at h0
      exact hz_ne m h0
    have hm_bound : ∀ m, g (y_seq m) - u (y_seq m) ≤
        negNormalizedPLaplaceUpper (p (y_seq m)) (∇ Φ (y_seq m) + z_seq m)
          (TauCeti.hessianOperator Φ (y_seq m)) := fun m ↦
      perturbed_min_seq_nonzero_grad_step hn hΩ hε hε_lim hp_conv hp_cont hp_gt1
        hg_conv hg_cont hv_conv hv_sol hΦ_cd
        (fun y hy ↦ hr_cl (closedBall_subset_closedBall (by linarith) hy))
        (hy_ball m) (hy_min m) (hy_grad_ne m)
    have hp_ym : Tendsto (fun m ↦ p (y_seq m)) atTop (𝓝 (p x₀)) :=
      (hp_cont.continuousAt (hΩ.mem_nhds hx₀)).tendsto.comp hy_lim
    have hp_ev : ∀ᶠ m in atTop, 2 ≤ p (y_seq m) :=
      (hp_ym.eventually (Ioi_mem_nhds hp_gt2)).mono fun _ h ↦ h.le
    have hm_min_bound : ∀ᶠ m in atTop, g (y_seq m) - u (y_seq m) ≤
        -(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
          (TauCeti.hessianOperator Φ (y_seq m)).toLinearMap) -
          (p (y_seq m) - 2) * symmMinEigenvalue (TauCeti.hessianOperator Φ (y_seq m)) := by
      filter_upwards [hp_ev] with m hpm
      have hm := hm_bound m
      rw [negNormalizedPLaplaceUpper_of_ne_zero _ (hy_grad_ne m),
        regNormalizedPLaplaceOp_def, add_zero] at hm
      let qm := ∇ Φ (y_seq m) + z_seq m
      have hqn : 0 < ‖qm‖ := norm_pos_iff.mpr (hy_grad_ne m)
      let ηm := ‖qm‖⁻¹ • qm
      have hηm : ‖ηm‖ = 1 := by
        simp [ηm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hqn.le),
          inv_mul_cancel₀ hqn.ne']
      have hq_eq : ⟪TauCeti.hessianOperator Φ (y_seq m) qm, qm⟫_ℝ / ‖qm‖ ^ 2 =
          ⟪TauCeti.hessianOperator Φ (y_seq m) ηm, ηm⟫_ℝ := by
        have hq' : qm = ‖qm‖ • ηm := by simp [ηm, smul_smul, mul_inv_cancel₀ hqn.ne']
        have hinner : ⟪TauCeti.hessianOperator Φ (y_seq m) qm, qm⟫_ℝ =
            ‖qm‖ ^ 2 * ⟪TauCeti.hessianOperator Φ (y_seq m) ηm, ηm⟫_ℝ := by
          conv_lhs => rw [hq', map_smul, real_inner_smul_left, real_inner_smul_right]
          ring
        rw [hinner]
        field_simp [hqn.ne']
      have hmin_qm := symmMinEigenvalue_le_inner_of_mem_sphere
        (TauCeti.hessianOperator Φ (y_seq m)) (mem_sphere_zero_iff_norm.mpr hηm)
      rw [← hq_eq] at hmin_qm
      have hmul : (p (y_seq m) - 2) * symmMinEigenvalue _ ≤ (p (y_seq m) - 2) * _ :=
        mul_le_mul_of_nonneg_left hmin_qm (sub_nonneg.mpr hpm)
      linarith
    have hg_ym := (hg_cont.continuousAt (hΩ.mem_nhds hx₀)).tendsto.comp hy_lim
    have hu_ym := (hu_cont.continuousAt (hΩ.mem_nhds hx₀)).tendsto.comp hy_lim
    have hhess_ym := hhess_cont.tendsto.comp hy_lim
    have htr_ym := ((continuous_trace_clm n).continuousAt.tendsto.comp hhess_ym).neg
    have hmin_ym : Tendsto (fun m ↦ symmMinEigenvalue (TauCeti.hessianOperator Φ (y_seq m)))
        atTop (𝓝 (lam0 - δ)) := by
      rw [← symmMinEigenvalue_sub_smul_id hn X δ, ← hΦ_x0_hess, Metric.tendsto_nhds]
      intro η hη
      filter_upwards [(Metric.tendsto_nhds.mp hhess_ym) η hη] with m hm
      rw [Real.dist_eq]
      rw [dist_eq_norm] at hm
      exact (abs_symmMinEigenvalue_sub_le _ _).trans_lt hm
    have htr_eq : -(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
        (TauCeti.hessianOperator Φ x₀).toLinearMap) =
        -(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
          (X - δ • ContinuousLinearMap.id ℝ _).toLinearMap) := by
      rw [hΦ_x0_hess]
    have hrhs_ym : Tendsto (fun m ↦
        -(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
          (TauCeti.hessianOperator Φ (y_seq m)).toLinearMap) -
          (p (y_seq m) - 2) * symmMinEigenvalue (TauCeti.hessianOperator Φ (y_seq m))) atTop
        (𝓝 (-(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
          (X - δ • ContinuousLinearMap.id ℝ _).toLinearMap) - (p x₀ - 2) * (lam0 - δ))) := by
      rw [← htr_eq]
      exact htr_ym.sub ((hp_ym.sub (tendsto_const_nhds (x := (2 : ℝ)))).mul hmin_ym)
    exact le_of_tendsto_of_tendsto (hg_ym.sub hu_ym) hrhs_ym hm_min_bound
  have hδ_zero : Tendsto δ_seq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hX_δ_lim : Tendsto (fun j ↦ X - δ_seq j • ContinuousLinearMap.id ℝ _)
      atTop (𝓝 X) := by
    simpa using (tendsto_const_nhds (x := X)).sub (hδ_zero.smul_const (ContinuousLinearMap.id ℝ _))
  have hrhs_lim : Tendsto (fun j ↦
      -(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
        (X - δ_seq j • ContinuousLinearMap.id ℝ _).toLinearMap) -
        (p x₀ - 2) * (lam0 - δ_seq j)) atTop
      (𝓝 (negNormalizedPLaplaceUpper (p x₀) 0 X)) := by
    rw [negNormalizedPLaplaceUpper_zero_of_two_le hp_gt2.le]
    have htr_lim := ((continuous_trace_clm n).continuousAt.tendsto.comp hX_δ_lim).neg
    have hlam_lim : Tendsto (fun j ↦ lam0 - δ_seq j) atTop (𝓝 lam0) := by
      simpa using (tendsto_const_nhds (x := lam0)).sub hδ_zero
    exact htr_lim.sub ((tendsto_const_nhds (x := p x₀ - 2)).mul hlam_lim)
  exact ge_of_tendsto hrhs_lim (Eventually.of_forall hδ_step)

end StabilityRegimes

end Papers.arxiv_2403_03784
