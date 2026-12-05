/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Ouyang, Jane Ye, Binbin Zhang, "New
   Second-Order Optimality Conditions for Directional Optimality of a General Set-Constrained
   Optimization Problem", arXiv:2404.17696, https://arxiv.org/abs/2404.17696, DOI:
   https://doi.org/10.1137/24m1657493. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17696.Defs

import PaperLib.Analysis.Variational.Ekeland
import PaperLib.Optimization.VariationalAnalysis.LimitingSumRule
import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.ProperSpace
import Papers.arxiv_2404_17696.AbstractOptimality
import Papers.arxiv_2404_17696.SecondOrderGeometry
import Papers.arxiv_2404_17696.SecondOrderSubregularity
import Papers.arxiv_2404_17696.Subregularity

/-!
# First- and Second-Order Necessary Optimality Conditions under Directional MSCQ

Formalizes Section 4 necessary optimality conditions of Ouyang, Ye, and Zhang (`arXiv:2404.17696`):
first-order directional M-multiplier existence (Proposition 4.1, `\eqref{oop}`),
general second-order necessary conditions for set-constrained problems (Theorem 4.2),
second-order necessary conditions with directional M-multipliers under directional MSCQ
(Theorem 4.4), comparison inequalities for the lower generalized support function
(Proposition 4.6), and second-order necessary conditions via lower generalized
support functions (Theorem 4.7). All proofs use standard Lean axioms only.

## Source correspondence

Anchored to `main.tex` (`arXiv:2404.17696`, §4, lines 688–865):
- Proposition 4.1 (`\label{op22}`, `\eqref{oop}`):
  `first_order_necessary_dirMMultiplier_of_hasDirMSCQWith`,
  `dirMMultiplierSet_nonempty_of_hasDirMSCQ`.
- Theorem 4.2:
  `second_order_necessary_set_constrained_asymp`,
  `second_order_necessary_set_constrained_tangent`.
- Theorem 4.4:
  `second_order_necessary_dirMMultiplier_asymp`,
  `second_order_necessary_dirMMultiplier_tangent`.
- Proposition 4.6:
  `lowerGenSupportFun_asymp_le_supportFn`, `lowerGenSupportFun_tangent_le_supportFn`.
- Theorem 4.7:
  `second_order_necessary_lowerGenSupportFun_asymp`,
  `second_order_necessary_lowerGenSupportFun_tangent`.
-/

public section

open Filter Set VariationalAnalysis
open scoped Topology NNReal ENNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2404_17696

/-! ### Private Helpers: Local Closedness Bridge and `EReal` Infimum Calculus -/

section PrivateHelpers

private lemma innerFrechetNormalCone_inter_closedBall_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {xBar y : E} {r : ℝ} (hy : y ∈ Metric.ball xBar r) :
    innerFrechetNormalCone (S ∩ Metric.closedBall xBar r) y = innerFrechetNormalCone S y := by
  have hrad : 0 < r - dist y xBar := sub_pos.2 (Metric.mem_ball.1 hy)
  ext v
  simp only [mem_innerFrechetNormalCone_iff_exists_pos, mem_inter_iff]
  refine ⟨fun ⟨⟨hyS, _⟩, h⟩ ↦ ⟨hyS, fun ε hε ↦ ?_⟩, fun ⟨hyS, h⟩ ↦
      ⟨⟨hyS, Metric.ball_subset_closedBall hy⟩, fun ε hε ↦ ?_⟩⟩
  · obtain ⟨δ, hδ, hball⟩ := h ε hε
    refine ⟨min δ (r - dist y xBar), lt_min hδ hrad, fun z hzS hzy ↦
      hball z ⟨hzS, Metric.mem_closedBall.2 ?_⟩ (hzy.trans_le (min_le_left _ _))⟩
    have htri := dist_triangle z y xBar
    rw [dist_eq_norm z y] at htri
    linarith [hzy.trans_le (min_le_right δ (r - dist y xBar))]
  · obtain ⟨δ, hδ, hball⟩ := h ε hε
    exact ⟨δ, hδ, fun z hz hzy ↦ hball z hz.1 hzy⟩

private lemma neg_grad_mem_dirLimitingNormalCone_preimage
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → ℝ} {g : E → F} {K : Set F} {xBar d : E}
    (hf : ContDiffAt ℝ 1 f xBar) (hg : ContDiffAt ℝ 1 g xBar) (hK : IsClosed K)
    (hd : d ∈ posTangentConeAt (g ⁻¹' K) xBar)
    (hmin : IsDirLocalMinOn f (g ⁻¹' K) xBar d) (hgrad : ⟪gradient f xBar, d⟫_ℝ = 0) :
    -gradient f xBar ∈ dirLimitingNormalCone (g ⁻¹' K) xBar d := by
  obtain ⟨r₀, hr₀, hcont_ball⟩ := Metric.eventually_nhds_iff.1
    ((hg.eventually (by norm_num)).mono fun _ hy ↦ hy.continuousAt)
  let r : ℝ := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  have hg_contOn : ContinuousOn g (Metric.closedBall xBar r) := fun y hy ↦
    (hcont_ball ((Metric.mem_closedBall.1 hy).trans_lt (half_lt_self hr₀))).continuousWithinAt
  let C' : Set E := (g ⁻¹' K) ∩ Metric.closedBall xBar r
  have hC'_closed : IsClosed C' := by
    rw [show C' = Metric.closedBall xBar r ∩ g ⁻¹' K from Set.inter_comm _ _]
    exact hg_contOn.preimage_isClosed_of_isClosed Metric.isClosed_closedBall hK
  have hd' : d ∈ posTangentConeAt C' xBar := by
    obtain ⟨t, dk, ht_pos, ht₀, hdk, hmem⟩ := mem_posTangentConeAt_iff_exists_seq_pos.1 hd
    have hsmall : ∀ᶠ k in atTop, ‖t k • dk k‖ < r :=
      (tendsto_norm_zero.comp (by simpa using ht₀.smul hdk)).eventually (Iio_mem_nhds hr)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hsmall
    refine mem_posTangentConeAt_iff_exists_seq_pos.2 ⟨fun k ↦ t (k + N), fun k ↦ dk (k + N),
      fun k ↦ ht_pos (k + N), ht₀.comp (tendsto_add_atTop_nat N),
      hdk.comp (tendsto_add_atTop_nat N), fun k ↦ ⟨hmem (k + N), ?_⟩⟩
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact (hN (k + N) (Nat.le_add_left N k)).le
  have hmin' : IsDirLocalMinOn f C' xBar d := by
    obtain ⟨hxBar, ρ, hρ, δ, hδ, hopt⟩ := isDirLocalMinOn_iff.1 hmin
    exact isDirLocalMinOn_iff.2 ⟨⟨hxBar, Metric.mem_closedBall_self hr.le⟩, ρ, hρ, δ, hδ,
      fun x hx hxnb ↦ hopt x hx.1 hxnb⟩
  have hneg' : -gradient f xBar ∈ dirLimitingNormalCone C' xBar d :=
    first_order_necessary_neg_grad_mem_dirLimitingNormalCone hf hC'_closed hd' hmin' hgrad
  obtain ⟨t, dk, vk, ht_pos, ht₀, hdk, hvk, hnormal⟩ := mem_dirLimitingNormalCone_iff.1 hneg'
  have hball : ∀ᶠ k in atTop, xBar + t k • dk k ∈ Metric.ball xBar r := by
    have hlim : Tendsto (fun k ↦ xBar + t k • dk k) atTop (𝓝 xBar) := by
      simpa using tendsto_const_nhds.add (ht₀.smul hdk)
    exact hlim.eventually (Metric.ball_mem_nhds xBar hr)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hball
  refine mem_dirLimitingNormalCone_iff.2 ⟨fun k ↦ t (k + N), fun k ↦ dk (k + N),
    fun k ↦ vk (k + N), fun k ↦ ht_pos (k + N), ht₀.comp (tendsto_add_atTop_nat N),
    hdk.comp (tendsto_add_atTop_nat N), hvk.comp (tendsto_add_atTop_nat N), fun k ↦ ?_⟩
  have hEq := innerFrechetNormalCone_inter_closedBall_eq (S := g ⁻¹' K)
    (hN (k + N) (Nat.le_add_left N k))
  exact hEq ▸ hnormal (k + N)

private lemma biInf_coe_eq_sInf_of_nonempty_bddBelow {α : Type*} {S : Set α} {φ : α → ℝ}
    (hne : S.Nonempty) (hbdd : BddBelow (φ '' S)) :
    (⨅ w ∈ S, (φ w : EReal)) = ((sInf (φ '' S) : ℝ) : EReal) := by
  refine le_antisymm ?_ (le_iInf₂ fun w hw ↦ EReal.coe_le_coe_iff.2 (csInf_le hbdd ⟨w, hw, rfl⟩))
  obtain ⟨w₀, hw₀⟩ := hne
  obtain ⟨M, hM⟩ := hbdd
  have hlow : (M : EReal) ≤ ⨅ w ∈ S, (φ w : EReal) :=
    le_iInf₂ fun w hw ↦ EReal.coe_le_coe_iff.2 (hM ⟨w, hw, rfl⟩)
  have hhigh : (⨅ w ∈ S, (φ w : EReal)) ≤ (φ w₀ : EReal) := biInf_le _ hw₀
  have hne_bot : (⨅ w ∈ S, (φ w : EReal)) ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe M) hlow)
  have hne_top : (⨅ w ∈ S, (φ w : EReal)) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt hhigh (EReal.coe_lt_top (φ w₀)))
  rw [← EReal.coe_toReal hne_top hne_bot, EReal.coe_le_coe_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨_, ⟨w, hw, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt (⟨φ w₀, w₀, hw₀, rfl⟩ : (φ '' S).Nonempty)
      (lt_add_of_pos_right (sInf (φ '' S)) hε)
  have hle : (⨅ u ∈ S, (φ u : EReal)) ≤ (φ w : EReal) := biInf_le _ hw
  rw [← EReal.coe_toReal hne_top hne_bot, EReal.coe_le_coe_iff] at hle
  exact hle.trans hlt.le

private lemma ereal_le_coe_of_forall_pos_le_add {x : EReal} {s : ℝ}
    (h : ∀ ε > (0 : ℝ), x ≤ ((s + ε : ℝ) : EReal)) : x ≤ (s : EReal) := by
  induction x using EReal.rec with
  | bot => exact bot_le
  | top => exact absurd (h 1 zero_lt_one) (not_le_of_gt (EReal.coe_lt_top _))
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    exact le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.1 (h ε hε)

private lemma ereal_sub_le_sub_left {a b : EReal} (c : ℝ) (hab : a ≤ b) :
    (c : EReal) - b ≤ (c : EReal) - a := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact add_le_add le_rfl (EReal.neg_le_neg_iff.2 hab)

private lemma liminf_le_apply_nhds {E : Type*} [TopologicalSpace E]
    (G : E → EReal) (x : E) : Filter.liminf G (𝓝 x) ≤ G x :=
  Filter.liminf_le_of_frequently_le'
    (((Filter.frequently_pure (p := fun a ↦ G a ≤ G x)).2 le_rfl).filter_mono (pure_le_nhds x))

end PrivateHelpers

/-! ### First-Order Directional M-Multiplier Rule -/

section FirstOrderMultiplier

/-- First-order directional necessary optimality condition: under directional MSCQ with modulus
$\kappa$ at a directional local minimizer $\bar x$ in a critical direction
$d \in T_{g^{-1}(K)}(\bar x)$ with $\langle \nabla f(\bar x), d \rangle = 0$, there exists a
directional M-multiplier $\lambda \in \Lambda(\bar x; d)$ satisfying
$\|\lambda\| \le \kappa \|\nabla f(\bar x)\|$. -/
theorem first_order_necessary_dirMMultiplier_of_hasDirMSCQWith
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → ℝ} {g : E → F} {K : Set F} {xBar d : E} {κ : ℝ}
    (hf : ContDiffAt ℝ 1 f xBar) (hg : ContDiffAt ℝ 1 g xBar) (hK : IsClosed K)
    (hd : d ∈ posTangentConeAt (g ⁻¹' K) xBar)
    (hmin : IsDirLocalMinOn f (g ⁻¹' K) xBar d) (hgrad : ⟪gradient f xBar, d⟫_ℝ = 0)
    (hmscq : HasDirMSCQWith g K xBar d κ) :
    ∃ lam ∈ dirMMultiplierSet f g K xBar d, ‖lam‖ ≤ κ * ‖gradient f xBar‖ := by
  have hneg : -gradient f xBar ∈ dirLimitingNormalCone (g ⁻¹' K) xBar d :=
    neg_grad_mem_dirLimitingNormalCone_preimage hf hg hK hd hmin hgrad
  obtain ⟨lam, hlam_mem, hlam_norm, hlam_eq⟩ :=
    dirLimitingNormalCone_preimage_subset hg hK hmscq hneg
  refine ⟨lam, mem_dirMMultiplierSet_iff.2 ⟨hlam_mem, ?_⟩, ?_⟩
  · rw [← hlam_eq]; abel
  · rwa [norm_neg] at hlam_norm

/-- Under directional MSCQ at a directional local minimizer $\bar x$ in a critical direction
$d \in T_{g^{-1}(K)}(\bar x)$ with $\langle \nabla f(\bar x), d \rangle = 0$, the directional
M-multiplier set $\Lambda(\bar x; d)$ is nonempty. -/
theorem dirMMultiplierSet_nonempty_of_hasDirMSCQ
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → ℝ} {g : E → F} {K : Set F} {xBar d : E}
    (hf : ContDiffAt ℝ 1 f xBar) (hg : ContDiffAt ℝ 1 g xBar) (hK : IsClosed K)
    (hd : d ∈ posTangentConeAt (g ⁻¹' K) xBar)
    (hmin : IsDirLocalMinOn f (g ⁻¹' K) xBar d) (hgrad : ⟪gradient f xBar, d⟫_ℝ = 0)
    (hmscq : HasDirMSCQ g K xBar d) :
    (dirMMultiplierSet f g K xBar d).Nonempty := by
  obtain ⟨κ, hκ⟩ := hasDirMSCQ_iff.1 hmscq
  obtain ⟨lam, hlam, -⟩ :=
    first_order_necessary_dirMMultiplier_of_hasDirMSCQWith hf hg hK hd hmin hgrad hκ
  exact ⟨lam, hlam⟩

end FirstOrderMultiplier

/-! ### General Second-Order Necessary Optimality Conditions -/

section SecondOrderSetConstrained

/-- Asymptotic second-order necessary optimality condition: at a directional local minimizer
$\bar x$ of $f$ over $g^{-1}(K)$ in a critical direction $d$ with
$\langle \nabla f(\bar x), d \rangle = 0$, every stationary multiplier $\lambda$ satisfies
$\sigma_\Theta(\lambda) \le 0$ for $\Theta = Dg(\bar x)(T_{g^{-1}(K)}''(\bar x; d))$. -/
theorem second_order_necessary_set_constrained_asymp
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {f : E → ℝ} {g : E → F} {K : Set F} {xBar d : E} {lam : F}
    (hf : ContDiffAt ℝ 2 f xBar)
    (hmin : IsDirLocalMinOn f (g ⁻¹' K) xBar d) (hgrad : ⟪gradient f xBar, d⟫_ℝ = 0)
    (hstat : gradient f xBar + (fderiv ℝ g xBar).adjoint lam = 0) :
    supportFn (fderiv ℝ g xBar '' asympSecondOrderTangentCone (g ⁻¹' K) xBar d) lam ≤ 0 := by
  have hadj : (fderiv ℝ g xBar).adjoint lam = -gradient f xBar := eq_neg_of_add_eq_zero_right hstat
  rw [supportFn_le_iff]
  rintro _ ⟨u, hu, rfl⟩
  rw [← EReal.coe_zero, EReal.coe_le_coe_iff, ← ContinuousLinearMap.adjoint_inner_left, hadj,
    inner_neg_left]
  linarith [second_order_necessary_asymp hf hmin hgrad u hu]

/-- Parabolic second-order necessary optimality condition: at a directional local minimizer
$\bar x$ of $f$ over $g^{-1}(K)$ in a critical direction $d$ with
$\langle \nabla f(\bar x), d \rangle = 0$, every stationary multiplier $\lambda$ obeys
$\nabla_{xx}^2 L(\bar x, \lambda)(d, d) - \sigma_\Omega(\lambda) = \alpha \ge 0$, where
$\Omega = Dg(\bar x)(T_{g^{-1}(K)}^2(\bar x; d)) + D^2 g(\bar x)(d, d)$ and
$\alpha = \inf_{w \in T_{g^{-1}(K)}^2(\bar x; d)}
(\langle \nabla f(\bar x), w \rangle + D^2 f(\bar x)(d, d))$. -/
theorem second_order_necessary_set_constrained_tangent
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {f : E → ℝ} {g : E → F} {K : Set F} {xBar d : E} {lam : F}
    (hf : ContDiffAt ℝ 2 f xBar)
    (hmin : IsDirLocalMinOn f (g ⁻¹' K) xBar d) (hgrad : ⟪gradient f xBar, d⟫_ℝ = 0)
    (hstat : gradient f xBar + (fderiv ℝ g xBar).adjoint lam = 0) :
    ((lagrangianHess f g xBar lam d : EReal) -
        supportFn ((fun w ↦ fderiv ℝ g xBar w + fderiv ℝ (fderiv ℝ g) xBar d d) ''
          secondOrderTangentSet (g ⁻¹' K) xBar d) lam =
      ⨅ w ∈ secondOrderTangentSet (g ⁻¹' K) xBar d,
        ((⟪gradient f xBar, w⟫_ℝ + fderiv ℝ (fderiv ℝ f) xBar d d : ℝ) : EReal)) ∧
    (0 : EReal) ≤
      ⨅ w ∈ secondOrderTangentSet (g ⁻¹' K) xBar d,
        ((⟪gradient f xBar, w⟫_ℝ + fderiv ℝ (fderiv ℝ f) xBar d d : ℝ) : EReal) := by
  let TC2 : Set E := secondOrderTangentSet (g ⁻¹' K) xBar d
  let ψ : E → ℝ := fun w ↦ ⟪gradient f xBar, w⟫_ℝ + fderiv ℝ (fderiv ℝ f) xBar d d
  let Ω : Set F := (fun w ↦ fderiv ℝ g xBar w + fderiv ℝ (fderiv ℝ g) xBar d d) '' TC2
  have hnonneg : ∀ w ∈ TC2, 0 ≤ ψ w := second_order_necessary_tangent hf hmin hgrad
  refine ⟨?_, le_iInf₂ fun w hw ↦ EReal.coe_nonneg.2 (hnonneg w hw)⟩
  have hadj : (fderiv ℝ g xBar).adjoint lam = -gradient f xBar := eq_neg_of_add_eq_zero_right hstat
  have hinner_eq : ∀ w : E,
      ⟪lam, fderiv ℝ g xBar w + fderiv ℝ (fderiv ℝ g) xBar d d⟫_ℝ =
        lagrangianHess f g xBar lam d - ψ w := fun w ↦ by
    rw [inner_add_right, ← ContinuousLinearMap.adjoint_inner_left, hadj, inner_neg_left,
      lagrangianHess_apply]
    dsimp [ψ]; ring
  change (lagrangianHess f g xBar lam d : EReal) - supportFn Ω lam = ⨅ w ∈ TC2, (ψ w : EReal)
  by_cases hne : TC2.Nonempty
  · have hbdd : BddBelow (ψ '' TC2) := ⟨0, by rintro _ ⟨w, hw, rfl⟩; exact hnonneg w hw⟩
    let α : ℝ := sInf (ψ '' TC2)
    have hsup_le : supportFn Ω lam ≤ ((lagrangianHess f g xBar lam d - α : ℝ) : EReal) := by
      rw [supportFn_le_iff]; rintro _ ⟨w, hw, rfl⟩
      rw [EReal.coe_le_coe_iff, hinner_eq w]; linarith [csInf_le hbdd ⟨w, hw, rfl⟩]
    have hsup_ge : ((lagrangianHess f g xBar lam d - α : ℝ) : EReal) ≤ supportFn Ω lam := by
      obtain ⟨w₀, hw₀⟩ := hne
      have hne_top : supportFn Ω lam ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt hsup_le (EReal.coe_lt_top _))
      have hne_bot : supportFn Ω lam ≠ ⊥ :=
        ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _)
          (le_supportFn (show _ ∈ Ω from ⟨w₀, hw₀, rfl⟩) lam))
      rw [← EReal.coe_toReal hne_top hne_bot, EReal.coe_le_coe_iff]
      have hle_α : lagrangianHess f g xBar lam d - (supportFn Ω lam).toReal ≤ α := by
        refine le_csInf ⟨ψ w₀, w₀, hw₀, rfl⟩ ?_
        rintro _ ⟨w, hw, rfl⟩
        have h1 := le_supportFn (show _ ∈ Ω from ⟨w, hw, rfl⟩) lam
        rw [← EReal.coe_toReal hne_top hne_bot, EReal.coe_le_coe_iff, hinner_eq w] at h1
        linarith
      linarith
    rw [biInf_coe_eq_sInf_of_nonempty_bddBelow hne hbdd, le_antisymm hsup_le hsup_ge,
      ← EReal.coe_sub]
    congr 1; ring
  · have hTC2_empty : TC2 = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
    have hΩ_empty : Ω = ∅ := by simp [Ω, hTC2_empty]
    rw [hΩ_empty, hTC2_empty, supportFn_empty]; simp

end SecondOrderSetConstrained

/-! ### Second-Order Necessary Conditions with Directional M-Multipliers -/

section SecondOrderMultiplier

/-- Asymptotic second-order directional M-multiplier necessary condition: under directional MSCQ
at a directional local minimizer $\bar x$ in a critical direction $d \in T_{g^{-1}(K)}(\bar x)$
with $\langle \nabla f(\bar x), d \rangle = 0$, there exists $\lambda \in \Lambda(\bar x; d)$
with $\sigma_\Theta(\lambda) \le 0$ and $\lambda \in N_{T_K''(g(\bar x); Dg(\bar x) d)}(0)$. -/
theorem second_order_necessary_dirMMultiplier_asymp
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → ℝ} {g : E → F} {K : Set F} {xBar d : E}
    (hf : ContDiffAt ℝ 2 f xBar) (hg : ContDiffAt ℝ 2 g xBar) (hK : IsClosed K)
    (hd : d ∈ posTangentConeAt (g ⁻¹' K) xBar)
    (hmin : IsDirLocalMinOn f (g ⁻¹' K) xBar d) (hgrad : ⟪gradient f xBar, d⟫_ℝ = 0)
    (hmscq : HasDirMSCQ g K xBar d) :
    ∃ lam ∈ dirMMultiplierSet f g K xBar d,
      supportFn (fderiv ℝ g xBar '' asympSecondOrderTangentCone (g ⁻¹' K) xBar d) lam ≤ 0 ∧
      lam ∈ innerLimitingNormalCone
        (asympSecondOrderTangentCone K (g xBar) (fderiv ℝ g xBar d)) 0 := by
  obtain ⟨κ, hκ⟩ := hasDirMSCQ_iff.1 hmscq
  have h0_TC : (0 : E) ∈ asympSecondOrderTangentCone (g ⁻¹' K) xBar d :=
    zero_mem_asympSecondOrderTangentCone hd
  have hneg_fre : -gradient f xBar ∈
      innerFrechetNormalCone (asympSecondOrderTangentCone (g ⁻¹' K) xBar d) 0 := by
    refine mem_innerFrechetNormalCone_iff_exists_pos.2 ⟨h0_TC, fun ε hε ↦ ⟨1, zero_lt_one,
      fun y hy _ ↦ ?_⟩⟩
    rw [sub_zero, inner_neg_left]
    linarith [second_order_necessary_asymp hf hmin hgrad y hy,
      mul_nonneg hε.le (norm_nonneg y)]
  obtain ⟨lam, hlam_N, -, hlam_eq⟩ :=
    innerLimitingNormalCone_asympSecondOrderTangentCone_preimage_subset hg hκ h0_TC
      (innerFrechetNormalCone_subset_innerLimitingNormalCone _ _ hneg_fre)
  rw [map_zero] at hlam_N
  have h0_TK : (0 : F) ∈ asympSecondOrderTangentCone K (g xBar) (fderiv ℝ g xBar d) := by
    simpa [map_zero] using asympSecondOrderTangentCone_preimage_subset hg h0_TC
  have hlam_dir : lam ∈ dirLimitingNormalCone K (g xBar) (fderiv ℝ g xBar d) :=
    innerLimitingNormalCone_asympSecondOrderTangentCone_subset hK (g xBar) (fderiv ℝ g xBar d)
      0 h0_TK hlam_N
  have hstat : gradient f xBar + (fderiv ℝ g xBar).adjoint lam = 0 := by
    rw [← hlam_eq]; abel
  exact ⟨lam, mem_dirMMultiplierSet_iff.2 ⟨hlam_dir, hstat⟩,
    second_order_necessary_set_constrained_asymp hf hmin hgrad hstat, hlam_N⟩

/-- Parabolic second-order directional M-multiplier necessary condition: under directional MSCQ
and nonemptiness of $T_K^2(g(\bar x); Dg(\bar x) d)$ at a directional local minimizer $\bar x$ in
a critical direction $d$ with $\langle \nabla f(\bar x), d \rangle = 0$, there exist
$\lambda \in \Lambda(\bar x; d)$ and sequences $w_k \in T_{g^{-1}(K)}^2(\bar x; d)$,
$\lambda_k \in N_{T_K^2(g(\bar x); Dg(\bar x) d)}(Dg(\bar x) w_k + D^2 g(\bar x)(d, d))$
such that $\langle \nabla f(\bar x), w_k \rangle + D^2 f(\bar x)(d, d) \to \alpha$,
$\langle Dg(\bar x)^T \lambda_k + \nabla f(\bar x), w_k \rangle \to 0$, $\lambda_k \to \lambda$,
and $\nabla_{xx}^2 L(\bar x, \lambda)(d, d) - \sigma_\Omega(\lambda) \ge 0$. -/
theorem second_order_necessary_dirMMultiplier_tangent
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → ℝ} {g : E → F} {K : Set F} {xBar d : E}
    (hf : ContDiffAt ℝ 2 f xBar) (hg : ContDiffAt ℝ 2 g xBar) (hK : IsClosed K)
    (hmin : IsDirLocalMinOn f (g ⁻¹' K) xBar d) (hgrad : ⟪gradient f xBar, d⟫_ℝ = 0)
    (hmscq : HasDirMSCQ g K xBar d)
    (hneK : (secondOrderTangentSet K (g xBar) (fderiv ℝ g xBar d)).Nonempty) :
    ∃ lam ∈ dirMMultiplierSet f g K xBar d, ∃ (wSeq : ℕ → E) (lamSeq : ℕ → F),
      (∀ k, wSeq k ∈ secondOrderTangentSet (g ⁻¹' K) xBar d) ∧
      (∀ k, lamSeq k ∈ innerLimitingNormalCone
        (secondOrderTangentSet K (g xBar) (fderiv ℝ g xBar d))
        (fderiv ℝ g xBar (wSeq k) + fderiv ℝ (fderiv ℝ g) xBar d d)) ∧
      Tendsto (fun k ↦ ((⟪gradient f xBar, wSeq k⟫_ℝ +
          fderiv ℝ (fderiv ℝ f) xBar d d : ℝ) : EReal)) atTop
        (𝓝 (⨅ w ∈ secondOrderTangentSet (g ⁻¹' K) xBar d,
          ((⟪gradient f xBar, w⟫_ℝ + fderiv ℝ (fderiv ℝ f) xBar d d : ℝ) : EReal))) ∧
      Tendsto (fun k ↦ ⟪(fderiv ℝ g xBar).adjoint (lamSeq k) + gradient f xBar, wSeq k⟫_ℝ)
        atTop (𝓝 0) ∧
      Tendsto lamSeq atTop (𝓝 lam) ∧
      (0 : EReal) ≤ (lagrangianHess f g xBar lam d : EReal) -
        supportFn ((fun w ↦ fderiv ℝ g xBar w + fderiv ℝ (fderiv ℝ g) xBar d d) ''
          secondOrderTangentSet (g ⁻¹' K) xBar d) lam := by
  obtain ⟨κ, hκ⟩ := hasDirMSCQ_iff.1 hmscq
  have hκ0 : 0 ≤ κ := (hasDirMSCQWith_iff.1 hκ).2.1
  let TC2 : Set E := secondOrderTangentSet (g ⁻¹' K) xBar d
  let TK2 : Set F := secondOrderTangentSet K (g xBar) (fderiv ℝ g xBar d)
  have hTC2_ne : TC2.Nonempty :=
    secondOrderTangentSet_preimage_nonempty_of_hasDirMSCQ hg hmscq hneK
  have hTC2_cl : IsClosed TC2 := isClosed_secondOrderTangentSet (g ⁻¹' K) xBar d
  let ψ : E → ℝ := fun u ↦ ⟪gradient f xBar, u⟫_ℝ + fderiv ℝ (fderiv ℝ f) xBar d d
  have hψ_nonneg : ∀ w ∈ TC2, 0 ≤ ψ w := second_order_necessary_tangent hf hmin hgrad
  have hψ_bdd : BddBelow (ψ '' TC2) := ⟨0, by rintro _ ⟨w, hw, rfl⟩; exact hψ_nonneg w hw⟩
  have hψ_cont : Continuous ψ := (continuous_const.inner continuous_id).add continuous_const
  let α : ℝ := sInf (ψ '' TC2)
  have hα_le : ∀ w ∈ TC2, α ≤ ψ w := fun w hw ↦ csInf_le hψ_bdd ⟨w, hw, rfl⟩
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by dsimp [ε]; positivity
  have hu_ex : ∀ k : ℕ, ∃ u ∈ TC2, ψ u < α + ε k := fun k ↦ by
    obtain ⟨_, ⟨u, hu, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt (hTC2_ne.image ψ) (lt_add_of_pos_right α (hε_pos k))
    exact ⟨u, hu, hlt⟩
  choose u hu_mem hu_lt using hu_ex
  let rad : ℕ → ℝ := fun k ↦ 1 + ‖u k‖
  have hrad_pos : ∀ k, 0 < rad k := fun k ↦ by dsimp [rad]; positivity
  have hek : ∀ k : ℕ, ∃ w ∈ TC2,
      ψ w + (ε k / rad k) * dist w (u k) ≤ ψ (u k) ∧
      dist w (u k) ≤ rad k ∧
      ∀ z ∈ TC2, z ≠ w → ψ w < ψ z + (ε k / rad k) * dist z w := fun k ↦
    TauCeti.ekeland_on_isClosed hTC2_cl hψ_cont.continuousOn.lowerSemicontinuousOn hψ_bdd
      (hε_pos k) (hrad_pos k) (hu_mem k) (hu_lt k).le
  choose w hw_mem hw_le hw_dist hw_strict using hek
  let r : ℕ → ℝ := fun k ↦ ε k / rad k
  have hr_pos : ∀ k, 0 < r k := fun k ↦ div_pos (hε_pos k) (hrad_pos k)
  have hψw_lim : Tendsto (fun k ↦ ψ (w k)) atTop (𝓝 α) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := α)).add tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun k ↦ hα_le (w k) (hw_mem k)) (fun k ↦ ?_)
    have h1 := hw_le k
    have h2 : 0 ≤ (ε k / rad k) * dist (w k) (u k) := mul_nonneg (hr_pos k).le dist_nonneg
    have h3 : ψ (u k) < α + ((k : ℝ) + 1)⁻¹ := by simpa [ε, one_div] using hu_lt k
    linarith
  have hwk_normal : ∀ k : ℕ, ∃ v ∈ innerLimitingNormalCone TC2 (w k),
      ‖v + gradient f xBar‖ ≤ r k := fun k ↦ by
    let g₂ : E → ℝ := fun z ↦ r k * ‖z - w k‖
    have hψ_c1 : ContDiffAt ℝ 1 ψ (w k) :=
      (((innerSL ℝ (gradient f xBar)).contDiff).add contDiff_const).contDiffAt
    have hψ_fd : HasFDerivAt ψ (innerSL ℝ (gradient f xBar)) (w k) :=
      (innerSL ℝ (gradient f xBar)).hasFDerivAt.add_const (fderiv ℝ (fderiv ℝ f) xBar d d)
    have hg₂_lip : IsLocallyLipschitzAt g₂ (w k) :=
      ⟨r k, (hr_pos k).le, Set.univ, univ_mem, fun z₁ _ z₂ _ ↦ by
        rw [show g₂ z₁ - g₂ z₂ = r k * (‖z₁ - w k‖ - ‖z₂ - w k‖) by dsimp [g₂]; ring,
          abs_mul, abs_of_pos (hr_pos k)]
        refine mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans ?_) (hr_pos k).le
        rw [show (z₁ - w k) - (z₂ - w k) = z₁ - z₂ by abel]⟩
    have hTC2_lsc : IsLocallyLowerSemicontinuousAt (charIndicator TC2) (w k) :=
      isLocallyLowerSemicontinuousAt_charIndicator (hw_mem k)
        ⟨1, zero_lt_one, hTC2_cl.inter Metric.isClosed_closedBall⟩
    have hloc_min : IsLocalMin (fun z : E ↦
        (charIndicator TC2 z + (g₂ z : EReal)) + (ψ z : EReal)) (w k) := by
      rw [IsLocalMin, IsMinFilter]
      refine Eventually.of_forall fun z ↦ ?_
      rw [charIndicator_of_mem (hw_mem k), zero_add]
      by_cases hz : z ∈ TC2
      · rw [charIndicator_of_mem hz, zero_add, ← EReal.coe_add, ← EReal.coe_add,
          EReal.coe_le_coe_iff]
        dsimp [g₂]; rw [sub_self, norm_zero, mul_zero, zero_add]
        by_cases hEq : z = w k
        · subst hEq; simp
        · have hst := hw_strict k z hz hEq
          rw [dist_eq_norm] at hst
          linarith
      · rw [charIndicator_of_notMem hz, EReal.top_add_coe, EReal.top_add_coe]; exact le_top
    have h0_mem : (0 : E →L[ℝ] ℝ) ∈ limitingSubdiff
        (fun z ↦ (charIndicator TC2 z + (g₂ z : EReal)) + (ψ z : EReal)) (w k) :=
      zero_mem_limitingSubdiff_of_isLocalMin
        (by rw [charIndicator_of_mem (hw_mem k)]; simp)
        (by rw [charIndicator_of_mem (hw_mem k)]; simp) hloc_min
    rw [mem_limitingSubdiff_add_coe_iff_of_contDiffAt hψ_c1, hψ_fd.fderiv] at h0_mem
    have hsub : -gradient f xBar ∈
        innerLimitingSubdiff (fun z ↦ charIndicator TC2 z + (g₂ z : EReal)) (w k) := by
      rw [mem_innerLimitingSubdiff_iff,
        show innerSL ℝ (-gradient f xBar) = 0 - innerSL ℝ (gradient f xBar) by ext; simp]
      exact h0_mem
    obtain ⟨v, hv_ind, ζ, hζ_g2, hv_eq⟩ :=
      innerLimitingSubdiff_add_coe_subset_of_isLocallyLowerSemicontinuousAt hTC2_lsc hg₂_lip hsub
    have hv_norm : v ∈ innerLimitingNormalCone TC2 (w k) := by
      rwa [mem_innerLimitingNormalCone_iff,
        ← mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone (hw_mem k)]
    have hζ_norm : ‖ζ‖ ≤ r k := by
      have hsm := innerLimitingSubdiff_smul_of_nonneg (hr_pos k).le
        (f := fun z ↦ ‖z - w k‖) (xBar := w k) (⟨1, zero_le_one, Set.univ, univ_mem,
          fun z₁ _ z₂ _ ↦ by
            rw [one_mul]
            exact (abs_norm_sub_norm_le _ _).trans_eq
              (by rw [show (z₁ - w k) - (z₂ - w k) = z₁ - z₂ by abel])⟩)
      have hball : ζ ∈ r k • Metric.closedBall (0 : E) 1 := by
        have h1 : ζ ∈ innerLimitingSubdiff (fun z ↦ ((r k * ‖z - w k‖ : ℝ) : EReal)) (w k) := hζ_g2
        rwa [hsm, innerLimitingSubdiff_norm_sub_self_eq_closedBall] at h1
      rcases Set.mem_smul_set.1 hball with ⟨u₀, hu₀, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg (hr_pos k).le]
      exact mul_le_of_le_one_right (hr_pos k).le (by simpa using hu₀)
    refine ⟨v, hv_norm, ?_⟩
    have hdiff : v + gradient f xBar = -ζ := by
      have : v + ζ = -gradient f xBar := hv_eq
      rw [← eq_neg_of_add_eq_zero_left (show (v + gradient f xBar) + ζ = 0 by
        rw [add_right_comm, this]; abel)]
    rwa [hdiff, norm_neg]
  choose v hv_norm hv_diff using hwk_normal
  have hlam_ex : ∀ k : ℕ, ∃ lamk ∈ innerLimitingNormalCone TK2
      (fderiv ℝ g xBar (w k) + fderiv ℝ (fderiv ℝ g) xBar d d),
      ‖lamk‖ ≤ κ * ‖v k‖ ∧ v k = (fderiv ℝ g xBar).adjoint lamk := fun k ↦
    innerLimitingNormalCone_secondOrderTangentSet_preimage_subset hg hκ (hw_mem k) (hv_norm k)
  choose lam₀ hlam₀_N hlam₀_norm hlam₀_adj using hlam_ex
  have hr_le_eps : ∀ k, r k ≤ ε k := fun k ↦
    div_le_self (hε_pos k).le (by dsimp [rad]; linarith [norm_nonneg (u k)])
  have hlam₀_bd : ∀ k : ℕ, ‖lam₀ k‖ ≤ κ * (‖gradient f xBar‖ + 1) := fun k ↦ by
    have hv_bd : ‖v k‖ ≤ ‖gradient f xBar‖ + 1 := by
      have htri : ‖v k‖ ≤ ‖v k + gradient f xBar‖ + ‖gradient f xBar‖ := by
        simpa [add_sub_cancel_right] using norm_sub_le (v k + gradient f xBar) (gradient f xBar)
      have heps1 : ε k ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith [hv_diff k, hr_le_eps k]
    exact (hlam₀_norm k).trans (mul_le_mul_of_nonneg_left hv_bd hκ0)
  obtain ⟨lam, -, φ, hφ, hlam_lim⟩ :=
    (isCompact_closedBall (0 : F) (κ * (‖gradient f xBar‖ + 1))).tendsto_subseq
      fun k ↦ Metric.mem_closedBall.2 (by simpa [dist_zero_right] using hlam₀_bd k)
  have hlam_dir : lam ∈ dirLimitingNormalCone K (g xBar) (fderiv ℝ g xBar d) :=
    (isClosed_dirLimitingNormalCone K (g xBar) (fderiv ℝ g xBar d)).mem_of_tendsto hlam_lim
      (Eventually.of_forall fun m ↦
        innerLimitingNormalCone_secondOrderTangentSet_subset hK (g xBar) (fderiv ℝ g xBar d) _
          (secondOrderTangentSet_preimage_subset hg (hw_mem (φ m))) (hlam₀_N (φ m)))
  have hadj_lim_zero : Tendsto (fun k ↦ (fderiv ℝ g xBar).adjoint (lam₀ k) + gradient f xBar)
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [← hlam₀_adj k]
    exact (hv_diff k).trans (hr_le_eps k)
  have hstat : gradient f xBar + (fderiv ℝ g xBar).adjoint lam = 0 := by
    have h1 : Tendsto (fun m ↦ (fderiv ℝ g xBar).adjoint (lam₀ (φ m)) + gradient f xBar)
        atTop (𝓝 ((fderiv ℝ g xBar).adjoint lam + gradient f xBar)) :=
      (((fderiv ℝ g xBar).adjoint.continuous.tendsto lam).comp hlam_lim).add tendsto_const_nhds
    have h0 := tendsto_nhds_unique h1 (hadj_lim_zero.comp hφ.tendsto_atTop)
    rwa [add_comm] at h0
  have hinner_zero : Tendsto
      (fun k ↦ ⟪(fderiv ℝ g xBar).adjoint (lam₀ k) + gradient f xBar, w k⟫_ℝ) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)))
    rw [Real.norm_eq_abs, ← hlam₀_adj k]
    have hw_bd : ‖w k‖ ≤ 2 * rad k := by
      have h1 : ‖w k‖ ≤ ‖w k - u k‖ + ‖u k‖ := by
        simpa [sub_add_cancel] using norm_add_le (w k - u k) (u k)
      have h2 : ‖w k - u k‖ ≤ rad k := by simpa [dist_eq_norm] using hw_dist k
      dsimp [rad] at h2 ⊢; linarith
    calc |⟪v k + gradient f xBar, w k⟫_ℝ|
        ≤ ‖v k + gradient f xBar‖ * ‖w k‖ := abs_real_inner_le_norm _ _
      _ ≤ r k * (2 * rad k) :=
          mul_le_mul (hv_diff k) hw_bd (norm_nonneg _) (hr_pos k).le
      _ = 2 * ((k : ℝ) + 1)⁻¹ := by
          dsimp [r, ε]; rw [one_div]; field_simp [(hrad_pos k).ne']
  have hinf_eq : (⨅ w ∈ TC2, (ψ w : EReal)) = (α : EReal) :=
    biInf_coe_eq_sInf_of_nonempty_bddBelow hTC2_ne hψ_bdd
  have h42 := second_order_necessary_set_constrained_tangent hf hmin hgrad hstat
  refine ⟨lam, mem_dirMMultiplierSet_iff.2 ⟨hlam_dir, hstat⟩, w ∘ φ, lam₀ ∘ φ,
    fun m ↦ hw_mem (φ m), fun m ↦ hlam₀_N (φ m), ?_,
    hinner_zero.comp hφ.tendsto_atTop, hlam_lim, h42.1.symm ▸ h42.2⟩
  rw [hinf_eq]
  exact (continuous_coe_real_ereal.tendsto α).comp (hψw_lim.comp hφ.tendsto_atTop)

end SecondOrderMultiplier

/-! ### Lower Generalized Support Functions -/

section LowerGenSupport

/-- Comparison inequality for the asymptotic lower generalized support function: under directional
MSCQ at a directional local minimizer $\bar x$ in a critical direction
$d \in T_{g^{-1}(K)}(\bar x)$ with $\langle \nabla f(\bar x), d \rangle = 0$, there exists
$\lambda \in \Lambda(\bar x; d)$ such that for every set
$A \supseteq \Theta = Dg(\bar x)(T_{g^{-1}(K)}''(\bar x; d))$,
$\hat \sigma_{T_K''(g(\bar x); Dg(\bar x) d)}(\lambda) \le
\hat \sigma_{T_K''(g(\bar x); Dg(\bar x) d), A}(\lambda) \le \sigma_\Theta(\lambda)$. -/
theorem lowerGenSupportFun_asymp_le_supportFn
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → ℝ} {g : E → F} {K : Set F} {xBar d : E}
    (hf : ContDiffAt ℝ 2 f xBar) (hg : ContDiffAt ℝ 2 g xBar) (hK : IsClosed K)
    (hd : d ∈ posTangentConeAt (g ⁻¹' K) xBar)
    (hmin : IsDirLocalMinOn f (g ⁻¹' K) xBar d) (hgrad : ⟪gradient f xBar, d⟫_ℝ = 0)
    (hmscq : HasDirMSCQ g K xBar d) :
    ∃ lam ∈ dirMMultiplierSet f g K xBar d,
      ∀ A : Set F, fderiv ℝ g xBar '' asympSecondOrderTangentCone (g ⁻¹' K) xBar d ⊆ A →
        lowerGenSupportFun
            (asympSecondOrderTangentCone K (g xBar) (fderiv ℝ g xBar d)) Set.univ lam ≤
          lowerGenSupportFun
            (asympSecondOrderTangentCone K (g xBar) (fderiv ℝ g xBar d)) A lam ∧
        lowerGenSupportFun
            (asympSecondOrderTangentCone K (g xBar) (fderiv ℝ g xBar d)) A lam ≤
          supportFn (fderiv ℝ g xBar '' asympSecondOrderTangentCone (g ⁻¹' K) xBar d) lam := by
  obtain ⟨lam, hlam_M, -, hlam_N⟩ :=
    second_order_necessary_dirMMultiplier_asymp hf hg hK hd hmin hgrad hmscq
  let Θ : Set F := fderiv ℝ g xBar '' asympSecondOrderTangentCone (g ⁻¹' K) xBar d
  let TK'' : Set F := asympSecondOrderTangentCone K (g xBar) (fderiv ℝ g xBar d)
  have h0_TC : (0 : E) ∈ asympSecondOrderTangentCone (g ⁻¹' K) xBar d :=
    zero_mem_asympSecondOrderTangentCone hd
  have h0_Θ : (0 : F) ∈ Θ := ⟨0, h0_TC, map_zero _⟩
  have h0_TK : (0 : F) ∈ TK'' := by
    simpa [TK'', map_zero] using asympSecondOrderTangentCone_preimage_subset hg h0_TC
  refine ⟨lam, hlam_M, fun A hΘA ↦ ⟨lowerGenSupportFun_univ_le TK'' A lam, ?_⟩⟩
  rw [lowerGenSupportFun_of_nonempty ⟨0, h0_TK⟩]
  have h1 := liminf_le_apply_nhds
    (fun lam' : F ↦ ⨅ u ∈ {u : F | lam' ∈ innerLimitingNormalCone TK'' u} ∩ A,
      (⟪lam', u⟫_ℝ : EReal)) lam
  have h2 : (⨅ u ∈ {u : F | lam ∈ innerLimitingNormalCone TK'' u} ∩ A,
      (⟪lam, u⟫_ℝ : EReal)) ≤ (⟪lam, (0 : F)⟫_ℝ : EReal) :=
    biInf_le (fun u : F ↦ (⟪lam, u⟫_ℝ : EReal)) ⟨hlam_N, hΘA h0_Θ⟩
  exact h1.trans (h2.trans (le_supportFn h0_Θ lam))

/-- Comparison inequality for the parabolic lower generalized support function: under directional
MSCQ and nonemptiness of $T_K^2(g(\bar x); Dg(\bar x) d)$ at a directional local minimizer $\bar x$
in a critical direction $d$ with $\langle \nabla f(\bar x), d \rangle = 0$, there exists
$\lambda \in \Lambda(\bar x; d)$ such that for every set
$B \supseteq \Omega = Dg(\bar x)(T_{g^{-1}(K)}^2(\bar x; d)) + D^2 g(\bar x)(d, d)$,
$\hat \sigma_{T_K^2(g(\bar x); Dg(\bar x) d)}(\lambda) \le
\hat \sigma_{T_K^2(g(\bar x); Dg(\bar x) d), B}(\lambda) \le \sigma_\Omega(\lambda)$. -/
theorem lowerGenSupportFun_tangent_le_supportFn
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → ℝ} {g : E → F} {K : Set F} {xBar d : E}
    (hf : ContDiffAt ℝ 2 f xBar) (hg : ContDiffAt ℝ 2 g xBar) (hK : IsClosed K)
    (hmin : IsDirLocalMinOn f (g ⁻¹' K) xBar d) (hgrad : ⟪gradient f xBar, d⟫_ℝ = 0)
    (hmscq : HasDirMSCQ g K xBar d)
    (hneK : (secondOrderTangentSet K (g xBar) (fderiv ℝ g xBar d)).Nonempty) :
    ∃ lam ∈ dirMMultiplierSet f g K xBar d,
      ∀ B : Set F,
        (fun w ↦ fderiv ℝ g xBar w + fderiv ℝ (fderiv ℝ g) xBar d d) ''
            secondOrderTangentSet (g ⁻¹' K) xBar d ⊆ B →
        lowerGenSupportFun
            (secondOrderTangentSet K (g xBar) (fderiv ℝ g xBar d)) Set.univ lam ≤
          lowerGenSupportFun
            (secondOrderTangentSet K (g xBar) (fderiv ℝ g xBar d)) B lam ∧
        lowerGenSupportFun
            (secondOrderTangentSet K (g xBar) (fderiv ℝ g xBar d)) B lam ≤
          supportFn ((fun w ↦ fderiv ℝ g xBar w + fderiv ℝ (fderiv ℝ g) xBar d d) ''
            secondOrderTangentSet (g ⁻¹' K) xBar d) lam := by
  obtain ⟨lam, hlam_M, wSeq, lamSeq, hw, hlam_k, -, hinner_zero, hlam_lim, -⟩ :=
    second_order_necessary_dirMMultiplier_tangent hf hg hK hmin hgrad hmscq hneK
  let TC2 : Set E := secondOrderTangentSet (g ⁻¹' K) xBar d
  let TK2 : Set F := secondOrderTangentSet K (g xBar) (fderiv ℝ g xBar d)
  let Ω : Set F := (fun w ↦ fderiv ℝ g xBar w + fderiv ℝ (fderiv ℝ g) xBar d d) '' TC2
  let ySeq : ℕ → F := fun k ↦ fderiv ℝ g xBar (wSeq k) + fderiv ℝ (fderiv ℝ g) xBar d d
  have hstat : gradient f xBar + (fderiv ℝ g xBar).adjoint lam = 0 :=
    (mem_dirMMultiplierSet_iff.1 hlam_M).2
  have hdiff_zero : Tendsto (fun k ↦ ⟪lamSeq k - lam, ySeq k⟫_ℝ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ ⟪lamSeq k - lam, fderiv ℝ g xBar (wSeq k)⟫_ℝ) atTop (𝓝 0) := by
      refine hinner_zero.congr fun k ↦ ?_
      rw [← ContinuousLinearMap.adjoint_inner_left, map_sub, sub_eq_add_neg,
        (eq_neg_of_add_eq_zero_left hstat).symm]
    have h2 : Tendsto (fun k ↦ ⟪lamSeq k - lam, fderiv ℝ (fderiv ℝ g) xBar d d⟫_ℝ)
        atTop (𝓝 0) := by
      simpa using (hlam_lim.sub_const lam).inner
        (tendsto_const_nhds (x := fderiv ℝ (fderiv ℝ g) xBar d d))
    simpa [ySeq, inner_add_right] using h1.add h2
  refine ⟨lam, hlam_M, fun B hΩB ↦ ⟨lowerGenSupportFun_univ_le TK2 B lam, ?_⟩⟩
  rw [lowerGenSupportFun_of_nonempty hneK]
  let G : F → EReal := fun lam' ↦
    ⨅ u ∈ {u : F | lam' ∈ innerLimitingNormalCone TK2 u} ∩ B, (⟪lam', u⟫_ℝ : EReal)
  change Filter.liminf G (𝓝 lam) ≤ supportFn Ω lam
  have hS_ne_bot : supportFn Ω lam ≠ ⊥ := by
    intro hbot
    have h0 := le_supportFn (show ySeq 0 ∈ Ω from ⟨wSeq 0, hw 0, rfl⟩) lam
    rw [hbot] at h0; exact EReal.coe_ne_bot _ (le_bot_iff.1 h0)
  by_cases hS_top : supportFn Ω lam = ⊤
  · rw [hS_top]; exact le_top
  · let s : ℝ := (supportFn Ω lam).toReal
    have hs_eq : (s : EReal) = supportFn Ω lam := EReal.coe_toReal hS_top hS_ne_bot
    rw [← hs_eq]
    refine ereal_le_coe_of_forall_pos_le_add fun ε hε ↦ ?_
    have hle_seq : ∀ᶠ k in atTop, G (lamSeq k) ≤ ((s + ε : ℝ) : EReal) := by
      filter_upwards [hdiff_zero.eventually (Iio_mem_nhds hε)] with k hk
      have hyΩ : ySeq k ∈ Ω := ⟨wSeq k, hw k, rfl⟩
      have hy_le : ⟪lam, ySeq k⟫_ℝ ≤ s :=
        EReal.coe_le_coe_iff.1 (hs_eq.symm ▸ le_supportFn hyΩ lam)
      have hG_le : G (lamSeq k) ≤ (⟪lamSeq k, ySeq k⟫_ℝ : EReal) :=
        biInf_le (fun u : F ↦ (⟪lamSeq k, u⟫_ℝ : EReal)) ⟨hlam_k k, hΩB hyΩ⟩
      refine hG_le.trans (EReal.coe_le_coe_iff.2 ?_)
      have hsplit : ⟪lamSeq k, ySeq k⟫_ℝ = ⟪lam, ySeq k⟫_ℝ + ⟪lamSeq k - lam, ySeq k⟫_ℝ := by
        rw [inner_sub_left]; ring
      linarith
    exact Filter.liminf_le_of_frequently_le'
      ((Filter.frequently_map.2 hle_seq.frequently).filter_mono hlam_lim)

/-- Asymptotic second-order necessary condition via the lower generalized support function: under
directional MSCQ at a directional local minimizer $\bar x$ in a critical direction
$d \in T_{g^{-1}(K)}(\bar x)$ with $\langle \nabla f(\bar x), d \rangle = 0$, there exists
$\lambda \in \Lambda(\bar x; d)$ such that
$\hat \sigma_{T_K''(g(\bar x); Dg(\bar x) d), A}(\lambda) \le 0$ for every set
$A \supseteq \Theta = Dg(\bar x)(T_{g^{-1}(K)}''(\bar x; d))$, and in particular
$\hat \sigma_{T_K''(g(\bar x); Dg(\bar x) d)}(\lambda) \le 0$. -/
theorem second_order_necessary_lowerGenSupportFun_asymp
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → ℝ} {g : E → F} {K : Set F} {xBar d : E}
    (hf : ContDiffAt ℝ 2 f xBar) (hg : ContDiffAt ℝ 2 g xBar) (hK : IsClosed K)
    (hd : d ∈ posTangentConeAt (g ⁻¹' K) xBar)
    (hmin : IsDirLocalMinOn f (g ⁻¹' K) xBar d) (hgrad : ⟪gradient f xBar, d⟫_ℝ = 0)
    (hmscq : HasDirMSCQ g K xBar d) :
    ∃ lam ∈ dirMMultiplierSet f g K xBar d,
      (∀ A : Set F, fderiv ℝ g xBar '' asympSecondOrderTangentCone (g ⁻¹' K) xBar d ⊆ A →
        lowerGenSupportFun
          (asympSecondOrderTangentCone K (g xBar) (fderiv ℝ g xBar d)) A lam ≤ 0) ∧
      lowerGenSupportFun
        (asympSecondOrderTangentCone K (g xBar) (fderiv ℝ g xBar d)) Set.univ lam ≤ 0 := by
  obtain ⟨lam, hlam_M, hprop⟩ :=
    lowerGenSupportFun_asymp_le_supportFn hf hg hK hd hmin hgrad hmscq
  have hsup : supportFn (fderiv ℝ g xBar '' asympSecondOrderTangentCone (g ⁻¹' K) xBar d) lam ≤ 0 :=
    second_order_necessary_set_constrained_asymp hf hmin hgrad
      (mem_dirMMultiplierSet_iff.1 hlam_M).2
  exact ⟨lam, hlam_M, fun A hA ↦ (hprop A hA).2.trans hsup,
    (hprop Set.univ (Set.subset_univ _)).2.trans hsup⟩

/-- Parabolic second-order necessary condition via the lower generalized support function: under
directional MSCQ and nonemptiness of $T_K^2(g(\bar x); Dg(\bar x) d)$ at a directional local
minimizer $\bar x$ in a critical direction $d$ with $\langle \nabla f(\bar x), d \rangle = 0$,
there exists $\lambda \in \Lambda(\bar x; d)$ such that
$\nabla_{xx}^2 L(\bar x, \lambda)(d, d) - \hat \sigma_{T_K^2(g(\bar x); Dg(\bar x) d), B}(\lambda)
\ge 0$ for every set $B \supseteq \Omega = Dg(\bar x)(T_{g^{-1}(K)}^2(\bar x; d)) +
D^2 g(\bar x)(d, d)$, and in particular
$\nabla_{xx}^2 L(\bar x, \lambda)(d, d) - \hat \sigma_{T_K^2(g(\bar x); Dg(\bar x) d)}(\lambda)
\ge 0$. -/
theorem second_order_necessary_lowerGenSupportFun_tangent
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → ℝ} {g : E → F} {K : Set F} {xBar d : E}
    (hf : ContDiffAt ℝ 2 f xBar) (hg : ContDiffAt ℝ 2 g xBar) (hK : IsClosed K)
    (hmin : IsDirLocalMinOn f (g ⁻¹' K) xBar d) (hgrad : ⟪gradient f xBar, d⟫_ℝ = 0)
    (hmscq : HasDirMSCQ g K xBar d)
    (hneK : (secondOrderTangentSet K (g xBar) (fderiv ℝ g xBar d)).Nonempty) :
    ∃ lam ∈ dirMMultiplierSet f g K xBar d,
      (∀ B : Set F,
        (fun w ↦ fderiv ℝ g xBar w + fderiv ℝ (fderiv ℝ g) xBar d d) ''
            secondOrderTangentSet (g ⁻¹' K) xBar d ⊆ B →
        (0 : EReal) ≤ (lagrangianHess f g xBar lam d : EReal) -
          lowerGenSupportFun (secondOrderTangentSet K (g xBar) (fderiv ℝ g xBar d)) B lam) ∧
      (0 : EReal) ≤ (lagrangianHess f g xBar lam d : EReal) -
        lowerGenSupportFun
          (secondOrderTangentSet K (g xBar) (fderiv ℝ g xBar d)) Set.univ lam := by
  obtain ⟨lam, hlam_M, hprop⟩ :=
    lowerGenSupportFun_tangent_le_supportFn hf hg hK hmin hgrad hmscq hneK
  have h42 := second_order_necessary_set_constrained_tangent hf hmin hgrad
    (mem_dirMMultiplierSet_iff.1 hlam_M).2
  have hge : (0 : EReal) ≤ (lagrangianHess f g xBar lam d : EReal) -
      supportFn ((fun w ↦ fderiv ℝ g xBar w + fderiv ℝ (fderiv ℝ g) xBar d d) ''
        secondOrderTangentSet (g ⁻¹' K) xBar d) lam :=
    h42.1.symm ▸ h42.2
  exact ⟨lam, hlam_M, fun B hB ↦ hge.trans (ereal_sub_le_sub_left _ (hprop B hB).2),
    hge.trans (ereal_sub_le_sub_left _ (hprop Set.univ (Set.subset_univ _)).2)⟩

end LowerGenSupport

end Papers.arxiv_2404_17696
