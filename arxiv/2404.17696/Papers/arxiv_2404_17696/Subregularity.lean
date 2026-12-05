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

import PaperLib.Optimization.VariationalAnalysis.LimitingCoincidence
import PaperLib.Optimization.VariationalAnalysis.LimitingSumRule
import PaperLib.Optimization.VariationalAnalysis.SubregularityCalculus
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.ProperSpace
import Papers.arxiv_2404_17696.SecondOrderGeometry

/-!
# Directional Limiting Normal Cone Chain Rule under Directional MSCQ

Formalizes Lemma 2.6 (`\label{fxsb}`, `\eqref{bbaa}`, `main.tex:420-433`) of Ouyang, Ye, and
Zhang (`arXiv:2404.17696`): under directional MSCQ for $g(x) \in K$ at $\bar x$ in direction $d$
with modulus $\kappa$,
$$N_{g^{-1}(K)}(\bar x; d) \subseteq \{Dg(\bar x)^T \lambda \mid
  \lambda \in N_K(g(\bar x); Dg(\bar x) d),\; \|\lambda\| \le \kappa \|Dg(\bar x)^T \lambda\|\}.$$
All proofs use standard Lean axioms only.

## Source correspondence

Anchored to `main.tex` (`arXiv:2404.17696`, §2.2, Lemma 2.6).
-/

public section

open Filter Set VariationalAnalysis
open scoped Topology NNReal ENNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2404_17696

section PrivateHelpers

private lemma norm_fst_le_prodLp {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [NormedAddCommGroup H₂] (p : WithLp 2 (H₁ × H₂)) :
    ‖p.fst‖ ≤ ‖p‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg p)
  rw [WithLp.prod_norm_sq_eq_of_L2]
  linarith [sq_nonneg ‖p.snd‖]

private lemma norm_snd_le_prodLp {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [NormedAddCommGroup H₂] (p : WithLp 2 (H₁ × H₂)) :
    ‖p.snd‖ ≤ ‖p‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg p)
  rw [WithLp.prod_norm_sq_eq_of_L2]
  linarith [sq_nonneg ‖p.fst‖]

private lemma tendsto_adjoint_apply {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] {A : ℕ → H₁ →L[ℝ] H₂} {A₀ : H₁ →L[ℝ] H₂} {w : ℕ → H₂} {w₀ : H₂}
    (hA : Tendsto A atTop (𝓝 A₀)) (hw : Tendsto w atTop (𝓝 w₀)) :
    Tendsto (fun k ↦ (A k).adjoint (w k)) atTop (𝓝 (A₀.adjoint w₀)) := by
  have hadj : Tendsto (fun k ↦ (A k).adjoint) atTop (𝓝 A₀.adjoint) :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := H₁) (F := H₂)).continuous.tendsto A₀).comp hA
  have heval : Continuous (fun p : (H₂ →L[ℝ] H₁) × H₂ ↦ p.1 p.2) :=
    (ContinuousLinearMap.isBoundedBilinearMap
      (ContinuousLinearMap.id ℝ (H₂ →L[ℝ] H₁))).continuous
  exact (heval.tendsto (A₀.adjoint, w₀)).comp (hadj.prodMk_nhds hw)

private lemma norm_le_of_mem_innerLimitingSubdiff_lipschitz {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} {x g : H} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ y z, |f y - f z| ≤ L * ‖y - z‖)
    (hg : g ∈ innerLimitingSubdiff (fun z ↦ (f z : EReal)) x) :
    ‖g‖ ≤ L := by
  rw [mem_innerLimitingSubdiff_iff, mem_limitingSubdiff_iff] at hg
  rcases hg with ⟨_, _, u, η, hmem, _, _, hη⟩
  have hη_le : ∀ n, ‖η n‖ ≤ L := fun n ↦ by
    refine ContinuousLinearMap.opNorm_le_bound (η n) hL fun v ↦ ?_
    rw [Real.norm_eq_abs, abs_le]
    have hdir : ∀ w : H, (η n) w ≤ L * ‖w‖ := fun w ↦ by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      by_cases hw : w = 0
      · simp [hw, hε.le]
      · have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
          (mem_frechetSubdiff_coe_iff.1 (hmem n) (ε / ‖w‖) (div_pos hε hw_pos))
        let t : ℝ := r / (2 * ‖w‖)
        have ht_pos : 0 < t := div_pos hr (by positivity)
        have hlt : ‖(u n + t • w) - u n‖ < r := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
          calc t * ‖w‖ = r / 2 := by dsimp [t]; field_simp [hw_pos.ne']
            _ < r := half_lt_self hr
        have h1 : f (u n) + (η n) ((u n + t • w) - u n) -
            (ε / ‖w‖) * ‖(u n + t • w) - u n‖ ≤ f (u n + t • w) :=
          hball (Metric.mem_ball.2 (by rwa [dist_eq_norm]))
        have h2 := (abs_le.1 (hf (u n + t • w) (u n))).2
        rw [add_sub_cancel_left, (η n).map_smul, smul_eq_mul, norm_smul,
          Real.norm_of_nonneg ht_pos.le] at h1
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le] at h2
        have hdiv : (ε / ‖w‖) * (t * ‖w‖) = t * ε := by field_simp [hw_pos.ne']
        exact (mul_le_mul_iff_right₀ ht_pos).1 (by linarith)
    refine ⟨?_, hdir v⟩
    have hneg := hdir (-v); rw [(η n).map_neg, norm_neg] at hneg; linarith
  have hnorm_lim : Tendsto (fun n ↦ ‖η n‖) atTop (𝓝 ‖innerSL ℝ g‖) := hη.norm
  rw [innerSL_apply_norm] at hnorm_lim
  exact le_of_tendsto hnorm_lim (Eventually.of_forall hη_le)

private lemma ball_sub_mem_dirNbhd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {xBar d x y : E} {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hx_ball : ‖x - xBar‖ < δ / 2)
    (hdir : d = 0 ∨ (x ≠ xBar ∧ ‖‖x - xBar‖⁻¹ • (x - xBar) - ‖d‖⁻¹ • d‖ ≤ ρ / 2))
    {r : ℝ} (hr_delta : r ≤ δ / 2)
    (hr_rho : d = 0 ∨ r ≤ (ρ / 4) * ‖x - xBar‖) (hy : y ∈ Metric.ball x r) :
    y - xBar ∈ dirNbhd d ρ δ := by
  have hy_norm : ‖y - xBar‖ ≤ δ := by
    have hxy : ‖y - x‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.1 hy
    exact (norm_sub_le_norm_sub_add_norm_sub y x xBar).trans (by linarith)
  rcases eq_or_ne d 0 with rfl | hd0
  · rw [dirNbhd_zero, Metric.mem_closedBall, dist_zero_right]; exact hy_norm
  · have hxne := (hdir.resolve_left hd0).1
    have hunit_x := (hdir.resolve_left hd0).2
    have hr_rho' := hr_rho.resolve_left hd0
    by_cases hy0 : y = xBar
    · subst hy0; rw [sub_self]; exact zero_mem_dirNbhd hδ.le
    · have hy_norm_pos : 0 < ‖x - xBar‖ := norm_pos_iff.2 (sub_ne_zero.2 hxne)
      have hxy : ‖y - x‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.1 hy
      have hunit_y_x : ‖‖y - xBar‖⁻¹ • (y - xBar) - ‖x - xBar‖⁻¹ • (x - xBar)‖ ≤ ρ / 2 := by
        rw [norm_sub_rev]
        calc ‖‖x - xBar‖⁻¹ • (x - xBar) - ‖y - xBar‖⁻¹ • (y - xBar)‖
            ≤ 2 * ‖(x - xBar) - (y - xBar)‖ / ‖x - xBar‖ :=
              norm_unit_sub_unit_le (sub_ne_zero.2 hxne) (sub_ne_zero.2 hy0)
          _ = 2 * ‖y - x‖ / ‖x - xBar‖ := by
              rw [show (x - xBar) - (y - xBar) = -(y - x) by abel, norm_neg]
          _ ≤ 2 * ((ρ / 4) * ‖x - xBar‖) / ‖x - xBar‖ := by
              gcongr; exact hxy.le.trans hr_rho'
          _ = ρ / 2 := by field_simp [hy_norm_pos.ne']; ring
      have htri := norm_add_le
        (‖y - xBar‖⁻¹ • (y - xBar) - ‖x - xBar‖⁻¹ • (x - xBar))
        (‖x - xBar‖⁻¹ • (x - xBar) - ‖d‖⁻¹ • d)
      rw [sub_add_sub_cancel] at htri
      exact (mem_dirNbhd_iff_unit hd0 (sub_ne_zero.2 hy0)).2 ⟨hy_norm, by linarith⟩

end PrivateHelpers

/-! ### Lemma 2.6: Directional Limiting Normal Cone Chain Rule under MSCQ -/

section NormalConeChainRule

private lemma exists_innerLimitingNormalCone_near_of_frechet
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {g : E → F} {K : Set F} {xBar : E} {R κ' : ℝ}
    (hK : IsClosed K) (hg_ball : ∀ z ∈ Metric.ball xBar (2 * R), ContDiffAt ℝ 1 g z)
    (hxBar : g xBar ∈ K) (hR : 0 < R) (hκ' : 0 < κ')
    {x u : E} (hx_ball : ‖x - xBar‖ < R / 4)
    (hu : u ∈ innerFrechetNormalCone (g ⁻¹' K) x)
    {ρ ε : ℝ} (hρ : 0 < ρ) (hρ_le : ρ ≤ R / 4) (hε : 0 < ε)
    (hreg : ∀ z ∈ Metric.ball x ρ, Metric.infDist z (g ⁻¹' K) ≤ κ' * Metric.infDist (g z) K) :
    ∃ w ∈ innerLimitingNormalCone K (g x),
      ‖w‖ ≤ κ' * ‖u‖ + 3 * ε ∧
      ‖(fderiv ℝ g x).adjoint w - u‖ ≤ (‖fderiv ℝ g x‖ + 1) * (2 * ε) := by
  have hx_pre : x ∈ g ⁻¹' K := hu.1
  have hx_c1 : ContDiffAt ℝ 1 g x :=
    hg_ball x (Metric.mem_ball.2 (by rw [dist_eq_norm]; linarith))
  have hg_contOn : ContinuousOn g (Metric.closedBall xBar R) := fun z hz ↦
    (hg_ball z (Metric.mem_ball.2
      ((Metric.mem_closedBall.1 hz).trans_lt (by linarith)))).continuousAt.continuousWithinAt
  let C_loc : Set E := (g ⁻¹' K) ∩ Metric.closedBall xBar R
  have hC_loc_cl : IsClosed C_loc := by
    dsimp [C_loc]; rw [Set.inter_comm]
    exact hg_contOn.preimage_isClosed_of_isClosed Metric.isClosed_closedBall hK
  have hxBar_loc : xBar ∈ C_loc := ⟨hxBar, Metric.mem_closedBall_self hR.le⟩
  obtain ⟨r, hr, hfre⟩ := (mem_innerFrechetNormalCone_iff_exists_pos.1 hu).2 ε hε
  let ρ' : ℝ := min ρ (r / 4)
  have hρ' : 0 < ρ' := lt_min hρ (by positivity)
  let c : ℝ := κ' * ‖u‖ + ε
  have hc_pos : 0 < c := by positivity
  have hpen : ∀ z ∈ Metric.ball x ρ', ∀ y ∈ K,
      ⟪u, z - x⟫_ℝ - 2 * ε * ‖z - x‖ ≤ c * ‖g z - y‖ := fun z hz y hy ↦ by
    have hzx : ‖z - x‖ < ρ' := by simpa [dist_eq_norm] using Metric.mem_ball.1 hz
    have hzx_ρ : z ∈ Metric.ball x ρ :=
      Metric.mem_ball.2 (by rw [dist_eq_norm]; exact hzx.trans_le (min_le_left _ _))
    have hz_xBar : ‖z - xBar‖ < R / 2 :=
      (norm_sub_le_norm_sub_add_norm_sub z x xBar).trans_lt
        (by linarith [show ρ' ≤ R / 4 from (min_le_left _ _).trans hρ_le])
    obtain ⟨z', hz'C, hz'_dist⟩ := hC_loc_cl.exists_infDist_eq_dist ⟨xBar, hxBar_loc⟩ z
    have hzz'_norm : ‖z - z'‖ = Metric.infDist z C_loc := by rw [← dist_eq_norm, hz'_dist]
    have hxC : x ∈ C_loc := ⟨hx_pre, Metric.mem_closedBall.2 (by rw [dist_eq_norm]; linarith)⟩
    have hzz'_le_zx : ‖z - z'‖ ≤ ‖z - x‖ := by
      rw [hzz'_norm, ← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hxC
    have hzz'_inf : ‖z - z'‖ = Metric.infDist z (g ⁻¹' K) := by
      refine le_antisymm ?_ ?_
      · rw [Metric.le_infDist ⟨xBar, hxBar⟩]
        intro w hw
        by_cases hwR : w ∈ Metric.closedBall xBar R
        · rw [hzz'_norm]; exact Metric.infDist_le_dist_of_mem ⟨hw, hwR⟩
        · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hwR
          have hzw : R / 2 < ‖z - w‖ := by
            have h1 := norm_sub_le_norm_sub_add_norm_sub w z xBar
            rw [norm_sub_rev w z] at h1; linarith
          rw [dist_eq_norm]
          linarith [show ‖z - x‖ < R / 4 from
            hzx.trans_le ((min_le_left _ _).trans hρ_le)]
      · rw [hzz'_norm]
        exact (Metric.le_infDist ⟨xBar, hxBar_loc⟩).2 fun w hw ↦ Metric.infDist_le_dist_of_mem hw.1
    have hzz'_sub : ‖z - z'‖ ≤ κ' * Metric.infDist (g z) K := by
      rw [hzz'_inf]; exact hreg z hzx_ρ
    have hz'x_lt : ‖z' - x‖ < r := by
      have h1 := norm_sub_le_norm_sub_add_norm_sub z' z x
      rw [norm_sub_rev z' z] at h1
      have h2 : ρ' ≤ r / 4 := min_le_right _ _
      linarith
    have hfre_z' : ⟪u, z' - x⟫_ℝ ≤ ε * ‖z' - x‖ := hfre z' hz'C.1 hz'x_lt
    have hfre_z'' : ⟪u, z' - x⟫_ℝ ≤ 2 * ε * ‖z - x‖ := by
      have h1 := norm_sub_le_norm_sub_add_norm_sub z' z x
      rw [norm_sub_rev z' z] at h1; nlinarith
    have hsplit : ⟪u, z - x⟫_ℝ = ⟪u, z' - x⟫_ℝ + ⟪u, z - z'⟫_ℝ := by
      rw [← inner_add_right]; congr 1; abel
    have hcs : ⟪u, z - z'⟫_ℝ ≤ ‖u‖ * ‖z - z'‖ := real_inner_le_norm u (z - z')
    have hdist_y : Metric.infDist (g z) K ≤ ‖g z - y‖ := by
      rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hy
    have hmain : ⟪u, z - x⟫_ℝ ≤ 2 * ε * ‖z - x‖ + κ' * ‖u‖ * ‖g z - y‖ := by
      have hmul1 : ‖u‖ * ‖z - z'‖ ≤ ‖u‖ * (κ' * Metric.infDist (g z) K) :=
        mul_le_mul_of_nonneg_left hzz'_sub (norm_nonneg u)
      have hmul2 : κ' * ‖u‖ * Metric.infDist (g z) K ≤ κ' * ‖u‖ * ‖g z - y‖ :=
        mul_le_mul_of_nonneg_left hdist_y (mul_nonneg hκ'.le (norm_nonneg u))
      linarith
    have hone : κ' * ‖u‖ * ‖g z - y‖ ≤ c * ‖g z - y‖ := by
      dsimp [c]; nlinarith [norm_nonneg (g z - y)]
    linarith
  let P := WithLp 2 (E × F)
  let q : P := WithLp.toLp 2 (x, g x)
  let S : Set P := WithLp.ofLp ⁻¹' (Set.univ ×ˢ K)
  let e : P ≃L[ℝ] (E × F) := WithLp.prodContinuousLinearEquiv 2 ℝ E F
  let π₁ : P →L[ℝ] E := (ContinuousLinearMap.fst ℝ E F).comp (e : P →L[ℝ] E × F)
  let π₂ : P →L[ℝ] F := (ContinuousLinearMap.snd ℝ E F).comp (e : P →L[ℝ] E × F)
  let H_map : P → F := fun p ↦ g (π₁ p) - π₂ p
  let ψ₁ : P → ℝ := fun p ↦ c * ‖H_map p‖
  let ψ₂ : P → ℝ := fun p ↦ 2 * ε * ‖p.fst - x‖
  let ψ₃ : P → ℝ := fun p ↦ -⟪u, p.fst - x⟫_ℝ
  have hqS : q ∈ S := ⟨trivial, hx_pre⟩
  have hS_cl : IsClosed S := (isClosed_univ.prod hK).preimage e.continuous
  have hS_lsc : IsLocallyLowerSemicontinuousAt (charIndicator S) q :=
    isLocallyLowerSemicontinuousAt_charIndicator hqS
      ⟨1, zero_lt_one, hS_cl.inter Metric.isClosed_closedBall⟩
  have hH_c1 : ContDiffAt ℝ 1 H_map q :=
    (hx_c1.comp q π₁.contDiff.contDiffAt).sub π₂.contDiff.contDiffAt
  have hH_fderiv : HasFDerivAt H_map ((fderiv ℝ g x).comp π₁ - π₂) q :=
    ((hx_c1.differentiableAt one_ne_zero).hasFDerivAt.comp q π₁.hasFDerivAt).sub π₂.hasFDerivAt
  have hψ₁_lip : IsLocallyLipschitzAt ψ₁ q := by
    obtain ⟨K₀, U₀, hU₀, hlip₀⟩ := hH_c1.exists_lipschitzOnWith
    refine ⟨c * K₀, mul_nonneg hc_pos.le K₀.coe_nonneg, U₀, hU₀, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
    change |c * ‖H_map p₁‖ - c * ‖H_map p₂‖| ≤ c * (K₀ : ℝ) * ‖p₁ - p₂‖
    rw [← mul_sub, abs_mul, abs_of_pos hc_pos, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans
      (by simpa [dist_eq_norm] using hlip₀.dist_le_mul p₁ hp₁ p₂ hp₂)) hc_pos.le
  have hψ₂_bd : ∀ p₁ p₂ : P, |ψ₂ p₁ - ψ₂ p₂| ≤ (2 * ε) * ‖p₁ - p₂‖ := fun p₁ p₂ ↦ by
    have hsub : (p₁.fst - x) - (p₂.fst - x) = (p₁ - p₂).fst := by
      change (p₁.fst - x) - (p₂.fst - x) = p₁.fst - p₂.fst; abel
    rw [show 2 * ε * ‖p₁.fst - x‖ - 2 * ε * ‖p₂.fst - x‖ =
      2 * ε * (‖p₁.fst - x‖ - ‖p₂.fst - x‖) by ring, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left
      ((abs_norm_sub_norm_le _ _).trans (hsub ▸ norm_fst_le_prodLp (p₁ - p₂))) (by positivity)
  have hψ₂_lip : IsLocallyLipschitzAt ψ₂ q :=
    ⟨2 * ε, by positivity, Set.univ, univ_mem, fun p₁ _ p₂ _ ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using hψ₂_bd p₁ p₂⟩
  have hψ₃_lip : IsLocallyLipschitzAt ψ₃ q :=
    ⟨‖u‖, norm_nonneg u, Set.univ, univ_mem, fun p₁ _ p₂ _ ↦ by
      change |ψ₃ p₁ - ψ₃ p₂| ≤ ‖u‖ * ‖p₁ - p₂‖
      have hsub : ψ₃ p₁ - ψ₃ p₂ = ⟪u, (p₂ - p₁).fst⟫_ℝ := by
        change -⟪u, p₁.fst - x⟫_ℝ - -⟪u, p₂.fst - x⟫_ℝ = ⟪u, p₂.fst - p₁.fst⟫_ℝ
        rw [neg_sub_neg, ← inner_sub_right, sub_sub_sub_cancel_right]
      rw [hsub]
      exact (abs_real_inner_le_norm u (p₂ - p₁).fst).trans
        (mul_le_mul_of_nonneg_left
          ((norm_fst_le_prodLp (p₂ - p₁)).trans_eq (norm_sub_rev p₂ p₁)) (norm_nonneg u))⟩
  have hloc_min :
      IsLocalMin (fun p : P ↦ charIndicator S p + ((ψ₁ p + ψ₂ p + ψ₃ p : ℝ) : EReal)) q := by
    rw [IsLocalMin, IsMinFilter]
    refine Filter.mem_of_superset (Metric.ball_mem_nhds q hρ') fun p hp ↦ ?_
    have hH_q : H_map q = 0 := sub_self (g x)
    have hq0 : ψ₁ q + ψ₂ q + ψ₃ q = 0 := by dsimp [ψ₁, ψ₂, ψ₃]; rw [hH_q]; simp [q]
    change charIndicator S q + ((ψ₁ q + ψ₂ q + ψ₃ q : ℝ) : EReal) ≤
      charIndicator S p + ((ψ₁ p + ψ₂ p + ψ₃ p : ℝ) : EReal)
    rw [charIndicator_of_mem hqS, hq0, EReal.coe_zero, zero_add]
    by_cases hpS : p ∈ S
    · rw [charIndicator_of_mem hpS, zero_add, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      have hp_fst : p.fst ∈ Metric.ball x ρ' := Metric.mem_ball.2 <| by
        rw [dist_eq_norm]
        exact (norm_fst_le_prodLp (p - q)).trans_lt
          (by simpa [dist_eq_norm, q] using Metric.mem_ball.1 hp)
      have h1 := hpen p.fst hp_fst p.snd hpS.2
      have hH_p : H_map p = g p.fst - p.snd := rfl
      dsimp [ψ₁, ψ₂, ψ₃]; rw [hH_p]; linarith
    · rw [charIndicator_of_notMem hpS, EReal.top_add_coe]; exact le_top
  have h0_mem : (0 : P) ∈ innerLimitingSubdiff
      (fun p : P ↦ charIndicator S p + ((ψ₁ p + ψ₂ p + ψ₃ p : ℝ) : EReal)) q := by
    rw [mem_innerLimitingSubdiff_iff, map_zero]
    exact zero_mem_limitingSubdiff_of_isLocalMin
      (by rw [charIndicator_of_mem hqS]; simp) (by rw [charIndicator_of_mem hqS]; simp) hloc_min
  obtain ⟨ξ₁, hξ₁, ξ_phi, hξ_phi, hsum0⟩ :=
    innerLimitingSubdiff_add_coe_subset_of_isLocallyLowerSemicontinuousAt hS_lsc
      ((hψ₁_lip.add hψ₂_lip).add hψ₃_lip) h0_mem
  have hξ₁_norm : ξ₁ ∈ innerLimitingNormalCone S q := by
    rwa [mem_innerLimitingNormalCone_iff,
      ← mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone hqS]
  have hξ₁_prod := mem_innerLimitingNormalCone_prodLp_iff.1 hξ₁_norm
  have hξ₁_fst : ξ₁.fst = 0 := by
    have h1 := hξ₁_prod.1; rwa [innerLimitingNormalCone_univ, mem_singleton_iff] at h1
  have hξ₁_snd : ξ₁.snd ∈ innerLimitingNormalCone K (g x) := hξ₁_prod.2
  let ℓ : P →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 (-u, (0 : F)))
  have hψ₃_eq : ψ₃ = fun p ↦ ℓ p - ℓ q := funext fun p ↦ by
    change -⟪u, p.fst - x⟫_ℝ =
      ⟪WithLp.toLp 2 (-u, (0 : F)), p⟫_ℝ - ⟪WithLp.toLp 2 (-u, (0 : F)), q⟫_ℝ
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
      inner_zero_left, inner_zero_left, add_zero, add_zero, inner_sub_right, inner_neg_left,
      inner_neg_left, neg_sub, sub_neg_eq_add, add_comm]
    rfl
  have hψ₃_c1 : ContDiffAt ℝ 1 ψ₃ q := hψ₃_eq ▸ (ℓ.contDiff.sub contDiff_const).contDiffAt
  have hψ₃_fd : HasFDerivAt ψ₃ ℓ q := hψ₃_eq ▸ ℓ.hasFDerivAt.sub_const (ℓ q)
  have hξ_phi_lim : innerSL ℝ ξ_phi ∈ limitingSubdiff
      (fun p ↦ ((ψ₁ p + ψ₂ p : ℝ) : EReal) + (ψ₃ p : EReal)) q := by
    convert mem_innerLimitingSubdiff_iff.1 hξ_phi using 2; simp [EReal.coe_add, add_assoc]
  rw [mem_limitingSubdiff_add_coe_iff_of_contDiffAt hψ₃_c1, hψ₃_fd.fderiv] at hξ_phi_lim
  let ζ₁₂ : P := ξ_phi - WithLp.toLp 2 (-u, (0 : F))
  have hζ₁₂ : ζ₁₂ ∈ innerLimitingSubdiff (fun p ↦ ((ψ₁ p + ψ₂ p : ℝ) : EReal)) q := by
    rw [mem_innerLimitingSubdiff_iff, show innerSL ℝ ζ₁₂ = innerSL ℝ ξ_phi - ℓ by
      dsimp [ζ₁₂, ℓ]; ext p; simp]
    exact hξ_phi_lim
  have hsum_lip : innerLimitingSubdiff (fun p ↦ ((ψ₁ p + ψ₂ p : ℝ) : EReal)) q ⊆
      innerLimitingSubdiff (fun p ↦ (ψ₁ p : EReal)) q +
      innerLimitingSubdiff (fun p ↦ (ψ₂ p : EReal)) q := by
    have h := innerLimitingSubdiff_sum_subset_of_isLocallyLipschitzAt
      (s := (Finset.univ : Finset (Fin 2))) (φ := fun i p ↦ if i = 0 then ψ₁ p else ψ₂ p)
      (xBar := q) fun i _ ↦ by fin_cases i <;> assumption
    simpa [Fin.sum_univ_two] using h
  obtain ⟨ζ₁, hζ₁, ζ₂, hζ₂, hζ₁₂_eq⟩ := Set.mem_add.1 (hsum_lip hζ₁₂)
  have hζ₂_norm : ‖ζ₂‖ ≤ 2 * ε :=
    norm_le_of_mem_innerLimitingSubdiff_lipschitz (by positivity) hψ₂_bd hζ₂
  have hζ₁_scaled : ζ₁ ∈ c • innerLimitingSubdiff (fun p ↦ (‖H_map p‖ : EReal)) q := by
    have hsm := innerLimitingSubdiff_smul_of_pos hc_pos (f := fun p ↦ (‖H_map p‖ : EReal))
      (xBar := q)
    exact hsm ▸ (by simpa [ψ₁] using hζ₁)
  obtain ⟨ζ₁₀, hζ₁₀, rfl⟩ := Set.mem_smul_set.1 hζ₁_scaled
  obtain ⟨μ, hμ_norm, hμ_eq⟩ := innerLimitingSubdiff_norm_comp_subset hH_c1 hζ₁₀
  have hadj_H : (fderiv ℝ H_map q).adjoint μ = WithLp.toLp 2 ((fderiv ℝ g x).adjoint μ, -μ) := by
    rw [hH_fderiv.fderiv]; refine ext_inner_right ℝ fun h ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, sub_apply, ContinuousLinearMap.comp_apply,
      inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left, WithLp.prod_inner_apply,
      WithLp.ofLp_toLp, inner_neg_left]
    rfl
  have hζ₁_eq : c • ζ₁₀ = WithLp.toLp 2 ((fderiv ℝ g x).adjoint (c • μ), -(c • μ)) := by
    rw [← hμ_eq, hadj_H]
    exact (WithLp.ofLp_injective (p := 2)) (by
      rw [WithLp.ofLp_smul, WithLp.ofLp_toLp, WithLp.ofLp_toLp, Prod.smul_mk, map_smul, smul_neg])
  have htot : ξ₁ + (c • ζ₁₀ + ζ₂ + WithLp.toLp 2 (-u, (0 : F))) = 0 := by
    change c • ζ₁₀ + ζ₂ = ζ₁₂ at hζ₁₂_eq
    change ξ₁ + ξ_phi = 0 at hsum0
    dsimp [ζ₁₂] at hζ₁₂_eq
    rw [hζ₁₂_eq, sub_add_cancel, hsum0]
  have htot_of : (ξ₁ + (c • ζ₁₀ + ζ₂ + WithLp.toLp 2 (-u, (0 : F)))).ofLp = 0 :=
    congrArg WithLp.ofLp htot
  rw [WithLp.ofLp_add, WithLp.ofLp_add, WithLp.ofLp_add, hζ₁_eq, WithLp.ofLp_toLp] at htot_of
  have hfst0 : ξ₁.fst + ((fderiv ℝ g x).adjoint (c • μ) + ζ₂.fst + -u) = 0 :=
    congrArg Prod.fst htot_of
  have hsnd0 : ξ₁.snd + (-(c • μ) + ζ₂.snd + 0) = 0 := congrArg Prod.snd htot_of
  rw [hξ₁_fst, zero_add] at hfst0
  rw [add_zero] at hsnd0
  have hμ_w : c • μ = ξ₁.snd + ζ₂.snd := by
    rw [← sub_eq_zero,
      show c • μ - (ξ₁.snd + ζ₂.snd) = -(ξ₁.snd + (-(c • μ) + ζ₂.snd)) by abel, hsnd0, neg_zero]
  have hcm_norm : ‖c • μ‖ ≤ c := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
    exact mul_le_of_le_one_right hc_pos.le hμ_norm
  refine ⟨ξ₁.snd, hξ₁_snd, ?_, ?_⟩
  · calc ‖ξ₁.snd‖ = ‖c • μ - ζ₂.snd‖ := by rw [hμ_w, add_sub_cancel_right]
      _ ≤ ‖c • μ‖ + ‖ζ₂.snd‖ := norm_sub_le _ _
      _ ≤ c + 2 * ε := add_le_add hcm_norm ((norm_snd_le_prodLp ζ₂).trans hζ₂_norm)
      _ = κ' * ‖u‖ + 3 * ε := by dsimp [c]; ring
  · have hu_eq : u = (fderiv ℝ g x).adjoint (c • μ) + ζ₂.fst := by
      rw [← sub_eq_zero,
        show u - ((fderiv ℝ g x).adjoint (c • μ) + ζ₂.fst) =
          -((fderiv ℝ g x).adjoint (c • μ) + ζ₂.fst + -u) by abel, hfst0, neg_zero]
    rw [hu_eq, hμ_w, map_add,
      show (fderiv ℝ g x).adjoint ξ₁.snd -
        ((fderiv ℝ g x).adjoint ξ₁.snd + (fderiv ℝ g x).adjoint ζ₂.snd + ζ₂.fst) =
        -((fderiv ℝ g x).adjoint ζ₂.snd + ζ₂.fst) by abel, norm_neg]
    calc ‖(fderiv ℝ g x).adjoint ζ₂.snd + ζ₂.fst‖
        ≤ ‖(fderiv ℝ g x).adjoint ζ₂.snd‖ + ‖ζ₂.fst‖ := norm_add_le _ _
      _ ≤ ‖(fderiv ℝ g x).adjoint‖ * ‖ζ₂.snd‖ + ‖ζ₂.fst‖ :=
          add_le_add ((fderiv ℝ g x).adjoint.le_opNorm ζ₂.snd) le_rfl
      _ ≤ ‖fderiv ℝ g x‖ * (2 * ε) + 2 * ε := by
          rw [LinearIsometryEquiv.norm_map]
          exact add_le_add (mul_le_mul_of_nonneg_left ((norm_snd_le_prodLp ζ₂).trans hζ₂_norm)
            (norm_nonneg _)) ((norm_fst_le_prodLp ζ₂).trans hζ₂_norm)
      _ = (‖fderiv ℝ g x‖ + 1) * (2 * ε) := by ring

private lemma dirLimitingNormalCone_preimage_subset_gt
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {g : E → F} {K : Set F} {xBar d : E} {κ κ' : ℝ}
    (hg : ContDiffAt ℝ 1 g xBar) (hK : IsClosed K)
    (hmscq : HasDirMSCQWith g K xBar d κ) (hκ' : κ < κ') :
    dirLimitingNormalCone (g ⁻¹' K) xBar d ⊆
      {v : E | ∃ lam ∈ dirLimitingNormalCone K (g xBar) (fderiv ℝ g xBar d),
        ‖lam‖ ≤ κ' * ‖v‖ ∧ v = (fderiv ℝ g xBar).adjoint lam} := by
  classical
  intro v hv
  obtain ⟨hxBar, hκ_nonneg, _⟩ := hasDirMSCQWith_iff.1 hmscq
  have hκ'_pos : 0 < κ' := hκ_nonneg.trans_lt hκ'
  obtain ⟨ρ₀, hρ₀, δ₀, hδ₀, hreg⟩ := hmscq.exists_dist_bound hκ'
  obtain ⟨δ₁, hδ₁, hg_ball⟩ := Metric.eventually_nhds_iff.1 (hg.eventually (by decide))
  let R : ℝ := min (δ₁ / 3) 1
  have hR_pos : 0 < R := lt_min (by positivity) zero_lt_one
  have hg_ball' : ∀ z ∈ Metric.ball xBar (2 * R), ContDiffAt ℝ 1 g z := fun z hz ↦
    hg_ball ((Metric.mem_ball.1 hz).trans_le (by linarith [min_le_left (δ₁ / 3) 1]))
  rcases mem_dirLimitingNormalCone_iff.1 hv with ⟨t, dk, vk, ht_pos, ht₀, hdk, hvk, hmem⟩
  let x : ℕ → E := fun k ↦ xBar + t k • dk k
  have hx_lim : Tendsto x atTop (𝓝 xBar) := by
    simpa [x] using tendsto_const_nhds.add (ht₀.smul hdk)
  have hx_small : ∀ᶠ k in atTop, ‖x k - xBar‖ < min (R / 4) (δ₀ / 2) :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hx_lim).eventually
      (Iio_mem_nhds (lt_min (by positivity) (half_pos hδ₀)))
  have hdir_tail : ∀ᶠ k in atTop,
      d = 0 ∨ (x k ≠ xBar ∧
        ‖‖x k - xBar‖⁻¹ • (x k - xBar) - ‖d‖⁻¹ • d‖ ≤ ρ₀ / 2) := by
    by_cases hd0 : d = 0
    · exact Eventually.of_forall fun _ ↦ Or.inl hd0
    · have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 hd0
      have hdk_ne : ∀ᶠ k in atTop, dk k ≠ 0 := hdk.eventually (isOpen_ne.mem_nhds hd0)
      have hdk_unit : Tendsto (fun k ↦ ‖dk k‖⁻¹ • dk k) atTop (𝓝 (‖d‖⁻¹ • d)) :=
        (hdk.norm.inv₀ hd_pos.ne').smul hdk
      filter_upwards [hdk_ne, (tendsto_iff_norm_sub_tendsto_zero.1 hdk_unit).eventually
        (Iic_mem_nhds (half_pos hρ₀))] with k hdk_ne_k hunit_k
      refine Or.inr ⟨fun hx0 ↦ hdk_ne_k ?_, ?_⟩
      · have hzero : t k • dk k = 0 := by simpa [x] using sub_eq_zero.2 hx0
        exact (smul_eq_zero.1 hzero).resolve_left (ht_pos k).ne'
      · have hnorm_x : ‖x k - xBar‖⁻¹ • (x k - xBar) = ‖dk k‖⁻¹ • dk k := by
          rw [show x k - xBar = t k • dk k by simp [x], norm_smul,
            Real.norm_of_nonneg (ht_pos k).le, mul_inv, smul_smul]
          congr 1; field_simp [(ht_pos k).ne']
        rwa [hnorm_x]
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (hx_small.and hdir_tail)
  let t₀ : ℕ → ℝ := fun k ↦ t (k + K₀)
  let dk₀ : ℕ → E := fun k ↦ dk (k + K₀)
  let x₀ : ℕ → E := fun k ↦ x (k + K₀)
  let vk₀ : ℕ → E := fun k ↦ vk (k + K₀)
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have ht₀_pos : ∀ k, 0 < t₀ k := fun k ↦ ht_pos (k + K₀)
  have ht₀_lim : Tendsto t₀ atTop (𝓝 0) := ht₀.comp (tendsto_add_atTop_nat K₀)
  have hdk₀_lim : Tendsto dk₀ atTop (𝓝 d) := hdk.comp (tendsto_add_atTop_nat K₀)
  have hx₀_lim : Tendsto x₀ atTop (𝓝 xBar) := hx_lim.comp (tendsto_add_atTop_nat K₀)
  have hvk₀_lim : Tendsto vk₀ atTop (𝓝 v) := hvk.comp (tendsto_add_atTop_nat K₀)
  have hstep : ∀ k : ℕ, ∃ w ∈ innerLimitingNormalCone K (g (x₀ k)),
      ‖w‖ ≤ κ' * ‖vk₀ k‖ + 3 * ε k ∧
      ‖(fderiv ℝ g (x₀ k)).adjoint w - vk₀ k‖ ≤ (‖fderiv ℝ g (x₀ k)‖ + 1) * (2 * ε k) :=
    fun k ↦ by
      have hk := hK₀ (k + K₀) (Nat.le_add_left K₀ k)
      have hxk_lt : ‖x₀ k - xBar‖ < min (R / 4) (δ₀ / 2) := hk.1
      let ρ_k : ℝ := if hd : d = 0 then min (R / 4) (δ₀ / 2)
        else min (R / 4) (min (δ₀ / 2) ((ρ₀ / 4) * ‖x₀ k - xBar‖))
      have hρ_k_pos : 0 < ρ_k := by
        dsimp [ρ_k]; split_ifs with hd
        · exact lt_min (by positivity) (half_pos hδ₀)
        · have hxne := (hk.2.resolve_left hd).1
          exact lt_min (by positivity) (lt_min (half_pos hδ₀)
            (mul_pos (by positivity) (norm_pos_iff.2 (sub_ne_zero.2 hxne))))
      have hρ_k_le_R : ρ_k ≤ R / 4 := by
        dsimp [ρ_k]; split_ifs <;> exact min_le_left _ _
      have hρ_k_le_δ : ρ_k ≤ δ₀ / 2 := by
        dsimp [ρ_k]; split_ifs
        · exact min_le_right _ _
        · exact (min_le_right _ _).trans (min_le_left _ _)
      have hρ_k_le_rho : d = 0 ∨ ρ_k ≤ (ρ₀ / 4) * ‖x₀ k - xBar‖ := by
        by_cases hd : d = 0
        · exact Or.inl hd
        · exact Or.inr (by
            dsimp [ρ_k]; split_ifs
            exact (min_le_right _ _).trans (min_le_right _ _))
      exact exists_innerLimitingNormalCone_near_of_frechet hK hg_ball' hxBar hR_pos hκ'_pos
        (hxk_lt.trans_le (min_le_left _ _)) (hmem (k + K₀)) hρ_k_pos hρ_k_le_R
        (by dsimp [ε]; positivity)
        fun z hz ↦ hreg z (ball_sub_mem_dirNbhd hρ₀ hδ₀
          (hxk_lt.trans_le (min_le_right _ _)) hk.2 hρ_k_le_δ hρ_k_le_rho hz)
  choose w hw_lim hw_norm hw_adj using hstep
  have hex_frechet : ∀ k : ℕ, ∃ y ∈ K, ∃ η ∈ innerFrechetNormalCone K y,
      ‖y - g (x₀ k)‖ < t₀ k ^ 2 ∧ ‖η - w k‖ < ε k := fun k ↦ by
    rcases mem_innerLimitingNormalCone_iff_exists_seq.1 (hw_lim k) with
      ⟨yk, ηk, hyk_mem, hyk_lim, hηk_lim, hηk_fre⟩
    have h1 := (tendsto_iff_norm_sub_tendsto_zero.1 hyk_lim).eventually
      (Iio_mem_nhds (sq_pos_of_pos (ht₀_pos k)))
    have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 hηk_lim).eventually
      (Iio_mem_nhds (show (0 : ℝ) < ε k by dsimp [ε]; positivity))
    obtain ⟨j, hj1, hj2⟩ := (h1.and h2).exists
    exact ⟨yk j, hyk_mem j, ηk j, hηk_fre j, hj1, hj2⟩
  choose y hy_mem η hη_fre hy_dist hη_dist using hex_frechet
  obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto vk₀ hvk₀_lim).exists_norm_le
  have hη_unif : ∀ k : ℕ, ‖η k‖ ≤ κ' * M + 4 := fun k ↦ by
    have hvk_bd : ‖vk₀ k‖ ≤ M := hM (vk₀ k) (Set.mem_range_self k)
    have hε_le : ε k ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hw_bd := hw_norm k
    have hη_bd := hη_dist k
    calc ‖η k‖ ≤ ‖η k - w k‖ + ‖w k‖ := by
          simpa [sub_add_cancel] using norm_add_le (η k - w k) (w k)
      _ ≤ ε k + (κ' * ‖vk₀ k‖ + 3 * ε k) := add_le_add hη_bd.le hw_bd
      _ ≤ 1 + (κ' * M + 3 * 1) := by gcongr
      _ = κ' * M + 4 := by ring
  obtain ⟨lam, -, φ, hφ, hlam_lim⟩ :=
    (isCompact_closedBall (0 : F) (κ' * M + 4)).tendsto_subseq
      fun k ↦ Metric.mem_closedBall.2 (by simpa [dist_zero_right] using hη_unif k)
  have hε_lim : Tendsto ε atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hnorm_lam : ‖lam‖ ≤ κ' * ‖v‖ := by
    have hbound : ∀ j : ℕ, ‖η (φ j)‖ ≤ κ' * ‖vk₀ (φ j)‖ + 4 * ε (φ j) := fun j ↦ by
      calc ‖η (φ j)‖ ≤ ‖η (φ j) - w (φ j)‖ + ‖w (φ j)‖ := by
            simpa [sub_add_cancel] using norm_add_le (η (φ j) - w (φ j)) (w (φ j))
        _ ≤ ε (φ j) + (κ' * ‖vk₀ (φ j)‖ + 3 * ε (φ j)) :=
            add_le_add (hη_dist (φ j)).le (hw_norm (φ j))
        _ = κ' * ‖vk₀ (φ j)‖ + 4 * ε (φ j) := by ring
    exact le_of_tendsto_of_tendsto hlam_lim.norm
      (by
        simpa using ((hvk₀_lim.comp hφ.tendsto_atTop).norm.const_mul κ').add
          ((hε_lim.comp hφ.tendsto_atTop).const_mul 4))
      (Eventually.of_forall hbound)
  have hdg_lim : Tendsto (fun j ↦ fderiv ℝ g (x₀ (φ j))) atTop (𝓝 (fderiv ℝ g xBar)) :=
    (hg.continuousAt_fderiv one_ne_zero).tendsto.comp (hx₀_lim.comp hφ.tendsto_atTop)
  have hadj_η : Tendsto (fun j ↦ (fderiv ℝ g (x₀ (φ j))).adjoint (η (φ j))) atTop
      (𝓝 ((fderiv ℝ g xBar).adjoint lam)) := tendsto_adjoint_apply hdg_lim hlam_lim
  have hadj_err : Tendsto (fun j ↦ (fderiv ℝ g (x₀ (φ j))).adjoint (η (φ j)) - vk₀ (φ j))
      atTop (𝓝 (0 : E)) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun j ↦ ?_) (by
        simpa using ((hdg_lim.norm.add (tendsto_const_nhds (x := (1 : ℝ)))).const_mul 3).mul
          (hε_lim.comp hφ.tendsto_atTop))
    have hsplit : (fderiv ℝ g (x₀ (φ j))).adjoint (η (φ j)) - vk₀ (φ j) =
        (fderiv ℝ g (x₀ (φ j))).adjoint (η (φ j) - w (φ j)) +
        ((fderiv ℝ g (x₀ (φ j))).adjoint (w (φ j)) - vk₀ (φ j)) := by
      rw [map_sub]; abel
    rw [hsplit]
    calc ‖(fderiv ℝ g (x₀ (φ j))).adjoint (η (φ j) - w (φ j)) +
          ((fderiv ℝ g (x₀ (φ j))).adjoint (w (φ j)) - vk₀ (φ j))‖
        ≤ ‖(fderiv ℝ g (x₀ (φ j))).adjoint (η (φ j) - w (φ j))‖ +
          ‖(fderiv ℝ g (x₀ (φ j))).adjoint (w (φ j)) - vk₀ (φ j)‖ := norm_add_le _ _
      _ ≤ ‖fderiv ℝ g (x₀ (φ j))‖ * ‖η (φ j) - w (φ j)‖ +
          (‖fderiv ℝ g (x₀ (φ j))‖ + 1) * (2 * ε (φ j)) := by
          gcongr
          · calc ‖(fderiv ℝ g (x₀ (φ j))).adjoint (η (φ j) - w (φ j))‖
                ≤ ‖(fderiv ℝ g (x₀ (φ j))).adjoint‖ * ‖η (φ j) - w (φ j)‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ = ‖fderiv ℝ g (x₀ (φ j))‖ * ‖η (φ j) - w (φ j)‖ := by
                  rw [LinearIsometryEquiv.norm_map]
          · exact hw_adj (φ j)
      _ ≤ (‖fderiv ℝ g (x₀ (φ j))‖ + 1) * (3 * ε (φ j)) := by
          have h1 : ‖fderiv ℝ g (x₀ (φ j))‖ * ‖η (φ j) - w (φ j)‖ ≤
              ‖fderiv ℝ g (x₀ (φ j))‖ * ε (φ j) := by gcongr; exact (hη_dist (φ j)).le
          have hεp : 0 ≤ ε (φ j) := by dsimp [ε]; positivity
          linarith
      _ = 3 * (‖fderiv ℝ g (x₀ (φ j))‖ + 1) * ε (φ j) := by ring
  have hv_lim : Tendsto (fun j ↦ (fderiv ℝ g (x₀ (φ j))).adjoint (η (φ j))) atTop (𝓝 v) := by
    simpa using hadj_err.add (hvk₀_lim.comp hφ.tendsto_atTop)
  have hadj_eq : v = (fderiv ℝ g xBar).adjoint lam :=
    (tendsto_nhds_unique hadj_η hv_lim).symm
  let uk : ℕ → F := fun j ↦ (t₀ (φ j))⁻¹ • (y (φ j) - g xBar)
  have huk_lim : Tendsto uk atTop (𝓝 (fderiv ℝ g xBar d)) := by
    have hrem_y : Tendsto (fun j ↦ (t₀ (φ j))⁻¹ • (y (φ j) - g (x₀ (φ j)))) atTop (𝓝 (0 : F)) := by
      refine tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun j ↦ ?_) (ht₀_lim.comp hφ.tendsto_atTop)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (ht₀_pos (φ j)).le),
        inv_mul_le_iff₀ (ht₀_pos (φ j))]
      dsimp only [Function.comp_apply]
      rw [mul_comm, ← sq]
      exact (hy_dist (φ j)).le
    have hdiff_g : Tendsto (fun j ↦ (t₀ (φ j))⁻¹ • (g (x₀ (φ j)) - g xBar)) atTop
        (𝓝 (fderiv ℝ g xBar d)) := by
      have hdiff : Tendsto (fun j ↦ (t₀ (φ j))⁻¹ • (g (x₀ (φ j)) - g xBar) -
          fderiv ℝ g xBar (dk₀ (φ j))) atTop (𝓝 (0 : F)) := by
        rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]; intro η₀ hη₀
        let δ' : ℝ := η₀ / (‖d‖ + 1); have hδ' : 0 < δ' := div_pos hη₀ (by positivity)
        have hderiv := hg.differentiableAt one_ne_zero
        filter_upwards [(hx₀_lim.comp hφ.tendsto_atTop).eventually
            ((Asymptotics.isLittleO_iff.1 hderiv.hasFDerivAt.isLittleO) hδ'),
          (hdk₀_lim.comp hφ.tendsto_atTop).norm.eventually
            (Iio_mem_nhds (by linarith : ‖d‖ < ‖d‖ + 1))] with j hj1 hj2
        dsimp only [Function.comp_apply] at hj1 hj2
        have htj := ht₀_pos (φ j)
        have hx_sub : x₀ (φ j) - xBar = t₀ (φ j) • dk₀ (φ j) := by
          dsimp [x₀, x, t₀, dk₀]; exact add_sub_cancel_left xBar _
        have heq : (t₀ (φ j))⁻¹ • (g (x₀ (φ j)) - g xBar) - fderiv ℝ g xBar (dk₀ (φ j)) =
            (t₀ (φ j))⁻¹ • (g (x₀ (φ j)) - g xBar - fderiv ℝ g xBar (x₀ (φ j) - xBar)) := by
          rw [hx_sub, map_smul]
          conv_rhs => rw [smul_sub, smul_smul, inv_mul_cancel₀ htj.ne', one_smul]
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), heq, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 htj.le)]
        calc (t₀ (φ j))⁻¹ * ‖g (x₀ (φ j)) - g xBar - fderiv ℝ g xBar (x₀ (φ j) - xBar)‖
            ≤ (t₀ (φ j))⁻¹ * (δ' * ‖x₀ (φ j) - xBar‖) := by gcongr
          _ = δ' * ‖dk₀ (φ j)‖ := by
              rw [hx_sub, norm_smul, Real.norm_of_nonneg htj.le]; field_simp [htj.ne']
          _ < δ' * (‖d‖ + 1) := mul_lt_mul_of_pos_left hj2 hδ'
          _ = η₀ := div_mul_cancel₀ η₀ (by positivity)
      simpa using hdiff.add
        (((fderiv ℝ g xBar).continuous.tendsto d).comp (hdk₀_lim.comp hφ.tendsto_atTop))
    have hsplit_u : uk = fun j ↦ (t₀ (φ j))⁻¹ • (y (φ j) - g (x₀ (φ j))) +
        (t₀ (φ j))⁻¹ • (g (x₀ (φ j)) - g xBar) := funext fun j ↦ by
      dsimp [uk]; rw [← smul_add, sub_add_sub_cancel]
    rw [hsplit_u]; simpa using hrem_y.add hdiff_g
  have hlam_mem : lam ∈ dirLimitingNormalCone K (g xBar) (fderiv ℝ g xBar d) :=
    mem_dirLimitingNormalCone_iff.2 ⟨fun j ↦ t₀ (φ j), uk, fun j ↦ η (φ j),
      fun j ↦ ht₀_pos (φ j), ht₀_lim.comp hφ.tendsto_atTop, huk_lim, hlam_lim, fun j ↦ by
        have hpt : g xBar + t₀ (φ j) • uk j = y (φ j) := by
          dsimp [uk]; rw [smul_smul, mul_inv_cancel₀ (ht₀_pos (φ j)).ne', one_smul,
            add_sub_cancel]
        rw [hpt]; exact hη_fre (φ j)⟩
  exact ⟨lam, hlam_mem, hnorm_lam, hadj_eq⟩

/-- **Lemma 2.6** (`\label{fxsb}`, `\eqref{bbaa}`): under directional MSCQ for $g(x) \in K$ at
$\bar x$ in direction $d$ with modulus $\kappa$, every directional limiting normal
$v \in N_{g^{-1}(K)}(\bar x; d)$ is the adjoint image $Dg(\bar x)^T \lambda$ of a directional
limiting normal $\lambda \in N_K(g(\bar x); Dg(\bar x) d)$ with $\|\lambda\| \le \kappa \|v\|$. -/
theorem dirLimitingNormalCone_preimage_subset
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {g : E → F} {K : Set F} {xBar d : E} {κ : ℝ}
    (hg : ContDiffAt ℝ 1 g xBar) (hK : IsClosed K)
    (hmscq : HasDirMSCQWith g K xBar d κ) :
    dirLimitingNormalCone (g ⁻¹' K) xBar d ⊆
      {v : E | ∃ lam ∈ dirLimitingNormalCone K (g xBar) (fderiv ℝ g xBar d),
        ‖lam‖ ≤ κ * ‖v‖ ∧ v = (fderiv ℝ g xBar).adjoint lam} := by
  intro v hv
  choose lam hlam_mem hlam_norm hlam_eq using fun m : ℕ ↦
    dirLimitingNormalCone_preimage_subset_gt hg hK hmscq
      (show κ < κ + 1 / ((m : ℝ) + 1) by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity])
      hv
  have hκ_nonneg : 0 ≤ κ := (hasDirMSCQWith_iff.1 hmscq).2.1
  have hlam_bd : ∀ m : ℕ, ‖lam m‖ ≤ (κ + 1) * ‖v‖ := fun m ↦
    (hlam_norm m).trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (show (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 from
        div_le_one_of_le₀ (by linarith) (by positivity))) (norm_nonneg v))
  obtain ⟨lamBar, -, φ, hφ, hlam_lim⟩ :=
    (isCompact_closedBall (0 : F) ((κ + 1) * ‖v‖)).tendsto_subseq
      fun m ↦ Metric.mem_closedBall.2 (by simpa [dist_zero_right] using hlam_bd m)
  refine ⟨lamBar, (isClosed_dirLimitingNormalCone K (g xBar) (fderiv ℝ g xBar d)).mem_of_tendsto
      hlam_lim (Eventually.of_forall fun j ↦ hlam_mem (φ j)), ?_, ?_⟩
  · have hrhs : Tendsto (fun j ↦ (κ + 1 / ((φ j : ℝ) + 1)) * ‖v‖) atTop (𝓝 (κ * ‖v‖)) := by
      simpa using ((tendsto_const_nhds (x := κ)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)).mul_const ‖v‖
    exact le_of_tendsto_of_tendsto hlam_lim.norm hrhs (Eventually.of_forall fun j ↦ hlam_norm (φ j))
  · exact (tendsto_nhds_unique
      (((fderiv ℝ g xBar).adjoint.continuous.tendsto lamBar).comp hlam_lim)
      (tendsto_const_nhds.congr fun j ↦ hlam_eq (φ j))).symm

end NormalConeChainRule

end Papers.arxiv_2404_17696
