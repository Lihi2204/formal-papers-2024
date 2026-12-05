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
import PaperLib.Optimization.VariationalAnalysis.LimitingCoincidence
import PaperLib.Optimization.VariationalAnalysis.LimitingSumRule
import PaperLib.Optimization.VariationalAnalysis.SubregularityCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.ProperSpace
import Papers.arxiv_2404_17696.SecondOrderGeometry
import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# Directional FOSCMS and DirRCQ Imply Directional MSCQ

Formalizes the first-order constraint qualification implications cited in §2.1 and §4
(`main.tex:372-377, 873-877, 894`) of Ouyang, Ye, and Zhang (`arXiv:2404.17696`), proving from first
principles via Ekeland's variational principle and limiting calculus (`[gferkl16, Theorem 1]`):
- `HasDirFOSCMS.hasDirMSCQ`: directional FOSCMS implies directional MSCQ (`HasDirMSCQ`).
- `HasDirRCQ.hasDirMSCQ`: directional Robinson's CQ (`HasDirRCQ`) implies directional MSCQ.

All proofs use standard Lean axioms only.

## Source correspondence

Anchored to `main.tex` (`arXiv:2404.17696`, §2.1 & §4).
-/

public section

open Filter Set VariationalAnalysis
open scoped Topology NNReal ENNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2404_17696

section Helpers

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

private lemma hasFDerivAt_norm_at {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {y₀ : F} (hy₀ : y₀ ≠ 0) :
    HasFDerivAt (fun y : F ↦ ‖y‖) (innerSL ℝ (‖y₀‖⁻¹ • y₀)) y₀ := by
  have hnorm_pos : 0 < ‖y₀‖ := norm_pos_iff.2 hy₀
  have hsq : HasFDerivAt (fun y : F ↦ ‖y‖ ^ 2) ((2 : ℕ) • innerSL ℝ y₀) y₀ :=
    (hasFDerivAt_id y₀).norm_sq
  have hsqrt := (Real.hasDerivAt_sqrt (sq_pos_of_pos hnorm_pos).ne').comp_hasFDerivAt y₀ hsq
  have hsqrt' := hsqrt.congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ (Real.sqrt_sq (norm_nonneg y)).symm)
  refine hsqrt'.congr_fderiv ?_
  ext v
  simp
  ring

private lemma norm_le_of_le_real_inner_unit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : E} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ w : E, ‖w‖ = 1 → ⟪v, w⟫_ℝ ≤ r) : ‖v‖ ≤ r := by
  by_cases hv : v = 0
  · simp [hv, hr]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
    have h1 := h (‖v‖⁻¹ • v) (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hv_pos.le), inv_mul_cancel₀ hv_pos.ne'])
    rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hv_pos.ne', one_mul] at h1
    exact h1

end Helpers

/-! ### Directional FOSCMS and DirRCQ Imply Directional MSCQ -/

section FOSCMSImpliesMSCQ

/-- Directional FOSCMS implies directional MSCQ (`[gferkl16, Theorem 1]`): if $g$ is $C^1$ near
$\bar x$, $K$ is closed with $g(\bar x) \in K$, and
$Dg(\bar x)^T \lambda = 0 \land \lambda \in N_K(g(\bar x); Dg(\bar x) d) \implies \lambda = 0$,
then directional MSCQ holds at $\bar x$ in direction $d$. -/
theorem HasDirFOSCMS.hasDirMSCQ
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {g : E → F} {K : Set F} {xBar d : E}
    (hg : ContDiffAt ℝ 1 g xBar) (hK : IsClosed K) (hx : g xBar ∈ K)
    (hfos : HasDirFOSCMS g K xBar d) :
    HasDirMSCQ g K xBar d := by
  by_contra hnot
  obtain ⟨δ₁, hδ₁, hg_ball⟩ := Metric.eventually_nhds_iff.1 (hg.eventually (by decide))
  let R : ℝ := min (δ₁ / 2) 1
  have hR_pos : 0 < R := lt_min (half_pos hδ₁) zero_lt_one
  have hg_contOn : ContinuousOn g (Metric.closedBall xBar R) := fun z hz ↦
    (hg_ball ((Metric.mem_closedBall.1 hz).trans_lt
      (by linarith [min_le_left (δ₁ / 2) 1]))).continuousAt.continuousWithinAt
  have hneg : ∀ k : ℕ, ∃ u : E,
      u - xBar ∈ dirNbhd d (1 / ((k : ℝ) + 1)) (min (R / 2) (1 / ((k : ℝ) + 1))) ∧
      ((k : ℝ) + 1) ^ 2 * Metric.infDist (g u) K < Metric.infDist u (g ⁻¹' K) := fun k ↦ by
    have hk_pos : 0 < ((k : ℝ) + 1) ^ 2 := by positivity
    have hρ_pos : 0 < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
    have hδ_pos : 0 < min (R / 2) (1 / ((k : ℝ) + 1)) := lt_min (half_pos hR_pos) hρ_pos
    by_contra hc; push Not at hc
    exact hnot (hasDirMSCQ_iff.2 ⟨((k : ℝ) + 1) ^ 2,
      hasDirMSCQWith_of_exists_dist_bound hx hk_pos _ hρ_pos _ hδ_pos hc⟩)
  choose u hu_nb hu_gt using hneg
  let τ : ℕ → ℝ := fun k ↦ Metric.infDist (u k) (g ⁻¹' K)
  have hτ_pos : ∀ k, 0 < τ k := fun k ↦
    lt_of_le_of_lt (mul_nonneg (by positivity) Metric.infDist_nonneg) (hu_gt k)
  have hu_le : ∀ k, ‖u k - xBar‖ ≤ min (R / 2) (1 / ((k : ℝ) + 1)) :=
    fun k ↦ (mem_dirNbhd_iff.1 (hu_nb k)).1
  have hτ_le_u : ∀ k, τ k ≤ ‖u k - xBar‖ := fun k ↦ by
    dsimp [τ]; rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hx
  have hu_lim : Tendsto u atTop (𝓝 xBar) :=
    tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (hu_le k).trans (min_le_right _ _)) tendsto_one_div_add_atTop_nhds_zero_nat
  have hu_ne : ∀ k, u k ≠ xBar := fun k h0 ↦ by
    have hle := hτ_le_u k; rw [h0, sub_self, norm_zero] at hle; linarith [hτ_pos k]
  choose y hyK hy_dist using fun k ↦ hK.exists_infDist_eq_dist ⟨g xBar, hx⟩ (g (u k))
  let ε : ℕ → ℝ := fun k ↦ ‖g (u k) - y k‖
  have hε_eq : ∀ k, ε k = Metric.infDist (g (u k)) K := fun k ↦ by
    dsimp [ε]; rw [← dist_eq_norm, hy_dist k]
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by
    rw [norm_pos_iff, sub_ne_zero]; intro heq
    have hgu : u k ∈ g ⁻¹' K := by change g (u k) ∈ K; rw [heq]; exact hyK k
    have h0 : τ k = 0 := Metric.infDist_zero_of_mem hgu
    linarith [hτ_pos k]
  have hε_lt : ∀ k, ε k < τ k / ((k : ℝ) + 1) ^ 2 := fun k ↦ by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < ((k : ℝ) + 1) ^ 2), mul_comm, hε_eq k]
    exact hu_gt k
  let P := WithLp 2 (E × F)
  let C_loc : Set P := WithLp.ofLp ⁻¹' (Metric.closedBall xBar R ×ˢ K)
  have hC_loc : IsClosed C_loc :=
    (Metric.isClosed_closedBall.prod hK).preimage
      (WithLp.prodContinuousLinearEquiv 2 ℝ E F).continuous
  let φ : P → ℝ := fun p ↦ ‖g p.fst - p.snd‖
  have hφ_cont : ContinuousOn φ C_loc := by
    have hfst : ContinuousOn (fun p : P ↦ p.fst) C_loc :=
      (Continuous.fst (WithLp.prodContinuousLinearEquiv 2 ℝ E F).continuous).continuousOn
    have hsnd : ContinuousOn (fun p : P ↦ p.snd) C_loc :=
      (Continuous.snd (WithLp.prodContinuousLinearEquiv 2 ℝ E F).continuous).continuousOn
    exact ((hg_contOn.comp hfst (fun _ hp ↦ hp.1)).sub hsnd).norm
  have hφ_bdd : BddBelow (φ '' C_loc) := ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩
  let lam : ℕ → ℝ := fun k ↦ τ k / ((k : ℝ) + 1)
  have hlam_pos : ∀ k, 0 < lam k := fun k ↦ div_pos (hτ_pos k) (by positivity)
  have hek : ∀ k : ℕ, ∃ p ∈ C_loc,
      φ p + (ε k / lam k) * dist p (WithLp.toLp 2 (u k, y k)) ≤ φ (WithLp.toLp 2 (u k, y k)) ∧
      dist p (WithLp.toLp 2 (u k, y k)) ≤ lam k ∧
      ∀ z ∈ C_loc, z ≠ p → φ p < φ z + (ε k / lam k) * dist z p := fun k ↦ by
    have hq_mem : WithLp.toLp 2 (u k, y k) ∈ C_loc := ⟨Metric.mem_closedBall.2 (by
      rw [dist_eq_norm]; exact (hu_le k).trans ((min_le_left _ _).trans (by linarith))), hyK k⟩
    have hmin_le : φ (WithLp.toLp 2 (u k, y k)) ≤ sInf (φ '' C_loc) + ε k := by
      have hs : 0 ≤ sInf (φ '' C_loc) := le_csInf (Set.Nonempty.image φ ⟨_, hq_mem⟩)
        (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)
      change ‖g (u k) - y k‖ ≤ _
      linarith [show ‖g (u k) - y k‖ = ε k from rfl]
    exact TauCeti.ekeland_on_isClosed hC_loc hφ_cont.lowerSemicontinuousOn hφ_bdd
      (hε_pos k) (hlam_pos k) hq_mem hmin_le
  choose p hpC hp_le hp_dist hp_strict using hek
  let x : ℕ → E := fun k ↦ (p k).fst
  let z : ℕ → F := fun k ↦ (p k).snd
  let r : ℕ → ℝ := fun k ↦ ε k / lam k
  have hr_pos : ∀ k, 0 < r k := fun k ↦ div_pos (hε_pos k) (hlam_pos k)
  have hr_lt : ∀ k, r k < 1 / ((k : ℝ) + 1) := fun k ↦ by
    dsimp [r, lam]
    calc ε k / (τ k / ((k : ℝ) + 1))
        < (τ k / ((k : ℝ) + 1) ^ 2) / (τ k / ((k : ℝ) + 1)) :=
          div_lt_div_of_pos_right (hε_lt k) (hlam_pos k)
      _ = 1 / ((k : ℝ) + 1) := by field_simp [(hτ_pos k).ne', show (k : ℝ) + 1 ≠ 0 by positivity]
  have hgx_z_le : ∀ k, ‖g (x k) - z k‖ ≤ ε k := fun k ↦ by
    have h1 := hp_le k
    have h2 : 0 ≤ (ε k / lam k) * dist (p k) (WithLp.toLp 2 (u k, y k)) :=
      mul_nonneg (div_nonneg (hε_pos k).le (hlam_pos k).le) dist_nonneg
    change ‖g (x k) - z k‖ + (ε k / lam k) * dist (p k) (WithLp.toLp 2 (u k, y k)) ≤ ε k at h1
    linarith
  have hxz_dist : ∀ k, ‖x k - u k‖ ≤ lam k ∧ ‖z k - y k‖ ≤ lam k := fun k ↦ by
    have h1 := hp_dist k
    rw [dist_eq_norm] at h1
    have hdiff : p k - WithLp.toLp 2 (u k, y k) = WithLp.toLp 2 (x k - u k, z k - y k) :=
      (WithLp.ofLp_injective (p := 2)) rfl
    exact ⟨((norm_fst_le_prodLp _).trans_eq (by rw [hdiff])).trans h1,
      ((norm_snd_le_prodLp _).trans_eq (by rw [hdiff])).trans h1⟩
  have hx_not_mem : ∀ k ≥ 1, x k ∉ g ⁻¹' K := fun k hk hmem ↦ by
    have h1 : τ k ≤ ‖x k - u k‖ := by
      rw [norm_sub_rev]; dsimp [τ]; rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hmem
    have h2 : ‖x k - u k‖ ≤ τ k / ((k : ℝ) + 1) := (hxz_dist k).1
    have hdiv : τ k / ((k : ℝ) + 1) < τ k :=
      div_lt_self (hτ_pos k) (by exact_mod_cast (by omega : 1 < k + 1))
    linarith
  have hgx_ne_z : ∀ k ≥ 1, g (x k) - z k ≠ 0 := fun k hk h0 ↦
    hx_not_mem k hk (by change g (x k) ∈ K; rw [sub_eq_zero.1 h0]; exact (hpC k).2)
  have hx_ball : ∀ k ≥ 1, ‖x k - xBar‖ < R := fun k hk ↦ by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ k + 1)
    have hxu : ‖x k - u k‖ ≤ (R / 2) / 2 :=
      (hxz_dist k).1.trans (div_le_div₀ (by positivity : (0 : ℝ) ≤ R / 2) ((hτ_le_u k).trans
        ((hu_le k).trans (min_le_left _ _))) (by positivity) hk2)
    have huR : ‖u k - xBar‖ ≤ R / 2 := (hu_le k).trans (min_le_left _ _)
    exact (norm_sub_le_norm_sub_add_norm_sub (x k) (u k) xBar).trans_lt (by linarith)
  have hx_c1 : ∀ k ≥ 1, ContDiffAt ℝ 1 g (x k) := fun k hk ↦
    hg_ball (by
      rw [dist_eq_norm]
      exact (hx_ball k hk).trans ((min_le_left (δ₁ / 2) 1).trans_lt (half_lt_self hδ₁)))
  let ξ : ℕ → F := fun k ↦ ‖g (x k) - z k‖⁻¹ • (g (x k) - z k)
  have hξ_norm : ∀ k ≥ 1, ‖ξ k‖ = 1 := fun k hk ↦ by
    dsimp [ξ]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hgx_ne_z k hk))]
  have hadj_bd : ∀ k ≥ 1, ‖(fderiv ℝ g (x k)).adjoint (ξ k)‖ ≤ r k := fun k hk ↦ by
    let G : E → ℝ := fun w ↦ ‖g w - z k‖
    let v₀ : E := (fderiv ℝ g (x k)).adjoint (ξ k)
    have hG_fd : HasFDerivAt G (innerSL ℝ v₀) (x k) := by
      have h1 := hasFDerivAt_norm_at (hgx_ne_z k hk)
      have h2 := ((hx_c1 k hk).differentiableAt one_ne_zero).hasFDerivAt.sub_const (z k)
      refine (h1.comp (x k) h2).congr_fderiv ?_
      ext w; simp [v₀, ξ, ContinuousLinearMap.adjoint_inner_left]
    refine norm_le_of_le_real_inner_unit (hr_pos k).le fun w hw ↦ ?_
    have hv_lim : Tendsto (fun s : ℝ ↦ (G (x k) - G (x k - s • w)) / s) (𝓝[>] 0)
        (𝓝 ⟪v₀, w⟫_ℝ) := by
      have h0 : Tendsto (fun s : ℝ ↦ (G (x k + s • (-w)) - G (x k) - s * (-⟪v₀, w⟫_ℝ)) / s)
          (𝓝[>] 0) (𝓝 0) := by
        have htend : Tendsto (fun s : ℝ ↦ x k + s • (-w)) (𝓝[>] 0) (𝓝 (x k)) := by
          simpa using (tendsto_const_nhds (x := x k)).add
            ((continuousWithinAt_id (x := (0 : ℝ))).tendsto.smul_const (-w))
        have ho := hG_fd.isLittleO.comp_tendsto htend
        have hnorm : (fun s : ℝ ↦ s • (-w)) =O[𝓝[>] 0] fun s : ℝ ↦ s :=
          Asymptotics.isBigO_iff.2 ⟨‖w‖, Eventually.of_forall fun s ↦ by
            rw [norm_smul, norm_neg, Real.norm_eq_abs, mul_comm]⟩
        refine ((ho.trans_isBigO
          (by simpa [Function.comp_def] using hnorm)).tendsto_div_nhds_zero).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s _
        simp only [Function.comp_apply, add_sub_cancel_left, innerSL_apply_apply]
        rw [inner_smul_right, inner_neg_right, mul_neg]
      rw [show ⟪v₀, w⟫_ℝ = -(0 : ℝ) + ⟪v₀, w⟫_ℝ by ring]
      refine (h0.neg.add_const ⟪v₀, w⟫_ℝ).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      rw [show x k + s • (-w) = x k - s • w by rw [smul_neg, sub_eq_add_neg]]
      field_simp [hs.ne']; ring
    have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, (G (x k) - G (x k - s • w)) / s ≤ r k := by
      have hrad : 0 < R - ‖x k - xBar‖ := sub_pos.2 (hx_ball k hk)
      filter_upwards [inter_mem self_mem_nhdsWithin
        (Ioo_mem_nhdsGT hrad)] with s ⟨hs, _, hsR⟩
      have hx'_mem : x k - s • w ∈ Metric.closedBall xBar R := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        calc ‖x k - s • w - xBar‖ = ‖(x k - xBar) - s • w‖ := by congr 1; abel
          _ ≤ ‖x k - xBar‖ + ‖s • w‖ := norm_sub_le _ _
          _ = ‖x k - xBar‖ + s := by rw [norm_smul, Real.norm_of_nonneg hs.le, hw, mul_one]
          _ ≤ R := by linarith [hsR]
      have hne : WithLp.toLp 2 (x k - s • w, z k) ≠ p k := fun h ↦ by
        have h1 : x k - s • w = x k := congrArg (fun q : P ↦ q.fst) h
        have hs0 : s • w = 0 := sub_eq_self.1 h1
        rcases smul_eq_zero.1 hs0 with hs0 | hw0
        · linarith
        · rw [hw0, norm_zero] at hw; norm_num at hw
      have hst := hp_strict k (WithLp.toLp 2 (x k - s • w, z k)) ⟨hx'_mem, (hpC k).2⟩ hne
      have hdist_eq : dist (WithLp.toLp 2 (x k - s • w, z k)) (p k) = s := by
        rw [dist_eq_norm]
        have hdiff : WithLp.toLp 2 (x k - s • w, z k) - p k = WithLp.toLp 2 (-s • w, (0 : F)) :=
          (WithLp.ofLp_injective (p := 2)) (by ext <;> simp [x, z, sub_eq_add_neg, neg_smul])
        rw [hdiff, show ‖WithLp.toLp 2 (-s • w, (0 : F))‖ =
            Real.sqrt (‖-s • w‖ ^ 2 + ‖(0 : F)‖ ^ 2) by
          rw [← Real.sqrt_sq (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]; rfl]
        rw [norm_zero, zero_pow two_ne_zero, add_zero, norm_smul, norm_neg,
          Real.norm_of_nonneg hs.le, hw, mul_one, Real.sqrt_sq hs.le]
      change φ (p k) < G (x k - s • w) + r k * dist _ _ at hst
      rw [hdist_eq] at hst
      change G (x k) < G (x k - s • w) + r k * s at hst
      rw [div_le_iff₀ hs]; linarith
    exact le_of_tendsto hv_lim hev
  have hzk_normal : ∀ k ≥ 1, ∃ w ∈ innerLimitingNormalCone K (z k), ‖w - ξ k‖ ≤ r k := fun k hk ↦ by
    have hzK : z k ∈ K := (hpC k).2
    let g₁ : F → ℝ := fun y' ↦ ‖g (x k) - y'‖
    let g₂ : F → ℝ := fun y' ↦ r k * ‖y' - z k‖
    have hg₁_c1 : ContDiffAt ℝ 1 g₁ (z k) :=
      ((contDiffAt_const.sub contDiffAt_id).norm ℝ (hgx_ne_z k hk))
    have hg₁_fd : HasFDerivAt g₁ (innerSL ℝ (-ξ k)) (z k) := by
      have h1 := hasFDerivAt_norm_at (hgx_ne_z k hk)
      have h2 := (hasFDerivAt_const (g (x k)) (z k)).sub
        ((ContinuousLinearMap.id ℝ F).hasFDerivAt (x := z k))
      refine (h1.comp (z k) h2).congr_fderiv ?_
      ext y'; simp [ξ]
    have hg₂_lip : IsLocallyLipschitzAt g₂ (z k) :=
      ⟨r k, (hr_pos k).le, Set.univ, univ_mem, fun y₁ _ y₂ _ ↦ by
        rw [show g₂ y₁ - g₂ y₂ = r k * (‖y₁ - z k‖ - ‖y₂ - z k‖) by
          dsimp [g₂]; ring, abs_mul, abs_of_pos (hr_pos k)]
        refine mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans ?_) (hr_pos k).le
        rw [show (y₁ - z k) - (y₂ - z k) = y₁ - y₂ by abel]⟩
    have hK_lsc : IsLocallyLowerSemicontinuousAt (charIndicator K) (z k) :=
      isLocallyLowerSemicontinuousAt_charIndicator hzK
        ⟨1, zero_lt_one, hK.inter Metric.isClosed_closedBall⟩
    have hloc_min : IsLocalMin (fun y' : F ↦
        (charIndicator K y' + (g₂ y' : EReal)) + (g₁ y' : EReal)) (z k) := by
      rw [IsLocalMin, IsMinFilter]
      refine Eventually.of_forall fun y' ↦ ?_
      rw [charIndicator_of_mem hzK, zero_add]
      by_cases hy' : y' ∈ K
      · rw [charIndicator_of_mem hy', zero_add, ← EReal.coe_add, ← EReal.coe_add,
          EReal.coe_le_coe_iff]
        dsimp [g₁, g₂]; rw [sub_self, norm_zero, mul_zero, zero_add]
        by_cases hEq : y' = z k
        · subst hEq; simp
        · have hne : WithLp.toLp 2 (x k, y') ≠ p k := fun h ↦
            hEq (congrArg (fun q : P ↦ q.snd) h)
          have hst := hp_strict k (WithLp.toLp 2 (x k, y')) ⟨(hpC k).1, hy'⟩ hne
          have hdist_eq : dist (WithLp.toLp 2 (x k, y')) (p k) = ‖y' - z k‖ := by
            rw [dist_eq_norm]
            have hdiff : WithLp.toLp 2 (x k, y') - p k = WithLp.toLp 2 ((0 : E), y' - z k) :=
              (WithLp.ofLp_injective (p := 2)) (Prod.ext (sub_self _) rfl)
            rw [hdiff, show ‖WithLp.toLp 2 ((0 : E), y' - z k)‖ =
                Real.sqrt (‖(0 : E)‖ ^ 2 + ‖y' - z k‖ ^ 2) by
              rw [← Real.sqrt_sq (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]; rfl]
            rw [norm_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (norm_nonneg _)]
          change φ (p k) < g₁ y' + r k * dist _ _ at hst
          rw [hdist_eq] at hst
          change g₁ (z k) < g₁ y' + r k * ‖y' - z k‖ at hst
          linarith
      · rw [charIndicator_of_notMem hy', EReal.top_add_coe, EReal.top_add_coe]; exact le_top
    have h0_mem : (0 : F →L[ℝ] ℝ) ∈ limitingSubdiff
        (fun y' ↦ (charIndicator K y' + (g₂ y' : EReal)) + (g₁ y' : EReal)) (z k) :=
      zero_mem_limitingSubdiff_of_isLocalMin
        (by rw [charIndicator_of_mem hzK]; simp)
        (by rw [charIndicator_of_mem hzK]; simp) hloc_min
    rw [mem_limitingSubdiff_add_coe_iff_of_contDiffAt hg₁_c1, hg₁_fd.fderiv] at h0_mem
    have hξ_sub : ξ k ∈ innerLimitingSubdiff (fun y' ↦ charIndicator K y' + (g₂ y' : EReal))
        (z k) := by
      rw [mem_innerLimitingSubdiff_iff, show innerSL ℝ (ξ k) = 0 - innerSL ℝ (-ξ k) by ext; simp]
      exact h0_mem
    obtain ⟨w, hw_ind, ζ, hζ_g2, hw_eq⟩ :=
      innerLimitingSubdiff_add_coe_subset_of_isLocallyLowerSemicontinuousAt hK_lsc hg₂_lip hξ_sub
    have hw_norm : w ∈ innerLimitingNormalCone K (z k) := by
      rwa [mem_innerLimitingNormalCone_iff,
        ← mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone hzK]
    have hζ_norm : ‖ζ‖ ≤ r k := by
      have hsm := innerLimitingSubdiff_smul_of_nonneg (hr_pos k).le
        (f := fun y' ↦ ‖y' - z k‖) (xBar := z k) (⟨1, zero_le_one, Set.univ, univ_mem,
          fun y₁ _ y₂ _ ↦ by
            rw [one_mul]
            exact (abs_norm_sub_norm_le _ _).trans_eq
              (by rw [show (y₁ - z k) - (y₂ - z k) = y₁ - y₂ by abel])⟩)
      have hball : ζ ∈ r k • Metric.closedBall (0 : F) 1 := by
        have h1 : ζ ∈ innerLimitingSubdiff (fun y' ↦ ((r k * ‖y' - z k‖ : ℝ) : EReal))
            (z k) := hζ_g2
        rwa [hsm, innerLimitingSubdiff_norm_sub_self_eq_closedBall] at h1
      rcases Set.mem_smul_set.1 hball with ⟨u₀, hu₀, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg (hr_pos k).le]
      exact mul_le_of_le_one_right (hr_pos k).le (by simpa using hu₀)
    refine ⟨w, hw_norm, ?_⟩
    have : w - ξ k = -ζ := by rw [← show w + ζ = ξ k from hw_eq]; abel
    rwa [this, norm_neg]
  choose w hw_norm hw_diff using fun k : ℕ ↦ hzk_normal (k + 1) (by omega)
  let t : ℕ → ℝ := fun k ↦ ‖u (k + 1) - xBar‖ / max ‖d‖ 1
  have ht_pos : ∀ k, 0 < t k := fun k ↦ div_pos (norm_pos_iff.2 (sub_ne_zero.2 (hu_ne (k + 1))))
    (by positivity)
  have ht_lim : Tendsto t atTop (𝓝 (0 : ℝ)) := by
    simpa [zero_div] using ((tendsto_iff_norm_sub_tendsto_zero.1
      (hu_lim.comp (tendsto_add_atTop_nat 1))).div_const (max ‖d‖ 1))
  have hx_lim' : Tendsto (fun k ↦ x (k + 1)) atTop (𝓝 xBar) := by
    have hx_sub : Tendsto (fun k ↦ x (k + 1) - u (k + 1)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ (hxz_dist (k + 1)).1) <|
          squeeze_zero (fun k ↦ (hlam_pos (k + 1)).le) (fun k ↦ by
            dsimp [lam]
            calc τ (k + 1) / (((k + 1 : ℕ) : ℝ) + 1)
                ≤ ‖u (k + 1) - xBar‖ / (((k + 1 : ℕ) : ℝ) + 1) :=
                  div_le_div_of_nonneg_right (hτ_le_u (k + 1)) (by positivity)
              _ ≤ ‖u (k + 1) - xBar‖ :=
                  div_le_self (norm_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]))
            (tendsto_iff_norm_sub_tendsto_zero.1 (hu_lim.comp (tendsto_add_atTop_nat 1)))
    simpa using hx_sub.add (hu_lim.comp (tendsto_add_atTop_nat 1))
  have hdiv2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1 + 1)) atTop (𝓝 0) := by
    refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ ?_
    dsimp only [Function.comp_apply]; push_cast; rfl
  have hex_frechet : ∀ k : ℕ, ∃ z' ∈ K, ∃ η ∈ innerFrechetNormalCone K z',
      ‖z' - z (k + 1)‖ < t k / ((k : ℝ) + 2) ∧ ‖η - w k‖ < 1 / ((k : ℝ) + 2) := fun k ↦ by
    rcases mem_innerLimitingNormalCone_iff_exists_seq.1 (hw_norm k) with
      ⟨zk, ηk, hzk_mem, hzk_lim, hηk_lim, hηk_fre⟩
    have h1 := (tendsto_iff_norm_sub_tendsto_zero.1 hzk_lim).eventually
      (Iio_mem_nhds (show (0 : ℝ) < t k / ((k : ℝ) + 2) by
        exact div_pos (ht_pos k) (by positivity)))
    have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 hηk_lim).eventually
      (Iio_mem_nhds (show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity))
    obtain ⟨j, hj1, hj2⟩ := (h1.and h2).exists
    exact ⟨zk j, hzk_mem j, ηk j, hηk_fre j, hj1, hj2⟩
  choose z' hz'_mem η hη_fre hz'_dist hη_dist using hex_frechet
  have hη_unif : ∀ k : ℕ, ‖η k‖ ≤ 3 := fun k ↦ by
    have h1 : ‖w k - ξ (k + 1)‖ ≤ r (k + 1) := hw_diff k
    have h2 : r (k + 1) < 1 := (hr_lt (k + 1)).trans (by
      rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < (k + 1) + 1))
    have h3 : ‖ξ (k + 1)‖ = 1 := hξ_norm (k + 1) (by omega)
    have h4 : 1 / ((k : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    calc ‖η k‖ ≤ ‖η k - w k‖ + (‖w k - ξ (k + 1)‖ + ‖ξ (k + 1)‖) := by
          calc ‖η k‖ ≤ ‖η k - w k‖ + ‖w k‖ := by
                simpa [sub_add_cancel] using norm_add_le (η k - w k) (w k)
            _ ≤ ‖η k - w k‖ + (‖w k - ξ (k + 1)‖ + ‖ξ (k + 1)‖) := by
                gcongr; simpa [sub_add_cancel] using norm_add_le (w k - ξ (k + 1)) (ξ (k + 1))
      _ ≤ 1 + (1 + 1) := by linarith [hη_dist k]
      _ = 3 := by norm_num
  obtain ⟨lamBar, -, φ, hφ, hlam_lim⟩ :=
    (isCompact_closedBall (0 : F) 3).tendsto_subseq
      fun k ↦ Metric.mem_closedBall.2 (by simpa [dist_zero_right] using hη_unif k)
  have hη_norm1 : ‖lamBar‖ = 1 := by
    have hlim : Tendsto (fun j ↦ ‖η (φ j)‖) atTop (𝓝 ‖lamBar‖) := hlam_lim.norm
    have h1 : Tendsto (fun j ↦ ‖η (φ j) - ξ (φ j + 1)‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
        (by simpa [one_div] using (hdiv2.comp hφ.tendsto_atTop).const_mul 2)
      calc ‖η (φ j) - ξ (φ j + 1)‖ ≤ ‖η (φ j) - w (φ j)‖ + ‖w (φ j) - ξ (φ j + 1)‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (η (φ j) - w (φ j)) (w (φ j) - ξ (φ j + 1))
        _ ≤ 1 / ((φ j : ℝ) + 2) + r (φ j + 1) := add_le_add (hη_dist (φ j)).le (hw_diff (φ j))
        _ ≤ 1 / ((φ j : ℝ) + 2) + 1 / ((φ j : ℝ) + 2) := by
            gcongr; convert (hr_lt (φ j + 1)).le using 2; push_cast; ring
        _ = 2 * ((φ j : ℝ) + 1 + 1)⁻¹ := by rw [one_div]; ring
    have h2 : Tendsto (fun j ↦ ‖η (φ j)‖) atTop (𝓝 1) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun j ↦ ?_) h1
      simpa [Real.norm_eq_abs, hξ_norm (φ j + 1) (by omega)] using
        abs_norm_sub_norm_le (η (φ j)) (ξ (φ j + 1))
    exact tendsto_nhds_unique hlim h2
  have hadj_zero : (fderiv ℝ g xBar).adjoint lamBar = 0 := by
    have hdg_lim : Tendsto (fun j ↦ fderiv ℝ g (x (φ j + 1))) atTop (𝓝 (fderiv ℝ g xBar)) :=
      (hg.continuousAt_fderiv one_ne_zero).tendsto.comp (hx_lim'.comp hφ.tendsto_atTop)
    have h1 : Tendsto (fun j ↦ (fderiv ℝ g (x (φ j + 1))).adjoint (η (φ j))) atTop
        (𝓝 ((fderiv ℝ g xBar).adjoint lamBar)) := tendsto_adjoint_apply hdg_lim hlam_lim
    have h2 : Tendsto (fun j ↦ (fderiv ℝ g (x (φ j + 1))).adjoint (η (φ j))) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun j ↦ ?_) (by
          simpa [one_div] using (hdg_lim.norm.add (tendsto_const_nhds (x := (1 : ℝ)))).mul
            ((hdiv2.comp hφ.tendsto_atTop).const_mul 2))
      rw [show (fderiv ℝ g (x (φ j + 1))).adjoint (η (φ j)) =
          (fderiv ℝ g (x (φ j + 1))).adjoint (η (φ j) - ξ (φ j + 1)) +
          (fderiv ℝ g (x (φ j + 1))).adjoint (ξ (φ j + 1)) by rw [map_sub]; abel]
      calc ‖(fderiv ℝ g (x (φ j + 1))).adjoint (η (φ j) - ξ (φ j + 1)) +
            (fderiv ℝ g (x (φ j + 1))).adjoint (ξ (φ j + 1))‖
          ≤ ‖fderiv ℝ g (x (φ j + 1))‖ * ‖η (φ j) - ξ (φ j + 1)‖ + r (φ j + 1) := by
            refine (norm_add_le _ _).trans (add_le_add ?_ (hadj_bd (φ j + 1) (by omega)))
            calc ‖(fderiv ℝ g (x (φ j + 1))).adjoint (η (φ j) - ξ (φ j + 1))‖
                ≤ ‖(fderiv ℝ g (x (φ j + 1))).adjoint‖ * ‖η (φ j) - ξ (φ j + 1)‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ = ‖fderiv ℝ g (x (φ j + 1))‖ * ‖η (φ j) - ξ (φ j + 1)‖ := by
                  rw [LinearIsometryEquiv.norm_map]
        _ ≤ (‖fderiv ℝ g (x (φ j + 1))‖ + 1) * (2 * (1 / ((φ j : ℝ) + 1 + 1))) := by
            have h3 : ‖η (φ j) - ξ (φ j + 1)‖ ≤ 2 * (1 / ((φ j : ℝ) + 1 + 1)) := by
              calc ‖η (φ j) - ξ (φ j + 1)‖
                  ≤ ‖η (φ j) - w (φ j)‖ + ‖w (φ j) - ξ (φ j + 1)‖ :=
                    norm_sub_le_norm_sub_add_norm_sub _ _ _
                _ ≤ 1 / ((φ j : ℝ) + 2) + r (φ j + 1) :=
                    add_le_add (hη_dist (φ j)).le (hw_diff (φ j))
                _ ≤ 1 / ((φ j : ℝ) + 2) + 1 / ((φ j : ℝ) + 2) := by
                    gcongr; convert (hr_lt (φ j + 1)).le using 2; push_cast; ring
                _ = 2 * (1 / ((φ j : ℝ) + 1 + 1)) := by ring
            have h4 : r (φ j + 1) ≤ 2 * (1 / ((φ j : ℝ) + 1 + 1)) := by
              calc r (φ j + 1) ≤ 1 / ((φ j : ℝ) + 1 + 1) := by
                    convert (hr_lt (φ j + 1)).le using 2; push_cast; ring
                _ ≤ 2 * (1 / ((φ j : ℝ) + 1 + 1)) := by
                    linarith [show (0 : ℝ) < 1 / ((φ j : ℝ) + 1 + 1) by positivity]
            nlinarith [norm_nonneg (fderiv ℝ g (x (φ j + 1)))]
        _ = (‖fderiv ℝ g (x (φ j + 1))‖ + 1) * (2 * ((φ j : ℝ) + 1 + 1)⁻¹) := by rw [one_div]
    exact tendsto_nhds_unique h1 h2
  have hgx_z_lt : ∀ k, ‖g (x (k + 1)) - z (k + 1)‖ < ‖u (k + 1) - xBar‖ / ((k : ℝ) + 2) ^ 2 :=
    fun k ↦ (hgx_z_le (k + 1)).trans_lt <| (hε_lt (k + 1)).trans_le <| by
      rw [show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring]
      exact div_le_div_of_nonneg_right (hτ_le_u (k + 1)) (by positivity)
  have hlam_mem : lamBar ∈ dirLimitingNormalCone K (g xBar) (fderiv ℝ g xBar d) := by
    by_cases hd0 : d = 0
    · subst hd0
      rw [map_zero, dirLimitingNormalCone_zero]
      have hz'_lim : Tendsto (fun j ↦ z' (φ j)) atTop (𝓝 (g xBar)) := by
        have h1 : Tendsto (fun j ↦ z' (φ j) - z (φ j + 1)) atTop (𝓝 0) :=
          tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun j ↦ (hz'_dist (φ j)).le) (by
              have hlim := (ht_lim.comp hφ.tendsto_atTop).mul (hdiv2.comp hφ.tendsto_atTop)
              rw [zero_mul] at hlim
              refine hlim.congr fun j ↦ ?_
              dsimp only [Function.comp_apply]
              rw [mul_one_div, add_assoc, one_add_one_eq_two])
        have h2 : Tendsto (fun j ↦ z (φ j + 1) - g (x (φ j + 1))) atTop (𝓝 0) :=
          tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun j ↦ by
              rw [norm_sub_rev]
              exact (hgx_z_lt (φ j)).le.trans <| div_le_self (norm_nonneg _) (by
                have : (1 : ℝ) ≤ (φ j : ℝ) + 2 := by linarith
                nlinarith))
            (tendsto_iff_norm_sub_tendsto_zero.1
              ((hu_lim.comp (tendsto_add_atTop_nat 1)).comp hφ.tendsto_atTop))
        have h3 : Tendsto (fun j ↦ g (x (φ j + 1))) atTop (𝓝 (g xBar)) :=
          hg.continuousAt.tendsto.comp (hx_lim'.comp hφ.tendsto_atTop)
        simpa using (h1.add h2).add h3
      exact mem_innerLimitingNormalCone_iff_exists_seq.2
        ⟨fun j ↦ z' (φ j), fun j ↦ η (φ j), fun j ↦ hz'_mem (φ j), hz'_lim,
          hlam_lim, fun j ↦ hη_fre (φ j)⟩
    · have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 hd0
      let s : ℕ → ℝ := fun k ↦ ‖u (k + 1) - xBar‖ / ‖d‖
      have hs_pos : ∀ k, 0 < s k := fun k ↦
        div_pos (norm_pos_iff.2 (sub_ne_zero.2 (hu_ne (k + 1)))) hd_pos
      have hs_lim : Tendsto s atTop (𝓝 (0 : ℝ)) := by
        simpa [zero_div] using ((tendsto_iff_norm_sub_tendsto_zero.1
          (hu_lim.comp (tendsto_add_atTop_nat 1))).div_const ‖d‖)
      have hts_le : ∀ k, t k ≤ s k := fun k ↦
        div_le_div_of_nonneg_left (norm_nonneg _) hd_pos (le_max_left _ _)
      let dk' : ℕ → E := fun k ↦ (s k)⁻¹ • (x (k + 1) - xBar)
      have hdk'_lim : Tendsto dk' atTop (𝓝 d) := by
        have h1 : Tendsto (fun k ↦ (s k)⁻¹ • (x (k + 1) - u (k + 1))) atTop (𝓝 (0 : E)) := by
          refine tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun k ↦ ?_) (by simpa [mul_comm] using hdiv2.const_mul ‖d‖)
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hs_pos k).le)]
          calc (s k)⁻¹ * ‖x (k + 1) - u (k + 1)‖
              ≤ (s k)⁻¹ * lam (k + 1) := by gcongr; exact (hxz_dist (k + 1)).1
            _ ≤ (s k)⁻¹ * (‖u (k + 1) - xBar‖ / ((k : ℝ) + 2)) := by
                gcongr
                dsimp [lam]
                rw [show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring]
                exact div_le_div_of_nonneg_right (hτ_le_u (k + 1)) (by positivity)
            _ = ‖d‖ * ((k : ℝ) + 1 + 1)⁻¹ := by
                have hu0 : ‖u (k + 1) - xBar‖ ≠ 0 :=
                  (norm_pos_iff.2 (sub_ne_zero.2 (hu_ne (k + 1)))).ne'
                dsimp [s]; rw [← one_div]; field_simp [hu0, hd_pos.ne']; ring
        have h2 : Tendsto (fun k ↦ (s k)⁻¹ • (u (k + 1) - xBar)) atTop (𝓝 d) := by
          refine tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun k ↦ ?_) (by simpa [mul_comm] using hdiv2.const_mul ‖d‖)
          have hunit := (mem_dirNbhd_iff_unit hd0 (sub_ne_zero.2 (hu_ne (k + 1)))).1
            (hu_nb (k + 1))
          have hrew : (s k)⁻¹ • (u (k + 1) - xBar) - d =
              ‖d‖ • (‖u (k + 1) - xBar‖⁻¹ • (u (k + 1) - xBar) - ‖d‖⁻¹ • d) := by
            have hd_id : ‖d‖ • ‖d‖⁻¹ • d = d := by
              rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
            have h1' : (s k)⁻¹ • (u (k + 1) - xBar) =
                ‖d‖ • (‖u (k + 1) - xBar‖⁻¹ • (u (k + 1) - xBar)) := by
              dsimp [s]; rw [inv_div, div_eq_mul_inv, mul_smul]
            rw [h1', smul_sub ‖d‖, hd_id]
          rw [hrew, norm_smul, Real.norm_of_nonneg hd_pos.le]
          calc ‖d‖ * ‖‖u (k + 1) - xBar‖⁻¹ • (u (k + 1) - xBar) - ‖d‖⁻¹ • d‖
              ≤ ‖d‖ * (1 / ((k + 1 : ℕ) + 1)) := mul_le_mul_of_nonneg_left hunit.2 hd_pos.le
            _ = ‖d‖ * ((k : ℝ) + 1 + 1)⁻¹ := by push_cast; rw [one_div]
        have hsplit : dk' = fun k ↦ (s k)⁻¹ • (x (k + 1) - u (k + 1)) +
            (s k)⁻¹ • (u (k + 1) - xBar) := funext fun k ↦ by
          dsimp [dk']; rw [← smul_add, sub_add_sub_cancel]
        rw [hsplit]; simpa using h1.add h2
      let wk : ℕ → F := fun j ↦ (s (φ j))⁻¹ • (z' (φ j) - g xBar)
      have hwk_lim : Tendsto wk atTop (𝓝 (fderiv ℝ g xBar d)) := by
        have h1 : Tendsto (fun j ↦ (s (φ j))⁻¹ • (z' (φ j) - z (φ j + 1))) atTop (𝓝 (0 : F)) := by
          refine tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun j ↦ ?_) (hdiv2.comp hφ.tendsto_atTop)
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hs_pos (φ j)).le)]
          calc (s (φ j))⁻¹ * ‖z' (φ j) - z (φ j + 1)‖
              ≤ (s (φ j))⁻¹ * (t (φ j) / ((φ j : ℝ) + 2)) := by
                gcongr; exact (hz'_dist (φ j)).le
            _ ≤ (s (φ j))⁻¹ * (s (φ j) / ((φ j : ℝ) + 2)) := by gcongr; exact hts_le (φ j)
            _ = 1 / ((φ j : ℝ) + 1 + 1) := by
                field_simp [(hs_pos (φ j)).ne']; ring
        have h2 : Tendsto (fun j ↦ (s (φ j))⁻¹ • (z (φ j + 1) - g (x (φ j + 1)))) atTop
            (𝓝 (0 : F)) := by
          refine tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun j ↦ ?_) (by simpa [mul_comm] using (hdiv2.comp hφ.tendsto_atTop).const_mul ‖d‖)
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hs_pos (φ j)).le), norm_sub_rev]
          calc (s (φ j))⁻¹ * ‖g (x (φ j + 1)) - z (φ j + 1)‖
              ≤ (s (φ j))⁻¹ * (‖u (φ j + 1) - xBar‖ / ((φ j : ℝ) + 2) ^ 2) := by
                gcongr; exact (hgx_z_lt (φ j)).le
            _ = ‖d‖ / ((φ j : ℝ) + 2) ^ 2 := by
                have hu0 : ‖u (φ j + 1) - xBar‖ ≠ 0 :=
                  (norm_pos_iff.2 (sub_ne_zero.2 (hu_ne (φ j + 1)))).ne'
                dsimp [s]; field_simp [hu0, hd_pos.ne']
            _ = ‖d‖ * (((φ j : ℝ) + 2) ^ 2)⁻¹ := div_eq_mul_inv _ _
            _ ≤ ‖d‖ * ((φ j : ℝ) + 1 + 1)⁻¹ := by
                gcongr
                rw [show (φ j : ℝ) + 2 = (φ j : ℝ) + 1 + 1 by ring, sq]
                exact le_mul_of_one_le_right (by positivity) (by linarith)
        have h3 : Tendsto (fun j ↦ (s (φ j))⁻¹ • (g (x (φ j + 1)) - g xBar)) atTop
            (𝓝 (fderiv ℝ g xBar d)) := by
          have hdiff : Tendsto (fun j ↦ (s (φ j))⁻¹ • (g (x (φ j + 1)) - g xBar) -
              fderiv ℝ g xBar (dk' (φ j))) atTop (𝓝 (0 : F)) := by
            rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]; intro η₀ hη₀
            let δ' : ℝ := η₀ / (‖d‖ + 1); have hδ' : 0 < δ' := div_pos hη₀ (by positivity)
            have hderiv := hg.differentiableAt one_ne_zero
            filter_upwards [(hx_lim'.comp hφ.tendsto_atTop).eventually
                ((Asymptotics.isLittleO_iff.1 hderiv.hasFDerivAt.isLittleO) hδ'),
              (hdk'_lim.comp hφ.tendsto_atTop).norm.eventually
                (Iio_mem_nhds (by linarith : ‖d‖ < ‖d‖ + 1))] with j hj1 hj2
            dsimp only [Function.comp_apply] at hj1 hj2
            have hsj := hs_pos (φ j)
            have hx_sub : x (φ j + 1) - xBar = s (φ j) • dk' (φ j) := by
              dsimp [dk']; rw [smul_smul, mul_inv_cancel₀ hsj.ne', one_smul]
            have heq : (s (φ j))⁻¹ • (g (x (φ j + 1)) - g xBar) - fderiv ℝ g xBar (dk' (φ j)) =
                (s (φ j))⁻¹ • (g (x (φ j + 1)) - g xBar -
                  fderiv ℝ g xBar (x (φ j + 1) - xBar)) := by
              dsimp only [dk']; rw [map_smul, ← smul_sub]
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), heq, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.2 hsj.le)]
            calc (s (φ j))⁻¹ * ‖g (x (φ j + 1)) - g xBar -
                  fderiv ℝ g xBar (x (φ j + 1) - xBar)‖
                ≤ (s (φ j))⁻¹ * (δ' * ‖x (φ j + 1) - xBar‖) := by gcongr
              _ = δ' * ‖dk' (φ j)‖ := by
                  rw [hx_sub, norm_smul, Real.norm_of_nonneg hsj.le]; field_simp [hsj.ne']
              _ < δ' * (‖d‖ + 1) := mul_lt_mul_of_pos_left hj2 hδ'
              _ = η₀ := div_mul_cancel₀ η₀ (by positivity)
          simpa using hdiff.add
            (((fderiv ℝ g xBar).continuous.tendsto d).comp (hdk'_lim.comp hφ.tendsto_atTop))
        have hsplit_w : wk = fun j ↦ (s (φ j))⁻¹ • (z' (φ j) - z (φ j + 1)) +
            (s (φ j))⁻¹ • (z (φ j + 1) - g (x (φ j + 1))) +
            (s (φ j))⁻¹ • (g (x (φ j + 1)) - g xBar) := funext fun j ↦ by
          dsimp [wk]; rw [← smul_add, ← smul_add]; congr 1; abel
        rw [hsplit_w]; simpa using (h1.add h2).add h3
      exact mem_dirLimitingNormalCone_iff.2 ⟨fun j ↦ s (φ j), wk, fun j ↦ η (φ j),
        fun j ↦ hs_pos (φ j), hs_lim.comp hφ.tendsto_atTop, hwk_lim, hlam_lim, fun j ↦ by
          have hpt : g xBar + s (φ j) • wk j = z' (φ j) := by
            dsimp [wk]; rw [smul_smul, mul_inv_cancel₀ (hs_pos (φ j)).ne', one_smul,
              add_sub_cancel]
          rw [hpt]; exact hη_fre (φ j)⟩
  have hlam0 := hasDirFOSCMS_iff.1 hfos lamBar hadj_zero hlam_mem
  rw [hlam0, norm_zero] at hη_norm1; norm_num at hη_norm1

/-- Directional Robinson's constraint qualification (`HasDirRCQ`) implies directional MSCQ
(`HasDirMSCQ`). -/
theorem HasDirRCQ.hasDirMSCQ
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {g : E → F} {K : Set F} {xBar d : E}
    (hg : ContDiffAt ℝ 1 g xBar) (hK : IsClosed K) (hx : g xBar ∈ K)
    (hrcq : HasDirRCQ g K xBar d) :
    HasDirMSCQ g K xBar d :=
  hrcq.hasDirFOSCMS.hasDirMSCQ hg hK hx

end FOSCMSImpliesMSCQ

end Papers.arxiv_2404_17696
