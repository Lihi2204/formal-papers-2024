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

import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# Optimality Conditions for Abstract Set-Constrained Optimization

Formalization of Section 3 of Ouyang, Ye, and Zhang (`arXiv:2404.17696`): directional optimality
remarks (`main.tex:535-538`), first-order necessary conditions (Proposition 3.2,
`main.tex:544-621`), and second-order necessary conditions (Proposition 3.4,
`main.tex:630-661`) for minimizing a smooth objective `f : E → ℝ` over `C : Set E`.
All results use standard Lean axioms only.
-/

public section

open Filter Set
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2404_17696

/-! ### Directional vs. Classical Local Optimality -/

section OptimalityRemarks

/-- Outside the contingent cone $T_C(\bar x)$, a sufficiently small directional neighborhood meets
$C$ only at $\bar x$. -/
theorem exists_inter_dirNbhd_eq_singleton_of_notMem_posTangentConeAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {xBar d : E} (hxBar : xBar ∈ C) (hd : d ∉ posTangentConeAt C xBar) :
    ∃ ρ > (0 : ℝ), ∃ δ > (0 : ℝ), {x ∈ C | x - xBar ∈ dirNbhd d ρ δ} = {xBar} := by
  have hd_ne : d ≠ 0 :=
    fun h0 ↦ hd (h0 ▸ VariationalAnalysis.zero_mem_posTangentConeAt_of_mem hxBar)
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 hd_ne
  by_contra! hnot
  have hex : ∀ k : ℕ, ∃ x : E, x ∈ C ∧
      x - xBar ∈ dirNbhd d (1 / ((k : ℝ) + 1)) (1 / ((k : ℝ) + 1)) ∧ x ≠ xBar := fun k ↦ by
    have hk : 0 < 1 / ((k : ℝ) + 1) := by positivity
    by_contra! hnone
    refine hnot _ hk _ hk (Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_)
    · by_contra hne; exact hne (hnone x hx.1 hx.2)
    · rw [mem_singleton_iff.1 hx]; exact ⟨hxBar, sub_self xBar ▸ zero_mem_dirNbhd hk.le⟩
  choose x hxC hxnb hxne using hex
  let t : ℕ → ℝ := fun k ↦ ‖x k - xBar‖ / ‖d‖
  let w : ℕ → E := fun k ↦ ‖d‖ • (‖x k - xBar‖⁻¹ • (x k - xBar))
  have ht_pos : ∀ k, 0 < t k := fun k ↦ div_pos (norm_pos_iff.2 (sub_ne_zero.2 (hxne k))) hd_pos
  have hunit : ∀ k : ℕ, ‖x k - xBar‖ ≤ 1 / ((k : ℝ) + 1) ∧
      ‖‖x k - xBar‖⁻¹ • (x k - xBar) - ‖d‖⁻¹ • d‖ ≤ 1 / ((k : ℝ) + 1) :=
    fun k ↦ (mem_dirNbhd_iff_unit hd_ne (sub_ne_zero.2 (hxne k))).1 (hxnb k)
  have ht_lim : Tendsto t atTop (𝓝 0) := squeeze_zero (fun k ↦ (ht_pos k).le)
    (fun k ↦ div_le_div_of_nonneg_right (hunit k).1 hd_pos.le)
    (by simpa [zero_div] using tendsto_one_div_add_atTop_nhds_zero_nat.div_const ‖d‖)
  have hw_lim : Tendsto w atTop (𝓝 d) := by
    have h1 := (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (hunit k).2) tendsto_one_div_add_atTop_nhds_zero_nat)).const_smul ‖d‖
    rwa [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul] at h1
  refine hd (VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.2
    ⟨t, w, ht_pos, ht_lim, hw_lim, fun k ↦ ?_⟩)
  have hxk : ‖x k - xBar‖ ≠ 0 := (norm_pos_iff.2 (sub_ne_zero.2 (hxne k))).ne'
  rw [show t k • w k = x k - xBar by
    dsimp [t, w]; rw [smul_smul, smul_smul, div_mul_cancel₀ _ hd_pos.ne',
      mul_inv_cancel₀ hxk, one_smul], add_sub_cancel]
  exact hxC k

/-- Every point $\bar x \in C$ is automatically a directional local minimizer of any objective
$f$ along any direction $d \notin T_C(\bar x)$. -/
theorem isDirLocalMinOn_of_notMem_posTangentConeAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {C : Set E} {xBar d : E} (hxBar : xBar ∈ C) (hd : d ∉ posTangentConeAt C xBar) :
    IsDirLocalMinOn f C xBar d := by
  obtain ⟨ρ, hρ, δ, hδ, hset⟩ :=
    exists_inter_dirNbhd_eq_singleton_of_notMem_posTangentConeAt hxBar hd
  refine isDirLocalMinOn_iff.2 ⟨hxBar, ρ, hρ, δ, hδ, fun x hxC hxnb ↦ ?_⟩
  rw [mem_singleton_iff.1 (hset ▸ ⟨hxC, hxnb⟩ : x ∈ ({xBar} : Set E))]

/-- If $\bar x \in C$ is a directional local minimizer of $f$ over $C$ in every unit direction
$d \in T_C(\bar x)$ with $\|d\| = 1$, then $\bar x$ is a classical local minimizer of $f$ on $C$.
-/
theorem isLocalMinOn_of_forall_unit_isDirLocalMinOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E → ℝ} {C : Set E} {xBar : E} (hxBar : xBar ∈ C)
    (hdir : ∀ d ∈ posTangentConeAt C xBar, ‖d‖ = 1 → IsDirLocalMinOn f C xBar d) :
    IsLocalMinOn f C xBar := by
  classical
  have hall : ∀ d : Metric.sphere (0 : E) 1, ∃ ρ > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ x ∈ C, x - xBar ∈ dirNbhd (d : E) ρ δ → f xBar ≤ f x := fun d ↦ by
    by_cases hdT : (d : E) ∈ posTangentConeAt C xBar
    · exact (isDirLocalMinOn_iff.1 (hdir d hdT (by simp))).2
    · exact (isDirLocalMinOn_iff.1 (isDirLocalMinOn_of_notMem_posTangentConeAt hxBar hdT)).2
  choose ρ hρ δ hδ hopt using hall
  obtain ⟨s, hs_cov⟩ := (isCompact_sphere (0 : E) 1).elim_finite_subcover
    (fun d : Metric.sphere (0 : E) 1 ↦ Metric.ball (d : E) (ρ d))
    (fun _ ↦ Metric.isOpen_ball)
    fun d hd ↦ mem_iUnion.2 ⟨⟨d, hd⟩, Metric.mem_ball_self (hρ ⟨d, hd⟩)⟩
  rw [IsLocalMinOn, IsMinFilter, Metric.nhdsWithin_basis_ball.eventually_iff]
  let Δ : ℝ := if hs : s.Nonempty then s.inf' hs δ else 1
  have hΔ : 0 < Δ := by
    dsimp [Δ]; split_ifs with hs
    · exact (Finset.lt_inf'_iff hs).2 fun d _ ↦ hδ d
    · exact zero_lt_one
  refine ⟨Δ, hΔ, fun x hx ↦ ?_⟩
  by_cases hxeq : x = xBar
  · subst hxeq; exact le_rfl
  · have hxne : x - xBar ≠ 0 := sub_ne_zero.2 hxeq
    have hu_sph : ‖x - xBar‖⁻¹ • (x - xBar) ∈ Metric.sphere (0 : E) 1 := by
      simp [norm_smul, inv_mul_cancel₀ (norm_pos_iff.2 hxne).ne']
    obtain ⟨d, hd_s, hu_ball⟩ := mem_iUnion₂.1 (hs_cov hu_sph)
    have hd_norm : ‖(d : E)‖ = 1 := by simp
    have hd_ne : (d : E) ≠ 0 := norm_ne_zero_iff.1 (by simp [hd_norm])
    have hΔ_le : Δ ≤ δ d := by
      dsimp [Δ]; split_ifs with hs
      · exact Finset.inf'_le δ hd_s
      · exact absurd ⟨d, hd_s⟩ hs
    have hdist_le : ‖x - xBar‖ ≤ δ d :=
      (dist_eq_norm x xBar ▸ Metric.mem_ball.1 hx.1).le.trans hΔ_le
    have hdir_le : ‖‖x - xBar‖⁻¹ • (x - xBar) - ‖(d : E)‖⁻¹ • (d : E)‖ ≤ ρ d := by
      rw [hd_norm, inv_one, one_smul, ← dist_eq_norm]; exact (Metric.mem_ball.1 hu_ball).le
    exact hopt d x hx.2 ((mem_dirNbhd_iff_unit hd_ne hxne).2 ⟨hdist_le, hdir_le⟩)

/-- If $\bar x \in C$ is a directional local minimizer of $f$ over $C$ in every direction
$d \in T_C(\bar x)$, then $\bar x$ is a classical local minimizer of $f$ on $C$. -/
theorem isLocalMinOn_of_forall_isDirLocalMinOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E → ℝ} {C : Set E} {xBar : E} (hxBar : xBar ∈ C)
    (hdir : ∀ d ∈ posTangentConeAt C xBar, IsDirLocalMinOn f C xBar d) :
    IsLocalMinOn f C xBar :=
  isLocalMinOn_of_forall_unit_isDirLocalMinOn hxBar fun d hd _ ↦ hdir d hd

end OptimalityRemarks

/-! ### First-Order Necessary Optimality Conditions -/

section FirstOrderNecessary

private lemma tendsto_sub_div_of_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {xBar d : E}
    (hf : DifferentiableAt ℝ f xBar) {t : ℕ → ℝ} {dk : ℕ → E}
    (ht_pos : ∀ k, 0 < t k) (ht₀ : Tendsto t atTop (𝓝 0)) (hdk : Tendsto dk atTop (𝓝 d)) :
    Tendsto (fun k ↦ (f (xBar + t k • dk k) - f xBar) / t k) atTop
      (𝓝 ⟪gradient f xBar, d⟫_ℝ) := by
  have hx_tendsto : Tendsto (fun k ↦ xBar + t k • dk k) atTop (𝓝 xBar) := by
    simpa using tendsto_const_nhds.add (ht₀.smul hdk)
  have h1 : (fun k ↦ f (xBar + t k • dk k) - f xBar - fderiv ℝ f xBar (t k • dk k)) =o[atTop]
      fun k ↦ t k • dk k := by
    simpa only [Function.comp_def, add_sub_cancel_left] using
      hf.hasFDerivAt.isLittleO.comp_tendsto hx_tendsto
  have h2 : (fun k ↦ t k • dk k) =O[atTop] t := by
    simpa using (Asymptotics.isBigO_refl t atTop).smul (hdk.isBigO_one ℝ)
  have hrem : Tendsto (fun k ↦
      (f (xBar + t k • dk k) - f xBar) / t k - ⟪gradient f xBar, dk k⟫_ℝ) atTop (𝓝 0) := by
    refine (h1.trans_isBigO h2).tendsto_div_nhds_zero.congr fun k ↦ ?_
    rw [map_smul, smul_eq_mul, ← inner_gradient_eq_fderiv]; field_simp [(ht_pos k).ne']
  simpa using hrem.add ((tendsto_const_nhds (x := gradient f xBar)).inner hdk)

private lemma closedBall_sub_mem_dirNbhd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {xBar d dk y : E} {ρ δ t r : ℝ} (hd : d ≠ 0) (ht : 0 < t) (hdk : dk ≠ 0)
    (hx_close : ‖t • dk‖ < δ / 2) (hunit_dk : ‖‖dk‖⁻¹ • dk - ‖d‖⁻¹ • d‖ ≤ ρ / 2)
    (hr_rho : r ≤ (ρ / 4) * t * ‖dk‖) (hr_delta : r ≤ δ / 2)
    (hy : y ∈ Metric.closedBall (xBar + t • dk) r) :
    y - xBar ∈ dirNbhd d ρ δ := by
  have hδ : 0 ≤ δ := by linarith [norm_nonneg (t • dk), hx_close]
  by_cases hy0 : y = xBar
  · subst hy0; rw [sub_self]; exact zero_mem_dirNbhd hδ
  · let x₀ := xBar + t • dk
    have hyc : ‖y - x₀‖ ≤ r := by simpa [x₀, Metric.mem_closedBall, dist_eq_norm] using hy
    have hx₀_eq : x₀ - xBar = t • dk := add_sub_cancel_left xBar (t • dk)
    have hy_norm : ‖y - xBar‖ ≤ δ := (norm_sub_le_norm_sub_add_norm_sub y x₀ xBar).trans
      (by linarith [show ‖x₀ - xBar‖ < δ / 2 from hx₀_eq ▸ hx_close])
    have hden : ‖x₀ - xBar‖ = t * ‖dk‖ := by rw [hx₀_eq, norm_smul, Real.norm_of_nonneg ht.le]
    have hunit_y_x0 : ‖‖y - xBar‖⁻¹ • (y - xBar) - ‖x₀ - xBar‖⁻¹ • (x₀ - xBar)‖ ≤ ρ / 2 := by
      rw [norm_sub_rev]
      calc ‖‖x₀ - xBar‖⁻¹ • (x₀ - xBar) - ‖y - xBar‖⁻¹ • (y - xBar)‖
          ≤ 2 * ‖(x₀ - xBar) - (y - xBar)‖ / ‖x₀ - xBar‖ :=
            norm_unit_sub_unit_le (hx₀_eq ▸ smul_ne_zero ht.ne' hdk) (sub_ne_zero.2 hy0)
        _ = 2 * ‖y - x₀‖ / (t * ‖dk‖) := by
            rw [hden, show (x₀ - xBar) - (y - xBar) = -(y - x₀) by abel, norm_neg]
        _ ≤ 2 * ((ρ / 4) * t * ‖dk‖) / (t * ‖dk‖) := by gcongr; exact hyc.trans hr_rho
        _ = ρ / 2 := by field_simp [ht.ne', (norm_pos_iff.2 hdk).ne']; ring
    have hx₀_unit : ‖x₀ - xBar‖⁻¹ • (x₀ - xBar) = ‖dk‖⁻¹ • dk := by
      rw [hx₀_eq, norm_smul, Real.norm_of_nonneg ht.le, mul_inv, smul_smul]
      congr 1; field_simp [ht.ne']
    have htri := norm_add_le (‖y - xBar‖⁻¹ • (y - xBar) - ‖x₀ - xBar‖⁻¹ • (x₀ - xBar))
      (‖x₀ - xBar‖⁻¹ • (x₀ - xBar) - ‖d‖⁻¹ • d)
    rw [sub_add_sub_cancel] at htri
    exact (mem_dirNbhd_iff_unit hd (sub_ne_zero.2 hy0)).2
      ⟨hy_norm, by linarith [hx₀_unit ▸ hunit_dk]⟩

/-- Directional first-order necessary condition at a differentiable objective: if $\bar x$ is a
directional local minimizer of $f$ on $C$ in direction $d \in T_C(\bar x)$, then
$\langle \nabla f(\bar x), d \rangle \ge 0$. -/
theorem first_order_necessary_dir_nonneg_of_differentiableAt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {C : Set E} {xBar d : E}
    (hf : DifferentiableAt ℝ f xBar) (hd : d ∈ posTangentConeAt C xBar)
    (hmin : IsDirLocalMinOn f C xBar d) :
    0 ≤ ⟪gradient f xBar, d⟫_ℝ := by
  obtain ⟨_, ρ, hρ, δ, hδ, hopt⟩ := isDirLocalMinOn_iff.1 hmin
  obtain ⟨t, dk, ht_pos, ht₀, hdk, hxC⟩ :=
    VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.1 hd
  have hnb : ∀ᶠ k in atTop, xBar + t k • dk k - xBar ∈ dirNbhd d ρ δ :=
    eventually_sub_mem_dirNbhd hρ hδ ht_pos ht₀ (hdk.congr fun k ↦ by
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (ht_pos k).ne', one_smul])
  exact ge_of_tendsto (tendsto_sub_div_of_differentiableAt hf ht_pos ht₀ hdk)
    (hnb.mono fun k hk ↦ div_nonneg (sub_nonneg.2 (hopt _ (hxC k) hk)) (ht_pos k).le)

/-- Directional first-order necessary condition: if $f$ is $C^1$ near $\bar x$,
$d \in T_C(\bar x)$, and $\bar x$ is a directional local minimizer of $f$ on $C$ in direction $d$,
then $\langle \nabla f(\bar x), d \rangle \ge 0$. -/
theorem first_order_necessary_dir_nonneg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {C : Set E} {xBar d : E}
    (hf : ContDiffAt ℝ 1 f xBar) (hd : d ∈ posTangentConeAt C xBar)
    (hmin : IsDirLocalMinOn f C xBar d) :
    0 ≤ ⟪gradient f xBar, d⟫_ℝ :=
  first_order_necessary_dir_nonneg_of_differentiableAt (hf.differentiableAt one_ne_zero) hd hmin

/-- Directional dual first-order necessary condition: if $f$ is $C^1$ near $\bar x$, $C$ is
closed, $d \in T_C(\bar x)$ is a critical direction with $\langle \nabla f(\bar x), d \rangle = 0$,
and $\bar x$ is a directional local minimizer of $f$ on $C$ in direction $d$, then
$-\nabla f(\bar x) \in N_C(\bar x; d)$. -/
theorem first_order_necessary_neg_grad_mem_dirLimitingNormalCone
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {C : Set E} {xBar d : E}
    (hf : ContDiffAt ℝ 1 f xBar) (hC : IsClosed C) (hd : d ∈ posTangentConeAt C xBar)
    (hmin : IsDirLocalMinOn f C xBar d) (hgrad : ⟪gradient f xBar, d⟫_ℝ = 0) :
    -gradient f xBar ∈ dirLimitingNormalCone C xBar d := by
  obtain ⟨hxBar, ρ, hρ, δ₀, hδ₀, hopt₀⟩ := isDirLocalMinOn_iff.1 hmin
  by_cases hd0 : d = 0
  · subst hd0
    have hloc : IsLocalMinOn f C xBar := by
      rw [IsLocalMinOn, IsMinFilter, Metric.nhdsWithin_basis_ball.eventually_iff]
      refine ⟨δ₀, hδ₀, fun x hx ↦ hopt₀ x hx.2 ?_⟩
      rw [dirNbhd_zero, Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
      exact (Metric.mem_ball.1 hx.1).le
    have hinner : -gradient f xBar ∈ VariationalAnalysis.innerFrechetNormalCone C xBar := by
      rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff,
        show innerSL ℝ (-gradient f xBar) = -(fderiv ℝ f xBar) by ext v; simp]
      exact VariationalAnalysis.neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt
        hxBar hloc (hf.differentiableAt one_ne_zero).hasFDerivAt
    exact mem_dirLimitingNormalCone_iff.2 ⟨fun k ↦ 1 / ((k : ℝ) + 1), fun _ ↦ 0,
      fun _ ↦ -gradient f xBar, fun _ ↦ by positivity, tendsto_one_div_add_atTop_nhds_zero_nat,
      tendsto_const_nhds, tendsto_const_nhds, fun _ ↦ by simpa using hinner⟩
  · have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 hd0
    obtain ⟨η, hη, hdiff_ball⟩ := Metric.eventually_nhds_iff.1
      ((hf.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt one_ne_zero)
    let δ : ℝ := min δ₀ η
    have hδ : 0 < δ := lt_min hδ₀ hη
    have hopt : ∀ x ∈ C, x - xBar ∈ dirNbhd d ρ δ → f xBar ≤ f x := fun x hxC hxnb ↦
      hopt₀ x hxC (mem_dirNbhd_iff.2
        ⟨(mem_dirNbhd_iff.1 hxnb).1.trans (min_le_left _ _), (mem_dirNbhd_iff.1 hxnb).2⟩)
    obtain ⟨t, dk, ht_pos, ht₀, hdk, hxC⟩ :=
      VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.1 hd
    have hgrad_lim : Tendsto (fun k ↦ (f (xBar + t k • dk k) - f xBar) / t k) atTop (𝓝 0) := by
      simpa [hgrad] using
        tendsto_sub_div_of_differentiableAt (hf.differentiableAt one_ne_zero) ht_pos ht₀ hdk
    have h1 : ∀ᶠ k in atTop, f xBar ≤ f (xBar + t k • dk k) :=
      (eventually_sub_mem_dirNbhd hρ hδ ht_pos ht₀ (hdk.congr fun k ↦ by
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (ht_pos k).ne', one_smul])).mono
        fun k hk ↦ hopt _ (hxC k) hk
    have h4 : ∀ᶠ k in atTop, ‖‖dk k‖⁻¹ • dk k - ‖d‖⁻¹ • d‖ ≤ ρ / 2 :=
      ((tendsto_iff_norm_sub_tendsto_zero.1 ((hdk.norm.inv₀ hd_pos.ne').smul hdk)).eventually
        (Iio_mem_nhds (half_pos hρ))).mono fun _ hk ↦ hk.le
    have h5 : ∀ᶠ k in atTop, ‖t k • dk k‖ < δ / 2 :=
      (tendsto_norm_zero.comp (by simpa using ht₀.smul hdk)).eventually (Iio_mem_nhds (half_pos hδ))
    obtain ⟨K, hK⟩ := (h1.and ((hdk.eventually (isOpen_ne.mem_nhds hd0)).and
      ((hdk.norm.eventually (Ioi_mem_nhds (half_lt_self hd_pos))).and
        (h4.and h5)))).exists_forall_of_atTop
    let t₀ : ℕ → ℝ := fun k ↦ t (k + K); let dk₀ : ℕ → E := fun k ↦ dk (k + K)
    let x₀ : ℕ → E := fun k ↦ xBar + t₀ k • dk₀ k
    have ht₀_pos k : 0 < t₀ k := ht_pos (k + K)
    have ht₀_lim : Tendsto t₀ atTop (𝓝 0) := ht₀.comp (tendsto_add_atTop_nat K)
    have hdk₀_lim : Tendsto dk₀ atTop (𝓝 d) := hdk.comp (tendsto_add_atTop_nat K)
    have hK' : ∀ k, f xBar ≤ f (x₀ k) ∧ dk₀ k ≠ 0 ∧ ‖d‖ / 2 ≤ ‖dk₀ k‖ ∧
        ‖‖dk₀ k‖⁻¹ • dk₀ k - ‖d‖⁻¹ • d‖ ≤ ρ / 2 ∧ ‖t₀ k • dk₀ k‖ < δ / 2 := fun k ↦ by
      have hk := hK (k + K) (Nat.le_add_left K k)
      exact ⟨hk.1, hk.2.1, hk.2.2.1.le, hk.2.2.2.1, hk.2.2.2.2⟩
    let ε : ℕ → ℝ := fun k ↦ max ((f (x₀ k) - f xBar) / t₀ k) (1 / ((k : ℝ) + 1))
    have hε_pos : ∀ k, 0 < ε k := fun k ↦ lt_max_of_lt_right (by positivity)
    have hε_lim : Tendsto ε atTop (𝓝 0) := by
      simpa [ε, one_div] using
        (hgrad_lim.comp (tendsto_add_atTop_nat K)).max tendsto_one_div_add_atTop_nhds_zero_nat
    let r : ℕ → ℝ := fun k ↦
      min ((ρ / 4) * t₀ k * ‖dk₀ k‖) (min (Real.sqrt (ε k) * t₀ k) (δ / 2))
    have hr_pos : ∀ k, 0 < r k := fun k ↦ lt_min
      (mul_pos (mul_pos (by positivity) (ht₀_pos k)) (norm_pos_iff.2 (hK' k).2.1))
      (lt_min (mul_pos (Real.sqrt_pos.2 (hε_pos k)) (ht₀_pos k)) (half_pos hδ))
    let γ : ℕ → ℝ := fun k ↦ 4 * (f (x₀ k) - f xBar) / r k + Real.sqrt (ε k)
    have hγ_pos : ∀ k, 0 < γ k := fun k ↦ add_pos_of_nonneg_of_pos
      (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 (hK' k).1)) (hr_pos k).le)
      (Real.sqrt_pos.2 (hε_pos k))
    have hsqrt_ε_lim : Tendsto (fun k ↦ Real.sqrt (ε k)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hε_lim
    have hγ_lim : Tendsto γ atTop (𝓝 0) := by
      have hr_tail : ∀ᶠ k in atTop, r k = Real.sqrt (ε k) * t₀ k := by
        filter_upwards [hsqrt_ε_lim.eventually (Iic_mem_nhds
          (show (0 : ℝ) < (ρ / 4) * (‖d‖ / 2) by positivity)),
          (by simpa using hsqrt_ε_lim.mul ht₀_lim :
            Tendsto (fun k ↦ Real.sqrt (ε k) * t₀ k) atTop (𝓝 0)).eventually
            (Iic_mem_nhds (half_pos hδ))] with k hk1 hk2
        have hk1' : Real.sqrt (ε k) * t₀ k ≤ (ρ / 4) * t₀ k * ‖dk₀ k‖ := by
          calc Real.sqrt (ε k) * t₀ k ≤ ((ρ / 4) * (‖d‖ / 2)) * t₀ k :=
                mul_le_mul_of_nonneg_right hk1 (ht₀_pos k).le
            _ ≤ (ρ / 4) * t₀ k * ‖dk₀ k‖ := by
                rw [mul_right_comm]; exact mul_le_mul_of_nonneg_left (hK' k).2.2.1
                  (mul_nonneg (div_nonneg hρ.le (by norm_num)) (ht₀_pos k).le)
        dsimp [r]; rw [min_eq_left hk2, min_eq_right hk1']
      have hfirst : Tendsto (fun k ↦ 4 * (f (x₀ k) - f xBar) / r k) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (by simpa using hsqrt_ε_lim.const_mul 4) (Eventually.of_forall fun k ↦
            div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 (hK' k).1)) (hr_pos k).le) ?_
        filter_upwards [hr_tail] with k hk
        have hle_ε := (div_le_iff₀ (ht₀_pos k)).1
          (le_max_left ((f (x₀ k) - f xBar) / t₀ k) (1 / ((k : ℝ) + 1)))
        rw [hk]
        calc 4 * (f (x₀ k) - f xBar) / (Real.sqrt (ε k) * t₀ k)
            ≤ 4 * (ε k * t₀ k) / (Real.sqrt (ε k) * t₀ k) := by
              gcongr; exact mul_nonneg (Real.sqrt_nonneg _) (ht₀_pos k).le
          _ = 4 * Real.sqrt (ε k) := by
              field_simp [(ht₀_pos k).ne', (Real.sqrt_pos.2 (hε_pos k)).ne']
              rw [Real.sq_sqrt (hε_pos k).le]
      simpa using hfirst.add hsqrt_ε_lim
    let α : ℕ → ℝ := fun k ↦ Real.sqrt (ε k) * r k / (2 * γ k)
    have hα_pos : ∀ k, 0 < α k := fun k ↦
      div_pos (mul_pos (Real.sqrt_pos.2 (hε_pos k)) (hr_pos k)) (by positivity [hγ_pos k])
    have hball_diff : ∀ k : ℕ, ∀ y ∈ Metric.closedBall (x₀ k) (r k), DifferentiableAt ℝ f y :=
      fun k y hy ↦ hdiff_ball ((dist_triangle y (x₀ k) xBar).trans_lt (by
        rw [Metric.mem_closedBall, dist_eq_norm] at hy
        have hr_half : r k ≤ δ / 2 := (min_le_right _ _).trans (min_le_right _ _)
        rw [dist_eq_norm, dist_eq_norm, show x₀ k - xBar = t₀ k • dk₀ k by simp [x₀]]
        linarith [(hK' k).2.2.2.2, add_halves δ, min_le_right δ₀ η]))
    have hball_min : ∀ k : ℕ, ∀ y ∈ C ∩ Metric.closedBall (x₀ k) (r k), f xBar ≤ f y :=
      fun k y hy ↦ hopt y hy.1 (closedBall_sub_mem_dirNbhd hd0 (ht₀_pos k) (hK' k).2.1
        (hK' k).2.2.2.2 (hK' k).2.2.2.1 (min_le_left _ _)
        ((min_le_right _ _).trans (min_le_right _ _)) hy.2)
    let h : ℕ → E → ℝ := fun k y ↦ f y + γ k * Real.sqrt (‖y - x₀ k‖ ^ 2 + α k ^ 2)
    have hex_min : ∀ k : ℕ, ∃ u ∈ C ∩ Metric.closedBall (x₀ k) (r k),
        IsMinOn (h k) (C ∩ Metric.closedBall (x₀ k) (r k)) u := fun k ↦ by
      have hcont : ContinuousOn (h k) (C ∩ Metric.closedBall (x₀ k) (r k)) :=
        ContinuousOn.add (fun y hy ↦ (hball_diff k y hy.2).continuousAt.continuousWithinAt)
          (continuous_const.mul (Real.continuous_sqrt.comp
            (((continuous_id.sub continuous_const).norm.pow 2).add continuous_const))).continuousOn
      exact ((isCompact_closedBall (x₀ k) (r k)).inter_left hC).exists_isMinOn
        ⟨x₀ k, hxC (k + K), Metric.mem_closedBall_self (hr_pos k).le⟩ hcont
    choose u hu_mem hu_min using hex_min
    have hu_lt : ∀ k : ℕ, ‖u k - x₀ k‖ < r k := fun k ↦ by
      by_contra! hnot
      have hsq_ge : r k ≤ Real.sqrt (‖u k - x₀ k‖ ^ 2 + α k ^ 2) :=
        (Real.sqrt_sq (hr_pos k).le).symm.trans_le (Real.sqrt_le_sqrt
          ((pow_le_pow_left₀ (hr_pos k).le hnot 2).trans (le_add_of_nonneg_right (sq_nonneg _))))
      have hmin_x0 : h k (u k) ≤ h k (x₀ k) :=
        hu_min k ⟨hxC (k + K), Metric.mem_closedBall_self (hr_pos k).le⟩
      have hlow : f xBar + γ k * r k ≤ h k (u k) :=
        add_le_add (hball_min k (u k) (hu_mem k)) (mul_le_mul_of_nonneg_left hsq_ge (hγ_pos k).le)
      have hγr : γ k * r k = 4 * (f (x₀ k) - f xBar) + Real.sqrt (ε k) * r k := by
        dsimp [γ]; field_simp [(hr_pos k).ne']
      have hhigh : h k (x₀ k) = f (x₀ k) + (1 / 2 : ℝ) * (Real.sqrt (ε k) * r k) := by
        dsimp [h]
        rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (hα_pos k).le]
        dsimp [α]; field_simp [(hγ_pos k).ne']
      linarith [mul_pos (Real.sqrt_pos.2 (hε_pos k)) (hr_pos k), (hK' k).1]
    have hu_loc : ∀ k : ℕ, IsLocalMinOn (h k) C (u k) := fun k ↦ by
      rw [IsLocalMinOn, IsMinFilter, Metric.nhdsWithin_basis_ball.eventually_iff]
      refine ⟨r k - ‖u k - x₀ k‖, sub_pos.2 (hu_lt k), fun y hy ↦ hu_min k ⟨hy.2, ?_⟩⟩
      have htri := dist_triangle y (u k) (x₀ k)
      rw [dist_eq_norm (u k)] at htri
      rw [Metric.mem_closedBall]; linarith [Metric.mem_ball.1 hy.1]
    let coef : ℕ → ℝ := fun k ↦ γ k / Real.sqrt (‖u k - x₀ k‖ ^ 2 + α k ^ 2)
    let vk : ℕ → E := fun k ↦ -gradient f (u k) - coef k • (u k - x₀ k)
    have hvk_normal : ∀ k : ℕ,
        vk k ∈ VariationalAnalysis.innerFrechetNormalCone C (u k) := fun k ↦ by
      have hf_fderiv : HasFDerivAt f (innerSL ℝ (gradient f (u k))) (u k) := by
        rw [show innerSL ℝ (gradient f (u k)) = fderiv ℝ f (u k) by ext w; simp]
        exact (hball_diff k (u k) (hu_mem k).2).hasFDerivAt
      have hnsq := (TauCeti.hasFDerivAt_norm_sq_sub (x₀ k) (u k)).add_const (α k ^ 2)
      have hpen_deriv : HasFDerivAt (fun y ↦ γ k * Real.sqrt (‖y - x₀ k‖ ^ 2 + α k ^ 2))
          (innerSL ℝ (coef k • (u k - x₀ k))) (u k) := by
        convert (hnsq.sqrt (by positivity [hα_pos k])).const_mul (γ k) using 1
        ext w; simp [coef, smul_smul, map_smul]; ring
      have hh_deriv : HasFDerivAt (h k)
          (innerSL ℝ (gradient f (u k) + coef k • (u k - x₀ k))) (u k) := by
        rw [map_add]; exact hf_fderiv.add hpen_deriv
      rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff,
        show innerSL ℝ (vk k) = -innerSL ℝ (gradient f (u k) + coef k • (u k - x₀ k)) by
          ext w; simp [vk]; ring]
      exact VariationalAnalysis.neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt
        (hu_mem k).1 (hu_loc k) hh_deriv
    let dk' : ℕ → E := fun k ↦ dk₀ k + (t₀ k)⁻¹ • (u k - x₀ k)
    have hu_eq : ∀ k, u k = xBar + t₀ k • dk' k := fun k ↦ by
      dsimp [dk', x₀]; rw [smul_add, smul_smul, mul_inv_cancel₀ (ht₀_pos k).ne', one_smul]; abel
    have hpert_lim : Tendsto (fun k ↦ (t₀ k)⁻¹ • (u k - x₀ k)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.2
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsqrt_ε_lim)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (ht₀_pos k).le),
        inv_mul_le_iff₀ (ht₀_pos k), mul_comm]
      exact (hu_lt k).le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hdk'_lim : Tendsto dk' atTop (𝓝 d) := by simpa using hdk₀_lim.add hpert_lim
    have hu_lim : Tendsto u atTop (𝓝 xBar) :=
      (by simpa using tendsto_const_nhds.add (ht₀_lim.smul hdk'_lim) :
        Tendsto (fun k ↦ xBar + t₀ k • dk' k) atTop (𝓝 xBar)).congr fun k ↦ (hu_eq k).symm
    have hgrad_cont : ContinuousAt (gradient f) xBar :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.continuousAt.comp
        (hf.continuousAt_fderiv one_ne_zero)
    have hpen_term_lim : Tendsto (fun k ↦ coef k • (u k - x₀ k)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.2
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hγ_lim)
      have hden_pos : 0 < Real.sqrt (‖u k - x₀ k‖ ^ 2 + α k ^ 2) :=
        Real.sqrt_pos.2 (by positivity [hα_pos k])
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hγ_pos k).le hden_pos.le),
        div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_of_le_one_right (hγ_pos k).le ((div_le_one hden_pos).2
        ((Real.sqrt_sq (norm_nonneg _)).symm.trans_le
          (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))))
    have hvk_lim : Tendsto vk atTop (𝓝 (-gradient f xBar)) := by
      simpa [vk] using ((hgrad_cont.tendsto.comp hu_lim).neg).sub hpen_term_lim
    exact mem_dirLimitingNormalCone_iff.2
      ⟨t₀, dk', vk, ht₀_pos, ht₀_lim, hdk'_lim, hvk_lim, fun k ↦ hu_eq k ▸ hvk_normal k⟩

end FirstOrderNecessary

/-! ### Primary Second-Order Necessary Optimality Conditions -/

section SecondOrderNecessary

private lemma second_order_necessary_core {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {C : Set E} {xBar d : E}
    (hf : ContDiffAt ℝ 2 f xBar) (hmin : IsDirLocalMinOn f C xBar d)
    (hgrad : ⟪gradient f xBar, d⟫_ℝ = 0) {t r : ℕ → ℝ} {wk : ℕ → E} {w : E} {c : ℝ}
    (ht_pos : ∀ k, 0 < t k) (hr_pos : ∀ k, 0 < r k) (ht₀ : Tendsto t atTop (𝓝 0))
    (hr₀ : Tendsto r atTop (𝓝 0)) (hdiv : Tendsto (fun k ↦ t k / r k) atTop (𝓝 c))
    (hwk : Tendsto wk atTop (𝓝 w))
    (hxC : ∀ k, xBar + t k • d + ((1 / 2 : ℝ) * t k * r k) • wk k ∈ C)
    {ε : ℝ} (hε : 0 < ε) :
    0 ≤ ⟪gradient f xBar, w⟫_ℝ + c * (fderiv ℝ (fderiv ℝ f) xBar d d + ε) := by
  obtain ⟨_, ρ, hρ, δ, hδ, hopt⟩ := isDirLocalMinOn_iff.1 hmin
  let z : ℕ → E := fun k ↦ d + ((1 / 2 : ℝ) * r k) • wk k
  let u : ℕ → E := fun k ↦ t k • z k
  have hz_lim : Tendsto z atTop (𝓝 d) := by
    simpa [z] using tendsto_const_nhds.add ((hr₀.const_mul (1 / 2 : ℝ)).smul hwk)
  have hf_le : ∀ᶠ k in atTop, f xBar ≤ f (xBar + u k) := by
    have hx_eq : ∀ k, (t k)⁻¹ • ((xBar + u k) - xBar) = z k := fun k ↦ by
      dsimp [u]; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (ht_pos k).ne', one_smul]
    filter_upwards [eventually_sub_mem_dirNbhd hρ hδ ht_pos ht₀
      (hz_lim.congr fun k ↦ (hx_eq k).symm)] with k hk
    refine hopt _ ?_ hk
    rw [show xBar + u k = xBar + t k • d + ((1 / 2 : ℝ) * t k * r k) • wk k by
      dsimp [u, z]; rw [smul_add, smul_smul, add_assoc]; congr 2; ring]
    exact hxC k
  let M : ℝ := ‖d‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨η, hη, htaylor⟩ := taylor_second_order_norm_le hf (ε := ε / (2 * M ^ 2)) (by positivity)
  have hu_small : ∀ᶠ k in atTop, ‖u k‖ < η :=
    (tendsto_norm_zero.comp (by simpa using ht₀.smul hz_lim)).eventually (Iio_mem_nhds hη)
  have hz_bd : ∀ᶠ k in atTop, ‖z k‖ ≤ M :=
    (hz_lim.norm.eventually (Iio_mem_nhds (lt_add_one ‖d‖))).mono fun _ hk ↦ hk.le
  let D2 := fderiv ℝ (fderiv ℝ f) xBar
  have hineq : ∀ᶠ k in atTop, 0 ≤ ⟪gradient f xBar, wk k⟫_ℝ +
      (t k / r k) * (D2 (z k) (z k) + ε) := by
    filter_upwards [hf_le, hu_small, hz_bd] with k hk_min hk_norm hk_z
    have hupper := (abs_le.1 (Real.norm_eq_abs _ ▸ htaylor (u k) hk_norm)).2
    have hD1 : fderiv ℝ f xBar (u k) =
        ((1 / 2 : ℝ) * t k * r k) * ⟪gradient f xBar, wk k⟫_ℝ := by
      dsimp [u, z]
      simp only [map_smul, map_add, smul_eq_mul, ← inner_gradient_eq_fderiv, hgrad]; ring
    have hD2 : (1 / 2 : ℝ) • D2 (u k) (u k) = ((1 / 2 : ℝ) * t k ^ 2) * D2 (z k) (z k) := by
      dsimp [u]; simp only [map_smul, smul_apply, smul_eq_mul]; ring
    have hunorm : (ε / (2 * M ^ 2)) * ‖u k‖ ^ 2 ≤ ((1 / 2 : ℝ) * t k ^ 2) * ε := by
      dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (ht_pos k).le, mul_pow]
      calc (ε / (2 * M ^ 2)) * (t k ^ 2 * ‖z k‖ ^ 2) ≤ (ε / (2 * M ^ 2)) * (t k ^ 2 * M ^ 2) := by
            gcongr
        _ = ((1 / 2 : ℝ) * t k ^ 2) * ε := by field_simp [hM.ne']
    have hcomb : f (xBar + u k) - f xBar ≤ fderiv ℝ f xBar (u k) +
        (1 / 2 : ℝ) • D2 (u k) (u k) + (ε / (2 * M ^ 2)) * ‖u k‖ ^ 2 := by linarith
    rw [hD1, hD2] at hcomb
    refine nonneg_of_mul_nonneg_right ?_
      (by positivity [ht_pos k, hr_pos k] : 0 < (1 / 2 : ℝ) * t k * r k)
    calc 0 ≤ ((1 / 2 : ℝ) * t k * r k) * ⟪gradient f xBar, wk k⟫_ℝ +
          ((1 / 2 : ℝ) * t k ^ 2) * (D2 (z k) (z k) + ε) := by linarith [sub_nonneg.2 hk_min]
      _ = ((1 / 2 : ℝ) * t k * r k) * (⟪gradient f xBar, wk k⟫_ℝ +
            (t k / r k) * (D2 (z k) (z k) + ε)) := by field_simp [(hr_pos k).ne']
  have h2 : Tendsto (fun k ↦ D2 (z k) (z k) + ε) atTop (𝓝 (D2 d d + ε)) :=
    ((D2.continuous.clm_apply continuous_id).continuousAt.tendsto.comp hz_lim).add
      tendsto_const_nhds
  exact ge_of_tendsto ((tendsto_const_nhds (x := gradient f xBar)).inner hwk |>.add (hdiv.mul h2))
    hineq

/-- Primary second-order necessary optimality condition for the asymptotic second-order tangent
cone: if $f$ is $C^2$ near $\bar x$, $\bar x$ is a directional local minimizer of $f$ on $C$ in
direction $d$, and $\langle \nabla f(\bar x), d \rangle = 0$, then
$\langle \nabla f(\bar x), v \rangle \ge 0$ for every $v \in T_C''(\bar x; d)$. -/
theorem second_order_necessary_asymp
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {C : Set E} {xBar d : E}
    (hf : ContDiffAt ℝ 2 f xBar) (hmin : IsDirLocalMinOn f C xBar d)
    (hgrad : ⟪gradient f xBar, d⟫_ℝ = 0) :
    ∀ v ∈ asympSecondOrderTangentCone C xBar d, 0 ≤ ⟪gradient f xBar, v⟫_ℝ := by
  intro v hv
  obtain ⟨t, r, vk, ht_pos, hr_pos, ht₀, hr₀, htr₀, hvk, hxC⟩ :=
    mem_asympSecondOrderTangentCone_iff.1 hv
  simpa using second_order_necessary_core hf hmin hgrad ht_pos hr_pos ht₀ hr₀ htr₀ hvk hxC one_pos

/-- Primary second-order necessary optimality condition for the outer second-order tangent set:
if $f$ is $C^2$ near $\bar x$, $\bar x$ is a directional local minimizer of $f$ on $C$ in
direction $d$, and $\langle \nabla f(\bar x), d \rangle = 0$, then
$\langle \nabla f(\bar x), w \rangle + D^2 f(\bar x)(d, d) \ge 0$ for every
$w \in T_C^2(\bar x; d)$. -/
theorem second_order_necessary_tangent
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {C : Set E} {xBar d : E}
    (hf : ContDiffAt ℝ 2 f xBar) (hmin : IsDirLocalMinOn f C xBar d)
    (hgrad : ⟪gradient f xBar, d⟫_ℝ = 0) :
    ∀ w ∈ VariationalAnalysis.secondOrderTangentSet C xBar d,
      0 ≤ ⟪gradient f xBar, w⟫_ℝ + fderiv ℝ (fderiv ℝ f) xBar d d := by
  intro w hw
  obtain ⟨t, wk, ht_pos, ht₀, hwk, hxC⟩ :=
    VariationalAnalysis.mem_secondOrderTangentSet_iff.1 hw
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hdiv : Tendsto (fun k ↦ t k / t k) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun k ↦ (div_self (ht_pos k).ne').symm
  have hcore := second_order_necessary_core hf hmin hgrad ht_pos ht_pos ht₀ ht₀ hdiv hwk
    (fun k ↦ by simpa [sq, mul_assoc] using hxC k) hε
  linarith

end SecondOrderNecessary

end Papers.arxiv_2404_17696
