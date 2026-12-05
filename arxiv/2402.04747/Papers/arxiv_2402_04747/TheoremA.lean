

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rubén Medina, Andrés Quilis, "Non-uniformly
   continuous nearest point maps", arXiv:2402.04747, https://arxiv.org/abs/2402.04747. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2402_04747.Main

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Main Results (`Theorem A`) and Errata Disproofs for Nearest Point Maps

This module completes the formalization of R. Medina and A. Quilis,
*Non-uniformly continuous nearest point maps*
(`Non_uniformly_continuous_NPM.tex`, lines 267–272 and 531–542),
supplying:

- **Compiling refutations of the two source discrepancies**:
  `Papers.arxiv_2402_04747.uniformContinuous_chebyshevProj_zero_singleton` and
  `not_exists_all_compact_convex_not_uniformContinuous` disprove the literal omission
  of nontriviality in Section 1 `\label{THEOREM_A}`;
  `Papers.arxiv_2402_04747.uniformContinuousOn_closedBall_segment_three_four` and
  `exists_nontrivial_compact_convex_uniformContinuousOn_unitBall` disprove the literal
  unit-ball restriction asserted in the post-main-theorem `Remark` (`lines 531–534`).
- **Two-part `Theorem A` (`\label{THEOREM_A}` and Section 3 Corollary)**:
  `exists_banach_lur_one_add_isomorphic` (every infinite-dimensional separable real
  Banach space admits a $(1 + \varepsilon)$-equivalent locally uniformly convex renorming on which
  every Chebyshev projection onto a nontrivial compact convex set is continuous and not uniformly
  continuous) and `Papers.arxiv_2402_04747.exists_banach_lur_not_uniformContinuous_chebyshevProj`.
- **Concrete infinite-dimensional witness**: `exists_mainTheorem_witness_lp_two`
  jointly witnesses all hypotheses and conclusions of Section 3's main theorem and repaired
  unit-ball non-uniform continuity on $\ell^2(\mathbb{N}; \mathbb{R})$.

## Main declarations

- `Papers.arxiv_2402_04747.uniformContinuous_chebyshevProj_zero_singleton`,
  `Papers.arxiv_2402_04747.not_exists_all_compact_convex_not_uniformContinuous`,
  `Papers.arxiv_2402_04747.uniformContinuousOn_closedBall_segment_three_four`,
  `exists_nontrivial_compact_convex_uniformContinuousOn_unitBall`: compiling source
  errata counterexamples.
- `Papers.arxiv_2402_04747.exists_banach_lur_one_add_isomorphic`,
  `exists_banach_lur_not_uniformContinuous_chebyshevProj`: faithful repaired main
  results matching `\label{THEOREM_A}` and Section 3's final corollary.
- `exists_mainTheorem_witness_lp_two`: concrete $\ell^2(\mathbb{N}; \mathbb{R})$
  intended-domain joint non-vacuity witness.

## Source correspondence

Source file: `Non_uniformly_continuous_NPM.tex`:
- `\label{THEOREM_A}` (`lines 267–272`) and Section 3 Corollary (`lines 538–542`):
  literally refuted without nontriviality by
  `not_exists_all_compact_convex_not_uniformContinuous`; repaired faithfully by
  `Papers.arxiv_2402_04747.exists_banach_lur_one_add_isomorphic` and
  `Papers.arxiv_2402_04747.exists_banach_lur_not_uniformContinuous_chebyshevProj`.
- `Remark` (`lines 531–534`): literally refuted by
  `Papers.arxiv_2402_04747.uniformContinuousOn_closedBall_segment_three_four` and
  `exists_nontrivial_compact_convex_uniformContinuousOn_unitBall` (repaired sharply in
  `Papers/arxiv_2402_04747/Main.lean` by
  `Papers.arxiv_2402_04747.not_uniformContinuousOn_closedBall_of_compact_convex` and
  `Papers.arxiv_2402_04747.not_uniformContinuousOn_unitBall_of_subset`).
-/

public section

open Bornology Filter Metric NormedSpace Set
open scoped ENNReal Topology

namespace Papers.arxiv_2402_04747

/-! ### Source Discrepancy Disproofs -/

section ErrataDisproofs

/-- For the compact convex singleton `{0}` in any real normed space `E`, the Chebyshev nearest point
map is constant and hence uniformly continuous. -/
theorem uniformContinuous_chebyshevProj_zero_singleton
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    let K : Set E := {0}
    ∃ hcheb : IsChebyshev K,
      IsCompact K ∧ Convex ℝ K ∧ Continuous (chebyshevProj hcheb) ∧
        UniformContinuous (chebyshevProj hcheb) :=
  ⟨isChebyshev_singleton (0 : E), isCompact_singleton, convex_singleton (0 : E),
    (uniformContinuous_chebyshevProj_singleton (0 : E)).continuous,
    uniformContinuous_chebyshevProj_singleton (0 : E)⟩

/-- **Erratum 1 Disproof (`\label{THEOREM_A}`, lines 267–272)**: no real normed space
(and hence in particular no locally uniformly convex separable Banach space) can make the Chebyshev
nearest point map fail uniform continuity onto every nonempty compact convex subset (since the
singleton `{0}` always yields a constant projection). -/
theorem not_exists_all_compact_convex_not_uniformContinuous
    (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    ¬ ∀ K : Set Y, IsCompact K → Convex ℝ K → K.Nonempty →
      ∃ hcheb : IsChebyshev K,
        Continuous (chebyshevProj hcheb) ∧ ¬ UniformContinuous (chebyshevProj hcheb) := by
  intro hall
  obtain ⟨hcheb, _, hnot⟩ :=
    hall ({0} : Set Y) isCompact_singleton (convex_singleton 0) ⟨0, rfl⟩
  have heq : chebyshevProj hcheb = fun _ : Y ↦ (0 : Y) := by
    ext x
    exact chebyshevProj_singleton hcheb x
  rw [heq] at hnot
  exact hnot uniformContinuous_const

/-- For any unit vector `u` in a real normed space `E`, the nontrivial compact convex segment
`[3 • u, 4 • u]` satisfies `chebyshevProj hcheb x = 3 • u` identically on `Metric.closedBall 0 1`,
and hence `chebyshevProj hcheb` is uniformly continuous on the closed unit ball. -/
theorem uniformContinuousOn_closedBall_segment_three_four
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} (hu : ‖u‖ = 1)
    (hcheb : IsChebyshev (segment ℝ ((3 : ℝ) • u) ((4 : ℝ) • u))) :
    IsCompact (segment ℝ ((3 : ℝ) • u) ((4 : ℝ) • u)) ∧
    Convex ℝ (segment ℝ ((3 : ℝ) • u) ((4 : ℝ) • u)) ∧
    (segment ℝ ((3 : ℝ) • u) ((4 : ℝ) • u)).Nontrivial ∧
    UniformContinuousOn (chebyshevProj hcheb) (Metric.closedBall 0 1) := by
  let K : Set E := segment ℝ ((3 : ℝ) • u) ((4 : ℝ) • u)
  have hcomp : IsCompact K := by
    dsimp only [K]
    rw [← convexHull_pair]
    exact ((Set.finite_singleton _).insert _).isCompact_convexHull ℝ
  have hconv : Convex ℝ K := convex_segment _ _
  have hnt : K.Nontrivial := by
    refine ⟨(3 : ℝ) • u, left_mem_segment ℝ _ _, (4 : ℝ) • u, right_mem_segment ℝ _ _,
      fun heq ↦ ?_⟩
    have h0 : (4 - 3 : ℝ) • u = 0 := by rw [sub_smul, heq, sub_self]
    have hn := congrArg norm h0
    rw [norm_smul, norm_zero, Real.norm_eq_abs, hu] at hn
    norm_num at hn
  have hconst : ∀ x ∈ Metric.closedBall (0 : E) 1, chebyshevProj hcheb x = (3 : ℝ) • u := by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx
    refine (chebyshevProj_eq_iff hcheb).mpr ?_
    rw [mem_metricProjSet_iff_forall_norm_sub_le ⟨_, left_mem_segment ℝ _ _⟩]
    refine ⟨left_mem_segment ℝ _ _, fun y hy ↦ ?_⟩
    rw [segment_eq_image] at hy
    obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hy
    let r : ℝ := 3 + θ
    have hr_pos : 0 < r := by linarith
    have hr0 : r ≠ 0 := hr_pos.ne'
    have hy_eq : (1 - θ) • ((3 : ℝ) • u) + θ • ((4 : ℝ) • u) = r • u := by
      dsimp only [r]; module
    dsimp only
    rw [hy_eq]
    have hnorm_y : ‖r • u‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, hu, mul_one]
    have htri_y : r ≤ ‖x - r • u‖ + ‖x‖ := by
      calc r = ‖r • u‖ := hnorm_y.symm
        _ = ‖(r • u - x) + x‖ := by rw [sub_add_cancel]
        _ ≤ ‖r • u - x‖ + ‖x‖ := norm_add_le _ _
        _ = ‖x - r • u‖ + ‖x‖ := by rw [norm_sub_rev]
    have hx_le : ‖x‖ ≤ ‖x - r • u‖ := by linarith
    have hid : x - (3 : ℝ) • u = (3 / r) • (x - r • u) + (θ / r) • x := by
      rw [smul_sub, smul_smul, div_mul_cancel₀ _ hr0, sub_add_eq_add_sub, ← add_smul,
        ← add_div, show (3 : ℝ) + θ = r from rfl, div_self hr0, one_smul]
    have h3r_nn : 0 ≤ 3 / r := by positivity
    have hθr_nn : 0 ≤ θ / r := by positivity
    calc ‖x - (3 : ℝ) • u‖
        = ‖(3 / r) • (x - r • u) + (θ / r) • x‖ := congrArg norm hid
      _ ≤ ‖(3 / r) • (x - r • u)‖ + ‖(θ / r) • x‖ := norm_add_le _ _
      _ = (3 / r) * ‖x - r • u‖ + (θ / r) * ‖x‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg h3r_nn, abs_of_nonneg hθr_nn]
      _ ≤ (3 / r) * ‖x - r • u‖ + (θ / r) * ‖x - r • u‖ := by
          gcongr
      _ = ((3 + θ) / r) * ‖x - r • u‖ := by ring
      _ = ‖x - r • u‖ := by rw [show (3 : ℝ) + θ = r from rfl, div_self hr0, one_mul]
  exact ⟨hcomp, hconv, hnt,
    (uniformContinuous_const (b := (3 : ℝ) • u)).uniformContinuousOn.congr fun x hx ↦
      (hconst x hx).symm⟩

/-- **Erratum 2 Disproof (`Remark`, lines 531–534)**: in the space `(X, \vertiii{\cdot}_\rho)` of
Section 3's main theorem, there exists a nontrivial compact convex set `K` (outside the unit ball)
whose Chebyshev nearest point map is uniformly continuous when restricted to the unit ball
`Metric.closedBall 0 1`. -/
theorem exists_nontrivial_compact_convex_uniformContinuousOn_unitBall
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] [IsLocallyUniformlyConvex X]
    (hinf : ¬ FiniteDimensional ℝ X) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) :
    let Y := (finalRenorm hinf hρ0 hρ).NormedSpace (isDefinite_finalRenorm hinf hρ0 hρ)
    ∃ (K : Set Y) (hcheb : IsChebyshev K),
      IsCompact K ∧ Convex ℝ K ∧ K.Nontrivial ∧
      UniformContinuousOn (chebyshevProj hcheb) (Metric.closedBall 0 1) := by
  intro Y
  have hlur : IsLocallyUniformlyConvex Y := isLocallyUniformlyConvex_finalRenorm hinf hρ0 hρ
  have : StrictConvexSpace ℝ Y := hlur.toStrictConvexSpace
  have hinfY : ¬ FiniteDimensional ℝ Y := not_finiteDimensional_finalRenorm hinf hρ0 hρ
  have hntY : Nontrivial Y := by
    by_contra hnot
    have hsub : Subsingleton Y := not_nontrivial_iff_subsingleton.mp hnot
    have hfin : Finite Y := Finite.of_subsingleton
    exact hinfY inferInstance
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : Y)
  let u : Y := ‖y₀‖⁻¹ • y₀
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy₀)]
  let K : Set Y := segment ℝ ((3 : ℝ) • u) ((4 : ℝ) • u)
  have hcomp : IsCompact K := by
    dsimp only [K]
    rw [← convexHull_pair]
    exact ((Set.finite_singleton _).insert _).isCompact_convexHull ℝ
  have hcheb : IsChebyshev K :=
    isChebyshev_of_isCompact_of_convex hcomp (convex_segment _ _) ⟨_, left_mem_segment ℝ _ _⟩
  obtain ⟨_, hconv, hnt, huc⟩ := uniformContinuousOn_closedBall_segment_three_four hu hcheb
  exact ⟨K, hcheb, hcomp, hconv, hnt, huc⟩

end ErrataDisproofs

/-! ### Section 1 `Theorem A` and Section 3 Final Corollary -/

section TheoremA

private lemma transfer_chebyshevProj_not_uniformContinuous
    {Y₀ Y₁ : Type*} [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [StrictConvexSpace ℝ Y₀]
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    (e : Y₀ ≃ₗᵢ[ℝ] Y₁)
    (hmain₁ : ∀ K₁ : Set Y₁, IsCompact K₁ → Convex ℝ K₁ → K₁.Nontrivial →
      ∃ hcheb₁ : IsChebyshev K₁,
        Continuous (chebyshevProj hcheb₁) ∧ ¬ UniformContinuous (chebyshevProj hcheb₁))
    {K : Set Y₀} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_nt : K.Nontrivial) :
    ∃ hcheb : IsChebyshev K,
      Continuous (chebyshevProj hcheb) ∧ ¬ UniformContinuous (chebyshevProj hcheb) := by
  have hcheb : IsChebyshev K :=
    isChebyshev_of_isCompact_of_convex hK_comp hK_conv hK_nt.nonempty
  refine ⟨hcheb, hcheb.continuous_chebyshevProj_of_isCompact hK_comp, fun huc ↦ ?_⟩
  let K₁ : Set Y₁ := e '' K
  have hK₁_comp : IsCompact K₁ := hK_comp.image e.continuous
  have hK₁_conv : Convex ℝ K₁ := hK_conv.linear_image e.toLinearMap
  have hK₁_nt : K₁.Nontrivial := hK_nt.image e.injective
  obtain ⟨hcheb₁, _, hnot₁⟩ := hmain₁ K₁ hK₁_comp hK₁_conv hK₁_nt
  have hproj_eq : ∀ z : Y₁, chebyshevProj hcheb₁ z = e (chebyshevProj hcheb (e.symm z)) := by
    intro z
    have hmem : e (chebyshevProj hcheb (e.symm z)) ∈ metricProjSet K₁ z := by
      rw [mem_metricProjSet_iff_forall_dist_le ⟨e (chebyshevProj hcheb (e.symm z)),
        Set.mem_image_of_mem e (chebyshevProj_mem hcheb _)⟩]
      refine ⟨Set.mem_image_of_mem e (chebyshevProj_mem hcheb _), ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      calc dist z (e (chebyshevProj hcheb (e.symm z)))
          = dist (e (e.symm z)) (e (chebyshevProj hcheb (e.symm z))) := by
              rw [e.apply_symm_apply]
        _ = dist (e.symm z) (chebyshevProj hcheb (e.symm z)) := e.isometry.dist_eq _ _
        _ ≤ dist (e.symm z) y := dist_chebyshevProj_le hcheb (e.symm z) hy
        _ = dist (e (e.symm z)) (e y) := (e.isometry.dist_eq _ _).symm
        _ = dist z (e y) := by rw [e.apply_symm_apply]
    exact (chebyshevProj_eq_iff hcheb₁).mpr hmem
  have hfun_eq : chebyshevProj hcheb₁ = fun z : Y₁ ↦ e (chebyshevProj hcheb (e.symm z)) :=
    funext hproj_eq
  rw [hfun_eq] at hnot₁
  exact hnot₁ ((e.isometry.uniformContinuous.comp huc).comp e.symm.isometry.uniformContinuous)

/-- **Theorem A (Part 2) and Section 3 Final Corollary** (`\label{THEOREM_A}`, `lines 271–272`
and `538–542`): every infinite-dimensional separable real Banach space `X` admits, for every
`ε > 0`, an equivalent locally uniformly convex separable Banach norm `N` within factor `1 + ε`
(so `‖T‖ * ‖T⁻¹‖ ≤ 1 + ε` and `TauCeti.banachMazurDist ℝ X (N.NormedSpace hN) ≤ 1 + ε`) in which
the Chebyshev nearest point map onto every nontrivial compact convex subset is continuous and not
uniformly continuous. -/
theorem exists_banach_lur_one_add_isomorphic
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (hinf : ¬ FiniteDimensional ℝ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : Seminorm ℝ X) (hN : N.IsDefinite) (T : X ≃L[ℝ] N.NormedSpace hN),
      (∀ x : X, ‖x‖ ≤ N x ∧ N x ≤ (1 + ε) * ‖x‖) ∧
      CompleteSpace (N.NormedSpace hN) ∧
      TopologicalSpace.SeparableSpace (N.NormedSpace hN) ∧
      IsLocallyUniformlyConvex (N.NormedSpace hN) ∧
      ¬ FiniteDimensional ℝ (N.NormedSpace hN) ∧
      ‖(T : X →L[ℝ] N.NormedSpace hN)‖ *
        ‖(T.symm : N.NormedSpace hN →L[ℝ] X)‖ ≤ 1 + ε ∧
      TauCeti.banachMazurDist ℝ X (N.NormedSpace hN) ≤ 1 + ε ∧
      ∀ K : Set (N.NormedSpace hN), IsCompact K → Convex ℝ K → K.Nontrivial →
        ∃ hcheb : IsChebyshev K,
          Continuous (chebyshevProj hcheb) ∧ ¬ UniformContinuous (chebyshevProj hcheb) := by
  let s : ℝ := Real.sqrt (1 + ε)
  have h1ε_pos : 0 < 1 + ε := by linarith
  have hs_sq : s * s = 1 + ε := Real.mul_self_sqrt h1ε_pos.le
  have hs_gt : 1 < s := by
    nlinarith [Real.sqrt_nonneg (1 + ε)]
  have hs_pos : 0 < s := by linarith
  have hδ₁ : 0 < s - 1 := sub_pos.mpr hs_gt
  obtain ⟨N₁, hN₁, T₁, _, hcomp₁, hsep₁, hlur₁, hfd₁, hT₁_le, hT₁_symm_le, _, _⟩ :=
    exists_isLocallyUniformlyConvex_continuousLinearEquiv (E := X) hδ₁
  let X₁ := N₁.NormedSpace hN₁
  have hinf₁ : ¬ FiniteDimensional ℝ X₁ := fun h ↦ hinf (hfd₁.mp h)
  let ρ : ℝ := min (1 / 8) (1 - s⁻¹)
  have hsinv_lt : s⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs_gt
  have hρ0 : 0 < ρ := lt_min (by norm_num) (sub_pos.mpr hsinv_lt)
  have hρ : ρ < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have h1ρ_le : (1 - ρ)⁻¹ ≤ s := by
    have hρ_le : ρ ≤ 1 - s⁻¹ := min_le_right _ _
    have hs_inv_le : s⁻¹ ≤ 1 - ρ := by linarith
    have hinv := inv_anti₀ (inv_pos.mpr hs_pos) hs_inv_le
    rwa [inv_inv] at hinv
  let F := finalRenorm hinf₁ hρ0 hρ
  let hF := isDefinite_finalRenorm hinf₁ hρ0 hρ
  let Y₁ := F.NormedSpace hF
  let c : ℝ := 1 - ρ / 8
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  let N : Seminorm ℝ X := (F.comp T₁.toLinearMap).comp (c • LinearMap.id)
  have hN_eq : ∀ x : X, N x = c * F (T₁ x) := fun x ↦ by
    change F (T₁ (c • x)) = c * F (T₁ x)
    rw [T₁.map_smul, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hc_pos]
  have hN_bds : ∀ x : X, ‖x‖ ≤ N x ∧ N x ≤ (1 + ε) * ‖x‖ := by
    intro x
    have hx_le_T₁ : ‖x‖ ≤ ‖T₁ x‖ := calc
      ‖x‖ = ‖T₁.symm (T₁ x)‖ := by rw [T₁.symm_apply_apply]
      _ ≤ ‖(T₁.symm : X₁ →L[ℝ] X)‖ * ‖T₁ x‖ := (T₁.symm : X₁ →L[ℝ] X).le_opNorm (T₁ x)
      _ ≤ 1 * ‖T₁ x‖ := mul_le_mul_of_nonneg_right hT₁_symm_le (norm_nonneg _)
      _ = ‖T₁ x‖ := one_mul _
    have hT₁_le_x : ‖T₁ x‖ ≤ s * ‖x‖ := calc
      ‖T₁ x‖ ≤ ‖(T₁ : X →L[ℝ] X₁)‖ * ‖x‖ := (T₁ : X →L[ℝ] X₁).le_opNorm x
      _ ≤ (1 + (s - 1)) * ‖x‖ := mul_le_mul_of_nonneg_right hT₁_le (norm_nonneg _)
      _ = s * ‖x‖ := by ring
    have hF_bds := finalRenorm_bounds hinf₁ hρ0 hρ (T₁ x)
    rw [hN_eq x]
    constructor
    · have hc_low : ‖T₁ x‖ ≤ c * F (T₁ x) := by
        have hmul := mul_le_mul_of_nonneg_left hF_bds.1 hc_pos.le
        have hcc : c * (c⁻¹ * ‖T₁ x‖) = ‖T₁ x‖ := by
          rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
        exact hcc.symm.trans_le hmul
      exact hx_le_T₁.trans hc_low
    · have h1_high : c * F (T₁ x) ≤ (1 - ρ)⁻¹ * ‖T₁ x‖ := by
        have hmul := mul_le_mul_of_nonneg_left hF_bds.2 hc_pos.le
        have hcc : c * (c⁻¹ * (1 - ρ)⁻¹ * ‖T₁ x‖) = (1 - ρ)⁻¹ * ‖T₁ x‖ := by
          have hc' : c * c⁻¹ = 1 := mul_inv_cancel₀ hc_pos.ne'
          calc c * (c⁻¹ * (1 - ρ)⁻¹ * ‖T₁ x‖)
              = (c * c⁻¹) * ((1 - ρ)⁻¹ * ‖T₁ x‖) := by ring
            _ = (1 - ρ)⁻¹ * ‖T₁ x‖ := by rw [hc', one_mul]
        exact hmul.trans_eq hcc
      calc c * F (T₁ x)
          ≤ (1 - ρ)⁻¹ * ‖T₁ x‖ := h1_high
        _ ≤ s * (s * ‖x‖) := mul_le_mul h1ρ_le hT₁_le_x (norm_nonneg _) hs_pos.le
        _ = (1 + ε) * ‖x‖ := by rw [← mul_assoc, hs_sq]
  have hN_eqNorm : N.IsEquivalentToNorm := ⟨1, 1 + ε, one_pos, h1ε_pos, fun x ↦ by
    simpa only [one_mul] using hN_bds x⟩
  have hN : N.IsDefinite := hN_eqNorm.isDefinite
  have hb' : ∀ x : X, 1 * ‖x‖ ≤ N x ∧ N x ≤ (1 + ε) * ‖x‖ :=
    fun x ↦ ⟨by simpa only [one_mul] using (hN_bds x).1, (hN_bds x).2⟩
  let T : X ≃L[ℝ] N.NormedSpace hN :=
    Seminorm.NormedSpace.continuousLinearEquivOfBounds N hN one_pos hb'
  have hprod_le : ‖(T : X →L[ℝ] N.NormedSpace hN)‖ *
      ‖(T.symm : N.NormedSpace hN →L[ℝ] X)‖ ≤ 1 + ε := by
    simpa only [div_one] using
      Seminorm.NormedSpace.norm_mul_norm_symm_continuousLinearEquivOfBounds_le
        N hN one_pos h1ε_pos.le hb'
  have hbm_le : TauCeti.banachMazurDist ℝ X (N.NormedSpace hN) ≤ 1 + ε := by
    simpa only [div_one] using
      Seminorm.NormedSpace.banachMazurDist_le_of_bounds N hN one_pos h1ε_pos.le hb'
  let e : N.NormedSpace hN ≃ₗᵢ[ℝ] Y₁ :=
    { toFun := fun y ↦ Seminorm.NormedSpace.toSeminorm F hF (c • T₁ y.ofSeminorm)
      invFun := fun z ↦ Seminorm.NormedSpace.toSeminorm N hN (T₁.symm (c⁻¹ • z.ofSeminorm))
      left_inv := fun y ↦ by
        apply Seminorm.NormedSpace.ext
        change T₁.symm (c⁻¹ • (c • T₁ y.ofSeminorm)) = y.ofSeminorm
        rw [smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul, T₁.symm_apply_apply]
      right_inv := fun z ↦ by
        apply Seminorm.NormedSpace.ext
        change c • T₁ (T₁.symm (c⁻¹ • z.ofSeminorm)) = z.ofSeminorm
        rw [T₁.apply_symm_apply, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
      map_add' := fun y₁ y₂ ↦ by
        apply Seminorm.NormedSpace.ext
        change c • T₁ (y₁.ofSeminorm + y₂.ofSeminorm) =
          c • T₁ y₁.ofSeminorm + c • T₁ y₂.ofSeminorm
        rw [T₁.map_add, smul_add]
      map_smul' := fun r y ↦ by
        apply Seminorm.NormedSpace.ext
        change c • T₁ (r • y.ofSeminorm) = r • (c • T₁ y.ofSeminorm)
        rw [T₁.map_smul, smul_comm]
      norm_map' := fun y ↦ by
        change F (c • T₁ y.ofSeminorm) = N y.ofSeminorm
        rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hc_pos, hN_eq] }
  have hlur₁_Y : IsLocallyUniformlyConvex Y₁ := isLocallyUniformlyConvex_finalRenorm hinf₁ hρ0 hρ
  have hlurN : IsLocallyUniformlyConvex (N.NormedSpace hN) :=
    e.isLocallyUniformlyConvex_iff.mpr hlur₁_Y
  have : StrictConvexSpace ℝ (N.NormedSpace hN) := hlurN.toStrictConvexSpace
  have hmain₁ := (mainTheorem_finalRenorm hinf₁ hρ0 hρ).2.2.2.2.2.2.2
  refine ⟨N, hN, T, hN_bds, Seminorm.NormedSpace.completeSpace hN hN_eqNorm,
    Seminorm.NormedSpace.separableSpace hN hN_eqNorm, hlurN,
    Seminorm.NormedSpace.finiteDimensional_iff.not.mpr hinf, hprod_le, hbm_le,
    fun K hKc hKconv hKnt ↦ transfer_chebyshevProj_not_uniformContinuous e hmain₁ hKc hKconv hKnt⟩

private lemma lp_two_separable : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
  lp.separableSpace (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)

private lemma lp_two_not_finiteDimensional :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfin
  have hli : LinearIndependent ℝ (fun i : ℕ ↦ lp.single (2 : ℝ≥0∞) i (1 : ℝ)) :=
    lp.linearIndependent_single_one
  have hle := hli.cardinal_lift_le_rank
  rw [Cardinal.mk_nat, Cardinal.lift_aleph0] at hle
  have hlt := Cardinal.lift_lt.mpr (Module.rank_lt_aleph0 ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
  rw [Cardinal.lift_aleph0] at hlt
  exact (hle.trans_lt hlt).false

/-- **Theorem A (Part 1, repaired)** (`\label{THEOREM_A}`, `lines 269–270`): there exists a
complete, separable, locally uniformly convex infinite-dimensional real Banach space (namely an
equivalent renorming of $\ell^2(\mathbb{N}; \mathbb{R})$) in which the Chebyshev nearest point map
onto every nontrivial compact convex subset is continuous and fails to be uniformly continuous. -/
theorem exists_banach_lur_not_uniformContinuous_chebyshevProj :
    ∃ (N : Seminorm ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (hN : N.IsDefinite),
      CompleteSpace (N.NormedSpace hN) ∧
      TopologicalSpace.SeparableSpace (N.NormedSpace hN) ∧
      IsLocallyUniformlyConvex (N.NormedSpace hN) ∧
      ¬ FiniteDimensional ℝ (N.NormedSpace hN) ∧
      ∀ K : Set (N.NormedSpace hN), IsCompact K → Convex ℝ K → K.Nontrivial →
        ∃ hcheb : IsChebyshev K,
          Continuous (chebyshevProj hcheb) ∧ ¬ UniformContinuous (chebyshevProj hcheb) := by
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := lp_two_separable
  have hinf := lp_two_not_finiteDimensional
  have hρ0 : (0 : ℝ) < 1 / 8 := by norm_num
  have hρ : (1 / 8 : ℝ) < 1 / 4 := by norm_num
  obtain ⟨hcomp, hsep, hlur, hinfY, _, _, _, hproj⟩ := mainTheorem_finalRenorm hinf hρ0 hρ
  exact ⟨finalRenorm hinf hρ0 hρ, isDefinite_finalRenorm hinf hρ0 hρ,
    hcomp, hsep, hlur, hinfY, hproj⟩

end TheoremA

/-! ### Concrete Infinite-Dimensional Witness on $\ell^2(\mathbb{N}; \mathbb{R})$ -/

section InfiniteDimensionalWitness

/-- Joint intended-domain non-vacuity witness on the infinite-dimensional separable Hilbert space
$\ell^2(\mathbb{N}; \mathbb{R})$ (`\label{Th:Main_Theorem}` and repaired `Remark`): for
$\rho = 1 / 8$, `NormedSpace.finalRenorm` produces a locally uniformly convex separable Banach space
$(1 - \rho)^{-1}$-isomorphic to $\ell^2(\mathbb{N}; \mathbb{R})$ together with a nontrivial compact
convex segment $K \subseteq \frac{1}{4} B$ whose Chebyshev nearest point map is continuous yet not
uniformly continuous even when restricted to the unit ball `Metric.closedBall 0 1`. -/
theorem exists_mainTheorem_witness_lp_two :
    ∃ (ρ : ℝ) (N : Seminorm ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (hN : N.IsDefinite),
      0 < ρ ∧ ρ < 1 / 4 ∧
      (∀ x : lp (fun _ : ℕ ↦ ℝ) 2,
        (1 - ρ / 8)⁻¹ * ‖x‖ ≤ N x ∧ N x ≤ (1 - ρ / 8)⁻¹ * (1 - ρ)⁻¹ * ‖x‖) ∧
      CompleteSpace (N.NormedSpace hN) ∧
      TopologicalSpace.SeparableSpace (N.NormedSpace hN) ∧
      IsLocallyUniformlyConvex (N.NormedSpace hN) ∧
      ¬ FiniteDimensional ℝ (N.NormedSpace hN) ∧
      TauCeti.banachMazurDist ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (N.NormedSpace hN) ≤ (1 - ρ)⁻¹ ∧
      ∃ (K : Set (N.NormedSpace hN)) (hcheb : IsChebyshev K),
        IsCompact K ∧ Convex ℝ K ∧ K.Nontrivial ∧ K ⊆ Metric.closedBall 0 1 ∧
        Continuous (chebyshevProj hcheb) ∧
        ¬ UniformContinuousOn (chebyshevProj hcheb) (Metric.closedBall 0 1) ∧
        ¬ UniformContinuous (chebyshevProj hcheb) := by
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := lp_two_separable
  have hinf := lp_two_not_finiteDimensional
  let ρ : ℝ := 1 / 8
  have hρ0 : 0 < ρ := by norm_num [ρ]
  have hρ : ρ < 1 / 4 := by norm_num [ρ]
  let N := finalRenorm hinf hρ0 hρ
  let hN := isDefinite_finalRenorm hinf hρ0 hρ
  obtain ⟨hcomp, hsep, hlur, hinfY, hbds, _, hbm, _⟩ := mainTheorem_finalRenorm hinf hρ0 hρ
  have : StrictConvexSpace ℝ (N.NormedSpace hN) := hlur.toStrictConvexSpace
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let u₀ : N.NormedSpace hN := Seminorm.NormedSpace.toSeminorm N hN ((1 / 8 : ℝ) • e₀)
  let K : Set (N.NormedSpace hN) := segment ℝ (-u₀) u₀
  have hK_comp : IsCompact K := by
    dsimp only [K]
    rw [← convexHull_pair]
    exact ((Set.finite_singleton _).insert _).isCompact_convexHull ℝ
  have hK_conv : Convex ℝ K := convex_segment _ _
  have hu₀_ne : -u₀ ≠ u₀ := fun heq ↦ by
    have h2 : (2 : ℝ) • u₀ = 0 := calc
      (2 : ℝ) • u₀ = u₀ + u₀ := two_smul ℝ u₀
      _ = -u₀ + u₀ := by nth_rw 1 [heq]
      _ = 0 := neg_add_cancel u₀
    have h0 : u₀ = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
    have heq0 : ((1 / 8 : ℝ) • e₀) = 0 := congrArg Seminorm.NormedSpace.ofSeminorm h0
    have hn := congrArg norm heq0
    rw [norm_smul, Real.norm_eq_abs, he₀, norm_zero, mul_one] at hn
    norm_num at hn
  have hK_nt : K.Nontrivial :=
    ⟨-u₀, left_mem_segment ℝ _ _, u₀, right_mem_segment ℝ _ _, hu₀_ne⟩
  have hu₀_norm : ‖u₀‖ ≤ 1 / 4 := by
    change N ((1 / 8 : ℝ) • e₀) ≤ 1 / 4
    calc N ((1 / 8 : ℝ) • e₀)
        ≤ (1 - ρ / 8)⁻¹ * (1 - ρ)⁻¹ * ‖(1 / 8 : ℝ) • e₀‖ := (hbds _).2
      _ = (1 - ρ / 8)⁻¹ * (1 - ρ)⁻¹ * (1 / 8) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), he₀, mul_one]
      _ ≤ 1 / 4 := by norm_num [ρ]
  have hK_sub4 : K ⊆ Metric.closedBall 0 (1 / 4) :=
    (convex_closedBall 0 (1 / 4)).segment_subset
      (mem_closedBall_zero_iff.mpr (by rwa [norm_neg])) (mem_closedBall_zero_iff.mpr hu₀_norm)
  have hK_sub1 : K ⊆ Metric.closedBall 0 1 :=
    hK_sub4.trans (Metric.closedBall_subset_closedBall (by norm_num))
  have hcheb : IsChebyshev K :=
    isChebyshev_of_isCompact_of_convex hK_comp hK_conv hK_nt.nonempty
  have hnot_uc_ball : ¬ UniformContinuousOn (chebyshevProj hcheb) (Metric.closedBall 0 1) :=
    not_uniformContinuousOn_unitBall_of_subset hinf hρ0 hρ hK_comp hK_conv hK_nt hK_sub4 hcheb
  have hnot_uc : ¬ UniformContinuous (chebyshevProj hcheb) :=
    fun huc ↦ hnot_uc_ball huc.uniformContinuousOn
  exact ⟨ρ, N, hN, hρ0, hρ, hbds, hcomp, hsep, hlur, hinfY, hbm,
    K, hcheb, hK_comp, hK_conv, hK_nt, hK_sub1,
    hcheb.continuous_chebyshevProj_of_isCompact hK_comp, hnot_uc_ball, hnot_uc⟩

end InfiniteDimensionalWitness

end Papers.arxiv_2402_04747
