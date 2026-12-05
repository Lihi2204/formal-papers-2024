module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosenjit Bose, Jean-Lou De Carufel, Anil
   Maheshwari, Karthik Murali, "On 1-Planar Graphs with Bounded Cop-Number", arXiv:2409.16279,
   https://arxiv.org/abs/2409.16279, DOI: https://doi.org/10.1016/j.tcs.2025.115160. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarFaces
public import Papers.arxiv_2409_16279.Defs
public import Papers.arxiv_2409_16279.Planarisation

import PaperLib.Topology.Path.Arc
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Crossing-Ball Shrinking, Crossing Deletion, and Induced Planarisations

Provides three structural operations on the planarised 1-plane graph carrier
`PlanarizedOnePlane G`, all proved under standard Lean axioms:

1. **Simultaneous crossing-ball shrinking and radial straightening (`addUncrossedEdge`)**:
   inserting an uncrossed edge arc `γ_ab` disjoint on `(0, 1)` from `planarDrawingSet P.pGraph
   P.ν P.γ` while simultaneously shrinking every crossing's isolating ball to avoid `Set.range
   γ_ab` and other shrunk balls, radially straightening each incident half-edge inside its shrunk
   ball, and transferring alternating cyclic separation (`TauCeti.CurveSeparates`) from the outer
   sphere to the inner sphere via `TauCeti.IsJordanCurve.exists_disjoint_path_of_not_curveSeparates`
   and `TauCeti.IsJordanCurve.range_inter_nonempty_of_curveSeparates_filledHull`.
2. **Deleting a set of crossings (`graphDeleteCrossings`, `planarizedDeleteCrossings`)**:
   dropping one crossed edge from every crossing `c ∉ keep` and uncrossing the remaining edge
   through the former dummy vertex while preserving `HasAllKiteEdges` on kept crossings.
3. **Induced subgraph restriction (`PlanarizedOnePlane.induce`)**:
   restricting a planarised 1-plane graph to an induced subgraph `G.induce T` by keeping crossings
   with all four endpoints in `T`, uncrossing crossings with a single crossed edge inside `T`, and
   dropping the rest, while preserving `HasAllKiteEdges`.

## Main declarations

- `addUncrossedGraph`, `exists_addUncrossed_drawing`, `addUncrossedEdge`, `addUncrossedEdge_C`,
  `addUncrossedEdge_quad`, `addUncrossedEdge_ν`, `addUncrossedEdge_pGraph_adj_inl_iff`,
  `addUncrossedEdge_hasKiteEdge_of_hasKiteEdge`, `addUncrossedEdge_hasKiteEdge_self`.
- `restrictPlanarizedGraph`, `exists_restrictPlanarized_drawing`, `graphDeleteCrossings`,
  `graphDeleteCrossings_le`, `graphDeleteCrossings_deleted_adj`, `planarizedDeleteCrossings`,
  `planarizedDeleteCrossings_hasAllKiteEdges`.
- `PlanarizedOnePlane.induce`, `PlanarizedOnePlane.induce_hasAllKiteEdges`.
-/

@[expose] public section

namespace Papers.arxiv_2409_16279

open Complex Function Set Topology
open SimpleGraph (IsPlanarDrawing isPlanarDrawing_iff planarDrawingSet mem_planarDrawingSet_iff)
open scoped unitInterval

universe u

/-! ### 1. Simultaneous Crossing-Ball Shrinking and Radial Straightening -/

section BallShrinking

private lemma trans_injective_of_inter_eq_singleton {x y z : ℂ}
    {γ₁ : _root_.Path x y} {γ₂ : _root_.Path y z}
    (hγ₁ : Injective γ₁) (hγ₂ : Injective γ₂) (hinter : range γ₁ ∩ range γ₂ = {y}) :
    Injective (γ₁.trans γ₂) := by
  intro s t hst
  rw [_root_.Path.trans_apply, _root_.Path.trans_apply] at hst
  split_ifs at hst with hs ht ht
  · exact Subtype.ext (by have h := congrArg Subtype.val (hγ₁ hst); linarith)
  · have hm : γ₁ ⟨2 * (s : ℝ), _⟩ = y :=
      mem_singleton_iff.mp (hinter.subset ⟨mem_range_self _, ⟨_, hst.symm⟩⟩)
    have hs1 : 2 * (s : ℝ) = 1 := congrArg Subtype.val (hγ₁ (hm.trans γ₁.target.symm))
    have ht0 : 2 * (t : ℝ) - 1 = 0 :=
      congrArg Subtype.val (hγ₂ ((hst.symm.trans hm).trans γ₂.source.symm))
    exact Subtype.ext (by linarith)
  · have hm : γ₁ ⟨2 * (t : ℝ), _⟩ = y :=
      mem_singleton_iff.mp (hinter.subset ⟨mem_range_self _, ⟨_, hst⟩⟩)
    have ht1 : 2 * (t : ℝ) = 1 := congrArg Subtype.val (hγ₁ (hm.trans γ₁.target.symm))
    have hs0 : 2 * (s : ℝ) - 1 = 0 :=
      congrArg Subtype.val (hγ₂ ((hst.trans hm).trans γ₂.source.symm))
    exact Subtype.ext (by linarith)
  · exact Subtype.ext (by have h := congrArg Subtype.val (hγ₂ hst); linarith)

private lemma path_symm_image_Ioo {x y : ℂ} (α : _root_.Path x y) :
    α.symm '' Ioo (0 : I) 1 = α '' Ioo (0 : I) 1 := by
  ext z; simp only [mem_image, mem_Ioo, _root_.Path.symm_apply]
  exact ⟨fun ⟨t, ⟨h0, h1⟩, ht⟩ ↦ ⟨σ t, ⟨unitInterval.symm_one ▸ unitInterval.strictAnti_symm h1,
      unitInterval.symm_zero ▸ unitInterval.strictAnti_symm h0⟩, ht⟩,
    fun ⟨t, ⟨h0, h1⟩, ht⟩ ↦ ⟨σ t, ⟨unitInterval.symm_one ▸ unitInterval.strictAnti_symm h1,
      unitInterval.symm_zero ▸ unitInterval.strictAnti_symm h0⟩, by simpa using ht⟩⟩

private lemma segment_sub_left (z p : ℂ) (s : I) :
    _root_.Path.segment z p s - z = (s : ℝ) • (p - z) := by
  rw [_root_.Path.segment_apply, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
    add_sub_cancel_right]

private lemma dist_segment_left (z p : ℂ) (s : I) :
    dist (_root_.Path.segment z p s) z = (s : ℝ) * dist p z := by
  rw [dist_eq_norm, dist_eq_norm, segment_sub_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (unitInterval.nonneg s)]

private lemma range_segment_subset_closedBall {z p : ℂ} {ρ : ℝ} (hp : p ∈ Metric.sphere z ρ) :
    range (_root_.Path.segment z p) ⊆ Metric.closedBall z ρ := by
  rintro _ ⟨s, rfl⟩
  rw [Metric.mem_closedBall, dist_segment_left, Metric.mem_sphere.mp hp]
  have hρ : 0 ≤ ρ := by rw [← Metric.mem_sphere.mp hp]; exact dist_nonneg
  nlinarith [unitInterval.le_one s]

private lemma segment_Ioc_disjoint_of_ne_sphere {z p q : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hp : p ∈ Metric.sphere z ρ) (hq : q ∈ Metric.sphere z ρ) (hne : p ≠ q) :
    Disjoint (_root_.Path.segment z p '' Ioc (0 : I) 1)
      (_root_.Path.segment z q '' Ioc (0 : I) 1) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨s, hs, rfl⟩ ⟨t, -, hst⟩
  have hdist := congrArg (fun w ↦ dist w z) hst
  rw [dist_segment_left, dist_segment_left, Metric.mem_sphere.mp hp,
    Metric.mem_sphere.mp hq] at hdist
  have hst_val : (t : ℝ) = (s : ℝ) := mul_right_cancel₀ hρ.ne' hdist
  have hsub := congrArg (fun w ↦ w - z) hst
  rw [segment_sub_left, segment_sub_left, hst_val] at hsub
  have hs_pos : (0 : ℝ) < s := hs.1
  exact hne (sub_left_injective (smul_right_injective ℂ hs_pos.ne' hsub).symm)

private lemma exists_lastExit_param {z y : ℂ} {ε ρ : ℝ} {e : _root_.Path z y} {t_w : I}
    (hρ_pos : 0 < ρ) (hρε : ρ < ε) (hex : ExitsBallAt z ε e t_w) :
    ∃ τ : I, 0 < τ ∧ τ < t_w ∧ e τ ∈ Metric.sphere z ρ ∧
      ∀ t : I, τ < t → e t ∉ Metric.closedBall z ρ := by
  let S₀ : Set I := {t : I | e t ∈ Metric.closedBall z ρ}
  let S : Set ℝ := Subtype.val '' S₀
  have hS_cpt : IsCompact S :=
    (Metric.isClosed_closedBall.preimage e.continuous).isCompact.image continuous_subtype_val
  have h0_mem : (0 : I) ∈ S₀ := by
    change e 0 ∈ Metric.closedBall z ρ; rw [e.source]; exact Metric.mem_closedBall_self hρ_pos.le
  obtain ⟨τ, hτ_mem, hτ_eq⟩ := hS_cpt.sSup_mem ⟨0, 0, h0_mem, rfl⟩
  have hS_bdd : BddAbove S := hS_cpt.bddAbove
  have hout : ∀ t : I, τ < t → e t ∉ Metric.closedBall z ρ := fun t ht hmem ↦
    not_lt_of_ge (show (t : ℝ) ≤ (τ : ℝ) from hτ_eq.symm ▸ le_csSup hS_bdd ⟨t, hmem, rfl⟩) ht
  have hτ_lt : τ < t_w := by
    by_contra hle
    rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hgt
    · linarith [Metric.mem_closedBall.mp hτ_mem, Metric.mem_sphere.mp hex.2.1]
    · exact hex.2.2.2 τ hgt (Metric.closedBall_subset_closedBall hρε.le hτ_mem)
  have hτ_pos : 0 < τ := by
    have hnhds : e ⁻¹' Metric.ball z ρ ∈ 𝓝 (0 : I) :=
      e.continuous.continuousAt.preimage_mem_nhds
        (by rw [e.source]; exact Metric.ball_mem_nhds z hρ_pos)
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
    let r : ℝ := min (δ / 2) (1 / 2)
    have hr_pos : 0 < r := lt_min (by linarith) (by norm_num)
    let s : I := ⟨r, hr_pos.le, (min_le_right _ _).trans (by norm_num)⟩
    have hs_ball : s ∈ Metric.ball (0 : I) δ := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, show ((0 : I) : ℝ) = 0 from rfl,
        sub_zero, abs_of_pos hr_pos]
      exact (min_le_left _ _).trans_lt (by linarith)
    exact lt_of_lt_of_le hr_pos
      (hτ_eq.symm ▸ le_csSup hS_bdd ⟨s, Metric.ball_subset_closedBall (hδ_sub hs_ball), rfl⟩)
  have hτ_sph : e τ ∈ Metric.sphere z ρ := by
    rw [Metric.mem_sphere]
    refine le_antisymm (Metric.mem_closedBall.mp hτ_mem) ?_
    by_contra hlt; push Not at hlt
    have hnhds : e ⁻¹' Metric.ball z ρ ∈ 𝓝 τ :=
      e.continuous.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hlt)
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
    have hτ1 : (τ : ℝ) < 1 := hτ_lt.trans hex.1.2
    let step : ℝ := min (δ / 2) ((1 - (τ : ℝ)) / 2)
    have hstep_pos : 0 < step := lt_min (by linarith) (by linarith)
    let s : I := ⟨(τ : ℝ) + step, by linarith [unitInterval.nonneg τ],
      by linarith [min_le_right (δ / 2) ((1 - (τ : ℝ)) / 2)]⟩
    have hs_ball : s ∈ Metric.ball τ δ := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      simp only [s, add_sub_cancel_left, abs_of_pos hstep_pos]
      exact (min_le_left _ _).trans_lt (by linarith)
    exact hout s (Subtype.mk_lt_mk.mpr (by linarith))
      (Metric.ball_subset_closedBall (hδ_sub hs_ball))
  exact ⟨τ, hτ_pos, hτ_lt, hτ_sph, hout⟩

private noncomputable def radialStraighten {z y : ℂ} (e : _root_.Path z y) (τ : I) :
    _root_.Path z y :=
  (_root_.Path.segment z (e τ)).trans ((e.subpath τ 1).cast rfl e.target.symm)

private lemma radialStraighten_injective {z y : ℂ} {ρ : ℝ} {e : _root_.Path z y} {τ : I}
    (hρ : 0 < ρ) (he : Injective e) (hτ1 : τ < 1) (hsph : e τ ∈ Metric.sphere z ρ)
    (hout : ∀ t : I, τ < t → e t ∉ Metric.closedBall z ρ) :
    Injective (radialStraighten e τ) := by
  have hne : z ≠ e τ := fun h ↦ by
    have := Metric.mem_sphere.mp hsph; rw [← h, dist_self] at this; linarith
  refine trans_injective_of_inter_eq_singleton (_root_.Path.segment_injective_of_ne hne)
    ((_root_.Path.injective_subpath_iff he τ 1).mpr hτ1.ne) ?_
  refine Subset.antisymm (fun w ⟨hw1, hw2⟩ ↦ ?_) ?_
  · have hw_ball : w ∈ Metric.closedBall z ρ := range_segment_subset_closedBall hsph hw1
    change w ∈ range (e.subpath τ 1) at hw2
    rw [_root_.Path.range_subpath_of_le _ _ _ (unitInterval.le_one τ)] at hw2
    obtain ⟨t, ht, rfl⟩ := hw2
    rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · exact mem_singleton_iff.mpr rfl
    · exact (hout t hgt hw_ball).elim
  · rintro _ rfl
    exact ⟨(_root_.Path.segment z (e τ)).target_mem_range,
      ((e.subpath τ 1).cast rfl e.target.symm).source_mem_range⟩

private lemma radialStraighten_range {z y : ℂ} (e : _root_.Path z y) (τ : I) :
    range (radialStraighten e τ) = range (_root_.Path.segment z (e τ)) ∪ e '' Icc τ 1 := by
  rw [radialStraighten, _root_.Path.trans_range]
  congr 1; exact _root_.Path.range_subpath_of_le e τ 1 (unitInterval.le_one τ)

private lemma radialStraighten_image_Ioo {z y : ℂ} {ρ : ℝ} {e : _root_.Path z y} {τ : I}
    (hρ : 0 < ρ) (he : Injective e) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hsph : e τ ∈ Metric.sphere z ρ)
    (hout : ∀ t : I, τ < t → e t ∉ Metric.closedBall z ρ) :
    radialStraighten e τ '' Ioo (0 : I) 1 =
      (_root_.Path.segment z (e τ) '' Ioc (0 : I) 1) ∪ (e '' Ioo τ 1) := by
  rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo
      (radialStraighten_injective hρ he hτ1 hsph hout), radialStraighten_range]
  have hz_ne_eτ : z ≠ e τ := fun h ↦ by
    have := Metric.mem_sphere.mp hsph; rw [← h, dist_self] at this; linarith
  have hseg_inj := _root_.Path.segment_injective_of_ne hz_ne_eτ
  have hy_not_ball : y ∉ Metric.closedBall z ρ := by rw [← e.target]; exact hout 1 hτ1
  ext w
  simp only [mem_sdiff, mem_union, mem_insert_iff, mem_singleton_iff, not_or, mem_image,
    mem_Ioc, mem_Ioo, mem_Icc]
  constructor
  · rintro ⟨⟨s, rfl⟩ | ⟨t, ⟨ht1, ht2⟩, rfl⟩, hne_z, hne_y⟩
    · exact Or.inl ⟨s, ⟨lt_of_le_of_ne (unitInterval.nonneg s) fun h ↦
        hne_z (by rw [← h, (_root_.Path.segment z (e τ)).source]), unitInterval.le_one s⟩, rfl⟩
    · rcases eq_or_lt_of_le ht1 with rfl | hgt
      · exact Or.inl ⟨1, ⟨zero_lt_one, le_rfl⟩, (_root_.Path.segment z (e τ)).target⟩
      · exact Or.inr ⟨t, ⟨hgt, lt_of_le_of_ne ht2 fun h ↦ hne_y (h ▸ e.target)⟩, rfl⟩
  · rintro (⟨s, ⟨hs0, _⟩, rfl⟩ | ⟨t, ⟨ht1, ht2⟩, rfl⟩)
    · exact ⟨Or.inl (mem_range_self s),
        fun hz ↦ hs0.ne' (hseg_inj (hz.trans (_root_.Path.segment z (e τ)).source.symm)),
        fun hy ↦ hy_not_ball (hy ▸ range_segment_subset_closedBall hsph (mem_range_self s))⟩
    · exact ⟨Or.inr ⟨t, ⟨ht1.le, ht2.le⟩, rfl⟩,
        fun hz ↦ (hτ0.trans ht1).ne' (he (hz.trans e.source.symm)),
        fun hy ↦ ht2.ne (he (hy.trans e.target.symm))⟩

private lemma radialStraighten_apply_half {z y : ℂ} (e : _root_.Path z y) (τ : I) :
    radialStraighten e τ ⟨1 / 2, by norm_num, by norm_num⟩ = e τ := by
  rw [radialStraighten, _root_.Path.trans_apply]
  split_ifs with h
  · have h1 : (⟨2 * (1 / 2 : ℝ), by norm_num⟩ : I) = 1 := Subtype.ext (by norm_num)
    rw [h1, (_root_.Path.segment z (e τ)).target]
  · exfalso; exact h (le_refl (1 / 2 : ℝ))

private lemma radialStraighten_exitsBallAt {z y : ℂ} {ρ : ℝ} {e : _root_.Path z y} {τ : I}
    (hρ : 0 < ρ) (hτ1 : τ < 1) (hsph : e τ ∈ Metric.sphere z ρ)
    (hout : ∀ t : I, τ < t → e t ∉ Metric.closedBall z ρ) :
    ExitsBallAt z ρ (radialStraighten e τ) ⟨1 / 2, by norm_num, by norm_num⟩ := by
  refine ⟨⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩,
    (radialStraighten_apply_half e τ).symm ▸ hsph, ?_, ?_⟩
  · intro t ht
    have ht_lt : (t : ℝ) < 1 / 2 := ht
    rw [radialStraighten, _root_.Path.trans_apply]
    split_ifs with h
    · rw [Metric.mem_ball, dist_segment_left, Metric.mem_sphere.mp hsph]
      change (2 * (t : ℝ)) * ρ < ρ
      nlinarith
    · exfalso; exact h ht_lt.le
  · intro t ht
    have ht_gt : (1 / 2 : ℝ) < t := ht
    rw [radialStraighten, _root_.Path.trans_apply]
    split_ifs with h
    · exfalso; linarith
    · refine hout _ ?_
      change (τ : ℝ) < ((Icc.convexComb τ 1 ⟨2 * (t : ℝ) - 1, _⟩ : I) : ℝ)
      simp only [Icc.coe_convexComb, Set.Icc.coe_one]
      have hτ1_r : (τ : ℝ) < 1 := hτ1
      nlinarith

private lemma curveSeparates_shrink {z y₁ y₂ y₃ y₄ : ℂ} {ε ρ : ℝ}
    {e₁ : _root_.Path z y₁} {e₂ : _root_.Path z y₂}
    {e₃ : _root_.Path z y₃} {e₄ : _root_.Path z y₄}
    {t₁ t₂ t₃ t₄ τ₁ τ₂ τ₃ τ₄ : I} (hρ : 0 < ρ) (hρε : ρ < ε)
    (hex₁ : ExitsBallAt z ε e₁ t₁) (hex₂ : ExitsBallAt z ε e₂ t₂)
    (hex₃ : ExitsBallAt z ε e₃ t₃) (hex₄ : ExitsBallAt z ε e₄ t₄)
    (hτ₁ : 0 < τ₁ ∧ τ₁ < t₁ ∧ e₁ τ₁ ∈ Metric.sphere z ρ ∧
      ∀ t, τ₁ < t → e₁ t ∉ Metric.closedBall z ρ)
    (hτ₂ : 0 < τ₂ ∧ τ₂ < t₂ ∧ e₂ τ₂ ∈ Metric.sphere z ρ ∧
      ∀ t, τ₂ < t → e₂ t ∉ Metric.closedBall z ρ)
    (hτ₃ : 0 < τ₃ ∧ τ₃ < t₃ ∧ e₃ τ₃ ∈ Metric.sphere z ρ ∧
      ∀ t, τ₃ < t → e₃ t ∉ Metric.closedBall z ρ)
    (hτ₄ : 0 < τ₄ ∧ τ₄ < t₄ ∧ e₄ τ₄ ∈ Metric.sphere z ρ ∧
      ∀ t, τ₄ < t → e₄ t ∉ Metric.closedBall z ρ)
    (hdisj₁₂ : Disjoint (e₁ '' Ioo (0 : I) 1) (e₂ '' Ioo (0 : I) 1))
    (hdisj₁₃ : Disjoint (e₁ '' Ioo (0 : I) 1) (e₃ '' Ioo (0 : I) 1))
    (hdisj₁₄ : Disjoint (e₁ '' Ioo (0 : I) 1) (e₄ '' Ioo (0 : I) 1))
    (hdisj₂₃ : Disjoint (e₂ '' Ioo (0 : I) 1) (e₃ '' Ioo (0 : I) 1))
    (hdisj₂₄ : Disjoint (e₂ '' Ioo (0 : I) 1) (e₄ '' Ioo (0 : I) 1))
    (hdisj₃₄ : Disjoint (e₃ '' Ioo (0 : I) 1) (e₄ '' Ioo (0 : I) 1))
    (hsep : TauCeti.CurveSeparates (Metric.sphere z ε) (e₁ t₁) (e₂ t₂) (e₃ t₃) (e₄ t₄)) :
    TauCeti.CurveSeparates (Metric.sphere z ρ) (e₁ τ₁) (e₂ τ₂) (e₃ τ₃) (e₄ τ₄) := by
  have hε : 0 < ε := hρ.trans hρε
  have hq₁ : e₁ τ₁ ∈ e₁ '' Ioo (0 : I) 1 := ⟨τ₁, ⟨hτ₁.1, hτ₁.2.1.trans hex₁.1.2⟩, rfl⟩
  have hq₂ : e₂ τ₂ ∈ e₂ '' Ioo (0 : I) 1 := ⟨τ₂, ⟨hτ₂.1, hτ₂.2.1.trans hex₂.1.2⟩, rfl⟩
  have hq₃ : e₃ τ₃ ∈ e₃ '' Ioo (0 : I) 1 := ⟨τ₃, ⟨hτ₃.1, hτ₃.2.1.trans hex₃.1.2⟩, rfl⟩
  have hq₄ : e₄ τ₄ ∈ e₄ '' Ioo (0 : I) 1 := ⟨τ₄, ⟨hτ₄.1, hτ₄.2.1.trans hex₄.1.2⟩, rfl⟩
  have hne₁₂ : e₁ τ₁ ≠ e₂ τ₂ := fun h ↦ Set.disjoint_left.mp hdisj₁₂ hq₁ (h ▸ hq₂)
  have hne₁₃ : e₁ τ₁ ≠ e₃ τ₃ := fun h ↦ Set.disjoint_left.mp hdisj₁₃ hq₁ (h ▸ hq₃)
  have hne₁₄ : e₁ τ₁ ≠ e₄ τ₄ := fun h ↦ Set.disjoint_left.mp hdisj₁₄ hq₁ (h ▸ hq₄)
  have hne₂₃ : e₂ τ₂ ≠ e₃ τ₃ := fun h ↦ Set.disjoint_left.mp hdisj₂₃ hq₂ (h ▸ hq₃)
  have hne₂₄ : e₂ τ₂ ≠ e₄ τ₄ := fun h ↦ Set.disjoint_left.mp hdisj₂₄ hq₂ (h ▸ hq₄)
  have hne₃₄ : e₃ τ₃ ≠ e₄ τ₄ := fun h ↦ Set.disjoint_left.mp hdisj₃₄ hq₃ (h ▸ hq₄)
  by_contra hnot
  obtain ⟨α, β, -, -, hα_in, hβ_in, hdisj_αβ⟩ :=
    (TauCeti.isJordanCurve_sphere z hρ).exists_disjoint_path_of_not_curveSeparates
      hτ₁.2.2.1 hτ₂.2.2.1 hτ₃.2.2.1 hτ₄.2.2.1 hne₁₂ hne₁₃ hne₁₄ hne₂₃ hne₂₄ hne₃₄ hnot
  have hfillρ := TauCeti.filledHull_sphere z hρ.le
  have hfillε := TauCeti.filledHull_sphere z hε.le
  have hrange_ρ {p q : ℂ} (hp : p ∈ Metric.sphere z ρ) (hq : q ∈ Metric.sphere z ρ)
      {δ : _root_.Path p q}
      (hδ : δ '' Ioo (0 : I) 1 ⊆ TauCeti.filledHull (Metric.sphere z ρ) \ Metric.sphere z ρ) :
      range δ ⊆ Metric.closedBall z ρ := by
    rintro _ ⟨s, rfl⟩
    by_cases hs0 : s = 0
    · rw [hs0, δ.source]; exact Metric.sphere_subset_closedBall hp
    · by_cases hs1 : s = 1
      · rw [hs1, δ.target]; exact Metric.sphere_subset_closedBall hq
      · exact hfillρ ▸ (hδ ⟨s, ⟨lt_of_le_of_ne (unitInterval.nonneg s) (Ne.symm hs0),
          lt_of_le_of_ne (unitInterval.le_one s) hs1⟩, rfl⟩).1
  have hα_ρ := hrange_ρ hτ₁.2.2.1 hτ₂.2.2.1 hα_in
  have hβ_ρ := hrange_ρ hτ₃.2.2.1 hτ₄.2.2.1 hβ_in
  have hsub_ε {y : ℂ} {e : _root_.Path z y} {t τ : I} (hex : ExitsBallAt z ε e t) (hτt : τ < t) :
      range (e.subpath τ t) ⊆ Metric.closedBall z ε := by
    rw [_root_.Path.range_subpath_of_le _ _ _ hτt.le]
    rintro _ ⟨s, hs, rfl⟩; exact (hex.mem_closedBall_iff s).mpr hs.2
  have hsub_Ioo {y : ℂ} (e : _root_.Path z y) {t τ : I} (hτ0 : 0 < τ) (hτt : τ < t) (ht1 : t < 1) :
      range (e.subpath τ t) ⊆ e '' Ioo (0 : I) 1 := by
    rw [_root_.Path.range_subpath_of_le _ _ _ hτt.le]
    rintro _ ⟨s, hs, rfl⟩; exact ⟨s, ⟨hτ0.trans_le hs.1, hs.2.trans_lt ht1⟩, rfl⟩
  have hsub_disj_inner {y : ℂ} {e : _root_.Path z y} {t τ : I} {p q : ℂ} {δ : _root_.Path p q}
      (hδ_in : δ '' Ioo (0 : I) 1 ⊆ TauCeti.filledHull (Metric.sphere z ρ) \ Metric.sphere z ρ)
      (hδ_sub : range δ ⊆ Metric.closedBall z ρ) (hτt : τ < t)
      (hout : ∀ s, τ < s → e s ∉ Metric.closedBall z ρ)
      (hsph : e τ ∈ Metric.sphere z ρ) (hp : e τ ≠ p) (hq : e τ ≠ q) :
      Disjoint (range (e.subpath τ t)) (range δ) := by
    rw [_root_.Path.range_subpath_of_le _ _ _ hτt.le]
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨s, hs, rfl⟩ ⟨r, hr⟩
    have hmem_ball : e s ∈ Metric.closedBall z ρ := hr ▸ hδ_sub (mem_range_self r)
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · by_cases hr0 : r = 0
      · exact hp (hr.symm.trans (hr0 ▸ δ.source))
      · by_cases hr1 : r = 1
        · exact hq (hr.symm.trans (hr1 ▸ δ.target))
        · exact (hδ_in ⟨r, ⟨lt_of_le_of_ne (unitInterval.nonneg r) (Ne.symm hr0),
            lt_of_le_of_ne (unitInterval.le_one r) hr1⟩, hr⟩).2 hsph
    · exact hout s hgt hmem_ball
  let Γ₁ : _root_.Path (e₁ t₁) (e₂ t₂) :=
    ((e₁.subpath τ₁ t₁).symm.trans α).trans (e₂.subpath τ₂ t₂)
  let Γ₂ : _root_.Path (e₃ t₃) (e₄ t₄) :=
    ((e₃.subpath τ₃ t₃).symm.trans β).trans (e₄.subpath τ₄ t₄)
  have hΓ₁_sub : range Γ₁ ⊆ TauCeti.filledHull (Metric.sphere z ε) := by
    rw [hfillε]; simp only [Γ₁, _root_.Path.trans_range, _root_.Path.symm_range]
    exact union_subset
      (union_subset (hsub_ε hex₁ hτ₁.2.1) (hα_ρ.trans (Metric.closedBall_subset_closedBall hρε.le)))
      (hsub_ε hex₂ hτ₂.2.1)
  have hΓ₂_sub : range Γ₂ ⊆ TauCeti.filledHull (Metric.sphere z ε) := by
    rw [hfillε]; simp only [Γ₂, _root_.Path.trans_range, _root_.Path.symm_range]
    exact union_subset
      (union_subset (hsub_ε hex₃ hτ₃.2.1) (hβ_ρ.trans (Metric.closedBall_subset_closedBall hρε.le)))
      (hsub_ε hex₄ hτ₄.2.1)
  obtain ⟨w, hw₁, hw₂⟩ :=
    (TauCeti.isJordanCurve_sphere z hε).range_inter_nonempty_of_curveSeparates_filledHull
      hsep hΓ₁_sub hΓ₂_sub
  simp only [Γ₁, Γ₂, _root_.Path.trans_range, _root_.Path.symm_range, mem_union] at hw₁ hw₂
  have hb₁ := hsub_Ioo e₁ hτ₁.1 hτ₁.2.1 hex₁.1.2
  have hb₂ := hsub_Ioo e₂ hτ₂.1 hτ₂.2.1 hex₂.1.2
  have hb₃ := hsub_Ioo e₃ hτ₃.1 hτ₃.2.1 hex₃.1.2
  have hb₄ := hsub_Ioo e₄ hτ₄.1 hτ₄.2.1 hex₄.1.2
  rcases hw₁ with (h1 | h1) | h1 <;> rcases hw₂ with (h2 | h2) | h2
  · exact Set.disjoint_left.mp hdisj₁₃ (hb₁ h1) (hb₃ h2)
  · exact Set.disjoint_left.mp
      (hsub_disj_inner hβ_in hβ_ρ hτ₁.2.1 hτ₁.2.2.2 hτ₁.2.2.1 hne₁₃ hne₁₄) h1 h2
  · exact Set.disjoint_left.mp hdisj₁₄ (hb₁ h1) (hb₄ h2)
  · exact Set.disjoint_left.mp
      (hsub_disj_inner hα_in hα_ρ hτ₃.2.1 hτ₃.2.2.2 hτ₃.2.2.1 hne₁₃.symm hne₂₃.symm) h2 h1
  · exact Set.disjoint_left.mp hdisj_αβ h1 h2
  · exact Set.disjoint_left.mp
      (hsub_disj_inner hα_in hα_ρ hτ₄.2.1 hτ₄.2.2.2 hτ₄.2.2.1 hne₁₄.symm hne₂₄.symm) h2 h1
  · exact Set.disjoint_left.mp hdisj₂₃ (hb₂ h1) (hb₃ h2)
  · exact Set.disjoint_left.mp
      (hsub_disj_inner hβ_in hβ_ρ hτ₂.2.1 hτ₂.2.2.2 hτ₂.2.2.1 hne₂₃ hne₂₄) h1 h2
  · exact Set.disjoint_left.mp hdisj₂₄ (hb₂ h1) (hb₄ h2)

section AddUncrossedEdge

variable {V : Type u} {G : SimpleGraph V}

/-- Underlying simple graph obtained from `P.pGraph` by adding the uncrossed edge `s(.inl a,
.inl b)`. -/
def addUncrossedGraph (P : PlanarizedOnePlane G) (a b : V) (hab : a ≠ b) :
    SimpleGraph (V ⊕ P.C) where
  Adj x y := P.pGraph.Adj x y ∨ s(x, y) = s(.inl a, .inl b)
  symm := ⟨fun _ _ h ↦ h.elim (fun h' ↦ Or.inl h'.symm)
    (fun h' ↦ Or.inr (by rwa [Sym2.eq_swap]))⟩
  loopless := ⟨fun x hx ↦ hx.elim (P.pGraph.loopless.irrefl x) fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hab (Sum.inl.inj (h1.symm.trans h2))
    · exact hab (Sum.inl.inj (h2.symm.trans h1))⟩

private lemma exists_shrunk_radius (P : PlanarizedOnePlane G) {a b : V}
    (γ_ab : _root_.Path (P.ν (.inl a)) (P.ν (.inl b)))
    (hγ_disj : Disjoint (γ_ab '' Ioo (0 : I) 1) (planarDrawingSet P.pGraph P.ν P.γ))
    (c : P.C) :
    ∃ (ε ρ : ℝ) (t_u₁ t_v₁ t_u₂ t_v₂ : I),
      0 < ρ ∧ 3 * ρ ≤ ε ∧
      Disjoint (Metric.closedBall (P.ν (.inr c)) ρ) (range γ_ab) ∧
      (∀ x : V ⊕ P.C, x ≠ .inr c → P.ν x ∉ Metric.closedBall (P.ν (.inr c)) ε) ∧
      (∀ ⦃x y : V ⊕ P.C⦄ (h : P.pGraph.Adj x y), x ≠ .inr c → y ≠ .inr c →
        Disjoint (range (P.γ h)) (Metric.closedBall (P.ν (.inr c)) ε)) ∧
      ExitsBallAt (P.ν (.inr c)) ε (P.γ (P.adj_u₁ c)) t_u₁ ∧
      ExitsBallAt (P.ν (.inr c)) ε (P.γ (P.adj_v₁ c)) t_v₁ ∧
      ExitsBallAt (P.ν (.inr c)) ε (P.γ (P.adj_u₂ c)) t_u₂ ∧
      ExitsBallAt (P.ν (.inr c)) ε (P.γ (P.adj_v₂ c)) t_v₂ ∧
      TauCeti.CurveSeparates (Metric.sphere (P.ν (.inr c)) ε)
        (P.γ (P.adj_u₁ c) t_u₁) (P.γ (P.adj_v₁ c) t_v₁)
        (P.γ (P.adj_u₂ c) t_u₂) (P.γ (P.adj_v₂ c) t_v₂) := by
  obtain ⟨ε, t_u₁, t_v₁, t_u₂, t_v₂, hε, hvert, hdisj, hex₁, hex₂, hex₃, hex₄, hsep⟩ :=
    P.transverse_at c
  have hc_not_range : P.ν (.inr c) ∉ range γ_ab := by
    rintro ⟨s, hs⟩
    by_cases hs0 : s = 0
    · rw [hs0, γ_ab.source] at hs; exact Sum.inl_ne_inr (P.isPlanar.injective_vertex hs)
    · by_cases hs1 : s = 1
      · rw [hs1, γ_ab.target] at hs; exact Sum.inl_ne_inr (P.isPlanar.injective_vertex hs)
      · exact Set.disjoint_left.mp hγ_disj
          ⟨s, ⟨lt_of_le_of_ne (unitInterval.nonneg s) (Ne.symm hs0),
            lt_of_le_of_ne (unitInterval.le_one s) hs1⟩, hs⟩
          (mem_planarDrawingSet_iff.mpr (Or.inl ⟨.inr c, rfl⟩))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp
    (isCompact_range γ_ab.continuous).isClosed.isOpen_compl (P.ν (.inr c)) hc_not_range
  let ρ : ℝ := min (ε / 3) (r / 2)
  refine ⟨ε, ρ, t_u₁, t_v₁, t_u₂, t_v₂, lt_min (by linarith) (by linarith),
    by linarith [min_le_left (ε / 3) (r / 2)], ?_, hvert, hdisj, hex₁, hex₂, hex₃, hex₄, hsep⟩
  exact Set.disjoint_left.mpr fun z hz_ball hz_γ ↦
    hr_sub (Metric.closedBall_subset_ball (by linarith [min_le_right (ε / 3) (r / 2)]) hz_ball) hz_γ

/-- Existence of a planar drawing of `addUncrossedGraph P a b hab.ne` with vertex placement `P.ν`
that simultaneously shrinks every crossing ball to avoid `Set.range γ_ab` and radially straightens
every incident half-edge while preserving `transverse_at` at every crossing `c : P.C`. -/
theorem exists_addUncrossed_drawing (P : PlanarizedOnePlane G) {a b : V}
    (hab : G.Adj a b) (hnot : ¬ P.pGraph.Adj (.inl a) (.inl b))
    (γ_ab : _root_.Path (P.ν (.inl a)) (P.ν (.inl b)))
    (hγ_inj : Injective γ_ab)
    (hγ_disj : Disjoint (γ_ab '' Ioo (0 : I) 1) (planarDrawingSet P.pGraph P.ν P.γ)) :
    let G' := addUncrossedGraph P a b hab.ne
    ∃ γ' : ∀ ⦃x y : V ⊕ P.C⦄, G'.Adj x y → _root_.Path (P.ν x) (P.ν y),
      γ' (Or.inr rfl) = γ_ab ∧
      (∀ ⦃u v : V⦄ (h : P.pGraph.Adj (.inl u) (.inl v)), γ' (Or.inl h) = P.γ h) ∧
      G'.IsPlanarDrawing P.ν γ' ∧
      ∀ c : P.C,
        ∃ (ρ : ℝ) (t_u₁ t_v₁ t_u₂ t_v₂ : I),
          0 < ρ ∧
          (∀ x : V ⊕ P.C, x ≠ .inr c → P.ν x ∉ Metric.closedBall (P.ν (.inr c)) ρ) ∧
          (∀ ⦃x y : V ⊕ P.C⦄ (h : G'.Adj x y), x ≠ .inr c → y ≠ .inr c →
            Disjoint (range (γ' h)) (Metric.closedBall (P.ν (.inr c)) ρ)) ∧
          let e_u₁ : G'.Adj (.inr c) (.inl (P.quad c).u₁) := Or.inl (P.adj_u₁ c)
          let e_v₁ : G'.Adj (.inr c) (.inl (P.quad c).v₁) := Or.inl (P.adj_v₁ c)
          let e_u₂ : G'.Adj (.inr c) (.inl (P.quad c).u₂) := Or.inl (P.adj_u₂ c)
          let e_v₂ : G'.Adj (.inr c) (.inl (P.quad c).v₂) := Or.inl (P.adj_v₂ c)
          ExitsBallAt (P.ν (.inr c)) ρ (γ' e_u₁) t_u₁ ∧
          ExitsBallAt (P.ν (.inr c)) ρ (γ' e_v₁) t_v₁ ∧
          ExitsBallAt (P.ν (.inr c)) ρ (γ' e_u₂) t_u₂ ∧
          ExitsBallAt (P.ν (.inr c)) ρ (γ' e_v₂) t_v₂ ∧
          TauCeti.CurveSeparates (Metric.sphere (P.ν (.inr c)) ρ)
            (γ' e_u₁ t_u₁) (γ' e_v₁ t_v₁) (γ' e_u₂ t_u₂) (γ' e_v₂ t_v₂) := by
  classical
  let ε : P.C → ℝ := fun c ↦ (exists_shrunk_radius P γ_ab hγ_disj c).choose
  let ρ : P.C → ℝ := fun c ↦ (exists_shrunk_radius P γ_ab hγ_disj c).choose_spec.choose
  have hspec (c : P.C) := (exists_shrunk_radius P γ_ab hγ_disj c).choose_spec.choose_spec
  have hρ_pos (c : P.C) : 0 < ρ c := (hspec c).choose_spec.choose_spec.choose_spec.choose_spec.1
  have h3ρ (c : P.C) : 3 * ρ c ≤ ε c :=
    (hspec c).choose_spec.choose_spec.choose_spec.choose_spec.2.1
  have hρε (c : P.C) : ρ c < ε c := by linarith [hρ_pos c, h3ρ c]
  have hdisj_balls : ∀ {c c' : P.C}, c ≠ c' →
      Disjoint (Metric.closedBall (P.ν (.inr c)) (ρ c))
        (Metric.closedBall (P.ν (.inr c')) (ρ c')) := by
    intro c c' hne
    obtain ⟨_, _, _, _, hρ, h3, -, hvert, -⟩ := hspec c
    obtain ⟨_, _, _, _, hρ', h3', -, hvert', -⟩ := hspec c'
    have hd : ε c < dist (P.ν (.inr c')) (P.ν (.inr c)) :=
      not_le.mp (hvert (.inr c') (fun h ↦ hne (Sum.inr.inj h).symm))
    have hd' : ε c' < dist (P.ν (.inr c')) (P.ν (.inr c)) := by
      rw [dist_comm]; exact not_le.mp (hvert' (.inr c) (fun h ↦ hne (Sum.inr.inj h)))
    refine Set.disjoint_left.mpr fun z hz hz' ↦ ?_
    have htri := dist_triangle (P.ν (.inr c')) z (P.ν (.inr c))
    rw [dist_comm (P.ν (.inr c')) z] at htri
    linarith [Metric.mem_closedBall.mp hz, Metric.mem_closedBall.mp hz']
  have hex_half : ∀ (c : P.C) {w : V} (hw : P.pGraph.Adj (.inr c) (.inl w)),
      ∃ t_w : I, ExitsBallAt (P.ν (.inr c)) (ε c) (P.γ hw) t_w := by
    intro c w hw
    obtain ⟨t₁, t₂, t₃, t₄, -, -, -, -, -, hex₁, hex₂, hex₃, hex₄, -⟩ := hspec c
    rcases CrossingQuad.mem_endpoints_iff.mp ((P.dummy_adj_iff c w).mp hw) with
      rfl | rfl | rfl | rfl
    · exact ⟨t₁, hex₁⟩
    · exact ⟨t₂, hex₂⟩
    · exact ⟨t₃, hex₃⟩
    · exact ⟨t₄, hex₄⟩
  let τ : ∀ (c : P.C) {w : V}, P.pGraph.Adj (.inr c) (.inl w) → I := fun c _ hw ↦
    (exists_lastExit_param (hρ_pos c) (hρε c) (hex_half c hw).choose_spec).choose
  have hτ_spec (c : P.C) {w : V} (hw : P.pGraph.Adj (.inr c) (.inl w)) :=
    (exists_lastExit_param (hρ_pos c) (hρε c) (hex_half c hw).choose_spec).choose_spec
  let e' : ∀ (c : P.C) {w : V}, P.pGraph.Adj (.inr c) (.inl w) →
      _root_.Path (P.ν (.inr c)) (P.ν (.inl w)) :=
    fun c _ hw ↦ radialStraighten (P.γ hw) (τ c hw)
  have he'_props (c : P.C) {w : V} (hw : P.pGraph.Adj (.inr c) (.inl w)) :
      Injective (e' c hw) ∧
      e' c hw '' Ioo (0 : I) 1 =
        (_root_.Path.segment (P.ν (.inr c)) (P.γ hw (τ c hw)) '' Ioc (0 : I) 1) ∪
          (P.γ hw '' Ioo (τ c hw) 1) ∧
      range (e' c hw) ⊆ Metric.closedBall (P.ν (.inr c)) (ρ c) ∪ range (P.γ hw) ∧
      ExitsBallAt (P.ν (.inr c)) (ρ c) (e' c hw) ⟨1 / 2, by norm_num, by norm_num⟩ := by
    obtain ⟨hτ0, hτt, hsph, hout⟩ := hτ_spec c hw
    have hτ1 : τ c hw < 1 := hτt.trans (hex_half c hw).choose_spec.1.2
    refine ⟨radialStraighten_injective (hρ_pos c) (P.isPlanar.injective_arc hw) hτ1 hsph hout,
      radialStraighten_image_Ioo (hρ_pos c) (P.isPlanar.injective_arc hw) hτ0 hτ1 hsph hout, ?_,
      radialStraighten_exitsBallAt (hρ_pos c) hτ1 hsph hout⟩
    rw [show e' c hw = radialStraighten (P.γ hw) (τ c hw) from rfl, radialStraighten_range]
    exact union_subset_union (range_segment_subset_closedBall hsph) (image_subset_range _ _)
  let G' := addUncrossedGraph P a b hab.ne
  let γ' : ∀ ⦃x y : V ⊕ P.C⦄, G'.Adj x y → _root_.Path (P.ν x) (P.ν y) := fun x y h ↦
    match x, y, h with
    | .inl u, .inl v, h =>
      if huv : u = a ∧ v = b then γ_ab.cast (by rw [huv.1]) (by rw [huv.2])
      else if hvu : u = b ∧ v = a then γ_ab.symm.cast (by rw [hvu.1]) (by rw [hvu.2])
      else P.γ (h.resolve_right fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact huv ⟨Sum.inl.inj h1, Sum.inl.inj h2⟩
        · exact hvu ⟨Sum.inl.inj h1, Sum.inl.inj h2⟩)
    | .inr c, .inl v, h =>
      e' c (h.resolve_right fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact Sum.inr_ne_inl h1)
    | .inl v, .inr c, h =>
      (e' c (h.resolve_right fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact Sum.inr_ne_inl h2).symm).symm
    | .inr c₁, .inr c₂, h =>
      (P.no_dummy_dummy c₁ c₂ (h.resolve_right fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact Sum.inr_ne_inl h1)).elim
  have hcases : ∀ ⦃x y : V ⊕ P.C⦄ (h : G'.Adj x y),
      (∃ (u v : V) (huv : P.pGraph.Adj (.inl u) (.inl v)), s(x, y) = s(.inl u, .inl v) ∧
        γ' h '' Ioo (0 : I) 1 = P.γ huv '' Ioo (0 : I) 1 ∧ range (γ' h) = range (P.γ huv)) ∨
      (s(x, y) = s(.inl a, .inl b) ∧
        γ' h '' Ioo (0 : I) 1 = γ_ab '' Ioo (0 : I) 1 ∧ range (γ' h) = range γ_ab) ∨
      (∃ (c : P.C) (v : V) (hcv : P.pGraph.Adj (.inr c) (.inl v)), s(x, y) = s(.inr c, .inl v) ∧
        γ' h '' Ioo (0 : I) 1 = e' c hcv '' Ioo (0 : I) 1 ∧ range (γ' h) = range (e' c hcv)) := by
    intro x y h
    rcases x with u | c <;> rcases y with v | c'
    · dsimp only [γ']
      split_ifs with huv hvu
      · exact Or.inr (Or.inl ⟨by rw [huv.1, huv.2], rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨by rw [hvu.1, hvu.2, Sym2.eq_swap],
          path_symm_image_Ioo γ_ab, _root_.Path.symm_range γ_ab⟩)
      · have hold : P.pGraph.Adj (.inl u) (.inl v) := h.resolve_right fun heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact huv ⟨Sum.inl.inj h1, Sum.inl.inj h2⟩
          · exact hvu ⟨Sum.inl.inj h1, Sum.inl.inj h2⟩
        exact Or.inl ⟨u, v, hold, rfl, rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨c', u, _, Sym2.eq_swap, path_symm_image_Ioo _,
        _root_.Path.symm_range _⟩)
    · exact Or.inr (Or.inr ⟨c, v, _, rfl, rfl, rfl⟩)
    · exact (P.no_dummy_dummy c c' (h.resolve_right fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact Sum.inr_ne_inl h1)).elim
  have hseg_sub (c : P.C) {w : V} (hw : P.pGraph.Adj (.inr c) (.inl w)) :
      _root_.Path.segment (P.ν (.inr c)) (P.γ hw (τ c hw)) '' Ioc (0 : I) 1 ⊆
        Metric.closedBall (P.ν (.inr c)) (ρ c) :=
    (image_subset_range _ _).trans (range_segment_subset_closedBall (hτ_spec c hw).2.2.1)
  have htail_sub (c : P.C) {w : V} (hw : P.pGraph.Adj (.inr c) (.inl w)) :
      P.γ hw '' Ioo (τ c hw) 1 ⊆ P.γ hw '' Ioo (0 : I) 1 :=
    image_mono fun s hs ↦ ⟨(hτ_spec c hw).1.trans hs.1, hs.2⟩
  have hhalf_orig {u v : V} (huv : P.pGraph.Adj (.inl u) (.inl v))
      (c : P.C) {w : V} (hw : P.pGraph.Adj (.inr c) (.inl w)) :
      Disjoint (P.γ huv '' Ioo (0 : I) 1) (e' c hw '' Ioo (0 : I) 1) := by
    obtain ⟨_, _, _, _, -, -, -, -, hdisj_c, -⟩ := hspec c
    rw [(he'_props c hw).2.1, disjoint_union_right]
    refine ⟨((hdisj_c huv Sum.inl_ne_inr Sum.inl_ne_inr).mono (image_subset_range _ _)
        (Metric.closedBall_subset_closedBall (hρε c).le)).mono_right (hseg_sub c hw),
      (P.isPlanar.disjoint_image_Ioo huv hw fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Sum.inl_ne_inr h1
        · exact Sum.inl_ne_inr h2).mono_right (htail_sub c hw)⟩
  have hγ_half (c : P.C) {w : V} (hw : P.pGraph.Adj (.inr c) (.inl w)) :
      Disjoint (γ_ab '' Ioo (0 : I) 1) (e' c hw '' Ioo (0 : I) 1) := by
    obtain ⟨_, _, _, _, -, -, hρ_disj, -⟩ := hspec c
    rw [(he'_props c hw).2.1, disjoint_union_right]
    exact ⟨hρ_disj.symm.mono (image_subset_range _ _) (hseg_sub c hw),
      hγ_disj.mono_right ((htail_sub c hw).trans fun z hz ↦
        mem_planarDrawingSet_iff.mpr (Or.inr ⟨.inr c, .inl w, hw, image_subset_range _ _ hz⟩))⟩
  have hhalf_half (c c' : P.C) {w w' : V} (hw : P.pGraph.Adj (.inr c) (.inl w))
      (hw' : P.pGraph.Adj (.inr c') (.inl w'))
      (hne : s((.inr c : V ⊕ P.C), .inl w) ≠ s(.inr c', .inl w')) :
      Disjoint (e' c hw '' Ioo (0 : I) 1) (e' c' hw' '' Ioo (0 : I) 1) := by
    rw [(he'_props c hw).2.1, (he'_props c' hw').2.1,
      disjoint_union_left, disjoint_union_right, disjoint_union_right]
    by_cases hcc : c = c'
    · subst hcc
      obtain ⟨hτ0, hτt, hsph, hout⟩ := hτ_spec c hw
      obtain ⟨hτ0', hτt', hsph', hout'⟩ := hτ_spec c hw'
      have hne_pt : P.γ hw (τ c hw) ≠ P.γ hw' (τ c hw') := fun h ↦
        Set.disjoint_left.mp (P.isPlanar.disjoint_image_Ioo hw hw' hne)
          ⟨_, ⟨hτ0, hτt.trans (hex_half c hw).choose_spec.1.2⟩, rfl⟩
          ⟨_, ⟨hτ0', hτt'.trans (hex_half c hw').choose_spec.1.2⟩, h.symm⟩
      exact ⟨⟨segment_Ioc_disjoint_of_ne_sphere (hρ_pos c) hsph hsph' hne_pt,
        Set.disjoint_left.mpr fun _ hz1 ⟨t, ht, h2⟩ ↦ hout' t ht.1 (h2 ▸ hseg_sub c hw hz1)⟩,
        ⟨Set.disjoint_left.mpr fun _ ⟨t, ht, h1⟩ hz2 ↦ hout t ht.1 (h1 ▸ hseg_sub c hw' hz2),
        (P.isPlanar.disjoint_image_Ioo hw hw' hne).mono (htail_sub c hw) (htail_sub c hw')⟩⟩
    · obtain ⟨_, _, _, _, -, -, -, -, hdisj_c, -⟩ := hspec c
      obtain ⟨_, _, _, _, -, -, -, -, hdisj_c', -⟩ := hspec c'
      exact ⟨⟨(hdisj_balls hcc).mono (hseg_sub c hw) (hseg_sub c' hw'),
        ((hdisj_c hw' (fun h ↦ hcc (Sum.inr.inj h).symm) Sum.inl_ne_inr).symm.mono
          (Metric.closedBall_subset_closedBall (hρε c).le) (image_subset_range _ _)).mono
          (hseg_sub c hw) (htail_sub c' hw')⟩,
        ⟨((hdisj_c' hw (fun h ↦ hcc (Sum.inr.inj h)) Sum.inl_ne_inr).mono (image_subset_range _ _)
          (Metric.closedBall_subset_closedBall (hρε c').le)).mono
          (htail_sub c hw) (hseg_sub c' hw'),
        (P.isPlanar.disjoint_image_Ioo hw hw' hne).mono (htail_sub c hw) (htail_sub c' hw')⟩⟩
  refine ⟨γ', ?_, ?_, isPlanarDrawing_iff.mpr ⟨P.isPlanar.injective_vertex, ?_, ?_, ?_, ?_⟩, ?_⟩
  · dsimp only [γ']; split_ifs with h <;> first | rfl | exact (h ⟨rfl, rfl⟩).elim
  · intro u v hold
    dsimp only [γ']
    split_ifs with huv hvu
    · exact (hnot (huv.1 ▸ huv.2 ▸ hold)).elim
    · exact (hnot (hvu.1 ▸ hvu.2 ▸ hold.symm)).elim
    · rfl
  · intro x y h
    rcases x with u | c <;> rcases y with v | c'
    · dsimp only [γ']
      split_ifs
      · exact hγ_inj
      · exact (_root_.Path.injective_symm_iff _).mpr hγ_inj
      · exact P.isPlanar.injective_arc _
    · exact (_root_.Path.injective_symm_iff _).mpr (he'_props c' _).1
    · exact (he'_props c _).1
    · exact (P.no_dummy_dummy c c' (h.resolve_right fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact Sum.inr_ne_inl h1)).elim
  · intro x y h
    rcases x with u | c <;> rcases y with v | c'
    · dsimp only [γ']
      by_cases h1 : u = a ∧ v = b
      · obtain ⟨rfl, rfl⟩ := h1
        have hba : ¬ (v = u ∧ u = v) := fun h ↦ hab.ne h.2
        simp only [and_self, hba, ↓reduceDIte]
        exact _root_.Path.symm_range γ_ab
      · by_cases h2 : u = b ∧ v = a
        · obtain ⟨rfl, rfl⟩ := h2
          have hba : ¬ (u = v ∧ v = u) := fun h ↦ hab.ne h.2
          simp only [and_self, hba, ↓reduceDIte]
          exact (_root_.Path.symm_range γ_ab).symm
        · have h3 : ¬ (v = a ∧ u = b) := fun h3 ↦ h2 ⟨h3.2, h3.1⟩
          have h4 : ¬ (v = b ∧ u = a) := fun h4 ↦ h1 ⟨h4.2, h4.1⟩
          simp only [h1, h2, h3, h4, ↓reduceDIte]
          exact P.isPlanar.range_symm _
    · exact (_root_.Path.symm_range _).symm
    · exact _root_.Path.symm_range _
    · exact (P.no_dummy_dummy c c' (h.resolve_right fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact Sum.inr_ne_inl h1)).elim
  · intro x y h w hw
    rcases hcases h with ⟨u, v, huv, -, heq, -⟩ | ⟨-, heq, -⟩ | ⟨c, v, hcv, -, heq, -⟩ <;>
      rw [heq] at hw
    · exact P.isPlanar.vertex_notMem_image_Ioo huv w hw
    · exact Set.disjoint_left.mp hγ_disj hw (mem_planarDrawingSet_iff.mpr (Or.inl ⟨w, rfl⟩))
    · rw [(he'_props c hcv).2.1] at hw
      rcases hw with ⟨s, hs, hse⟩ | htail
      · by_cases hwc : w = .inr c
        · subst hwc
          have hd := congrArg (fun z ↦ dist z (P.ν (.inr c))) hse
          rw [dist_segment_left, Metric.mem_sphere.mp (hτ_spec c hcv).2.2.1, dist_self] at hd
          have hs0 : (0 : ℝ) < s := hs.1
          nlinarith [hρ_pos c]
        · obtain ⟨_, _, _, _, -, -, -, hvert, -⟩ := hspec c
          exact hvert w hwc (Metric.closedBall_subset_closedBall (hρε c).le
            (hseg_sub c hcv ⟨s, hs, hse⟩))
      · exact P.isPlanar.vertex_notMem_image_Ioo hcv w (htail_sub c hcv htail)
  · intro x y x' y' h h' hne
    rcases hcases h with ⟨u, v, huv, hs₁, heq₁, -⟩ | ⟨hs₁, heq₁, -⟩ | ⟨c, v, hcv, hs₁, heq₁, -⟩ <;>
      rcases hcases h' with
        ⟨u', v', huv', hs₂, heq₂, -⟩ | ⟨hs₂, heq₂, -⟩ | ⟨c', v', hcv', hs₂, heq₂, -⟩ <;>
      rw [heq₁, heq₂]
    · exact P.isPlanar.disjoint_image_Ioo huv huv' (by rwa [← hs₁, ← hs₂])
    · exact hγ_disj.symm.mono_left fun z hz ↦
        mem_planarDrawingSet_iff.mpr (Or.inr ⟨.inl u, .inl v, huv, image_subset_range _ _ hz⟩)
    · exact hhalf_orig huv c' hcv'
    · exact hγ_disj.mono_right fun z hz ↦
        mem_planarDrawingSet_iff.mpr (Or.inr ⟨.inl u', .inl v', huv', image_subset_range _ _ hz⟩)
    · exact (hne (hs₁.trans hs₂.symm)).elim
    · exact hγ_half c' hcv'
    · exact (hhalf_orig huv' c hcv).symm
    · exact (hγ_half c hcv).symm
    · exact hhalf_half c c' hcv hcv' (by rwa [← hs₁, ← hs₂])
  · intro c
    obtain ⟨t_u₁, t_v₁, t_u₂, t_v₂, -, -, hρ_disj, hvert, hdisj_c,
      hex₁, hex₂, hex₃, hex₄, hsep⟩ := hspec c
    let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
    refine ⟨ρ c, half, half, half, half, hρ_pos c,
      fun x hx hmem ↦ hvert x hx (Metric.closedBall_subset_closedBall (hρε c).le hmem), ?_,
      (he'_props c (P.adj_u₁ c)).2.2.2, (he'_props c (P.adj_v₁ c)).2.2.2,
      (he'_props c (P.adj_u₂ c)).2.2.2, (he'_props c (P.adj_v₂ c)).2.2.2, ?_⟩
    · intro x y h hx hy
      rcases hcases h with ⟨u, v, huv, -, -, hr⟩ | ⟨-, -, hr⟩ | ⟨c', v, hcv, hs, -, hr⟩ <;> rw [hr]
      · exact (hdisj_c huv Sum.inl_ne_inr Sum.inl_ne_inr).mono_right
          (Metric.closedBall_subset_closedBall (hρε c).le)
      · exact hρ_disj.symm
      · have hcc : c' ≠ c := fun hcc ↦ by
          subst hcc
          rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hx h1
          · exact hy h2
        refine Disjoint.mono_left (he'_props c' hcv).2.2.1 (disjoint_union_left.mpr ⟨?_, ?_⟩)
        · exact (hdisj_balls hcc.symm).symm
        · exact (hdisj_c hcv (fun h ↦ hcc (Sum.inr.inj h)) Sum.inl_ne_inr).mono_right
            (Metric.closedBall_subset_closedBall (hρε c).le)
    · change TauCeti.CurveSeparates (Metric.sphere (P.ν (.inr c)) (ρ c))
        (radialStraighten (P.γ (P.adj_u₁ c)) (τ c (P.adj_u₁ c)) ⟨1 / 2, by norm_num, by norm_num⟩)
        (radialStraighten (P.γ (P.adj_v₁ c)) (τ c (P.adj_v₁ c)) ⟨1 / 2, by norm_num, by norm_num⟩)
        (radialStraighten (P.γ (P.adj_u₂ c)) (τ c (P.adj_u₂ c)) ⟨1 / 2, by norm_num, by norm_num⟩)
        (radialStraighten (P.γ (P.adj_v₂ c)) (τ c (P.adj_v₂ c)) ⟨1 / 2, by norm_num, by norm_num⟩)
      rw [radialStraighten_apply_half, radialStraighten_apply_half,
        radialStraighten_apply_half, radialStraighten_apply_half]
      have ht_eq {w : V} (hw : P.pGraph.Adj (.inr c) (.inl w)) {t : I}
          (ht : ExitsBallAt (P.ν (.inr c)) (ε c) (P.γ hw) t) :
          (hex_half c hw).choose = t :=
        (ht.mem_sphere_iff _).mp (hex_half c hw).choose_spec.2.1
      have hne_edge {x y : V} (hxy : x ≠ y) :
          s((.inr c : V ⊕ P.C), .inl x) ≠ s(.inr c, .inl y) := fun heq ↦
        (Sym2.eq_iff.mp heq).elim (fun h ↦ hxy (Sum.inl.inj h.2)) (fun h ↦ Sum.inr_ne_inl h.1)
      exact curveSeparates_shrink (hρ_pos c) (hρε c) hex₁ hex₂ hex₃ hex₄
        (ht_eq (P.adj_u₁ c) hex₁ ▸ hτ_spec c (P.adj_u₁ c))
        (ht_eq (P.adj_v₁ c) hex₂ ▸ hτ_spec c (P.adj_v₁ c))
        (ht_eq (P.adj_u₂ c) hex₃ ▸ hτ_spec c (P.adj_u₂ c))
        (ht_eq (P.adj_v₂ c) hex₄ ▸ hτ_spec c (P.adj_v₂ c))
        (P.isPlanar.disjoint_image_Ioo (P.adj_u₁ c) (P.adj_v₁ c) (hne_edge (P.quad c).ne_u₁_v₁))
        (P.isPlanar.disjoint_image_Ioo (P.adj_u₁ c) (P.adj_u₂ c) (hne_edge (P.quad c).ne_u₁_u₂))
        (P.isPlanar.disjoint_image_Ioo (P.adj_u₁ c) (P.adj_v₂ c) (hne_edge (P.quad c).ne_u₁_v₂))
        (P.isPlanar.disjoint_image_Ioo (P.adj_v₁ c) (P.adj_u₂ c) (hne_edge (P.quad c).ne_v₁_u₂))
        (P.isPlanar.disjoint_image_Ioo (P.adj_v₁ c) (P.adj_v₂ c) (hne_edge (P.quad c).ne_v₁_v₂))
        (P.isPlanar.disjoint_image_Ioo (P.adj_u₂ c) (P.adj_v₂ c) (hne_edge (P.quad c).ne_u₂_v₂))
        hsep

/-- Inserting an uncrossed edge `s(a, b)` into a planarised 1-plane graph `P` along an injective
arc `γ_ab` whose open interior is disjoint from `planarDrawingSet P.pGraph P.ν P.γ`, simultaneously
shrinking all crossing balls to avoid `Set.range γ_ab` and radially straightening all incident
half-edges while preserving local transverse separation at every crossing. -/
noncomputable def addUncrossedEdge (P : PlanarizedOnePlane G) {a b : V}
    (hab : G.Adj a b) (hnot : ¬ P.pGraph.Adj (.inl a) (.inl b))
    (γ_ab : _root_.Path (P.ν (.inl a)) (P.ν (.inl b)))
    (hγ_inj : Injective γ_ab)
    (hγ_disj : Disjoint (γ_ab '' Ioo (0 : I) 1) (planarDrawingSet P.pGraph P.ν P.γ)) :
    PlanarizedOnePlane G where
  C := P.C
  quad := P.quad
  pGraph := addUncrossedGraph P a b hab.ne
  ν := P.ν
  γ := (exists_addUncrossed_drawing P hab hnot γ_ab hγ_inj hγ_disj).choose
  isPlanar := (exists_addUncrossed_drawing P hab hnot γ_ab hγ_inj hγ_disj).choose_spec.2.2.1
  orig_adj_imp := fun {u v} h ↦ h.elim P.orig_adj_imp fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Sum.inl.inj h1, Sum.inl.inj h2]; exact hab
    · rw [Sum.inl.inj h1, Sum.inl.inj h2]; exact hab.symm
  dummy_adj_iff := fun c v ↦ by
    refine ⟨fun h ↦ (P.dummy_adj_iff c v).mp (h.resolve_right fun heq ↦ ?_),
      fun hv ↦ Or.inl ((P.dummy_adj_iff c v).mpr hv)⟩
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact Sum.inr_ne_inl h1
  no_dummy_dummy := fun c₁ c₂ h ↦
    P.no_dummy_dummy c₁ c₂ (h.resolve_right fun heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact Sum.inr_ne_inl h1)
  quad_adj_one := P.quad_adj_one
  quad_adj_two := P.quad_adj_two
  crossed_edge_unique := P.crossed_edge_unique
  edge_covered := fun h ↦ (P.edge_covered h).elim (fun hp ↦ Or.inl (Or.inl hp)) Or.inr
  transverse_at := (exists_addUncrossed_drawing P hab hnot γ_ab hγ_inj hγ_disj).choose_spec.2.2.2

/-- `addUncrossedEdge` preserves the crossing vertex type `P.C` definitionally. -/
theorem addUncrossedEdge_C (P : PlanarizedOnePlane G) {a b : V}
    (hab : G.Adj a b) (hnot : ¬ P.pGraph.Adj (.inl a) (.inl b))
    (γ_ab : _root_.Path (P.ν (.inl a)) (P.ν (.inl b)))
    (hγ_inj : Injective γ_ab)
    (hγ_disj : Disjoint (γ_ab '' Ioo (0 : I) 1) (planarDrawingSet P.pGraph P.ν P.γ)) :
    (addUncrossedEdge P hab hnot γ_ab hγ_inj hγ_disj).C = P.C := rfl

/-- `addUncrossedEdge` preserves all crossing quadruples `P.quad` definitionally. -/
@[simp]
theorem addUncrossedEdge_quad (P : PlanarizedOnePlane G) {a b : V}
    (hab : G.Adj a b) (hnot : ¬ P.pGraph.Adj (.inl a) (.inl b))
    (γ_ab : _root_.Path (P.ν (.inl a)) (P.ν (.inl b)))
    (hγ_inj : Injective γ_ab)
    (hγ_disj : Disjoint (γ_ab '' Ioo (0 : I) 1) (planarDrawingSet P.pGraph P.ν P.γ))
    (c : P.C) :
    (addUncrossedEdge P hab hnot γ_ab hγ_inj hγ_disj).quad c = P.quad c := rfl

/-- `addUncrossedEdge` preserves all vertex positions `P.ν` definitionally. -/
@[simp]
theorem addUncrossedEdge_ν (P : PlanarizedOnePlane G) {a b : V}
    (hab : G.Adj a b) (hnot : ¬ P.pGraph.Adj (.inl a) (.inl b))
    (γ_ab : _root_.Path (P.ν (.inl a)) (P.ν (.inl b)))
    (hγ_inj : Injective γ_ab)
    (hγ_disj : Disjoint (γ_ab '' Ioo (0 : I) 1) (planarDrawingSet P.pGraph P.ν P.γ))
    (x : V ⊕ P.C) :
    (addUncrossedEdge P hab hnot γ_ab hγ_inj hγ_disj).ν x = P.ν x := rfl

/-- Two original vertices are adjacent in `(addUncrossedEdge ...).pGraph` iff they were already
adjacent in `P.pGraph` or form the newly inserted edge `s(a, b)`. -/
theorem addUncrossedEdge_pGraph_adj_inl_iff (P : PlanarizedOnePlane G) {a b : V}
    (hab : G.Adj a b) (hnot : ¬ P.pGraph.Adj (.inl a) (.inl b))
    (γ_ab : _root_.Path (P.ν (.inl a)) (P.ν (.inl b)))
    (hγ_inj : Injective γ_ab)
    (hγ_disj : Disjoint (γ_ab '' Ioo (0 : I) 1) (planarDrawingSet P.pGraph P.ν P.γ))
    {u v : V} :
    (addUncrossedEdge P hab hnot γ_ab hγ_inj hγ_disj).pGraph.Adj (.inl u) (.inl v) ↔
      P.pGraph.Adj (.inl u) (.inl v) ∨ s(u, v) = s(a, b) := by
  change P.pGraph.Adj (.inl u) (.inl v) ∨ s((.inl u : V ⊕ P.C), .inl v) = s(.inl a, .inl b) ↔ _
  refine or_congr_right ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Sum.inl.inj h1, Sum.inl.inj h2]
    · rw [Sum.inl.inj h1, Sum.inl.inj h2, Sym2.eq_swap]
  · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap

/-- `addUncrossedEdge` preserves existing uncrossed kite edges at every crossing `c : P.C`. -/
theorem addUncrossedEdge_hasKiteEdge_of_hasKiteEdge (P : PlanarizedOnePlane G) {a b : V}
    (hab : G.Adj a b) (hnot : ¬ P.pGraph.Adj (.inl a) (.inl b))
    (γ_ab : _root_.Path (P.ν (.inl a)) (P.ν (.inl b)))
    (hγ_inj : Injective γ_ab)
    (hγ_disj : Disjoint (γ_ab '' Ioo (0 : I) 1) (planarDrawingSet P.pGraph P.ν P.γ))
    {c : P.C} (hc : P.HasKiteEdge c) :
    (addUncrossedEdge P hab hnot γ_ab hγ_inj hγ_disj).HasKiteEdge c :=
  let ⟨u, v, hcons, huv⟩ := hc
  ⟨u, v, hcons, Or.inl huv⟩

/-- If `a` and `b` are consecutive endpoints of `P.quad c`, then `c` has an uncrossed kite edge
after inserting `s(a, b)` with `addUncrossedEdge`. -/
theorem addUncrossedEdge_hasKiteEdge_self (P : PlanarizedOnePlane G) {a b : V}
    (hab : G.Adj a b) (hnot : ¬ P.pGraph.Adj (.inl a) (.inl b))
    (γ_ab : _root_.Path (P.ν (.inl a)) (P.ν (.inl b)))
    (hγ_inj : Injective γ_ab)
    (hγ_disj : Disjoint (γ_ab '' Ioo (0 : I) 1) (planarDrawingSet P.pGraph P.ν P.γ))
    {c : P.C} (hcons : (P.quad c).IsConsecutive a b) :
    (addUncrossedEdge P hab hnot γ_ab hγ_inj hγ_disj).HasKiteEdge c :=
  ⟨a, b, hcons, Or.inr rfl⟩

end AddUncrossedEdge

end BallShrinking

/-! ### 2. Crossing Deletion and Induced Subgraph Restriction -/

section PlanarizedRestriction

variable {V V' : Type u} {G : SimpleGraph V}

private noncomputable def crossingEdgePath (P : PlanarizedOnePlane G) {c : P.C} {u v : V}
    (hopp : (P.quad c).IsOpposite u v) : _root_.Path (P.ν (.inl u)) (P.ν (.inl v)) :=
  (P.γ ((P.adj_dummy_iff u c).mpr hopp.left_mem_endpoints)).trans
    (P.γ ((P.dummy_adj_iff c v).mpr hopp.right_mem_endpoints))

private lemma crossingEdgePath_range_symm (P : PlanarizedOnePlane G) {c₁ c₂ : P.C} {u v : V}
    (h₁ : (P.quad c₁).IsOpposite u v) (h₂ : (P.quad c₂).IsOpposite v u) :
    range (crossingEdgePath P h₂) = range (crossingEdgePath P h₁) := by
  have hc : c₁ = c₂ := P.crossed_edge_unique h₁ h₂.symm
  subst hc
  simp only [crossingEdgePath, _root_.Path.trans_range]
  rw [union_comm]
  congr 1
  · exact P.isPlanar.range_symm ((P.adj_dummy_iff u c₁).mpr h₁.left_mem_endpoints)
  · exact P.isPlanar.range_symm ((P.dummy_adj_iff c₁ v).mpr h₁.right_mem_endpoints)

private lemma exitsBallAt_congr_adj {P : PlanarizedOnePlane G} {c : P.C} {v₁ v₂ : V}
    (hv : v₁ = v₂) {ε : ℝ} {t : I}
    (h₁ : P.pGraph.Adj (.inr c) (.inl v₁)) (h₂ : P.pGraph.Adj (.inr c) (.inl v₂)) :
    ExitsBallAt (P.ν (.inr c)) ε (P.γ h₁) t ↔ ExitsBallAt (P.ν (.inr c)) ε (P.γ h₂) t := by
  subst hv; rfl

private lemma gamma_apply_congr_adj {P : PlanarizedOnePlane G} {c : P.C} {v₁ v₂ : V}
    (hv : v₁ = v₂) {t : I}
    (h₁ : P.pGraph.Adj (.inr c) (.inl v₁)) (h₂ : P.pGraph.Adj (.inr c) (.inl v₂)) :
    P.γ h₁ t = P.γ h₂ t := by
  subst hv; rfl

/-- Underlying planarised graph on `V' ⊕ {c : P.C // c ∈ keep}` obtained by pulling back original
edges along `ι : V' → V`, keeping the crossings in `keep`, and adding uncrossed edges satisfying
`uncross`. -/
def restrictPlanarizedGraph (P : PlanarizedOnePlane G) (ι : V' → V) (keep : Set P.C)
    (quad' : {c : P.C // c ∈ keep} → CrossingQuad V') (uncross : V' → V' → Prop)
    (hunc_symm : ∀ {u v : V'}, uncross u v → uncross v u)
    (hunc_irrefl : ∀ u : V', ¬ uncross u u) :
    SimpleGraph (V' ⊕ {c : P.C // c ∈ keep}) where
  Adj x y :=
    match x, y with
    | .inl u, .inl v => P.pGraph.Adj (.inl (ι u)) (.inl (ι v)) ∨ uncross u v
    | .inr c, .inl v => v ∈ (quad' c).endpoints
    | .inl v, .inr c => v ∈ (quad' c).endpoints
    | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y
    · exact h.elim (fun h' ↦ Or.inl h'.symm) (fun h' ↦ Or.inr (hunc_symm h'))
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun x hx ↦ by
    cases x with
    | inl u => exact hx.elim (P.pGraph.loopless.irrefl _) (hunc_irrefl u)
    | inr _ => exact hx⟩

/-- Existence of a planar drawing and local transverse separation for `restrictPlanarizedGraph`
whenever each uncrossed edge `uncross u v` corresponds to a deleted crossing `c ∉ keep` with at
most one crossed edge uncrossed per `c ∉ keep`. -/
theorem exists_restrictPlanarized_drawing (P : PlanarizedOnePlane G) (ι : V' → V)
    (hι : Injective ι) (keep : Set P.C) (quad' : {c : P.C // c ∈ keep} → CrossingQuad V')
    (hquad' : ∀ c : {c : P.C // c ∈ keep},
      ι (quad' c).u₁ = (P.quad c.1).u₁ ∧ ι (quad' c).v₁ = (P.quad c.1).v₁ ∧
      ι (quad' c).u₂ = (P.quad c.1).u₂ ∧ ι (quad' c).v₂ = (P.quad c.1).v₂)
    (uncross : V' → V' → Prop) (hunc_symm : ∀ {u v : V'}, uncross u v → uncross v u)
    (hunc_ex : ∀ {u v : V'}, uncross u v → ∃ c : P.C, c ∉ keep ∧ (P.quad c).IsOpposite (ι u) (ι v))
    (hunc_uniq : ∀ {u v u' v' : V'} {c : P.C}, uncross u v → uncross u' v' →
      (P.quad c).IsOpposite (ι u) (ι v) → (P.quad c).IsOpposite (ι u') (ι v') →
      s(u, v) = s(u', v')) :
    let hunc_irrefl : ∀ u : V', ¬ uncross u u := fun _ hu ↦
      let ⟨_, _, hopp⟩ := hunc_ex hu; hopp.ne rfl
    let pG := restrictPlanarizedGraph P ι keep quad' uncross hunc_symm hunc_irrefl
    let ν' : V' ⊕ {c : P.C // c ∈ keep} → ℂ := Sum.elim (fun v ↦ P.ν (.inl (ι v)))
      (fun c ↦ P.ν (.inr c.1))
    ∃ γ' : ∀ ⦃x y : V' ⊕ {c : P.C // c ∈ keep}⦄, pG.Adj x y → _root_.Path (ν' x) (ν' y),
      pG.IsPlanarDrawing ν' γ' ∧
      ∀ c : {c : P.C // c ∈ keep},
        ∃ (ε : ℝ) (t_u₁ t_v₁ t_u₂ t_v₂ : I),
          0 < ε ∧
          (∀ x : V' ⊕ {c : P.C // c ∈ keep}, x ≠ .inr c →
            ν' x ∉ Metric.closedBall (ν' (.inr c)) ε) ∧
          (∀ ⦃x y : V' ⊕ {c : P.C // c ∈ keep}⦄ (h : pG.Adj x y), x ≠ .inr c → y ≠ .inr c →
            Disjoint (range (γ' h)) (Metric.closedBall (ν' (.inr c)) ε)) ∧
          let e_u₁ : pG.Adj (.inr c) (.inl (quad' c).u₁) := (quad' c).u₁_mem_endpoints
          let e_v₁ : pG.Adj (.inr c) (.inl (quad' c).v₁) := (quad' c).v₁_mem_endpoints
          let e_u₂ : pG.Adj (.inr c) (.inl (quad' c).u₂) := (quad' c).u₂_mem_endpoints
          let e_v₂ : pG.Adj (.inr c) (.inl (quad' c).v₂) := (quad' c).v₂_mem_endpoints
          ExitsBallAt (ν' (.inr c)) ε (γ' e_u₁) t_u₁ ∧
          ExitsBallAt (ν' (.inr c)) ε (γ' e_v₁) t_v₁ ∧
          ExitsBallAt (ν' (.inr c)) ε (γ' e_u₂) t_u₂ ∧
          ExitsBallAt (ν' (.inr c)) ε (γ' e_v₂) t_v₂ ∧
          TauCeti.CurveSeparates (Metric.sphere (ν' (.inr c)) ε)
            (γ' e_u₁ t_u₁) (γ' e_v₁ t_v₁) (γ' e_u₂ t_u₂) (γ' e_v₂ t_v₂) := by
  classical
  let hunc_irrefl : ∀ u : V', ¬ uncross u u := fun _ hu ↦
    let ⟨_, _, hopp⟩ := hunc_ex hu; hopp.ne rfl
  let pG := restrictPlanarizedGraph P ι keep quad' uncross hunc_symm hunc_irrefl
  let emb : V' ⊕ {c : P.C // c ∈ keep} → V ⊕ P.C := Sum.map ι Subtype.val
  have hemb_inj : Injective emb := hι.sumMap Subtype.val_injective
  let ν' : V' ⊕ {c : P.C // c ∈ keep} → ℂ := Sum.elim (fun v ↦ P.ν (.inl (ι v)))
    (fun c ↦ P.ν (.inr c.1))
  have hν'_apply (x : V' ⊕ {c : P.C // c ∈ keep}) :
      Sum.elim (fun v ↦ P.ν (.inl (ι v))) (fun c ↦ P.ν (.inr c.1)) x = P.ν (emb x) := by
    cases x <;> rfl
  have hmem_end (c : {c : P.C // c ∈ keep}) (v : V') (hv : v ∈ (quad' c).endpoints) :
      ι v ∈ (P.quad c.1).endpoints := by
    obtain ⟨hu₁, hv₁, hu₂, hv₂⟩ := hquad' c
    rcases CrossingQuad.mem_endpoints_iff.mp hv with rfl | rfl | rfl | rfl
    · rw [hu₁]; exact (P.quad c.1).u₁_mem_endpoints
    · rw [hv₁]; exact (P.quad c.1).v₁_mem_endpoints
    · rw [hu₂]; exact (P.quad c.1).u₂_mem_endpoints
    · rw [hv₂]; exact (P.quad c.1).v₂_mem_endpoints
  let γ' : ∀ ⦃x y : V' ⊕ {c : P.C // c ∈ keep}⦄, pG.Adj x y → _root_.Path (ν' x) (ν' y) :=
    fun x y h ↦
      match x, y, h with
      | .inl u, .inl v, h =>
        if hold : P.pGraph.Adj (.inl (ι u)) (.inl (ι v)) then P.γ hold
        else crossingEdgePath P (hunc_ex (h.resolve_left hold)).choose_spec.2
      | .inr c, .inl v, h => P.γ ((P.dummy_adj_iff c.1 (ι v)).mpr (hmem_end c v h))
      | .inl v, .inr c, h => P.γ ((P.adj_dummy_iff (ι v) c.1).mpr (hmem_end c v h))
      | .inr _, .inr _, h => h.elim
  have hcases : ∀ ⦃x y : V' ⊕ {c : P.C // c ∈ keep}⦄ (h : pG.Adj x y),
      (∃ hold : P.pGraph.Adj (emb x) (emb y),
        γ' h '' Ioo (0 : I) 1 = P.γ hold '' Ioo (0 : I) 1 ∧ range (γ' h) = range (P.γ hold)) ∨
      (∃ (u v : V') (c : P.C) (_ : c ∉ keep) (hopp : (P.quad c).IsOpposite (ι u) (ι v)),
        x = .inl u ∧ y = .inl v ∧ uncross u v ∧
        γ' h '' Ioo (0 : I) 1 = crossingEdgePath P hopp '' Ioo (0 : I) 1 ∧
        range (γ' h) = range (crossingEdgePath P hopp)) := by
    intro x y h
    rcases x with u | c <;> rcases y with v | c'
    · by_cases hold : P.pGraph.Adj (.inl (ι u)) (.inl (ι v))
      · exact Or.inl ⟨hold, by simp only [γ', hold, ↓reduceDIte]; rfl,
          by simp only [γ', hold, ↓reduceDIte]; rfl⟩
      · have hunc : uncross u v := h.resolve_left hold
        exact Or.inr ⟨u, v, (hunc_ex hunc).choose, (hunc_ex hunc).choose_spec.1,
          (hunc_ex hunc).choose_spec.2, rfl, rfl, hunc,
          by simp only [γ', hold, ↓reduceDIte]; rfl, by simp only [γ', hold, ↓reduceDIte]; rfl⟩
    · exact Or.inl ⟨(P.adj_dummy_iff (ι u) c'.1).mpr (hmem_end c' u h), rfl, rfl⟩
    · exact Or.inl ⟨(P.dummy_adj_iff c.1 (ι v)).mpr (hmem_end c v h), rfl, rfl⟩
    · exact h.elim
  have hemb_ne (w : V' ⊕ {c : P.C // c ∈ keep}) {c : P.C} (hc : c ∉ keep) : emb w ≠ .inr c := by
    cases w with
    | inl _ => exact Sum.inl_ne_inr
    | inr c' => exact fun h ↦ hc (Sum.inr.inj h ▸ c'.2)
  have hne_sym2 {x y x' y' : V' ⊕ {c : P.C // c ∈ keep}} (hne : s(x, y) ≠ s(x', y')) :
      s(emb x, emb y) ≠ s(emb x', emb y') := fun heq ↦ hne <| by
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hemb_inj h1, hemb_inj h2]
    · rw [hemb_inj h1, hemb_inj h2, Sym2.eq_swap]
  have hioo_cross {c : P.C} {u v : V} (hopp : (P.quad c).IsOpposite u v) :
      crossingEdgePath P hopp '' Ioo (0 : I) 1 =
        P.γ ((P.adj_dummy_iff u c).mpr hopp.left_mem_endpoints) '' Ioo (0 : I) 1 ∪
        {P.ν (.inr c)} ∪
        P.γ ((P.dummy_adj_iff c v).mpr hopp.right_mem_endpoints) '' Ioo (0 : I) 1 :=
    P.isPlanar.image_Ioo_trans_of_ne _ _ (fun h ↦ hopp.ne (Sum.inl.inj h))
  have hne_inr {c : P.C} {x₁ y₁ x₂ y₂ : V ⊕ P.C}
      (h1 : x₁ = .inr c ∨ y₁ = .inr c) (h2 : x₂ ≠ .inr c ∧ y₂ ≠ .inr c) :
      s(x₁, y₁) ≠ s(x₂, y₂) := fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  have hdisj_cross_old {u v : V'} {c : P.C} (hc : c ∉ keep)
      (hopp : (P.quad c).IsOpposite (ι u) (ι v))
      {x y : V' ⊕ {c : P.C // c ∈ keep}} (hold : P.pGraph.Adj (emb x) (emb y)) :
      Disjoint (crossingEdgePath P hopp '' Ioo (0 : I) 1) (P.γ hold '' Ioo (0 : I) 1) := by
    rw [hioo_cross, disjoint_union_left, disjoint_union_left]
    exact ⟨⟨P.isPlanar.disjoint_image_Ioo _ hold
        (hne_inr (Or.inr rfl) ⟨hemb_ne x hc, hemb_ne y hc⟩),
      Set.disjoint_singleton_left.mpr (P.isPlanar.vertex_notMem_image_Ioo hold (.inr c))⟩,
      P.isPlanar.disjoint_image_Ioo _ hold
        (hne_inr (Or.inl rfl) ⟨hemb_ne x hc, hemb_ne y hc⟩)⟩
  refine ⟨γ', isPlanarDrawing_iff.mpr
    ⟨fun x y hxy ↦ hemb_inj (P.isPlanar.injective_vertex (by simpa only [hν'_apply] using hxy)),
    ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x y h
    rcases x with u | c <;> rcases y with v | c'
    · by_cases hold : P.pGraph.Adj (.inl (ι u)) (.inl (ι v))
      · simp only [γ', hold, ↓reduceDIte]; exact P.isPlanar.injective_arc hold
      · simp only [γ', hold, ↓reduceDIte]
        exact P.isPlanar.injective_trans_of_ne _ _
          (fun e ↦ (hunc_ex (h.resolve_left hold)).choose_spec.2.ne (Sum.inl.inj e))
    · exact P.isPlanar.injective_arc _
    · exact P.isPlanar.injective_arc _
    · exact h.elim
  · intro x y h
    rcases x with u | c <;> rcases y with v | c'
    · by_cases hold : P.pGraph.Adj (.inl (ι u)) (.inl (ι v))
      · have hold' : P.pGraph.Adj (.inl (ι v)) (.inl (ι u)) := hold.symm
        simp only [γ', hold, hold', ↓reduceDIte]; exact P.isPlanar.range_symm hold
      · have hold' : ¬ P.pGraph.Adj (.inl (ι v)) (.inl (ι u)) := fun h' ↦ hold h'.symm
        simp only [γ', hold, hold', ↓reduceDIte]; exact crossingEdgePath_range_symm P _ _
    · exact P.isPlanar.range_symm _
    · exact P.isPlanar.range_symm _
    · exact h.elim
  · intro x y h w hw
    have hw' : P.ν (emb w) ∈ γ' h '' Ioo (0 : I) 1 := hν'_apply w ▸ hw
    rcases hcases h with ⟨hold, heq, -⟩ | ⟨u, v, c, hc, hopp, -, -, -, heq, -⟩ <;> rw [heq] at hw'
    · exact P.isPlanar.vertex_notMem_image_Ioo hold (emb w) hw'
    · rw [hioo_cross] at hw'
      rcases hw' with (h1 | h1) | h1
      · exact P.isPlanar.vertex_notMem_image_Ioo _ (emb w) h1
      · exact hemb_ne w hc (P.isPlanar.injective_vertex h1)
      · exact P.isPlanar.vertex_notMem_image_Ioo _ (emb w) h1
  · intro x y x' y' h h' hne
    rcases hcases h with ⟨hold₁, heq₁, -⟩ | ⟨u, v, c, hc, hopp, rfl, rfl, hunc, heq₁, -⟩ <;>
      rcases hcases h' with
        ⟨hold₂, heq₂, -⟩ | ⟨u', v', c', hc', hopp', rfl, rfl, hunc', heq₂, -⟩ <;>
      rw [heq₁, heq₂]
    · exact P.isPlanar.disjoint_image_Ioo hold₁ hold₂ (hne_sym2 hne)
    · exact (hdisj_cross_old hc' hopp' hold₁).symm
    · exact hdisj_cross_old hc hopp hold₂
    · have hcc : c ≠ c' := fun hcc ↦ by
        subst hcc
        have heq := hunc_uniq hunc hunc' hopp hopp'
        exact hne <| by
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap
      have hne_c : (.inr c' : V ⊕ P.C) ≠ .inr c := fun e ↦ hcc (Sum.inr.inj e).symm
      rw [hioo_cross, hioo_cross]
      refine disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
      · refine disjoint_union_right.mpr ⟨disjoint_union_right.mpr
          ⟨P.isPlanar.disjoint_image_Ioo _ _ (hne_inr (Or.inr rfl) ⟨Sum.inl_ne_inr, hne_c⟩),
            Set.disjoint_singleton_right.mpr (P.isPlanar.vertex_notMem_image_Ioo _ (.inr c'))⟩,
          P.isPlanar.disjoint_image_Ioo _ _ (hne_inr (Or.inr rfl) ⟨hne_c, Sum.inl_ne_inr⟩)⟩
      · refine disjoint_union_right.mpr ⟨disjoint_union_right.mpr
          ⟨Set.disjoint_singleton_left.mpr (P.isPlanar.vertex_notMem_image_Ioo _ (.inr c)),
            Set.disjoint_singleton.mpr (fun e ↦ hcc (Sum.inr.inj (P.isPlanar.injective_vertex e)))⟩,
          Set.disjoint_singleton_left.mpr (P.isPlanar.vertex_notMem_image_Ioo _ (.inr c))⟩
      · refine disjoint_union_right.mpr ⟨disjoint_union_right.mpr
          ⟨P.isPlanar.disjoint_image_Ioo _ _ (hne_inr (Or.inl rfl) ⟨Sum.inl_ne_inr, hne_c⟩),
            Set.disjoint_singleton_right.mpr (P.isPlanar.vertex_notMem_image_Ioo _ (.inr c'))⟩,
          P.isPlanar.disjoint_image_Ioo _ _ (hne_inr (Or.inl rfl) ⟨hne_c, Sum.inl_ne_inr⟩)⟩
  · intro c
    obtain ⟨ε, t_u₁, t_v₁, t_u₂, t_v₂, hε, hvert, hdisj, hex₁, hex₂, hex₃, hex₄, hsep⟩ :=
      P.transverse_at c.1
    obtain ⟨hu₁, hv₁, hu₂, hv₂⟩ := hquad' c
    refine ⟨ε, t_u₁, t_v₁, t_u₂, t_v₂, hε,
      fun x hx ↦ by rw [hν'_apply, hν'_apply]; exact hvert (emb x) (fun h ↦ hx (hemb_inj h)), ?_,
      (exitsBallAt_congr_adj hu₁ _ _).mpr hex₁, (exitsBallAt_congr_adj hv₁ _ _).mpr hex₂,
      (exitsBallAt_congr_adj hu₂ _ _).mpr hex₃, (exitsBallAt_congr_adj hv₂ _ _).mpr hex₄, ?_⟩
    · intro x y h hx hy
      rcases hcases h with ⟨hold, -, hr⟩ | ⟨u, v, c', hc', hopp, -, -, -, -, hr⟩ <;> rw [hr]
      · exact hdisj hold (fun h ↦ hx (hemb_inj h)) (fun h ↦ hy (hemb_inj h))
      · have hcc : (.inr c' : V ⊕ P.C) ≠ .inr c.1 := fun h ↦ hc' (Sum.inr.inj h ▸ c.2)
        rw [crossingEdgePath, _root_.Path.trans_range, disjoint_union_left]
        exact ⟨hdisj _ Sum.inl_ne_inr hcc, hdisj _ hcc Sum.inl_ne_inr⟩
    · change TauCeti.CurveSeparates (Metric.sphere (P.ν (.inr c.1)) ε)
        (P.γ ((P.dummy_adj_iff c.1 (ι (quad' c).u₁)).mpr
          (hmem_end c (quad' c).u₁ (quad' c).u₁_mem_endpoints)) t_u₁)
        (P.γ ((P.dummy_adj_iff c.1 (ι (quad' c).v₁)).mpr
          (hmem_end c (quad' c).v₁ (quad' c).v₁_mem_endpoints)) t_v₁)
        (P.γ ((P.dummy_adj_iff c.1 (ι (quad' c).u₂)).mpr
          (hmem_end c (quad' c).u₂ (quad' c).u₂_mem_endpoints)) t_u₂)
        (P.γ ((P.dummy_adj_iff c.1 (ι (quad' c).v₂)).mpr
          (hmem_end c (quad' c).v₂ (quad' c).v₂_mem_endpoints)) t_v₂)
      rw [gamma_apply_congr_adj hu₁ _ (P.adj_u₁ c.1),
        gamma_apply_congr_adj hv₁ _ (P.adj_v₁ c.1),
        gamma_apply_congr_adj hu₂ _ (P.adj_u₂ c.1),
        gamma_apply_congr_adj hv₂ _ (P.adj_v₂ c.1)]
      exact hsep

/-! ### 2a. Deleting a Set of Crossings (`graphDeleteCrossings`, `planarizedDeleteCrossings`) -/

/-- Spanning subgraph of `G` obtained from a planarised 1-plane graph `P` by keeping all uncrossed
edges of `P.pGraph`, both crossed edges of every `c ∈ keep`, and the second crossed edge
`s((P.quad c).u₂, (P.quad c).v₂)` of every `c ∉ keep` (deleting only the first crossed edge
`s((P.quad c).u₁, (P.quad c).v₁)` of every `c ∉ keep`). -/
def graphDeleteCrossings (P : PlanarizedOnePlane G) (keep : Set P.C) : SimpleGraph V where
  Adj u v :=
    P.pGraph.Adj (.inl u) (.inl v) ∨
      (∃ c ∈ keep, (P.quad c).IsOpposite u v) ∨
      (∃ c : P.C, c ∉ keep ∧ s(u, v) = s((P.quad c).u₂, (P.quad c).v₂))
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | ⟨c, hc, hopp⟩ | ⟨c, hnc, heq⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl ⟨c, hc, hopp.symm⟩)
    · exact Or.inr (Or.inr ⟨c, hnc, by rwa [Sym2.eq_swap]⟩)⟩
  loopless := ⟨fun _ hu ↦ by
    rcases hu with h | ⟨_, _, hopp⟩ | ⟨c, _, heq⟩
    · exact P.pGraph.loopless.irrefl _ h
    · exact hopp.ne rfl
    · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (P.quad c).ne_u₂_v₂ (h1.symm.trans h2)
      · exact (P.quad c).ne_u₂_v₂ (h2.symm.trans h1)⟩

/-- `graphDeleteCrossings P keep` is a spanning subgraph of `G`. -/
theorem graphDeleteCrossings_le (P : PlanarizedOnePlane G) (keep : Set P.C) :
    graphDeleteCrossings P keep ≤ G := by
  intro u v h
  rcases h with h | ⟨c, _, hopp⟩ | ⟨c, _, heq⟩
  · exact P.orig_adj_imp h
  · exact P.adj_of_isOpposite hopp
  · exact P.adj_of_isOpposite (((P.quad c).isOpposite_iff_mk_eq u v).mpr (Or.inr heq))

/-- Every edge of `G` deleted by `graphDeleteCrossings P keep` is the first crossed edge
`s((P.quad c).u₁, (P.quad c).v₁)` of some crossing `c ∉ keep`. -/
theorem graphDeleteCrossings_deleted_adj (P : PlanarizedOnePlane G) (keep : Set P.C)
    {u v : V} (hadj : G.Adj u v) (hnot : ¬ (graphDeleteCrossings P keep).Adj u v) :
    ∃ c : P.C, c ∉ keep ∧ s(u, v) = s((P.quad c).u₁, (P.quad c).v₁) := by
  rcases P.edge_covered hadj with hp | ⟨c, hopp⟩
  · exact (hnot (Or.inl hp)).elim
  · have hnc : c ∉ keep := fun hc ↦ hnot (Or.inr (Or.inl ⟨c, hc, hopp⟩))
    rcases ((P.quad c).isOpposite_iff_mk_eq u v).mp hopp with h1 | h2
    · exact ⟨c, hnc, h1⟩
    · exact (hnot (Or.inr (Or.inr ⟨c, hnc, h2⟩))).elim

/-- Planarised 1-plane graph of `graphDeleteCrossings P keep`, retaining dummy vertices
`{c : P.C // c ∈ keep}` and uncrossing the surviving second edge `s((P.quad c).u₂, (P.quad c).v₂)`
of each deleted crossing `c ∉ keep` through the former dummy vertex `P.ν (.inr c)`. -/
noncomputable def planarizedDeleteCrossings (P : PlanarizedOnePlane G) (keep : Set P.C) :
    PlanarizedOnePlane (graphDeleteCrossings P keep) :=
  let uncross : V → V → Prop := fun u v ↦
    ∃ c : P.C, c ∉ keep ∧ s(u, v) = s((P.quad c).u₂, (P.quad c).v₂)
  have hsymm : ∀ {u v : V}, uncross u v → uncross v u :=
    fun ⟨c, hc, heq⟩ ↦ ⟨c, hc, by rwa [Sym2.eq_swap]⟩
  have hex : ∀ {u v : V}, uncross u v → ∃ c : P.C, c ∉ keep ∧ (P.quad c).IsOpposite u v :=
    fun ⟨c, hc, heq⟩ ↦ ⟨c, hc, ((P.quad c).isOpposite_iff_mk_eq _ _).mpr (Or.inr heq)⟩
  have huniq : ∀ {u v u' v' : V} {c : P.C}, uncross u v → uncross u' v' →
      (P.quad c).IsOpposite u v → (P.quad c).IsOpposite u' v' → s(u, v) = s(u', v') := by
    rintro u v u' v' c ⟨c₁, _, h1⟩ ⟨c₂, _, h2⟩ hopp₁ hopp₂
    have hc₁ := P.crossed_edge_unique hopp₁ (((P.quad c₁).isOpposite_iff_mk_eq _ _).mpr (Or.inr h1))
    have hc₂ := P.crossed_edge_unique hopp₂ (((P.quad c₂).isOpposite_iff_mk_eq _ _).mpr (Or.inr h2))
    subst hc₁; subst hc₂; exact h1.trans h2.symm
  have hdraw := exists_restrictPlanarized_drawing P id injective_id keep
    (fun c ↦ P.quad c.1) (fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩) uncross hsymm hex huniq
  { C := {c : P.C // c ∈ keep}
    quad := fun c ↦ P.quad c.1
    pGraph := restrictPlanarizedGraph P id keep (fun c ↦ P.quad c.1) uncross hsymm
      (fun _ hu ↦ let ⟨_, _, hopp⟩ := hex hu; hopp.ne rfl)
    ν := Sum.elim (fun v ↦ P.ν (.inl v)) (fun c ↦ P.ν (.inr c.1))
    γ := hdraw.choose
    isPlanar := hdraw.choose_spec.1
    orig_adj_imp := fun h ↦ h.elim Or.inl (fun hu ↦ Or.inr (Or.inr hu))
    dummy_adj_iff := fun _ _ ↦ Iff.rfl
    no_dummy_dummy := fun _ _ ↦ not_false
    quad_adj_one := fun c ↦ Or.inr (Or.inl ⟨c.1, c.2, Or.inl ⟨rfl, rfl⟩⟩)
    quad_adj_two := fun c ↦ Or.inr (Or.inl ⟨c.1, c.2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)
    crossed_edge_unique := fun h₁ h₂ ↦ Subtype.ext (P.crossed_edge_unique h₁ h₂)
    edge_covered := fun h ↦ by
      rcases h with h | ⟨c, hc, hopp⟩ | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨⟨c, hc⟩, hopp⟩
      · exact Or.inl (Or.inr h)
    transverse_at := hdraw.choose_spec.2 }

/-- If every crossing `c ∈ keep` has an uncrossed kite edge in `P`, then
`planarizedDeleteCrossings P keep` has all kite edges. -/
theorem planarizedDeleteCrossings_hasAllKiteEdges (P : PlanarizedOnePlane G) (keep : Set P.C)
    (hkeep : ∀ c ∈ keep, P.HasKiteEdge c) :
    (planarizedDeleteCrossings P keep).HasAllKiteEdges := fun ⟨c, hc⟩ ↦
  let ⟨a, b, hcons, hadj⟩ := hkeep c hc
  ⟨a, b, hcons, Or.inl hadj⟩

/-! ### 3. Induced Subgraph Restriction (`PlanarizedOnePlane.induce`) -/

private lemma endpoints_subset_of_both_opposite {q : CrossingQuad V} {T : Set V}
    {u₁ v₁ u₂ v₂ : T} (h₁ : s(u₁.1, v₁.1) = s(q.u₁, q.v₁)) (h₂ : s(u₂.1, v₂.1) = s(q.u₂, q.v₂)) :
    q.endpoints ⊆ T := fun w hw ↦ by
  have hmem {a b x y : V} {ha : a ∈ T} {hb : b ∈ T} (heq : s(a, b) = s(x, y)) : x ∈ T ∧ y ∈ T := by
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb⟩
    · exact ⟨hb, ha⟩
  rcases CrossingQuad.mem_endpoints_iff.mp hw with rfl | rfl | rfl | rfl
  · exact (hmem h₁ (ha := u₁.2) (hb := v₁.2)).1
  · exact (hmem h₁ (ha := u₁.2) (hb := v₁.2)).2
  · exact (hmem h₂ (ha := u₂.2) (hb := v₂.2)).1
  · exact (hmem h₂ (ha := u₂.2) (hb := v₂.2)).2

/-- Restricting a planarised 1-plane graph `P` of `G` to an induced subgraph `G.induce T`, keeping
crossings with all four endpoints in `T`, uncrossing crossings with a single crossed edge inside
`T`, and dropping the rest. -/
noncomputable def PlanarizedOnePlane.induce (P : PlanarizedOnePlane G) (T : Set V) :
    PlanarizedOnePlane (G.induce T) :=
  let keep : Set P.C := {c : P.C | (P.quad c).endpoints ⊆ T}
  let quad' : {c : P.C // c ∈ keep} → CrossingQuad T := fun c ↦
    { u₁ := ⟨(P.quad c.1).u₁, c.2 (P.quad c.1).u₁_mem_endpoints⟩
      v₁ := ⟨(P.quad c.1).v₁, c.2 (P.quad c.1).v₁_mem_endpoints⟩
      u₂ := ⟨(P.quad c.1).u₂, c.2 (P.quad c.1).u₂_mem_endpoints⟩
      v₂ := ⟨(P.quad c.1).v₂, c.2 (P.quad c.1).v₂_mem_endpoints⟩
      ne_u₁_v₁ := fun h ↦ (P.quad c.1).ne_u₁_v₁ (congrArg Subtype.val h)
      ne_u₁_u₂ := fun h ↦ (P.quad c.1).ne_u₁_u₂ (congrArg Subtype.val h)
      ne_u₁_v₂ := fun h ↦ (P.quad c.1).ne_u₁_v₂ (congrArg Subtype.val h)
      ne_v₁_u₂ := fun h ↦ (P.quad c.1).ne_v₁_u₂ (congrArg Subtype.val h)
      ne_v₁_v₂ := fun h ↦ (P.quad c.1).ne_v₁_v₂ (congrArg Subtype.val h)
      ne_u₂_v₂ := fun h ↦ (P.quad c.1).ne_u₂_v₂ (congrArg Subtype.val h) }
  let uncross : T → T → Prop := fun u v ↦ ∃ c : P.C, c ∉ keep ∧ (P.quad c).IsOpposite u.1 v.1
  have hsymm : ∀ {u v : T}, uncross u v → uncross v u := fun ⟨c, hc, hopp⟩ ↦ ⟨c, hc, hopp.symm⟩
  have hex : ∀ {u v : T}, uncross u v → ∃ c : P.C, c ∉ keep ∧ (P.quad c).IsOpposite u.1 v.1 := id
  have huniq : ∀ {u v u' v' : T} {c : P.C}, uncross u v → uncross u' v' →
      (P.quad c).IsOpposite u.1 v.1 → (P.quad c).IsOpposite u'.1 v'.1 → s(u, v) = s(u', v') := by
    rintro u v u' v' c ⟨c₁, hc₁, hopp₁⟩ _ hopp hopp'
    have hc : c = c₁ := P.crossed_edge_unique hopp hopp₁
    subst hc
    have hpair : s(u.1, v.1) = s(u'.1, v'.1) := by
      rcases ((P.quad c).isOpposite_iff_mk_eq u.1 v.1).mp hopp with h1 | h1 <;>
        rcases ((P.quad c).isOpposite_iff_mk_eq u'.1 v'.1).mp hopp' with h2 | h2
      · exact h1.trans h2.symm
      · exact (hc₁ (endpoints_subset_of_both_opposite h1 h2)).elim
      · exact (hc₁ (endpoints_subset_of_both_opposite h2 h1)).elim
      · exact h1.trans h2.symm
    rcases Sym2.eq_iff.mp hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [Subtype.ext ha, Subtype.ext hb]
    · rw [Subtype.ext ha, Subtype.ext hb, Sym2.eq_swap]
  have hdraw := exists_restrictPlanarized_drawing P Subtype.val Subtype.val_injective keep quad'
    (fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩) uncross hsymm hex huniq
  { C := {c : P.C // c ∈ keep}
    quad := quad'
    pGraph := restrictPlanarizedGraph P Subtype.val keep quad' uncross hsymm
      (fun _ hu ↦ let ⟨_, _, hopp⟩ := hex hu; hopp.ne rfl)
    ν := Sum.elim (fun v ↦ P.ν (.inl v.1)) (fun c ↦ P.ν (.inr c.1))
    γ := hdraw.choose
    isPlanar := hdraw.choose_spec.1
    orig_adj_imp := fun h ↦ h.elim P.orig_adj_imp (fun ⟨_, _, hopp⟩ ↦ P.adj_of_isOpposite hopp)
    dummy_adj_iff := fun _ _ ↦ Iff.rfl
    no_dummy_dummy := fun _ _ ↦ not_false
    quad_adj_one := fun c ↦ P.quad_adj_one c.1
    quad_adj_two := fun c ↦ P.quad_adj_two c.1
    crossed_edge_unique := fun {c₁ c₂ a b} h₁ h₂ ↦
      Subtype.ext <| P.crossed_edge_unique (a := a.1) (b := b.1)
        (by rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [quad'])
        (by rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [quad'])
    edge_covered := fun {u v} hadj ↦ by
      rcases P.edge_covered hadj with hp | ⟨c, hopp⟩
      · exact Or.inl (Or.inl hp)
      · by_cases hc : c ∈ keep
        · refine Or.inr ⟨⟨c, hc⟩, ?_⟩
          rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
          · exact Or.inr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩))
        · exact Or.inl (Or.inr ⟨c, hc, hopp⟩)
    transverse_at := hdraw.choose_spec.2 }

/-- Restricting a planarised 1-plane graph with all kite edges to an induced subgraph preserves
`HasAllKiteEdges`. -/
theorem PlanarizedOnePlane.induce_hasAllKiteEdges (P : PlanarizedOnePlane G) (T : Set V)
    (hK : P.HasAllKiteEdges) : (P.induce T).HasAllKiteEdges := by
  rintro ⟨c, hc⟩
  obtain ⟨a, b, hcons, hadj⟩ := hK c
  refine ⟨⟨a, hc hcons.left_mem_endpoints⟩, ⟨b, hc hcons.right_mem_endpoints⟩, ?_, Or.inl hadj⟩
  rcases hcons with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;>
    simp [PlanarizedOnePlane.induce]

end PlanarizedRestriction

end Papers.arxiv_2409_16279

end
