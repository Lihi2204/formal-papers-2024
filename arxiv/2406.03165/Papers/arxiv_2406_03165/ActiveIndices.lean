module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shan Yu, Yair Censor, Guojie Luo,
   "Floorplanning with I/O assignment via feasibility-seeking and superiorization methods",
   arXiv:2406.03165 (v1), https://arxiv.org/abs/2406.03165, DOI:
   https://doi.org/10.1109/TCAD.2024.3408106.. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.ParacontractingSequence
public import Papers.arxiv_2406_03165.Formulation

import Mathlib.Analysis.Normed.Module.RieszLemma

/-!
# Active Directional Indices, Escaping/Separating Distances, and Rough/k=1 Attraction Radii

Formalizes active directional indices `K_{i,j}(z)`, escaping distance `d_{esc}`, separating
distance `d_{sep}`, the rough attraction radius, active-index cardinality bounds (`|K| ∈ {1, 2}`),
and the improved `|K| = 1` attraction radius for sequential MAP floorplanning
(`arXiv:2406.03165v1`, Sec. IV-A and Appendix B) under standard Lean axioms.

## Main declarations

* `metricProjSet_eq_singleton_convexProjection`, `convexProjection_mem_metricProjSet`,
  `mem_relaxedProjSet_convex_iff`, `pairConstraintPiece_swap_L`, `pairConstraintPiece_swap_B`,
  `pairConstraintSet_comm`: Hilbert projection and symmetry helper lemmas used across the local
  convergence analysis.
* `activeIndices`, `mem_activeIndices_iff`, `mem_activeIndices_iff_convexProjection_mem`,
  `piece_nonempty_of_mem_activeIndices`, `mem_activeIndices_of_mem_pairConstraintSet_iff`,
  `activeIndices_nonempty`, `metricProjSet_pairConstraintSet_eq_biUnion`,
  `mem_relaxedProjSet_pairConstraintSet_iff_exists_activeIndices`: active directional indices
  `K_{i,j}(z)` and set-valued projection decomposition onto active convex pieces.
* `escapingDist`, `escapingDist_eq_inf'`, `mem_pairConstraintPiece_of_mem_ball_escapingDist`,
  `separatingDist`, `separatingDist_eq_inf'`, `separatingDist_pos`: escaping distance `d_{esc}` and
  separating distance `d_{sep}` from active and non-active constraint pieces.
* `roughAttractionRadius`, `activeIndices_eq_of_mem_ball_rough`: rough attraction radius and active
  index invariance on `B(z_star, r_{i,j})`.
* `card_activeIndices_bounds`, `card_activeIndices_eq_one_or_two`, `k1AttractionRadius`,
  `k1AttractionRadius_pos`, `activeIndices_eq_of_mem_ball_k1`: Appendix B cardinality bounds and
  improved attraction radius for `|K_{i,j}(z_star)| = 1`.
-/

namespace Papers.arxiv_2406_03165

open Metric Set

public section

/-! ### 1. Projection Helpers, Pair Symmetry, and Active Indices -/

/-- Metric projection onto a nonempty closed convex subset of `CoordSpace N` is the singleton
`{convexProjection K z}`. -/
theorem metricProjSet_eq_singleton_convexProjection {N : ℕ} {K : Set (CoordSpace N)}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hKconv : Convex ℝ K) (z : CoordSpace N) :
    metricProjSet K z = {convexProjection K z} := by
  have hcheb : NormedSpace.IsChebyshev K := FixedPoint.isChebyshev_of_convex hKne hKcl hKconv
  ext c; rw [metricProjSet_def, ← NormedSpace.eq_chebyshevProj_iff hcheb,
    FixedPoint.convexProjection_eq_chebyshevProj hKne hKcl hKconv hcheb z, mem_singleton_iff]

/-- Hilbert convex projection belongs to `metricProjSet K z` for nonempty closed convex `K`. -/
theorem convexProjection_mem_metricProjSet {N : ℕ} {K : Set (CoordSpace N)}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hKconv : Convex ℝ K) (z : CoordSpace N) :
    convexProjection K z ∈ metricProjSet K z := by
  rw [metricProjSet_eq_singleton_convexProjection hKne hKcl hKconv z]; exact mem_singleton _

/-- Membership in `relaxedProjSet K lam z` on nonempty closed convex `K` equals
`FixedPoint.relaxedConvexProj K lam z`. -/
theorem mem_relaxedProjSet_convex_iff {N : ℕ} {K : Set (CoordSpace N)}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hKconv : Convex ℝ K) {lam : ℝ}
    {z w : CoordSpace N} :
    w ∈ relaxedProjSet K lam z ↔ w = FixedPoint.relaxedConvexProj K lam z := by
  rw [mem_relaxedProjSet_iff, metricProjSet_eq_singleton_convexProjection hKne hKcl hKconv z,
    FixedPoint.relaxedConvexProj_eq_add_smul_sub]
  simp only [mem_singleton_iff, exists_eq_left]

/-- Swapping `i` and `j` turns left non-overlap `L` into right non-overlap `R`. -/
theorem pairConstraintPiece_swap_L (fp : Floorplan) (i j : Fin fp.numModules) :
    pairConstraintPiece fp j i .L = pairConstraintPiece fp i j .R := by
  ext z; simp only [mem_pairConstraintPiece_iff, mem_nonOverlapRelSet_iff, mem_pairBoundarySet_iff]
  tauto

/-- Swapping `i` and `j` turns below non-overlap `B` into above non-overlap `A`. -/
theorem pairConstraintPiece_swap_B (fp : Floorplan) (i j : Fin fp.numModules) :
    pairConstraintPiece fp j i .B = pairConstraintPiece fp i j .A := by
  ext z; simp only [mem_pairConstraintPiece_iff, mem_nonOverlapRelSet_iff, mem_pairBoundarySet_iff]
  tauto

/-- Pairwise legality constraint `pairConstraintSet fp i j` is symmetric in `i` and `j`. -/
theorem pairConstraintSet_comm (fp : Floorplan) (i j : Fin fp.numModules) :
    pairConstraintSet fp j i = pairConstraintSet fp i j := by
  ext z; simp only [mem_pairConstraintSet_iff]; constructor <;> rintro ⟨k, hk⟩ <;> cases k
  · exact ⟨.R, pairConstraintPiece_swap_L fp i j ▸ hk⟩
  · exact ⟨.L, pairConstraintPiece_swap_L fp j i ▸ hk⟩
  · exact ⟨.A, pairConstraintPiece_swap_B fp i j ▸ hk⟩
  · exact ⟨.B, pairConstraintPiece_swap_B fp j i ▸ hk⟩
  · exact ⟨.R, (pairConstraintPiece_swap_L fp j i).symm ▸ hk⟩
  · exact ⟨.L, (pairConstraintPiece_swap_L fp i j).symm ▸ hk⟩
  · exact ⟨.A, (pairConstraintPiece_swap_B fp j i).symm ▸ hk⟩
  · exact ⟨.B, (pairConstraintPiece_swap_B fp i j).symm ▸ hk⟩

private theorem infDist_biUnion_eq_inf' {X α : Type*} [PseudoMetricSpace X] {s : Finset α}
    (hs : s.Nonempty) {A : α → Set X} (hA : ∀ k ∈ s, (A k).Nonempty) (x : X) :
    infDist x (⋃ k ∈ s, A k) = s.inf' hs fun k ↦ infDist x (A k) := by
  apply le_antisymm
  · exact Finset.le_inf' hs _ fun k hk ↦
      infDist_le_infDist_of_subset (subset_biUnion_of_mem hk) (hA k hk)
  · obtain ⟨k₀, hk₀⟩ := hs; obtain ⟨y₀, hy₀⟩ := hA k₀ hk₀
    refine (le_infDist ⟨y₀, mem_biUnion hk₀ hy₀⟩).mpr fun y hy ↦ ?_
    obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.mp hy
    exact (Finset.inf'_le (fun j ↦ infDist x (A j)) hk).trans (infDist_le_dist_of_mem hyk)

/-- Active directional indices `K_{i,j}(z)` of `pairConstraintSet fp i j` at `z`: a direction `k` is
active iff `metricProjSet (pairConstraintPiece fp i j k) z` meets
`metricProjSet (pairConstraintSet fp i j) z`. -/
noncomputable def activeIndices (fp : Floorplan) (i j : Fin fp.numModules)
    (z : CoordSpace fp.totalDim) : Finset RelPos :=
  @Finset.filter RelPos (fun k ↦ (metricProjSet (pairConstraintPiece fp i j k) z ∩
    metricProjSet (pairConstraintSet fp i j) z).Nonempty) (Classical.decPred _) Finset.univ

theorem activeIndices_def (fp : Floorplan) (i j : Fin fp.numModules)
    (z : CoordSpace fp.totalDim) :
    activeIndices fp i j z = @Finset.filter RelPos (fun k ↦
      (metricProjSet (pairConstraintPiece fp i j k) z ∩
        metricProjSet (pairConstraintSet fp i j) z).Nonempty)
      (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =] theorem mem_activeIndices_iff {fp : Floorplan} {i j : Fin fp.numModules}
    {z : CoordSpace fp.totalDim} {k : RelPos} :
    k ∈ activeIndices fp i j z ↔ (metricProjSet (pairConstraintPiece fp i j k) z ∩
      metricProjSet (pairConstraintSet fp i j) z).Nonempty := by
  rw [activeIndices_def]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every active direction `k ∈ activeIndices fp i j z` has a nonempty piece `C_{i,j,k}`. -/
theorem piece_nonempty_of_mem_activeIndices {fp : Floorplan} {i j : Fin fp.numModules}
    {z : CoordSpace fp.totalDim} {k : RelPos} (hk : k ∈ activeIndices fp i j z) :
    (pairConstraintPiece fp i j k).Nonempty := by
  obtain ⟨c, hc, -⟩ := mem_activeIndices_iff.mp hk; exact ⟨c, metricProjSet_subset _ _ hc⟩

/-- When `pairConstraintPiece fp i j k` is nonempty, `k` is active at `z` iff its Hilbert convex
projection belongs to `metricProjSet (pairConstraintSet fp i j) z`. -/
theorem mem_activeIndices_iff_convexProjection_mem {fp : Floorplan} {i j : Fin fp.numModules}
    {z : CoordSpace fp.totalDim} {k : RelPos} (hne : (pairConstraintPiece fp i j k).Nonempty) :
    k ∈ activeIndices fp i j z ↔ convexProjection (pairConstraintPiece fp i j k) z ∈
      metricProjSet (pairConstraintSet fp i j) z := by
  rw [mem_activeIndices_iff, metricProjSet_eq_singleton_convexProjection hne
    (isClosed_pairConstraintPiece fp i j k) (convex_pairConstraintPiece fp i j k) z,
    singleton_inter_nonempty]

/-- Characterization of active indices via piece nonemptiness and `infDist` equality. -/
theorem mem_activeIndices_iff_nonempty_and_infDist_eq {fp : Floorplan}
    {i j : Fin fp.numModules} {z : CoordSpace fp.totalDim} {k : RelPos} :
    k ∈ activeIndices fp i j z ↔ (pairConstraintPiece fp i j k).Nonempty ∧
      infDist z (pairConstraintPiece fp i j k) = infDist z (pairConstraintSet fp i j) := by
  constructor
  · intro hk; obtain ⟨c, hc₁, hc₂⟩ := mem_activeIndices_iff.mp hk
    rw [mem_metricProjSet_iff] at hc₁ hc₂; exact ⟨⟨c, hc₁.1⟩, hc₁.2.symm.trans hc₂.2⟩
  · rintro ⟨hne, hd⟩
    rw [mem_activeIndices_iff_convexProjection_mem hne, mem_metricProjSet_iff]
    have hp := mem_metricProjSet_iff.mp (convexProjection_mem_metricProjSet hne
      (isClosed_pairConstraintPiece fp i j k) (convex_pairConstraintPiece fp i j k) z)
    exact ⟨mem_pairConstraintSet_iff.mpr ⟨k, hp.1⟩, hp.2.trans hd⟩

/-- At any feasible pair point `z_star ∈ pairConstraintSet fp i j`, `k` is active iff
`z_star ∈ pairConstraintPiece fp i j k`. -/
theorem mem_activeIndices_of_mem_pairConstraintSet_iff {fp : Floorplan} {i j : Fin fp.numModules}
    {z_star : CoordSpace fp.totalDim} (hz : z_star ∈ pairConstraintSet fp i j) {k : RelPos} :
    k ∈ activeIndices fp i j z_star ↔ z_star ∈ pairConstraintPiece fp i j k := by
  refine ⟨fun hk ↦ ?_, fun hk ↦
    mem_activeIndices_iff.mpr ⟨z_star, self_mem_metricProjSet hk, self_mem_metricProjSet hz⟩⟩
  obtain ⟨c, hc₁, hc₂⟩ := mem_activeIndices_iff.mp hk
  rw [mem_metricProjSet_iff] at hc₁ hc₂
  exact (dist_eq_zero.mp (hc₂.2.trans (infDist_zero_of_mem hz))) ▸ hc₁.1

/-- When `pairConstraintSet fp i j` is nonempty, `activeIndices fp i j z` is nonempty. -/
theorem activeIndices_nonempty {fp : Floorplan} {i j : Fin fp.numModules}
    (hne : (pairConstraintSet fp i j).Nonempty) (z : CoordSpace fp.totalDim) :
    (activeIndices fp i j z).Nonempty := by
  obtain ⟨c, hc⟩ := (isClosed_pairConstraintSet fp i j).isProximinal hne z
  rw [← metricProjSet_def, mem_metricProjSet_iff] at hc
  obtain ⟨k, hk⟩ := mem_pairConstraintSet_iff.mp hc.1
  have hle₂ : infDist z (pairConstraintSet fp i j) ≤ infDist z (pairConstraintPiece fp i j k) :=
    infDist_le_infDist_of_subset (pairConstraintSet_def fp i j ▸ subset_iUnion _ k) ⟨c, hk⟩
  exact ⟨k, mem_activeIndices_iff.mpr ⟨c, mem_metricProjSet_iff.mpr
    ⟨hk, le_antisymm (hc.2 ▸ hle₂) (infDist_le_dist_of_mem hk)⟩, mem_metricProjSet_iff.mpr hc⟩⟩

/-- Decomposition of `metricProjSet (pairConstraintSet fp i j) z` as the union of convex projections
onto active pieces `pairConstraintPiece fp i j k` (`k ∈ activeIndices fp i j z`). -/
theorem metricProjSet_pairConstraintSet_eq_biUnion (fp : Floorplan) (i j : Fin fp.numModules)
    (z : CoordSpace fp.totalDim) :
    metricProjSet (pairConstraintSet fp i j) z =
      ⋃ k ∈ activeIndices fp i j z, {convexProjection (pairConstraintPiece fp i j k) z} := by
  ext c; simp only [mem_iUnion, mem_singleton_iff]; constructor
  · intro hc; have hc' := mem_metricProjSet_iff.mp hc
    obtain ⟨k, hk⟩ := mem_pairConstraintSet_iff.mp hc'.1
    have hle₂ : infDist z (pairConstraintSet fp i j) ≤ infDist z (pairConstraintPiece fp i j k) :=
      infDist_le_infDist_of_subset (pairConstraintSet_def fp i j ▸ subset_iUnion _ k) ⟨c, hk⟩
    have hcp : c ∈ metricProjSet (pairConstraintPiece fp i j k) z :=
      mem_metricProjSet_iff.mpr ⟨hk, le_antisymm (hc'.2 ▸ hle₂) (infDist_le_dist_of_mem hk)⟩
    have hk_act : k ∈ activeIndices fp i j z := mem_activeIndices_iff.mpr ⟨c, hcp, hc⟩
    rw [metricProjSet_eq_singleton_convexProjection ⟨c, hk⟩ (isClosed_pairConstraintPiece fp i j k)
      (convex_pairConstraintPiece fp i j k) z, mem_singleton_iff] at hcp
    exact ⟨k, hk_act, hcp⟩
  · rintro ⟨k, hk, rfl⟩
    exact (mem_activeIndices_iff_convexProjection_mem
      (piece_nonempty_of_mem_activeIndices hk)).mp hk

/-- Membership in `relaxedProjSet (pairConstraintSet fp i j) lam z` is equivalent to applying
`FixedPoint.relaxedConvexProj` onto some active piece `k ∈ activeIndices fp i j z`. -/
theorem mem_relaxedProjSet_pairConstraintSet_iff_exists_activeIndices (fp : Floorplan)
    (i j : Fin fp.numModules) (lam : ℝ) (z w : CoordSpace fp.totalDim) :
    w ∈ relaxedProjSet (pairConstraintSet fp i j) lam z ↔
      ∃ k ∈ activeIndices fp i j z,
        w = FixedPoint.relaxedConvexProj (pairConstraintPiece fp i j k) lam z := by
  rw [mem_relaxedProjSet_iff, metricProjSet_pairConstraintSet_eq_biUnion]
  simp_rw [FixedPoint.relaxedConvexProj_eq_add_smul_sub, mem_iUnion, mem_singleton_iff]
  exact ⟨fun ⟨_, ⟨k, hk, rfl⟩, hwc⟩ ↦ ⟨k, hk, hwc⟩,
    fun ⟨k, hk, hw⟩ ↦ ⟨_, ⟨k, hk, rfl⟩, hw⟩⟩

/-! ### 2. Escaping Distance & Separating Distance -/

/-- Escaping distance `d_{esc}(z_star, C_{i,j})` from `z_star` to the union of complements of active
pieces `pairConstraintPiece fp i j k` (`k ∈ activeIndices fp i j z_star`). -/
noncomputable def escapingDist (fp : Floorplan) (i j : Fin fp.numModules)
    (z_star : CoordSpace fp.totalDim) : ℝ :=
  infDist z_star (⋃ k ∈ activeIndices fp i j z_star, (pairConstraintPiece fp i j k)ᶜ)

theorem escapingDist_def (fp : Floorplan) (i j : Fin fp.numModules)
    (z_star : CoordSpace fp.totalDim) : escapingDist fp i j z_star =
      infDist z_star (⋃ k ∈ activeIndices fp i j z_star, (pairConstraintPiece fp i j k)ᶜ) := by rfl

/-- Escaping distance is always nonnegative. -/
theorem escapingDist_nonneg (fp : Floorplan) (i j : Fin fp.numModules)
    (z_star : CoordSpace fp.totalDim) : 0 ≤ escapingDist fp i j z_star :=
  escapingDist_def fp i j z_star ▸ infDist_nonneg

private theorem nonempty_compl_pairConstraintPiece (fp : Floorplan) (i j : Fin fp.numModules)
    (k : RelPos) : ((pairConstraintPiece fp i j k)ᶜ).Nonempty := by
  refine ⟨mkCoord (fun _ ↦ -1) (fun _ ↦ 0), fun hmem ↦ ?_⟩
  have hx := (mem_boundaryXSet_iff.mp (mem_pairBoundarySet_iff.mp
    (mem_pairConstraintPiece_iff.mp hmem).2).1).1
  rw [xMod_mkCoord] at hx; linarith

/-- Equivalence of `escapingDist` with the minimum over active indices when `activeIndices` is
nonempty. -/
theorem escapingDist_eq_inf' {fp : Floorplan} {i j : Fin fp.numModules}
    {z_star : CoordSpace fp.totalDim} (hne : (activeIndices fp i j z_star).Nonempty) :
    escapingDist fp i j z_star = (activeIndices fp i j z_star).inf' hne fun k ↦
      infDist z_star (pairConstraintPiece fp i j k)ᶜ := by
  rw [escapingDist_def]
  exact infDist_biUnion_eq_inf' hne (fun k _ ↦ nonempty_compl_pairConstraintPiece fp i j k) z_star

/-- Every point in `ball z_star (escapingDist fp i j z_star)` belongs to every active piece. -/
theorem mem_pairConstraintPiece_of_mem_ball_escapingDist {fp : Floorplan}
    {i j : Fin fp.numModules} {z_star z : CoordSpace fp.totalDim}
    (hz : z ∈ ball z_star (escapingDist fp i j z_star)) {k : RelPos}
    (hk : k ∈ activeIndices fp i j z_star) : z ∈ pairConstraintPiece fp i j k := by
  refine ball_infDist_compl_subset (ball_subset_ball ?_ hz)
  rw [escapingDist_def]
  exact infDist_le_infDist_of_subset
    (subset_biUnion_of_mem (u := fun r ↦ (pairConstraintPiece fp i j r)ᶜ) hk)
    (nonempty_compl_pairConstraintPiece fp i j k)

/-- Every point in `closedBall z_star (escapingDist fp i j z_star)` belongs to every active piece
when `z_star ∈ pairConstraintSet fp i j`. -/
theorem mem_pairConstraintPiece_of_mem_closedBall_escapingDist {fp : Floorplan}
    {i j : Fin fp.numModules} {z_star z : CoordSpace fp.totalDim}
    (hz_star : z_star ∈ pairConstraintSet fp i j)
    (hz : z ∈ closedBall z_star (escapingDist fp i j z_star)) {k : RelPos}
    (hk : k ∈ activeIndices fp i j z_star) : z ∈ pairConstraintPiece fp i j k := by
  have hzk := (mem_activeIndices_of_mem_pairConstraintSet_iff hz_star).mp hk
  have hle : escapingDist fp i j z_star ≤ infDist z_star (pairConstraintPiece fp i j k)ᶜ := by
    rw [escapingDist_def]
    exact infDist_le_infDist_of_subset
      (subset_biUnion_of_mem (u := fun r ↦ (pairConstraintPiece fp i j r)ᶜ) hk)
      (nonempty_compl_pairConstraintPiece fp i j k)
  have hcl := closedBall_infDist_compl_subset_closure hzk (closedBall_subset_closedBall hle hz)
  rwa [(isClosed_pairConstraintPiece fp i j k).closure_eq] at hcl

/-- Separating distance `d_{sep}(z_star, C_{i,j})` from `z_star` to the union of non-active pieces
`pairConstraintPiece fp i j k` (`k ∉ activeIndices fp i j z_star`). -/
noncomputable def separatingDist (fp : Floorplan) (i j : Fin fp.numModules)
    (z_star : CoordSpace fp.totalDim) : ℝ :=
  infDist z_star (⋃ k ∈ Finset.univ \ activeIndices fp i j z_star, pairConstraintPiece fp i j k)

theorem separatingDist_def (fp : Floorplan) (i j : Fin fp.numModules)
    (z_star : CoordSpace fp.totalDim) : separatingDist fp i j z_star = infDist z_star
      (⋃ k ∈ Finset.univ \ activeIndices fp i j z_star, pairConstraintPiece fp i j k) := by rfl

/-- Separating distance is always nonnegative. -/
theorem separatingDist_nonneg (fp : Floorplan) (i j : Fin fp.numModules)
    (z_star : CoordSpace fp.totalDim) : 0 ≤ separatingDist fp i j z_star :=
  separatingDist_def fp i j z_star ▸ infDist_nonneg

/-- `separatingDist` is bounded above by the distance to any nonempty non-active piece. -/
theorem separatingDist_le_infDist_of_notMem {fp : Floorplan} {i j : Fin fp.numModules}
    {z_star : CoordSpace fp.totalDim} {k : RelPos} (hk : k ∉ activeIndices fp i j z_star)
    (hne : (pairConstraintPiece fp i j k).Nonempty) :
    separatingDist fp i j z_star ≤ infDist z_star (pairConstraintPiece fp i j k) := by
  rw [separatingDist_def]
  exact infDist_le_infDist_of_subset (subset_biUnion_of_mem (u := pairConstraintPiece fp i j)
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩)) hne

private theorem nonempty_pairConstraintPiece_L {fp : Floorplan} {i j : Fin fp.numModules}
    (hij : i ≠ j) (hw_i : 0 ≤ fp.width i) (hw_j : 0 ≤ fp.width j)
    (hw : fp.width i + fp.width j ≤ fp.dieWidth)
    (hh_i : fp.height i ≤ fp.dieHeight) (hh_j : fp.height j ≤ fp.dieHeight) :
    (pairConstraintPiece fp i j .L).Nonempty := by
  refine ⟨mkCoord (fun r ↦ if r.1 = j.1 then fp.width i else 0) (fun _ ↦ 0), ?_⟩
  have hij_val : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
  simp only [mem_pairConstraintPiece_iff, mem_nonOverlapRelSet_iff, mem_pairBoundarySet_iff,
    mem_boundaryXSet_iff, mem_boundaryYSet_iff, xMod_mkCoord, yMod_mkCoord, Fin.val_castAdd,
    hij_val, ↓reduceIte]
  exact ⟨by linarith, ⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩, ⟨hw_i, by linarith⟩,
    ⟨le_rfl, by linarith⟩⟩

private theorem nonempty_pairConstraintPiece_B {fp : Floorplan} {i j : Fin fp.numModules}
    (hij : i ≠ j) (hh_i : 0 ≤ fp.height i) (hh_j : 0 ≤ fp.height j)
    (hh : fp.height i + fp.height j ≤ fp.dieHeight)
    (hw_i : fp.width i ≤ fp.dieWidth) (hw_j : fp.width j ≤ fp.dieWidth) :
    (pairConstraintPiece fp i j .B).Nonempty := by
  refine ⟨mkCoord (fun _ ↦ 0) (fun r ↦ if r.1 = j.1 then fp.height i else 0), ?_⟩
  have hij_val : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
  simp only [mem_pairConstraintPiece_iff, mem_nonOverlapRelSet_iff, mem_pairBoundarySet_iff,
    mem_boundaryXSet_iff, mem_boundaryYSet_iff, xMod_mkCoord, yMod_mkCoord, Fin.val_castAdd,
    hij_val, ↓reduceIte]
  exact ⟨by linarith, ⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩,
    ⟨hh_i, by linarith⟩⟩

/-- When `w_i + w_j ≤ W` and `h_i + h_j ≤ H` in a positive floorplan with `i ≠ j`, all four pieces
are nonempty and `separatingDist` equals the minimum of `infDist z_star (pairConstraintPiece ...)`
over `k ∉ activeIndices fp i j z_star`. -/
theorem separatingDist_eq_inf' {fp : Floorplan} {i j : Fin fp.numModules}
    {z_star : CoordSpace fp.totalDim} (hfp : fp.IsPositive) (hij : i ≠ j)
    (hw : fp.width i + fp.width j ≤ fp.dieWidth) (hh : fp.height i + fp.height j ≤ fp.dieHeight)
    (hne : (Finset.univ \ activeIndices fp i j z_star).Nonempty) :
    separatingDist fp i j z_star = (Finset.univ \ activeIndices fp i j z_star).inf' hne fun k ↦
      infDist z_star (pairConstraintPiece fp i j k) := by
  obtain ⟨-, -, hw_pos, hh_pos⟩ := fp.isPositive_iff.mp hfp
  have hwi := (hw_pos i).le; have hwj := (hw_pos j).le
  have hhi := (hh_pos i).le; have hhj := (hh_pos j).le
  rw [separatingDist_def]; refine infDist_biUnion_eq_inf' hne (fun k _ ↦ ?_) z_star
  cases k
  · exact nonempty_pairConstraintPiece_L hij hwi hwj hw (by linarith) (by linarith)
  · exact pairConstraintPiece_swap_L fp i j ▸
      nonempty_pairConstraintPiece_L hij.symm hwj hwi (by linarith) (by linarith) (by linarith)
  · exact nonempty_pairConstraintPiece_B hij hhi hhj hh (by linarith) (by linarith)
  · exact pairConstraintPiece_swap_B fp i j ▸
      nonempty_pairConstraintPiece_B hij.symm hhj hhi (by linarith) (by linarith) (by linarith)

/-- Positivity of `separatingDist fp i j z_star` at any feasible pair point
`z_star ∈ pairConstraintSet fp i j` of a positive floorplan with `i ≠ j`. -/
theorem separatingDist_pos {fp : Floorplan} {i j : Fin fp.numModules}
    {z_star : CoordSpace fp.totalDim} (hfp : fp.IsPositive) (hij : i ≠ j)
    (hz : z_star ∈ pairConstraintSet fp i j) : 0 < separatingDist fp i j z_star := by
  obtain ⟨-, -, hw_pos, hh_pos⟩ := fp.isPositive_iff.mp hfp
  let S := Finset.univ \ activeIndices fp i j z_star
  let U := ⋃ k ∈ S, pairConstraintPiece fp i j k
  have hU_cl : IsClosed U := isClosed_biUnion_finset fun k _ ↦ isClosed_pairConstraintPiece fp i j k
  have hz_not : z_star ∉ U := fun hmem ↦ by
    obtain ⟨k, hkS, hzk⟩ := mem_iUnion₂.mp hmem
    exact (Finset.mem_sdiff.mp hkS).2 ((mem_activeIndices_of_mem_pairConstraintSet_iff hz).mpr hzk)
  have hU_ne : U.Nonempty := by
    obtain ⟨k₀, hk₀⟩ := mem_pairConstraintSet_iff.mp hz
    obtain ⟨hno, hb⟩ := mem_pairConstraintPiece_iff.mp hk₀
    obtain ⟨hxi, hyi, hxj, hyj⟩ := mem_pairBoundarySet_iff.mp hb
    rw [mem_boundaryXSet_iff] at hxi hxj; rw [mem_boundaryYSet_iff] at hyi hyj
    have hwi := hw_pos i; have hwj := hw_pos j; have hhi := hh_pos i; have hhj := hh_pos j
    cases k₀ with
    | L =>
      rw [mem_nonOverlapRelSet_iff] at hno
      obtain ⟨w, hwR⟩ := pairConstraintPiece_swap_L fp i j ▸ nonempty_pairConstraintPiece_L
        hij.symm hwj.le hwi.le (by linarith) (by linarith) (by linarith)
      exact ⟨w, mem_biUnion (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hR ↦
        Set.disjoint_left.mp (disjoint_pairConstraintPiece_L_R (by linarith)) hk₀
          ((mem_activeIndices_of_mem_pairConstraintSet_iff hz).mp hR)⟩) hwR⟩
    | R =>
      rw [mem_nonOverlapRelSet_iff] at hno
      obtain ⟨w, hwL⟩ := nonempty_pairConstraintPiece_L hij hwi.le hwj.le
        (by linarith) (by linarith) (by linarith)
      exact ⟨w, mem_biUnion (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hL ↦
        Set.disjoint_left.mp (disjoint_pairConstraintPiece_L_R (by linarith))
          ((mem_activeIndices_of_mem_pairConstraintSet_iff hz).mp hL) hk₀⟩) hwL⟩
    | B =>
      rw [mem_nonOverlapRelSet_iff] at hno
      obtain ⟨w, hwA⟩ := pairConstraintPiece_swap_B fp i j ▸ nonempty_pairConstraintPiece_B
        hij.symm hhj.le hhi.le (by linarith) (by linarith) (by linarith)
      exact ⟨w, mem_biUnion (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hA ↦
        Set.disjoint_left.mp (disjoint_pairConstraintPiece_B_A (by linarith)) hk₀
          ((mem_activeIndices_of_mem_pairConstraintSet_iff hz).mp hA)⟩) hwA⟩
    | A =>
      rw [mem_nonOverlapRelSet_iff] at hno
      obtain ⟨w, hwB⟩ := nonempty_pairConstraintPiece_B hij hhi.le hhj.le
        (by linarith) (by linarith) (by linarith)
      exact ⟨w, mem_biUnion (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hB ↦
        Set.disjoint_left.mp (disjoint_pairConstraintPiece_B_A (by linarith))
          ((mem_activeIndices_of_mem_pairConstraintSet_iff hz).mp hB) hk₀⟩) hwB⟩
  exact separatingDist_def fp i j z_star ▸ (hU_cl.notMem_iff_infDist_pos hU_ne).mp hz_not

/-! ### 3. Rough Attraction Radius & k = 1 Attraction Radius -/

/-- Rough attraction radius `min(d_{sep}(z_star, C_{i,j}), d_{esc}(z_star, C_{i,j}))`. -/
noncomputable def roughAttractionRadius (fp : Floorplan) (i j : Fin fp.numModules)
    (z_star : CoordSpace fp.totalDim) : ℝ :=
  min (separatingDist fp i j z_star) (escapingDist fp i j z_star)

theorem roughAttractionRadius_def (fp : Floorplan) (i j : Fin fp.numModules)
    (z_star : CoordSpace fp.totalDim) : roughAttractionRadius fp i j z_star =
      min (separatingDist fp i j z_star) (escapingDist fp i j z_star) := by rfl

/-- Rough attraction radius is always nonnegative. -/
theorem roughAttractionRadius_nonneg (fp : Floorplan) (i j : Fin fp.numModules)
    (z_star : CoordSpace fp.totalDim) : 0 ≤ roughAttractionRadius fp i j z_star := by
  rw [roughAttractionRadius_def]
  exact le_min (separatingDist_nonneg fp i j z_star) (escapingDist_nonneg fp i j z_star)

/-- Active-index invariance on the rough attraction ball: for any fixed point `z_star` of
`relaxedProjSet (pairConstraintSet fp i j) lam` (`lam ≠ 0`) and any
`z ∈ ball z_star (roughAttractionRadius fp i j z_star)`, `activeIndices fp i j z` equals
`activeIndices fp i j z_star`. -/
theorem activeIndices_eq_of_mem_ball_rough {fp : Floorplan} {i j : Fin fp.numModules} {lam : ℝ}
    (hlam : lam ≠ 0) {z_star z : CoordSpace fp.totalDim}
    (hz_star : z_star ∈ setValuedFixedPoints (relaxedProjSet (pairConstraintSet fp i j) lam))
    (hz : z ∈ ball z_star (roughAttractionRadius fp i j z_star)) :
    activeIndices fp i j z = activeIndices fp i j z_star := by
  have hz_mem := (mem_setValuedFixedPoints_relaxedProjSet_iff hlam).mp hz_star
  rw [mem_ball, roughAttractionRadius_def, lt_min_iff] at hz
  obtain ⟨hlt_sep, hlt_esc⟩ := hz
  obtain ⟨k₀, hk₀⟩ := activeIndices_nonempty ⟨z_star, hz_mem⟩ z_star
  have hz_set : z ∈ pairConstraintSet fp i j := mem_pairConstraintSet_iff.mpr
    ⟨k₀, mem_pairConstraintPiece_of_mem_ball_escapingDist (mem_ball.mpr hlt_esc) hk₀⟩
  ext k; refine ⟨fun hk ↦ ?_, fun hk ↦ (mem_activeIndices_of_mem_pairConstraintSet_iff hz_set).mpr
    (mem_pairConstraintPiece_of_mem_ball_escapingDist (mem_ball.mpr hlt_esc) hk)⟩
  by_contra hnot
  obtain ⟨hne, hd⟩ := mem_activeIndices_iff_nonempty_and_infDist_eq.mp hk
  rw [infDist_zero_of_mem hz_set] at hd
  have hle := (separatingDist_le_infDist_of_notMem hnot hne).trans
    (infDist_le_infDist_add_dist (y := z))
  rw [hd, zero_add, dist_comm] at hle; exact hlt_sep.not_ge hle

/-- At most one horizontal direction `{.L, .R}` and at most one vertical direction `{.B, .A}` can
be active at a feasible point in a positive floorplan. -/
theorem card_activeIndices_inter_LR_BA {fp : Floorplan} {i j : Fin fp.numModules}
    {z_star : CoordSpace fp.totalDim} (hfp : fp.IsPositive)
    (hz : z_star ∈ pairConstraintSet fp i j) :
    ((activeIndices fp i j z_star ∩ ({RelPos.L, RelPos.R} : Finset RelPos)).card ≤ 1) ∧
      ((activeIndices fp i j z_star ∩ ({RelPos.B, RelPos.A} : Finset RelPos)).card ≤ 1) := by
  obtain ⟨-, -, hw_pos, hh_pos⟩ := fp.isPositive_iff.mp hfp
  have hwi := hw_pos i; have hwj := hw_pos j; have hhi := hh_pos i; have hhj := hh_pos j
  have hLR : ¬ (.L ∈ activeIndices fp i j z_star ∧ .R ∈ activeIndices fp i j z_star) :=
    fun ⟨hL, hR⟩ ↦ Set.disjoint_left.mp (disjoint_pairConstraintPiece_L_R (by linarith))
      ((mem_activeIndices_of_mem_pairConstraintSet_iff hz).mp hL)
      ((mem_activeIndices_of_mem_pairConstraintSet_iff hz).mp hR)
  have hBA : ¬ (.B ∈ activeIndices fp i j z_star ∧ .A ∈ activeIndices fp i j z_star) :=
    fun ⟨hB, hA⟩ ↦ Set.disjoint_left.mp (disjoint_pairConstraintPiece_B_A (by linarith))
      ((mem_activeIndices_of_mem_pairConstraintSet_iff hz).mp hB)
      ((mem_activeIndices_of_mem_pairConstraintSet_iff hz).mp hA)
  refine ⟨Finset.card_le_one.mpr fun a ha b hb ↦ ?_, Finset.card_le_one.mpr fun a ha b hb ↦ ?_⟩
  · obtain ⟨_, _⟩ := Finset.mem_inter.mp ha; obtain ⟨_, _⟩ := Finset.mem_inter.mp hb
    cases a <;> cases b <;> simp_all
  · obtain ⟨_, _⟩ := Finset.mem_inter.mp ha; obtain ⟨_, _⟩ := Finset.mem_inter.mp hb
    cases a <;> cases b <;> simp_all

/-- At any fixed point `z_star` of `relaxedProjSet (pairConstraintSet fp i j) lam` (`lam ≠ 0`) in a
positive floorplan, `1 ≤ (activeIndices fp i j z_star).card ≤ 2`. -/
theorem card_activeIndices_bounds {fp : Floorplan} {i j : Fin fp.numModules} {lam : ℝ}
    (hfp : fp.IsPositive) (hlam : lam ≠ 0) {z_star : CoordSpace fp.totalDim}
    (hz_star : z_star ∈ setValuedFixedPoints (relaxedProjSet (pairConstraintSet fp i j) lam)) :
    1 ≤ (activeIndices fp i j z_star).card ∧ (activeIndices fp i j z_star).card ≤ 2 := by
  have hz := (mem_setValuedFixedPoints_relaxedProjSet_iff hlam).mp hz_star
  obtain ⟨h1, h2⟩ := card_activeIndices_inter_LR_BA hfp hz
  have hsplit : activeIndices fp i j z_star =
      (activeIndices fp i j z_star ∩ ({RelPos.L, RelPos.R} : Finset RelPos)) ∪
        (activeIndices fp i j z_star ∩ ({RelPos.B, RelPos.A} : Finset RelPos)) := by
    ext k; cases k <;> simp
  exact ⟨Finset.one_le_card.mpr (activeIndices_nonempty ⟨z_star, hz⟩ z_star),
    hsplit ▸ (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)⟩

/-- Dichotomy `|K_{i,j}(z_star)| = 1 ∨ |K_{i,j}(z_star)| = 2` for fixed points in a positive
floorplan. -/
theorem card_activeIndices_eq_one_or_two {fp : Floorplan} {i j : Fin fp.numModules} {lam : ℝ}
    (hfp : fp.IsPositive) (hlam : lam ≠ 0) {z_star : CoordSpace fp.totalDim}
    (hz_star : z_star ∈ setValuedFixedPoints (relaxedProjSet (pairConstraintSet fp i j) lam)) :
    (activeIndices fp i j z_star).card = 1 ∨ (activeIndices fp i j z_star).card = 2 := by
  have hb := card_activeIndices_bounds hfp hlam hz_star; omega

/-- Improved attraction radius when `|K_{i,j}(z_star)| = 1`:
`min(d_{sep}(z_star, C_{i,j}), (d_{sep}(z_star, C_{i,j}) + d_{esc}(z_star, C_{i,j})) / 2)`. -/
noncomputable def k1AttractionRadius (fp : Floorplan) (i j : Fin fp.numModules)
    (z_star : CoordSpace fp.totalDim) : ℝ :=
  min (separatingDist fp i j z_star)
    ((separatingDist fp i j z_star + escapingDist fp i j z_star) / 2)

theorem k1AttractionRadius_def (fp : Floorplan) (i j : Fin fp.numModules)
    (z_star : CoordSpace fp.totalDim) : k1AttractionRadius fp i j z_star =
      min (separatingDist fp i j z_star)
        ((separatingDist fp i j z_star + escapingDist fp i j z_star) / 2) := by rfl

/-- Positivity of `k1AttractionRadius` at any fixed point of `relaxedProjSet` (`lam ≠ 0`) for
distinct modules in a positive floorplan. -/
theorem k1AttractionRadius_pos {fp : Floorplan} {i j : Fin fp.numModules} {lam : ℝ}
    (hfp : fp.IsPositive) (hij : i ≠ j) (hlam : lam ≠ 0) {z_star : CoordSpace fp.totalDim}
    (hz_star : z_star ∈ setValuedFixedPoints (relaxedProjSet (pairConstraintSet fp i j) lam)) :
    0 < k1AttractionRadius fp i j z_star := by
  have hsep := separatingDist_pos hfp hij
    ((mem_setValuedFixedPoints_relaxedProjSet_iff hlam).mp hz_star)
  have hesc := escapingDist_nonneg fp i j z_star
  rw [k1AttractionRadius_def, lt_min_iff]; exact ⟨hsep, by linarith⟩

/-- Active-index invariance on `ball z_star (k1AttractionRadius fp i j z_star)` when
`|K_{i,j}(z_star)| = 1`. -/
theorem activeIndices_eq_of_mem_ball_k1 {fp : Floorplan} {i j : Fin fp.numModules} {lam : ℝ}
    (hlam : lam ≠ 0) {z_star z : CoordSpace fp.totalDim}
    (hz_star : z_star ∈ setValuedFixedPoints (relaxedProjSet (pairConstraintSet fp i j) lam))
    (hcard : (activeIndices fp i j z_star).card = 1)
    (hz : z ∈ ball z_star (k1AttractionRadius fp i j z_star)) :
    activeIndices fp i j z = activeIndices fp i j z_star := by
  have hz_mem := (mem_setValuedFixedPoints_relaxedProjSet_iff hlam).mp hz_star
  obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp hcard
  have hk_act : k ∈ activeIndices fp i j z_star := hk_eq ▸ Finset.mem_singleton_self k
  have hzk := (mem_activeIndices_of_mem_pairConstraintSet_iff hz_mem).mp hk_act
  rw [mem_ball, k1AttractionRadius_def, lt_min_iff] at hz; obtain ⟨hlt_sep, hlt_avg⟩ := hz
  let d_sep := separatingDist fp i j z_star; let d_esc := escapingDist fp i j z_star
  have hd_esc_nn : 0 ≤ d_esc := escapingDist_nonneg fp i j z_star
  have hinf_k : infDist z (pairConstraintPiece fp i j k) < d_sep - dist z z_star := by
    by_cases hle : dist z z_star ≤ d_esc
    · rw [infDist_zero_of_mem (mem_pairConstraintPiece_of_mem_closedBall_escapingDist hz_mem
        (mem_closedBall.mpr hle) hk_act)]; linarith
    · push Not at hle
      have hd_pos : 0 < dist z z_star := hd_esc_nn.trans_lt hle
      let t : ℝ := d_esc / dist z z_star
      let w : CoordSpace fp.totalDim := z_star + t • (z - z_star)
      have hdw : dist w z_star = d_esc := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg hd_esc_nn hd_pos.le), ← dist_eq_norm,
          div_mul_cancel₀ _ hd_pos.ne']
      have hw_p := mem_pairConstraintPiece_of_mem_closedBall_escapingDist hz_mem
        (mem_closedBall.mpr hdw.le) hk_act
      have hsub : z - w = (1 - t) • (z - z_star) := by dsimp [w]; module
      have hzw : dist z w = dist z z_star - d_esc := by
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr ((div_le_one hd_pos).mpr hle.le)), ← dist_eq_norm,
          sub_mul, one_mul, div_mul_cancel₀ _ hd_pos.ne']
      exact (infDist_le_dist_of_mem hw_p).trans_lt (by linarith)
  have hsub : activeIndices fp i j z ⊆ {k} := fun k' hk' ↦ by
    rw [Finset.mem_singleton]; by_contra hne_k
    have hnot : k' ∉ activeIndices fp i j z_star := by simp [hk_eq, hne_k]
    obtain ⟨hne', hd'⟩ := mem_activeIndices_iff_nonempty_and_infDist_eq.mp hk'
    have hle_set := infDist_le_infDist_of_subset (x := z)
      (pairConstraintSet_def fp i j ▸ subset_iUnion _ k) ⟨z_star, hzk⟩
    have h2 := (separatingDist_le_infDist_of_notMem hnot hne').trans
      (infDist_le_infDist_add_dist (y := z))
    rw [dist_comm] at h2; linarith [hd'.trans_le hle_set]
  exact hk_eq ▸ ((activeIndices_nonempty ⟨z_star, hz_mem⟩ z).subset_singleton_iff).mp hsub

end
end Papers.arxiv_2406_03165
