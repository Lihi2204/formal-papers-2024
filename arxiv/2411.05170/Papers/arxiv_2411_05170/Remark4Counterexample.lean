module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Grošelj, Hendrik Speleers, "Using
   Geometric Symmetries to Achieve Super-Smoothness for Cubic Powell-Sabin Splines",
   arXiv:2411.05170 (v1), https://arxiv.org/abs/2411.05170. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05170.ReducedBasisProps

/-!
# Counterexample for Neighborhood $C^2$ Continuity at a Split Point (Remark 4)

This module constructs an explicit witness showing that the bisector $C^2$ matching conditions of
Remark 4 (`\label{rem:c2_smoothness_et}`, line 383 of
`ps3_symmetries.tex`) yield equality of derivatives up to order $2$
at the split point $v_{ijk}$ and Fréchet differentiability of `fderiv ℝ (extendDomain S.1)` at
$v_{ijk}$, without implying `ContDiffAt ℝ 2 (extendDomain S.1) v_{ijk}` in Mathlib's
open-neighborhood sense.

## Main declarations (`namespace Papers.arxiv_2411_05170`)

- `rem_c2_smoothness_et_not_contDiffAt_witness`: on `mixedRefinement`, the super-smooth edge basis
  function $B_{01,2}^e$ on the shared edge of macro-triangle `0` is $C^2$ across all three
  bisectors of triangle `0` and has `DifferentiableAt ℝ (fderiv ℝ (extendDomain S.1))
  (mixedRefinement.triSplit 0)`, yet `¬ ContDiffAt ℝ 2 (extendDomain S.1)
  (mixedRefinement.triSplit 0)`.

## Source correspondence

- `ps3_symmetries.tex` (`arXiv:2411.05170v1`), Section 3.1,
  Remark 4 (`\label{rem:c2_smoothness_et}`, lines 381--384).

## Formalization Notes

- **Remark 4 (`\label{rem:c2_smoothness_et}`, line 383)**: proves the discrepancy documented in
  `README.md#formalization-notes`.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2411_05170

private lemma triVertexSet_eq_three''' (T : Affine.Triangle ℝ E2) :
    SimplexSpline.triVertexSet T = {T.points 0, T.points 1, T.points 2} := by
  ext x
  rw [SimplexSpline.mem_triVertexSet_iff_exists]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨m, hm⟩ ↦ by fin_cases m <;> simp [← hm],
    by rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩

/-- **Remark 4 (`\label{rem:c2_smoothness_et}`, counterexample for neighborhood $C^2$)**:
on the concrete mixed refinement `mixedRefinement`, there exists a spline
`S : C1SplineSpace mixedRefinement` (specifically `ssBasisEdge` on the shared edge of triangle `0`)
which satisfies `IsSmoothAcrossEdge 2` across all three bisectors of macro-triangle `0` and
`DifferentiableAt ℝ (fderiv ℝ (extendDomain S.1)) (mixedRefinement.triSplit 0)` (the exact sense of
Remark 4), yet fails Mathlib's open-neighborhood `ContDiffAt ℝ 2` at `mixedRefinement.triSplit 0`
because the radial edge `[v_0, v_{012}]` meets every neighborhood of `v_{012}` while
$\mathcal{B}[S|_{t_{0,1,2}}](v_0, v_1, v_2) = 1 \ne 0 =
\mathcal{B}[S|_{t_{0,2,1}}](v_0, v_1, v_2)$. -/
theorem rem_c2_smoothness_et_not_contDiffAt_witness :
    ∃ S : C1SplineSpace mixedRefinement,
      (∀ p : SubTriIdx, IsSmoothAcrossEdge 2
        (mixedRefinement.subTriangle 0 (psPt0 mixedTriangulation (0, p))
          (psPt1 mixedTriangulation (0, p)) (psEdge_mem_triEdgeSet' 0 p))
        (mixedRefinement.subTriangle 0 (psPt1 mixedTriangulation (0, p))
          (psPt0 mixedTriangulation (0, p)) (psEdge_mem_triEdgeSet' 0 (subTriSwap p)))
        (extendDomain S.1)) ∧
      DifferentiableAt ℝ (fderiv ℝ (extendDomain S.1)) (mixedRefinement.triSplit 0) ∧
      ¬ ContDiffAt ℝ 2 (extendDomain S.1) (mixedRefinement.triSplit 0) := by
  obtain ⟨q⟩ := nonempty_vertexTriangles mixedRefinement
  let B := ssBasisEdge mixedRefinement q (0 : Fin 2) ⟨(0, 1), by decide⟩
  have hnot : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
  have he_eq : s((mixedTriangulation 1).points 0, (mixedTriangulation 1).points 1) =
      s((mixedTriangulation 0).points 0, (mixedTriangulation 0).points 1) := by
    simp [mixedTriangulation_zero_points, mixedTriangulation_one_points]
  have hss_eq : B = ssBasisEdgeInterior mixedRefinement q 0 1 0 1 2 0 1 2
      (by decide) (by decide) :=
    ssBasisEdge_eq_interior mixedRefinement q hnot (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) he_eq
  have hpro := pro_c2_smoothness_be mixedRefinement q hnot
    (i := 0) (j := 1) (k := 2) (i' := 0) (j' := 1) (k' := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) he_eq
  have hnot_cd : ¬ ContDiffAt ℝ 2 (extendDomain B.1) (mixedRefinement.triSplit 0) := by
    intro hcd
    obtain ⟨U, hU_nhds, hU_cd⟩ := hcd.contDiffOn le_rfl (by decide)
    rw [mem_nhds_iff] at hU_nhds
    obtain ⟨V, hVU, hV_open, hVc⟩ := hU_nhds
    let c := mixedRefinement.triSplit 0
    let v0 := (mixedTriangulation 0).points 0
    let v1 := (mixedTriangulation 0).points 1
    let v2 := (mixedTriangulation 0).points 2
    have hcdV : ContDiffOn ℝ 2 (extendDomain B.1) V := hU_cd.mono hVU
    have htend : Tendsto (fun t : ℝ ↦ (1 - t) • c + t • v0) (𝓝 (0 : ℝ)) (𝓝 c) := by
      have hcont : Continuous (fun t : ℝ ↦ (1 - t) • c + t • v0) :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (htend (hV_open.mem_nhds hVc))
    let t₁ : ℝ := min (1 / 4) (δ / 4)
    let t₂ : ℝ := min (1 / 2) (δ / 2)
    have ht₁_pos : 0 < t₁ := lt_min (by norm_num) (by positivity)
    have ht₂_pos : 0 < t₂ := lt_min (by norm_num) (by positivity)
    have ht₁_lt_one : t₁ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have ht₂_lt_one : t₂ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have ht₁_lt_t₂ : t₁ < t₂ := by
      dsimp only [t₁, t₂]
      rcases le_total (1 / 2 : ℝ) (δ / 2) with h | h
      · rw [min_eq_left h, min_eq_left (by linarith)]; norm_num
      · rw [min_eq_right h, min_eq_right (by linarith)]; linarith
    have ht₁_V : (1 - t₁) • c + t₁ • v0 ∈ V := by
      refine hδ_ball ?_
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht₁_pos.le]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have ht₂_V : (1 - t₂) • c + t₂ • v0 ∈ V := by
      refine hδ_ball ?_
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht₂_pos.le]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have he1 := SimplexSpline.edge_mem_triEdgeSet_of_ne (mixedTriangulation 0)
      (by decide : (0 : Fin 3) ≠ 1)
    have he2 := SimplexSpline.edge_mem_triEdgeSet_of_ne (mixedTriangulation 0)
      (by decide : (0 : Fin 3) ≠ 2)
    let P₁ := subTriPoly mixedRefinement B 0 v0 v1 he1
    let P₂ := subTriPoly mixedRefinement B 0 v0 v2 he2
    have hP1 : ContDiff ℝ 2 P₁.1 := (SimplexSpline.contDiff_of_mem_polyFun2 P₁.2).of_le le_top
    have hP2 : ContDiff ℝ 2 P₂.1 := (SimplexSpline.contDiff_of_mem_polyFun2 P₂.2).of_le le_top
    have hinter := mixedRefinement.subTriangle_closedSimplex_inter_adjacent 0
      (triVertexSet_eq_three''' _) he1 he2
    have hbl_zero : ∀ t : ℝ, 0 < t → t < 1 → (1 - t) • c + t • v0 ∈ V →
        cubicBlossom (P₁ - P₂) ((1 - t) • c + t • v0) v1 v2 = 0 := fun t ht0 ht1 hyV ↦ by
      let y := (1 - t) • c + t • v0
      have hy_seg : y ∈ segment ℝ v0 c := by
        rw [segment_symm, segment_eq_image]
        exact ⟨t, ⟨ht0.le, ht1.le⟩, rfl⟩
      have hdk : ∀ k ≤ 2, iteratedFDeriv ℝ k P₁.1 y = iteratedFDeriv ℝ k P₂.1 y := fun k hk ↦
        SimplexSpline.iteratedFDeriv_eq_on_edge_of_contDiffOn hinter hV_open hcdV hP1 hP2
          (fun z hz ↦ (extendDomain_apply_mem B.1 _).trans
            (subTriPoly_apply _ B 0 he1 (Affine.Simplex.openSimplex_subset_closedSimplex _
              hz)).symm)
          (fun z hz ↦ (extendDomain_apply_mem B.1 _).trans
            (subTriPoly_apply _ B 0 he2 (Affine.Simplex.openSimplex_subset_closedSimplex _
              hz)).symm)
          k hk y ⟨hy_seg, hyV⟩
      have h0 : (P₁ - P₂).1 y = 0 := by
        have h0' := congrArg (fun M ↦ M ![]) (hdk 0 (by decide))
        simp only [iteratedFDeriv_zero_apply] at h0'
        exact sub_eq_zero.mpr h0'
      have h1 : fderiv ℝ (P₁ - P₂).1 y = 0 := by
        have h1' := hdk 1 (by decide)
        rw [show (P₁ - P₂).1 = P₁.1 - P₂.1 from rfl, fderiv_sub
          ((hP1.differentiable (by decide)) y) ((hP2.differentiable (by decide)) y)]
        ext w
        exact sub_eq_zero.mpr (by
          simpa [iteratedFDeriv_one_apply] using congrArg (fun M ↦ M ![w]) h1')
      have h2 : iteratedFDeriv ℝ 2 (P₁ - P₂).1 y = 0 := by
        have h2' := hdk 2 le_rfl
        rw [show (P₁ - P₂).1 = P₁.1 - P₂.1 from rfl, iteratedFDeriv_sub hP1 hP2]
        exact sub_eq_zero.mpr h2'
      rw [cubicBlossom_one_same_eq_iteratedFDeriv_two (P₁ - P₂) h0 h1, h2]
      simp
    have hg1 : (1 - t₁) * cubicBlossom (P₁ - P₂) c v1 v2 +
        t₁ * cubicBlossom (P₁ - P₂) v0 v1 v2 = 0 := by
      rw [← cubicBlossom_affine_fst]
      exact hbl_zero t₁ ht₁_pos ht₁_lt_one ht₁_V
    have hg2 : (1 - t₂) * cubicBlossom (P₁ - P₂) c v1 v2 +
        t₂ * cubicBlossom (P₁ - P₂) v0 v1 v2 = 0 := by
      rw [← cubicBlossom_affine_fst]
      exact hbl_zero t₂ ht₂_pos ht₂_lt_one ht₂_V
    have hD_zero : cubicBlossom (P₁ - P₂) v0 v1 v2 = 0 := by
      have hcomb : (t₁ - t₂) * cubicBlossom (P₁ - P₂) v0 v1 v2 = 0 := by
        have e := congrArg₂ (fun x y ↦ (1 - t₂) * x - (1 - t₁) * y) hg1 hg2
        linarith
      exact (mul_eq_zero.mp hcomb).resolve_left (sub_ne_zero.mpr ht₁_lt_t₂.ne)
    have hb1 := blossom_inter_be_t1 mixedRefinement q hnot
      (i := 0) (j := 1) (k := 2) (i' := 0) (j' := 1) (k' := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) he_eq
      zero_mem_symTriangles_mixedRefinement
    have hb2 := blossom_inter_be_t2 mixedRefinement q hnot
      (i := 0) (j := 1) (k := 2) (i' := 0) (j' := 1) (k' := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) he_eq
      zero_mem_symTriangles_mixedRefinement
    rw [← hss_eq] at hb1 hb2
    have hdiff_val : cubicBlossom (P₁ - P₂) v0 v1 v2 = 1 := by
      change cubicBlossom (P₁ - P₂) ((mixedTriangulation 0).points 0)
        ((mixedTriangulation 0).points 1) ((mixedTriangulation 0).points 2) = 1
      rw [map_sub]
      change cubicBlossom P₁ ((mixedTriangulation 0).points 0) ((mixedTriangulation 0).points 1)
          ((mixedTriangulation 0).points 2) -
        cubicBlossom P₂ ((mixedTriangulation 0).points 0) ((mixedTriangulation 0).points 1)
          ((mixedTriangulation 0).points 2) = 1
      dsimp only [P₁, P₂, v0, v1, v2]
      rw [hb1, hb2, sub_zero]
    linarith
  exact ⟨B, by rw [hss_eq]; exact hpro.1.1, by rw [hss_eq]; exact hpro.1.2, hnot_cd⟩

end Papers.arxiv_2411_05170
