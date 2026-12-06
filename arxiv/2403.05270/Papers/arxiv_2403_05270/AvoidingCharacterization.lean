module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rom Pinchasi, "A Note on Lenses in
   Arrangements of Pairwise Intersecting Circles in the Plane", arXiv:2403.05270,
   https://arxiv.org/abs/2403.05270, DOI: https://doi.org/10.37236/12054. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2403_05270.TripleIntersection

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Characterization of Avoiding Edges in the Red-Blue Circle Graph

Formalizes the inflation reduction and Theorem 4 (`\label{theorem:main}`) in Section 1
(lines 266–271) and Section 2 (lines 275–313, 404–407) of Rom Pinchasi,
*"A note on lenses in arrangements of pairwise intersecting circles in the plane"*
(`arXiv:2403.05270`):

* **Inflation elimination (`exists_triple_mem_of_four_avoiding`)**:
  four pairwise intersecting circles `C₁, C₂, C₃, C₄` with `NoNestedDiscs`, clockwise strictly
  convex centers, and edges `(C₁, C₂)` and `(C₃, C₄)` must share a common triple point; otherwise
  inflating `C₁` about `A₁` until it first meets a vertex of `{C₂, C₃, C₄}` preserves pairwise
  intersection, `NoNestedDiscs`, and both edges while forcing `AreExternallyTouching C₁* C₃` at
  radius `R* > C₁.radius`, contradicting `C₁ ∩ C₃ ≠ ∅`.
* **Theorem 4 (`avoidingEdges_characterization`, `not_hasAvoidingEdges_of_no_touching`)**:
  every pair of avoiding edges in `circleGraph F` (under `IsPairwiseIntersecting F` and
  `NoNestedDiscs F`) consists of two opposite red lens edges of a clockwise strictly convex
  quadrilateral whose diagonals are externally touching pairs at a common point `M`.

## Main declarations

* `Papers.arxiv_2403_05270.avoidingEdges_characterization`
* `Papers.arxiv_2403_05270.not_hasAvoidingEdges_of_no_touching`

## Source correspondence

* `lenses_int_circles.tex` (Section 1, lines 266–271, and
  Section 2, lines 275–313 & 404–407, Theorem 4 `\label{theorem:main}`; Abstract & Section 3,
  lines 117–121 & 418–420 for `not_hasAvoidingEdges_of_no_touching`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_05270

open EuclideanGeometry Set
open scoped EuclideanGeometry

/-! ### 4. Inflation Argument Eliminating the No-Triple-Intersection Case -/

private lemma crossing_cos_bounds {r₁ r₂ d : ℝ} (hr₁ : 0 < r₁) (hd : 0 < d)
    (habs : |r₁ - r₂| < d) (hsum : d < r₁ + r₂) :
    -1 < (r₁ ^ 2 + d ^ 2 - r₂ ^ 2) / (2 * d * r₁) ∧
      (r₁ ^ 2 + d ^ 2 - r₂ ^ 2) / (2 * d * r₁) < 1 := by
  have hden : 0 < 2 * d * r₁ := by positivity
  obtain ⟨h1, h2⟩ := abs_lt.mp habs
  exact ⟨(lt_div_iff₀ hden).mpr (by nlinarith), (div_lt_iff₀ hden).mpr (by nlinarith)⟩

/-- Four pairwise intersecting circles `C₁, C₂, C₃, C₄` with `NoNestedDiscs`, clockwise strictly
convex centers, and edges `(C₁, C₂)` and `(C₃, C₄)` must possess a triple intersection point;
otherwise inflating `C₁` until it first meets a vertex of `{C₂, C₃, C₄}` produces a valid
four-circle configuration in which the inflated `C₁*` externally touches `C₃`, contradicting
`C₁ ∩ C₃ ≠ ∅`. -/
private lemma exists_triple_mem_of_four_avoiding {C₁ C₂ C₃ C₄ : Circle} [DecidableEq Circle]
    (hpi : IsPairwiseIntersecting ({C₁, C₂, C₃, C₄} : Finset Circle))
    (hnest : NoNestedDiscs ({C₁, C₂, C₃, C₄} : Finset Circle))
    (hcw : (⟨![C₁.center, C₂.center, C₃.center, C₄.center]⟩ :
      Polygon Plane 4).reverse.IsStrictlyPosConvex stdPlaneOrientation)
    (he12 : IsLensIn ({C₁, C₂, C₃, C₄} : Finset Circle) C₁ C₂ ∨ AreExternallyTouching C₁ C₂)
    (he34 : IsLensIn ({C₁, C₂, C₃, C₄} : Finset Circle) C₃ C₄ ∨ AreExternallyTouching C₃ C₄) :
    ∃ M : Plane,
      (M ∈ (C₁ : Set Plane) ∧ M ∈ (C₂ : Set Plane) ∧ M ∈ (C₃ : Set Plane)) ∨
      (M ∈ (C₁ : Set Plane) ∧ M ∈ (C₂ : Set Plane) ∧ M ∈ (C₄ : Set Plane)) ∨
      (M ∈ (C₁ : Set Plane) ∧ M ∈ (C₃ : Set Plane) ∧ M ∈ (C₄ : Set Plane)) ∨
      (M ∈ (C₂ : Set Plane) ∧ M ∈ (C₃ : Set Plane) ∧ M ∈ (C₄ : Set Plane)) := by
  classical
  by_contra hno_triple
  push Not at hno_triple
  let F : Finset Circle := {C₁, C₂, C₃, C₄}
  have h1F : C₁ ∈ F := by simp [F]
  have h2F : C₂ ∈ F := by simp [F]
  have h3F : C₃ ∈ F := by simp [F]
  have h4F : C₄ ∈ F := by simp [F]
  obtain ⟨hFrad, hFinter⟩ := isPairwiseIntersecting_iff.mp hpi
  have hnestF := noNestedDiscs_iff.mp hnest
  have hr₁ : 0 < C₁.radius := hFrad C₁ h1F
  have hr₂ : 0 < C₂.radius := hFrad C₂ h2F
  have hr₃ : 0 < C₃.radius := hFrad C₃ h3F
  have hr₄ : 0 < C₄.radius := hFrad C₄ h4F
  obtain ⟨hω13, hω14, hω43, hω23, hω24, _, _⟩ := clockwise_quad_areaForms hcw
  have hA12 : C₁.center ≠ C₂.center := fun h ↦ by
    rw [h, vsub_self, map_zero, LinearMap.zero_apply] at hω13; exact lt_irrefl 0 hω13
  have hA13 : C₁.center ≠ C₃.center := fun h ↦ by
    rw [h, stdPlaneOrientation.areaForm_apply_self] at hω13; exact lt_irrefl 0 hω13
  have hA14 : C₁.center ≠ C₄.center := fun h ↦ by
    rw [h, stdPlaneOrientation.areaForm_apply_self] at hω14; exact lt_irrefl 0 hω14
  have hA23 : C₂.center ≠ C₃.center := fun h ↦ by
    rw [h, vsub_self, map_zero] at hω13; exact lt_irrefl 0 hω13
  have hA24 : C₂.center ≠ C₄.center := fun h ↦ by
    rw [h, vsub_self, map_zero] at hω14; exact lt_irrefl 0 hω14
  have hA34 : C₃.center ≠ C₄.center := fun h ↦ by
    rw [h, stdPlaneOrientation.areaForm_apply_self] at hω43; exact lt_irrefl 0 hω43
  have hC12 : C₁ ≠ C₂ := fun h ↦ hA12 (congrArg Sphere.center h)
  have hC13 : C₁ ≠ C₃ := fun h ↦ hA13 (congrArg Sphere.center h)
  have hC14 : C₁ ≠ C₄ := fun h ↦ hA14 (congrArg Sphere.center h)
  have hC23 : C₂ ≠ C₃ := fun h ↦ hA23 (congrArg Sphere.center h)
  have hC24 : C₂ ≠ C₄ := fun h ↦ hA24 (congrArg Sphere.center h)
  have hC34 : C₃ ≠ C₄ := fun h ↦ hA34 (congrArg Sphere.center h)
  -- Every intersection point of `C₂` with `C₃` or `C₄` lies strictly outside `closedBall C₁`.
  have h23_out : ∀ x ∈ (C₂ : Set Plane) ∩ C₃, C₁.radius < dist x C₁.center := by
    intro x ⟨hx2, hx3⟩
    by_contra hle; push Not at hle
    have hcl1 : x ∈ Metric.closedBall C₁.center C₁.radius := hle
    have hcl2 : x ∈ Metric.closedBall C₂.center C₂.radius := Metric.sphere_subset_closedBall hx2
    rcases he12 with hl12 | hext12
    · obtain ⟨hx1, _⟩ := (isLensIn_iff.mp hl12).2.2.2 C₃ h3F hC13.symm hC23.symm x
        ⟨hcl1, hcl2⟩ hx3
      exact (hno_triple x).1 hx1 hx2 hx3
    · have hsing := hext12.closedBall_inter_eq_singleton
      have hx_eq : x = hext12.touchingPoint := mem_singleton_iff.mp (hsing ▸ ⟨hcl1, hcl2⟩)
      exact (hno_triple x).1 (hx_eq ▸ hext12.touchingPoint_mem_left) hx2 hx3
  have h24_out : ∀ x ∈ (C₂ : Set Plane) ∩ C₄, C₁.radius < dist x C₁.center := by
    intro x ⟨hx2, hx4⟩
    by_contra hle; push Not at hle
    have hcl1 : x ∈ Metric.closedBall C₁.center C₁.radius := hle
    have hcl2 : x ∈ Metric.closedBall C₂.center C₂.radius := Metric.sphere_subset_closedBall hx2
    rcases he12 with hl12 | hext12
    · obtain ⟨hx1, _⟩ := (isLensIn_iff.mp hl12).2.2.2 C₄ h4F hC14.symm hC24.symm x
        ⟨hcl1, hcl2⟩ hx4
      exact (hno_triple x).2.1 hx1 hx2 hx4
    · have hsing := hext12.closedBall_inter_eq_singleton
      have hx_eq : x = hext12.touchingPoint := mem_singleton_iff.mp (hsing ▸ ⟨hcl1, hcl2⟩)
      exact (hno_triple x).2.1 (hx_eq ▸ hext12.touchingPoint_mem_left) hx2 hx4
  -- Define the finite nonempty set `S` of vertices of `{C₂, C₃, C₄}` outside `closedBall C₁`.
  let S : Set Plane := ((C₂ : Set Plane) ∩ C₃) ∪ ((C₂ : Set Plane) ∩ C₄) ∪
    (((C₃ : Set Plane) ∩ C₄) \ Metric.closedBall C₁.center C₁.radius)
  have hS_fin : S.Finite :=
    ((sphere_inter_finite hr₂ hC23).union (sphere_inter_finite hr₂ hC24)).union
      ((sphere_inter_finite hr₃ hC34).subset sdiff_subset)
  have hS_ne : S.Nonempty := by
    obtain ⟨p, hp2, hp3⟩ := hFinter C₂ h2F C₃ h3F
    exact ⟨p, Or.inl (Or.inl ⟨hp2, hp3⟩)⟩
  have hS_gt : ∀ x ∈ S, C₁.radius < dist x C₁.center := by
    intro x hx
    rcases hx with (h23 | h24) | ⟨_, hnot⟩
    · exact h23_out x h23
    · exact h24_out x h24
    · rw [Metric.mem_closedBall, not_le] at hnot; exact hnot
  let Sfin : Finset Plane := hS_fin.toFinset
  have hSfin_ne : Sfin.Nonempty := hS_fin.toFinset_nonempty.mpr hS_ne
  obtain ⟨M, hM_Sfin, hM_min⟩ := Sfin.exists_min_image (fun x ↦ dist x C₁.center) hSfin_ne
  have hM_S : M ∈ S := hS_fin.mem_toFinset.mp hM_Sfin
  set Rstar : ℝ := dist M C₁.center
  have hR_gt : C₁.radius < Rstar := hS_gt M hM_S
  have hR_pos : 0 < Rstar := lt_trans hr₁ hR_gt
  have hR_le : ∀ x ∈ S, Rstar ≤ dist x C₁.center := fun x hx ↦
    hM_min x (hS_fin.mem_toFinset.mpr hx)
  let C₁star : Circle := ⟨C₁.center, Rstar⟩
  have hM_C1s : M ∈ (C₁star : Set Plane) := by
    change dist M C₁.center = Rstar; rfl
  let Fstar : Finset Circle := {C₁star, C₂, C₃, C₄}
  have h1sF : C₁star ∈ Fstar := by simp [Fstar]
  have h2Fs : C₂ ∈ Fstar := by simp [Fstar]
  have h3Fs : C₃ ∈ Fstar := by simp [Fstar]
  have h4Fs : C₄ ∈ Fstar := by simp [Fstar]
  have hCs12 : C₁star ≠ C₂ := fun h ↦ hA12 (congrArg Sphere.center h : C₁star.center = C₂.center)
  have hCs13 : C₁star ≠ C₃ := fun h ↦ hA13 (congrArg Sphere.center h : C₁star.center = C₃.center)
  have hCs14 : C₁star ≠ C₄ := fun h ↦ hA14 (congrArg Sphere.center h : C₁star.center = C₄.center)
  -- Helper: any circle `C ∈ {C₂, C₃, C₄}` containing a point at distance `≥ Rstar` from `A₁`
  -- intersects `C₁star` by connectedness of `C`.
  have h_inter_C1s : ∀ {C : Circle}, C ∈ ({C₂, C₃, C₄} : Finset Circle) →
      (∃ q ∈ (C : Set Plane), Rstar ≤ dist q C₁.center) →
      ((C₁star : Set Plane) ∩ C).Nonempty := by
    intro C hC ⟨q, hqC, hq_ge⟩
    have hCF : C ∈ F := by
      simp only [Finset.mem_insert, Finset.mem_singleton, F] at hC ⊢
      rcases hC with hC | hC | hC <;> simp [hC]
    have hCr : 0 < C.radius := hFrad C hCF
    obtain ⟨p, hp1, hpC⟩ := hFinter C₁ h1F C hCF
    have hp_le : dist p C₁.center ≤ Rstar := by
      rw [Metric.mem_sphere.mp hp1]; exact le_of_lt hR_gt
    -- Continuous image of connected `C` under `dist · C₁.center` covers `[dist p A₁, dist q A₁]`.
    have hC_conn : IsPreconnected (C : Set Plane) := by
      have hsub := sphere_le_dist_isPreconnected hCr C.center C.radius
      have heq :
          {x : Plane | x ∈ (C : Set Plane) ∧ dist x C.center ≤ C.radius} = (C : Set Plane) := by
        ext x; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
        intro hx; exact le_of_eq (Metric.mem_sphere.mp hx)
      rwa [heq] at hsub
    have hcont : ContinuousOn (fun x : Plane ↦ dist x C₁.center) (C : Set Plane) :=
      (continuous_id.dist continuous_const).continuousOn
    have himg_conn : IsPreconnected ((fun x : Plane ↦ dist x C₁.center) '' (C : Set Plane)) :=
      hC_conn.image _ hcont
    have hmem_Icc : Rstar ∈ Set.Icc (dist p C₁.center) (dist q C₁.center) := ⟨hp_le, hq_ge⟩
    have hmem_img : Rstar ∈ (fun x : Plane ↦ dist x C₁.center) '' (C : Set Plane) :=
      himg_conn.Icc_subset ⟨p, hpC, rfl⟩ ⟨q, hqC, rfl⟩ hmem_Icc
    obtain ⟨z, hzC, hz_dist⟩ := hmem_img
    exact ⟨z, hz_dist, hzC⟩
  -- Witness points at distance `≥ Rstar` on each of `C₂`, `C₃`, `C₄`.
  have h2_far : ∃ q ∈ (C₂ : Set Plane), Rstar ≤ dist q C₁.center := by
    obtain ⟨p, hp2, hp3⟩ := hFinter C₂ h2F C₃ h3F
    exact ⟨p, hp2, hR_le p (Or.inl (Or.inl ⟨hp2, hp3⟩))⟩
  have h3_far : ∃ q ∈ (C₃ : Set Plane), Rstar ≤ dist q C₁.center := by
    obtain ⟨p, hp2, hp3⟩ := hFinter C₂ h2F C₃ h3F
    exact ⟨p, hp3, hR_le p (Or.inl (Or.inl ⟨hp2, hp3⟩))⟩
  have h4_far : ∃ q ∈ (C₄ : Set Plane), Rstar ≤ dist q C₁.center := by
    obtain ⟨p, hp2, hp4⟩ := hFinter C₂ h2F C₄ h4F
    exact ⟨p, hp4, hR_le p (Or.inl (Or.inr ⟨hp2, hp4⟩))⟩
  have hpi_star : IsPairwiseIntersecting Fstar := by
    rw [isPairwiseIntersecting_iff]
    refine ⟨?_, ?_⟩
    · intro C hC
      simp only [Fstar, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with hC | hC | hC | hC <;> rw [hC]
      · exact hR_pos
      · exact hr₂
      · exact hr₃
      · exact hr₄
    · intro A hA B hB
      simp only [Fstar, Finset.mem_insert, Finset.mem_singleton] at hA hB
      rcases hA with hA | hA | hA | hA <;> rcases hB with hB | hB | hB | hB <;> rw [hA, hB]
      · exact ⟨!₂[C₁.center 0 + Rstar, C₁.center 1], by
          change dist _ C₁.center = Rstar
          rw [dist_eq_norm_vsub, EuclideanSpace.norm_eq]
          simp [Fin.sum_univ_two, vsub_eq_sub, Real.sqrt_sq (le_of_lt hR_pos)], by
          change dist _ C₁.center = Rstar
          rw [dist_eq_norm_vsub, EuclideanSpace.norm_eq]
          simp [Fin.sum_univ_two, vsub_eq_sub, Real.sqrt_sq (le_of_lt hR_pos)]⟩
      · exact h_inter_C1s (by simp) h2_far
      · exact h_inter_C1s (by simp) h3_far
      · exact h_inter_C1s (by simp) h4_far
      · exact (Set.inter_comm _ _) ▸ h_inter_C1s (by simp) h2_far
      · exact hFinter C₂ h2F C₂ h2F
      · exact hFinter C₂ h2F C₃ h3F
      · exact hFinter C₂ h2F C₄ h4F
      · exact (Set.inter_comm _ _) ▸ h_inter_C1s (by simp) h3_far
      · exact hFinter C₃ h3F C₂ h2F
      · exact hFinter C₃ h3F C₃ h3F
      · exact hFinter C₃ h3F C₄ h4F
      · exact (Set.inter_comm _ _) ▸ h_inter_C1s (by simp) h4_far
      · exact hFinter C₄ h4F C₂ h2F
      · exact hFinter C₄ h4F C₃ h3F
      · exact hFinter C₄ h4F C₄ h4F
  -- `C₁star` cannot enclose `C` for any `C ∈ {C₂, C₃, C₄}`: internal tangency at `p` would force
  -- `C₂ ∩ C₃ = C₂ ∩ C₄ = {p}` when `C = C₂` (contradicting `hno_triple`), or `C₂` externally
  -- tangent to `C` at `p` when `C ∈ {C₃, C₄}`, making `A₁, A₂, C.center` collinear and
  -- contradicting strict convexity of `(A₁, A₂, A₃, A₄)`.
  have hnot_sub_C1s : ∀ {C : Circle}, C ∈ ({C₂, C₃, C₄} : Finset Circle) →
      ¬ (Metric.closedBall C.center C.radius ⊆ Metric.closedBall C₁star.center C₁star.radius) := by
    intro C hC hsub
    have hCF : C ∈ F := by
      simp only [Finset.mem_insert, Finset.mem_singleton, F] at hC ⊢
      rcases hC with hC | hC | hC <;> simp [hC]
    have hCr : 0 < C.radius := hFrad C hCF
    have hC_ne : C₁star ≠ C := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with hC | hC | hC <;> rw [hC]
      · exact hCs12
      · exact hCs13
      · exact hCs14
    have hint : ((C₁star : Set Plane) ∩ C).Nonempty := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with hC | hC | hC <;> rw [hC]
      · exact h_inter_C1s (by simp) h2_far
      · exact h_inter_C1s (by simp) h3_far
      · exact h_inter_C1s (by simp) h4_far
    obtain ⟨hlt_r, hdist_eq⟩ :=
      (closedBall_subset_iff_of_inter_nonempty hR_pos hCr hC_ne hint).mp hsub
    -- Any two points of `C` at distance `≥ Rstar` from `A₁` coincide with the tangency point.
    have huniq_far : ∀ {x y : Plane}, x ∈ (C : Set Plane) → y ∈ (C : Set Plane) →
        Rstar ≤ dist x C₁.center → Rstar ≤ dist y C₁.center → x = y := by
      intro x y hx hy hx_ge hy_ge
      have hx1 : x ∈ (C₁star : Set Plane) := by
        change dist x C₁.center = Rstar
        exact le_antisymm
          (Metric.mem_closedBall.mp (hsub (Metric.sphere_subset_closedBall hx))) hx_ge
      by_contra hxy
      have hy_ball : y ∈ Metric.ball C₁star.center C₁star.radius := by
        have hsub' := hsub (Metric.sphere_subset_closedBall hy)
        have hlt : dist y C₁.center < Rstar := by
          refine lt_of_le_of_ne (Metric.mem_closedBall.mp hsub') fun hy_eq ↦ hxy ?_
          -- Both `x` and `y` lie on `C₁star ∩ C` with internal tangency!
          set u₁ := x -ᵥ C₁.center; set u₂ := x -ᵥ C.center
          set w₁ := y -ᵥ C₁.center; set w₂ := y -ᵥ C.center
          have hu₁ : ‖u₁‖ = Rstar := by rw [← dist_eq_norm_vsub]; exact hx1
          have hu₂ : ‖u₂‖ = C.radius := by
            rw [← dist_eq_norm_vsub]; exact Metric.mem_sphere.mp hx
          have hw₁ : ‖w₁‖ = Rstar := by rw [← dist_eq_norm_vsub]; exact hy_eq
          have hw₂ : ‖w₂‖ = C.radius := by
            rw [← dist_eq_norm_vsub]; exact Metric.mem_sphere.mp hy
          have hsub_u : u₁ - u₂ = C.center -ᵥ C₁.center := by simp [u₁, u₂]
          have hsub_w : w₁ - w₂ = C.center -ᵥ C₁.center := by simp [w₁, w₂]
          have h1 : ‖u₁ - u₂‖ = Rstar - C.radius := by
            rw [hsub_u, ← dist_eq_norm_vsub, dist_comm]; exact hdist_eq
          have h2 : ‖w₁ - w₂‖ = Rstar - C.radius := by
            rw [hsub_w, ← dist_eq_norm_vsub, dist_comm]; exact hdist_eq
          have hin_u : @inner ℝ Plane _ u₁ u₂ = Rstar * C.radius := by
            have := norm_sub_sq_real u₁ u₂; rw [h1, hu₁, hu₂] at this; linarith
          have hin_w : @inner ℝ Plane _ w₁ w₂ = Rstar * C.radius := by
            have := norm_sub_sq_real w₁ w₂; rw [h2, hw₁, hw₂] at this; linarith
          have hsu : C.radius • u₁ = Rstar • u₂ := by
            have hd : ‖C.radius • u₁ - Rstar • u₂‖ ^ 2 = 0 := by
              rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (le_of_lt hCr),
                Real.norm_of_nonneg (le_of_lt hR_pos), hu₁, hu₂, real_inner_smul_left,
                real_inner_smul_right, hin_u]; ring
            exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hd))
          have hsw : C.radius • w₁ = Rstar • w₂ := by
            have hd : ‖C.radius • w₁ - Rstar • w₂‖ ^ 2 = 0 := by
              rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (le_of_lt hCr),
                Real.norm_of_nonneg (le_of_lt hR_pos), hw₁, hw₂, real_inner_smul_left,
                real_inner_smul_right, hin_w]; ring
            exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hd))
          have hu₂_eq : u₂ = w₂ := by
            apply smul_right_injective Plane (ne_of_gt (sub_pos.mpr hlt_r))
            dsimp only
            calc (Rstar - C.radius) • u₂ = Rstar • u₂ - C.radius • u₂ := sub_smul _ _ _
              _ = C.radius • (u₁ - u₂) := by rw [← hsu, smul_sub]
              _ = C.radius • (w₁ - w₂) := by rw [hsub_u, ← hsub_w]
              _ = Rstar • w₂ - C.radius • w₂ := by rw [smul_sub, hsw]
              _ = (Rstar - C.radius) • w₂ := (sub_smul _ _ _).symm
          calc x = u₂ +ᵥ C.center := (vsub_vadd _ _).symm
            _ = w₂ +ᵥ C.center := by rw [hu₂_eq]
            _ = y := vsub_vadd _ _
        exact hlt
      exact not_lt_of_ge hy_ge (Metric.mem_ball.mp hy_ball)
    -- For `C ∈ {C₃, C₄}`, external tangency with `C₂` + internal tangency with `C₁star`
    -- forces `A₁, A₂, C.center` collinear.
    have h_collinear_contra : ∀ (hC2_ne : C ≠ C₂)
        (hω_ne :
          stdPlaneOrientation.areaForm (C₁.center -ᵥ C₂.center) (C.center -ᵥ C₂.center) ≠ 0)
        (h2C_S : ∀ x ∈ (C₂ : Set Plane) ∩ C, Rstar ≤ dist x C₁.center), False := by
      intro hC2_ne hω_ne h2C_S
      obtain ⟨p, hp2, hpC⟩ := hFinter C₂ h2F C hCF
      have hp_far : Rstar ≤ dist p C₁.center := h2C_S p ⟨hp2, hpC⟩
      have hsing2C : ∀ q ∈ (C₂ : Set Plane) ∩ C, q = p := fun q ⟨hq2, hqC⟩ ↦
        huniq_far hqC hpC (h2C_S q ⟨hq2, hqC⟩) hp_far
      -- `C₂` and `C` must touch externally (since crossing circles intersect at 2 points).
      have hext2C : AreExternallyTouching C₂ C := by
        rcases hnest.externallyTouching_or_crossing hpi h2F hCF hC2_ne.symm with hext | hcross
        · exact hext
        · exfalso
          have hc2C : C₂.center ≠ C.center := hcross.center_ne
          set d := dist C₂.center C.center
          have hd_pos : 0 < d := dist_pos.mpr hc2C
          set e := (1 / d) • (C.center -ᵥ C₂.center)
          have he : ‖e‖ = 1 := norm_inv_dist_smul_vsub hc2C.symm
          set c := (C₂.radius ^ 2 + d ^ 2 - C.radius ^ 2) / (2 * d * C₂.radius)
          obtain ⟨_, _, hlt_abs, hlt_sum⟩ := areCrossingCircles_iff.mp hcross
          have hden : 0 < 2 * d * C₂.radius := by positivity
          obtain ⟨hc_gt, hc_lt1⟩ := crossing_cos_bounds hr₂ hd_pos hlt_abs hlt_sum
          set u := (1 / C₂.radius) • (p -ᵥ C₂.center)
          obtain ⟨w₀, hw₀, hw₀_c, hw₀_ne⟩ := exists_unit_inner_eq_ne he u hc_gt hc_lt1
          set q := C₂.radius • w₀ +ᵥ C₂.center
          have hq2 : q ∈ (C₂ : Set Plane) := by
            change dist q C₂.center = C₂.radius
            rw [dist_eq_norm_vsub]; simp only [q, vadd_vsub, norm_smul,
              Real.norm_of_nonneg (le_of_lt hr₂), hw₀, mul_one]
          have hqC : q ∈ (C : Set Plane) := by
            change dist q C.center = C.radius
            have hdq := dist_sq_on_sphere_eq hr₂ rfl hd_pos rfl hq2
            have hqe : (1 / C₂.radius) • (q -ᵥ C₂.center) = w₀ := by
              simp only [q, vadd_vsub, smul_smul, one_div_mul_cancel (ne_of_gt hr₂), one_smul]
            rw [hqe, hw₀_c] at hdq
            have hmul : 2 * d * C₂.radius * c = C₂.radius ^ 2 + d ^ 2 - C.radius ^ 2 :=
              mul_div_cancel₀ _ (ne_of_gt hden)
            have hsq : dist q C.center ^ 2 = C.radius ^ 2 := by linarith
            exact (sq_eq_sq₀ dist_nonneg (le_of_lt hCr)).mp hsq
          have hqp : q = p := hsing2C q ⟨hq2, hqC⟩
          apply hw₀_ne
          dsimp only [u]
          rw [← hqp]
          simp only [q, vadd_vsub, smul_smul, one_div_mul_cancel (ne_of_gt hr₂), one_smul]
      -- Now `C₂` touches `C` externally at `p`, and `C` touches `C₁star` internally at `p`.
      have hp1 : dist p C₁.center = Rstar :=
        le_antisymm
          (Metric.mem_closedBall.mp (hsub (Metric.sphere_subset_closedBall hpC))) hp_far
      set u₁ := p -ᵥ C₁.center; set u₂ := p -ᵥ C₂.center; set uC := p -ᵥ C.center
      have hu₁ : ‖u₁‖ = Rstar := by rw [← dist_eq_norm_vsub]; exact hp1
      have hu₂ : ‖u₂‖ = C₂.radius := by
        rw [← dist_eq_norm_vsub]; exact Metric.mem_sphere.mp hp2
      have huC : ‖uC‖ = C.radius := by
        rw [← dist_eq_norm_vsub]; exact Metric.mem_sphere.mp hpC
      have hsub1 : u₁ - uC = C.center -ᵥ C₁.center := by simp [u₁, uC]
      have hsub2 : u₂ - uC = C.center -ᵥ C₂.center := by simp [u₂, uC]
      have h1_in : @inner ℝ Plane _ u₁ uC = Rstar * C.radius := by
        have h := norm_sub_sq_real u₁ uC
        rw [hsub1, ← dist_eq_norm_vsub, dist_comm, hdist_eq, hu₁, huC] at h; linarith
      have h2_in : @inner ℝ Plane _ u₂ uC = -(C₂.radius * C.radius) := by
        have h := norm_sub_sq_real u₂ uC
        rw [hsub2, ← dist_eq_norm_vsub, dist_comm, (areExternallyTouching_iff.mp hext2C).2.2,
          hu₂, huC] at h
        linarith
      have hsu1 : C.radius • u₁ = Rstar • uC := by
        have hd : ‖C.radius • u₁ - Rstar • uC‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (le_of_lt hCr),
            Real.norm_of_nonneg (le_of_lt hR_pos), hu₁, huC, real_inner_smul_left,
            real_inner_smul_right, h1_in]; ring
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hd))
      have hsu2 : C.radius • u₂ = -(C₂.radius • uC) := by
        have hd : ‖C.radius • u₂ + C₂.radius • uC‖ ^ 2 = 0 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (le_of_lt hCr),
            Real.norm_of_nonneg (le_of_lt hr₂), hu₂, huC, real_inner_smul_left,
            real_inner_smul_right, h2_in]; ring
        exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hd))
      have hv1 : C.radius • (C₁.center -ᵥ C₂.center) = (-(C₂.radius + Rstar)) • uC := by
        have hrel : C₁.center -ᵥ C₂.center = u₂ - u₁ := by simp [u₁, u₂]
        rw [hrel, smul_sub, hsu2, hsu1, neg_smul, add_smul]; abel
      have hvC : C.radius • (C.center -ᵥ C₂.center) = (-(C₂.radius + C.radius)) • uC := by
        rw [← hsub2, smul_sub, hsu2, neg_smul, add_smul]; abel
      apply hω_ne
      have hmul : C.radius * C.radius *
          stdPlaneOrientation.areaForm (C₁.center -ᵥ C₂.center) (C.center -ᵥ C₂.center) = 0 := by
        calc C.radius * C.radius *
              stdPlaneOrientation.areaForm (C₁.center -ᵥ C₂.center) (C.center -ᵥ C₂.center)
            = stdPlaneOrientation.areaForm (C.radius • (C₁.center -ᵥ C₂.center))
                (C.radius • (C.center -ᵥ C₂.center)) := by
                rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]; ring
          _ = stdPlaneOrientation.areaForm ((-(C₂.radius + Rstar)) • uC)
                ((-(C₂.radius + C.radius)) • uC) := by rw [hv1, hvC]
          _ = 0 := by
                rw [map_smul, map_smul, LinearMap.smul_apply,
                  stdPlaneOrientation.areaForm_apply_self, smul_zero, smul_zero]
      exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with hC | hC | hC
    · rw [hC] at huniq_far
      obtain ⟨p, hp2, hp3⟩ := hFinter C₂ h2F C₃ h3F
      obtain ⟨q, hq2, hq4⟩ := hFinter C₂ h2F C₄ h4F
      have hpq : p = q := huniq_far hp2 hq2
        (hR_le p (Or.inl (Or.inl ⟨hp2, hp3⟩))) (hR_le q (Or.inl (Or.inr ⟨hq2, hq4⟩)))
      exact (hno_triple p).2.2.2 hp2 hp3 (hpq ▸ hq4)
    · rw [hC] at h_collinear_contra
      exact h_collinear_contra hC23.symm (ne_of_gt hω13)
        (fun x hx ↦ hR_le x (Or.inl (Or.inl hx)))
    · rw [hC] at h_collinear_contra
      exact h_collinear_contra hC24.symm (ne_of_gt hω14)
        (fun x hx ↦ hR_le x (Or.inl (Or.inr hx)))
  have hnest_star : NoNestedDiscs Fstar := by
    rw [noNestedDiscs_iff]
    intro A hA B hB hAB hsub
    simp only [Fstar, Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with hA | hA | hA | hA <;> rcases hB with hB | hB | hB | hB <;>
      rw [hA, hB] at hAB hsub
    · exact hAB rfl
    · exact hnot_sub_C1s (by simp) hsub
    · exact hnot_sub_C1s (by simp) hsub
    · exact hnot_sub_C1s (by simp) hsub
    · exact hnestF C₂ h2F C₁ h1F hC12.symm
        ((Metric.closedBall_subset_closedBall (le_of_lt hR_gt)).trans hsub)
    · exact hAB rfl
    · exact hnestF C₂ h2F C₃ h3F hC23 hsub
    · exact hnestF C₂ h2F C₄ h4F hC24 hsub
    · exact hnestF C₃ h3F C₁ h1F hC13.symm
        ((Metric.closedBall_subset_closedBall (le_of_lt hR_gt)).trans hsub)
    · exact hnestF C₃ h3F C₂ h2F hC23.symm hsub
    · exact hAB rfl
    · exact hnestF C₃ h3F C₄ h4F hC34 hsub
    · exact hnestF C₄ h4F C₁ h1F hC14.symm
        ((Metric.closedBall_subset_closedBall (le_of_lt hR_gt)).trans hsub)
    · exact hnestF C₄ h4F C₂ h2F hC24.symm hsub
    · exact hnestF C₄ h4F C₃ h3F hC34.symm hsub
    · exact hAB rfl
  -- Edge `(C₁star, C₂)` is a lens in `Fstar`: first `C₁star` and `C₂` cross since `Rstar > r₁`.
  have hcross_1s2 : AreCrossingCircles C₁star C₂ := by
    rcases hnest_star.externallyTouching_or_crossing hpi_star h1sF h2Fs hCs12 with hext | hcr
    · exfalso
      obtain ⟨p, hp1, hp2⟩ := hFinter C₁ h1F C₂ h2F
      have htri := dist_triangle C₁.center p C₂.center
      rw [dist_comm C₁.center p, Metric.mem_sphere.mp hp1, Metric.mem_sphere.mp hp2] at htri
      have hd_eq : dist C₁.center C₂.center = Rstar + C₂.radius :=
        (areExternallyTouching_iff.mp hext).2.2
      linarith
    · exact hcr
  -- Show `IsLensIn Fstar C₁star C₂` using connectedness of circular caps.
  have hlens_1s2 : IsLensIn Fstar C₁star C₂ := by
    rw [isLensIn_iff]
    refine ⟨h1sF, h2Fs, hcross_1s2, ?_⟩
    intro D hD hD1s hD2 x ⟨hx1s, hx2⟩ hxD
    -- `D` is `C₃` or `C₄`.
    have hD34 : D = C₃ ∨ D = C₄ := by
      simp only [Fstar, Finset.mem_insert, Finset.mem_singleton] at hD
      rcases hD with hD | hD | hD | hD
      · exact (hD1s hD).elim
      · exact (hD2 hD).elim
      · exact Or.inl hD
      · exact Or.inr hD
    have hD_F : D ∈ F := hD34.elim (fun h ↦ h ▸ h3F) (fun h ↦ h ▸ h4F)
    have hD_ne1 : D ≠ C₁ := hD34.elim (fun h ↦ h ▸ hC13.symm) (fun h ↦ h ▸ hC14.symm)
    have hD_ne2 : D ≠ C₂ := hD2
    have h2D_far : ∀ z ∈ (C₂ : Set Plane) ∩ D, Rstar ≤ dist z C₁.center := by
      intro z hz
      rcases hD34 with hD | hD <;> rw [hD] at hz
      · exact hR_le z (Or.inl (Or.inl hz))
      · exact hR_le z (Or.inl (Or.inr hz))
    -- Step 1: Any `z ∈ D` with `dist z C₁.center < Rstar` lies outside `closedBall C₂`.
    have h_lt_not_cl2 : ∀ z ∈ (D : Set Plane), dist z C₁.center < Rstar →
        z ∉ Metric.closedBall C₂.center C₂.radius := by
      intro z hzD hz_lt hz_cl2
      set R' : ℝ := max C₁.radius (dist z C₁.center)
      have hR'_lt : R' < Rstar := max_lt hR_gt hz_lt
      let K : Set Plane := {w : Plane | w ∈ (D : Set Plane) ∧ dist w C₁.center ≤ R'}
      have hK_conn : IsPreconnected K := sphere_le_dist_isPreconnected (hFrad D hD_F) C₁.center R'
      have hzK : z ∈ K := ⟨hzD, le_max_right _ _⟩
      -- Every `w ∈ K` satisfies `dist w A₁ < Rstar`, hence `w ∉ C₂`.
      have hK_not_C2 : ∀ w ∈ K, w ∉ (C₂ : Set Plane) := fun w ⟨hwD, hw_le⟩ hw2 ↦
        not_lt_of_ge (h2D_far w ⟨hw2, hwD⟩) (lt_of_le_of_lt hw_le hR'_lt)
      -- Connectedness of `K` keeps all of `K` inside `ball C₂`.
      have hK_sub_ball2 : K ⊆ Metric.ball C₂.center C₂.radius := by
        intro w hwK
        by_contra hw_ge
        rw [Metric.mem_ball, not_lt] at hw_ge
        have hz_lt2 : dist z C₂.center < C₂.radius :=
          lt_of_le_of_ne (Metric.mem_closedBall.mp hz_cl2) (hK_not_C2 z hzK)
        have himg := hK_conn.image (fun y : Plane ↦ dist y C₂.center)
          (continuous_id.dist continuous_const).continuousOn
        obtain ⟨u, huK, hu_eq⟩ := himg.Icc_subset ⟨z, hzK, rfl⟩ ⟨w, hwK, rfl⟩
          ⟨le_of_lt hz_lt2, hw_ge⟩
        exact hK_not_C2 u huK hu_eq
      obtain ⟨p, hp1, hpD⟩ := hFinter C₁ h1F D hD_F
      have hpK : p ∈ K := ⟨hpD, by rw [Metric.mem_sphere.mp hp1]; exact le_max_left _ _⟩
      have hp_ball2 : p ∈ Metric.ball C₂.center C₂.radius := hK_sub_ball2 hpK
      rcases he12 with hl12 | hext12
      · exact Set.disjoint_left.mp (hl12.disjoint_left_arc hD_F hD_ne1 hD_ne2) hpD ⟨hp1, hp_ball2⟩
      · have hsing := hext12.closedBall_inter_eq_singleton
        have hp_eq : p = hext12.touchingPoint := mem_singleton_iff.mp
          (hsing ▸ ⟨Metric.sphere_subset_closedBall hp1, Metric.ball_subset_closedBall hp_ball2⟩)
        have hp2 := hp_eq ▸ hext12.touchingPoint_mem_right
        linarith [Metric.mem_ball.mp hp_ball2, Metric.mem_sphere.mp hp2]
    -- Step 2: Therefore `dist x A₁ = Rstar` (`x ∈ C₁star`), and perturbing along `D` rules out
    -- `x ∈ ball C₂`.
    have hx_dist : dist x C₁.center = Rstar := by
      refine le_antisymm (Metric.mem_closedBall.mp hx1s) (not_lt.mp fun hlt ↦ ?_)
      exact h_lt_not_cl2 x hxD hlt hx2
    refine ⟨hx_dist, ?_⟩
    by_contra hx_not2
    have hx_ball2 : x ∈ Metric.ball C₂.center C₂.radius :=
      lt_of_le_of_ne (Metric.mem_closedBall.mp hx2) hx_not2
    have hε : 0 < C₂.radius - dist x C₂.center := sub_pos.mpr (Metric.mem_ball.mp hx_ball2)
    have hAD : C₁.center ≠ D.center := hD34.elim (fun h ↦ h ▸ hA13) (fun h ↦ h ▸ hA14)
    have hnot_min : @inner ℝ Plane _ ((1 / D.radius) • (x -ᵥ D.center))
        ((1 / dist D.center C₁.center) • (C₁.center -ᵥ D.center)) < 1 := by
      by_contra hge; push Not at hge
      have hd_pos : 0 < dist D.center C₁.center := dist_pos.mpr hAD.symm
      have hDx := dist_sq_on_sphere_eq (hFrad D hD_F) rfl hd_pos rfl hxD
      obtain ⟨p, hp1, hpD⟩ := hFinter C₁ h1F D hD_F
      have hDp := dist_sq_on_sphere_eq (hFrad D hD_F) rfl hd_pos rfl hpD
      set wp : Plane := (1 / D.radius) • (p -ᵥ D.center)
      set eD : Plane := (1 / dist D.center C₁.center) • (C₁.center -ᵥ D.center)
      have hwp : ‖wp‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (le_of_lt (hFrad D hD_F))),
          ← dist_eq_norm_vsub, Metric.mem_sphere.mp hpD,
          one_div_mul_cancel (ne_of_gt (hFrad D hD_F))]
      have heD : ‖eD‖ = 1 := norm_inv_dist_smul_vsub hAD
      have hcs : @inner ℝ Plane _ wp eD ≤ 1 := by
        have := real_inner_le_norm wp eD; rw [hwp, heD, mul_one] at this; exact this
      have hmul_le : 2 * dist D.center C₁.center * D.radius * @inner ℝ Plane _ wp eD ≤
          2 * dist D.center C₁.center * D.radius *
            @inner ℝ Plane _ ((1 / D.radius) • (x -ᵥ D.center)) eD :=
        mul_le_mul_of_nonneg_left (hcs.trans hge)
          (le_of_lt (by have := hFrad D hD_F; positivity))
      have hle_sq : dist x C₁.center ^ 2 ≤ dist p C₁.center ^ 2 := by
        rw [hDx, hDp]; linarith
      rw [hx_dist, Metric.mem_sphere.mp hp1] at hle_sq
      exact not_lt_of_ge ((sq_le_sq₀ (le_of_lt hR_pos) (le_of_lt hr₁)).mp hle_sq) hR_gt
    obtain ⟨q, hqD, hqx, hqA⟩ := exists_sphere_near_lt_dist (hFrad D hD_F) hAD hxD hnot_min hε
    have hq_cl2 : q ∈ Metric.closedBall C₂.center C₂.radius := by
      rw [Metric.mem_closedBall]
      linarith [dist_triangle q x C₂.center]
    exact h_lt_not_cl2 q hqD (hx_dist ▸ hqA) hq_cl2
  -- Edge `(C₃, C₄)` remains an edge in `Fstar`.
  have he34_star : IsLensIn Fstar C₃ C₄ ∨ AreExternallyTouching C₃ C₄ := by
    rcases he34 with hl34 | hext34
    · left
      rw [isLensIn_iff]
      obtain ⟨_, _, hcr34, hav34⟩ := isLensIn_iff.mp hl34
      refine ⟨h3Fs, h4Fs, hcr34, ?_⟩
      intro D hD hD3 hD4 x ⟨hx3, hx4⟩ hxD
      have hD_cases : D = C₁star ∨ D = C₂ := by
        simp only [Fstar, Finset.mem_insert, Finset.mem_singleton] at hD
        rcases hD with hD | hD | hD | hD
        · exact Or.inl hD
        · exact Or.inr hD
        · exact (hD3 hD).elim
        · exact (hD4 hD).elim
      rcases hD_cases with hD_eq | hD_eq <;> rw [hD_eq] at hxD
      · -- Step A: `r₁ ≤ dist w A₁` on `D₃ ∩ D₄`, hence `Rstar ≤ dist w A₁` on `C₃ ∩ C₄`.
        have hx_dist : dist x C₁.center = Rstar := Metric.mem_sphere.mp hxD
        have hL_disj : Disjoint (C₁ : Set Plane)
            (Metric.ball C₃.center C₃.radius ∩ Metric.ball C₄.center C₄.radius) :=
          hl34.disjoint_openLens h1F hC13 hC14
        have hseg_in_L : ∀ {m y : Plane},
            m ∈ Metric.ball C₃.center C₃.radius ∩ Metric.ball C₄.center C₄.radius →
            y ∈ Metric.closedBall C₃.center C₃.radius ∩ Metric.closedBall C₄.center C₄.radius →
            ∀ {t : ℝ}, 0 ≤ t → t < 1 →
            AffineMap.lineMap m y t ∈
              Metric.ball C₃.center C₃.radius ∩ Metric.ball C₄.center C₄.radius := by
          intro m y ⟨hm3, hm4⟩ ⟨hy3, hy4⟩ t ht0 ht1
          have hmem_ball : ∀ (c : Plane) (r : ℝ), dist m c < r → dist y c ≤ r →
              dist (AffineMap.lineMap m y t) c < r := by
            intro c r hm hy
            have hv : AffineMap.lineMap m y t -ᵥ c = (1 - t) • (m -ᵥ c) + t • (y -ᵥ c) := by
              ext i; simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
                PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
            rw [dist_eq_norm_vsub, hv]
            calc ‖(1 - t) • (m -ᵥ c) + t • (y -ᵥ c)‖
                ≤ ‖(1 - t) • (m -ᵥ c)‖ + ‖t • (y -ᵥ c)‖ := norm_add_le _ _
              _ = (1 - t) * dist m c + t * dist y c := by
                  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
                    Real.norm_of_nonneg ht0, ← dist_eq_norm_vsub, ← dist_eq_norm_vsub]
              _ < (1 - t) * r + t * r :=
                  add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hm (sub_pos.mpr ht1))
                    (mul_le_mul_of_nonneg_left hy ht0)
              _ = r := by ring
          exact ⟨hmem_ball _ _ (Metric.mem_ball.mp hm3) (Metric.mem_closedBall.mp hy3),
            hmem_ball _ _ (Metric.mem_ball.mp hm4) (Metric.mem_closedBall.mp hy4)⟩
        obtain ⟨m, hmL⟩ := hcr34.ball_inter_nonempty
        have hL_gt : ∀ y ∈ Metric.ball C₃.center C₃.radius ∩ Metric.ball C₄.center C₄.radius,
            C₁.radius < dist y C₁.center := by
          have hnear_x : ∃ m' ∈ Metric.ball C₃.center C₃.radius ∩ Metric.ball C₄.center C₄.radius,
              C₁.radius < dist m' C₁.center := by
            by_cases hmx : m = x
            · exact ⟨m, hmL, hmx ▸ hx_dist.symm ▸ hR_gt⟩
            · set dm := dist m x
              have hdm : 0 < dm := dist_pos.mpr hmx
              set s := min ((1 : ℝ) / 2) ((Rstar - C₁.radius) / (2 * dm))
              have hs_pos : 0 < s :=
                lt_min (by norm_num) (div_pos (sub_pos.mpr hR_gt) (by positivity))
              have hs_lt1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
              have ht0 : 0 ≤ 1 - s := by linarith
              have ht1 : 1 - s < 1 := by linarith
              refine ⟨AffineMap.lineMap m x (1 - s), hseg_in_L hmL ⟨hx3, hx4⟩ ht0 ht1, ?_⟩
              have hd_to_x : dist (AffineMap.lineMap m x (1 - s)) x = s * dm := by
                have hv : AffineMap.lineMap m x (1 - s) -ᵥ x = (-s) • (x -ᵥ m) := by
                  ext i; simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
                    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
                rw [dist_eq_norm_vsub, hv, norm_smul, Real.norm_eq_abs, abs_neg,
                  abs_of_nonneg (le_of_lt hs_pos), ← dist_eq_norm_vsub, dist_comm]
              have hs_mul : s * dm ≤ (Rstar - C₁.radius) / 2 := by
                have hle := min_le_right ((1 : ℝ) / 2) ((Rstar - C₁.radius) / (2 * dm))
                have h := mul_le_mul_of_nonneg_right hle (le_of_lt hdm)
                have hsimp : (Rstar - C₁.radius) / (2 * dm) * dm = (Rstar - C₁.radius) / 2 := by
                  rw [← div_div, div_mul_cancel₀ _ (ne_of_gt hdm)]
                linarith
              have htri := dist_triangle x (AffineMap.lineMap m x (1 - s)) C₁.center
              rw [hx_dist, dist_comm x _, hd_to_x] at htri
              linarith
          obtain ⟨m', hm'L, hm'_gt⟩ := hnear_x
          intro y hyL
          by_contra hy_le; push Not at hy_le
          have hL_conn : IsPreconnected
              (Metric.ball C₃.center C₃.radius ∩ Metric.ball C₄.center C₄.radius) :=
            ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
          have himg := hL_conn.image (fun p : Plane ↦ dist p C₁.center)
            (continuous_id.dist continuous_const).continuousOn
          obtain ⟨u, huL, hu_eq⟩ := himg.Icc_subset ⟨y, hyL, rfl⟩ ⟨m', hm'L, rfl⟩
            ⟨hy_le, le_of_lt hm'_gt⟩
          exact Set.disjoint_left.mp hL_disj hu_eq huL
        have hcl_ge :
            ∀ y ∈ Metric.closedBall C₃.center C₃.radius ∩ Metric.closedBall C₄.center C₄.radius,
              C₁.radius ≤ dist y C₁.center := by
          intro y hy
          by_contra hy_lt; push Not at hy_lt
          by_cases hmy : m = y
          · exact not_lt_of_ge (le_of_lt (hmy ▸ hL_gt m hmL)) hy_lt
          · set dm := dist m y
            have hdm : 0 < dm := dist_pos.mpr hmy
            set s := min ((1 : ℝ) / 2) ((C₁.radius - dist y C₁.center) / (2 * dm))
            have hs_pos : 0 < s :=
              lt_min (by norm_num) (div_pos (sub_pos.mpr hy_lt) (by positivity))
            have hs_lt1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
            have hgt := hL_gt (AffineMap.lineMap m y (1 - s))
              (hseg_in_L hmL hy (by linarith) (by linarith))
            have hd_to_y : dist (AffineMap.lineMap m y (1 - s)) y = s * dm := by
              have hv : AffineMap.lineMap m y (1 - s) -ᵥ y = (-s) • (y -ᵥ m) := by
                ext i; simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
                  PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
              rw [dist_eq_norm_vsub, hv, norm_smul, Real.norm_eq_abs, abs_neg,
                abs_of_nonneg (le_of_lt hs_pos), ← dist_eq_norm_vsub, dist_comm]
            have hs_mul : s * dm ≤ (C₁.radius - dist y C₁.center) / 2 := by
              have hle := min_le_right ((1 : ℝ) / 2) ((C₁.radius - dist y C₁.center) / (2 * dm))
              have h := mul_le_mul_of_nonneg_right hle (le_of_lt hdm)
              have hsimp : (C₁.radius - dist y C₁.center) / (2 * dm) * dm =
                  (C₁.radius - dist y C₁.center) / 2 := by
                rw [← div_div, div_mul_cancel₀ _ (ne_of_gt hdm)]
              linarith
            have htri := dist_triangle (AffineMap.lineMap m y (1 - s)) y C₁.center
            linarith
        have h34_ge : ∀ w ∈ (C₃ : Set Plane) ∩ C₄, Rstar ≤ dist w C₁.center := by
          intro w ⟨hw3, hw4⟩
          have hw_ge := hcl_ge w
            ⟨Metric.sphere_subset_closedBall hw3, Metric.sphere_subset_closedBall hw4⟩
          have hw_ne : dist w C₁.center ≠ C₁.radius := fun hw1 ↦
            (hno_triple w).2.2.1 hw1 hw3 hw4
          have hw_not_cl1 : w ∉ Metric.closedBall C₁.center C₁.radius := by
            rw [Metric.mem_closedBall, not_le]; exact lt_of_le_of_ne hw_ge hw_ne.symm
          exact hR_le w (Or.inr ⟨⟨hw3, hw4⟩, hw_not_cl1⟩)
        -- Step C helper: no `z ∈ (C₃ ∩ D₄) ∪ (C₄ ∩ D₃)` can satisfy `dist z A₁ < Rstar`.
        have hno_edge_lt : ∀ {E₁ E₂ : Circle} (_hl : IsLensIn F E₁ E₂)
            (hE1 : E₁ ∈ F) (hE2 : E₂ ∈ F) (h1E1 : C₁ ≠ E₁) (h1E2 : C₁ ≠ E₂)
            (hE_ge : ∀ w ∈ (E₁ : Set Plane) ∩ E₂, Rstar ≤ dist w C₁.center)
            {z : Plane}, z ∈ (E₁ : Set Plane) → z ∈ Metric.closedBall E₂.center E₂.radius →
            dist z C₁.center < Rstar → False := by
          intro E₁ E₂ hl hE1 hE2 h1E1 h1E2 hE_ge z hzE1 hz_cl2 hz_lt
          set R' : ℝ := max C₁.radius (dist z C₁.center)
          have hR'_lt : R' < Rstar := max_lt hR_gt hz_lt
          let K : Set Plane := {w : Plane | w ∈ (E₁ : Set Plane) ∧ dist w C₁.center ≤ R'}
          have hK_conn : IsPreconnected K :=
            sphere_le_dist_isPreconnected (hFrad E₁ hE1) C₁.center R'
          have hzK : z ∈ K := ⟨hzE1, le_max_right _ _⟩
          have hK_not_E2 : ∀ w ∈ K, w ∉ (E₂ : Set Plane) := fun w ⟨hw1, hw_le⟩ hw2 ↦
            not_lt_of_ge (hE_ge w ⟨hw1, hw2⟩) (lt_of_le_of_lt hw_le hR'_lt)
          have hK_sub_ball2 : K ⊆ Metric.ball E₂.center E₂.radius := by
            intro w hwK
            by_contra hw_ge
            rw [Metric.mem_ball, not_lt] at hw_ge
            have hz_lt2 : dist z E₂.center < E₂.radius :=
              lt_of_le_of_ne (Metric.mem_closedBall.mp hz_cl2) (hK_not_E2 z hzK)
            have himg := hK_conn.image (fun y : Plane ↦ dist y E₂.center)
              (continuous_id.dist continuous_const).continuousOn
            obtain ⟨u, huK, hu_eq⟩ := himg.Icc_subset ⟨z, hzK, rfl⟩ ⟨w, hwK, rfl⟩
              ⟨le_of_lt hz_lt2, hw_ge⟩
            exact hK_not_E2 u huK hu_eq
          obtain ⟨p, hp1, hpE1⟩ := hFinter C₁ h1F E₁ hE1
          have hpK : p ∈ K := ⟨hpE1, by rw [Metric.mem_sphere.mp hp1]; exact le_max_left _ _⟩
          exact Set.disjoint_left.mp (hl.disjoint_left_arc h1F h1E1 h1E2) hp1
            ⟨hpE1, hK_sub_ball2 hpK⟩
        -- Step B: Rule out `x ∉ C₃` or `x ∉ C₄`.
        have hnot_on_ball : ∀ {E₁ E₂ : Circle} (hl : IsLensIn F E₁ E₂)
            (hE1 : E₁ ∈ F) (hE2 : E₂ ∈ F) (h1E1 : C₁ ≠ E₁) (h1E2 : C₁ ≠ E₂)
            (hA1E1 : C₁.center ≠ E₁.center)
            (hE_ge : ∀ w ∈ (E₁ : Set Plane) ∩ E₂, Rstar ≤ dist w C₁.center),
            x ∈ (E₁ : Set Plane) → x ∈ Metric.ball E₂.center E₂.radius → False := by
          intro E₁ E₂ hl hE1 hE2 h1E1 h1E2 hA1E1 hE_ge hxE1 hx_b2
          have hε : 0 < E₂.radius - dist x E₂.center := sub_pos.mpr (Metric.mem_ball.mp hx_b2)
          have hnot_min : @inner ℝ Plane _ ((1 / E₁.radius) • (x -ᵥ E₁.center))
              ((1 / dist E₁.center C₁.center) • (C₁.center -ᵥ E₁.center)) < 1 := by
            by_contra hge; push Not at hge
            have hd_pos : 0 < dist E₁.center C₁.center := dist_pos.mpr hA1E1.symm
            have hEx := dist_sq_on_sphere_eq (hFrad E₁ hE1) rfl hd_pos rfl hxE1
            obtain ⟨p, hp1, hpE1⟩ := hFinter C₁ h1F E₁ hE1
            have hEp := dist_sq_on_sphere_eq (hFrad E₁ hE1) rfl hd_pos rfl hpE1
            set wp : Plane := (1 / E₁.radius) • (p -ᵥ E₁.center)
            set eE : Plane := (1 / dist E₁.center C₁.center) • (C₁.center -ᵥ E₁.center)
            have hwp : ‖wp‖ = 1 := by
              rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (le_of_lt (hFrad E₁ hE1))),
                ← dist_eq_norm_vsub, Metric.mem_sphere.mp hpE1,
                one_div_mul_cancel (ne_of_gt (hFrad E₁ hE1))]
            have heE : ‖eE‖ = 1 := norm_inv_dist_smul_vsub hA1E1
            have hcs : @inner ℝ Plane _ wp eE ≤ 1 := by
              have := real_inner_le_norm wp eE; rw [hwp, heE, mul_one] at this; exact this
            have hmul_le : 2 * dist E₁.center C₁.center * E₁.radius * @inner ℝ Plane _ wp eE ≤
                2 * dist E₁.center C₁.center * E₁.radius *
                  @inner ℝ Plane _ ((1 / E₁.radius) • (x -ᵥ E₁.center)) eE :=
              mul_le_mul_of_nonneg_left (hcs.trans hge)
                (le_of_lt (by have := hFrad E₁ hE1; positivity))
            have hle_sq : dist x C₁.center ^ 2 ≤ dist p C₁.center ^ 2 := by
              rw [hEx, hEp]; linarith
            rw [hx_dist, Metric.mem_sphere.mp hp1] at hle_sq
            exact not_lt_of_ge ((sq_le_sq₀ (le_of_lt hR_pos) (le_of_lt hr₁)).mp hle_sq) hR_gt
          obtain ⟨q, hqE1, hqx, hqA⟩ :=
            exists_sphere_near_lt_dist (hFrad E₁ hE1) hA1E1 hxE1 hnot_min hε
          have hq_cl2 : q ∈ Metric.closedBall E₂.center E₂.radius := by
            rw [Metric.mem_closedBall]; linarith [dist_triangle q x E₂.center]
          exact hno_edge_lt hl hE1 hE2 h1E1 h1E2 hE_ge hqE1 hq_cl2 (hx_dist ▸ hqA)
        by_cases hx3s : x ∈ (C₃ : Set Plane)
        · refine ⟨hx3s, ?_⟩
          by_contra hx4s
          exact hnot_on_ball hl34 h3F h4F hC13 hC14 hA13 h34_ge hx3s
            (lt_of_le_of_ne (Metric.mem_closedBall.mp hx4) hx4s)
        · by_cases hx4s : x ∈ (C₄ : Set Plane)
          · exfalso
            exact hnot_on_ball hl34.symm h4F h3F hC14 hC13 hA14
              (fun w hw ↦ h34_ge w ⟨hw.2, hw.1⟩) hx4s
              (lt_of_le_of_ne (Metric.mem_closedBall.mp hx3) hx3s)
          · exfalso
            -- `x ∈ ball C₃ ∩ ball C₄`: march along `[x, C₁.center]` to the boundary of `D₃ ∩ D₄`.
            have hx_b3 : x ∈ Metric.ball C₃.center C₃.radius :=
              lt_of_le_of_ne (Metric.mem_closedBall.mp hx3) hx3s
            have hx_b4 : x ∈ Metric.ball C₄.center C₄.radius :=
              lt_of_le_of_ne (Metric.mem_closedBall.mp hx4) hx4s
            let g : ℝ → Plane := AffineMap.lineMap x C₁.center
            have hg_cont : Continuous g := AffineMap.lineMap_continuous
            let T : Set ℝ := {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧
              g t ∈ Metric.closedBall C₃.center C₃.radius ∩ Metric.closedBall C₄.center C₄.radius}
            have hT0 : (0 : ℝ) ∈ T := ⟨⟨le_rfl, zero_le_one⟩, by simp [g, hx3, hx4]⟩
            have hT_bdd : BddAbove T := ⟨1, fun t ht ↦ ht.1.2⟩
            have hT_closed : IsClosed T :=
              isClosed_Icc.inter
                ((Metric.isClosed_closedBall.inter Metric.isClosed_closedBall).preimage hg_cont)
            set t₀ : ℝ := sSup T
            have ht₀_mem : t₀ ∈ T := hT_closed.csSup_mem ⟨0, hT0⟩ hT_bdd
            have ht₀_lt1 : t₀ < 1 := by
              refine lt_of_le_of_ne ht₀_mem.1.2 fun h1 ↦ ?_
              have hA1_in : C₁.center ∈ Metric.closedBall C₃.center C₃.radius ∩
                  Metric.closedBall C₄.center C₄.radius := by
                have := ht₀_mem.2
                simp only [g, h1, AffineMap.lineMap_apply_one] at this
                exact this
              have := hcl_ge C₁.center hA1_in
              rw [dist_self] at this; linarith
            have ht₀_pos : 0 < t₀ := by
              have hopen : IsOpen (g ⁻¹' (Metric.ball C₃.center C₃.radius ∩
                  Metric.ball C₄.center C₄.radius)) :=
                (Metric.isOpen_ball.inter Metric.isOpen_ball).preimage hg_cont
              have h0_in : (0 : ℝ) ∈ g ⁻¹' (Metric.ball C₃.center C₃.radius ∩
                  Metric.ball C₄.center C₄.radius) := by
                simp only [mem_preimage, g, AffineMap.lineMap_apply_zero]; exact ⟨hx_b3, hx_b4⟩
              obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen 0 h0_in
              set t₁ := min (δ / 2) ((1 : ℝ) / 2)
              have ht₁_pos : 0 < t₁ := lt_min (by positivity) (by norm_num)
              have ht₁_ball : t₁ ∈ Metric.ball (0 : ℝ) δ := by
                rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₁_pos]
                exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
              have ht₁_T : t₁ ∈ T := by
                refine ⟨⟨le_of_lt ht₁_pos, (min_le_right _ _).trans (by norm_num)⟩, ?_⟩
                have h := hδ_sub ht₁_ball
                exact ⟨Metric.ball_subset_closedBall h.1, Metric.ball_subset_closedBall h.2⟩
              exact lt_of_lt_of_le ht₁_pos (le_csSup hT_bdd ht₁_T)
            set z : Plane := g t₀
            have hz_dist : dist z C₁.center < Rstar := by
              have hv : z -ᵥ C₁.center = (1 - t₀) • (x -ᵥ C₁.center) := by
                ext i; simp only [z, g, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
                  PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
              rw [dist_eq_norm_vsub, hv, norm_smul, Real.norm_of_nonneg (by linarith),
                ← dist_eq_norm_vsub, hx_dist]
              exact mul_lt_of_lt_one_left hR_pos (by linarith)
            have hz_not_open :
                z ∉ Metric.ball C₃.center C₃.radius ∩ Metric.ball C₄.center C₄.radius := by
              intro hz_in
              have hopen : IsOpen (g ⁻¹' (Metric.ball C₃.center C₃.radius ∩
                  Metric.ball C₄.center C₄.radius)) :=
                (Metric.isOpen_ball.inter Metric.isOpen_ball).preimage hg_cont
              obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen t₀ hz_in
              set t₂ := min (t₀ + δ / 2) 1
              have ht₂_gt : t₀ < t₂ := lt_min (by linarith) ht₀_lt1
              have ht₂_ball : t₂ ∈ Metric.ball t₀ δ := by
                rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht₂_gt)]
                have := min_le_left (t₀ + δ / 2) 1; linarith
              have ht₂_T : t₂ ∈ T := by
                refine ⟨⟨by linarith, min_le_right _ _⟩, ?_⟩
                have h := hδ_sub ht₂_ball
                exact ⟨Metric.ball_subset_closedBall h.1, Metric.ball_subset_closedBall h.2⟩
              exact not_lt_of_ge (le_csSup hT_bdd ht₂_T) ht₂_gt
            by_cases hz3 : z ∈ (C₃ : Set Plane)
            · exact hno_edge_lt hl34 h3F h4F hC13 hC14 h34_ge hz3 ht₀_mem.2.2 hz_dist
            · have hz4 : z ∈ (C₄ : Set Plane) := by
                by_contra hnot4
                exact hz_not_open ⟨lt_of_le_of_ne (Metric.mem_closedBall.mp ht₀_mem.2.1) hz3,
                  lt_of_le_of_ne (Metric.mem_closedBall.mp ht₀_mem.2.2) hnot4⟩
              exact hno_edge_lt hl34.symm h4F h3F hC14 hC13
                (fun w hw ↦ h34_ge w ⟨hw.2, hw.1⟩) hz4 ht₀_mem.2.1 hz_dist
      · exact hav34 C₂ h2F hC23 hC24 x ⟨hx3, hx4⟩ hxD
    · exact Or.inr hext34
  -- Now `M` is a triple intersection in `Fstar = {C₁star, C₂, C₃, C₄}`.
  have hM_triple :
      (M ∈ (C₁star : Set Plane) ∧ M ∈ (C₂ : Set Plane) ∧ M ∈ (C₃ : Set Plane)) ∨
      (M ∈ (C₁star : Set Plane) ∧ M ∈ (C₂ : Set Plane) ∧ M ∈ (C₄ : Set Plane)) ∨
      (M ∈ (C₁star : Set Plane) ∧ M ∈ (C₃ : Set Plane) ∧ M ∈ (C₄ : Set Plane)) ∨
      (M ∈ (C₂ : Set Plane) ∧ M ∈ (C₃ : Set Plane) ∧ M ∈ (C₄ : Set Plane)) := by
    rcases hM_S with (⟨h2, h3⟩ | ⟨h2, h4⟩) | ⟨⟨h3, h4⟩, _⟩
    · exact Or.inl ⟨hM_C1s, h2, h3⟩
    · exact Or.inr (Or.inl ⟨hM_C1s, h2, h4⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hM_C1s, h3, h4⟩))
  obtain ⟨_, _, _, _, hext_1s3, _, _, _⟩ :=
    triple_mem_characterization (C₁ := C₁star) (by simp [Fstar]) hpi_star hnest_star hcw
      (Or.inl hlens_1s2) he34_star hM_triple
  -- Contradiction: `AreExternallyTouching C₁star C₃` gives `dist A₁ A₃ = Rstar + r₃ > r₁ + r₃`,
  -- contradicting `C₁ ∩ C₃ ≠ ∅`.
  obtain ⟨p, hp1, hp3⟩ := hFinter C₁ h1F C₃ h3F
  have htri := dist_triangle C₁.center p C₃.center
  rw [dist_comm C₁.center p, Metric.mem_sphere.mp hp1, Metric.mem_sphere.mp hp3] at htri
  have hd_eq : dist C₁.center C₃.center = Rstar + C₃.radius :=
    (areExternallyTouching_iff.mp hext_1s3).2.2
  linarith

/-! ### 5. Theorem 4 (`\label{theorem:main}`) and Touching-Free Corollary -/

/-- Let `F` be a finite family of pairwise intersecting circles in the plane with no nested closed
discs (`NoNestedDiscs F`). If `e` and `f` are avoiding edges in the red-blue geometric graph
`circleGraph F` placed at `centerPlacement F`, then there exist four circles `c₁, c₂, c₃, c₄ : F`
and a common point `M : Plane` such that:

1. `s(c₁, c₂) = e` and `s(c₃, c₄) = f`,
2. `(c₁.1.center, c₂.1.center, c₃.1.center, c₄.1.center)` is in clockwise strictly convex order,
3. `M` lies on all four circles `c₁, c₂, c₃, c₄`,
4. `c₁` and `c₃` touch externally at `M`, and `c₂` and `c₄` touch externally at `M` (so both
   diagonals `s(c₁, c₃)` and `s(c₂, c₄)` are blue edges in `circleGraph F`), and
5. `e` and `f` are both red edges (`IsLensIn F c₁.1 c₂.1` and `IsLensIn F c₃.1 c₄.1`). -/
theorem avoidingEdges_characterization {F : Finset Circle}
    (hF : IsPairwiseIntersecting F) (hnest : NoNestedDiscs F)
    {e f : Sym2 F}
    (hav : PaperLib.SimpleGraph.AreAvoidingEdges (circleGraph F) (centerPlacement F) e f) :
    ∃ (c₁ c₂ c₃ c₄ : F) (M : Plane),
      s(c₁, c₂) = e ∧ s(c₃, c₄) = f ∧
      (⟨![c₁.1.center, c₂.1.center, c₃.1.center, c₄.1.center]⟩ :
        Polygon Plane 4).reverse.IsStrictlyPosConvex stdPlaneOrientation ∧
      M ∈ (c₁.1 : Set Plane) ∧ M ∈ (c₂.1 : Set Plane) ∧
      M ∈ (c₃.1 : Set Plane) ∧ M ∈ (c₄.1 : Set Plane) ∧
      AreExternallyTouching c₁.1 c₃.1 ∧ AreExternallyTouching c₂.1 c₄.1 ∧
      IsLensIn F c₁.1 c₂.1 ∧ IsLensIn F c₃.1 c₄.1 := by
  classical
  obtain ⟨u, v, x, y, rfl, rfl, huv, hxy, hav_seg⟩ :=
    PaperLib.SimpleGraph.areAvoidingEdges_iff.mp hav
  simp only [centerPlacement_apply] at hav_seg
  obtain ⟨a₁, a₂, a₃, a₄, ha12, ha34, hcw, _⟩ := hav_seg.exists_clockwise_quadrilateral
  have hpick : ∀ {p q : F} {b₁ b₂ : Plane}, s(b₁, b₂) = s(p.1.center, q.1.center) →
      ∃ c₁ c₂ : F, s(c₁, c₂) = s(p, q) ∧ c₁.1.center = b₁ ∧ c₂.1.center = b₂ := by
    intro p q b₁ b₂ h
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨p, q, rfl, rfl, rfl⟩
    · exact ⟨q, p, Sym2.eq_swap, rfl, rfl⟩
  obtain ⟨c₁, c₂, hc12, hA1, hA2⟩ := hpick ha12
  obtain ⟨c₃, c₄, hc34, hA3, hA4⟩ := hpick ha34
  rw [← hA1, ← hA2, ← hA3, ← hA4] at hcw
  have hadj12 : (circleGraph F).Adj c₁ c₂ := by
    rcases Sym2.eq_iff.mp hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huv
    · exact huv.symm
  have hadj34 : (circleGraph F).Adj c₃ c₄ := by
    rcases Sym2.eq_iff.mp hc34 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hxy
    · exact hxy.symm
  -- Restrict to the four-circle subfamily `F₄ = {c₁.1, c₂.1, c₃.1, c₄.1} ⊆ F`.
  let F₄ : Finset Circle := {c₁.1, c₂.1, c₃.1, c₄.1}
  have hF₄_sub : F₄ ⊆ F := by
    intro C hC
    simp only [F₄, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with hC | hC | hC | hC <;> rw [hC]
    · exact c₁.2
    · exact c₂.2
    · exact c₃.2
    · exact c₄.2
  obtain ⟨hFrad, hFinter⟩ := isPairwiseIntersecting_iff.mp hF
  have hpi₄ : IsPairwiseIntersecting F₄ :=
    isPairwiseIntersecting_iff.mpr
      ⟨fun C hC ↦ hFrad C (hF₄_sub hC),
        fun A hA B hB ↦ hFinter A (hF₄_sub hA) B (hF₄_sub hB)⟩
  have hnest₄ : NoNestedDiscs F₄ :=
    noNestedDiscs_iff.mpr fun A hA B hB hne ↦
      noNestedDiscs_iff.mp hnest A (hF₄_sub hA) B (hF₄_sub hB) hne
  have he12_F : IsLensIn F c₁.1 c₂.1 ∨ AreExternallyTouching c₁.1 c₂.1 :=
    circleGraph_adj.mp hadj12
  have he34_F : IsLensIn F c₃.1 c₄.1 ∨ AreExternallyTouching c₃.1 c₄.1 :=
    circleGraph_adj.mp hadj34
  have he12₄ : IsLensIn F₄ c₁.1 c₂.1 ∨ AreExternallyTouching c₁.1 c₂.1 :=
    he12_F.imp (fun hl ↦ hl.mono hF₄_sub (by simp [F₄]) (by simp [F₄])) id
  have he34₄ : IsLensIn F₄ c₃.1 c₄.1 ∨ AreExternallyTouching c₃.1 c₄.1 :=
    he34_F.imp (fun hl ↦ hl.mono hF₄_sub (by simp [F₄]) (by simp [F₄])) id
  obtain ⟨M, htriple⟩ := exists_triple_mem_of_four_avoiding hpi₄ hnest₄ hcw he12₄ he34₄
  obtain ⟨hM1, hM2, hM3, hM4, ht13, ht24, hl12₄, hl34₄⟩ :=
    triple_mem_characterization (by simp [F₄]) hpi₄ hnest₄ hcw he12₄ he34₄ htriple
  have hl12_F : IsLensIn F c₁.1 c₂.1 := he12_F.resolve_right fun ht12 ↦
    not_lt_of_ge (le_of_eq (areExternallyTouching_iff.mp ht12).2.2.symm)
      (areCrossingCircles_iff.mp (isLensIn_iff.mp hl12₄).2.2.1).2.2.2
  have hl34_F : IsLensIn F c₃.1 c₄.1 := he34_F.resolve_right fun ht34 ↦
    not_lt_of_ge (le_of_eq (areExternallyTouching_iff.mp ht34).2.2.symm)
      (areCrossingCircles_iff.mp (isLensIn_iff.mp hl34₄).2.2.1).2.2.2
  exact ⟨c₁, c₂, c₃, c₄, M, hc12, hc34, hcw, hM1, hM2, hM3, hM4, ht13, ht24, hl12_F, hl34_F⟩

/-- If `F` is a pairwise intersecting family of circles in which no two distinct circles touch
(neither externally nor internally), then the lens graph `redGraph F` placed on circle centers
contains no pair of avoiding edges. -/
theorem not_hasAvoidingEdges_of_no_touching {F : Finset Circle}
    (hF : IsPairwiseIntersecting F)
    (hno_touch : ∀ C₁ ∈ F, ∀ C₂ ∈ F, C₁ ≠ C₂ →
      ¬ AreExternallyTouching C₁ C₂ ∧ ¬ AreInternallyTouching C₁ C₂) :
    ¬ PaperLib.SimpleGraph.HasAvoidingEdges (redGraph F) (centerPlacement F) := by
  have hnest : NoNestedDiscs F := by
    rw [noNestedDiscs_iff]
    intro C₁ h1 C₂ h2 hne hsub
    obtain ⟨hFrad, hFinter⟩ := isPairwiseIntersecting_iff.mp hF
    obtain ⟨hlt, hdist⟩ := (closedBall_subset_iff_of_inter_nonempty
      (hFrad C₁ h1) (hFrad C₂ h2) hne (hFinter C₁ h1 C₂ h2)).mp hsub
    exact (hno_touch C₁ h1 C₂ h2 hne).2
      (areInternallyTouching_iff.mpr
        ⟨hFrad C₁ h1, hFrad C₂ h2, hne, by rw [hdist, abs_of_pos (sub_pos.mpr hlt)]⟩)
  intro hav
  have hav' : PaperLib.SimpleGraph.HasAvoidingEdges (circleGraph F) (centerPlacement F) :=
    hav.mono fun _ _ h ↦ circleGraph_adj.mpr (Or.inl (redGraph_adj.mp h))
  obtain ⟨e, f, hef⟩ := (PaperLib.SimpleGraph.hasAvoidingEdges_def _ _).mp hav'
  obtain ⟨c₁, _, c₃, _, _, _, _, _, _, _, _, _, ht13, _, _, _⟩ :=
    avoidingEdges_characterization hF hnest hef
  exact (hno_touch c₁.1 c₁.2 c₃.1 c₃.2 ht13.ne).1 ht13

end Papers.arxiv_2403_05270

end
