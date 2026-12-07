module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akhilesh Badra, Hemant Kumar Singh, "Center
   and radius of a subset of metric space", arXiv:2406.15772 (v1, 2024-06-22),
   https://arxiv.org/abs/2406.15772. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_15772.ExamplesEuclidean

/-!
# Planar Subspace, Diameter, and Concentricity Examples

This module formalizes the planar ambient-non-closedness, subspace-radius, diameter-versus-radius,
and concentricity examples from Sections 3 and 6 of Badra and Singh, *Center and radius of a
subset of metric space* (`arXiv:2406.15772v2`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2406_15772.example_center_not_closed_and_subspace`: the open horizontal segment
  `(0, 1) × {0}` in `EuclideanSpace ℝ (Fin 2)` has non-closed center `A` and radius `0` in the
  ambient plane, while in the subspace `ℝ × {0}` it has center `{(0.5, 0)}` and radius `1 / 2`.
- `Papers.arxiv_2406_15772.example_diam_not_mono_radius`: planar subsets `A₁` and `A₂` with
  `ediam A₂ ≤ ediam A₁` (`2 ≤ 4`) yet `subsetRadius A₁ < subsetRadius A₂` and
  `subsetQuasiRadius A₁ < subsetQuasiRadius A₂` (`0 < 1`).
- `Papers.arxiv_2406_15772.example_3_21_concentric`: the unit circle `sphere 0 1` and the
  punctured disc `closedBall 0 2 \ {0}` in `EuclideanSpace ℝ (Fin 2)` are concentric with common
  center `sphere 0 1` and radii `0` and `1`.
- `Papers.arxiv_2406_15772.example_concentric_same_radius_incomparable`:
  `closedBall 0 1 ∪ {!₂[2, 0]}` and `closedBall 0 1 ∪ {!₂[0, 2]}` in `EuclideanSpace ℝ (Fin 2)`
  are concentric with common center `{0}` and equal radius `1`, yet neither subset is contained in
  the other.

## Source correspondence

- `arXiv:2406.15772v2`, Section 3 (line 263 ambient non-closedness of center and line 305 subspace
  radius comparison).
- `arXiv:2406.15772v2`, Section 6 (line 935 diameter vs. radius example, `\label{3.21}` concentric
  circle and punctured disc, and line 961 incomparable concentric subsets of equal radius).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_15772

open Metric Set Topology
open scoped ENNReal

/-! ### Non-Closed Center, Subspace Radius, and Diameter-vs-Radius Examples -/

section PlanarExamples

private lemma dist_fin2_axis (a c : ℝ) :
    dist (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) !₂[c, 0] = |a - c| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

private lemma interior_eq_empty_of_coord1_eq_zero {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : ∀ p ∈ S, p 1 = 0) : interior S = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  let q : EuclideanSpace ℝ (Fin 2) := !₂[p 0, r / 2]
  have hp1 : p 1 = 0 := hS p (interior_subset hp)
  have hqd : dist q p < r := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, hp1, Real.dist_eq,
      sub_zero, zero_add, sq_abs, Real.sqrt_sq (half_pos hr_pos).le]
    exact half_lt_self hr_pos
  have hq1 : q 1 = 0 := hS q (interior_subset (hr_sub hqd))
  have hq1' : q 1 = r / 2 := rfl
  linarith

/-- In `EuclideanSpace ℝ (Fin 2)`, the open segment `A = {p | p 0 ∈ Ioo 0 1 ∧ p 1 = 0}` equals its
own center, is not closed in `EuclideanSpace ℝ (Fin 2)`, and has radius `0`, whereas in the
horizontal line subspace `Y = {p // p 1 = 0}` it has center `{⟨!₂[0.5, 0], _⟩}` and radius
`ENNReal.ofReal (1 / 2)`. -/
theorem example_center_not_closed_and_subspace :
    let A : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ∈ Ioo 0 1 ∧ p 1 = 0}
    let Y := {p : EuclideanSpace ℝ (Fin 2) // p 1 = 0}
    let AY : Set Y := {p : Y | p.1 0 ∈ Ioo 0 1}
    subsetCenter A = A ∧ ¬ IsClosed (subsetCenter A) ∧ subsetRadius A = 0 ∧
      subsetCenter AY = {⟨!₂[0.5, 0], by simp⟩} ∧
      subsetRadius AY = ENNReal.ofReal (1 / 2) ∧
      subsetRadius A ≤ subsetRadius AY := by
  intro A Y AY
  have hintA : interior A = ∅ := interior_eq_empty_of_coord1_eq_zero fun p hp ↦ hp.2
  have hneA : A.Nonempty := ⟨!₂[0.5, 0], by constructor <;> norm_num⟩
  have hcentA : subsetCenter A = A := subsetCenter_of_interior_eq_empty hintA
  have hradA : subsetRadius A = 0 := subsetRadius_of_interior_eq_empty hneA hintA
  have hncl : ¬ IsClosed (subsetCenter A) := by
    rw [hcentA]
    intro hcl
    have h0_cl : (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) ∈ closure A := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let δ := min (ε / 2) (1 / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
      refine ⟨!₂[δ, 0], ⟨⟨hδ_pos, (min_le_right _ _).trans_lt (by norm_num)⟩, rfl⟩, ?_⟩
      rw [dist_comm, dist_fin2_axis, sub_zero, abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    have h0A : (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) ∈ A :=
      hcl.closure_subset_iff.mpr subset_rfl h0_cl
    exact (lt_irrefl (0 : ℝ)) h0A.1.1
  let e : ℝ ≃ᵢ Y := {
    toFun := fun t ↦ ⟨!₂[t, 0], by simp⟩
    invFun := fun p ↦ p.1 0
    left_inv := fun _ ↦ rfl
    right_inv := fun p ↦ by
      ext i
      fin_cases i
      · rfl
      · simpa using p.2.symm
    isometry_toFun := Isometry.of_dist_eq fun s t ↦
      (dist_fin2_axis s t).trans (Real.dist_eq s t).symm
  }
  have himg : e '' Ioo (0 : ℝ) 1 = AY := by
    ext p
    refine ⟨?_, fun hp ↦ ⟨p.1 0, hp, e.right_inv p⟩⟩
    rintro ⟨t, ht, rfl⟩; exact ht
  have hIoo_cent_rad : subsetCenter (Ioo (0 : ℝ) 1) = {1 / 2} ∧
      subsetRadius (Ioo (0 : ℝ) 1) = ENNReal.ofReal (1 / 2) := by
    have hfr : frontier (Ioo (0 : ℝ) 1) = {0, 1} := frontier_Ioo zero_lt_one
    have hmid_dist : infEDist (1 / 2 : ℝ) (frontier (Ioo (0 : ℝ) 1)) = ENNReal.ofReal (1 / 2) := by
      rw [hfr, Set.insert_eq, infEDist_union, infEDist_singleton, infEDist_singleton,
        edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
      norm_num
    have hcent_Ioo : subsetCenter (Ioo (0 : ℝ) 1) = {1 / 2} := by
      ext x
      simp only [mem_subsetCenter_iff, mem_singleton_iff]
      refine ⟨fun ⟨hx, hmax⟩ ↦ ?_, ?_⟩
      · by_contra hne
        have hlt_r : min x (1 - x) < 1 / 2 := by
          rcases lt_or_gt_of_ne hne with h | h
          · exact min_lt_of_left_lt h
          · exact min_lt_of_right_lt (by linarith)
        have hlt : infEDist x (frontier (Ioo (0 : ℝ) 1)) < ENNReal.ofReal (1 / 2) := by
          rw [hfr, Set.insert_eq, infEDist_union, infEDist_singleton, infEDist_singleton,
            edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, sub_zero,
            abs_of_nonneg hx.1.le, abs_of_nonpos (by linarith [hx.2]), neg_sub,
            ← ENNReal.ofReal_min]
          exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hlt_r
        exact hlt.not_ge (hmid_dist ▸ hmax (1 / 2) (by norm_num))
      · rintro rfl
        refine ⟨by norm_num, fun y hy ↦ ?_⟩
        rw [hmid_dist, hfr, Set.insert_eq, infEDist_union, infEDist_singleton, infEDist_singleton,
          edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, sub_zero,
          abs_of_nonneg hy.1.le, abs_of_nonpos (by linarith [hy.2]), neg_sub, ← ENNReal.ofReal_min]
        apply ENNReal.ofReal_le_ofReal
        rcases le_total y (1 / 2) with h | h
        · exact (min_le_left _ _).trans h
        · exact (min_le_right _ _).trans (by linarith)
    have hmid_cent : (1 / 2 : ℝ) ∈ subsetCenter (Ioo (0 : ℝ) 1) := by rw [hcent_Ioo]; rfl
    exact ⟨hcent_Ioo, by rw [subsetRadius_eq_infEDist_of_mem hmid_cent, hmid_dist]⟩
  have hcentAY : subsetCenter AY = {⟨!₂[0.5, 0], by simp⟩} := by
    rw [← himg, ← image_subsetCenter e, hIoo_cent_rad.1, Set.image_singleton,
      show (1 / 2 : ℝ) = 0.5 by norm_num]
    rfl
  have hradAY : subsetRadius AY = ENNReal.ofReal (1 / 2) := by
    rw [← himg, subsetRadius_image_isometryEquiv e, hIoo_cent_rad.2]
  exact ⟨hcentA, hncl, hradA, hcentAY, hradAY, hradA ▸ bot_le⟩

/-- In `EuclideanSpace ℝ (Fin 2)`, the horizontal segment `A₁ = [-2, 2] × {0}` and the closed disc
`A₂ = closedBall !₂[4, 0] 1` satisfy `ediam A₂ ≤ ediam A₁` (`2 ≤ 4`), whereas
`subsetRadius A₁ = subsetQuasiRadius A₁ = 0 < 1 = subsetRadius A₂ = subsetQuasiRadius A₂`. -/
theorem example_diam_not_mono_radius :
    let A₁ : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ∈ Icc (-2) 2 ∧ p 1 = 0}
    let A₂ : Set (EuclideanSpace ℝ (Fin 2)) := closedBall !₂[4, 0] 1
    ediam A₁ = ENNReal.ofReal 4 ∧ ediam A₂ = ENNReal.ofReal 2 ∧ ediam A₂ ≤ ediam A₁ ∧
      subsetRadius A₁ = 0 ∧ subsetQuasiRadius A₁ = 0 ∧
      subsetRadius A₂ = ENNReal.ofReal 1 ∧ subsetQuasiRadius A₂ = ENNReal.ofReal 1 ∧
      subsetRadius A₁ < subsetRadius A₂ ∧ subsetQuasiRadius A₁ < subsetQuasiRadius A₂ := by
  intro A₁ A₂
  have hdiam₁ : ediam A₁ = ENNReal.ofReal 4 := by
    refine le_antisymm ?_ ?_
    · refine ediam_le_of_forall_dist_le fun x hx y hy ↦ ?_
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, hx.2, hy.2, dist_self,
        zero_pow two_ne_zero, add_zero, Real.sqrt_sq dist_nonneg, Real.dist_eq, abs_le]
      constructor <;> linarith [hx.1.1, hx.1.2, hy.1.1, hy.1.2]
    · have h1 : (!₂[-2, 0] : EuclideanSpace ℝ (Fin 2)) ∈ A₁ := by constructor <;> norm_num
      have h2 : (!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) ∈ A₁ := by constructor <;> norm_num
      refine (edist_le_ediam_of_mem h1 h2).trans_eq' ?_
      rw [edist_dist, dist_fin2_axis]
      norm_num
  have hdiam₂ : ediam A₂ = ENNReal.ofReal 2 := by
    refine le_antisymm ?_ ?_
    · refine ediam_le_of_forall_dist_le fun x hx y hy ↦ ?_
      calc
        dist x y ≤ dist x !₂[4, 0] + dist !₂[4, 0] y := dist_triangle _ _ _
        _ = dist x !₂[4, 0] + dist y !₂[4, 0] := by rw [dist_comm !₂[4, 0] y]
        _ ≤ 1 + 1 := add_le_add (mem_closedBall.mp hx) (mem_closedBall.mp hy)
        _ = 2 := by norm_num
    · have h1 : (!₂[3, 0] : EuclideanSpace ℝ (Fin 2)) ∈ A₂ := by
        rw [mem_closedBall, dist_fin2_axis]; norm_num
      have h2 : (!₂[5, 0] : EuclideanSpace ℝ (Fin 2)) ∈ A₂ := by
        rw [mem_closedBall, dist_fin2_axis]; norm_num
      refine (edist_le_ediam_of_mem h1 h2).trans_eq' ?_
      rw [edist_dist, dist_fin2_axis]; norm_num
  have hint₁ : interior A₁ = ∅ := interior_eq_empty_of_coord1_eq_zero fun p hp ↦ hp.2
  have hne₁ : A₁.Nonempty := ⟨!₂[0, 0], by constructor <;> norm_num⟩
  have hrad₁ : subsetRadius A₁ = 0 := subsetRadius_of_interior_eq_empty hne₁ hint₁
  have hqrad₁ : subsetQuasiRadius A₁ = 0 := by
    rwa [subsetQuasiRadius_eq_subsetRadius]
  have hrad₂ : subsetRadius A₂ = ENNReal.ofReal 1 :=
    subsetRadius_closedBall (!₂[4, 0] : EuclideanSpace ℝ (Fin 2)) zero_lt_one
  have hqrad₂ : subsetQuasiRadius A₂ = ENNReal.ofReal 1 := by
    rwa [subsetQuasiRadius_eq_subsetRadius]
  have hlt : (0 : ℝ≥0∞) < ENNReal.ofReal 1 := ENNReal.ofReal_pos.mpr zero_lt_one
  exact ⟨hdiam₁, hdiam₂, by rw [hdiam₁, hdiam₂]; exact ENNReal.ofReal_le_ofReal (by norm_num),
    hrad₁, hqrad₁, hrad₂, hqrad₂, hrad₁ ▸ hrad₂ ▸ hlt, hqrad₁ ▸ hqrad₂ ▸ hlt⟩

end PlanarExamples

/-! ### Concentricity Examples -/

section ConcentricExamples

private lemma unitClosedBall_union_point_center_radius {p : EuclideanSpace ℝ (Fin 2)}
    (hp : ‖p‖ = 2) :
    subsetCenter (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∪ {p}) = {0} ∧
      subsetRadius (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∪ {p}) = ENNReal.ofReal 1 := by
  let D : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1
  have hcentD : subsetCenter D = {0} := subsetCenter_closedBall 0 zero_lt_one
  have hradD : subsetRadius D = ENNReal.ofReal 1 := subsetRadius_closedBall 0 zero_lt_one
  have h0_centD : (0 : EuclideanSpace ℝ (Fin 2)) ∈ subsetCenter D := by rw [hcentD]; rfl
  have h0_frD : infEDist (0 : EuclideanSpace ℝ (Fin 2)) (frontier D) = ENNReal.ofReal 1 := by
    rw [← subsetRadius_eq_infEDist_of_mem h0_centD, hradD]
  have hp_not_D : p ∉ D := by rw [mem_closedBall_zero_iff, hp]; norm_num
  have hdisj1 : Disjoint (closure D) {p} := by
    rw [isClosed_closedBall.closure_eq, disjoint_singleton_right]; exact hp_not_D
  have hdisj2 : Disjoint D (closure {p}) := by
    rw [isClosed_singleton.closure_eq, disjoint_singleton_right]; exact hp_not_D
  have hfr_p : frontier ({p} : Set (EuclideanSpace ℝ (Fin 2))) = {p} := by
    simpa using frontier_sphere' p 0
  have hfr : frontier (D ∪ {p}) = frontier D ∪ {p} := by
    rw [Topology.frontier_union_eq_of_disjoint_closure hdisj1 hdisj2, hfr_p]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ D ∪ {p} :=
    Or.inl (mem_closedBall_self zero_le_one)
  have h0_dist :
      infEDist (0 : EuclideanSpace ℝ (Fin 2)) (frontier (D ∪ {p})) = ENNReal.ofReal 1 := by
    rw [hfr, infEDist_union, h0_frD, infEDist_singleton, edist_dist, dist_zero_left, hp,
      ← ENNReal.ofReal_min]
    simp
  have hcent : subsetCenter (D ∪ {p}) = {0} := by
    ext x
    simp only [mem_subsetCenter_iff, mem_singleton_iff]
    refine ⟨fun ⟨hx, hmax⟩ ↦ ?_, ?_⟩
    · by_contra hne
      rcases hx with hxD | hxp
      · have hx_nc : x ∉ subsetCenter D := by rw [hcentD]; exact hne
        have hx_ne_rad : infEDist x (frontier D) ≠ subsetRadius D := fun heq ↦
          hx_nc (mem_subsetCenter_iff_eq_subsetRadius.mpr ⟨hxD, heq⟩)
        have hltD : infEDist x (frontier D) < ENNReal.ofReal 1 :=
          hradD ▸ lt_of_le_of_ne (infEDist_le_subsetRadius hxD) hx_ne_rad
        have hlt : infEDist x (frontier (D ∪ {p})) < ENNReal.ofReal 1 :=
          (hfr ▸ infEDist_anti subset_union_left).trans_lt hltD
        exact hlt.not_ge (h0_dist ▸ hmax 0 h0_mem)
      · rw [mem_singleton_iff] at hxp
        subst hxp
        have hlt : infEDist x (frontier (D ∪ {x})) < ENNReal.ofReal 1 := by
          rw [infEDist_zero_of_mem (hfr ▸ Or.inr rfl)]
          exact ENNReal.ofReal_pos.mpr zero_lt_one
        exact hlt.not_ge (h0_dist ▸ hmax 0 h0_mem)
    · rintro rfl
      refine ⟨h0_mem, fun y hy ↦ ?_⟩
      rw [h0_dist]
      rcases hy with hyD | hy_p
      · calc
          infEDist y (frontier (D ∪ {p})) ≤ infEDist y (frontier D) :=
            hfr ▸ infEDist_anti subset_union_left
          _ ≤ subsetRadius D := infEDist_le_subsetRadius hyD
          _ = ENNReal.ofReal 1 := hradD
      · rw [mem_singleton_iff] at hy_p
        subst hy_p
        rw [infEDist_zero_of_mem (hfr ▸ Or.inr rfl)]
        exact bot_le
  have h0_cent : (0 : EuclideanSpace ℝ (Fin 2)) ∈ subsetCenter (D ∪ {p}) := by rw [hcent]; rfl
  exact ⟨hcent, by rw [subsetRadius_eq_infEDist_of_mem h0_cent, h0_dist]⟩

/-- In `EuclideanSpace ℝ (Fin 2)`, the unit circle `sphere 0 1` and the punctured disc
`closedBall 0 2 \ {0}` are concentric with common center `sphere 0 1` and radii `0` and `1`. -/
theorem example_3_21_concentric :
    let S : Set (EuclideanSpace ℝ (Fin 2)) := sphere 0 1
    let A : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 2 \ {0}
    AreConcentric S A ∧
      subsetCenter S = S ∧
      subsetCenter A = S ∧
      subsetRadius S = 0 ∧
      subsetRadius A = ENNReal.ofReal 1 := by
  intro S A
  have hS := example_circle_real2
  have h2_div : (2 : ℝ) / 2 = 1 := by norm_num
  have hA_cent : subsetCenter A = S := by
    simpa [A, S, h2_div] using
      subsetCenter_punctured_closedBall (0 : EuclideanSpace ℝ (Fin 2)) two_pos
  have hA_rad : subsetRadius A = ENNReal.ofReal 1 := by
    simpa [A, h2_div] using
      subsetRadius_punctured_closedBall (0 : EuclideanSpace ℝ (Fin 2)) two_pos
  have hne : (subsetCenter S).Nonempty := by
    rw [hS.1]
    exact NormedSpace.sphere_nonempty.mpr zero_le_one
  exact ⟨areConcentric_iff.mpr ⟨hne, hS.1.trans hA_cent.symm⟩, hS.1, hA_cent, hS.2, hA_rad⟩

/-- In `EuclideanSpace ℝ (Fin 2)`, `A = closedBall 0 1 ∪ {!₂[2, 0]}` and
`B = closedBall 0 1 ∪ {!₂[0, 2]}` are concentric with common center `{0}` and equal radius `1`,
yet neither `A ⊆ B` nor `B ⊆ A`. -/
theorem example_concentric_same_radius_incomparable :
    let A : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1 ∪ {!₂[2, 0]}
    let B : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1 ∪ {!₂[0, 2]}
    AreConcentric A B ∧
      subsetCenter A = {0} ∧
      subsetRadius A = ENNReal.ofReal 1 ∧
      subsetRadius B = ENNReal.ofReal 1 ∧
      ¬ A ⊆ B ∧ ¬ B ⊆ A := by
  intro A B
  have hp1 : ‖(!₂[2, 0] : EuclideanSpace ℝ (Fin 2))‖ = 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_two, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num
  have hp2 : ‖(!₂[0, 2] : EuclideanSpace ℝ (Fin 2))‖ = 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_two, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num
  have hA := unitClosedBall_union_point_center_radius hp1
  have hB := unitClosedBall_union_point_center_radius hp2
  have hAB : ¬ A ⊆ B := by
    intro hsub
    rcases hsub (Or.inr rfl) with hD | heq
    · rw [mem_closedBall_zero_iff, hp1] at hD; linarith
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq; norm_num at h0
  have hBA : ¬ B ⊆ A := by
    intro hsub
    rcases hsub (Or.inr rfl) with hD | heq
    · rw [mem_closedBall_zero_iff, hp2] at hD; linarith
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq; norm_num at h0
  exact ⟨areConcentric_iff.mpr ⟨⟨0, by rw [hA.1]; rfl⟩, hA.1.trans hB.1.symm⟩,
    hA.1, hA.2, hB.2, hAB, hBA⟩

end ConcentricExamples

end Papers.arxiv_2406_15772
