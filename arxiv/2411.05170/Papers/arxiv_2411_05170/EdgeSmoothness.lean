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

public import Papers.arxiv_2411_05170.Blossom

import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Edge Smoothness for Piecewise Cubic Polynomials

This module formalizes Lemma 1 of Grošelj and Speleers (`arXiv:2411.05170v1`): the analytic
edge-smoothness predicate `IsSmoothAcrossEdge`, Ramshaw's blossom characterization across a
shared edge (`isSmoothAcrossEdge_iff_cubicBlossom`), the $C^1$ and $C^2$ shared-edge criteria
(`smoothness_edge_c1`, `smoothness_edge_c2`), and concrete sharpness witnesses on
`SimplexSpline.stdSquareTriangulation`.

## Main declarations

* `Papers.arxiv_2411_05170.IsSmoothAcrossEdge`: $C^r$ regularity on the interior of the union
  of two planar triangles, with `isSmoothAcrossEdge_iff_iteratedFDeriv_eq_on_segment` and
  `isSmoothAcrossEdge_iff_contDiffOn_union`.
* `Papers.arxiv_2411_05170.openSegment_subset_interior_union_of_shared_edge`: openness of the
  interior of a shared edge inside the union of two nonoverlapping triangles.
* `Papers.arxiv_2411_05170.isSmoothAcrossEdge_iff_cubicBlossom`: Ramshaw's blossom
  characterization for $r \le 2$, with $r = 1$ and $r = 2$ symmetric specializations.
* `Papers.arxiv_2411_05170.smoothness_edge_c1`,
  `Papers.arxiv_2411_05170.smoothness_edge_c2`: shared-edge $C^1$ and $C^2$ criteria.
* `Papers.arxiv_2411_05170.witness_stdSquare_c1_not_c2_and_c2`: concrete witness separating
  $C^1$ and $C^2$ edge smoothness on `SimplexSpline.stdSquareTriangulation`.

## Source correspondence

Corresponds to `ps3_symmetries.tex` (arXiv:2411.05170v1):
* Lemma 1 (`\label{lem:smoothness_edge}`, lines 153--199): `IsSmoothAcrossEdge`,
  `isSmoothAcrossEdge_iff_cubicBlossom`,
  `smoothness_edge_c1`, and
  `smoothness_edge_c2`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_05170

open Filter Set
open scoped Topology

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev Mv2 := MvPolynomial (Fin 2) ℝ

/-! ### 1. Smoothness Across a Shared Edge and Lemma 1 -/

section SharedEdgeSmoothness

/-- A function `f` is **$C^r$ smooth across the shared edge** of `T₁` and `T₂` if it is `C^r` on
`interior (T₁.closedSimplex ∪ T₂.closedSimplex)`. -/
def IsSmoothAcrossEdge (r : ℕ)
    (T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ContDiffOn ℝ r f (interior (T₁.closedSimplex ∪ T₂.closedSimplex))

theorem isSmoothAcrossEdge_def (r : ℕ)
    (T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsSmoothAcrossEdge r T₁ T₂ f =
      ContDiffOn ℝ r f (interior (T₁.closedSimplex ∪ T₂.closedSimplex)) := rfl

theorem isSmoothAcrossEdge_iff (r : ℕ)
    (T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsSmoothAcrossEdge r T₁ T₂ f ↔
      ContDiffOn ℝ r f (interior (T₁.closedSimplex ∪ T₂.closedSimplex)) := Iff.rfl

theorem isSmoothAcrossEdge_comm (r : ℕ)
    (T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsSmoothAcrossEdge r T₁ T₂ f ↔ IsSmoothAcrossEdge r T₂ T₁ f := by
  simp [isSmoothAcrossEdge_def, Set.union_comm]

private lemma exists_tri_edge_indices (T : Affine.Triangle ℝ E2) {u v : E2}
    (h : s(u, v) ∈ SimplexSpline.triEdgeSet T) :
    ∃ i j k : Fin 3, i ≠ j ∧ k ≠ i ∧ k ≠ j ∧
      (∀ m : Fin 3, m = i ∨ m = j ∨ m = k) ∧ T.points i = u ∧ T.points j = v := by
  obtain ⟨i, hi⟩ := (SimplexSpline.mem_triEdgeSet_iff_exists T).mp h
  have hfin : i ≠ i + 1 ∧ i + 2 ≠ i ∧ i + 2 ≠ i + 1 ∧
      ∀ m : Fin 3, m = i ∨ m = i + 1 ∨ m = i + 2 := by
    fin_cases i <;> decide
  rw [Sym2.eq_iff] at hi
  rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨i, i + 1, i + 2, hfin.1, hfin.2.1, hfin.2.2.1, hfin.2.2.2, h1, h2⟩
  · exact ⟨i + 1, i, i + 2, hfin.1.symm, hfin.2.2.1, hfin.2.1,
      fun m ↦ by rcases hfin.2.2.2 m with rfl | rfl | rfl <;> tauto, h2, h1⟩

/-- Every point of the open shared edge `openSegment ℝ u v` lies in the interior of
`T₁.closedSimplex ∪ T₂.closedSimplex`. -/
theorem openSegment_subset_interior_union_of_shared_edge
    {T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {u v : EuclideanSpace ℝ (Fin 2)}
    (he₁ : s(u, v) ∈ SimplexSpline.triEdgeSet T₁)
    (he₂ : s(u, v) ∈ SimplexSpline.triEdgeSet T₂)
    (hinter : T₁.closedSimplex ∩ T₂.closedSimplex = segment ℝ u v) :
    openSegment ℝ u v ⊆ interior (T₁.closedSimplex ∪ T₂.closedSimplex) := by
  obtain ⟨i₁, j₁, k₁, hij₁, hk₁i, hk₁j, hpart₁, hi₁, hj₁⟩ := exists_tri_edge_indices T₁ he₁
  obtain ⟨i₂, j₂, k₂, hij₂, hk₂i, hk₂j, hpart₂, hi₂, hj₂⟩ := exists_tri_edge_indices T₂ he₂
  let w₁ := T₁.points k₁
  let w₂ := T₂.points k₂
  have hw₂_ne : baryCoord T₁ k₁ w₂ ≠ 0 := by
    intro h0
    let β : Fin 3 → ℝ := fun m ↦
      if m = i₂ then baryCoord T₁ i₁ w₂ else if m = j₂ then baryCoord T₁ j₁ w₂ else 0
    have hsum1 : ∑ m : Fin 3, baryCoord T₁ m w₂ =
        baryCoord T₁ i₁ w₂ + baryCoord T₁ j₁ w₂ + baryCoord T₁ k₁ w₂ := by
      have hset : (Finset.univ : Finset (Fin 3)) = {i₁, j₁, k₁} := by
        ext m; simp [hpart₁ m]
      rw [hset, Finset.sum_insert (by simp [hij₁, hk₁i.symm]),
        Finset.sum_insert (by simp [hk₁j.symm]), Finset.sum_singleton]; ring
    have hsum_vec : ∑ m : Fin 3, baryCoord T₁ m w₂ • T₁.points m =
        baryCoord T₁ i₁ w₂ • u + baryCoord T₁ j₁ w₂ • v + baryCoord T₁ k₁ w₂ • w₁ := by
      have hset : (Finset.univ : Finset (Fin 3)) = {i₁, j₁, k₁} := by
        ext m; simp [hpart₁ m]
      rw [hset, Finset.sum_insert (by simp [hij₁, hk₁i.symm]),
        Finset.sum_insert (by simp [hk₁j.symm]), Finset.sum_singleton, hi₁, hj₁]
      change _ = _
      abel
    have hβ1 : ∑ m : Fin 3, β m = 1 := by
      have hset : (Finset.univ : Finset (Fin 3)) = {i₂, j₂, k₂} := by
        ext m; simp [hpart₂ m]
      rw [hset, Finset.sum_insert (by simp [hij₂, hk₂i.symm]),
        Finset.sum_insert (by simp [hk₂j.symm]), Finset.sum_singleton]
      simp only [β, ↓reduceIte, ite_eq_right hij₂.symm, ite_eq_right hk₂i, ite_eq_right hk₂j]
      linarith [sum_baryCoord T₁ w₂, hsum1]
    have hβx : ∑ m : Fin 3, β m • T₂.points m = w₂ := by
      have hset : (Finset.univ : Finset (Fin 3)) = {i₂, j₂, k₂} := by
        ext m; simp [hpart₂ m]
      rw [hset, Finset.sum_insert (by simp [hij₂, hk₂i.symm]),
        Finset.sum_insert (by simp [hk₂j.symm]), Finset.sum_singleton]
      simp only [β, ↓reduceIte, ite_eq_right hij₂.symm, ite_eq_right hk₂i, ite_eq_right hk₂j,
        zero_smul, add_zero, hi₂, hj₂]
      have hs := sum_baryCoord_smul T₁ w₂
      rw [hsum_vec, h0, zero_smul, add_zero] at hs
      exact hs
    have hcoord := affineMap_sum_smul (baryCoord T₂ k₂) Finset.univ β T₂.points hβ1
    rw [hβx, baryCoord_apply_point, ite_eq_left rfl] at hcoord
    have hzero : ∑ m : Fin 3, β m * baryCoord T₂ k₂ (T₂.points m) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by
        simp only [baryCoord_apply_point, β]
        by_cases hmi : m = i₂
        · rw [ite_eq_left hmi, ite_eq_right (fun h ↦ hk₂i (h.trans hmi)), mul_zero]
        · rw [ite_eq_right hmi]
          by_cases hmj : m = j₂
          · rw [ite_eq_left hmj, ite_eq_right (fun h ↦ hk₂j (h.trans hmj)), mul_zero]
          · rw [ite_eq_right hmj, zero_mul]
    linarith
  have hw₂_neg : baryCoord T₁ k₁ w₂ < 0 := by
    by_contra hnn
    have hpos : 0 < baryCoord T₁ k₁ w₂ := lt_of_le_of_ne (not_lt.mp hnn) (Ne.symm hw₂_ne)
    let m₀ : E2 := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v
    let M : ℝ := |baryCoord T₁ i₁ w₂| + |baryCoord T₁ j₁ w₂| + 1
    let ε : ℝ := min (1 / 2 : ℝ) (1 / (4 * M))
    have hM : 0 < M := by positivity
    have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
    have hεhalf : ε ≤ 1 / 2 := min_le_left _ _
    let z : E2 := (1 - ε) • m₀ + ε • w₂
    have hm₀_aff : ∀ (ℓ : E2 →ᵃ[ℝ] ℝ), ℓ m₀ = (1 / 2 : ℝ) * ℓ u + (1 / 2 : ℝ) * ℓ v := fun ℓ ↦ by
      have hm₀_eq : AffineMap.lineMap u v (1 / 2 : ℝ) = m₀ := by
        simp only [AffineMap.lineMap_apply_module, m₀]; norm_num
      have hap := ℓ.apply_lineMap u v (1 / 2 : ℝ)
      rw [hm₀_eq, AffineMap.lineMap_apply_module] at hap
      simp only [smul_eq_mul] at hap
      linarith
    have hz_aff : ∀ (ℓ : E2 →ᵃ[ℝ] ℝ), ℓ z = (1 - ε) * ℓ m₀ + ε * ℓ w₂ := fun ℓ ↦ by
      simpa [z, AffineMap.lineMap_apply_module] using ℓ.apply_lineMap m₀ w₂ ε
    have hzT₂ : z ∈ T₂.closedSimplex := (mem_closedSimplex_iff_baryCoord_nonneg T₂).mpr fun m ↦ by
      rw [hz_aff, hm₀_aff]
      rcases hpart₂ m with rfl | rfl | rfl
      · rw [← hi₂, baryCoord_apply_point, ite_eq_left rfl, ← hj₂, baryCoord_apply_point,
          ite_eq_right hij₂, baryCoord_apply_point, ite_eq_right hk₂i.symm]
        linarith
      · rw [← hi₂, baryCoord_apply_point, ite_eq_right hij₂.symm, ← hj₂, baryCoord_apply_point,
          ite_eq_left rfl, baryCoord_apply_point, ite_eq_right hk₂j.symm]
        linarith
      · rw [← hi₂, baryCoord_apply_point, ite_eq_right hk₂i, ← hj₂, baryCoord_apply_point,
          ite_eq_right hk₂j, baryCoord_apply_point, ite_eq_left rfl]
        linarith
    have hzT₁ : z ∈ T₁.closedSimplex := (mem_closedSimplex_iff_baryCoord_nonneg T₁).mpr fun m ↦ by
      rw [hz_aff, hm₀_aff]
      have hbound : ∀ t : ℝ, |t| ≤ M → (1 - ε) * (1 / 2) + ε * t ≥ 0 := fun t ht ↦ by
        have h1 : (1 - ε) * (1 / 2 : ℝ) ≥ 1 / 4 := by linarith
        have h2 : ε * (-t) ≤ ε * M := mul_le_mul_of_nonneg_left (neg_le_abs t |>.trans ht) hε0.le
        have h3 : ε * M ≤ 1 / 4 := by
          have := mul_le_mul_of_nonneg_right (min_le_right (1 / 2 : ℝ) (1 / (4 * M))) hM.le
          have h4M : (1 / (4 * M)) * M = 1 / 4 := by field_simp [hM.ne']
          linarith
        linarith
      rcases hpart₁ m with hmi | hmj | hmk
      · rw [hmi, ← hi₁, baryCoord_apply_point, ite_eq_left rfl, ← hj₁, baryCoord_apply_point,
          ite_eq_right hij₁]
        have := hbound (baryCoord T₁ i₁ w₂)
          (by dsimp [M]; linarith [abs_nonneg (baryCoord T₁ j₁ w₂)])
        linarith
      · rw [hmj, ← hi₁, baryCoord_apply_point, ite_eq_right hij₁.symm, ← hj₁,
          baryCoord_apply_point, ite_eq_left rfl]
        have := hbound (baryCoord T₁ j₁ w₂)
          (by dsimp [M]; linarith [abs_nonneg (baryCoord T₁ i₁ w₂)])
        linarith
      · rw [hmk, ← hi₁, baryCoord_apply_point, ite_eq_right hk₁i, ← hj₁,
          baryCoord_apply_point, ite_eq_right hk₁j]
        nlinarith
    have hzseg : z ∈ segment ℝ u v := hinter ▸ ⟨hzT₁, hzT₂⟩
    obtain ⟨b, -, hzx⟩ := (segment_eq_image ℝ u v ▸ hzseg)
    have hz_zero : baryCoord T₁ k₁ z = 0 := by
      have hline : baryCoord T₁ k₁ ((1 - b) • u + b • v) =
          (1 - b) * baryCoord T₁ k₁ u + b * baryCoord T₁ k₁ v := by
        simpa [AffineMap.lineMap_apply_module] using (baryCoord T₁ k₁).apply_lineMap u v b
      rw [← hzx, hline, ← hi₁, baryCoord_apply_point, ite_eq_right hk₁i, ← hj₁,
        baryCoord_apply_point, ite_eq_right hk₁j]
      ring
    have hz_pos : 0 < baryCoord T₁ k₁ z := by
      rw [hz_aff, hm₀_aff, ← hi₁, baryCoord_apply_point, ite_eq_right hk₁i, ← hj₁,
        baryCoord_apply_point, ite_eq_right hk₁j]
      nlinarith
    linarith
  have hrel : ∀ y : E2, baryCoord T₂ k₂ y = baryCoord T₁ k₁ y * baryCoord T₂ k₂ w₁ := fun y ↦ by
    have hy := sum_baryCoord_smul T₁ y
    have hap := affineMap_sum_smul (baryCoord T₂ k₂) Finset.univ (fun m ↦ baryCoord T₁ m y)
      T₁.points (sum_baryCoord T₁ y)
    rw [hy] at hap
    have hset : (Finset.univ : Finset (Fin 3)) = {i₁, j₁, k₁} := by
      ext m; simp [hpart₁ m]
    rw [hap, hset, Finset.sum_insert (by simp [hij₁, hk₁i.symm]),
      Finset.sum_insert (by simp [hk₁j.symm]), Finset.sum_singleton, hi₁, hj₁,
      ← hi₂, baryCoord_apply_point, ite_eq_right hk₂i, ← hj₂, baryCoord_apply_point,
      ite_eq_right hk₂j]
    ring
  have hw₁_neg : baryCoord T₂ k₂ w₁ < 0 := by
    have h1 := hrel w₂
    have hval : baryCoord T₂ k₂ w₂ = 1 := by
      dsimp [w₂]; rw [baryCoord_apply_point, ite_eq_left rfl]
    rw [hval] at h1
    nlinarith
  intro x hx
  rw [openSegment_eq_image] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  let U : Set E2 :=
    (baryCoord T₁ i₁) ⁻¹' Ioi 0 ∩ (baryCoord T₁ j₁) ⁻¹' Ioi 0 ∩
      (baryCoord T₂ i₂) ⁻¹' Ioi 0 ∩ (baryCoord T₂ j₂) ⁻¹' Ioi 0
  have hU_open : IsOpen U :=
    (((isOpen_Ioi.preimage (SimplexSpline.contDiff_affineMap (baryCoord T₁ i₁)).continuous).inter
      (isOpen_Ioi.preimage (SimplexSpline.contDiff_affineMap (baryCoord T₁ j₁)).continuous)).inter
      (isOpen_Ioi.preimage (SimplexSpline.contDiff_affineMap (baryCoord T₂ i₂)).continuous)).inter
      (isOpen_Ioi.preimage (SimplexSpline.contDiff_affineMap (baryCoord T₂ j₂)).continuous)
  have hline : ∀ (ℓ : E2 →ᵃ[ℝ] ℝ), ℓ ((1 - t) • u + t • v) = (1 - t) * ℓ u + t * ℓ v :=
    fun ℓ ↦ by simpa [AffineMap.lineMap_apply_module] using ℓ.apply_lineMap u v t
  have hxU : (1 - t) • u + t • v ∈ U := by
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> simp only [Set.mem_preimage, Set.mem_Ioi, hline]
    · rw [← hi₁, baryCoord_apply_point, ite_eq_left rfl, ← hj₁, baryCoord_apply_point,
        ite_eq_right hij₁]
      linarith [ht.1, ht.2]
    · rw [← hi₁, baryCoord_apply_point, ite_eq_right hij₁.symm, ← hj₁, baryCoord_apply_point,
        ite_eq_left rfl]
      linarith [ht.1, ht.2]
    · rw [← hi₂, baryCoord_apply_point, ite_eq_left rfl, ← hj₂, baryCoord_apply_point,
        ite_eq_right hij₂]
      linarith [ht.1, ht.2]
    · rw [← hi₂, baryCoord_apply_point, ite_eq_right hij₂.symm, ← hj₂, baryCoord_apply_point,
        ite_eq_left rfl]
      linarith [ht.1, ht.2]
  have hU_sub : U ⊆ T₁.closedSimplex ∪ T₂.closedSimplex := fun y hy ↦ by
    rcases le_or_gt 0 (baryCoord T₁ k₁ y) with hk1 | hk1
    · left; refine (mem_closedSimplex_iff_baryCoord_nonneg T₁).mpr fun m ↦ ?_
      rcases hpart₁ m with rfl | rfl | rfl
      · exact hy.1.1.1.le
      · exact hy.1.1.2.le
      · exact hk1
    · right; refine (mem_closedSimplex_iff_baryCoord_nonneg T₂).mpr fun m ↦ ?_
      rcases hpart₂ m with rfl | rfl | rfl
      · exact hy.1.2.le
      · exact hy.2.le
      · rw [hrel y]; exact (mul_pos_of_neg_of_neg hk1 hw₁_neg).le
  exact interior_maximal hU_sub hU_open hxU

/-- **Edge smoothness equivalence**: for two nonoverlapping planar triangles sharing edge `[u, v]`
and a piecewise cubic function `f`, `IsSmoothAcrossEdge r T₁ T₂ f` is equivalent to matching
iterated Fréchet derivatives up to order `r` along `segment ℝ u v`. -/
theorem isSmoothAcrossEdge_iff_iteratedFDeriv_eq_on_segment
    {r : ℕ} {T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {u v : EuclideanSpace ℝ (Fin 2)}
    (he₁ : s(u, v) ∈ SimplexSpline.triEdgeSet T₁)
    (he₂ : s(u, v) ∈ SimplexSpline.triEdgeSet T₂)
    (hinter : T₁.closedSimplex ∩ T₂.closedSimplex = segment ℝ u v)
    {P₁ P₂ : SimplexSpline.polyFun2 3} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h₁ : ∀ x ∈ T₁.closedSimplex, f x = P₁.1 x)
    (h₂ : ∀ x ∈ T₂.closedSimplex, f x = P₂.1 x) :
    IsSmoothAcrossEdge r T₁ T₂ f ↔
      ∀ k ≤ r, ∀ x ∈ segment ℝ u v, iteratedFDeriv ℝ k P₁.1 x = iteratedFDeriv ℝ k P₂.1 x := by
  have hP₁ : ContDiff ℝ r P₁.1 := (SimplexSpline.contDiff_of_mem_polyFun2 P₁.2).of_le le_top
  have hP₂ : ContDiff ℝ r P₂.1 := (SimplexSpline.contDiff_of_mem_polyFun2 P₂.2).of_le le_top
  refine ⟨fun hsm k hk x hxseg ↦ ?_, fun hedge ↦ ?_⟩
  · have hopen_eq : openSegment ℝ u v ⊆
        {y : E2 | iteratedFDeriv ℝ k P₁.1 y = iteratedFDeriv ℝ k P₂.1 y} := fun y hyopen ↦
      SimplexSpline.iteratedFDeriv_eq_on_edge_of_contDiffOn hinter isOpen_interior hsm hP₁ hP₂
        (fun z hz ↦ h₁ z (T₁.openSimplex_subset_closedSimplex hz))
        (fun z hz ↦ h₂ z (T₂.openSimplex_subset_closedSimplex hz))
        k hk y ⟨openSegment_subset_segment ℝ u v hyopen,
          openSegment_subset_interior_union_of_shared_edge he₁ he₂ hinter hyopen⟩
    have hcl_sub : segment ℝ u v ⊆ closure (openSegment ℝ u v) :=
      segment_subset_closure_openSegment
    have hcl_eq : IsClosed {y : E2 | iteratedFDeriv ℝ k P₁.1 y = iteratedFDeriv ℝ k P₂.1 y} :=
      isClosed_eq (hP₁.continuous_iteratedFDeriv (by exact_mod_cast hk))
        (hP₂.continuous_iteratedFDeriv (by exact_mod_cast hk))
    exact (closure_minimal hopen_eq hcl_eq) (hcl_sub hxseg)
  · exact SimplexSpline.contDiffOn_of_iteratedFDeriv_eq_on_edge hinter hP₁ hP₂ h₁ h₂ hedge

theorem isSmoothAcrossEdge_iff_contDiffOn_union
    {r : ℕ} {T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {u v : EuclideanSpace ℝ (Fin 2)}
    (he₁ : s(u, v) ∈ SimplexSpline.triEdgeSet T₁)
    (he₂ : s(u, v) ∈ SimplexSpline.triEdgeSet T₂)
    (hinter : T₁.closedSimplex ∩ T₂.closedSimplex = segment ℝ u v)
    {P₁ P₂ : SimplexSpline.polyFun2 3} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h₁ : ∀ x ∈ T₁.closedSimplex, f x = P₁.1 x)
    (h₂ : ∀ x ∈ T₂.closedSimplex, f x = P₂.1 x) :
    IsSmoothAcrossEdge r T₁ T₂ f ↔ ContDiffOn ℝ r f (T₁.closedSimplex ∪ T₂.closedSimplex) := by
  have hP₁ : ContDiff ℝ r P₁.1 := (SimplexSpline.contDiff_of_mem_polyFun2 P₁.2).of_le le_top
  have hP₂ : ContDiff ℝ r P₂.1 := (SimplexSpline.contDiff_of_mem_polyFun2 P₂.2).of_le le_top
  refine ⟨fun hsm ↦ ?_, fun hcd ↦ hcd.mono interior_subset⟩
  have hedge := (isSmoothAcrossEdge_iff_iteratedFDeriv_eq_on_segment
    he₁ he₂ hinter h₁ h₂).mp hsm
  let G : Fin 2 → Affine.Triangle ℝ E2 := ![T₁, T₂]
  let Q : Fin 2 → E2 → ℝ := ![P₁.1, P₂.1]
  have hunion : T₁.closedSimplex ∪ T₂.closedSimplex = ⋃ k : Fin 2, (G k).closedSimplex := by
    ext x; simp [G, Fin.exists_fin_two]
  rw [hunion]
  refine (contDiffOn_iUnion_closedSimplex_iff G r
    (P := Q)
    (fun k ↦ by fin_cases k; exacts [hP₁, hP₂])
    (fun k x hx ↦ by fin_cases k; exacts [h₁ x hx, h₂ x hx])).mpr
    fun k₁ k₂ n hn x hx ↦ ?_
  fin_cases k₁ <;> fin_cases k₂
  · rfl
  · exact hedge n hn x (hinter ▸ hx)
  · exact (hedge n hn x (hinter ▸ (Set.inter_comm _ _ ▸ hx))).symm
  · rfl

private lemma blossom_zero_on_line_of_eq_zero_on_segment (P : SimplexSpline.polyFun2 3)
    {u v : E2} (hseg : ∀ x ∈ segment ℝ u v, P.1 x = 0) :
    ∀ a₁ ∈ affineSpan ℝ ({u, v} : Set E2), ∀ a₂ ∈ affineSpan ℝ ({u, v} : Set E2),
      ∀ a₃ ∈ affineSpan ℝ ({u, v} : Set E2), cubicBlossom P a₁ a₂ a₃ = 0 := by
  have hpt : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → P.1 ((1 - t) • u + t • v) = 0 := fun t ht ↦
    hseg _ (segment_eq_image ℝ u v ▸ ⟨t, ht, rfl⟩)
  have hc0 : P.1 u = 0 := by simpa using hpt 0 ⟨le_rfl, zero_le_one⟩
  have hc1 : P.1 v = 0 := by simpa using hpt 1 ⟨zero_le_one, le_rfl⟩
  have hexp : ∀ t : ℝ, P.1 ((1 - t) • u + t • v) =
      (1 - t) ^ 3 * P.1 u + 3 * (1 - t) ^ 2 * t * cubicBlossom P u u v +
        3 * (1 - t) * t ^ 2 * cubicBlossom P u v v + t ^ 3 * P.1 v := fun t ↦ by
    have h := blossom_line_cubic P u v t
    have hline : u + t • (v - u) = (1 - t) • u + t • v := by
      rw [smul_sub, sub_smul, one_smul]; abel
    rw [← hline, h]; ring
  have e13 := hpt (1 / 3) ⟨by norm_num, by norm_num⟩
  have e23 := hpt (2 / 3) ⟨by norm_num, by norm_num⟩
  rw [hexp, hc0, hc1] at e13 e23
  have h001 : cubicBlossom P u u v = 0 := by linarith
  have h011 : cubicBlossom P u v v = 0 := by linarith
  have h000 : cubicBlossom P u u u = 0 := by rw [cubicBlossom_diag, hc0]
  have h111 : cubicBlossom P v v v = 0 := by rw [cubicBlossom_diag, hc1]
  intro a₁ ha₁ a₂ ha₂ a₃ ha₃
  obtain ⟨t₁, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp ha₁
  obtain ⟨t₂, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp ha₂
  obtain ⟨t₃, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp ha₃
  simp only [AffineMap.lineMap_apply_module]
  rw [cubicBlossom_affine_fst, cubicBlossom_affine_snd, cubicBlossom_affine_snd,
    cubicBlossom_affine_thd, cubicBlossom_affine_thd, cubicBlossom_affine_thd,
    cubicBlossom_affine_thd]
  rw [h000, h001, h011, h111,
    show cubicBlossom P u v u = 0 from by rw [cubicBlossom_comm23]; exact h001,
    show cubicBlossom P v u u = 0 from by rw [cubicBlossom_comm13]; exact h001,
    show cubicBlossom P v u v = 0 from by rw [cubicBlossom_comm12]; exact h011,
    show cubicBlossom P v v u = 0 from by rw [cubicBlossom_comm13]; exact h011]
  ring

/-- **Ramshaw's characterization (`r ≤ 2`)**: for `r ≤ 2`, `IsSmoothAcrossEdge r T₁ T₂ S` holds iff
$\mathcal{B}[P_1](a_1, a_2, a_3) = \mathcal{B}[P_2](a_1, a_2, a_3)$ whenever at least $3 - r$ of
$a_1, a_2, a_3$ lie on the affine line spanned by `{u, v}`. -/
theorem isSmoothAcrossEdge_iff_cubicBlossom
    {r : ℕ} (hr : r ≤ 2) {T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {u v : EuclideanSpace ℝ (Fin 2)}
    (he₁ : s(u, v) ∈ SimplexSpline.triEdgeSet T₁)
    (he₂ : s(u, v) ∈ SimplexSpline.triEdgeSet T₂)
    (hinter : T₁.closedSimplex ∩ T₂.closedSimplex = segment ℝ u v)
    {P₁ P₂ : SimplexSpline.polyFun2 3} {S : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h₁ : ∀ x ∈ T₁.closedSimplex, S x = P₁.1 x)
    (h₂ : ∀ x ∈ T₂.closedSimplex, S x = P₂.1 x) :
    IsSmoothAcrossEdge r T₁ T₂ S ↔
      ∀ a₁ a₂ a₃ : EuclideanSpace ℝ (Fin 2),
        3 - r ≤
          (@ite ℕ (a₁ ∈ affineSpan ℝ ({u, v} : Set (EuclideanSpace ℝ (Fin 2))))
            (Classical.propDecidable _) 1 0 +
          @ite ℕ (a₂ ∈ affineSpan ℝ ({u, v} : Set (EuclideanSpace ℝ (Fin 2))))
            (Classical.propDecidable _) 1 0 +
          @ite ℕ (a₃ ∈ affineSpan ℝ ({u, v} : Set (EuclideanSpace ℝ (Fin 2))))
            (Classical.propDecidable _) 1 0) →
        cubicBlossom P₁ a₁ a₂ a₃ = cubicBlossom P₂ a₁ a₂ a₃ := by
  classical
  let P : SimplexSpline.polyFun2 3 := P₁ - P₂
  let L : AffineSubspace ℝ E2 := affineSpan ℝ ({u, v} : Set E2)
  have hP_diff : ∀ a b c,
      cubicBlossom P a b c = 0 ↔ cubicBlossom P₁ a b c = cubicBlossom P₂ a b c :=
    fun a b c ↦ by simp [P, map_sub, sub_eq_zero]
  have hSeg_sub : segment ℝ u v ⊆ L := fun x hx ↦ by
    obtain ⟨t, ht⟩ := (segment_eq_image ℝ u v ▸ hx)
    rw [← ht.2]
    exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
      ⟨t, by simp [AffineMap.lineMap_apply_module]⟩
  have hP_zero_seg : ∀ x ∈ segment ℝ u v, P.1 x = 0 := fun x hx ↦ by
    have hmem : x ∈ T₁.closedSimplex ∩ T₂.closedSimplex := hinter.symm ▸ hx
    have hP12 : P₁.1 x = P₂.1 x := (h₁ x hmem.1).symm.trans (h₂ x hmem.2)
    change P₁.1 x - P₂.1 x = 0
    linarith
  have hP_fderiv_zero : ∀ k x,
      iteratedFDeriv ℝ k P₁.1 x = iteratedFDeriv ℝ k P₂.1 x ↔ iteratedFDeriv ℝ k P.1 x = 0 :=
    fun k x ↦ by
      have hsub : P.1 = P₁.1 - P₂.1 := rfl
      have hc1 : ContDiff ℝ k P₁.1 := (SimplexSpline.contDiff_of_mem_polyFun2 P₁.2).of_le le_top
      have hc2 : ContDiff ℝ k P₂.1 := (SimplexSpline.contDiff_of_mem_polyFun2 P₂.2).of_le le_top
      rw [hsub, iteratedFDeriv_sub hc1 hc2, Pi.sub_apply, sub_eq_zero]
  rw [isSmoothAcrossEdge_iff_iteratedFDeriv_eq_on_segment he₁ he₂ hinter h₁ h₂]
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
  · refine ⟨fun _ a₁ a₂ a₃ hcnt ↦ ?_, fun _ k hk x hx ↦ ?_⟩
    · have hcnt' : 3 ≤ (@ite ℕ (a₁ ∈ L) (Classical.propDecidable _) 1 0) +
          (@ite ℕ (a₂ ∈ L) (Classical.propDecidable _) 1 0) +
          (@ite ℕ (a₃ ∈ L) (Classical.propDecidable _) 1 0) := hcnt
      have ha : a₁ ∈ L ∧ a₂ ∈ L ∧ a₃ ∈ L := by
        by_cases h1 : a₁ ∈ L <;> by_cases h2 : a₂ ∈ L <;> by_cases h3 : a₃ ∈ L
        · exact ⟨h1, h2, h3⟩
        · exfalso; simp [h1, h2, h3] at hcnt'
        · exfalso; simp [h1, h2, h3] at hcnt'
        · exfalso; simp [h1, h2, h3] at hcnt'
        · exfalso; simp [h1, h2, h3] at hcnt'
        · exfalso; simp [h1, h2, h3] at hcnt'
        · exfalso; simp [h1, h2, h3] at hcnt'
        · exfalso; simp [h1, h2, h3] at hcnt'
      exact (hP_diff a₁ a₂ a₃).mp (blossom_zero_on_line_of_eq_zero_on_segment P hP_zero_seg
        a₁ ha.1 a₂ ha.2.1 a₃ ha.2.2)
    · obtain rfl : k = 0 := Nat.le_zero.mp hk
      exact (hP_fderiv_zero 0 x).mpr (ContinuousMultilinearMap.ext fun m ↦ by
        simp [iteratedFDeriv_zero_apply, hP_zero_seg x hx])
  · refine ⟨fun hderiv a₁ a₂ a₃ hcnt ↦ (hP_diff a₁ a₂ a₃).mp ?_, fun h k hk x hx ↦ ?_⟩
    · have h2 : ∀ b₁ ∈ L, ∀ b₂ ∈ L, ∀ b₃ : E2, cubicBlossom P b₁ b₂ b₃ = 0 :=
        fun b₁ hb₁ b₂ hb₂ b₃ ↦ by
          have hxy : ∀ z ∈ segment ℝ u v, cubicBlossom P z z b₃ = 0 := fun z hz ↦ by
            have hd1 : fderiv ℝ P.1 z = 0 := by
              have h1 := (hP_fderiv_zero 1 z).mp (hderiv 1 (by omega) z hz)
              ext w
              simpa [iteratedFDeriv_one_apply] using congrArg (fun M ↦ M ![w]) h1
            rw [cubicBlossom_two_same_eq_fderiv, hP_zero_seg z hz, hd1]; simp
          have huu := hxy u (left_mem_segment ℝ u v)
          have hvv := hxy v (right_mem_segment ℝ u v)
          have hmid_pt : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v ∈ segment ℝ u v :=
            segment_eq_image ℝ u v ▸ ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by norm_num⟩
          have huv := hxy ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) hmid_pt
          have hhalf : (1 - (1 / 2 : ℝ)) • u + (1 / 2 : ℝ) • v =
              (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v := by
            norm_num
          rw [← hhalf] at huv
          rw [cubicBlossom_affine_fst, cubicBlossom_affine_snd, cubicBlossom_affine_snd,
            cubicBlossom_comm12 P v u b₃] at huv
          have h01 : cubicBlossom P u v b₃ = 0 := by linarith
          have h10 : cubicBlossom P v u b₃ = 0 := by rw [cubicBlossom_comm12]; exact h01
          obtain ⟨t₁, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hb₁
          obtain ⟨t₂, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hb₂
          simp only [AffineMap.lineMap_apply_module]
          rw [cubicBlossom_affine_fst, cubicBlossom_affine_snd, cubicBlossom_affine_snd,
            huu, h01, h10, hvv]
          ring
      have hcnt' : 2 ≤ (@ite ℕ (a₁ ∈ L) (Classical.propDecidable _) 1 0) +
          (@ite ℕ (a₂ ∈ L) (Classical.propDecidable _) 1 0) +
          (@ite ℕ (a₃ ∈ L) (Classical.propDecidable _) 1 0) := hcnt
      by_cases h1 : a₁ ∈ L <;> by_cases h2' : a₂ ∈ L <;> by_cases h3 : a₃ ∈ L
      · exact h2 a₁ h1 a₂ h2' a₃
      · exact h2 a₁ h1 a₂ h2' a₃
      · rw [cubicBlossom_comm23]; exact h2 a₁ h1 a₃ h3 a₂
      · exfalso; simp [h1, h2', h3] at hcnt'
      · rw [cubicBlossom_comm13]; exact h2 a₃ h3 a₂ h2' a₁
      · exfalso; simp [h1, h2', h3] at hcnt'
      · exfalso; simp [h1, h2', h3] at hcnt'
      · exfalso; simp [h1, h2', h3] at hcnt'
    · rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · exact (hP_fderiv_zero 0 x).mpr (ContinuousMultilinearMap.ext fun m ↦ by
          simp [iteratedFDeriv_zero_apply, hP_zero_seg x hx])
      · refine (hP_fderiv_zero 1 x).mpr (ContinuousMultilinearMap.ext fun m ↦ ?_)
        rw [iteratedFDeriv_one_apply]
        have hxL : x ∈ L := hSeg_sub hx
        have hbl : cubicBlossom P x x (x + m 0) = 0 := (hP_diff _ _ _).mpr <|
          h x x (x + m 0) (by simp only [L, hxL, ↓reduceIte]; omega)
        rw [cubicBlossom_two_same_eq_fderiv, hP_zero_seg x hx, add_sub_cancel_left, zero_add] at hbl
        exact (mul_eq_zero.mp hbl).resolve_left (by norm_num)
  · refine ⟨fun hderiv a₁ a₂ a₃ hcnt ↦ (hP_diff a₁ a₂ a₃).mp ?_, fun h k hk x hx ↦ ?_⟩
    · have h1 : ∀ b₁ ∈ L, ∀ b₂ b₃ : E2, cubicBlossom P b₁ b₂ b₃ = 0 := fun b₁ hb₁ b₂ b₃ ↦ by
        have hpt : ∀ z ∈ segment ℝ u v, cubicBlossom P z b₂ b₃ = 0 := fun z hz ↦ by
          have hd1 : fderiv ℝ P.1 z = 0 := by
            have h1' := (hP_fderiv_zero 1 z).mp (hderiv 1 (by omega) z hz)
            ext w
            simpa [iteratedFDeriv_one_apply] using congrArg (fun M ↦ M ![w]) h1'
          have hd2 : iteratedFDeriv ℝ 2 P.1 z = 0 :=
            (hP_fderiv_zero 2 z).mp (hderiv 2 (by omega) z hz)
          rw [cubicBlossom_one_same_eq_iteratedFDeriv_two P (hP_zero_seg z hz) hd1, hd2]
          simp
        obtain ⟨t₁, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hb₁
        simp only [AffineMap.lineMap_apply_module]
        rw [cubicBlossom_affine_fst, hpt u (left_mem_segment ℝ u v),
          hpt v (right_mem_segment ℝ u v)]
        ring
      have hcnt' : 1 ≤ (@ite ℕ (a₁ ∈ L) (Classical.propDecidable _) 1 0) +
          (@ite ℕ (a₂ ∈ L) (Classical.propDecidable _) 1 0) +
          (@ite ℕ (a₃ ∈ L) (Classical.propDecidable _) 1 0) := hcnt
      by_cases h1' : a₁ ∈ L <;> by_cases h2 : a₂ ∈ L <;> by_cases h3 : a₃ ∈ L
      · exact h1 a₁ h1' a₂ a₃
      · exact h1 a₁ h1' a₂ a₃
      · exact h1 a₁ h1' a₂ a₃
      · exact h1 a₁ h1' a₂ a₃
      · rw [cubicBlossom_comm12]; exact h1 a₂ h2 a₁ a₃
      · rw [cubicBlossom_comm12]; exact h1 a₂ h2 a₁ a₃
      · rw [cubicBlossom_comm13]; exact h1 a₃ h3 a₂ a₁
      · exfalso; simp [h1', h2, h3] at hcnt'
    · have hxL : x ∈ L := hSeg_sub hx
      have hd1 : fderiv ℝ P.1 x = 0 := by
        ext w
        have hbl : cubicBlossom P x x (x + w) = 0 := (hP_diff _ _ _).mpr <|
          h x x (x + w) (by simp only [L, hxL, ↓reduceIte]; omega)
        rw [cubicBlossom_two_same_eq_fderiv, hP_zero_seg x hx, add_sub_cancel_left, zero_add] at hbl
        exact (mul_eq_zero.mp hbl).resolve_left (by norm_num)
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
      · exact (hP_fderiv_zero 0 x).mpr (ContinuousMultilinearMap.ext fun m ↦ by
          simp [iteratedFDeriv_zero_apply, hP_zero_seg x hx])
      · refine (hP_fderiv_zero 1 x).mpr (ContinuousMultilinearMap.ext fun m ↦ ?_)
        simp [iteratedFDeriv_one_apply, hd1]
      · refine (hP_fderiv_zero 2 x).mpr (ContinuousMultilinearMap.ext fun m ↦ ?_)
        have hm : m = ![m 0, m 1] := by ext i; fin_cases i <;> rfl
        rw [hm]
        have hbl : cubicBlossom P x (x + m 0) (x + m 1) = 0 := (hP_diff _ _ _).mpr <|
          h x (x + m 0) (x + m 1) (by simp only [L, hxL, ↓reduceIte]; omega)
        rw [cubicBlossom_one_same_eq_iteratedFDeriv_two P (hP_zero_seg x hx) hd1,
          add_sub_cancel_left, add_sub_cancel_left] at hbl
        change iteratedFDeriv ℝ 2 P.1 x ![m 0, m 1] = 0
        linarith

/-- Symmetric `r = 1` specialization of Ramshaw's edge-smoothness characterization. -/
theorem isSmoothAcrossEdge_one_iff_cubicBlossom_line
    {T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {u v : EuclideanSpace ℝ (Fin 2)}
    (he₁ : s(u, v) ∈ SimplexSpline.triEdgeSet T₁)
    (he₂ : s(u, v) ∈ SimplexSpline.triEdgeSet T₂)
    (hinter : T₁.closedSimplex ∩ T₂.closedSimplex = segment ℝ u v)
    {P₁ P₂ : SimplexSpline.polyFun2 3} {S : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h₁ : ∀ x ∈ T₁.closedSimplex, S x = P₁.1 x)
    (h₂ : ∀ x ∈ T₂.closedSimplex, S x = P₂.1 x) :
    IsSmoothAcrossEdge 1 T₁ T₂ S ↔
      ∀ a₁ ∈ affineSpan ℝ ({u, v} : Set (EuclideanSpace ℝ (Fin 2))),
        ∀ a₂ ∈ affineSpan ℝ ({u, v} : Set (EuclideanSpace ℝ (Fin 2))),
          ∀ a₃ : EuclideanSpace ℝ (Fin 2),
            cubicBlossom P₁ a₁ a₂ a₃ = cubicBlossom P₂ a₁ a₂ a₃ := by
  classical
  rw [isSmoothAcrossEdge_iff_cubicBlossom (by decide) he₁ he₂ hinter h₁ h₂]
  refine ⟨fun h a₁ ha₁ a₂ ha₂ a₃ ↦ h a₁ a₂ a₃ (by simp [ha₁, ha₂]),
    fun h a₁ a₂ a₃ hcnt ↦ ?_⟩
  by_cases h1 : a₁ ∈ affineSpan ℝ ({u, v} : Set E2) <;>
    by_cases h2 : a₂ ∈ affineSpan ℝ ({u, v} : Set E2) <;>
    by_cases h3 : a₃ ∈ affineSpan ℝ ({u, v} : Set E2)
  · exact h a₁ h1 a₂ h2 a₃
  · exact h a₁ h1 a₂ h2 a₃
  · rw [cubicBlossom_comm23 P₁, cubicBlossom_comm23 P₂]; exact h a₁ h1 a₃ h3 a₂
  · exfalso; simp [h1, h2, h3] at hcnt
  · rw [cubicBlossom_comm13 P₁, cubicBlossom_comm13 P₂]; exact h a₃ h3 a₂ h2 a₁
  · exfalso; simp [h1, h2, h3] at hcnt
  · exfalso; simp [h1, h2, h3] at hcnt
  · exfalso; simp [h1, h2, h3] at hcnt

/-- Symmetric `r = 2` specialization of Ramshaw's edge-smoothness characterization. -/
theorem isSmoothAcrossEdge_two_iff_cubicBlossom_line
    {T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {u v : EuclideanSpace ℝ (Fin 2)}
    (he₁ : s(u, v) ∈ SimplexSpline.triEdgeSet T₁)
    (he₂ : s(u, v) ∈ SimplexSpline.triEdgeSet T₂)
    (hinter : T₁.closedSimplex ∩ T₂.closedSimplex = segment ℝ u v)
    {P₁ P₂ : SimplexSpline.polyFun2 3} {S : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h₁ : ∀ x ∈ T₁.closedSimplex, S x = P₁.1 x)
    (h₂ : ∀ x ∈ T₂.closedSimplex, S x = P₂.1 x) :
    IsSmoothAcrossEdge 2 T₁ T₂ S ↔
      ∀ a₁ ∈ affineSpan ℝ ({u, v} : Set (EuclideanSpace ℝ (Fin 2))),
        ∀ a₂ a₃ : EuclideanSpace ℝ (Fin 2),
          cubicBlossom P₁ a₁ a₂ a₃ = cubicBlossom P₂ a₁ a₂ a₃ := by
  classical
  rw [isSmoothAcrossEdge_iff_cubicBlossom (by decide) he₁ he₂ hinter h₁ h₂]
  refine ⟨fun h a₁ ha₁ a₂ a₃ ↦ h a₁ a₂ a₃ (by simp [ha₁]; omega),
    fun h a₁ a₂ a₃ hcnt ↦ ?_⟩
  by_cases h1 : a₁ ∈ affineSpan ℝ ({u, v} : Set E2)
  · exact h a₁ h1 a₂ a₃
  · by_cases h2 : a₂ ∈ affineSpan ℝ ({u, v} : Set E2)
    · rw [cubicBlossom_comm12 P₁, cubicBlossom_comm12 P₂]; exact h a₂ h2 a₁ a₃
    · by_cases h3 : a₃ ∈ affineSpan ℝ ({u, v} : Set E2)
      · rw [cubicBlossom_comm13 P₁, cubicBlossom_comm13 P₂]; exact h a₃ h3 a₂ a₁
      · exfalso; simp [h1, h2, h3] at hcnt

private noncomputable def triangleOfLineAndOffPoint {u v p₁ p₂ q : E2}
    (hp₁ : p₁ ∈ affineSpan ℝ ({u, v} : Set E2))
    (hp₂ : p₂ ∈ affineSpan ℝ ({u, v} : Set E2)) (hpne : p₁ ≠ p₂)
    (hq : q ∉ affineSpan ℝ ({u, v} : Set E2)) : Affine.Triangle ℝ E2 :=
  ⟨![p₁, p₂, q], (affineIndependent_iff_linearIndependent_sub_zero ![p₁, p₂, q]).mpr <|
    Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
      have hspan : affineSpan ℝ ({p₁, p₂} : Set E2) = affineSpan ℝ ({u, v} : Set E2) :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne hp₁ hp₂ hpne
      have hc' : c 0 • (p₂ - p₁) + c 1 • (q - p₁) = 0 := by
        simpa [Fin.sum_univ_two] using hc
      by_cases hc1 : c 1 = 0
      · have h0 : c 0 • (p₂ - p₁) = 0 := by simpa [hc1] using hc'
        have hc0 : c 0 = 0 := (smul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hpne.symm)
        fin_cases i <;> assumption
      · exfalso
        apply hq
        rw [← hspan, mem_affineSpan_pair_iff_exists_lineMap_eq]
        refine ⟨-c 0 / c 1, ?_⟩
        have hq_eq : q = p₁ + (-c 0 / c 1) • (p₂ - p₁) := by
          have h1 : q - p₁ = (-c 0 / c 1) • (p₂ - p₁) := by
            apply smul_right_injective E2 hc1
            dsimp only
            rw [smul_smul, mul_div_cancel₀ _ hc1, neg_smul]
            exact eq_neg_of_add_eq_zero_right hc'
          exact eq_add_of_sub_eq' h1
        rw [AffineMap.lineMap_apply_module, hq_eq]
        ext j; simp; ring⟩

/-- **Shared-edge $C^1$ smoothness criterion**: for two nonoverlapping triangles sharing edge
`segment ℝ u v`, a $C^0$ piecewise cubic `S` (`S = P₁` on `T₁`, `S = P₂` on `T₂`) is $C^1$
across the edge iff $\mathcal{B}[P_1]$ and $\mathcal{B}[P_2]$ match at `(p₁, p₁, q)`,
`(p₁, p₂, q)`, and `(p₂, p₂, q)` for distinct points `p₁, p₂` on the edge line and any point `q`
off that line. -/
theorem smoothness_edge_c1
    {T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {u v : EuclideanSpace ℝ (Fin 2)}
    (he₁ : s(u, v) ∈ SimplexSpline.triEdgeSet T₁)
    (he₂ : s(u, v) ∈ SimplexSpline.triEdgeSet T₂)
    (hinter : T₁.closedSimplex ∩ T₂.closedSimplex = segment ℝ u v)
    {P₁ P₂ : SimplexSpline.polyFun2 3} {S : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hS₁ : ∀ p ∈ T₁.closedSimplex, S p = P₁.1 p)
    (hS₂ : ∀ p ∈ T₂.closedSimplex, S p = P₂.1 p)
    {p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : p₁ ∈ affineSpan ℝ ({u, v} : Set (EuclideanSpace ℝ (Fin 2))))
    (hp₂ : p₂ ∈ affineSpan ℝ ({u, v} : Set (EuclideanSpace ℝ (Fin 2))))
    (hpne : p₁ ≠ p₂)
    {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∉ affineSpan ℝ ({u, v} : Set (EuclideanSpace ℝ (Fin 2)))) :
    IsSmoothAcrossEdge 1 T₁ T₂ S ↔
      cubicBlossom P₁ p₁ p₁ q = cubicBlossom P₂ p₁ p₁ q ∧
      cubicBlossom P₁ p₁ p₂ q = cubicBlossom P₂ p₁ p₂ q ∧
      cubicBlossom P₁ p₂ p₂ q = cubicBlossom P₂ p₂ p₂ q := by
  rw [isSmoothAcrossEdge_one_iff_cubicBlossom_line he₁ he₂ hinter hS₁ hS₂]
  refine ⟨fun h ↦ ⟨h p₁ hp₁ p₁ hp₁ q, h p₁ hp₁ p₂ hp₂ q, h p₂ hp₂ p₂ hp₂ q⟩,
    fun ⟨e11, e12, e22⟩ a₁ ha₁ a₂ ha₂ a₃ ↦ ?_⟩
  let P : SimplexSpline.polyFun2 3 := P₁ - P₂
  have hP0 : ∀ x ∈ segment ℝ u v, P.1 x = 0 := fun x hx ↦ by
    have hmem : x ∈ T₁.closedSimplex ∩ T₂.closedSimplex := hinter.symm ▸ hx
    have : P₁.1 x = P₂.1 x := (hS₁ x hmem.1).symm.trans (hS₂ x hmem.2)
    change P₁.1 x - P₂.1 x = 0; linarith
  have hline0 := blossom_zero_on_line_of_eq_zero_on_segment P hP0
  have hp_tri : ∀ b₁ ∈ ({p₁, p₂} : Set E2), ∀ b₂ ∈ ({p₁, p₂} : Set E2),
      ∀ b₃ ∈ ({p₁, p₂} : Set E2), cubicBlossom P₁ b₁ b₂ b₃ = cubicBlossom P₂ b₁ b₂ b₃ := by
    intro b₁ hb₁ b₂ hb₂ b₃ hb₃
    have h1 : b₁ ∈ affineSpan ℝ ({u, v} : Set E2) := by rcases hb₁ with rfl | rfl <;> assumption
    have h2 : b₂ ∈ affineSpan ℝ ({u, v} : Set E2) := by rcases hb₂ with rfl | rfl <;> assumption
    have h3 : b₃ ∈ affineSpan ℝ ({u, v} : Set E2) := by rcases hb₃ with rfl | rfl <;> assumption
    simpa [P, map_sub, sub_eq_zero] using hline0 b₁ h1 b₂ h2 b₃ h3
  have hspan : affineSpan ℝ ({p₁, p₂} : Set E2) = affineSpan ℝ ({u, v} : Set E2) :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hp₁ hp₂ hpne
  obtain ⟨t₁, ht₁⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hspan ▸ ha₁)
  obtain ⟨t₂, ht₂⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hspan ▸ ha₂)
  let Tq := triangleOfLineAndOffPoint hp₁ hp₂ hpne hq
  let w : Fin 3 → ℝ := fun i ↦ baryCoord Tq i a₃
  have hw1 : ∑ i : Fin 3, w i = 1 := sum_baryCoord Tq a₃
  have hwa₃ : ∑ i : Fin 3, w i • Tq.points i = a₃ := sum_baryCoord_smul Tq a₃
  have hbase : ∀ (R : SimplexSpline.polyFun2 3),
      cubicBlossom R a₁ a₂ a₃ =
        (1 - t₁) * ((1 - t₂) * (w 0 * cubicBlossom R p₁ p₁ p₁ + w 1 * cubicBlossom R p₁ p₁ p₂ +
            w 2 * cubicBlossom R p₁ p₁ q) +
          t₂ * (w 0 * cubicBlossom R p₁ p₂ p₁ + w 1 * cubicBlossom R p₁ p₂ p₂ +
            w 2 * cubicBlossom R p₁ p₂ q)) +
        t₁ * ((1 - t₂) * (w 0 * cubicBlossom R p₂ p₁ p₁ + w 1 * cubicBlossom R p₂ p₁ p₂ +
            w 2 * cubicBlossom R p₂ p₁ q) +
          t₂ * (w 0 * cubicBlossom R p₂ p₂ p₁ + w 1 * cubicBlossom R p₂ p₂ p₂ +
            w 2 * cubicBlossom R p₂ p₂ q)) := fun R ↦ by
    rw [← ht₁, ← ht₂, ← hwa₃]
    simp only [AffineMap.lineMap_apply_module]
    rw [cubicBlossom_affine_fst, cubicBlossom_affine_snd, cubicBlossom_affine_snd,
      cubicBlossom_sum_smul_thd Finset.univ w Tq.points hw1,
      cubicBlossom_sum_smul_thd Finset.univ w Tq.points hw1,
      cubicBlossom_sum_smul_thd Finset.univ w Tq.points hw1,
      cubicBlossom_sum_smul_thd Finset.univ w Tq.points hw1]
    simp only [Fin.sum_univ_three]
    rfl
  rw [hbase P₁, hbase P₂]
  have e21 : cubicBlossom P₁ p₂ p₁ q = cubicBlossom P₂ p₂ p₁ q := by
    rw [cubicBlossom_comm12 P₁, cubicBlossom_comm12 P₂, e12]
  rw [hp_tri p₁ (by simp) p₁ (by simp) p₁ (by simp),
    hp_tri p₁ (by simp) p₁ (by simp) p₂ (by simp),
    hp_tri p₁ (by simp) p₂ (by simp) p₁ (by simp),
    hp_tri p₁ (by simp) p₂ (by simp) p₂ (by simp),
    hp_tri p₂ (by simp) p₁ (by simp) p₁ (by simp),
    hp_tri p₂ (by simp) p₁ (by simp) p₂ (by simp),
    hp_tri p₂ (by simp) p₂ (by simp) p₁ (by simp),
    hp_tri p₂ (by simp) p₂ (by simp) p₂ (by simp),
    e11, e12, e21, e22]

/-- **Shared-edge $C^2$ smoothness criterion**: assuming $C^1$ smoothness across the shared edge
`segment ℝ u v`, $C^2$ smoothness across the edge holds iff $\mathcal{B}[P_1]$ and
$\mathcal{B}[P_2]$ match at `(p₁, q₁, q₂)` and `(p₂, q₁, q₂)` for distinct points `p₁, p₂` on
the edge line and any (possibly equal) points `q₁, q₂` off that line. -/
theorem smoothness_edge_c2
    {T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {u v : EuclideanSpace ℝ (Fin 2)}
    (he₁ : s(u, v) ∈ SimplexSpline.triEdgeSet T₁)
    (he₂ : s(u, v) ∈ SimplexSpline.triEdgeSet T₂)
    (hinter : T₁.closedSimplex ∩ T₂.closedSimplex = segment ℝ u v)
    {P₁ P₂ : SimplexSpline.polyFun2 3} {S : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hS₁ : ∀ p ∈ T₁.closedSimplex, S p = P₁.1 p)
    (hS₂ : ∀ p ∈ T₂.closedSimplex, S p = P₂.1 p)
    (hC1 : IsSmoothAcrossEdge 1 T₁ T₂ S)
    {p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : p₁ ∈ affineSpan ℝ ({u, v} : Set (EuclideanSpace ℝ (Fin 2))))
    (hp₂ : p₂ ∈ affineSpan ℝ ({u, v} : Set (EuclideanSpace ℝ (Fin 2))))
    (hpne : p₁ ≠ p₂)
    {q₁ q₂ : EuclideanSpace ℝ (Fin 2)}
    (hq₁ : q₁ ∉ affineSpan ℝ ({u, v} : Set (EuclideanSpace ℝ (Fin 2))))
    (hq₂ : q₂ ∉ affineSpan ℝ ({u, v} : Set (EuclideanSpace ℝ (Fin 2)))) :
    IsSmoothAcrossEdge 2 T₁ T₂ S ↔
      cubicBlossom P₁ p₁ q₁ q₂ = cubicBlossom P₂ p₁ q₁ q₂ ∧
      cubicBlossom P₁ p₂ q₁ q₂ = cubicBlossom P₂ p₂ q₁ q₂ := by
  have hc1_bloss := (isSmoothAcrossEdge_one_iff_cubicBlossom_line he₁ he₂ hinter hS₁ hS₂).mp hC1
  rw [isSmoothAcrossEdge_two_iff_cubicBlossom_line he₁ he₂ hinter hS₁ hS₂]
  refine ⟨fun h ↦ ⟨h p₁ hp₁ q₁ q₂, h p₂ hp₂ q₁ q₂⟩, fun ⟨eq1, eq2⟩ a₁ ha₁ a₂ a₃ ↦ ?_⟩
  have hspan : affineSpan ℝ ({p₁, p₂} : Set E2) = affineSpan ℝ ({u, v} : Set E2) :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hp₁ hp₂ hpne
  obtain ⟨t₁, ht₁⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hspan ▸ ha₁)
  let Tq₁ := triangleOfLineAndOffPoint hp₁ hp₂ hpne hq₁
  let Tq₂ := triangleOfLineAndOffPoint hp₁ hp₂ hpne hq₂
  let w₁ : Fin 3 → ℝ := fun i ↦ baryCoord Tq₁ i a₂
  let w₂ : Fin 3 → ℝ := fun j ↦ baryCoord Tq₂ j a₃
  have hbase : ∀ (R : SimplexSpline.polyFun2 3),
      cubicBlossom R a₁ a₂ a₃ =
        (1 - t₁) * (∑ i : Fin 3, w₁ i * ∑ j : Fin 3, w₂ j *
            cubicBlossom R p₁ (Tq₁.points i) (Tq₂.points j)) +
          t₁ * (∑ i : Fin 3, w₁ i * ∑ j : Fin 3, w₂ j *
            cubicBlossom R p₂ (Tq₁.points i) (Tq₂.points j)) := fun R ↦ by
    rw [← ht₁, ← sum_baryCoord_smul Tq₁ a₂, ← sum_baryCoord_smul Tq₂ a₃]
    simp only [AffineMap.lineMap_apply_module]
    rw [cubicBlossom_affine_fst,
      cubicBlossom_sum_smul_snd Finset.univ w₁ Tq₁.points (sum_baryCoord Tq₁ a₂),
      cubicBlossom_sum_smul_snd Finset.univ w₁ Tq₁.points (sum_baryCoord Tq₁ a₂)]
    congr 1
    · congr 1; refine Finset.sum_congr rfl fun i _ ↦ congrArg (w₁ i * ·) ?_
      exact cubicBlossom_sum_smul_thd Finset.univ w₂ Tq₂.points (sum_baryCoord Tq₂ a₃) R p₁ _
    · congr 1; refine Finset.sum_congr rfl fun i _ ↦ congrArg (w₁ i * ·) ?_
      exact cubicBlossom_sum_smul_thd Finset.univ w₂ Tq₂.points (sum_baryCoord Tq₂ a₃) R p₂ _
  have hline_pt : ∀ (T : Affine.Triangle ℝ E2), T = Tq₁ ∨ T = Tq₂ →
      ∀ (i : Fin 3), i ≠ 2 → T.points i ∈ affineSpan ℝ ({u, v} : Set E2) := by
    intro T hT i hi2
    rcases hT with rfl | rfl <;> fin_cases i
    · exact hp₁
    · exact hp₂
    · exact absurd rfl hi2
    · exact hp₁
    · exact hp₂
    · exact absurd rfl hi2
  have hmatch : ∀ (p : E2), p ∈ affineSpan ℝ ({u, v} : Set E2) →
      (p = p₁ ∨ p = p₂) →
      ∀ i j : Fin 3,
        cubicBlossom P₁ p (Tq₁.points i) (Tq₂.points j) =
          cubicBlossom P₂ p (Tq₁.points i) (Tq₂.points j) := by
    intro p hp hpp i j
    by_cases hi : i = 2
    · subst hi
      by_cases hj : j = 2
      · subst hj
        have hq₁_eq : Tq₁.points 2 = q₁ := rfl
        have hq₂_eq : Tq₂.points 2 = q₂ := rfl
        rw [hq₁_eq, hq₂_eq]
        rcases hpp with rfl | rfl <;> assumption
      · rw [cubicBlossom_comm23 P₁, cubicBlossom_comm23 P₂]
        exact hc1_bloss p hp (Tq₂.points j) (hline_pt Tq₂ (Or.inr rfl) j hj) _
    · exact hc1_bloss p hp (Tq₁.points i) (hline_pt Tq₁ (Or.inl rfl) i hi) _
  have hsum1 :
      (∑ i : Fin 3, w₁ i * ∑ j : Fin 3, w₂ j *
          cubicBlossom P₁ p₁ (Tq₁.points i) (Tq₂.points j)) =
        ∑ i : Fin 3, w₁ i * ∑ j : Fin 3, w₂ j *
          cubicBlossom P₂ p₁ (Tq₁.points i) (Tq₂.points j) :=
    Finset.sum_congr rfl fun i _ ↦ congrArg (w₁ i * ·) <|
      Finset.sum_congr rfl fun j _ ↦ congrArg (w₂ j * ·) (hmatch p₁ hp₁ (Or.inl rfl) i j)
  have hsum2 :
      (∑ i : Fin 3, w₁ i * ∑ j : Fin 3, w₂ j *
          cubicBlossom P₁ p₂ (Tq₁.points i) (Tq₂.points j)) =
        ∑ i : Fin 3, w₁ i * ∑ j : Fin 3, w₂ j *
          cubicBlossom P₂ p₂ (Tq₁.points i) (Tq₂.points j) :=
    Finset.sum_congr rfl fun i _ ↦ congrArg (w₁ i * ·) <|
      Finset.sum_congr rfl fun j _ ↦ congrArg (w₂ j * ·) (hmatch p₂ hp₂ (Or.inr rfl) i j)
  rw [hbase P₁, hbase P₂, hsum1, hsum2]

end SharedEdgeSmoothness

/-! ### 2. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private noncomputable def v2 (a b : ℝ) : E2 := WithLp.toLp 2 ![a, b]

private noncomputable def witnessCubicX3 : SimplexSpline.polyFun2 3 :=
  ⟨fun p ↦ p 0 ^ 3, SimplexSpline.mem_polyFun2_iff.mpr
    ⟨MvPolynomial.X 0 ^ 3,
      (MvPolynomial.mem_restrictTotalDegree (Fin 2) 3 _).mpr
        ((MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X])),
      funext fun x ↦ by simp⟩⟩

private noncomputable def witnessCubicC1Gap : SimplexSpline.polyFun2 3 :=
  ⟨fun p ↦ p 0 ^ 3 + (p 1 - p 0) ^ 2, SimplexSpline.mem_polyFun2_iff.mpr
    ⟨MvPolynomial.X 0 ^ 3 + (MvPolynomial.X 1 - MvPolynomial.X 0) ^ 2,
      (MvPolynomial.mem_restrictTotalDegree (Fin 2) 3 _).mpr (by
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · exact (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X])
        · refine (MvPolynomial.totalDegree_pow _ _).trans ?_
          have hsub : (MvPolynomial.X (1 : Fin 2) - MvPolynomial.X 0 : Mv2).totalDegree ≤ 1 :=
            (MvPolynomial.totalDegree_sub _ _).trans (max_le
              (MvPolynomial.totalDegree_X (R := ℝ) 1).le
              (MvPolynomial.totalDegree_X (R := ℝ) 0).le)
          linarith),
      funext fun x ↦ by simp⟩⟩

private noncomputable def witnessCubicC2Jump : SimplexSpline.polyFun2 3 :=
  ⟨fun p ↦ p 0 ^ 3 + (p 1 - p 0) ^ 3, SimplexSpline.mem_polyFun2_iff.mpr
    ⟨MvPolynomial.X 0 ^ 3 + (MvPolynomial.X 1 - MvPolynomial.X 0) ^ 3,
      (MvPolynomial.mem_restrictTotalDegree (Fin 2) 3 _).mpr (by
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · exact (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X])
        · refine (MvPolynomial.totalDegree_pow _ _).trans ?_
          have hsub : (MvPolynomial.X (1 : Fin 2) - MvPolynomial.X 0 : Mv2).totalDegree ≤ 1 :=
            (MvPolynomial.totalDegree_sub _ _).trans (max_le
              (MvPolynomial.totalDegree_X (R := ℝ) 1).le
              (MvPolynomial.totalDegree_X (R := ℝ) 0).le)
          linarith),
      funext fun x ↦ by simp⟩⟩

/-- Concrete non-vacuity and sharpness witness on `SimplexSpline.stdSquareTriangulation`:
the piecewise cubic splicing `x^3` and `x^3 + (y - x)^2` across the diagonal `[(0,0), (1,1)]`
is $C^1$ smooth across the edge (`IsSmoothAcrossEdge 1`) yet fails $C^2$ smoothness
(`¬ IsSmoothAcrossEdge 2`), whereas splicing `x^3` and `x^3 + (y - x)^3` is $C^2$ smooth across
the edge. -/
theorem witness_stdSquare_c1_not_c2_and_c2 :
    let T₀ := SimplexSpline.stdSquareTriangulation 0
    let T₁ := SimplexSpline.stdSquareTriangulation 1
    let S₁ : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun p ↦ @ite ℝ (p ∈ T₀.closedSimplex) (Classical.propDecidable _)
        (p 0 ^ 3) (p 0 ^ 3 + (p 1 - p 0) ^ 2)
    let S₂ : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun p ↦ @ite ℝ (p ∈ T₀.closedSimplex) (Classical.propDecidable _)
        (p 0 ^ 3) (p 0 ^ 3 + (p 1 - p 0) ^ 3)
    IsSmoothAcrossEdge 1 T₀ T₁ S₁ ∧ ¬ IsSmoothAcrossEdge 2 T₀ T₁ S₁ ∧
      IsSmoothAcrossEdge 2 T₀ T₁ S₂ := by
  classical
  intro T₀ T₁ S₁ S₂
  have hconf := SimplexSpline.isConformalTriangulation_stdSquareTriangulation 0 1 (by decide)
  have hT₀ : T₀.points 0 = v2 0 0 ∧ T₀.points 1 = v2 1 0 ∧ T₀.points 2 = v2 1 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> rfl
  have hT₁ : T₁.points 0 = v2 0 0 ∧ T₁.points 1 = v2 1 1 ∧ T₁.points 2 = v2 0 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> rfl
  have he₀ : s(v2 0 0, v2 1 1) ∈ SimplexSpline.triEdgeSet T₀ := by
    rw [SimplexSpline.mem_triEdgeSet_iff]; right; right
    rw [hT₀.2.2, hT₀.1, Sym2.eq_swap]
  have he₁ : s(v2 0 0, v2 1 1) ∈ SimplexSpline.triEdgeSet T₁ := by
    rw [SimplexSpline.mem_triEdgeSet_iff]; left
    rw [hT₁.1, hT₁.2.1]
  have hinter : T₀.closedSimplex ∩ T₁.closedSimplex = segment ℝ (v2 0 0) (v2 1 1) := by
    rcases hconf with hdisj | ⟨v, _, _, hv⟩ | ⟨a, b, ha, hb, hab⟩
    · exfalso
      have h0 : v2 0 0 ∈ T₀.closedSimplex ∩ T₁.closedSimplex :=
        ⟨(SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet _ he₀).2.2.2
            (left_mem_segment ℝ _ _),
          (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet _ he₁).2.2.2
            (left_mem_segment ℝ _ _)⟩
      rw [hdisj] at h0; exact h0
    · exfalso
      have h0 : v2 0 0 ∈ ({v} : Set E2) := hv ▸
        ⟨(SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet _ he₀).2.2.2
            (left_mem_segment ℝ _ _),
          (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet _ he₁).2.2.2
            (left_mem_segment ℝ _ _)⟩
      have h1 : v2 1 1 ∈ ({v} : Set E2) := hv ▸
        ⟨(SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet _ he₀).2.2.2
            (right_mem_segment ℝ _ _),
          (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet _ he₁).2.2.2
            (right_mem_segment ℝ _ _)⟩
      have heq : v2 0 0 = v2 1 1 := (Set.mem_singleton_iff.mp h0).trans
        (Set.mem_singleton_iff.mp h1).symm
      have h01 := congrArg (fun p : E2 ↦ p 0) heq
      norm_num [v2] at h01
    · have heseg : s(a, b) = s(v2 0 0, v2 1 1) := by
        have hcheck : ∀ e : Sym2 E2, e = s(T₀.points 0, T₀.points 1) ∨
            e = s(T₀.points 1, T₀.points 2) → e ∈ SimplexSpline.triEdgeSet T₁ → False := by
          intro e he1 he2
          rw [SimplexSpline.mem_triEdgeSet_iff] at he2
          have hmem : v2 1 0 ∈ e := by
            rcases he1 with rfl | rfl
            · rw [Sym2.mem_iff]; right; exact hT₀.2.1.symm
            · rw [Sym2.mem_iff]; left; exact hT₀.2.1.symm
          have hmem2 : v2 1 0 = T₁.points 0 ∨ v2 1 0 = T₁.points 1 ∨ v2 1 0 = T₁.points 2 := by
            rcases he2 with h | h | h <;> rw [h, Sym2.mem_iff] at hmem <;> tauto
          rw [hT₁.1, hT₁.2.1, hT₁.2.2] at hmem2
          rcases hmem2 with h | h | h
          · exact absurd (congrArg (fun p : E2 ↦ p 0) h) (by norm_num [v2])
          · exact absurd (congrArg (fun p : E2 ↦ p 1) h) (by norm_num [v2])
          · exact absurd (congrArg (fun p : E2 ↦ p 0) h) (by norm_num [v2])
        rw [SimplexSpline.mem_triEdgeSet_iff] at ha
        rcases ha with ha01 | ha12 | ha20
        · exfalso; exact hcheck s(a, b) (Or.inl ha01) hb
        · exfalso; exact hcheck s(a, b) (Or.inr ha12) hb
        · rw [ha20, hT₀.2.2, hT₀.1, Sym2.eq_swap]
      rw [Sym2.eq_iff] at heseg
      rcases heseg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab
      · exact hab.trans (segment_symm ℝ _ _)
  have hS1_T0 : ∀ p ∈ T₀.closedSimplex, S₁ p = witnessCubicX3.1 p := fun p hp ↦ by
    dsimp only [S₁]; rw [ite_eq_left hp]; rfl
  have hS1_T1 : ∀ p ∈ T₁.closedSimplex, S₁ p = witnessCubicC1Gap.1 p := fun p hp ↦ by
    dsimp only [S₁]
    by_cases h0 : p ∈ T₀.closedSimplex
    · rw [ite_eq_left h0]
      have hpseg : p ∈ segment ℝ (v2 0 0) (v2 1 1) := hinter ▸ ⟨h0, hp⟩
      obtain ⟨t, -, rfl⟩ := (segment_eq_image ℝ (v2 0 0) (v2 1 1) ▸ hpseg)
      simp [witnessCubicC1Gap, v2]
    · rw [ite_eq_right h0]; rfl
  have hS2_T0 : ∀ p ∈ T₀.closedSimplex, S₂ p = witnessCubicX3.1 p := fun p hp ↦ by
    dsimp only [S₂]; rw [ite_eq_left hp]; rfl
  have hS2_T1 : ∀ p ∈ T₁.closedSimplex, S₂ p = witnessCubicC2Jump.1 p := fun p hp ↦ by
    dsimp only [S₂]
    by_cases h0 : p ∈ T₀.closedSimplex
    · rw [ite_eq_left h0]
      have hpseg : p ∈ segment ℝ (v2 0 0) (v2 1 1) := hinter ▸ ⟨h0, hp⟩
      obtain ⟨t, -, rfl⟩ := (segment_eq_image ℝ (v2 0 0) (v2 1 1) ▸ hpseg)
      simp [witnessCubicC2Jump, v2]
    · rw [ite_eq_right h0]; rfl
  have hB1 : ∀ a₁ a₂ a₃ : E2,
      cubicBlossom witnessCubicC1Gap a₁ a₂ a₃ - cubicBlossom witnessCubicX3 a₁ a₂ a₃ =
        ((a₁ 1 - a₁ 0) * (a₂ 1 - a₂ 0) + (a₁ 1 - a₁ 0) * (a₃ 1 - a₃ 0) +
          (a₂ 1 - a₂ 0) * (a₃ 1 - a₃ 0)) / 3 := by
    let D : E2 → E2 → E2 → ℝ := fun a₁ a₂ a₃ ↦
      ((a₁ 1 - a₁ 0) * (a₂ 1 - a₂ 0) + (a₁ 1 - a₁ 0) * (a₃ 1 - a₃ 0) +
        (a₂ 1 - a₂ 0) * (a₃ 1 - a₃ 0)) / 3
    let P : SimplexSpline.polyFun2 3 := witnessCubicC1Gap - witnessCubicX3
    have hsymm : ∀ (π : Equiv.Perm (Fin 3)) (p : Fin 3 → E2),
        D (p 0) (p 1) (p 2) = D (p (π 0)) (p (π 1)) (p (π 2)) := fun π p ↦ by
      dsimp only [D]
      have hs1 : ∑ i : Fin 3, (p (π i) 1 - p (π i) 0) = ∑ i : Fin 3, (p i 1 - p i 0) :=
        Equiv.sum_comp π (fun i ↦ p i 1 - p i 0)
      have hs2 : ∑ i : Fin 3, (p (π i) 1 - p (π i) 0) ^ 2 = ∑ i : Fin 3, (p i 1 - p i 0) ^ 2 :=
        Equiv.sum_comp π (fun i ↦ (p i 1 - p i 0) ^ 2)
      simp only [Fin.sum_univ_three] at hs1 hs2
      have hsq : (p 0 1 - p 0 0 + (p 1 1 - p 1 0) + (p 2 1 - p 2 0)) ^ 2 =
          (p (π 0) 1 - p (π 0) 0 + (p (π 1) 1 - p (π 1) 0) + (p (π 2) 1 - p (π 2) 0)) ^ 2 :=
        congrArg (· ^ 2) hs1.symm
      linarith
    have hD : D = cubicBlossom P := eq_cubicBlossom_of_symm_affine_diag P D hsymm
      (fun p q a b α ↦ by
        dsimp only [D]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
      (fun p ↦ by
        change D p p p = (witnessCubicC1Gap.1 p - witnessCubicX3.1 p)
        dsimp [D, witnessCubicC1Gap, witnessCubicX3]; ring)
    intro a₁ a₂ a₃
    have heq := congrArg (fun f : E2 → E2 → E2 → ℝ ↦ f a₁ a₂ a₃) hD
    simpa [P, map_sub] using heq.symm
  have hB2 : ∀ a₁ a₂ a₃ : E2,
      cubicBlossom witnessCubicC2Jump a₁ a₂ a₃ - cubicBlossom witnessCubicX3 a₁ a₂ a₃ =
        (a₁ 1 - a₁ 0) * (a₂ 1 - a₂ 0) * (a₃ 1 - a₃ 0) := by
    let D : E2 → E2 → E2 → ℝ := fun a₁ a₂ a₃ ↦
      (a₁ 1 - a₁ 0) * (a₂ 1 - a₂ 0) * (a₃ 1 - a₃ 0)
    let P : SimplexSpline.polyFun2 3 := witnessCubicC2Jump - witnessCubicX3
    have hsymm : ∀ (π : Equiv.Perm (Fin 3)) (p : Fin 3 → E2),
        D (p 0) (p 1) (p 2) = D (p (π 0)) (p (π 1)) (p (π 2)) := fun π p ↦ by
      dsimp only [D]
      have hprod : ∏ i : Fin 3, (p (π i) 1 - p (π i) 0) =
          ∏ i : Fin 3, (p i 1 - p i 0) :=
        Equiv.prod_comp π (fun i ↦ p i 1 - p i 0)
      simp only [Fin.prod_univ_three] at hprod
      exact hprod.symm
    have hD : D = cubicBlossom P := eq_cubicBlossom_of_symm_affine_diag P D hsymm
      (fun p q a b α ↦ by
        dsimp only [D]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
      (fun p ↦ by
        change D p p p = (witnessCubicC2Jump.1 p - witnessCubicX3.1 p)
        dsimp [D, witnessCubicC2Jump, witnessCubicX3]; ring)
    intro a₁ a₂ a₃
    have heq := congrArg (fun f : E2 → E2 → E2 → ℝ ↦ f a₁ a₂ a₃) hD
    simpa [P, map_sub] using heq.symm
  have hline_diag : ∀ a ∈ affineSpan ℝ ({v2 0 0, v2 1 1} : Set E2), a 1 = a 0 := fun a ha ↦ by
    obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp ha
    simp [v2, AffineMap.lineMap_apply_module]
  have hC1 : IsSmoothAcrossEdge 1 T₀ T₁ S₁ := by
    rw [isSmoothAcrossEdge_one_iff_cubicBlossom_line he₀ he₁ hinter hS1_T0 hS1_T1]
    intro a₁ ha₁ a₂ ha₂ a₃
    have hdiff := hB1 a₁ a₂ a₃
    rw [hline_diag a₁ ha₁, hline_diag a₂ ha₂] at hdiff
    linarith
  have hnotC2 : ¬ IsSmoothAcrossEdge 2 T₀ T₁ S₁ := by
    rw [isSmoothAcrossEdge_two_iff_cubicBlossom_line he₀ he₁ hinter hS1_T0 hS1_T1]
    intro h
    have h0 := h (v2 0 0) (left_mem_affineSpan_pair _ _ _) (v2 1 0) (v2 1 0)
    have hdiff := hB1 (v2 0 0) (v2 1 0) (v2 1 0)
    rw [h0, sub_self] at hdiff
    norm_num [v2] at hdiff
  have hC2 : IsSmoothAcrossEdge 2 T₀ T₁ S₂ := by
    rw [isSmoothAcrossEdge_two_iff_cubicBlossom_line he₀ he₁ hinter hS2_T0 hS2_T1]
    intro a₁ ha₁ a₂ a₃
    have hdiff := hB2 a₁ a₂ a₃
    rw [hline_diag a₁ ha₁] at hdiff
    linarith
  exact ⟨hC1, hnotC2, hC2⟩

end Witnesses

end Papers.arxiv_2411_05170
