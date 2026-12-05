module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Netzer Moriya, "Form Convex Hull to
   Concavity: Surface Contraction Around a Point Set", arXiv:2401.14189v1,
   https://arxiv.org/abs/2401.14189v1. Original paper copyright (c) 2024 Netzer Moriya, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Geometry.Convex.Zonotope
public import PaperLib.Topology.MetricSpace.HausdorffLp
public import Mathlib.Analysis.Convex.Intrinsic

/-!
# Foundational Definitions for Point-Cloud Surface Contraction

Core general-dimensional definitions and definitional/invariance APIs for transforming the convex
hull surface of a finite $d$-dimensional point cloud into a non-crossing polyhedral surface,
formalized from Netzer Moriya, *Form Convex Hull to Concavity: Surface Contraction Around a Point
Set* (`arXiv:2401.14189v1`, `CC11.tex`).

## Main declarations

- **Convex hull surface and convex combinations**:
  - `Papers.arxiv_2401_14189.hullSurface`: the topological boundary
    `frontier (convexHull ℝ (P : Set E))` together with `hullSurface_def`, `mem_hullSurface_iff`,
    `hullSurface_empty`, `hullSurface_subset_closure`, `hullSurface_subset`, `isClosed_hullSurface`,
    `isCompact_hullSurface`, `hullSurface_nonempty_iff`, `hullSurface_vadd`, and
    `hullSurface_image_affineIsometryEquiv`.
  - `Papers.arxiv_2401_14189.convexCombSet`: explicit nonnegative barycentric combination set of
    a `Finset` together with `convexCombSet_def`, `mem_convexCombSet_iff`, `convexCombSet_empty`,
    `subset_convexCombSet`, `convex_convexCombSet`, `convexCombSet_mono`, `convexCombSet_vadd`, and
    `convexCombSet_image_affineEquiv`.
- **Contraction distance and canonical directed Hausdorff bridge**:
  - `Papers.arxiv_2401_14189.pointCloudDistSq`: sum of squared distances from `P` to `S` together
    with `pointCloudDistSq_def`, `pointCloudDistSq_empty_right`, `pointCloudDistSq_empty_left`,
    `pointCloudDistSq_singleton`, `pointCloudDistSq_closure`, `pointCloudDistSq_anti_left`,
    `pointCloudDistSq_mono_right`, `pointCloudDistSq_image`, and `pointCloudDistSq_vadd`.
  - `Papers.arxiv_2401_14189.directedHausdorffDist_coe_finset_eq_sup'`: `Finset.sup'` bridge for
    canonical `Metric.directedHausdorffDist (P : Set E) S`.
- **Non-crossing facet families and surface assembly**:
  - `Papers.arxiv_2401_14189.IsNonCrossingFacetFamily`,
    `Papers.arxiv_2401_14189.surfaceOfFacets`, and their `_def`/`_iff`/disjointness/compactness/
    affine-invariance APIs.

## Source correspondence

- `CC11.tex` (`arXiv:2401.14189v1`):
  - Section 2 (`CC11.tex:216, 266-267`), Section 3 (`CC11.tex:290`), Section 4
    (`CC11.tex:333, 367, 386`): `hullSurface`, `convexCombSet`, `pointCloudDistSq`,
    `directedHausdorffDist_coe_finset_eq_sup'`, `IsNonCrossingFacetFamily`, `surfaceOfFacets`.

## Formalization Notes

None in this definitions module; statement discrepancies in `CC11.tex` are documented and
counterexample-witnessed in `Papers/arxiv_2401_14189/MetricDiscrepancies.lean`,
`Papers/arxiv_2401_14189/FacetDiscrepancies.lean`, and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2401_14189

open Set Finset Filter Metric
open scoped Pointwise Topology

/-! ### 1. Convex hull surface and convex combinations -/

section HullSurface

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The boundary surface of the convex hull of a finite point cloud `P`. -/
def hullSurface (P : Finset E) : Set E := frontier (convexHull ℝ (P : Set E))

/-- Definitional unfolding of `hullSurface`. -/
theorem hullSurface_def (P : Finset E) :
    hullSurface P = frontier (convexHull ℝ (P : Set E)) := by rfl

/-- Membership characterization for `hullSurface`. -/
@[simp, grind =]
theorem mem_hullSurface_iff {P : Finset E} {x : E} :
    x ∈ hullSurface P ↔ x ∈ frontier (convexHull ℝ (P : Set E)) := by rfl

/-- The convex hull surface of the empty point cloud is empty. -/
@[simp]
theorem hullSurface_empty : hullSurface (∅ : Finset E) = ∅ := by
  simp [hullSurface_def]

/-- The convex hull surface lies inside the closure of the convex hull. -/
theorem hullSurface_subset_closure (P : Finset E) :
    hullSurface P ⊆ closure (convexHull ℝ (P : Set E)) := by
  exact frontier_subset_closure

/-- Every point of `hullSurface P` lies in `convexHull ℝ (P : Set E)`. -/
theorem hullSurface_subset [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    (P : Finset E) : hullSurface P ⊆ convexHull ℝ (P : Set E) := by
  exact (P.finite_toSet.isClosed_convexHull ℝ).frontier_subset

/-- `hullSurface P` is always a closed set. -/
theorem isClosed_hullSurface (P : Finset E) : IsClosed (hullSurface P) := by
  exact isClosed_frontier

/-- In a Hausdorff topological vector space, `hullSurface P` is compact. -/
theorem isCompact_hullSurface [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    (P : Finset E) : IsCompact (hullSurface P) := by
  exact (P.finite_toSet.isCompact_convexHull ℝ).of_isClosed_subset isClosed_frontier
    (P.finite_toSet.isClosed_convexHull ℝ).frontier_subset

/-- Translation commutes with `hullSurface`. -/
theorem hullSurface_vadd [IsTopologicalAddGroup E] (v : E) (P : Finset E) :
    hullSurface (P.map (Equiv.addLeft v).toEmbedding) = v +ᵥ hullSurface P := by
  have hcoe : ((P.map (Equiv.addLeft v).toEmbedding : Finset E) : Set E) = v +ᵥ (P : Set E) := by
    ext x
    simp only [Finset.coe_map, Equiv.coe_toEmbedding, Equiv.coe_addLeft, Set.mem_image,
      Finset.mem_coe, Set.mem_vadd_set, vadd_eq_add]
  have himg : (Homeomorph.addLeft v) '' hullSurface P = v +ᵥ hullSurface P := by
    ext x
    simp only [Homeomorph.coe_addLeft, Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
  rw [hullSurface_def, hcoe, convexHull_vadd]
  have hvadd : v +ᵥ convexHull ℝ (P : Set E) =
      (Homeomorph.addLeft v) '' convexHull ℝ (P : Set E) := by
    ext x
    simp only [Set.mem_vadd_set, vadd_eq_add, Set.mem_image, Homeomorph.coe_addLeft]
  rw [hvadd, ← (Homeomorph.addLeft v).image_frontier, ← hullSurface_def, himg]

/-- Affine isometry equivalences commute with `hullSurface`. -/
theorem hullSurface_image_affineIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (e : E' ≃ᵃⁱ[ℝ] F) (P : Finset E') :
    hullSurface (P.map e.toEquiv.toEmbedding) = e '' hullSurface P := by
  have hcoe : ((P.map e.toEquiv.toEmbedding : Finset F) : Set F) = e '' (P : Set E') := by
    ext y
    simp
  have himg : convexHull ℝ (e '' (P : Set E')) = e '' convexHull ℝ (P : Set E') :=
    (e.toAffineMap.image_convexHull (P : Set E')).symm
  rw [hullSurface_def, hullSurface_def, hcoe, himg]
  exact (e.toHomeomorph.image_frontier (convexHull ℝ (P : Set E'))).symm

end HullSurface

section HullSurfaceNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

/-- In a nontrivial real normed space, `hullSurface P` is nonempty iff `P` is nonempty. -/
@[simp]
theorem hullSurface_nonempty_iff {P : Finset E} : (hullSurface P).Nonempty ↔ P.Nonempty := by
  refine ⟨fun h ↦ ?_, fun hP ↦ ?_⟩
  · by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne] at h
  · have hK : (convexHull ℝ (P : Set E)).Nonempty := (Finset.coe_nonempty.mpr hP).convexHull
    have hne_univ : convexHull ℝ (P : Set E) ≠ Set.univ := by
      intro huniv
      obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : E)).mp
        (isBounded_convexHull.mpr P.finite_toSet.isBounded)
      obtain ⟨v, hv⟩ := exists_ne (0 : E)
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hmem : ‖((max R 0 + 1) / ‖v‖) • v‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using
          hR (huniv ▸ Set.mem_univ (((max R 0 + 1) / ‖v‖) • v))
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hv_pos.ne'] at hmem
      linarith [le_max_left R 0]
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, hullSurface_def, frontier_eq_empty_iff] at hempty
    rcases hempty with h0 | h1
    · exact hK.ne_empty h0
    · exact hne_univ h1

end HullSurfaceNormed

section ConvexCombSet

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The explicit set of convex combinations `∑ p ∈ P, w p • p` with nonnegative weights summing to
`1`. -/
def convexCombSet (P : Finset E) : Set E :=
  {x : E | ∃ w : E → ℝ, (∀ p ∈ P, 0 ≤ w p) ∧ ∑ p ∈ P, w p = 1 ∧ ∑ p ∈ P, w p • p = x}

/-- Definitional unfolding of `convexCombSet`. -/
theorem convexCombSet_def (P : Finset E) :
    convexCombSet P =
      {x : E | ∃ w : E → ℝ, (∀ p ∈ P, 0 ≤ w p) ∧ ∑ p ∈ P, w p = 1 ∧ ∑ p ∈ P, w p • p = x} := by
  rfl

/-- Membership characterization for `convexCombSet`. -/
@[simp, grind =]
theorem mem_convexCombSet_iff {P : Finset E} {x : E} :
    x ∈ convexCombSet P ↔
      ∃ w : E → ℝ, (∀ p ∈ P, 0 ≤ w p) ∧ ∑ p ∈ P, w p = 1 ∧ ∑ p ∈ P, w p • p = x := by
  rfl

/-- The convex combination set of the empty finset is empty. -/
@[simp]
theorem convexCombSet_empty : convexCombSet (∅ : Finset E) = ∅ := by
  ext x
  simp

/-- Every point of `P` belongs to `convexCombSet P`. -/
theorem subset_convexCombSet (P : Finset E) : (P : Set E) ⊆ convexCombSet P := by
  classical
  intro p hp
  refine ⟨fun q ↦ if q = p then 1 else 0, fun q _ ↦ by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
  · simp [Finset.sum_ite_eq', Finset.mem_coe.mp hp]
  · simp [Finset.sum_ite_eq', Finset.mem_coe.mp hp]

/-- `convexCombSet P` is convex. -/
theorem convex_convexCombSet (P : Finset E) : Convex ℝ (convexCombSet P) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨wx, hwx₀, hwx₁, rfl⟩ := hx
  obtain ⟨wy, hwy₀, hwy₁, rfl⟩ := hy
  refine ⟨fun p ↦ a * wx p + b * wy p, fun p hp ↦ by
      exact add_nonneg (mul_nonneg ha (hwx₀ p hp)) (mul_nonneg hb (hwy₀ p hp)), ?_, ?_⟩
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hwx₁, hwy₁, mul_one, hab]
  · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]

/-- `convexCombSet` is monotone with respect to `Finset` inclusion. -/
theorem convexCombSet_mono {P Q : Finset E} (hPQ : P ⊆ Q) : convexCombSet P ⊆ convexCombSet Q := by
  classical
  intro x ⟨w, hw₀, hw₁, hx⟩
  refine ⟨fun q ↦ if q ∈ P then w q else 0, fun q _ ↦ by
      dsimp only
      split_ifs with hq
      · exact hw₀ q hq
      · exact le_rfl, ?_, ?_⟩
  · simpa [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hPQ] using hw₁
  · rw [← hx]
    refine Finset.sum_subset hPQ ?_ |>.symm.trans ?_
    · intro q _ hqP
      simp [hqP]
    · exact Finset.sum_congr rfl fun q hqP ↦ by simp [hqP]

/-- Translation commutes with `convexCombSet`. -/
theorem convexCombSet_vadd (v : E) (P : Finset E) :
    convexCombSet (P.map (Equiv.addLeft v).toEmbedding) = v +ᵥ convexCombSet P := by
  ext x
  simp only [mem_convexCombSet_iff, Set.mem_vadd_set, vadd_eq_add]
  constructor
  · rintro ⟨w, hw₀, hw₁, rfl⟩
    have hw1' : ∑ p ∈ P, w (v + p) = 1 := by simpa [Equiv.coe_addLeft] using hw₁
    refine ⟨∑ p ∈ P, w (v + p) • p, ⟨fun p ↦ w (v + p), fun p hp ↦ hw₀ (v + p) (by simpa),
      hw1', rfl⟩, ?_⟩
    rw [Finset.sum_map]
    simp only [Equiv.coe_toEmbedding, Equiv.coe_addLeft, smul_add, Finset.sum_add_distrib,
      ← Finset.sum_smul, hw1', one_smul]
  · rintro ⟨y, ⟨w, hw₀, hw₁, rfl⟩, rfl⟩
    refine ⟨fun q ↦ w (q - v), fun q hq ↦ ?_, ?_, ?_⟩
    · simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.coe_addLeft] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      simpa using hw₀ p hp
    · simpa [Finset.sum_map, Equiv.coe_addLeft] using hw₁
    · rw [Finset.sum_map]
      simp only [Equiv.coe_toEmbedding, Equiv.coe_addLeft, add_sub_cancel_left, smul_add,
        Finset.sum_add_distrib, ← Finset.sum_smul, hw₁, one_smul]

/-- Affine equivalences commute with `convexCombSet`. -/
theorem convexCombSet_image_affineEquiv {F : Type*} [AddCommGroup F] [Module ℝ F]
    (e : E ≃ᵃ[ℝ] F) (P : Finset E) :
    convexCombSet (P.map e.toEquiv.toEmbedding) = e '' convexCombSet P := by
  ext y
  simp only [mem_convexCombSet_iff, Set.mem_image]
  constructor
  · rintro ⟨w, hw₀, hw₁, rfl⟩
    have hw1' : ∑ p ∈ P, w (e p) = 1 := by simpa using hw₁
    refine ⟨∑ p ∈ P, w (e p) • p, ⟨fun p ↦ w (e p), fun p hp ↦ hw₀ (e p) (by simpa),
      hw1', rfl⟩, ?_⟩
    have h1 : P.affineCombination ℝ id (fun p ↦ w (e p)) = ∑ p ∈ P, w (e p) • p := by
      rw [Finset.affineCombination_eq_linear_combination P id (fun p ↦ w (e p)) hw1']
      rfl
    have h2 : P.affineCombination ℝ (e.toAffineMap ∘ id) (fun p ↦ w (e p)) =
        ∑ p ∈ P, w (e p) • e p := by
      rw [Finset.affineCombination_eq_linear_combination P (e.toAffineMap ∘ id) _ hw1']
      rfl
    rw [Finset.sum_map, ← h1]
    change e.toAffineMap (P.affineCombination ℝ id (fun p ↦ w (e p))) = _
    rw [Finset.map_affineCombination P id (fun p ↦ w (e p)) hw1' e.toAffineMap, h2]
    rfl
  · rintro ⟨x, ⟨w, hw₀, hw₁, rfl⟩, rfl⟩
    refine ⟨fun q ↦ w (e.symm q), fun q hq ↦ ?_, ?_, ?_⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
      simpa using hw₀ p hp
    · simpa [Finset.sum_map] using hw₁
    · have h1 : P.affineCombination ℝ id w = ∑ p ∈ P, w p • p := by
        rw [Finset.affineCombination_eq_linear_combination P id w hw₁]
        rfl
      have h2 : P.affineCombination ℝ (e.toAffineMap ∘ id) w = ∑ p ∈ P, w p • e p := by
        rw [Finset.affineCombination_eq_linear_combination P (e.toAffineMap ∘ id) w hw₁]
        rfl
      rw [Finset.sum_map]
      simp only [Equiv.coe_toEmbedding, AffineEquiv.coe_toEquiv, AffineEquiv.symm_apply_apply]
      change _ = e.toAffineMap (∑ p ∈ P, w p • p)
      rw [← h2, ← Finset.map_affineCombination P id w hw₁ e.toAffineMap, h1]

end ConvexCombSet

/-! ### 2. Contraction and directed Hausdorff distances -/

section MetricDefs

variable {E : Type*} [PseudoMetricSpace E]

/-- Sum of squared distances from the points of `P` to the set `S`. -/
noncomputable def pointCloudDistSq (S : Set E) (P : Finset E) : ℝ :=
  ∑ p ∈ P, (Metric.infDist p S) ^ 2

/-- Definitional unfolding of `pointCloudDistSq`. -/
theorem pointCloudDistSq_def (S : Set E) (P : Finset E) :
    pointCloudDistSq S P = ∑ p ∈ P, (Metric.infDist p S) ^ 2 := by rfl

/-- The squared distance from the empty point cloud is zero. -/
@[simp]
theorem pointCloudDistSq_empty_right (S : Set E) : pointCloudDistSq S ∅ = 0 := by
  simp [pointCloudDistSq_def]

/-- By Mathlib totalization of `Metric.infDist _ ∅ = 0`, `pointCloudDistSq ∅ P = 0`. -/
@[simp]
theorem pointCloudDistSq_empty_left (P : Finset E) : pointCloudDistSq ∅ P = 0 := by
  simp [pointCloudDistSq_def]

/-- Squared distance of a singleton point cloud `{p}` to `S`. -/
@[simp]
theorem pointCloudDistSq_singleton (S : Set E) (p : E) :
    pointCloudDistSq S {p} = (Metric.infDist p S) ^ 2 := by
  simp [pointCloudDistSq_def]

/-- Replacing `S` by its closure does not change `pointCloudDistSq`. -/
@[simp]
theorem pointCloudDistSq_closure (S : Set E) (P : Finset E) :
    pointCloudDistSq (closure S) P = pointCloudDistSq S P := by
  simp [pointCloudDistSq_def, Metric.infDist_closure]

/-- `pointCloudDistSq` is antitone in nonempty sets `S ⊆ T`. -/
theorem pointCloudDistSq_anti_left {S T : Set E} (hST : S ⊆ T) (hS : S.Nonempty) (P : Finset E) :
    pointCloudDistSq T P ≤ pointCloudDistSq S P := by
  rw [pointCloudDistSq_def, pointCloudDistSq_def]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have hle : Metric.infDist p T ≤ Metric.infDist p S := Metric.infDist_le_infDist_of_subset hST hS
  nlinarith [Metric.infDist_nonneg (x := p) (s := T), Metric.infDist_nonneg (x := p) (s := S)]

/-- `pointCloudDistSq` is monotone in `P`. -/
theorem pointCloudDistSq_mono_right (S : Set E) {P Q : Finset E} (hPQ : P ⊆ Q) :
    pointCloudDistSq S P ≤ pointCloudDistSq S Q := by
  rw [pointCloudDistSq_def, pointCloudDistSq_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg hPQ fun _ _ _ ↦ sq_nonneg _

/-- Isometries preserve `pointCloudDistSq`. -/
theorem pointCloudDistSq_image {E' F : Type*} [MetricSpace E'] [PseudoMetricSpace F]
    {Φ : E' → F} (hΦ : Isometry Φ) (S : Set E') (P : Finset E') :
    pointCloudDistSq (Φ '' S) (P.map ⟨Φ, hΦ.injective⟩) = pointCloudDistSq S P := by
  simp [pointCloudDistSq_def, Metric.infDist_image hΦ]

/-- For any nonempty finite point cloud `P`, the canonical one-sided Hausdorff distance
`Metric.directedHausdorffDist (P : Set E) S` equals `P.sup' hP (fun p ↦ Metric.infDist p S)`. -/
theorem directedHausdorffDist_coe_finset_eq_sup' {P : Finset E} (S : Set E) (hP : P.Nonempty) :
    Metric.directedHausdorffDist (P : Set E) S = P.sup' hP (fun p ↦ Metric.infDist p S) := by
  refine le_antisymm ?_ ?_
  · rw [Metric.directedHausdorffDist_le_iff P.finite_toSet.isCompact
      (Finset.coe_nonempty.mpr hP)]
    exact fun p hp ↦ Finset.le_sup' (fun q ↦ Metric.infDist q S) (Finset.mem_coe.mp hp)
  · exact Finset.sup'_le hP _ fun p hp ↦
      Metric.infDist_le_directedHausdorffDist P.finite_toSet.isCompact (Finset.mem_coe.mpr hp)

end MetricDefs

section MetricTranslation

variable {E : Type*} [NormedAddCommGroup E]

/-- Translations preserve `pointCloudDistSq`. -/
theorem pointCloudDistSq_vadd (v : E) (S : Set E) (P : Finset E) :
    pointCloudDistSq (v +ᵥ S) (P.map (Equiv.addLeft v).toEmbedding) = pointCloudDistSq S P := by
  have himg : v +ᵥ S = (fun x ↦ v + x) '' S := by
    ext x
    simp only [Set.mem_vadd_set, vadd_eq_add, Set.mem_image]
  rw [himg]
  exact pointCloudDistSq_image (isometry_add_left v) S P

end MetricTranslation

/-! ### 3. Non-crossing facet families and assembled surfaces -/

section FacetFamilies

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- A finite family of facets `ℱ` is **non-crossing** if every facet is a nonempty convex
polytope and any two distinct facets intersect only along their intrinsic frontiers. -/
def IsNonCrossingFacetFamily (ℱ : Finset (Set E)) : Prop :=
  (∀ F ∈ ℱ, F.Nonempty ∧ Convex.IsPolytope F) ∧
    ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ≠ F₂ →
      F₁ ∩ F₂ ⊆ intrinsicFrontier ℝ F₁ ∩ intrinsicFrontier ℝ F₂

/-- Definitional unfolding of `IsNonCrossingFacetFamily`. -/
theorem isNonCrossingFacetFamily_def (ℱ : Finset (Set E)) :
    IsNonCrossingFacetFamily ℱ =
      ((∀ F ∈ ℱ, F.Nonempty ∧ Convex.IsPolytope F) ∧
        ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ≠ F₂ →
          F₁ ∩ F₂ ⊆ intrinsicFrontier ℝ F₁ ∩ intrinsicFrontier ℝ F₂) := by rfl

/-- Characterization of `IsNonCrossingFacetFamily`. -/
@[simp, grind =]
theorem isNonCrossingFacetFamily_iff {ℱ : Finset (Set E)} :
    IsNonCrossingFacetFamily ℱ ↔
      (∀ F ∈ ℱ, F.Nonempty ∧ Convex.IsPolytope F) ∧
        ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ≠ F₂ →
          F₁ ∩ F₂ ⊆ intrinsicFrontier ℝ F₁ ∩ intrinsicFrontier ℝ F₂ := by rfl

/-- The empty facet family is non-crossing. -/
theorem isNonCrossingFacetFamily_empty : IsNonCrossingFacetFamily (∅ : Finset (Set E)) := by
  simp

/-- Any singleton family of a nonempty convex polytope is non-crossing. -/
theorem isNonCrossingFacetFamily_singleton {F : Set E} (hFne : F.Nonempty)
    (hF : Convex.IsPolytope F) : IsNonCrossingFacetFamily ({F} : Finset (Set E)) := by
  simp only [isNonCrossingFacetFamily_iff, Finset.mem_singleton, forall_eq, hFne, hF, and_self,
    ne_eq, not_true_eq_false, false_implies]

/-- A subfamily of a non-crossing facet family is non-crossing. -/
theorem IsNonCrossingFacetFamily.mono {ℱ₁ ℱ₂ : Finset (Set E)} (h : ℱ₁ ⊆ ℱ₂)
    (h₂ : IsNonCrossingFacetFamily ℱ₂) : IsNonCrossingFacetFamily ℱ₁ := by
  exact ⟨fun F hF ↦ h₂.1 F (h hF), fun F₁ h₁ F₂ h₂' hne ↦ h₂.2 F₁ (h h₁) F₂ (h h₂') hne⟩

/-- Distinct facets of a non-crossing family have disjoint intrinsic interiors. -/
theorem IsNonCrossingFacetFamily.disjoint_intrinsicInterior {ℱ : Finset (Set E)}
    (hℱ : IsNonCrossingFacetFamily ℱ) {F₁ F₂ : Set E} (h₁ : F₁ ∈ ℱ) (h₂ : F₂ ∈ ℱ)
    (hne : F₁ ≠ F₂) : Disjoint (intrinsicInterior ℝ F₁) (intrinsicInterior ℝ F₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hfr : x ∈ intrinsicFrontier ℝ F₁ :=
    (hℱ.2 F₁ h₁ F₂ h₂ hne ⟨intrinsicInterior_subset hx₁, intrinsicInterior_subset hx₂⟩).1
  rw [← intrinsicClosure_sdiff_intrinsicInterior] at hfr
  exact hfr.2 hx₁

/-- Continuous affine equivalences preserve non-crossing facet families. -/
theorem isNonCrossingFacetFamily_image_continuousAffineEquiv {F : Type*} [AddCommGroup F]
    [Module ℝ F] [TopologicalSpace F] (e : E ≃ᴬ[ℝ] F) (ℱ : Finset (Set E))
    (hℱ : IsNonCrossingFacetFamily ℱ) :
    IsNonCrossingFacetFamily
      (ℱ.map ⟨fun S ↦ e '' S, e.injective.image_injective⟩) := by
  rw [isNonCrossingFacetFamily_iff]
  refine ⟨fun G hG ↦ ?_, fun G₁ h₁ G₂ h₂ hne ↦ ?_⟩
  · obtain ⟨S, hS, rfl⟩ := Finset.mem_map.mp hG
    obtain ⟨hSne, T, rfl⟩ := hℱ.1 S hS
    refine ⟨hSne.image e, ⟨T.map ⟨e, e.injective⟩, ?_⟩⟩
    classical
    rw [Finset.coe_map, Function.Embedding.coeFn_mk, Function.Embedding.coeFn_mk]
    exact (e.toAffineEquiv.toAffineMap.image_convexHull (T : Set E)).symm
  · obtain ⟨S₁, hS₁, rfl⟩ := Finset.mem_map.mp h₁
    obtain ⟨S₂, hS₂, rfl⟩ := Finset.mem_map.mp h₂
    simp only [Function.Embedding.coeFn_mk] at hne ⊢
    have hSne : S₁ ≠ S₂ := fun h ↦ hne (congrArg (fun S ↦ e '' S) h)
    rw [← Set.image_inter e.injective, e.intrinsicFrontier_image, e.intrinsicFrontier_image,
      ← Set.image_inter e.injective]
    exact Set.image_mono (hℱ.2 S₁ hS₁ S₂ hS₂ hSne)

/-- The geometric surface assembled as the union of a finite facet family `ℱ`. -/
def surfaceOfFacets {E : Type*} (ℱ : Finset (Set E)) : Set E := ⋃ F ∈ ℱ, F

/-- Definitional unfolding of `surfaceOfFacets`. -/
theorem surfaceOfFacets_def {E : Type*} (ℱ : Finset (Set E)) :
    surfaceOfFacets ℱ = ⋃ F ∈ ℱ, F := by rfl

/-- Membership characterization for `surfaceOfFacets`. -/
@[simp, grind =]
theorem mem_surfaceOfFacets_iff {E : Type*} {ℱ : Finset (Set E)} {x : E} :
    x ∈ surfaceOfFacets ℱ ↔ ∃ F ∈ ℱ, x ∈ F := by
  simp [surfaceOfFacets_def]

/-- The surface assembled from an empty facet family is empty. -/
@[simp]
theorem surfaceOfFacets_empty {E : Type*} : surfaceOfFacets (∅ : Finset (Set E)) = ∅ := by
  simp [surfaceOfFacets_def]

/-- The surface assembled from a singleton facet family `{F}` is `F`. -/
@[simp]
theorem surfaceOfFacets_singleton {E : Type*} (F : Set E) :
    surfaceOfFacets ({F} : Finset (Set E)) = F := by
  ext x
  simp

/-- `surfaceOfFacets` is monotone in the facet family. -/
theorem surfaceOfFacets_mono {E : Type*} {ℱ₁ ℱ₂ : Finset (Set E)} (h : ℱ₁ ⊆ ℱ₂) :
    surfaceOfFacets ℱ₁ ⊆ surfaceOfFacets ℱ₂ := by
  intro x hx
  obtain ⟨F, hF, hxF⟩ := mem_surfaceOfFacets_iff.mp hx
  exact mem_surfaceOfFacets_iff.mpr ⟨F, h hF, hxF⟩

/-- Injective maps intertwine `surfaceOfFacets`. -/
theorem surfaceOfFacets_image {E' F : Type*} {f : E' → F} (hf : Function.Injective f)
    (ℱ : Finset (Set E')) :
    surfaceOfFacets (ℱ.map ⟨fun S ↦ f '' S, hf.image_injective⟩) = f '' surfaceOfFacets ℱ := by
  ext y
  simp only [mem_surfaceOfFacets_iff, Finset.mem_map, Function.Embedding.coeFn_mk, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨S, hS, rfl⟩, x, hxS, rfl⟩
    exact ⟨x, ⟨S, hS, hxS⟩, rfl⟩
  · rintro ⟨x, ⟨S, hS, hxS⟩, rfl⟩
    exact ⟨f '' S, ⟨S, hS, rfl⟩, x, hxS, rfl⟩

end FacetFamilies

section FacetFamiliesNormed

/-- Any surface assembled from a non-crossing facet family in a real normed space is compact. -/
theorem isCompact_surfaceOfFacets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℱ : Finset (Set E)} (hℱ : IsNonCrossingFacetFamily ℱ) :
    IsCompact (surfaceOfFacets ℱ) := by
  rw [surfaceOfFacets_def]
  exact ℱ.isCompact_biUnion fun F hF ↦ (hℱ.1 F hF).2.isCompact

/-- Any surface assembled from a non-crossing facet family in a real normed space is closed. -/
theorem isClosed_surfaceOfFacets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℱ : Finset (Set E)} (hℱ : IsNonCrossingFacetFamily ℱ) :
    IsClosed (surfaceOfFacets ℱ) :=
  (isCompact_surfaceOfFacets hℱ).isClosed

end FacetFamiliesNormed

end Papers.arxiv_2401_14189
