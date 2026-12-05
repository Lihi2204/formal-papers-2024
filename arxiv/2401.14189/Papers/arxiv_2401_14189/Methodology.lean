module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Netzer Moriya, "Form Convex Hull to
   Concavity: Surface Contraction Around a Point Set", arXiv:2401.14189v1,
   https://arxiv.org/abs/2401.14189v1. Original paper copyright (c) 2024 Netzer Moriya, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Papers.arxiv_2401_14189.Defs

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Papers.arxiv_2401_14189.MetricConvergence
import TauCeti.LinearAlgebra.AffineSpace.Centroid

/-!
# 3D Facet Centroids, Nearest-Facet Distance, and Proximity Integral Optimization

Formalization of Section 5 centroid-distance prioritization, point-to-facet closest-point distance,
facet extension, and constrained Hausdorff proximity-integral optimization of Netzer Moriya, *Form
Convex Hull to Concavity: Surface Contraction Around a Point Set* (`arXiv:2401.14189v1`,
`CC11.tex:408-458`). Tetrahedral 1-to-3 facet replacement, unconditional nonemptiness of
`admissibleRidgeExtensions 2` on convex-hull boundaries, and TikZ Figure 2 are formalized in
`Papers/arxiv_2401_14189/TetrahedralCap.lean`, and Subsection 5.1 complexity bounds are formalized
in `Papers/arxiv_2401_14189/Complexity.lean`.

## Main declarations

- **Section 1 (3D facet centroids and nearest-centroid distance, `CC11.tex:415-425`)**:
  `facetCentroid`, `centroid_triple_of_coe`, `centroid_triple`, `dist_eq_sqrt_sum_sq_three`,
  `nearestFacetCentroidDist`, `nearestFacetCentroidDist_eq_inf_coord`,
  `nearestFacetCentroidDist_eq_inf_dist`, `nearestFacetCentroidDist_nonneg`,
  `exists_mem_eq_nearestFacetCentroidDist`.
- **Section 2 (Closest-point distance, facet extension, proximity integral, `CC11.tex:436-458`)**:
  `exists_closest_point_in_facet`, `exists_nearest_facet_infDist`, `extendFacet`,
  `extendFacet_convexHull_insert`, `facetProximityIntegral`, `facetProximityIntegral_nonneg`,
  `integrableOn_infDist_hausdorffMeasure`, `hausdorffMeasure_two_triangle_ne_top`,
  `admissibleRidgeExtensions`, `admissibleRidgeExtensions_compact_and_integrable`,
  `exists_min_facetProximityIntegral`.

## Source correspondence

- `CC11.tex` (`arXiv:2401.14189v1`):
  Section 5 (`CC11.tex:410-425, 436-458`).

## Formalization Notes

In `CC11.tex:448, 456`, the boundary-intersection constraint is written with a union of boundaries
`F_i ∩ F_new ⊆ ∂F_i ∪ ∂F_new`, which permits a vertex of `F_new` to pierce the relative interior
of `F_i` (`exists_triangles_inter_subset_union_frontier_crossing` in
`Papers/arxiv_2401_14189/FacetDiscrepancies.lean`); `admissibleRidgeExtensions` and
`exists_min_facetProximityIntegral` enforce the repaired intersection-of-intrinsic-frontiers
condition `F_new ∩ F_i ⊆ intrinsicFrontier ℝ F_new ∩ intrinsicFrontier ℝ F_i`. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2401_14189

open Set Finset Filter Metric MeasureTheory
open scoped Pointwise Topology ENNReal

/-! ### 1. 3D facet centroids and nearest-centroid distance (`CC11.tex:415-425`) -/

section Centroids

/-- The centroid of a 3D triangular facet with vertices `A, B, C`. -/
noncomputable def facetCentroid (A B C : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (1 / 3 : ℝ) • (A + B + C)

/-- Definitional unfolding of `facetCentroid`. -/
theorem facetCentroid_def (A B C : EuclideanSpace ℝ (Fin 3)) :
    facetCentroid A B C = (1 / 3 : ℝ) • (A + B + C) := by rfl

/-- Coordinatewise characterization of `facetCentroid`. -/
@[simp, grind =]
theorem facetCentroid_apply (A B C : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    facetCentroid A B C i = (A i + B i + C i) / 3 := by
  rw [facetCentroid_def]; simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring

/-- The centroid of `{A, B, C}` lies in `convexHull ℝ {A, B, C}`. -/
theorem facetCentroid_mem_convexHull (A B C : EuclideanSpace ℝ (Fin 3)) :
    facetCentroid A B C ∈ convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 3))) := by
  refine mem_convexHull_of_exists_fintype (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) ![A, B, C]
    (fun _ ↦ by norm_num) (by simp) (fun i ↦ by fin_cases i <;> simp) ?_
  rw [Fin.sum_univ_three, facetCentroid_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; module

/-- Swapping the first two vertices leaves `facetCentroid` invariant. -/
theorem facetCentroid_comm_left (A B C : EuclideanSpace ℝ (Fin 3)) :
    facetCentroid B A C = facetCentroid A B C := by
  ext i; simp [add_comm (B i) (A i)]

/-- Swapping the last two vertices leaves `facetCentroid` invariant. -/
theorem facetCentroid_comm_right (A B C : EuclideanSpace ℝ (Fin 3)) :
    facetCentroid A C B = facetCentroid A B C := by
  ext i; simp only [facetCentroid_apply]; ring

/-- Translation equivariance of `facetCentroid`. -/
theorem facetCentroid_vadd (v A B C : EuclideanSpace ℝ (Fin 3)) :
    facetCentroid (v + A) (v + B) (v + C) = v + facetCentroid A B C := by
  ext i; simp only [facetCentroid_apply, PiLp.add_apply]; ring

/-- Affine maps preserve `facetCentroid`. -/
theorem facetCentroid_map_affineMap
    (f : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3))
    (A B C : EuclideanSpace ℝ (Fin 3)) :
    f (facetCentroid A B C) = facetCentroid (f A) (f B) (f C) := by
  let w : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
  have hw : ∑ i : Fin 3, w i = 1 := by simp [w]
  have hcomb (X Y Z : EuclideanSpace ℝ (Fin 3)) :
      facetCentroid X Y Z = Finset.univ.affineCombination ℝ ![X, Y, Z] w := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw, Fin.sum_univ_three,
      facetCentroid_def]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; module
  rw [hcomb A B C, hcomb (f A) (f B) (f C), Finset.map_affineCombination _ _ _ hw f]
  congr 1

/-- For any finite vertex set `V` whose underlying set is `{A, B, C}` with `A, B, C` pairwise
distinct, Mathlib's canonical `V.centroid ℝ id` coincides with `facetCentroid A B C` (without
`DecidableEq`). -/
theorem centroid_triple_of_coe {V : Finset (EuclideanSpace ℝ (Fin 3))}
    {A B C : EuclideanSpace ℝ (Fin 3)}
    (hV : (V : Set (EuclideanSpace ℝ (Fin 3))) = {A, B, C})
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) :
    V.centroid ℝ id = facetCentroid A B C := by
  classical
  have hVeq : V = {A, B, C} := Finset.coe_inj.mp (by simpa using hV)
  subst hVeq
  have hVne : ({A, B, C} : Finset (EuclideanSpace ℝ (Fin 3))).Nonempty := ⟨A, by simp⟩
  have hA : A ∉ ({B, C} : Finset (EuclideanSpace ℝ (Fin 3))) := by simp [hAB, hAC]
  have hcent := Finset.centroid_vsub_eq_smul_sum_vsub (k := ℝ) (p := id) hVne 0
  simp only [vsub_eq_sub, sub_zero, id_eq] at hcent
  rw [hcent, facetCentroid_def, Finset.card_insert_of_notMem hA,
    Finset.card_pair hBC, Finset.sum_insert hA, Finset.sum_pair hBC]
  norm_num [add_assoc]

/-- On three pairwise distinct vertices `A, B, C`, `({A, B, C} : Finset _).centroid ℝ id` equals
`facetCentroid A B C`. -/
theorem centroid_triple [DecidableEq (EuclideanSpace ℝ (Fin 3))]
    {A B C : EuclideanSpace ℝ (Fin 3)} (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) :
    ({A, B, C} : Finset (EuclideanSpace ℝ (Fin 3))).centroid ℝ id = facetCentroid A B C :=
  centroid_triple_of_coe (by simp) hAB hAC hBC

/-- Coordinate formula for Euclidean distance in `EuclideanSpace ℝ (Fin 3)` (`CC11.tex:417`). -/
theorem dist_eq_sqrt_sum_sq_three (p q : EuclideanSpace ℝ (Fin 3)) :
    dist p q = √(∑ k : Fin 3, (p k - q k) ^ 2) := by
  rw [EuclideanSpace.dist_eq]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.dist_eq, sq_abs]

/-- Minimum Euclidean distance from a point `p` to the canonical centroids `V.centroid ℝ id` of a
nonempty family `ℱ` of nonempty facet vertex sets in `EuclideanSpace ℝ (Fin 3)` (`CC11.tex:417`). -/
noncomputable def nearestFacetCentroidDist (p : EuclideanSpace ℝ (Fin 3))
    (ℱ : Finset (Finset (EuclideanSpace ℝ (Fin 3))))
    (hℱ : ℱ.Nonempty) (hV : ∀ V ∈ ℱ, V.Nonempty) : ℝ :=
  (ℱ.filter Finset.Nonempty).inf'
    (let ⟨V, hVm⟩ := hℱ; ⟨V, Finset.mem_filter.mpr ⟨hVm, hV V hVm⟩⟩)
    (fun V ↦ √(∑ k : Fin 3, (p k - (V.centroid ℝ id) k) ^ 2))

/-- Coordinate-sum formula for `nearestFacetCentroidDist` over `V ∈ ℱ`. -/
theorem nearestFacetCentroidDist_eq_inf_coord (p : EuclideanSpace ℝ (Fin 3))
    (ℱ : Finset (Finset (EuclideanSpace ℝ (Fin 3))))
    (hℱ : ℱ.Nonempty) (hV : ∀ V ∈ ℱ, V.Nonempty) :
    nearestFacetCentroidDist p ℱ hℱ hV =
      ℱ.inf' hℱ (fun V ↦ √(∑ k : Fin 3, (p k - (V.centroid ℝ id) k) ^ 2)) := by
  dsimp only [nearestFacetCentroidDist]
  have hfilt : ℱ.filter Finset.Nonempty = ℱ := Finset.filter_true_of_mem hV
  exact Finset.inf'_congr _ hfilt fun _ _ ↦ rfl

/-- `nearestFacetCentroidDist` equals the minimum of `dist p (V.centroid ℝ id)` over `V ∈ ℱ`. -/
theorem nearestFacetCentroidDist_eq_inf_dist (p : EuclideanSpace ℝ (Fin 3))
    (ℱ : Finset (Finset (EuclideanSpace ℝ (Fin 3))))
    (hℱ : ℱ.Nonempty) (hV : ∀ V ∈ ℱ, V.Nonempty) :
    nearestFacetCentroidDist p ℱ hℱ hV = ℱ.inf' hℱ (fun V ↦ dist p (V.centroid ℝ id)) := by
  rw [nearestFacetCentroidDist_eq_inf_coord]
  exact Finset.inf'_congr hℱ rfl fun V _ ↦ (dist_eq_sqrt_sum_sq_three p (V.centroid ℝ id)).symm

/-- `nearestFacetCentroidDist` is always nonnegative. -/
theorem nearestFacetCentroidDist_nonneg (p : EuclideanSpace ℝ (Fin 3))
    (ℱ : Finset (Finset (EuclideanSpace ℝ (Fin 3))))
    (hℱ : ℱ.Nonempty) (hV : ∀ V ∈ ℱ, V.Nonempty) :
    0 ≤ nearestFacetCentroidDist p ℱ hℱ hV := by
  rw [nearestFacetCentroidDist_eq_inf_dist, Finset.le_inf'_iff]; exact fun _ _ ↦ dist_nonneg

/-- Attainment of `nearestFacetCentroidDist` at a minimizing facet vertex set `V ∈ ℱ`, whose
centroid `V.centroid ℝ id` lies genuinely inside `convexHull ℝ (V : Set _)`. -/
theorem exists_mem_eq_nearestFacetCentroidDist (p : EuclideanSpace ℝ (Fin 3))
    {ℱ : Finset (Finset (EuclideanSpace ℝ (Fin 3)))}
    (hℱ : ℱ.Nonempty) (hV : ∀ V ∈ ℱ, V.Nonempty) :
    ∃ V ∈ ℱ, V.centroid ℝ id ∈ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 3))) ∧
      dist p (V.centroid ℝ id) = nearestFacetCentroidDist p ℱ hℱ hV ∧
      ∀ W ∈ ℱ, dist p (V.centroid ℝ id) ≤ dist p (W.centroid ℝ id) := by
  rw [nearestFacetCentroidDist_eq_inf_dist]
  obtain ⟨V, hVmem, hmin⟩ := ℱ.exists_mem_eq_inf' hℱ (fun W ↦ dist p (W.centroid ℝ id))
  exact ⟨V, hVmem, V.centroid_mem_convexHull (hV V hVmem), hmin.symm,
    fun W hW ↦ hmin ▸ Finset.inf'_le _ hW⟩

end Centroids

/-! ### 2. Closest-point distance, facet extension, and proximity integral (`CC11.tex:436-458`) -/

section ProximityAndExtension

/-- Every facet `F ∈ ℱ` of a non-crossing facet family in a real normed space is nonempty and
compact, so `Metric.infDist p F` is attained at a point `q ∈ F` (`CC11.tex:439`). -/
theorem exists_closest_point_in_facet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℱ : Finset (Set E)} (hℱ : IsNonCrossingFacetFamily ℱ) {F : Set E} (hF : F ∈ ℱ) (p : E) :
    ∃ q ∈ F, dist p q = Metric.infDist p F ∧ ∀ y ∈ F, dist p q ≤ dist p y := by
  obtain ⟨hFne, hFpoly⟩ := (isNonCrossingFacetFamily_iff.mp hℱ).1 F hF
  obtain ⟨q, hqF, hqdist⟩ := hFpoly.isCompact.exists_infDist_eq_dist hFne p
  exact ⟨q, hqF, hqdist.symm, fun y hy ↦ hqdist ▸ Metric.infDist_le_dist_of_mem hy⟩

/-- Every nonempty finite facet family `ℱ` admits a nearest facet `F_near ∈ ℱ` minimizing
`Metric.infDist p F` (`CC11.tex:438-439`). -/
theorem exists_nearest_facet_infDist {E : Type*} [PseudoMetricSpace E]
    {ℱ : Finset (Set E)} (hℱne : ℱ.Nonempty) (p : E) :
    ∃ F_near ∈ ℱ, ∀ F ∈ ℱ, Metric.infDist p F_near ≤ Metric.infDist p F :=
  ℱ.exists_min_image (fun F ↦ Metric.infDist p F) hℱne

/-- Convex-hull extension `convexHull ℝ (insert p F)` of a facet `F` by a point `p`
(`CC11.tex:446`). -/
def extendFacet {E : Type*} [AddCommGroup E] [Module ℝ E] (F : Set E) (p : E) : Set E :=
  convexHull ℝ (insert p F)

/-- Definitional unfolding of `extendFacet`. -/
theorem extendFacet_def {E : Type*} [AddCommGroup E] [Module ℝ E] (F : Set E) (p : E) :
    extendFacet F p = convexHull ℝ (insert p F) := by rfl

/-- Membership characterization for `extendFacet`. -/
@[simp, grind =]
theorem mem_extendFacet_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {F : Set E} {p x : E} :
    x ∈ extendFacet F p ↔ x ∈ convexHull ℝ (insert p F) := by rfl

/-- `extendFacet F p` contains the original facet `F`. -/
theorem subset_extendFacet {E : Type*} [AddCommGroup E] [Module ℝ E] (F : Set E) (p : E) :
    F ⊆ extendFacet F p :=
  (Set.subset_insert p F).trans (subset_convexHull ℝ (insert p F))

/-- The newly integrated point `p` belongs to `extendFacet F p`. -/
theorem mem_extendFacet_self {E : Type*} [AddCommGroup E] [Module ℝ E] (F : Set E) (p : E) :
    p ∈ extendFacet F p :=
  subset_convexHull ℝ (insert p F) (Set.mem_insert p F)

/-- Extending `convexHull ℝ (V : Set E)` by `p` yields `convexHull ℝ (insert p (V : Set E))`. -/
theorem extendFacet_convexHull_insert {E : Type*} [AddCommGroup E] [Module ℝ E] (V : Finset E)
    (p : E) :
    extendFacet (convexHull ℝ (V : Set E)) p = convexHull ℝ (insert p (V : Set E)) := by
  rw [extendFacet_def]
  refine Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
    (convexHull_mono (Set.insert_subset_insert (subset_convexHull ℝ (V : Set E))))
  exact Set.insert_subset (subset_convexHull ℝ _ (Set.mem_insert p _))
    (convexHull_mono (Set.subset_insert p (V : Set E)))

/-- Point-to-cloud proximity integral `∫ x in F, Metric.infDist x P ∂μH[k]` over a candidate facet
`F` with respect to `k`-dimensional Hausdorff measure (`CC11.tex:454`). -/
noncomputable def facetProximityIntegral {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] (k : ℕ) (P : Finset E) (F : Set E) : ℝ :=
  ∫ x in F, Metric.infDist x (P : Set E) ∂(μH[(k : ℝ)])

/-- Definitional unfolding of `facetProximityIntegral`. -/
theorem facetProximityIntegral_def {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] (k : ℕ) (P : Finset E) (F : Set E) :
    facetProximityIntegral k P F = ∫ x in F, Metric.infDist x (P : Set E) ∂(μH[(k : ℝ)]) := by rfl

/-- `facetProximityIntegral` is always nonnegative. -/
theorem facetProximityIntegral_nonneg {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] (k : ℕ) (P : Finset E) (F : Set E) :
    0 ≤ facetProximityIntegral k P F := by
  rw [facetProximityIntegral_def]; exact MeasureTheory.integral_nonneg fun _ ↦ Metric.infDist_nonneg

/-- On any compact set `F` of finite `k`-dimensional Hausdorff measure, the integrand
`x ↦ Metric.infDist x (P : Set E)` is Bochner-integrable over `F`. -/
theorem integrableOn_infDist_hausdorffMeasure {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] (k : ℕ) (P : Finset E) {F : Set E}
    (hF : IsCompact F) (hfin : μH[(k : ℝ)] F ≠ ⊤) :
    IntegrableOn (fun x ↦ Metric.infDist x (P : Set E)) F (μH[(k : ℝ)]) :=
  (Metric.continuous_infDist_pt (P : Set E)).continuousOn.integrableOn_of_subset_isCompact
    hF hF.isClosed.measurableSet Subset.rfl hfin

/-- Every 3D triangle `convexHull ℝ {A, B, C}` in `EuclideanSpace ℝ (Fin 3)` has finite
2-dimensional Hausdorff surface measure `μH[2]`, ensuring `facetProximityIntegral 2` is genuine and
non-degenerate on triangular facets. -/
theorem hausdorffMeasure_two_triangle_ne_top (A B C : EuclideanSpace ℝ (Fin 3)) :
    μH[(2 : ℝ)] (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 3)))) ≠ ⊤ := by
  classical
  have hset : ({A, B, C} : Set (EuclideanSpace ℝ (Fin 3))) =
      (({A, B, C} : Finset (EuclideanSpace ℝ (Fin 3))) : Set _) := by simp
  rw [hset]
  exact hausdorffMeasure_convexHull_finset_ne_top 2 Finset.card_le_three

/-- Concrete finite pool of non-crossing `(k + 1)`-vertex facet extensions (`CC11.tex:446-456`):
all candidate facets `extendFacet (convexHull ℝ (U : Set E)) p` formed by extending a `k`-vertex
ridge `U ⊆ V` (`V ∈ ℱ_v`) toward `p` that intersect every existing mesh facet
`convexHull ℝ (W : Set E)` (`W ∈ ℱ_v`) solely along their shared intrinsic frontiers. -/
noncomputable def admissibleRidgeExtensions {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (k : ℕ) (ℱ_v : Finset (Finset E)) (p : E) : Finset (Set E) := by
  classical
  exact (ℱ_v.biUnion fun V ↦ (V.powersetCard k).image
    fun U : Finset E ↦ extendFacet (convexHull ℝ (U : Set E)) p).filter fun F_new ↦
      ∀ W ∈ ℱ_v, F_new ≠ convexHull ℝ (W : Set E) →
        F_new ∩ convexHull ℝ (W : Set E) ⊆
          intrinsicFrontier ℝ F_new ∩ intrinsicFrontier ℝ (convexHull ℝ (W : Set E))

/-- Membership characterization for `admissibleRidgeExtensions`. -/
@[simp, grind =]
theorem mem_admissibleRidgeExtensions_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {k : ℕ} {ℱ_v : Finset (Finset E)} {p : E} {F_new : Set E} :
    F_new ∈ admissibleRidgeExtensions k ℱ_v p ↔
      (∃ V ∈ ℱ_v, ∃ U ⊆ V, U.card = k ∧ extendFacet (convexHull ℝ (U : Set E)) p = F_new) ∧
      ∀ W ∈ ℱ_v, F_new ≠ convexHull ℝ (W : Set E) →
        F_new ∩ convexHull ℝ (W : Set E) ⊆
          intrinsicFrontier ℝ F_new ∩ intrinsicFrontier ℝ (convexHull ℝ (W : Set E)) := by
  classical
  simp only [admissibleRidgeExtensions, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_powersetCard, and_assoc]

/-- Every candidate facet in `admissibleRidgeExtensions k ℱ_v p` is nonempty, compact, of finite
`k`-dimensional Hausdorff measure `μH[(k : ℝ)] F_new ≠ ⊤`, and Bochner-integrable for
`Metric.infDist · (P : Set E)` (preventing `0`-by-totalization artifacts). -/
theorem admissibleRidgeExtensions_compact_and_integrable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (k : ℕ) (P : Finset E)
    {ℱ_v : Finset (Finset E)} {p : E} {F_new : Set E}
    (hmem : F_new ∈ admissibleRidgeExtensions k ℱ_v p) :
    F_new.Nonempty ∧ IsCompact F_new ∧ μH[(k : ℝ)] F_new ≠ ⊤ ∧
      IntegrableOn (fun x ↦ Metric.infDist x (P : Set E)) F_new (μH[(k : ℝ)]) := by
  classical
  obtain ⟨⟨V, -, U, -, hUcard, rfl⟩, -⟩ := mem_admissibleRidgeExtensions_iff.mp hmem
  have hF_eq : extendFacet (convexHull ℝ (U : Set E)) p =
      convexHull ℝ ((insert p U : Finset E) : Set E) := by
    rw [extendFacet_convexHull_insert, Finset.coe_insert]
  have hcard : (insert p U).card ≤ k + 1 :=
    (Finset.card_insert_le p U).trans (Nat.add_le_add_right hUcard.le 1)
  have hcomp : IsCompact (extendFacet (convexHull ℝ (U : Set E)) p) :=
    hF_eq ▸ (insert p U).finite_toSet.isCompact_convexHull ℝ
  have hfin : μH[(k : ℝ)] (extendFacet (convexHull ℝ (U : Set E)) p) ≠ ⊤ :=
    hF_eq ▸ hausdorffMeasure_convexHull_finset_ne_top k hcard
  exact ⟨⟨p, mem_extendFacet_self _ p⟩, hcomp, hfin,
    integrableOn_infDist_hausdorffMeasure k P hcomp hfin⟩

/-- Constrained facet-extension proximity optimization (`CC11.tex:454-456`): for any nonempty point
cloud `P` (`hP : P.Nonempty`) and any mesh `ℱ_v` admitting at least one non-crossing `k`-ridge
extension to `p`, there exists `F_opt ∈ admissibleRidgeExtensions k ℱ_v p` that is compact, has
finite `μH[(k : ℝ)]` measure, has a genuinely Bochner-integrable proximity integrand, satisfies the
non-crossing boundary condition against `ℱ_v`, and minimizes `facetProximityIntegral k P`.
(Unconditional nonemptiness on convex-hull boundary triangulations in dimension 3 is proved in
`TetrahedralCap.lean`.) -/
theorem exists_min_facetProximityIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (k : ℕ) {P : Finset E} (hP : P.Nonempty)
    {ℱ_v : Finset (Finset E)} {p : E}
    (hne : (admissibleRidgeExtensions k ℱ_v p).Nonempty) :
    ∃ F_opt ∈ admissibleRidgeExtensions k ℱ_v p,
      p ∈ F_opt ∧ IsCompact F_opt ∧ μH[(k : ℝ)] F_opt ≠ ⊤ ∧
      IntegrableOn (fun x ↦ Metric.infDist x (P : Set E)) F_opt (μH[(k : ℝ)]) ∧
      (∃ q ∈ P, dist p q = Metric.infDist p (P : Set E)) ∧
      (∀ W ∈ ℱ_v, F_opt ≠ convexHull ℝ (W : Set E) →
        F_opt ∩ convexHull ℝ (W : Set E) ⊆
          intrinsicFrontier ℝ F_opt ∩ intrinsicFrontier ℝ (convexHull ℝ (W : Set E))) ∧
      ∀ F_new ∈ admissibleRidgeExtensions k ℱ_v p,
        facetProximityIntegral k P F_opt ≤ facetProximityIntegral k P F_new := by
  obtain ⟨F_opt, hmem, hmin⟩ :=
    (admissibleRidgeExtensions k ℱ_v p).exists_min_image (facetProximityIntegral k P) hne
  obtain ⟨⟨_, -, U, -, -, hF_eq⟩, hnc⟩ := mem_admissibleRidgeExtensions_iff.mp hmem
  obtain ⟨-, hcomp, hfin, hint⟩ := admissibleRidgeExtensions_compact_and_integrable k P hmem
  obtain ⟨q, hqP, hqdist⟩ :=
    P.finite_toSet.isCompact.exists_infDist_eq_dist (Finset.coe_nonempty.mpr hP) p
  exact ⟨F_opt, hmem, hF_eq ▸ mem_extendFacet_self _ p, hcomp, hfin, hint,
    ⟨q, Finset.mem_coe.mp hqP, hqdist.symm⟩, hnc, hmin⟩

end ProximityAndExtension

end Papers.arxiv_2401_14189
