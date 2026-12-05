module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yunhi Cho and Hyounggyu Choi, "Uniqueness of non-Euclidean Mass Center System and Generalized
Pappus' Centroid Theorems in Three Geometries", arXiv:2412.03080 (v1),
https://arxiv.org/abs/2412.03080. Original paper copyright (c) 2024 Yunhi Cho and Hyounggyu Choi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2412_03080/README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2412_03080.MaterialCone

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Geodesic Convexity, Small Ambient Balls, and Bochner Convex-Hull Membership

Unified geodesic segments, geodesic convexity, and geodesic convex hulls in the embedded Euclidean,
spherical, and hyperbolic model spaces $\mathbb{E}^n, \mathbb{S}^n, \mathbb{H}^n \subseteq
\mathbb{R}^{n+1}$, preservation of metric and ambient boundedness under geodesic convex hulls,
ambient open and closed ball slices $B_\delta(\mathbb{X})$ and their small-radius geodesic
convexity (together with the sharp $\delta = \sqrt{2}$ threshold on $\mathbb{S}^n$), and
measure-agnostic Bochner-integral membership in the geodesic convex hull, proved under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2412_03080.geodesicSegment`,
  `Papers.arxiv_2412_03080.IsModelConvex`,
  `Papers.arxiv_2412_03080.geodesicConvexHull`,
  `Papers.arxiv_2412_03080.isBounded_iff_isBounded_image_val`,
  `Papers.arxiv_2412_03080.isBounded_geodesicConvexHull`:
  unified geodesic segments, geodesic convexity equivalences with `Convex ℝ`,
  `SpaceForm.IsSphereConvex`, and `SpaceForm.IsHyperbolicConvex`, geodesic convex hull, and
  boundedness preservation in all three geometries.
* `Papers.arxiv_2412_03080.ambientOpenBall`,
  `Papers.arxiv_2412_03080.ambientClosedBall`,
  `Papers.arxiv_2412_03080.isModelConvex_ambientClosedBall_euclidean`,
  `Papers.arxiv_2412_03080.isModelConvex_ambientClosedBall_spherical`,
  `Papers.arxiv_2412_03080.not_isModelConvex_ambientOpenBall_spherical`,
  `Papers.arxiv_2412_03080.not_isModelConvex_ambientClosedBall_spherical`,
  `Papers.arxiv_2412_03080.exists_pos_isModelConvex_ambientClosedBall_hyperbolic`,
  `Papers.arxiv_2412_03080.exists_pos_isModelConvex_ambientClosedBall`:
  ambient ball slices $B_\delta(\mathbb{X})$, Euclidean global convexity, spherical convexity for
  $\delta \le \sqrt{2}$ and sharpness for $\sqrt{2} < \delta \le 2$ ($n \ge 1$), and hyperbolic and
  unified small-ball convexity.
* `Papers.arxiv_2412_03080.toModelSpace_mem_geodesicConvexHull_of_mem_span_nnreal`,
  `Papers.arxiv_2412_03080.setIntegral_mem_span_nnreal`,
  `Papers.arxiv_2412_03080.setIntegral_mem_materialCone`,
  `Papers.arxiv_2412_03080.setIntegral_toModelSpace_mem_geodesicConvexHull`:
  Bochner-integral membership in the exact nonnegative ambient cone span and projection into
  `geodesicConvexHull M` for arbitrary measures $\mu$ and nonnegative densities $\rho$ on $M$.

## Source correspondence

* `Mass_Center_and_Pappus.tex`, `arXiv:2412.03080v1`, Subsection 4.1
  (lines 1246–1286, Footnote 3, and bounded convex-hull argument at line 1350).

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Function Matrix MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_03080

/-! ### 1. Unified Geodesic Segments, Geodesic Convexity, and Geodesic Convex Hull -/

/-- The unified geodesic segment in $\mathbb{X}^n$ joining `p` and `q`: the set of model points
whose ambient position vector is a nonnegative linear combination `a • p.val + b • q.val`. -/
def geodesicSegment {G : GeometryKind} {n : ℕ} (p q : ModelSpace G n) : Set (ModelSpace G n) :=
  {r | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ r.val = a • p.val + b • q.val}

theorem geodesicSegment_def {G : GeometryKind} {n : ℕ} (p q : ModelSpace G n) :
    geodesicSegment p q = {r | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ r.val = a • p.val + b • q.val} := by
  rfl

@[simp, grind =] theorem mem_geodesicSegment {G : GeometryKind} {n : ℕ}
    {p q r : ModelSpace G n} :
    r ∈ geodesicSegment p q ↔ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ r.val = a • p.val + b • q.val := by
  rfl

/-- The left endpoint belongs to `geodesicSegment p q`. -/
theorem left_mem_geodesicSegment {G : GeometryKind} {n : ℕ} (p q : ModelSpace G n) :
    p ∈ geodesicSegment p q := by
  exact ⟨1, 0, zero_le_one, le_rfl, by simp⟩

/-- The right endpoint belongs to `geodesicSegment p q`. -/
theorem right_mem_geodesicSegment {G : GeometryKind} {n : ℕ} (p q : ModelSpace G n) :
    q ∈ geodesicSegment p q := by
  exact ⟨0, 1, le_rfl, zero_le_one, by simp⟩

/-- Symmetry of `geodesicSegment`. -/
theorem geodesicSegment_symm {G : GeometryKind} {n : ℕ} (p q : ModelSpace G n) :
    geodesicSegment p q = geodesicSegment q p := by
  ext r; simp only [mem_geodesicSegment]
  exact ⟨fun ⟨a, b, ha, hb, h⟩ ↦ ⟨b, a, hb, ha, by rw [add_comm, h]⟩,
    fun ⟨a, b, ha, hb, h⟩ ↦ ⟨b, a, hb, ha, by rw [add_comm, h]⟩⟩

private lemma eq_of_val_eq_nonneg_smul {G : GeometryKind} {n : ℕ} {p r : ModelSpace G n}
    {c : ℝ} (hc : 0 ≤ c) (h : r.val = c • p.val) : r = p := by
  apply ModelSpace.ext
  have hc1 : c = 1 := by
    cases G
    · simpa [r.last_val_euclidean, p.last_val_euclidean] using
        (congrArg (fun v : Ambient n ↦ v (Fin.last n)) h).symm
    · simpa [norm_smul, Real.norm_of_nonneg hc, r.norm_val_spherical, p.norm_val_spherical] using
        (congrArg norm h).symm
    · have hb := r.ambientBilin_val_self_hyperbolic
      rw [h] at hb
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
        p.ambientBilin_val_self_hyperbolic] at hb
      nlinarith
  rw [h, hc1, one_smul]

/-- The geodesic segment from a point to itself is the singleton `{p}`. -/
@[simp, grind =] theorem geodesicSegment_same {G : GeometryKind} {n : ℕ} (p : ModelSpace G n) :
    geodesicSegment p p = {p} := by
  ext r; simp only [mem_geodesicSegment, mem_singleton_iff]
  refine ⟨fun ⟨a, b, ha, hb, h⟩ ↦ ?_, fun hr ↦ hr ▸ left_mem_geodesicSegment p p⟩
  rw [← add_smul] at h
  exact eq_of_val_eq_nonneg_smul (add_nonneg ha hb) h

/-- In Euclidean geometry, `r ∈ geodesicSegment p q` iff `r.val ∈ segment ℝ p.val q.val`. -/
theorem mem_geodesicSegment_euclidean_iff {n : ℕ} {p q r : ModelSpace .euclidean n} :
    r ∈ geodesicSegment p q ↔ r.val ∈ segment ℝ p.val q.val := by
  rw [mem_geodesicSegment, segment_eq_image]
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    have hab : a + b = 1 := by
      have hl := congrArg (fun v : Ambient n ↦ v (Fin.last n)) h
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, r.last_val_euclidean,
        p.last_val_euclidean, q.last_val_euclidean, mul_one] at hl
      exact hl.symm
    refine ⟨b, ⟨hb, by linarith⟩, ?_⟩
    rw [h, show a = 1 - b by linarith]
  · rintro ⟨t, ⟨ht0, ht1⟩, h⟩
    exact ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, h.symm⟩

/-- Ambient image of a Euclidean `geodesicSegment` is the affine `segment ℝ p.val q.val`. -/
theorem image_val_geodesicSegment_euclidean {n : ℕ} (p q : ModelSpace .euclidean n) :
    ModelSpace.val '' geodesicSegment p q = segment ℝ p.val q.val := by
  ext v; simp only [mem_image]
  refine ⟨fun ⟨r, hr, hrv⟩ ↦ hrv ▸ mem_geodesicSegment_euclidean_iff.mp hr, fun hv ↦ ?_⟩
  have hmem : v ∈ modelSet .euclidean n := by
    rcases (segment_eq_image ℝ p.val q.val ▸ hv) with ⟨t, _, rfl⟩
    simp [mem_modelSet_euclidean, p.last_val_euclidean, q.last_val_euclidean]
  exact ⟨⟨v, hmem⟩, mem_geodesicSegment_euclidean_iff.mpr hv, rfl⟩

/-- Image of a Euclidean `geodesicSegment` under `euclideanCoordEquiv` is `segment ℝ`. -/
theorem image_euclideanCoordEquiv_geodesicSegment {n : ℕ} (p q : ModelSpace .euclidean n) :
    euclideanCoordEquiv n '' geodesicSegment p q =
      segment ℝ (euclideanCoordEquiv n p) (euclideanCoordEquiv n q) := by
  have hlin : ∀ (a b : ℝ) (u v : Ambient n),
      spatialCoords (a • u + b • v) = a • spatialCoords u + b • spatialCoords v :=
    fun _ _ _ _ ↦ by ext i; simp
  ext x
  simp only [mem_image, mem_geodesicSegment_euclidean_iff, segment_eq_image,
    euclideanCoordEquiv_apply]
  refine ⟨fun ⟨_, ⟨t, ht, hrv⟩, hrx⟩ ↦ ⟨t, ht, by rw [← hrx, ← hrv, hlin]⟩, ?_⟩
  rintro ⟨t, ht, rfl⟩
  refine ⟨⟨(1 - t) • p.val + t • q.val, by
      simp [mem_modelSet_euclidean, p.last_val_euclidean, q.last_val_euclidean]⟩,
    ⟨t, ht, rfl⟩, hlin _ _ _ _⟩

/-- In spherical geometry, `geodesicSegment` corresponds under `sphereSpaceEquiv` to
`SpaceForm.sphereGeodesicSegment`. -/
theorem mem_geodesicSegment_spherical_iff {n : ℕ} {p q r : ModelSpace .spherical n} :
    r ∈ geodesicSegment p q ↔
      sphereSpaceEquiv n r ∈
        SpaceForm.sphereGeodesicSegment (sphereSpaceEquiv n p) (sphereSpaceEquiv n q) := by
  simp [SpaceForm.mem_sphereGeodesicSegment]

/-- Image of a spherical `geodesicSegment` under `sphereSpaceEquiv`. -/
theorem image_sphereSpaceEquiv_geodesicSegment {n : ℕ} (p q : ModelSpace .spherical n) :
    sphereSpaceEquiv n '' geodesicSegment p q =
      SpaceForm.sphereGeodesicSegment (sphereSpaceEquiv n p) (sphereSpaceEquiv n q) := by
  ext z; simp only [mem_image]
  refine ⟨fun ⟨r, hr, hrz⟩ ↦ hrz ▸ mem_geodesicSegment_spherical_iff.mp hr, fun hz ↦ ?_⟩
  refine ⟨(sphereSpaceEquiv n).symm z, ?_, (sphereSpaceEquiv n).apply_symm_apply z⟩
  rwa [mem_geodesicSegment_spherical_iff, (sphereSpaceEquiv n).apply_symm_apply]

private lemma ambient_eq_iff_last_and_spatialCoords {n : ℕ} {u v : Ambient n} :
    u = v ↔ u (Fin.last n) = v (Fin.last n) ∧ spatialCoords u = spatialCoords v := by
  refine ⟨fun h ↦ ⟨by rw [h], by rw [h]⟩, fun ⟨hlast, hsp⟩ ↦ ?_⟩
  ext i
  exact Fin.lastCases hlast
    (fun k ↦ by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x k) hsp) i

/-- In hyperbolic geometry, `geodesicSegment` corresponds under `hyperbolicSpaceEquiv` to
`SpaceForm.hyperbolicGeodesicSegment`. -/
theorem mem_geodesicSegment_hyperbolic_iff {n : ℕ} {p q r : ModelSpace .hyperbolic n} :
    r ∈ geodesicSegment p q ↔
      hyperbolicSpaceEquiv n r ∈ SpaceForm.hyperbolicGeodesicSegment
        (hyperbolicSpaceEquiv n p) (hyperbolicSpaceEquiv n q) := by
  rw [mem_geodesicSegment, SpaceForm.mem_hyperbolicGeodesicSegment]
  simp only [coe_toHyperboloid_hyperbolicSpaceEquiv_apply, Prod.smul_mk, Prod.mk_add_mk,
    Prod.mk.injEq, smul_eq_mul]
  refine exists₂_congr fun a b ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [ambient_eq_iff_last_and_spatialCoords]
  have hsp : spatialCoords (a • p.val + b • q.val) =
      a • spatialCoords p.val + b • spatialCoords q.val := by ext i; simp
  simp [hsp]

/-- Image of a hyperbolic `geodesicSegment` under `hyperbolicSpaceEquiv`. -/
theorem image_hyperbolicSpaceEquiv_geodesicSegment {n : ℕ} (p q : ModelSpace .hyperbolic n) :
    hyperbolicSpaceEquiv n '' geodesicSegment p q = SpaceForm.hyperbolicGeodesicSegment
      (hyperbolicSpaceEquiv n p) (hyperbolicSpaceEquiv n q) := by
  ext z; simp only [mem_image]
  refine ⟨fun ⟨r, hr, hrz⟩ ↦ hrz ▸ mem_geodesicSegment_hyperbolic_iff.mp hr, fun hz ↦ ?_⟩
  refine ⟨(hyperbolicSpaceEquiv n).symm z, ?_, (hyperbolicSpaceEquiv n).apply_symm_apply z⟩
  rwa [mem_geodesicSegment_hyperbolic_iff, (hyperbolicSpaceEquiv n).apply_symm_apply]

/-- A subset `D` of `ModelSpace G n` is geodesically convex if every geodesic segment between two
points of `D` lies in `D`. -/
def IsModelConvex {G : GeometryKind} {n : ℕ} (D : Set (ModelSpace G n)) : Prop :=
  ∀ p ∈ D, ∀ q ∈ D, geodesicSegment p q ⊆ D

theorem isModelConvex_def {G : GeometryKind} {n : ℕ} (D : Set (ModelSpace G n)) :
    IsModelConvex D ↔ ∀ p ∈ D, ∀ q ∈ D, geodesicSegment p q ⊆ D := by rfl

theorem isModelConvex_iff {G : GeometryKind} {n : ℕ} {D : Set (ModelSpace G n)} :
    IsModelConvex D ↔ ∀ p ∈ D, ∀ q ∈ D, geodesicSegment p q ⊆ D := by rfl

@[simp] theorem isModelConvex_empty (G : GeometryKind) (n : ℕ) :
    IsModelConvex (∅ : Set (ModelSpace G n)) := by
  intro _ hp; exact False.elim hp

@[simp] theorem isModelConvex_univ (G : GeometryKind) (n : ℕ) :
    IsModelConvex (Set.univ : Set (ModelSpace G n)) := by
  intro _ _ _ _ _ _; exact mem_univ _

@[simp] theorem isModelConvex_singleton {G : GeometryKind} {n : ℕ} (p : ModelSpace G n) :
    IsModelConvex ({p} : Set (ModelSpace G n)) := by
  intro x hx y hy
  rw [mem_singleton_iff.mp hx, mem_singleton_iff.mp hy, geodesicSegment_same]

/-- Intersection of two geodesically convex sets is geodesically convex. -/
theorem isModelConvex_inter {G : GeometryKind} {n : ℕ} {D₁ D₂ : Set (ModelSpace G n)}
    (h₁ : IsModelConvex D₁) (h₂ : IsModelConvex D₂) : IsModelConvex (D₁ ∩ D₂) := by
  exact fun p hp q hq _ hr ↦ ⟨h₁ p hp.1 q hq.1 hr, h₂ p hp.2 q hq.2 hr⟩

/-- Arbitrary `sInter` of geodesically convex sets is geodesically convex. -/
theorem isModelConvex_sInter {G : GeometryKind} {n : ℕ} {S : Set (Set (ModelSpace G n))}
    (hS : ∀ D ∈ S, IsModelConvex D) : IsModelConvex (⋂₀ S) := by
  exact fun p hp q hq _ hr D hDS ↦ hS D hDS p (hp D hDS) q (hq D hDS) hr

/-- Arbitrary indexed intersection `iInter` of geodesically convex sets is geodesically convex. -/
theorem isModelConvex_iInter {G : GeometryKind} {n : ℕ} {ι : Sort*}
    {D : ι → Set (ModelSpace G n)} (hD : ∀ i, IsModelConvex (D i)) :
    IsModelConvex (⋂ i, D i) := by
  intro p hp q hq r hr
  rw [mem_iInter] at hp hq ⊢
  exact fun i ↦ hD i p (hp i) q (hq i) hr

/-- In Euclidean geometry, `IsModelConvex D` is equivalent to `Convex ℝ (ModelSpace.val '' D)`. -/
theorem isModelConvex_euclidean_iff_val {n : ℕ} {D : Set (ModelSpace .euclidean n)} :
    IsModelConvex D ↔ Convex ℝ (ModelSpace.val '' D) := by
  rw [isModelConvex_iff, convex_iff_segment_subset]
  constructor
  · rintro h _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ v hv
    rcases image_val_geodesicSegment_euclidean p q ▸ hv with ⟨r, hr, rfl⟩
    exact ⟨r, h p hp q hq hr, rfl⟩
  · intro h p hp q hq r hr
    rcases h (mem_image_of_mem _ hp) (mem_image_of_mem _ hq)
        (mem_geodesicSegment_euclidean_iff.mp hr) with ⟨r', hr'D, hr'eq⟩
    rwa [← ModelSpace.ext hr'eq]

/-- In Euclidean geometry, `IsModelConvex D` is equivalent to
`Convex ℝ (euclideanCoordEquiv n '' D)`. -/
theorem isModelConvex_euclidean_iff {n : ℕ} {D : Set (ModelSpace .euclidean n)} :
    IsModelConvex D ↔ Convex ℝ (euclideanCoordEquiv n '' D) := by
  rw [isModelConvex_iff, convex_iff_segment_subset]
  constructor
  · rintro h _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ x hx
    rcases image_euclideanCoordEquiv_geodesicSegment p q ▸ hx with ⟨r, hr, rfl⟩
    exact ⟨r, h p hp q hq hr, rfl⟩
  · intro h p hp q hq r hr
    have hx : euclideanCoordEquiv n r ∈
        segment ℝ (euclideanCoordEquiv n p) (euclideanCoordEquiv n q) := by
      rw [← image_euclideanCoordEquiv_geodesicSegment]; exact mem_image_of_mem _ hr
    rcases h (mem_image_of_mem _ hp) (mem_image_of_mem _ hq) hx with ⟨r', hr'D, hr'eq⟩
    rwa [← (euclideanCoordEquiv n).injective hr'eq]

/-- In spherical geometry, `IsModelConvex D` is equivalent to
`SpaceForm.IsSphereConvex (sphereSpaceEquiv n '' D)`. -/
theorem isModelConvex_spherical_iff {n : ℕ} {D : Set (ModelSpace .spherical n)} :
    IsModelConvex D ↔ SpaceForm.IsSphereConvex (sphereSpaceEquiv n '' D) := by
  rw [isModelConvex_iff, SpaceForm.isSphereConvex_iff]
  constructor
  · rintro h _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ z hz
    rcases image_sphereSpaceEquiv_geodesicSegment p q ▸ hz with ⟨r, hr, rfl⟩
    exact ⟨r, h p hp q hq hr, rfl⟩
  · intro h p hp q hq r hr
    rcases h _ (mem_image_of_mem _ hp) _ (mem_image_of_mem _ hq)
        (mem_geodesicSegment_spherical_iff.mp hr) with ⟨r', hr'D, hr'eq⟩
    rwa [← (sphereSpaceEquiv n).injective hr'eq]

/-- In hyperbolic geometry, `IsModelConvex D` is equivalent to
`SpaceForm.IsHyperbolicConvex (hyperbolicSpaceEquiv n '' D)`. -/
theorem isModelConvex_hyperbolic_iff {n : ℕ} {D : Set (ModelSpace .hyperbolic n)} :
    IsModelConvex D ↔ SpaceForm.IsHyperbolicConvex (hyperbolicSpaceEquiv n '' D) := by
  rw [isModelConvex_iff, SpaceForm.isHyperbolicConvex_iff]
  constructor
  · rintro h _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ z hz
    rcases image_hyperbolicSpaceEquiv_geodesicSegment p q ▸ hz with ⟨r, hr, rfl⟩
    exact ⟨r, h p hp q hq hr, rfl⟩
  · intro h p hp q hq r hr
    rcases h _ (mem_image_of_mem _ hp) _ (mem_image_of_mem _ hq)
        (mem_geodesicSegment_hyperbolic_iff.mp hr) with ⟨r', hr'D, hr'eq⟩
    rwa [← (hyperbolicSpaceEquiv n).injective hr'eq]

/-- The geodesic convex hull of a subset `M ⊆ ModelSpace G n`, defined as the intersection of all
geodesically convex supersets of `M`. -/
def geodesicConvexHull {G : GeometryKind} {n : ℕ} (M : Set (ModelSpace G n)) :
    Set (ModelSpace G n) :=
  ⋂ (D : Set (ModelSpace G n)) (_ : M ⊆ D) (_ : IsModelConvex D), D

theorem geodesicConvexHull_def {G : GeometryKind} {n : ℕ} (M : Set (ModelSpace G n)) :
    geodesicConvexHull M =
      ⋂ (D : Set (ModelSpace G n)) (_ : M ⊆ D) (_ : IsModelConvex D), D := by rfl

theorem mem_geodesicConvexHull_iff {G : GeometryKind} {n : ℕ} {M : Set (ModelSpace G n)}
    {x : ModelSpace G n} :
    x ∈ geodesicConvexHull M ↔ ∀ D : Set (ModelSpace G n), M ⊆ D → IsModelConvex D → x ∈ D := by
  simp [geodesicConvexHull_def]

/-- Every set is contained in its geodesic convex hull. -/
theorem subset_geodesicConvexHull {G : GeometryKind} {n : ℕ} (M : Set (ModelSpace G n)) :
    M ⊆ geodesicConvexHull M := by
  exact fun _ hx ↦ mem_geodesicConvexHull_iff.mpr fun _ hMD _ ↦ hMD hx

/-- The geodesic convex hull of any set is geodesically convex. -/
theorem isModelConvex_geodesicConvexHull {G : GeometryKind} {n : ℕ} (M : Set (ModelSpace G n)) :
    IsModelConvex (geodesicConvexHull M) := by
  exact isModelConvex_iInter fun _D ↦ isModelConvex_iInter fun _ ↦ isModelConvex_iInter fun hD ↦ hD

/-- Minimality of `geodesicConvexHull M`: any geodesically convex superset `D ⊇ M` contains
`geodesicConvexHull M`. -/
theorem geodesicConvexHull_min {G : GeometryKind} {n : ℕ} {M D : Set (ModelSpace G n)}
    (hMD : M ⊆ D) (hD : IsModelConvex D) : geodesicConvexHull M ⊆ D := by
  exact fun _ hx ↦ mem_geodesicConvexHull_iff.mp hx D hMD hD

/-- Monotonicity of `geodesicConvexHull`. -/
theorem geodesicConvexHull_mono {G : GeometryKind} {n : ℕ} {M₁ M₂ : Set (ModelSpace G n)}
    (h : M₁ ⊆ M₂) : geodesicConvexHull M₁ ⊆ geodesicConvexHull M₂ := by
  exact geodesicConvexHull_min (h.trans (subset_geodesicConvexHull M₂))
    (isModelConvex_geodesicConvexHull M₂)

/-- `geodesicConvexHull M = M` whenever `M` is already geodesically convex. -/
theorem geodesicConvexHull_eq_self {G : GeometryKind} {n : ℕ} {M : Set (ModelSpace G n)}
    (hM : IsModelConvex M) : geodesicConvexHull M = M := by
  exact Subset.antisymm (geodesicConvexHull_min Subset.rfl hM) (subset_geodesicConvexHull M)

@[simp] theorem geodesicConvexHull_empty (G : GeometryKind) (n : ℕ) :
    geodesicConvexHull (∅ : Set (ModelSpace G n)) = ∅ := by
  exact geodesicConvexHull_eq_self (isModelConvex_empty G n)

@[simp] theorem geodesicConvexHull_singleton {G : GeometryKind} {n : ℕ} (p : ModelSpace G n) :
    geodesicConvexHull ({p} : Set (ModelSpace G n)) = {p} := by
  exact geodesicConvexHull_eq_self (isModelConvex_singleton p)

@[simp] theorem geodesicConvexHull_idem {G : GeometryKind} {n : ℕ} (M : Set (ModelSpace G n)) :
    geodesicConvexHull (geodesicConvexHull M) = geodesicConvexHull M := by
  exact geodesicConvexHull_eq_self (isModelConvex_geodesicConvexHull M)

private lemma cosh_dist_basePoint_hyperbolic {n : ℕ} (p : ModelSpace .hyperbolic n) :
    Real.cosh (dist p (ModelSpace.basePoint .hyperbolic n)) = p.val (Fin.last n) := by
  rw [ModelSpace.cosh_dist_hyperbolic, ambientBilin_apply]
  have h0 : ∀ i : Fin n,
      (ModelSpace.basePoint .hyperbolic n).val i.castSucc = 0 := fun i ↦ by
    simp [Fin.castSucc_ne_last i]
  rw [Finset.sum_eq_zero fun i _ ↦ by rw [h0 i, mul_zero]]
  simp

private lemma norm_sq_val_hyperbolic {n : ℕ} (p : ModelSpace .hyperbolic n) :
    ‖p.val‖ ^ 2 = 2 * p.val (Fin.last n) ^ 2 - 1 := by
  have hb := p.ambientBilin_val_self_hyperbolic
  have hsp : ∑ i : Fin n, p.val i.castSucc * p.val i.castSucc = ‖spatialCoords p.val‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, pow_two]
  rw [ambientBilin_apply, hsp, deltaSign_hyperbolic] at hb
  rw [norm_sq_ambient_eq]
  linarith

private lemma isModelConvex_last_le_hyperbolic {n : ℕ} (C : ℝ) :
    IsModelConvex {r : ModelSpace .hyperbolic n | r.val (Fin.last n) ≤ C} := by
  intro p hp q hq r hr
  rcases mem_geodesicSegment.mp hr with ⟨a, b, ha, hb, hrv⟩
  change p.val (Fin.last n) ≤ C at hp
  change q.val (Fin.last n) ≤ C at hq
  change r.val (Fin.last n) ≤ C
  have hab : a + b ≤ 1 := by
    have hrr := r.ambientBilin_val_self_hyperbolic
    rw [hrv] at hrr
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      p.ambientBilin_val_self_hyperbolic, q.ambientBilin_val_self_hyperbolic,
      ambientBilin_comm .hyperbolic q.val p.val] at hrr
    have hcs := ModelSpace.ambientBilin_hyperbolic_le_neg_one p q
    nlinarith [mul_nonneg ha hb, sq_nonneg (a + b - 1)]
  have hC0 : 0 ≤ C := le_trans p.last_val_pos_hyperbolic.le hp
  have hlast : r.val (Fin.last n) = a * p.val (Fin.last n) + b * q.val (Fin.last n) := by
    simp [hrv]
  rw [hlast]
  nlinarith

/-- Metric boundedness in `ModelSpace G n` is equivalent to ambient norm boundedness of
`ModelSpace.val '' M` in `Ambient n`. -/
theorem isBounded_iff_isBounded_image_val {G : GeometryKind} {n : ℕ}
    {M : Set (ModelSpace G n)} :
    Bornology.IsBounded M ↔ Bornology.IsBounded (ModelSpace.val '' M) := by
  cases G
  · rw [Metric.isBounded_iff, Metric.isBounded_iff]
    simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, dist_eq_norm,
      ModelSpace.dist_euclidean_eq]
  · refine ⟨fun _ ↦ isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩,
      fun _ ↦ isBounded_of_compactSpace⟩
    rintro _ ⟨p, _, rfl⟩
    exact p.norm_val_spherical.le
  · constructor
    · intro hM
      rcases (isBounded_iff_subset_closedBall (ModelSpace.basePoint .hyperbolic n)).mp hM with
        ⟨R, hR⟩
      set C : ℝ := Real.cosh (max R 0)
      refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (2 * C ^ 2), ?_⟩
      rintro _ ⟨p, hpM, rfl⟩
      have hdist : dist p (ModelSpace.basePoint .hyperbolic n) ≤ max R 0 :=
        (mem_closedBall.mp (hR hpM)).trans (le_max_left R 0)
      have hlast : p.val (Fin.last n) ≤ C := by
        rw [← cosh_dist_basePoint_hyperbolic]
        exact (Real.cosh_le_cosh.mpr (by
          rw [abs_of_nonneg dist_nonneg, abs_of_nonneg (le_max_right R 0)]
          exact hdist))
      have hsq : ‖p.val‖ ^ 2 ≤ 2 * C ^ 2 := by
        rw [norm_sq_val_hyperbolic]
        have hp0 := p.last_val_pos_hyperbolic.le
        nlinarith
      exact Real.le_sqrt_of_sq_le hsq
    · intro hM
      rcases isBounded_iff_forall_norm_le.mp hM with ⟨K, hK⟩
      set C : ℝ := max K 1
      refine (isBounded_iff_subset_closedBall (ModelSpace.basePoint .hyperbolic n)).mpr
        ⟨Real.arcosh C, fun p hpM ↦ ?_⟩
      rw [mem_closedBall]
      have hnorm : ‖p.val‖ ≤ C := (hK p.val (mem_image_of_mem _ hpM)).trans (le_max_left K 1)
      have hlast_sq : p.val (Fin.last n) ^ 2 ≤ C ^ 2 := by
        have h1 : p.val (Fin.last n) ^ 2 ≤ ‖p.val‖ ^ 2 := by
          rw [norm_sq_ambient_eq]; nlinarith [sq_nonneg ‖spatialCoords p.val‖]
        exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
      have hC0 : 0 ≤ C := le_trans zero_le_one (le_max_right K 1)
      have hlast : p.val (Fin.last n) ≤ C :=
        (sq_le_sq₀ p.last_val_pos_hyperbolic.le hC0).mp hlast_sq
      have hcosh : Real.cosh (dist p (ModelSpace.basePoint .hyperbolic n)) ≤
          Real.cosh (Real.arcosh C) := by
        rwa [cosh_dist_basePoint_hyperbolic, Real.cosh_arcosh (le_max_right K 1)]
      have habs := Real.cosh_le_cosh.mp hcosh
      rwa [abs_of_nonneg dist_nonneg,
        abs_of_nonneg (Real.arcosh_nonneg (le_max_right K 1))] at habs

/-- **Boundedness preservation under `geodesicConvexHull`**: if `M ⊆ ModelSpace G n` is bounded,
then `geodesicConvexHull M` is bounded. -/
theorem isBounded_geodesicConvexHull {G : GeometryKind} {n : ℕ} {M : Set (ModelSpace G n)}
    (hM : Bornology.IsBounded M) : Bornology.IsBounded (geodesicConvexHull M) := by
  rw [isBounded_iff_isBounded_image_val] at hM ⊢
  rcases isBounded_iff_forall_norm_le.mp hM with ⟨C, hC⟩
  cases G
  · refine isBounded_iff_forall_norm_le.mpr ⟨max C 0, ?_⟩
    have hconv : IsModelConvex {r : ModelSpace .euclidean n | ‖r.val‖ ≤ max C 0} := by
      intro p hp q hq r hr
      rcases (segment_eq_image ℝ p.val q.val ▸ mem_geodesicSegment_euclidean_iff.mp hr) with
        ⟨t, ⟨ht0, ht1⟩, hrv⟩
      change ‖r.val‖ ≤ max C 0
      rw [← hrv]
      calc ‖(1 - t) • p.val + t • q.val‖
          ≤ ‖(1 - t) • p.val‖ + ‖t • q.val‖ := norm_add_le _ _
        _ = (1 - t) * ‖p.val‖ + t * ‖q.val‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1),
              Real.norm_of_nonneg ht0]
        _ ≤ (1 - t) * max C 0 + t * max C 0 :=
            add_le_add (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr ht1))
              (mul_le_mul_of_nonneg_left hq ht0)
        _ = max C 0 := by ring
    have hsub : geodesicConvexHull M ⊆ {r : ModelSpace .euclidean n | ‖r.val‖ ≤ max C 0} :=
      geodesicConvexHull_min
        (fun p hp ↦ (hC p.val (mem_image_of_mem _ hp)).trans (le_max_left C 0)) hconv
    rintro _ ⟨r, hr, rfl⟩; exact hsub hr
  · refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
    rintro _ ⟨r, _, rfl⟩; exact r.norm_val_spherical.le
  · set B : ℝ := max C 1
    have hsub : geodesicConvexHull M ⊆ {r : ModelSpace .hyperbolic n | r.val (Fin.last n) ≤ B} :=
      geodesicConvexHull_min (fun p hp ↦ by
        have hn : ‖p.val‖ ≤ B := (hC p.val (mem_image_of_mem _ hp)).trans (le_max_left C 1)
        have h1 : p.val (Fin.last n) ^ 2 ≤ B ^ 2 := by
          have hsq : p.val (Fin.last n) ^ 2 ≤ ‖p.val‖ ^ 2 := by
            rw [norm_sq_ambient_eq]; nlinarith [sq_nonneg ‖spatialCoords p.val‖]
          exact hsq.trans (pow_le_pow_left₀ (norm_nonneg _) hn 2)
        exact (sq_le_sq₀ p.last_val_pos_hyperbolic.le (le_trans zero_le_one (le_max_right C 1))).mp
          h1)
        (isModelConvex_last_le_hyperbolic B)
    refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (2 * B ^ 2), ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    refine Real.le_sqrt_of_sq_le ?_
    have hlast : r.val (Fin.last n) ≤ B := hsub hr
    have hlast_sq : r.val (Fin.last n) ^ 2 ≤ B ^ 2 :=
      pow_le_pow_left₀ r.last_val_pos_hyperbolic.le hlast 2
    rw [norm_sq_val_hyperbolic]
    linarith

/-- Uniform strict ambient norm bound on `geodesicConvexHull M` for any bounded set `M`. -/
theorem exists_pos_norm_val_lt_of_isBounded {G : GeometryKind} {n : ℕ} {M : Set (ModelSpace G n)}
    (hM : Bornology.IsBounded M) :
    ∃ K : ℝ, 0 < K ∧ ∀ r ∈ geodesicConvexHull M, ‖r.val‖ < K := by
  rcases isBounded_iff_forall_norm_le.mp
      (isBounded_iff_isBounded_image_val.mp (isBounded_geodesicConvexHull hM)) with ⟨C, hC⟩
  exact ⟨max C 0 + 1, by positivity, fun r hr ↦
    by linarith [hC r.val (mem_image_of_mem _ hr), le_max_left C 0]⟩

/-! ### 2. Ambient Ball Slices and Small-Ball Geodesic Convexity -/

/-- The open ambient ball slice $B_\delta(\mathbf{p}) = \{\mathbf{r} \in \mathbb{X}^n \mid
\|\mathbf{r} - \mathbf{p}\| < \delta\}$. -/
def ambientOpenBall {G : GeometryKind} {n : ℕ} (p : ModelSpace G n) (δ : ℝ) :
    Set (ModelSpace G n) :=
  {r | ‖r.val - p.val‖ < δ}

theorem ambientOpenBall_def {G : GeometryKind} {n : ℕ} (p : ModelSpace G n) (δ : ℝ) :
    ambientOpenBall p δ = {r | ‖r.val - p.val‖ < δ} := by rfl

@[simp, grind =] theorem mem_ambientOpenBall {G : GeometryKind} {n : ℕ} {p : ModelSpace G n}
    {δ : ℝ} {r : ModelSpace G n} :
    r ∈ ambientOpenBall p δ ↔ ‖r.val - p.val‖ < δ := by rfl

/-- The closed ambient ball slice $\{\mathbf{r} \in \mathbb{X}^n \mid
\|\mathbf{r} - \mathbf{p}\| \le \delta\}$. -/
def ambientClosedBall {G : GeometryKind} {n : ℕ} (p : ModelSpace G n) (δ : ℝ) :
    Set (ModelSpace G n) :=
  {r | ‖r.val - p.val‖ ≤ δ}

theorem ambientClosedBall_def {G : GeometryKind} {n : ℕ} (p : ModelSpace G n) (δ : ℝ) :
    ambientClosedBall p δ = {r | ‖r.val - p.val‖ ≤ δ} := by rfl

@[simp, grind =] theorem mem_ambientClosedBall {G : GeometryKind} {n : ℕ} {p : ModelSpace G n}
    {δ : ℝ} {r : ModelSpace G n} :
    r ∈ ambientClosedBall p δ ↔ ‖r.val - p.val‖ ≤ δ := by rfl

/-- Center membership in `ambientOpenBall` for `0 < δ`. -/
theorem self_mem_ambientOpenBall {G : GeometryKind} {n : ℕ} (p : ModelSpace G n) {δ : ℝ}
    (hδ : 0 < δ) : p ∈ ambientOpenBall p δ := by
  simpa [mem_ambientOpenBall] using hδ

/-- Center membership in `ambientClosedBall` for `0 ≤ δ`. -/
theorem self_mem_ambientClosedBall {G : GeometryKind} {n : ℕ} (p : ModelSpace G n) {δ : ℝ}
    (hδ : 0 ≤ δ) : p ∈ ambientClosedBall p δ := by
  simpa [mem_ambientClosedBall] using hδ

/-- Inclusion `ambientOpenBall p δ ⊆ ambientClosedBall p δ`. -/
theorem ambientOpenBall_subset_ambientClosedBall {G : GeometryKind} {n : ℕ} (p : ModelSpace G n)
    (δ : ℝ) : ambientOpenBall p δ ⊆ ambientClosedBall p δ := by
  intro _ hr; exact mem_ambientClosedBall.mpr (le_of_lt (mem_ambientOpenBall.mp hr))

/-- Monotonicity of `ambientOpenBall` in the radius. -/
theorem ambientOpenBall_mono {G : GeometryKind} {n : ℕ} (p : ModelSpace G n) {δ₁ δ₂ : ℝ}
    (h : δ₁ ≤ δ₂) : ambientOpenBall p δ₁ ⊆ ambientOpenBall p δ₂ := by
  intro _ hr; exact mem_ambientOpenBall.mpr (lt_of_lt_of_le (mem_ambientOpenBall.mp hr) h)

/-- Monotonicity of `ambientClosedBall` in the radius. -/
theorem ambientClosedBall_mono {G : GeometryKind} {n : ℕ} (p : ModelSpace G n) {δ₁ δ₂ : ℝ}
    (h : δ₁ ≤ δ₂) : ambientClosedBall p δ₁ ⊆ ambientClosedBall p δ₂ := by
  intro _ hr; exact mem_ambientClosedBall.mpr (le_trans (mem_ambientClosedBall.mp hr) h)

/-- `ambientOpenBall p δ` is open in `ModelSpace G n`. -/
theorem isOpen_ambientOpenBall {G : GeometryKind} {n : ℕ} (p : ModelSpace G n) (δ : ℝ) :
    IsOpen (ambientOpenBall p δ) := by
  exact isOpen_lt (continuous_norm.comp (ModelSpace.continuous_val.sub continuous_const))
    continuous_const

/-- `ambientClosedBall p δ` is closed in `ModelSpace G n`. -/
theorem isClosed_ambientClosedBall {G : GeometryKind} {n : ℕ} (p : ModelSpace G n) (δ : ℝ) :
    IsClosed (ambientClosedBall p δ) := by
  exact isClosed_le (continuous_norm.comp (ModelSpace.continuous_val.sub continuous_const))
    continuous_const

/-- Closure of `ambientOpenBall p δ` is contained in `ambientClosedBall p δ`. -/
theorem closure_ambientOpenBall_subset_ambientClosedBall {G : GeometryKind} {n : ℕ}
    (p : ModelSpace G n) (δ : ℝ) :
    closure (ambientOpenBall p δ) ⊆ ambientClosedBall p δ := by
  exact closure_minimal (ambientOpenBall_subset_ambientClosedBall p δ)
    (isClosed_ambientClosedBall p δ)

/-- Ambient diameter bound on `ambientOpenBall p δ`: any two points in `ambientOpenBall p δ` have
ambient distance strictly less than `2 * δ`. -/
theorem norm_sub_lt_two_mul_of_mem_ambientOpenBall {G : GeometryKind} {n : ℕ}
    {p : ModelSpace G n} {δ : ℝ} {q r : ModelSpace G n}
    (hq : q ∈ ambientOpenBall p δ) (hr : r ∈ ambientOpenBall p δ) :
    ‖q.val - r.val‖ < 2 * δ := by
  calc ‖q.val - r.val‖
      = ‖(q.val - p.val) - (r.val - p.val)‖ := by congr 1; abel
    _ ≤ ‖q.val - p.val‖ + ‖r.val - p.val‖ := norm_sub_le _ _
    _ < 2 * δ := by linarith [mem_ambientOpenBall.mp hq, mem_ambientOpenBall.mp hr]

/-- Ambient diameter bound on `ambientClosedBall p δ`: any two points in `ambientClosedBall p δ`
have ambient distance at most `2 * δ`. -/
theorem norm_sub_le_two_mul_of_mem_ambientClosedBall {G : GeometryKind} {n : ℕ}
    {p : ModelSpace G n} {δ : ℝ} {q r : ModelSpace G n}
    (hq : q ∈ ambientClosedBall p δ) (hr : r ∈ ambientClosedBall p δ) :
    ‖q.val - r.val‖ ≤ 2 * δ := by
  calc ‖q.val - r.val‖
      = ‖(q.val - p.val) - (r.val - p.val)‖ := by congr 1; abel
    _ ≤ ‖q.val - p.val‖ + ‖r.val - p.val‖ := norm_sub_le _ _
    _ ≤ 2 * δ := by linarith [mem_ambientClosedBall.mp hq, mem_ambientClosedBall.mp hr]

/-- Every `ambientClosedBall p δ` is bounded in `ModelSpace G n`. -/
theorem isBounded_ambientClosedBall {G : GeometryKind} {n : ℕ} (p : ModelSpace G n) (δ : ℝ) :
    Bornology.IsBounded (ambientClosedBall p δ) := by
  rw [isBounded_iff_isBounded_image_val]
  refine isBounded_iff_forall_norm_le.mpr ⟨‖p.val‖ + max δ 0, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  calc ‖r.val‖
      = ‖p.val + (r.val - p.val)‖ := by congr 1; abel
    _ ≤ ‖p.val‖ + ‖r.val - p.val‖ := norm_add_le _ _
    _ ≤ ‖p.val‖ + max δ 0 := by linarith [mem_ambientClosedBall.mp hr, le_max_left δ 0]

/-- Every `ambientClosedBall p δ` is compact in `ModelSpace G n`. -/
theorem isCompact_ambientClosedBall {G : GeometryKind} {n : ℕ} (p : ModelSpace G n) (δ : ℝ) :
    IsCompact (ambientClosedBall p δ) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_ambientClosedBall p δ)
    (isBounded_ambientClosedBall p δ)

/-- In Euclidean geometry, `ambientOpenBall p δ` is convex for every `δ : ℝ`. -/
theorem isModelConvex_ambientOpenBall_euclidean {n : ℕ} (p : ModelSpace .euclidean n) (δ : ℝ) :
    IsModelConvex (ambientOpenBall p δ) := by
  intro x hx y hy z hz
  rcases (segment_eq_image ℝ x.val y.val ▸ mem_geodesicSegment_euclidean_iff.mp hz) with
    ⟨t, ⟨ht0, ht1⟩, hzv⟩
  by_cases hδ : 0 < δ
  · rw [mem_ambientOpenBall, ← hzv]
    have heq : (1 - t) • x.val + t • y.val - p.val =
        (1 - t) • (x.val - p.val) + t • (y.val - p.val) := by module
    rw [heq]
    calc ‖(1 - t) • (x.val - p.val) + t • (y.val - p.val)‖
        ≤ ‖(1 - t) • (x.val - p.val)‖ + ‖t • (y.val - p.val)‖ := norm_add_le _ _
      _ = (1 - t) * ‖x.val - p.val‖ + t * ‖y.val - p.val‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1),
            Real.norm_of_nonneg ht0]
      _ < δ := by
          rcases eq_or_lt_of_le ht0 with rfl | htpos
          · simp [mem_ambientOpenBall.mp hx]
          · nlinarith [mem_ambientOpenBall.mp hx, mem_ambientOpenBall.mp hy]
  · exact False.elim (hδ (lt_of_le_of_lt (norm_nonneg _) hx))

/-- In Euclidean geometry, `ambientClosedBall p δ` is convex for every `δ : ℝ`. -/
theorem isModelConvex_ambientClosedBall_euclidean {n : ℕ} (p : ModelSpace .euclidean n) (δ : ℝ) :
    IsModelConvex (ambientClosedBall p δ) := by
  intro x hx y hy z hz
  rcases (segment_eq_image ℝ x.val y.val ▸ mem_geodesicSegment_euclidean_iff.mp hz) with
    ⟨t, ⟨ht0, ht1⟩, hzv⟩
  rw [mem_ambientClosedBall, ← hzv]
  have heq : (1 - t) • x.val + t • y.val - p.val =
      (1 - t) • (x.val - p.val) + t • (y.val - p.val) := by module
  rw [heq]
  calc ‖(1 - t) • (x.val - p.val) + t • (y.val - p.val)‖
      ≤ ‖(1 - t) • (x.val - p.val)‖ + ‖t • (y.val - p.val)‖ := norm_add_le _ _
    _ = (1 - t) * ‖x.val - p.val‖ + t * ‖y.val - p.val‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1),
          Real.norm_of_nonneg ht0]
    _ ≤ (1 - t) * δ + t * δ :=
        add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht1))
          (mul_le_mul_of_nonneg_left hy ht0)
    _ = δ := by ring

private lemma norm_sub_sq_spherical {n : ℕ} (r p : ModelSpace .spherical n) :
    ‖r.val - p.val‖ ^ 2 = 2 - 2 * ⟪r.val, p.val⟫ := by
  rw [norm_sub_sq_real, r.norm_val_spherical, p.norm_val_spherical]
  ring

/-- In spherical geometry, `ambientClosedBall p δ` is geodesically convex whenever
`δ ≤ Real.sqrt 2`. -/
theorem isModelConvex_ambientClosedBall_spherical {n : ℕ} (p : ModelSpace .spherical n) {δ : ℝ}
    (hδ : δ ≤ Real.sqrt 2) : IsModelConvex (ambientClosedBall p δ) := by
  intro x hx y hy z hz
  by_cases hδ0 : 0 ≤ δ
  · have hδ_sq : δ ^ 2 ≤ 2 := by
      have h1 : δ ^ 2 ≤ Real.sqrt 2 ^ 2 := pow_le_pow_left₀ hδ0 hδ 2
      rwa [Real.sq_sqrt (by norm_num)] at h1
    set c : ℝ := 1 - δ ^ 2 / 2
    have hc0 : 0 ≤ c := by dsimp [c]; linarith
    have hxp : c ≤ ⟪x.val, p.val⟫ := by
      have hsq : ‖x.val - p.val‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
      rw [norm_sub_sq_spherical] at hsq; dsimp [c]; linarith
    have hyp : c ≤ ⟪y.val, p.val⟫ := by
      have hsq : ‖y.val - p.val‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
      rw [norm_sub_sq_spherical] at hsq; dsimp [c]; linarith
    rcases mem_geodesicSegment.mp hz with ⟨a, b, ha, hb, hzv⟩
    have hab : 1 ≤ a + b := by
      have htri := norm_add_le (a • x.val) (b • y.val)
      rwa [← hzv, z.norm_val_spherical, norm_smul, norm_smul, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hb, x.norm_val_spherical, y.norm_val_spherical, mul_one, mul_one] at
        htri
    have hzp : c ≤ ⟪z.val, p.val⟫ := by
      rw [hzv, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      nlinarith
    have hsq : ‖z.val - p.val‖ ^ 2 ≤ δ ^ 2 := by
      rw [norm_sub_sq_spherical]; dsimp [c] at hzp; linarith
    exact (sq_le_sq₀ (norm_nonneg _) hδ0).mp hsq
  · exact False.elim (hδ0 (le_trans (norm_nonneg _) hx))

/-- In spherical geometry, `ambientOpenBall p δ` is geodesically convex whenever
`δ ≤ Real.sqrt 2`. -/
theorem isModelConvex_ambientOpenBall_spherical {n : ℕ} (p : ModelSpace .spherical n) {δ : ℝ}
    (hδ : δ ≤ Real.sqrt 2) : IsModelConvex (ambientOpenBall p δ) := by
  intro x hx y hy z hz
  by_cases hδ0 : 0 < δ
  · have hδ_sq : δ ^ 2 ≤ 2 := by
      have h1 : δ ^ 2 ≤ Real.sqrt 2 ^ 2 := pow_le_pow_left₀ hδ0.le hδ 2
      rwa [Real.sq_sqrt (by norm_num)] at h1
    set c : ℝ := 1 - δ ^ 2 / 2
    have hc0 : 0 ≤ c := by dsimp [c]; linarith
    have hxp : c < ⟪x.val, p.val⟫ := by
      have hsq : ‖x.val - p.val‖ ^ 2 < δ ^ 2 :=
        (sq_lt_sq₀ (norm_nonneg _) hδ0.le).mpr hx
      rw [norm_sub_sq_spherical] at hsq; dsimp [c]; linarith
    have hyp : c < ⟪y.val, p.val⟫ := by
      have hsq : ‖y.val - p.val‖ ^ 2 < δ ^ 2 :=
        (sq_lt_sq₀ (norm_nonneg _) hδ0.le).mpr hy
      rw [norm_sub_sq_spherical] at hsq; dsimp [c]; linarith
    rcases mem_geodesicSegment.mp hz with ⟨a, b, ha, hb, hzv⟩
    have hab : 1 ≤ a + b := by
      have htri := norm_add_le (a • x.val) (b • y.val)
      rwa [← hzv, z.norm_val_spherical, norm_smul, norm_smul, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hb, x.norm_val_spherical, y.norm_val_spherical, mul_one, mul_one] at
        htri
    have hzp : c < ⟪z.val, p.val⟫ := by
      rw [hzv, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      rcases eq_or_lt_of_le ha with rfl | hapos
      · have hb1 : 1 ≤ b := by linarith
        nlinarith
      · nlinarith
    have hsq : ‖z.val - p.val‖ ^ 2 < δ ^ 2 := by
      rw [norm_sub_sq_spherical]; dsimp [c] at hzp; linarith
    exact (sq_lt_sq₀ (norm_nonneg _) hδ0.le).mp hsq
  · exact False.elim (hδ0 (lt_of_le_of_lt (norm_nonneg _) hx))

private lemma exists_unit_ortho_spherical {n : ℕ} (hn : 1 ≤ n) (p : ModelSpace .spherical n) :
    ∃ u : Ambient n, ‖u‖ = 1 ∧ ⟪p.val, u⟫ = 0 := by
  have hfin_amb : Module.finrank ℝ (Ambient n) = n + 1 := finrank_euclideanSpace_fin
  have hlt : Module.finrank ℝ (ℝ ∙ p.val) < Module.finrank ℝ (Ambient n) := by
    have heq : Module.finrank ℝ (ℝ ∙ p.val) = 1 := finrank_span_singleton p.val_ne_zero
    omega
  have hne_top : (ℝ ∙ p.val) ≠ ⊤ := fun htop ↦ by
    rw [htop, finrank_top] at hlt; exact lt_irrefl _ hlt
  have hortho_ne_bot : (ℝ ∙ p.val)ᗮ ≠ ⊥ := fun hbot ↦
    hne_top (by rw [← Submodule.orthogonal_orthogonal (ℝ ∙ p.val), hbot,
      Submodule.bot_orthogonal_eq_top])
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hortho_ne_bot with ⟨v, hv_mem, hv_ne⟩
  have hvp : ⟪p.val, v⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv_mem
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le), inv_mul_cancel₀ hvn.ne']
  · rw [real_inner_smul_right, hvp, mul_zero]

private lemma exists_antipodal_witness_spherical {n : ℕ} (hn : 1 ≤ n)
    (p : ModelSpace .spherical n) {δ : ℝ} (hδ_gt : Real.sqrt 2 < δ) :
    ∃ x y q : ModelSpace .spherical n,
      x ∈ ambientOpenBall p δ ∧ y ∈ ambientOpenBall p δ ∧
      q ∈ geodesicSegment x y ∧ ‖q.val - p.val‖ = 2 := by
  rcases exists_unit_ortho_spherical hn p with ⟨u, hu_norm, hpu⟩
  have hδ_pos : 0 < δ := lt_trans (Real.sqrt_pos.mpr (by norm_num)) hδ_gt
  have hδ_sq : 2 < δ ^ 2 := by
    have h1 : Real.sqrt 2 ^ 2 < δ ^ 2 := (sq_lt_sq₀ (Real.sqrt_nonneg 2) hδ_pos.le).mpr hδ_gt
    rwa [Real.sq_sqrt (by norm_num)] at h1
  set c : ℝ := -min (1 / 2) ((δ ^ 2 - 2) / 4)
  have hc_neg : c < 0 := by
    have hmin : 0 < min (1 / 2) ((δ ^ 2 - 2) / 4) := lt_min (by norm_num) (by linarith)
    dsimp [c]; linarith
  have hc_gt : -1 < c := by
    have hle : min (1 / 2) ((δ ^ 2 - 2) / 4) ≤ 1 / 2 := min_le_left _ _
    dsimp [c]; linarith
  set s : ℝ := Real.sqrt (1 - c ^ 2)
  have hs_sq : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith)
  have hx_mem : c • p.val + s • u ∈ modelSet .spherical n := by
    rw [mem_modelSet_spherical_iff_norm]
    have hsq : ‖c • p.val + s • u‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, p.norm_val_spherical, hu_norm,
        real_inner_smul_left, real_inner_smul_right, hpu]
      simp only [Real.norm_eq_abs, mul_one, mul_zero, sq_abs]; linarith
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  have hy_mem : c • p.val - s • u ∈ modelSet .spherical n := by
    rw [mem_modelSet_spherical_iff_norm]
    have hsq : ‖c • p.val - s • u‖ ^ 2 = 1 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, p.norm_val_spherical, hu_norm,
        real_inner_smul_left, real_inner_smul_right, hpu]
      simp only [Real.norm_eq_abs, mul_one, mul_zero, sq_abs]; linarith
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  have hq_mem : -p.val ∈ modelSet .spherical n := by
    rw [mem_modelSet_spherical_iff_norm, norm_neg, p.norm_val_spherical]
  let x : ModelSpace .spherical n := ⟨c • p.val + s • u, hx_mem⟩
  let y : ModelSpace .spherical n := ⟨c • p.val - s • u, hy_mem⟩
  let q : ModelSpace .spherical n := ⟨-p.val, hq_mem⟩
  have h2c : 2 - 2 * c < δ ^ 2 := by
    have hle : min (1 / 2) ((δ ^ 2 - 2) / 4) ≤ (δ ^ 2 - 2) / 4 := min_le_right _ _
    dsimp [c]; linarith
  have hx_ball : x ∈ ambientOpenBall p δ := by
    rw [mem_ambientOpenBall]
    refine (sq_lt_sq₀ (norm_nonneg _) hδ_pos.le).mp ?_
    rw [norm_sub_sq_spherical]
    have hip : ⟪x.val, p.val⟫ = c := by
      change ⟪c • p.val + s • u, p.val⟫ = c
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm p.val u,
        hpu, real_inner_self_eq_norm_sq, p.norm_val_spherical]; ring
    rw [hip]; exact h2c
  have hy_ball : y ∈ ambientOpenBall p δ := by
    rw [mem_ambientOpenBall]
    refine (sq_lt_sq₀ (norm_nonneg _) hδ_pos.le).mp ?_
    rw [norm_sub_sq_spherical]
    have hip : ⟪y.val, p.val⟫ = c := by
      change ⟪c • p.val - s • u, p.val⟫ = c
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm p.val u,
        hpu, real_inner_self_eq_norm_sq, p.norm_val_spherical]; ring
    rw [hip]; exact h2c
  have hq_seg : q ∈ geodesicSegment x y := by
    have ha_pos : 0 < (-2 * c)⁻¹ := inv_pos.mpr (by linarith)
    refine ⟨(-2 * c)⁻¹, (-2 * c)⁻¹, ha_pos.le, ha_pos.le, ?_⟩
    change -p.val = (-2 * c)⁻¹ • (c • p.val + s • u) + (-2 * c)⁻¹ • (c • p.val - s • u)
    rw [← smul_add, show (c • p.val + s • u) + (c • p.val - s • u) = (2 * c) • p.val by module,
      smul_smul, show (-2 * c)⁻¹ * (2 * c) = -1 by field_simp [hc_neg.ne], neg_one_smul]
  have hq_dist : ‖q.val - p.val‖ = 2 := by
    change ‖-p.val - p.val‖ = 2
    rw [show -p.val - p.val = (-2 : ℝ) • p.val by module, norm_smul, p.norm_val_spherical]
    norm_num
  exact ⟨x, y, q, hx_ball, hy_ball, hq_seg, hq_dist⟩

/-- **Sharpness of the $\delta = \sqrt{2}$ threshold on $\mathbb{S}^n$ (open ball)**: for
`1 ≤ n` and `Real.sqrt 2 < δ ≤ 2`, `ambientOpenBall p δ` is not geodesically convex. -/
theorem not_isModelConvex_ambientOpenBall_spherical {n : ℕ} (hn : 1 ≤ n)
    (p : ModelSpace .spherical n) {δ : ℝ} (hδ_gt : Real.sqrt 2 < δ) (hδ_le : δ ≤ 2) :
    ¬ IsModelConvex (ambientOpenBall p δ) := by
  intro hconv
  rcases exists_antipodal_witness_spherical hn p hδ_gt with ⟨x, y, q, hx, hy, hq_seg, hq_norm⟩
  have hq_mem : q ∈ ambientOpenBall p δ := hconv x hx y hy hq_seg
  rw [mem_ambientOpenBall, hq_norm] at hq_mem
  linarith

/-- **Sharpness of the $\delta = \sqrt{2}$ threshold on $\mathbb{S}^n$ (closed ball)**: for
`1 ≤ n` and `Real.sqrt 2 < δ < 2`, `ambientClosedBall p δ` is not geodesically convex. -/
theorem not_isModelConvex_ambientClosedBall_spherical {n : ℕ} (hn : 1 ≤ n)
    (p : ModelSpace .spherical n) {δ : ℝ} (hδ_gt : Real.sqrt 2 < δ) (hδ_lt : δ < 2) :
    ¬ IsModelConvex (ambientClosedBall p δ) := by
  intro hconv
  rcases exists_antipodal_witness_spherical hn p hδ_gt with ⟨x, y, q, hx, hy, hq_seg, hq_norm⟩
  have hq_mem : q ∈ ambientClosedBall p δ :=
    hconv x (ambientOpenBall_subset_ambientClosedBall p δ hx)
      y (ambientOpenBall_subset_ambientClosedBall p δ hy) hq_seg
  rw [mem_ambientClosedBall, hq_norm] at hq_mem
  linarith

private lemma hyperbolic_combo_norm_sub_sq_le {n : ℕ} (p x y z : ModelSpace .hyperbolic n)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ (2 * (‖p.val‖ + 1))⁻¹)
    (hx : ‖x.val - p.val‖ ≤ δ) (hy : ‖y.val - p.val‖ ≤ δ)
    {lam s t : ℝ} (hlam_pos : 0 < lam) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t) (hst : s + t = 1)
    (hzw : z.val = lam • (s • x.val + t • y.val)) :
    ‖z.val - p.val‖ ^ 2 ≤ s * ‖x.val - p.val‖ ^ 2 + t * ‖y.val - p.val‖ ^ 2 := by
  generalize hw_def : s • x.val + t • y.val = w at hzw
  generalize hQ_def : ambientBilin .hyperbolic n (x.val - y.val) (x.val - y.val) = Q
  have hs_eq : s = 1 - t := by linarith
  have hQ_eq : Q = -2 - 2 * ambientBilin .hyperbolic n x.val y.val := by
    rw [← hQ_def]
    simp only [map_sub, LinearMap.sub_apply, x.ambientBilin_val_self_hyperbolic,
      y.ambientBilin_val_self_hyperbolic, ambientBilin_comm .hyperbolic y.val x.val]
    ring
  have hQ_nonneg : 0 ≤ Q := by
    linarith [ModelSpace.ambientBilin_hyperbolic_le_neg_one x y]
  have hQ_le_norm : Q ≤ ‖x.val - y.val‖ ^ 2 := by
    rw [← hQ_def, ambientBilin_apply, norm_sq_ambient_eq, EuclideanSpace.norm_sq_eq,
      deltaSign_hyperbolic]
    have hsum : ∑ i : Fin n, (x.val - y.val) i.castSucc * (x.val - y.val) i.castSucc =
        ∑ i : Fin n, ‖spatialCoords (x.val - y.val) i‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, pow_two]
    rw [hsum]
    nlinarith [sq_nonneg ((x.val - y.val) (Fin.last n))]
  have hww : ambientBilin .hyperbolic n w w = -1 - s * t * Q := by
    rw [← hw_def]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      x.ambientBilin_val_self_hyperbolic, y.ambientBilin_val_self_hyperbolic,
      ambientBilin_comm .hyperbolic y.val x.val]
    rw [hs_eq, hQ_eq]; ring
  have hlam_rel : 1 - lam ^ 2 = lam ^ 2 * (s * t * Q) := by
    have hzz := z.ambientBilin_val_self_hyperbolic
    rw [hzw] at hzz
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hww] at hzz
    linarith
  have hlam_le_one : lam ≤ 1 := by
    have hstQ : 0 ≤ s * t * Q := mul_nonneg (mul_nonneg hs0 ht0) hQ_nonneg
    have hsq : lam ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg lam) hstQ]
    nlinarith
  have hone_sub_lam_nonneg : 0 ≤ 1 - lam := sub_nonneg.mpr hlam_le_one
  have hone_sub_lam_le : 2 * (1 - lam) ≤ s * t * ‖x.val - y.val‖ ^ 2 := by
    have hstQ : 0 ≤ s * t * Q := mul_nonneg (mul_nonneg hs0 ht0) hQ_nonneg
    have h2lam : 2 * lam ^ 2 ≤ 1 + lam := by nlinarith
    have h1 : 2 * (1 - lam) * (1 + lam) ≤ (1 + lam) * (s * t * Q) := by nlinarith
    have h2 : 2 * (1 - lam) ≤ s * t * Q :=
      le_of_mul_le_mul_left (by linarith) (by linarith : 0 < 1 + lam)
    exact h2.trans (mul_le_mul_of_nonneg_left hQ_le_norm (mul_nonneg hs0 ht0))
  have hw_p_eq : w - p.val = s • (x.val - p.val) + t • (y.val - p.val) := by
    conv_lhs => rw [← hw_def, show p.val = (s + t) • p.val by rw [hst, one_smul]]
    module
  have hw_p_sq : ‖w - p.val‖ ^ 2 =
      s * ‖x.val - p.val‖ ^ 2 + t * ‖y.val - p.val‖ ^ 2 - s * t * ‖x.val - y.val‖ ^ 2 := by
    have hsub := norm_sub_sq_real (x.val - p.val) (y.val - p.val)
    rw [show (x.val - p.val) - (y.val - p.val) = x.val - y.val by abel] at hsub
    rw [hw_p_eq, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hs0,
      Real.norm_of_nonneg ht0, real_inner_smul_left, real_inner_smul_right, hsub, hs_eq]
    ring
  have hw_p_norm : ‖w - p.val‖ ≤ δ := by
    rw [hw_p_eq]
    calc ‖s • (x.val - p.val) + t • (y.val - p.val)‖
        ≤ ‖s • (x.val - p.val)‖ + ‖t • (y.val - p.val)‖ := norm_add_le _ _
      _ = s * ‖x.val - p.val‖ + t * ‖y.val - p.val‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hs0, Real.norm_of_nonneg ht0]
      _ ≤ s * δ + t * δ :=
          add_le_add (mul_le_mul_of_nonneg_left hx hs0) (mul_le_mul_of_nonneg_left hy ht0)
      _ = δ := by rw [hs_eq]; ring
  have hw_norm : ‖w‖ ≤ ‖p.val‖ + δ := by
    calc ‖w‖ = ‖p.val + (w - p.val)‖ := by congr 1; abel
      _ ≤ ‖p.val‖ + ‖w - p.val‖ := norm_add_le _ _
      _ ≤ ‖p.val‖ + δ := by linarith
  have hδ_prod : δ * (‖p.val‖ + δ) ≤ 1 / 2 := by
    have hdenom : 0 < 2 * (‖p.val‖ + 1) := by positivity
    have hmul : δ * (2 * (‖p.val‖ + 1)) ≤ 1 := (le_inv_mul_iff₀' hdenom).mp (by simpa using hδ)
    have hδ1 : δ ≤ 1 := by
      have hp_nonneg : 0 ≤ δ * ‖p.val‖ := mul_nonneg hδ0 (norm_nonneg p.val)
      linarith
    have hm2 : δ * (‖p.val‖ + δ) ≤ δ * (‖p.val‖ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hδ0
    linarith
  have hst_xy_le : s * t * ‖x.val - y.val‖ ^ 2 ≤ δ ^ 2 := by
    have hxy_norm : ‖x.val - y.val‖ ≤ 2 * δ := by
      calc ‖x.val - y.val‖ = ‖(x.val - p.val) - (y.val - p.val)‖ := by congr 1; abel
        _ ≤ ‖x.val - p.val‖ + ‖y.val - p.val‖ := norm_sub_le _ _
        _ ≤ 2 * δ := by linarith
    have hxy_sq : ‖x.val - y.val‖ ^ 2 ≤ 4 * δ ^ 2 := by
      calc ‖x.val - y.val‖ ^ 2 ≤ (2 * δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxy_norm 2
        _ = 4 * δ ^ 2 := by ring
    have hst_q : s * t ≤ 1 / 4 := by
      have hsq : 0 ≤ (1 - 2 * t) ^ 2 := sq_nonneg (1 - 2 * t)
      rw [hs_eq]
      linarith [show (1 - 2 * t) ^ 2 = 1 - 4 * ((1 - t) * t) by ring]
    calc s * t * ‖x.val - y.val‖ ^ 2
        ≤ (1 / 4) * (4 * δ ^ 2) :=
          mul_le_mul hst_q hxy_sq (sq_nonneg _) (by positivity)
      _ = δ ^ 2 := by ring
  have hz_sq : ‖z.val - p.val‖ ^ 2 =
      ‖w - p.val‖ ^ 2 - 2 * (1 - lam) * ⟪w - p.val, w⟫ + (1 - lam) ^ 2 * ‖w‖ ^ 2 := by
    rw [show z.val - p.val = (w - p.val) - (1 - lam) • w by rw [hzw]; module,
      norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg hone_sub_lam_nonneg]
    ring
  have hinner_bound : -2 * (1 - lam) * ⟪w - p.val, w⟫ ≤
      (1 / 2) * (s * t * ‖x.val - y.val‖ ^ 2) := by
    have hcs : -⟪w - p.val, w⟫ ≤ ‖w - p.val‖ * ‖w‖ := by
      linarith [(abs_le.mp (abs_real_inner_le_norm (w - p.val) w)).1]
    have hprod : ‖w - p.val‖ * ‖w‖ ≤ 1 / 2 :=
      (mul_le_mul hw_p_norm hw_norm (norm_nonneg _) hδ0).trans hδ_prod
    have h1 : 2 * (1 - lam) * (-⟪w - p.val, w⟫) ≤ 2 * (1 - lam) * (1 / 2) :=
      mul_le_mul_of_nonneg_left (hcs.trans hprod) (by linarith)
    linarith
  have hquad_bound : (1 - lam) ^ 2 * ‖w‖ ^ 2 ≤
      (1 / 4) * (s * t * ‖x.val - y.val‖ ^ 2) := by
    have hw_sq : ‖w‖ ^ 2 ≤ (‖p.val‖ + δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw_norm 2
    have hlam_d : 1 - lam ≤ (1 / 2) * δ ^ 2 := by linarith
    have h1 : (1 - lam) * ‖w‖ ^ 2 ≤ (1 / 2) * (δ * (‖p.val‖ + δ)) ^ 2 := by
      calc (1 - lam) * ‖w‖ ^ 2
          ≤ ((1 / 2) * δ ^ 2) * (‖p.val‖ + δ) ^ 2 :=
            mul_le_mul hlam_d hw_sq (sq_nonneg _) (by positivity)
        _ = (1 / 2) * (δ * (‖p.val‖ + δ)) ^ 2 := by ring
    have hsq_p : (δ * (‖p.val‖ + δ)) ^ 2 ≤ (1 / 2) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hδ0 (by positivity)) hδ_prod 2
    have h3 : (1 - lam) * ‖w‖ ^ 2 ≤ 1 / 8 := by linarith
    have h4 : (1 - lam) * ((1 - lam) * ‖w‖ ^ 2) ≤ (1 - lam) * (1 / 8) :=
      mul_le_mul_of_nonneg_left h3 hone_sub_lam_nonneg
    calc (1 - lam) ^ 2 * ‖w‖ ^ 2
        = (1 - lam) * ((1 - lam) * ‖w‖ ^ 2) := by ring
      _ ≤ (1 - lam) * (1 / 8) := h4
      _ ≤ (1 / 4) * (s * t * ‖x.val - y.val‖ ^ 2) := by
          linarith [mul_nonneg (mul_nonneg hs0 ht0) (sq_nonneg ‖x.val - y.val‖)]
  rw [hz_sq, hw_p_sq]
  linarith [mul_nonneg (mul_nonneg hs0 ht0) (sq_nonneg ‖x.val - y.val‖)]

private lemma hyperbolic_geodesicSegment_norm_sub_sq_le {n : ℕ} (p : ModelSpace .hyperbolic n)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ (2 * (‖p.val‖ + 1))⁻¹)
    {x y z : ModelSpace .hyperbolic n}
    (hx : ‖x.val - p.val‖ ≤ δ) (hy : ‖y.val - p.val‖ ≤ δ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hzv : z.val = a • x.val + b • y.val) :
    ‖z.val - p.val‖ ^ 2 ≤
      (a / (a + b)) * ‖x.val - p.val‖ ^ 2 + (b / (a + b)) * ‖y.val - p.val‖ ^ 2 := by
  have hab_pos : 0 < a + b := by
    by_contra hle; push Not at hle
    exact z.val_ne_zero (by simp [hzv, show a = 0 by linarith, show b = 0 by linarith])
  refine hyperbolic_combo_norm_sub_sq_le p x y z hδ0 hδ hx hy hab_pos
    (div_nonneg ha hab_pos.le) (div_nonneg hb hab_pos.le)
    (by rw [← add_div, div_self hab_pos.ne']) ?_
  rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hab_pos.ne',
    mul_div_cancel₀ _ hab_pos.ne', hzv]

/-- Explicit hyperbolic small-ball convexity (closed ball): `ambientClosedBall p δ` is geodesically
convex whenever `δ ≤ (2 * (‖p.val‖ + 1))⁻¹`. -/
theorem isModelConvex_ambientClosedBall_hyperbolic_of_le {n : ℕ} (p : ModelSpace .hyperbolic n)
    {δ : ℝ} (hδ : δ ≤ (2 * (‖p.val‖ + 1))⁻¹) :
    IsModelConvex (ambientClosedBall p δ) := by
  intro x hx y hy z hz
  by_cases hδ0 : 0 ≤ δ
  · rcases mem_geodesicSegment.mp hz with ⟨a, b, ha, hb, hzv⟩
    have hle := hyperbolic_geodesicSegment_norm_sub_sq_le p hδ0 hδ hx hy ha hb hzv
    have hab_pos : 0 < a + b := by
      by_contra h0; push Not at h0
      exact z.val_ne_zero (by simp [hzv, show a = 0 by linarith, show b = 0 by linarith])
    have hx_sq : ‖x.val - p.val‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
    have hy_sq : ‖y.val - p.val‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
    have hsum : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hab_pos.ne']
    have hz_sq : ‖z.val - p.val‖ ^ 2 ≤ δ ^ 2 := by
      calc ‖z.val - p.val‖ ^ 2
          ≤ (a / (a + b)) * ‖x.val - p.val‖ ^ 2 + (b / (a + b)) * ‖y.val - p.val‖ ^ 2 := hle
        _ ≤ (a / (a + b)) * δ ^ 2 + (b / (a + b)) * δ ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hx_sq (div_nonneg ha hab_pos.le))
              (mul_le_mul_of_nonneg_left hy_sq (div_nonneg hb hab_pos.le))
        _ = δ ^ 2 := by linear_combination δ ^ 2 * hsum
    exact (sq_le_sq₀ (norm_nonneg _) hδ0).mp hz_sq
  · exact False.elim (hδ0 (le_trans (norm_nonneg _) hx))

/-- Explicit hyperbolic small-ball convexity (open ball): `ambientOpenBall p δ` is geodesically
convex whenever `δ ≤ (2 * (‖p.val‖ + 1))⁻¹`. -/
theorem isModelConvex_ambientOpenBall_hyperbolic_of_le {n : ℕ} (p : ModelSpace .hyperbolic n)
    {δ : ℝ} (hδ : δ ≤ (2 * (‖p.val‖ + 1))⁻¹) :
    IsModelConvex (ambientOpenBall p δ) := by
  intro x hx y hy z hz
  by_cases hδ0 : 0 < δ
  · rcases mem_geodesicSegment.mp hz with ⟨a, b, ha, hb, hzv⟩
    have hle := hyperbolic_geodesicSegment_norm_sub_sq_le p hδ0.le hδ hx.le hy.le ha hb hzv
    have hab_pos : 0 < a + b := by
      by_contra h0; push Not at h0
      exact z.val_ne_zero (by simp [hzv, show a = 0 by linarith, show b = 0 by linarith])
    have hx_sq : ‖x.val - p.val‖ ^ 2 < δ ^ 2 := (sq_lt_sq₀ (norm_nonneg _) hδ0.le).mpr hx
    have hy_sq : ‖y.val - p.val‖ ^ 2 < δ ^ 2 := (sq_lt_sq₀ (norm_nonneg _) hδ0.le).mpr hy
    have hsum : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hab_pos.ne']
    have hz_sq : ‖z.val - p.val‖ ^ 2 < δ ^ 2 := by
      have hlt : (a / (a + b)) * ‖x.val - p.val‖ ^ 2 + (b / (a + b)) * ‖y.val - p.val‖ ^ 2 <
          (a / (a + b)) * δ ^ 2 + (b / (a + b)) * δ ^ 2 := by
        rcases eq_or_lt_of_le ha with rfl | hapos
        · have hb_pos : 0 < b := by linarith
          rw [zero_div, zero_add, div_self hb_pos.ne']
          linarith
        · have ha1 : 0 < a / (a + b) := div_pos hapos hab_pos
          have hb0 : 0 ≤ b / (a + b) := div_nonneg hb hab_pos.le
          nlinarith
      calc ‖z.val - p.val‖ ^ 2
          ≤ (a / (a + b)) * ‖x.val - p.val‖ ^ 2 + (b / (a + b)) * ‖y.val - p.val‖ ^ 2 := hle
        _ < (a / (a + b)) * δ ^ 2 + (b / (a + b)) * δ ^ 2 := hlt
        _ = δ ^ 2 := by linear_combination δ ^ 2 * hsum
    exact (sq_lt_sq₀ (norm_nonneg _) hδ0.le).mp hz_sq
  · exact False.elim (hδ0 (lt_of_le_of_lt (norm_nonneg _) hx))

/-- **Hyperbolic small-ball convexity**: for every `p : ModelSpace .hyperbolic n`, all sufficiently
small closed ambient balls around `p` are geodesically convex. -/
theorem exists_pos_isModelConvex_ambientClosedBall_hyperbolic {n : ℕ}
    (p : ModelSpace .hyperbolic n) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → IsModelConvex (ambientClosedBall p δ) := by
  exact ⟨(2 * (‖p.val‖ + 1))⁻¹, by positivity,
    fun _ _ hδ ↦ isModelConvex_ambientClosedBall_hyperbolic_of_le p hδ⟩

/-- **Unified small-ball geodesic convexity**: for every `G : GeometryKind`, `n : ℕ`, and
`p : ModelSpace G n`, there exists `δ₀ > 0` such that both `ambientClosedBall p δ` and
`ambientOpenBall p δ` are geodesically convex for all `0 < δ ≤ δ₀`. -/
theorem exists_pos_isModelConvex_ambientClosedBall {G : GeometryKind} {n : ℕ}
    (p : ModelSpace G n) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ →
      IsModelConvex (ambientClosedBall p δ) ∧ IsModelConvex (ambientOpenBall p δ) := by
  cases G
  · exact ⟨1, zero_lt_one, fun δ _ _ ↦
      ⟨isModelConvex_ambientClosedBall_euclidean p δ,
       isModelConvex_ambientOpenBall_euclidean p δ⟩⟩
  · exact ⟨Real.sqrt 2, Real.sqrt_pos.mpr (by norm_num), fun δ _ hδ ↦
      ⟨isModelConvex_ambientClosedBall_spherical p hδ,
       isModelConvex_ambientOpenBall_spherical p hδ⟩⟩
  · exact ⟨(2 * (‖p.val‖ + 1))⁻¹, by positivity, fun δ _ hδ ↦
      ⟨isModelConvex_ambientClosedBall_hyperbolic_of_le p hδ,
       isModelConvex_ambientOpenBall_hyperbolic_of_le p hδ⟩⟩

/-! ### 3. Bochner Integral Geodesic Convex-Hull Membership -/

/-- Every vector in the nonnegative ambient span `Submodule.span ℝ≥0 (ModelSpace.val '' M)` belongs
to `materialCone G n`. -/
theorem span_nnreal_val_subset_materialCone {G : GeometryKind} {n : ℕ}
    (M : Set (ModelSpace G n)) :
    (Submodule.span ℝ≥0 (ModelSpace.val '' M) : Set (Ambient n)) ⊆ materialCone G n := by
  intro v hv
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨x, _, rfl⟩; exact val_mem_materialCone x
  · exact zero_mem_materialCone G n
  · intro u w _ _ hu hw; exact add_mem_materialCone hu hw
  · intro c u _ hu; exact smul_mem_materialCone c.2 hu

/-- Any nonzero vector in `Submodule.span ℝ≥0 (ModelSpace.val '' M)` projects via
`MaterialVec.toModelSpace` into `geodesicConvexHull M`. -/
theorem toModelSpace_mem_geodesicConvexHull_of_mem_span_nnreal {G : GeometryKind} {n : ℕ}
    {M : Set (ModelSpace G n)} {v : Ambient n}
    (hv_span : v ∈ Submodule.span ℝ≥0 (ModelSpace.val '' M))
    (hv_cone : v ∈ materialCone G n) (hv_ne : v ≠ 0) :
    (MaterialVec.mk v hv_cone).toModelSpace
      (by intro h; exact hv_ne (congrArg MaterialVec.vec h)) ∈ geodesicConvexHull M := by
  revert hv_cone hv_ne
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv_span
  · rintro _ ⟨x, hxM, rfl⟩ hx_cone hx_ne
    have heq : MaterialVec.mk x.val hx_cone = MaterialVec.ofMassPoint 1 zero_le_one x :=
      MaterialVec.ext (by simp)
    have hpt : (MaterialVec.mk x.val hx_cone).toModelSpace
        (by intro h; exact hx_ne (congrArg MaterialVec.vec h)) = x := by
      apply ModelSpace.ext
      rw [MaterialVec.val_toModelSpace, heq, MaterialVec.pointVec_ofMassPoint_of_pos zero_lt_one]
    rw [hpt]; exact subset_geodesicConvexHull M hxM
  · intro _ h0_ne; exact False.elim (h0_ne rfl)
  · intro u w hu_span hw_span ihu ihw huw_cone huw_ne
    by_cases hu0 : u = 0
    · subst hu0
      have hw_cone : w ∈ materialCone G n := by simpa using huw_cone
      have hw_ne : w ≠ 0 := by simpa using huw_ne
      have heq : (MaterialVec.mk (0 + w) huw_cone).toModelSpace
          (by intro h; exact huw_ne (congrArg MaterialVec.vec h)) =
          (MaterialVec.mk w hw_cone).toModelSpace
          (by intro h; exact hw_ne (congrArg MaterialVec.vec h)) := by
        apply ModelSpace.ext; simp only [MaterialVec.val_toModelSpace, zero_add]
      rw [heq]; exact ihw hw_cone hw_ne
    · by_cases hw0 : w = 0
      · subst hw0
        have hu_cone : u ∈ materialCone G n := by simpa using huw_cone
        have hu_ne : u ≠ 0 := by simpa using huw_ne
        have heq : (MaterialVec.mk (u + 0) huw_cone).toModelSpace
            (by intro h; exact huw_ne (congrArg MaterialVec.vec h)) =
            (MaterialVec.mk u hu_cone).toModelSpace
            (by intro h; exact hu_ne (congrArg MaterialVec.vec h)) := by
          apply ModelSpace.ext; simp only [MaterialVec.val_toModelSpace, add_zero]
        rw [heq]; exact ihu hu_cone hu_ne
      · have hu_cone : u ∈ materialCone G n := span_nnreal_val_subset_materialCone M hu_span
        have hw_cone : w ∈ materialCone G n := span_nnreal_val_subset_materialCone M hw_span
        let au : MaterialVec G n := ⟨u, hu_cone⟩
        let aw : MaterialVec G n := ⟨w, hw_cone⟩
        let auw : MaterialVec G n := ⟨u + w, huw_cone⟩
        have hau : au ≠ 0 := fun h ↦ hu0 (congrArg MaterialVec.vec h)
        have haw : aw ≠ 0 := fun h ↦ hw0 (congrArg MaterialVec.vec h)
        have hauw : auw ≠ 0 := fun h ↦ huw_ne (congrArg MaterialVec.vec h)
        refine isModelConvex_geodesicConvexHull M _ (ihu hu_cone hu0) _ (ihw hw_cone hw0) ?_
        rw [mem_geodesicSegment]
        refine ⟨auw.mass⁻¹ * au.mass, auw.mass⁻¹ * aw.mass,
          mul_nonneg (inv_nonneg.mpr auw.mass_nonneg) au.mass_nonneg,
          mul_nonneg (inv_nonneg.mpr auw.mass_nonneg) aw.mass_nonneg, ?_⟩
        rw [MaterialVec.val_toModelSpace, MaterialVec.pointVec_of_ne_zero hauw,
          MaterialVec.val_toModelSpace, MaterialVec.val_toModelSpace]
        change auw.mass⁻¹ • (au.vec + aw.vec) =
          (auw.mass⁻¹ * au.mass) • au.pointVec + (auw.mass⁻¹ * aw.mass) • aw.pointVec
        rw [smul_add, ← smul_smul, ← smul_smul, ← au.vec_eq_mass_smul_pointVec,
          ← aw.vec_eq_mass_smul_pointVec]
  · intro c u hu_span ihu hcu_cone hcu_ne
    have hc_ne : (c : ℝ) ≠ 0 := fun hc0 ↦ hcu_ne (by change (c : ℝ) • u = 0; simp [hc0])
    have hc_pos : 0 < (c : ℝ) := lt_of_le_of_ne c.2 hc_ne.symm
    have hu_ne : u ≠ 0 := fun hu0 ↦ hcu_ne (by simp [hu0])
    have hu_cone : u ∈ materialCone G n := span_nnreal_val_subset_materialCone M hu_span
    have heq : (MaterialVec.mk (c • u) hcu_cone).toModelSpace
        (by intro h; exact hcu_ne (congrArg MaterialVec.vec h)) =
        (MaterialVec.mk u hu_cone).toModelSpace
        (by intro h; exact hu_ne (congrArg MaterialVec.vec h)) := by
      apply ModelSpace.ext
      rw [MaterialVec.val_toModelSpace, MaterialVec.val_toModelSpace]
      have hsc : MaterialVec.mk (c • u) hcu_cone =
          MaterialVec.scaleNonneg (c : ℝ) c.2 (MaterialVec.mk u hu_cone) :=
        MaterialVec.ext ((NNReal.smul_def c u).trans
          (MaterialVec.vec_scaleNonneg (c : ℝ) c.2 ⟨u, hu_cone⟩).symm)
      rw [hsc, MaterialVec.pointVec_scaleNonneg_of_pos hc_pos]
    rw [heq]; exact ihu hu_cone hu_ne

private lemma ae_restrict_of_forall_mem {G : GeometryKind} {n : ℕ}
    (μ : Measure (ModelSpace G n)) {M : Set (ModelSpace G n)}
    {P : ModelSpace G n → Prop} (hmeas : MeasurableSet {x | ¬ P x})
    (hM : ∀ x ∈ M, P x) : ∀ᵐ x ∂μ.restrict M, P x := by
  rw [ae_iff, Measure.restrict_apply hmeas]
  have hemp : {x | ¬ P x} ∩ M = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hnP, hxM⟩ ↦ hnP (hM x hxM)
  rw [hemp, measure_empty]

private lemma ae_nonneg_density_of_integrable {G : GeometryKind} {n : ℕ}
    (μ : Measure (ModelSpace G n)) {M : Set (ModelSpace G n)} {ρ : ModelSpace G n → ℝ}
    (hρ : ∀ x ∈ M, 0 ≤ ρ x)
    (hint : Integrable (fun x : ModelSpace G n ↦ ρ x • x.val) (μ.restrict M)) :
    ∀ᵐ x ∂μ.restrict M, 0 ≤ ρ x := by
  set ν : Measure (ModelSpace G n) := μ.restrict M
  have hρ_eq : ρ = fun x : ModelSpace G n ↦ ⟪ρ x • x.val, x.val⟫ / ‖x.val‖ ^ 2 := by
    ext x
    have hne : ‖x.val‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr x.val_ne_zero)
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, mul_div_assoc, div_self hne, mul_one]
  have hρ_aem : AEMeasurable ρ ν := by
    rw [hρ_eq]
    have hval : AEStronglyMeasurable (ModelSpace.val : ModelSpace G n → Ambient n) ν :=
      ModelSpace.continuous_val.aestronglyMeasurable
    have hin : AEStronglyMeasurable (fun x : ModelSpace G n ↦ ⟪ρ x • x.val, x.val⟫) ν :=
      continuous_inner.comp_aestronglyMeasurable (hint.aestronglyMeasurable.prodMk hval)
    exact hin.aemeasurable.div (hval.norm.pow 2).aemeasurable
  set g : ModelSpace G n → ℝ := hρ_aem.mk ρ
  have hg_meas : Measurable g := hρ_aem.measurable_mk
  have hρ_ae : ρ =ᵐ[ν] g := hρ_aem.ae_eq_mk
  set N : Set (ModelSpace G n) := toMeasurable ν {x | ρ x ≠ g x}
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable ν _
  have hN_null : ν N = 0 := (measure_toMeasurable _).trans (ae_iff.mp hρ_ae)
  have hsub_N : {x | ρ x ≠ g x} ⊆ N := subset_toMeasurable ν _
  have hae_P : ∀ᵐ x ∂ν, g x < 0 → x ∈ N := by
    refine ae_restrict_of_forall_mem μ ?_ fun x hxM hg_neg ↦ ?_
    · rw [show {x : ModelSpace G n | ¬ (g x < 0 → x ∈ N)} = {x | g x < 0} \ N by
        ext x; simp [not_imp]]
      exact (measurableSet_lt hg_meas measurable_const).diff hN_meas
    · by_contra hxN
      have heq : ρ x = g x := by by_contra hne; exact hxN (hsub_N hne)
      linarith [hρ x hxM]
  have hae_notN : ∀ᵐ x ∂ν, x ∉ N := by rw [ae_iff]; simpa using hN_null
  filter_upwards [hρ_ae, hae_P, hae_notN] with x hxg hP hxN
  rw [hxg]; by_contra hlt; push Not at hlt; exact hxN (hP hlt)

private lemma setIntegral_mem_span_real {G : GeometryKind} {n : ℕ}
    (μ : Measure (ModelSpace G n)) (M : Set (ModelSpace G n)) (ρ : ModelSpace G n → ℝ) :
    (∫ x in M, ρ x • x.val ∂μ) ∈ Submodule.span ℝ (ModelSpace.val '' M) := by
  set W : Submodule ℝ (Ambient n) := Submodule.span ℝ (ModelSpace.val '' M)
  by_cases hint : Integrable (fun x : ModelSpace G n ↦ ρ x • x.val) (μ.restrict M)
  · set P : Ambient n →L[ℝ] Ambient n :=
      ContinuousLinearMap.id ℝ (Ambient n) - W.subtypeL.comp W.orthogonalProjectionOnto
    have hW_closed : IsClosed ((ModelSpace.val : ModelSpace G n → Ambient n) ⁻¹' W) :=
      W.isClosed_of_finiteDimensional.preimage ModelSpace.continuous_val
    have hae_W : ∀ᵐ x ∂μ.restrict M, x.val ∈ W :=
      ae_restrict_of_forall_mem μ hW_closed.isOpen_compl.measurableSet fun x hxM ↦
        Submodule.subset_span (mem_image_of_mem _ hxM)
    have hae_zero : (fun x : ModelSpace G n ↦ P (ρ x • x.val)) =ᵐ[μ.restrict M]
        fun _ ↦ (0 : Ambient n) := by
      filter_upwards [hae_W] with x hxW
      have hsmul : ρ x • x.val ∈ W := W.smul_mem (ρ x) hxW
      change ρ x • x.val - (W.orthogonalProjectionOnto (ρ x • x.val) : Ambient n) = 0
      rw [W.orthogonalProjectionOnto_mem_subspace_eq_self ⟨ρ x • x.val, hsmul⟩, sub_self]
    have hPv : P (∫ x in M, ρ x • x.val ∂μ) = 0 := by
      rw [← P.integral_comp_comm hint, integral_congr_ae hae_zero, integral_zero]
    change (∫ x in M, ρ x • x.val ∂μ) -
      (W.orthogonalProjectionOnto (∫ x in M, ρ x • x.val ∂μ) : Ambient n) = 0 at hPv
    rw [sub_eq_zero.mp hPv]
    exact (W.orthogonalProjectionOnto _).2
  · rw [integral_undef hint]; exact W.zero_mem

private lemma nonempty_interior_cone_in_span {n : ℕ} (s : Set (Ambient n)) :
    (interior {w : Submodule.span ℝ s | (w : Ambient n) ∈ Submodule.span ℝ≥0 s}).Nonempty := by
  classical
  set W : Submodule ℝ (Ambient n) := Submodule.span ℝ s
  rcases exists_linearIndependent ℝ s with ⟨b, hbs, hb_span, hb_li⟩
  let bW : b → W := fun i ↦ ⟨i.1, Submodule.subset_span (hbs i.2)⟩
  have hbW_li : LinearIndependent ℝ bW :=
    LinearIndependent.of_comp W.subtype (show LinearIndependent ℝ (W.subtype ∘ bW) from hb_li)
  have hbW_span : ⊤ ≤ Submodule.span ℝ (Set.range bW) := by
    intro w _
    have hmap : Submodule.map W.subtype (Submodule.span ℝ (Set.range bW)) = W := by
      rw [Submodule.map_span, ← Set.range_comp]
      have hrange : Set.range (W.subtype ∘ bW) = b := by
        ext x; exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
      rw [hrange, hb_span]
    have hw_map : (w : Ambient n) ∈
        Submodule.map W.subtype (Submodule.span ℝ (Set.range bW)) := hmap.symm ▸ w.2
    rcases Submodule.mem_map.mp hw_map with ⟨y, hy, hyw⟩
    rwa [Subtype.ext hyw.symm]
  let B : Module.Basis b ℝ W := Module.Basis.mk hbW_li hbW_span
  have hfin_b : Finite b := Module.Finite.finite_basis B
  let _ : Fintype b := Fintype.ofFinite b
  let e : W ≃L[ℝ] (b → ℝ) := B.equivFun.toContinuousLinearEquiv
  set U : Set W := e ⁻¹' Set.pi Set.univ (fun _ : b ↦ Set.Ioi (0 : ℝ))
  have hU_open : IsOpen U :=
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi).preimage e.continuous
  have hU_sub : U ⊆ {w : W | (w : Ambient n) ∈ Submodule.span ℝ≥0 s} := by
    intro u hu
    have hcoe : (u : Ambient n) = ∑ i : b, (e u i) • (i : Ambient n) := by
      change W.subtype u = _
      conv_lhs => rw [← B.sum_equivFun u, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, Module.Basis.mk_apply]
      rfl
    change (u : Ambient n) ∈ Submodule.span ℝ≥0 s
    rw [hcoe]
    refine sum_mem fun i _ ↦ ?_
    have hi_pos : 0 < e u i := hu i (mem_univ i)
    exact Submodule.smul_mem (Submodule.span ℝ≥0 s) ⟨e u i, hi_pos.le⟩
      (Submodule.subset_span (hbs i.2))
  refine ⟨e.symm (fun _ ↦ 1), interior_maximal hU_sub hU_open ?_⟩
  change ∀ i ∈ Set.univ, (0 : ℝ) < e (e.symm (fun _ ↦ 1)) i
  simp

/-- **Measure-agnostic Bochner cone-span theorem**: for any measure `μ` on `ModelSpace G n`, any
subset `M ⊆ ModelSpace G n`, and any density `ρ : ModelSpace G n → ℝ` with `∀ x ∈ M, 0 ≤ ρ x`,
the Bochner integral `∫ x in M, ρ x • x.val ∂μ` lies in the exact nonnegative ambient cone span
`Submodule.span ℝ≥0 (ModelSpace.val '' M)`. -/
theorem setIntegral_mem_span_nnreal {G : GeometryKind} {n : ℕ}
    (μ : Measure (ModelSpace G n)) (M : Set (ModelSpace G n)) (ρ : ModelSpace G n → ℝ)
    (hρ : ∀ x ∈ M, 0 ≤ ρ x) :
    (∫ x in M, ρ x • x.val ∂μ) ∈ Submodule.span ℝ≥0 (ModelSpace.val '' M) := by
  suffices hmain : ∀ d : ℕ, ∀ M' : Set (ModelSpace G n),
      Module.finrank ℝ (Submodule.span ℝ (ModelSpace.val '' M')) ≤ d →
      (∀ x ∈ M', 0 ≤ ρ x) →
      (∫ x in M', ρ x • x.val ∂μ) ∈ Submodule.span ℝ≥0 (ModelSpace.val '' M') from
    hmain (Module.finrank ℝ (Submodule.span ℝ (ModelSpace.val '' M))) M le_rfl hρ
  intro d
  induction d with
  | zero =>
    intro M' hd0 _
    have hW0 : Submodule.span ℝ (ModelSpace.val '' M') = ⊥ :=
      Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hd0)
    have hvW := setIntegral_mem_span_real μ M' ρ
    rw [hW0, Submodule.mem_bot] at hvW
    rw [hvW]; exact Submodule.zero_mem _
  | succ d ih =>
    intro M' hd_le hρ'
    set s : Set (Ambient n) := ModelSpace.val '' M'
    set W : Submodule ℝ (Ambient n) := Submodule.span ℝ s
    rcases lt_or_eq_of_le hd_le with hd_lt | hd_eq
    · exact ih M' (Nat.lt_succ_iff.mp hd_lt) hρ'
    · by_cases hint : Integrable (fun x : ModelSpace G n ↦ ρ x • x.val) (μ.restrict M')
      · by_contra hv_not_mem
        set v : Ambient n := ∫ x in M', ρ x • x.val ∂μ
        have hvW : v ∈ W := setIntegral_mem_span_real μ M' ρ
        set C_W : Set W := {w : W | (w : Ambient n) ∈ Submodule.span ℝ≥0 s}
        have hCW_add : ∀ {w₁ w₂ : W}, w₁ ∈ C_W → w₂ ∈ C_W → w₁ + w₂ ∈ C_W :=
          fun hw₁ hw₂ ↦ Submodule.add_mem (Submodule.span ℝ≥0 s) hw₁ hw₂
        have hCW_smul : ∀ {t : ℝ}, 0 ≤ t → ∀ {w : W}, w ∈ C_W → t • w ∈ C_W := fun {t} ht {w} hw ↦
          Submodule.smul_mem (Submodule.span ℝ≥0 s) ⟨t, ht⟩ hw
        have hCW_conv : Convex ℝ C_W := fun _ hw₁ _ hw₂ _ _ ha hb _ ↦
          hCW_add (hCW_smul ha hw₁) (hCW_smul hb hw₂)
        rcases nonempty_interior_cone_in_span s with ⟨u₀, hu₀_int⟩
        have hv_not_int : (⟨v, hvW⟩ : W) ∉ interior C_W :=
          fun h ↦ hv_not_mem (show (⟨v, hvW⟩ : W) ∈ C_W from interior_subset h)
        rcases geometric_hahn_banach_open_point hCW_conv.interior isOpen_interior hv_not_int with
          ⟨f, hf⟩
        set ℓ : W →L[ℝ] ℝ := -f
        have hℓ_sep : ∀ u ∈ interior C_W, ℓ ⟨v, hvW⟩ < ℓ u := fun u hu ↦ by
          simpa [ℓ] using neg_lt_neg (hf u hu)
        have hℓ_ne : ℓ ≠ 0 := fun h0 ↦ by have := hℓ_sep u₀ hu₀_int; simp [h0] at this
        have hℓ_v_nonpos : ℓ ⟨v, hvW⟩ ≤ 0 := by
          by_contra hpos; push Not at hpos
          have hr_int : ∀ r : ℝ, 0 < r → r • u₀ ∈ interior C_W := fun r hr ↦ by
            have hsub_r : (fun w : W ↦ r⁻¹ • w) ⁻¹' interior C_W ⊆ C_W := fun w hw ↦ by
              simpa [smul_smul, mul_inv_cancel₀ hr.ne'] using hCW_smul hr.le (interior_subset hw)
            exact interior_maximal hsub_r
              (isOpen_interior.preimage (continuous_const_smul r⁻¹))
              (by
                change r⁻¹ • (r • u₀) ∈ interior C_W
                rwa [smul_smul, inv_mul_cancel₀ hr.ne', one_smul])
          rcases le_or_gt (ℓ u₀) 0 with hu0_le | hu0_gt
          · linarith [hℓ_sep u₀ hu₀_int]
          · set r : ℝ := ℓ ⟨v, hvW⟩ / (2 * ℓ u₀)
            have h1 := hℓ_sep (r • u₀) (hr_int r (div_pos hpos (by positivity)))
            rw [map_smul, smul_eq_mul, show r * ℓ u₀ = ℓ ⟨v, hvW⟩ / 2 by
              dsimp [r]; field_simp [hu0_gt.ne']] at h1
            linarith
        have hℓ_cone_nonneg : ∀ y ∈ C_W, 0 ≤ ℓ y := fun y hy ↦ by
          by_contra hy_neg; push Not at hy_neg
          have htrans_int : ∀ t : ℝ, 0 ≤ t → u₀ + t • y ∈ interior C_W := fun t ht ↦ by
            have hsub_t : (fun w : W ↦ w - t • y) ⁻¹' interior C_W ⊆ C_W := fun w hw ↦ by
              simpa using hCW_add (interior_subset hw) (hCW_smul ht hy)
            exact interior_maximal hsub_t
              (isOpen_interior.preimage (continuous_id'.sub continuous_const))
              (by change (u₀ + t • y) - t • y ∈ interior C_W; simpa using hu₀_int)
          set t : ℝ := (ℓ u₀ - ℓ ⟨v, hvW⟩ + 1) / (-ℓ y)
          have ht_pos : 0 < t := div_pos (by linarith [hℓ_sep u₀ hu₀_int]) (neg_pos.mpr hy_neg)
          have h1 := hℓ_sep (u₀ + t • y) (htrans_int t ht_pos.le)
          have ht_eq : t * ℓ y = -(ℓ u₀ - ℓ ⟨v, hvW⟩ + 1) := by
            have hne : ℓ y ≠ 0 := hy_neg.ne
            dsimp [t]; field_simp [hne]
          rw [map_add, map_smul, smul_eq_mul, ht_eq] at h1
          linarith
        set L : Ambient n →L[ℝ] ℝ := ℓ.comp W.orthogonalProjectionOnto
        have hL_on_W : ∀ (w : Ambient n) (hw : w ∈ W), L w = ℓ ⟨w, hw⟩ := fun w hw ↦ by
          change ℓ (W.orthogonalProjectionOnto w) = ℓ ⟨w, hw⟩
          rw [W.orthogonalProjectionOnto_mem_subspace_eq_self ⟨w, hw⟩]
        have hL_M' : ∀ x ∈ M', 0 ≤ L x.val := fun x hxM' ↦ by
          have hxW : x.val ∈ W := Submodule.subset_span (mem_image_of_mem _ hxM')
          rw [hL_on_W x.val hxW]
          exact hℓ_cone_nonneg ⟨x.val, hxW⟩ (Submodule.subset_span (mem_image_of_mem _ hxM'))
        have hae_ρ : ∀ᵐ x ∂μ.restrict M', 0 ≤ ρ x :=
          ae_nonneg_density_of_integrable μ hρ' hint
        have hae_L : ∀ᵐ x ∂μ.restrict M', 0 ≤ L x.val := by
          refine ae_restrict_of_forall_mem μ ?_ hL_M'
          rw [show {x : ModelSpace G n | ¬ 0 ≤ L x.val} = {x | L x.val < 0} by ext x; simp]
          exact (isOpen_lt (L.continuous.comp ModelSpace.continuous_val)
            continuous_const).measurableSet
        have hae_nonneg : 0 ≤ᵐ[μ.restrict M'] fun x : ModelSpace G n ↦ L (ρ x • x.val) := by
          filter_upwards [hae_ρ, hae_L] with x h1 h2
          change 0 ≤ L (ρ x • x.val); rw [map_smul, smul_eq_mul]; exact mul_nonneg h1 h2
        have hLv_eq : ∫ x in M', L (ρ x • x.val) ∂μ = L v := L.integral_comp_comm hint
        have hLv_nonneg : 0 ≤ L v := hLv_eq ▸ integral_nonneg_of_ae hae_nonneg
        have hLv_nonpos : L v ≤ 0 := by rwa [hL_on_W v hvW]
        have hae_eq_zero :
            (fun x : ModelSpace G n ↦ L (ρ x • x.val)) =ᵐ[μ.restrict M'] 0 :=
          (integral_eq_zero_iff_of_nonneg_ae hae_nonneg (L.integrable_comp hint)).mp (by linarith)
        set Z : Set (ModelSpace G n) := {x | L x.val = 0}
        have hZ_meas : MeasurableSet Z :=
          (isClosed_eq (L.continuous.comp ModelSpace.continuous_val)
            continuous_const).measurableSet
        have hv_eq_M'' : v = ∫ x in M' ∩ Z, ρ x • x.val ∂μ := by
          have hind_ae : (fun x : ModelSpace G n ↦ ρ x • x.val) =ᵐ[μ.restrict M']
              Z.indicator (fun x : ModelSpace G n ↦ ρ x • x.val) := by
            filter_upwards [hae_eq_zero] with x hx0
            by_cases hxZ : x ∈ Z
            · rw [Set.indicator_of_mem hxZ]
            · rw [Set.indicator_of_notMem hxZ]
              change L (ρ x • x.val) = 0 at hx0
              rw [map_smul, smul_eq_mul] at hx0
              simp [(mul_eq_zero.mp hx0).resolve_right hxZ]
          dsimp [v]
          rw [integral_congr_ae hind_ae, setIntegral_indicator hZ_meas]
        have hfin_lt : Module.finrank ℝ (Submodule.span ℝ (ModelSpace.val '' (M' ∩ Z))) ≤ d := by
          have hlt : Submodule.span ℝ (ModelSpace.val '' (M' ∩ Z)) < W := by
            refine lt_of_le_of_ne (Submodule.span_mono (image_mono inter_subset_left)) ?_
            intro heq_W
            have hex : ∃ w : W, ℓ w ≠ 0 := by
              by_contra hall; push Not at hall; exact hℓ_ne (ContinuousLinearMap.ext hall)
            rcases hex with ⟨w₀, hw₀_ne⟩
            have hker : Submodule.span ℝ (ModelSpace.val '' (M' ∩ Z)) ≤
                LinearMap.ker L.toLinearMap := by
              rw [Submodule.span_le]; rintro _ ⟨x, hxMZ, rfl⟩; exact hxMZ.2
            have hw₀_mem : (w₀ : Ambient n) ∈ Submodule.span ℝ (ModelSpace.val '' (M' ∩ Z)) := by
              rw [heq_W]; exact w₀.2
            have hLw₀_zero : L w₀.1 = 0 := hker hw₀_mem
            rw [hL_on_W w₀.1 w₀.2] at hLw₀_zero
            exact hw₀_ne hLw₀_zero
          have hlt_rank := Submodule.finrank_lt_finrank_of_lt hlt
          omega
        have hv_mem'' : v ∈ Submodule.span ℝ≥0 (ModelSpace.val '' (M' ∩ Z)) := by
          rw [hv_eq_M'']; exact ih (M' ∩ Z) hfin_lt (fun x hx ↦ hρ' x hx.1)
        exact hv_not_mem (Submodule.span_mono (image_mono inter_subset_left) hv_mem'')
      · rw [integral_undef hint]; exact Submodule.zero_mem _

/-- For any measure `μ`, any subset `M ⊆ ModelSpace G n`, and any density `ρ` nonnegative on `M`,
the Bochner integral `∫ x in M, ρ x • x.val ∂μ` belongs to `materialCone G n`. -/
theorem setIntegral_mem_materialCone {G : GeometryKind} {n : ℕ}
    (μ : Measure (ModelSpace G n)) (M : Set (ModelSpace G n)) (ρ : ModelSpace G n → ℝ)
    (hρ : ∀ x ∈ M, 0 ≤ ρ x) :
    (∫ x in M, ρ x • x.val ∂μ) ∈ materialCone G n := by
  exact span_nnreal_val_subset_materialCone M (setIntegral_mem_span_nnreal μ M ρ hρ)

/-- **Bochner integral geodesic convex-hull membership**: for any measure `μ` on `ModelSpace G n`,
any subset `M ⊆ ModelSpace G n`, and any density `ρ : ModelSpace G n → ℝ` nonnegative on `M`, if
`v = ∫ x in M, ρ x • x.val ∂μ` is nonzero, then its bracket projection `[v]` lies in
`geodesicConvexHull M`. -/
theorem setIntegral_toModelSpace_mem_geodesicConvexHull {G : GeometryKind} {n : ℕ}
    (μ : Measure (ModelSpace G n)) (M : Set (ModelSpace G n)) (ρ : ModelSpace G n → ℝ)
    (hρ : ∀ x ∈ M, 0 ≤ ρ x)
    (hv_cone : (∫ x in M, ρ x • x.val ∂μ) ∈ materialCone G n :=
      setIntegral_mem_materialCone μ M ρ hρ)
    (hv_ne : (∫ x in M, ρ x • x.val ∂μ) ≠ 0) :
    (MaterialVec.mk (∫ x in M, ρ x • x.val ∂μ) hv_cone).toModelSpace
      (by intro h; exact hv_ne (congrArg MaterialVec.vec h)) ∈ geodesicConvexHull M := by
  exact toModelSpace_mem_geodesicConvexHull_of_mem_span_nnreal
    (setIntegral_mem_span_nnreal μ M ρ hρ) hv_cone hv_ne

end Papers.arxiv_2412_03080
