module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. O. Ivanov, I. N. Mikhailov, A. A.
   Tuzhilin, "Gromov-Hausdorff Geometry of Metric Trees", arXiv:2412.18888v1,
   https://arxiv.org/abs/2412.18888. Original paper copyright (c) 2024 A. O. Ivanov,
   I. N. Mikhailov, A. A. Tuzhilin, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MetricGraph.TreeConvexity
public import PaperLib.Topology.Connected.TopologicalArc
public import Papers.arxiv_2412_18888.SegmentMetricGraphs
public import Papers.arxiv_2412_18888.UltrametrizationAndKuratowski

/-!
# Gromov–Hausdorff Distance to Subsets of Finite and Infinite Metric Trees

This module formalizes under standard Lean axioms the relative interior $\mathrm{Int}_X T$ and
relative boundary $\partial_X T$ of a metric tree $T$ with respect to a subset $X \subseteq T$,
the uniqueness of embedded topological arcs in $\mathbb{R}$-trees, the Gromov–Hausdorff versus
Hausdorff distance theorem for arbitrary (possibly infinite) metric trees via ultrametrization,
the oriented Hausdorff boundary identity $\overrightarrow{d_H}(\partial T, X) =
\overrightarrow{d_H}(\partial_X T, X)$ and the Gromov–Hausdorff distance theorem for finite metric
trees, and the infinite three-ray segment-glued tree separating $\partial T$ from $\partial_X T$,
from A. O. Ivanov, I. N. Mikhailov, and A. A. Tuzhilin,
*Gromov-Hausdorff Geometry of Metric Trees* (`arXiv:2412.18888v1`).

## Main declarations

- `Papers.arxiv_2412_18888.relativeInterior`, `Papers.arxiv_2412_18888.relativeBoundary`,
  `Papers.arxiv_2412_18888.eq_metricSegment_of_isArcBetween`,
  `Papers.arxiv_2412_18888.isArcBetween_metricSegment`,
  `Papers.arxiv_2412_18888.mem_relativeInterior_iff_mem_metricSegment`,
  `Papers.arxiv_2412_18888.mem_relativeBoundary_iff_forall_notMem_metricSegment`: relative
  interior $\mathrm{Int}_X T$, relative boundary $\partial_X T$, and geodesic-segment
  characterization in metric trees.
- `Papers.arxiv_2412_18888.two_mul_infEDist_le_ediam_ultrametrization_of_mem_relativeInterior`,
  `Papers.arxiv_2412_18888.hausdorffEDist_eq_max_relative`,
  `Papers.arxiv_2412_18888.correspondenceEGHDist_eq_hausdorffEDist_of_relativeBoundary`,
  `Papers.arxiv_2412_18888.correspondenceEGHDist_segmentMetricSpace_eq_hausdorffEDist`:
  dotted-line crossing bound and exact Gromov–Hausdorff distance $d_{\mathrm{GH}}(X, T) =
  d_H(X, T)$ for arbitrary metric trees.
- `Papers.arxiv_2412_18888.orientedHausdorffEDist_treeBoundary_eq_relativeBoundary`,
  `Papers.arxiv_2412_18888.correspondenceEGHDist_eq_hausdorffEDist_of_isMetricTree`,
  `Papers.arxiv_2412_18888.toReal_correspondenceEGHDist_eq_hausdorffDist_of_isMetricTree`:
  finite-tree leaf-boundary identity and exact Gromov–Hausdorff distance to subsets of finite
  metric trees.
- `Papers.arxiv_2412_18888.threeRaySegmentFamily`,
  `Papers.arxiv_2412_18888.threeRayEndpointSetoid`,
  `Papers.arxiv_2412_18888.isSegmentTree_threeRay`,
  `Papers.arxiv_2412_18888.segmentTreeBoundary_threeRay_eq_empty`,
  `Papers.arxiv_2412_18888.relativeBoundary_threeRayTwoRays_nonempty`: infinite three-ray
  segment-glued tree separating $\partial T$ from $\partial_X T$, with benchmarks and sharpness.

## Source correspondence

- Section 6, Theorem 6.1 (`\label{thm:CompactMetricTrees}`, `main.tex`, lines 437–439):
  `correspondenceEGHDist_eq_hausdorffEDist_of_isMetricTree`,
  `correspondenceEGHDist_eq_hausdorffEDist_of_isMetricTree_dist`,
  `toReal_correspondenceEGHDist_eq_hausdorffDist_of_isMetricTree`.
- Section 8 (`Infinite metric trees`, `main.tex`, line 502): `relativeInterior`,
  `relativeBoundary`, `orientedHausdorffEDist_treeBoundary_eq_relativeBoundary`,
  `orientedHausdorffDist_treeBoundary_eq_relativeBoundary`, `threeRaySegmentFamily`,
  `threeRayEndpointSetoid`, `isSegmentTree_threeRay`, `segmentTreeBoundary_threeRay_eq_empty`,
  `relativeBoundary_threeRayTwoRays_nonempty`,
  `orientedHausdorffEDist_segmentTreeBoundary_ne_relativeBoundary_threeRay`.
- Section 8, Theorem 8.2 (`\label{thm:infinitemetrictrees}`, `main.tex`, lines 504–540):
  `two_mul_infEDist_le_ediam_ultrametrization_of_mem_relativeInterior`,
  `hausdorffEDist_eq_max_relative`, `correspondenceEGHDist_eq_hausdorffEDist_of_relativeBoundary`,
  `correspondenceEGHDist_symm_eq_hausdorffEDist_of_relativeBoundary`,
  `correspondenceEGHDist_eq_hausdorffEDist_of_orientedHausdorffEDist_lt`,
  `toReal_correspondenceEGHDist_eq_hausdorffDist_of_relativeBoundary`,
  `correspondenceEGHDist_segmentMetricSpace_eq_hausdorffEDist`,
  `correspondenceEGHDist_isTreeGraph_eq_hausdorffEDist`.
-/

public section
noncomputable section
open scoped ENNReal NNReal Topology unitInterval
namespace Papers.arxiv_2412_18888

/-! ### 1. Relative Interior $\mathrm{Int}_X T$, Relative Boundary $\partial_X T$, and Arcs -/
section RelativeTopology
variable {T T' : Type*} [TopologicalSpace T] [TopologicalSpace T']
/-- Relative interior $\mathrm{Int}_X T$ of $T$ with respect to $X \subseteq T$: all points
$a \in T \setminus X$ lying on an embedded topological arc in $T$ with both endpoints in $X$. -/
@[expose] def relativeInterior (X : Set T) : Set T :=
  {a : T | a ∉ X ∧ ∃ x ∈ X, ∃ y ∈ X, ∃ A : Set T, TopologicalSpace.IsArcBetween A x y ∧ a ∈ A}
/-- Equational unfolding of `relativeInterior`. -/
theorem relativeInterior_def (X : Set T) :
    relativeInterior X =
      {a : T | a ∉ X ∧
        ∃ x ∈ X, ∃ y ∈ X, ∃ A : Set T, TopologicalSpace.IsArcBetween A x y ∧ a ∈ A} := rfl
/-- Membership characterization for `relativeInterior`. -/
@[simp, grind =] theorem mem_relativeInterior_iff {X : Set T} {a : T} :
    a ∈ relativeInterior X ↔
      a ∉ X ∧ ∃ x ∈ X, ∃ y ∈ X, ∃ A : Set T, TopologicalSpace.IsArcBetween A x y ∧ a ∈ A := Iff.rfl
/-- Relative boundary $\partial_X T = (T \setminus X) \setminus \mathrm{Int}_X T$ of end points
of $T$ with respect to $X \subseteq T$. -/
@[expose] def relativeBoundary (X : Set T) : Set T := (Set.univ \ X) \ relativeInterior X
/-- Equational unfolding of `relativeBoundary`. -/
theorem relativeBoundary_def (X : Set T) :
    relativeBoundary X = (Set.univ \ X) \ relativeInterior X := rfl
/-- Membership characterization for `relativeBoundary`. -/
@[simp, grind =] theorem mem_relativeBoundary_iff {X : Set T} {a : T} :
    a ∈ relativeBoundary X ↔ a ∉ X ∧ a ∉ relativeInterior X := by simp [relativeBoundary_def]
/-- `X` and `relativeInterior X` are disjoint. -/
theorem disjoint_self_relativeInterior (X : Set T) : Disjoint X (relativeInterior X) :=
  Set.disjoint_left.mpr fun _ hx hri ↦ hri.1 hx
/-- `X` and `relativeBoundary X` are disjoint. -/
theorem disjoint_self_relativeBoundary (X : Set T) : Disjoint X (relativeBoundary X) :=
  Set.disjoint_left.mpr fun _ hx hrb ↦ (mem_relativeBoundary_iff.mp hrb).1 hx
/-- `relativeInterior X` and `relativeBoundary X` are disjoint. -/
theorem disjoint_relativeInterior_relativeBoundary (X : Set T) :
    Disjoint (relativeInterior X) (relativeBoundary X) :=
  Set.disjoint_left.mpr fun _ hri hrb ↦ (mem_relativeBoundary_iff.mp hrb).2 hri
/-- `relativeInterior X` and `relativeBoundary X` partition $T \setminus X$. -/
theorem relativeInterior_union_relativeBoundary (X : Set T) :
    relativeInterior X ∪ relativeBoundary X = Set.univ \ X := by
  ext a; simp only [Set.mem_union, mem_relativeBoundary_iff, Set.mem_sdiff, Set.mem_univ, true_and]
  refine ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ ?_⟩
  by_cases hri : a ∈ relativeInterior X
  · exact Or.inl hri
  · exact Or.inr ⟨hx, hri⟩
/-- `X`, `relativeInterior X`, and `relativeBoundary X` partition $T$. -/
theorem union_relativeInterior_union_relativeBoundary (X : Set T) :
    X ∪ relativeInterior X ∪ relativeBoundary X = Set.univ := by
  rw [Set.union_assoc, relativeInterior_union_relativeBoundary, Set.union_sdiff_self,
    Set.union_univ]
/-- The relative interior with respect to $\emptyset$ is empty. -/
@[simp, grind =] theorem relativeInterior_empty : relativeInterior (∅ : Set T) = ∅ := by ext; simp
/-- The relative boundary with respect to $\emptyset$ is `Set.univ`. -/
@[simp, grind =] theorem relativeBoundary_empty :
    relativeBoundary (∅ : Set T) = Set.univ := by ext; simp
/-- The relative interior with respect to `Set.univ` is empty. -/
@[simp, grind =] theorem relativeInterior_univ :
    relativeInterior (Set.univ : Set T) = ∅ := by ext; simp
/-- The relative boundary with respect to `Set.univ` is empty. -/
@[simp, grind =] theorem relativeBoundary_univ :
    relativeBoundary (Set.univ : Set T) = ∅ := by ext; simp
/-- Characterization of `relativeInterior X` via topological embeddings of `[0, 1]`. -/
theorem mem_relativeInterior_iff_exists_embedding_unitInterval {X : Set T} {a : T} :
    a ∈ relativeInterior X ↔ a ∉ X ∧ ∃ γ : unitInterval → T,
      Topology.IsEmbedding γ ∧ γ 0 ∈ X ∧ γ 1 ∈ X ∧ a ∈ Set.range γ := by
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨_, hx, _, hy, _, ⟨γ, hγ, rfl, rfl, rfl⟩, ha⟩; exact ⟨γ, hγ, hx, hy, ha⟩
  · rintro ⟨γ, hγ, h0, h1, ha⟩; exact ⟨γ 0, h0, γ 1, h1, Set.range γ, ⟨γ, hγ, rfl, rfl, rfl⟩, ha⟩
/-- Characterization of `relativeInterior X` via topological embeddings of arbitrary nondegenerate
compact segments `[c, d]` ($c < d$). -/
theorem mem_relativeInterior_iff_exists_embedding_Icc {X : Set T} {a : T} :
    a ∈ relativeInterior X ↔
      a ∉ X ∧ ∃ (c d : ℝ) (hcd : c < d) (γ : Set.Icc c d → T),
        Topology.IsEmbedding γ ∧ γ ⟨c, Set.left_mem_Icc.mpr hcd.le⟩ ∈ X ∧
        γ ⟨d, Set.right_mem_Icc.mpr hcd.le⟩ ∈ X ∧ a ∈ Set.range γ := by
  rw [mem_relativeInterior_iff_exists_embedding_unitInterval]
  refine and_congr_right fun _ ↦ ⟨fun ⟨γ, hγ, h0, h1, ha⟩ ↦ ⟨0, 1, zero_lt_one, γ, hγ, h0, h1, ha⟩,
    fun ⟨c, d, hcd, γ, hγ, hc, hd, ha⟩ ↦ ?_⟩
  let φ := (TopologicalSpace.iccHomeomorphUnitInterval hcd).symm
  exact ⟨γ ∘ φ, hγ.comp φ.isEmbedding, by simpa [φ] using hc, by simpa [φ] using hd,
    by rwa [Set.range_comp, φ.surjective.range_eq, Set.image_univ]⟩
private lemma image_homeomorph_relativeInterior_subset (e : T ≃ₜ T') (X : Set T) :
    e '' relativeInterior X ⊆ relativeInterior (e '' X) := by
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨haX, x, hx, y, hy, A, hA, haA⟩ := mem_relativeInterior_iff.mp ha
  refine mem_relativeInterior_iff.mpr ⟨fun ⟨z, hzX, hez⟩ ↦ haX (e.injective hez ▸ hzX),
    e x, Set.mem_image_of_mem e hx, e y, Set.mem_image_of_mem e hy, e '' A,
    hA.image_of_isEmbedding e.isEmbedding, Set.mem_image_of_mem e haA⟩
/-- Homeomorphisms commute with `relativeInterior`. -/
theorem image_homeomorph_relativeInterior (e : T ≃ₜ T') (X : Set T) :
    e '' relativeInterior X = relativeInterior (e '' X) := by
  refine Set.Subset.antisymm (image_homeomorph_relativeInterior_subset e X) fun b hb ↦ ?_
  have hsymm := image_homeomorph_relativeInterior_subset e.symm (e '' X)
    (Set.mem_image_of_mem e.symm hb)
  have hpre : (e.symm '' (e '' X)) = X := by ext; simp
  exact ⟨e.symm b, hpre ▸ hsymm, e.apply_symm_apply b⟩
/-- Homeomorphisms commute with `relativeBoundary`. -/
theorem image_homeomorph_relativeBoundary (e : T ≃ₜ T') (X : Set T) :
    e '' relativeBoundary X = relativeBoundary (e '' X) := by
  rw [relativeBoundary_def, relativeBoundary_def, Set.image_sdiff e.injective,
    Set.image_sdiff e.injective, Set.image_univ, e.surjective.range_eq,
    image_homeomorph_relativeInterior]
end RelativeTopology

section RealTreeArcs
variable {T : Type*} [MetricSpace T] [Metric.IsRealTree T]
/-- Isometric equivalences commute with `relativeInterior`. -/
theorem image_isometryEquiv_relativeInterior {M M' : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace M'] (e : M ≃ᵢ M') (X : Set M) :
    e '' relativeInterior X = relativeInterior (e '' X) :=
  image_homeomorph_relativeInterior e.toHomeomorph X
/-- Isometric equivalences commute with `relativeBoundary`. -/
theorem image_isometryEquiv_relativeBoundary {M M' : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace M'] (e : M ≃ᵢ M') (X : Set M) :
    e '' relativeBoundary X = relativeBoundary (e '' X) :=
  image_homeomorph_relativeBoundary e.toHomeomorph X
/-- In any metric tree, every embedded topological arc between $x$ and $y$ coincides with the
unique metric segment `Metric.metricSegment T x y`. -/
theorem eq_metricSegment_of_isArcBetween {A : Set T} {x y : T}
    (hA : TopologicalSpace.IsArcBetween A x y) : A = Metric.metricSegment T x y := by
  refine Set.Subset.antisymm (fun z hz ↦ ?_)
    ((Metric.IsRealTree.isGeodesicallyConvex_iff_subset_metricSegment.mp
      (Metric.IsRealTree.isPreconnected_iff_isGeodesicallyConvex.mp
        hA.isContinuum.isPreconnected)) x hA.fst_mem y hA.snd_mem)
  by_contra hz_not
  obtain ⟨A₁, A₂, hA₁, hA₂, -, hinter⟩ := hA.exists_split hz
    (fun h ↦ hz_not (h ▸ Metric.left_mem_metricSegment x y))
    (fun h ↦ hz_not (h ▸ Metric.right_mem_metricSegment x y))
  let hc := Metric.IsRealTree.isCompact_metricSegment x y
  let hconn := Metric.IsRealTree.isConnected_metricSegment x y
  let p := Metric.IsRealTree.closestPoint hc hconn z
  have hp_xy : p ∈ Metric.metricSegment T x y := Metric.IsRealTree.closestPoint_mem hc hconn z
  have hp_zx : p ∈ Metric.metricSegment T x z := Metric.metricSegment_comm z x ▸
    Metric.IsRealTree.closestPoint_mem_metricSegment hc hconn z (Metric.left_mem_metricSegment x y)
  have hp_zy : p ∈ Metric.metricSegment T z y :=
    Metric.IsRealTree.closestPoint_mem_metricSegment hc hconn z (Metric.right_mem_metricSegment x y)
  have hp_A₁ : p ∈ A₁ := (Metric.IsRealTree.isGeodesicallyConvex_iff_subset_metricSegment.mp
    (Metric.IsRealTree.isPreconnected_iff_isGeodesicallyConvex.mp hA₁.isContinuum.isPreconnected))
    x hA₁.fst_mem z hA₁.snd_mem hp_zx
  have hp_A₂ : p ∈ A₂ := (Metric.IsRealTree.isGeodesicallyConvex_iff_subset_metricSegment.mp
    (Metric.IsRealTree.isPreconnected_iff_isGeodesicallyConvex.mp hA₂.isContinuum.isPreconnected))
    z hA₂.fst_mem y hA₂.snd_mem hp_zy
  have hpz : p = z := Set.mem_singleton_iff.mp (hinter ▸ (⟨hp_A₁, hp_A₂⟩ : p ∈ A₁ ∩ A₂))
  exact hz_not (hpz ▸ hp_xy)
/-- In any metric tree, for distinct points $x \ne y$, `Metric.metricSegment T x y` is an embedded
topological arc between $x$ and $y$. -/
theorem isArcBetween_metricSegment {x y : T} (hxy : x ≠ y) :
    TopologicalSpace.IsArcBetween (Metric.metricSegment T x y) x y := by
  let e₁ := (TopologicalSpace.iccHomeomorphUnitInterval (dist_pos.mpr hxy)).symm
  let e₂ := (Metric.IsRealTree.metricSegmentIsometryEquiv x y).toHomeomorph
  refine ⟨Subtype.val ∘ e₂ ∘ e₁,
    Topology.IsEmbedding.subtypeVal.comp (e₂.isEmbedding.comp e₁.isEmbedding), ?_, ?_, ?_⟩
  · rw [Set.range_comp, Set.range_comp, e₁.surjective.range_eq, Set.image_univ,
      e₂.surjective.range_eq, Set.image_univ, Subtype.range_coe]
  · exact (dist_eq_zero.mp (by
      change dist x (Metric.IsRealTree.pointAtDist x y (e₁ 0)) = 0; simp [e₁])).symm
  · exact dist_eq_zero.mp (by
      change dist (Metric.IsRealTree.pointAtDist x y (e₁ 1)) y = 0; simp [e₁])
/-- Metric-segment characterization of `relativeInterior X` in a metric tree $T$:
$a \in \mathrm{Int}_X T \iff a \notin X \text{ and } \exists x, y \in X,\; a \in [x, y]_T$. -/
theorem mem_relativeInterior_iff_mem_metricSegment {X : Set T} {a : T} :
    a ∈ relativeInterior X ↔ a ∉ X ∧ ∃ x ∈ X, ∃ y ∈ X, a ∈ Metric.metricSegment T x y := by
  refine and_congr_right fun haX ↦ ⟨?_, ?_⟩
  · rintro ⟨x, hx, y, hy, _, hA, haA⟩
    exact ⟨x, hx, y, hy, eq_metricSegment_of_isArcBetween hA ▸ haA⟩
  · rintro ⟨x, hx, y, hy, ha_seg⟩
    have hxy : x ≠ y := by
      rintro rfl; rw [Metric.metricSegment_self, Set.mem_singleton_iff] at ha_seg
      exact haX (ha_seg ▸ hx)
    exact ⟨x, hx, y, hy, Metric.metricSegment T x y, isArcBetween_metricSegment hxy, ha_seg⟩
/-- Metric-segment characterization of `relativeBoundary X` in a metric tree $T$:
$a \in \partial_X T \iff a \notin X \text{ and } \forall x, y \in X,\; a \notin [x, y]_T$. -/
theorem mem_relativeBoundary_iff_forall_notMem_metricSegment {X : Set T} {a : T} :
    a ∈ relativeBoundary X ↔ a ∉ X ∧ ∀ x ∈ X, ∀ y ∈ X, a ∉ Metric.metricSegment T x y := by
  rw [mem_relativeBoundary_iff, mem_relativeInterior_iff_mem_metricSegment]
  exact ⟨fun ⟨haX, hnot⟩ ↦ ⟨haX, fun x hx y hy ha ↦ hnot ⟨haX, x, hx, y, hy, ha⟩⟩,
    fun ⟨haX, hall⟩ ↦ ⟨haX, fun ⟨_, x, hx, y, hy, ha⟩ ↦ hall x hx y hy ha⟩⟩
end RealTreeArcs

/-! ### 2. Dotted-Line Crossing and Gromov–Hausdorff Distance for Infinite Metric Trees -/
section InfiniteMetricTrees
private def isometryEquivUniv (Z : Type*) [PseudoMetricSpace Z] : (Set.univ : Set Z) ≃ᵢ Z :=
  ⟨⟨Subtype.val, fun z ↦ ⟨z, Set.mem_univ z⟩, fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩,
    Isometry.of_dist_eq fun _ _ ↦ rfl⟩
private lemma orientedHausdorffEDist_union_left {Z : Type*} [PseudoMetricSpace Z]
    (A₁ A₂ B : Set Z) :
    orientedHausdorffEDist (A₁ ∪ A₂) B =
      max (orientedHausdorffEDist A₁ B) (orientedHausdorffEDist A₂ B) :=
  le_antisymm (orientedHausdorffEDist_le_iff.mpr fun _ ha ↦ ha.elim
    (fun h1 ↦ (infEDist_le_orientedHausdorffEDist_of_mem h1).trans (le_max_left _ _))
    (fun h2 ↦ (infEDist_le_orientedHausdorffEDist_of_mem h2).trans (le_max_right _ _)))
    (max_le (orientedHausdorffEDist_mono_left Set.subset_union_left B)
      (orientedHausdorffEDist_mono_left Set.subset_union_right B))
private lemma orientedHausdorffEDist_image {M M' : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace M'] (e : M ≃ᵢ M') (A B : Set M) :
    orientedHausdorffEDist (e '' A) (e '' B) = orientedHausdorffEDist A B := by
  have hinf : ∀ a : M, Metric.infEDist (e a) (e '' B) = Metric.infEDist a B := fun a ↦ by
    simp only [Metric.infEDist, iInf_image, e.edist_eq]
  simp only [orientedHausdorffEDist_def, iSup_image, hinf]
/-- Decomposition of the Hausdorff distance $d_H(X, T)$ into the maximum of the oriented Hausdorff
distances from $\mathrm{Int}_X T$ and $\partial_X T$ to $X$. -/
theorem hausdorffEDist_eq_max_relative {Z : Type*} [PseudoMetricSpace Z] (X : Set Z) :
    Metric.hausdorffEDist X (Set.univ : Set Z) =
      max (orientedHausdorffEDist (relativeInterior X) X)
        (orientedHausdorffEDist (relativeBoundary X) X) := by
  have huniv_right : orientedHausdorffEDist X (Set.univ : Set Z) = 0 :=
    nonpos_iff_eq_zero.mp (orientedHausdorffEDist_le_iff.mpr fun x _ ↦
      (Metric.infEDist_zero_of_mem (Set.mem_univ x)).le)
  rw [← max_orientedHausdorffEDist_eq_hausdorffEDist, huniv_right, zero_max,
    ← union_relativeInterior_union_relativeBoundary X,
    orientedHausdorffEDist_union_left, orientedHausdorffEDist_union_left,
    orientedHausdorffEDist_self, zero_max]

section RealTreeDottedCrossing
variable {T : Type*} [MetricSpace T] [Metric.IsRealTree T]
private lemma two_mul_infDist_le_ultrametricLength_of_mem_metricSegment {X : Set T} {a : T}
    (haX : a ∉ X) {x y : X} (ha_seg : a ∈ Metric.metricSegment T x.1 y.1)
    (L : DottedLine X x y) : 2 * Metric.infDist a X ≤ L.ultrametricLength := by
  rcases Nat.eq_zero_or_pos L.steps with h0 | hpos
  · have h0last : (0 : Fin (L.steps + 1)) = Fin.last L.steps := by ext; simp [h0]
    have hxy_val : x.1 = y.1 := congrArg Subtype.val (L.source.symm.trans (h0last ▸ L.target))
    rw [hxy_val, Metric.metricSegment_self, Set.mem_singleton_iff] at ha_seg
    exact absurd (ha_seg ▸ y.2) haX
  · let u : ℕ → T := fun k ↦
      if hk : k ≤ L.steps then (L.pts ⟨k, Nat.lt_succ_of_le hk⟩).1 else y.1
    have hu0 : u 0 = x.1 := by
      simp only [u, Nat.zero_le, ↓reduceDIte]; exact congrArg Subtype.val L.source
    have hun : u L.steps = y.1 := by
      simp only [u, le_rfl, ↓reduceDIte]; exact congrArg Subtype.val L.target
    have hgp0 : Metric.gromovProduct a x.1 y.1 = 0 := by
      rw [Metric.gromovProduct_eq]
      linarith [Metric.mem_metricSegment_iff.mp ha_seg, dist_comm x.1 a]
    obtain ⟨j, hj, hj_le⟩ := Metric.IsRealTree.exists_gromovProduct_le a u hpos
    rw [hu0, hun, hgp0] at hj_le
    let i : Fin L.steps := ⟨j, hj⟩
    have huj : u j = (L.pts i.castSucc).1 := by simp [u, hj.le, i, Fin.castSucc]
    have huj1 : u (j + 1) = (L.pts i.succ).1 := by simp [u, Nat.succ_le_of_lt hj, i, Fin.succ]
    rw [huj, huj1, Metric.gromovProduct_eq] at hj_le
    have hd1 : Metric.infDist a X ≤ dist a (L.pts i.castSucc).1 :=
      Metric.infDist_le_dist_of_mem (L.pts i.castSucc).2
    have hd2 : Metric.infDist a X ≤ dist a (L.pts i.succ).1 :=
      Metric.infDist_le_dist_of_mem (L.pts i.succ).2
    have hstep : dist (L.pts i.castSucc).1 (L.pts i.succ).1 ≤ L.ultrametricLength :=
      L.dist_step_le_ultrametricLength i
    linarith
/-- Internal-point dotted-line crossing inequality on a metric tree $T$: for every
$a \in \mathrm{Int}_X T$, $2\,\mathrm{infEDist}(a, X) \le \mathrm{ediam}(U(X))$. -/
theorem two_mul_infEDist_le_ediam_ultrametrization_of_mem_relativeInterior {X : Set T} {a : T}
    (ha : a ∈ relativeInterior X) :
    2 * Metric.infEDist a X ≤ Metric.ediam (Set.univ : Set (Ultrametrization X)) := by
  obtain ⟨haX, x, hx, y, hy, ha_seg⟩ := mem_relativeInterior_iff_mem_metricSegment.mp ha
  have hle_pseudo : 2 * Metric.infDist a X ≤ ultrametricPseudoDist (⟨x, hx⟩ : X) ⟨y, hy⟩ :=
    le_ultrametricPseudoDist_iff.mpr
      (two_mul_infDist_le_ultrametricLength_of_mem_metricSegment haX ha_seg)
  calc 2 * Metric.infEDist a X
      = 2 * ENNReal.ofReal (Metric.infDist a X) := by
          rw [Metric.infDist, ENNReal.ofReal_toReal (Metric.infEDist_ne_top ⟨x, hx⟩)]
    _ = ENNReal.ofReal (2 * Metric.infDist a X) := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    _ ≤ ENNReal.ofReal (ultrametricPseudoDist (⟨x, hx⟩ : X) ⟨y, hy⟩) :=
          ENNReal.ofReal_le_ofReal hle_pseudo
    _ = edist (ultrametricProj (⟨x, hx⟩ : X)) (ultrametricProj ⟨y, hy⟩) :=
          (edist_ultrametricProj _ _).symm
    _ ≤ Metric.ediam (Set.univ : Set (Ultrametrization X)) :=
          Metric.edist_le_ediam_of_mem (Set.mem_univ _) (Set.mem_univ _)
private lemma le_of_two_mul_le_two_mul {u v : ℝ≥0∞} (h : 2 * u ≤ 2 * v) : u ≤ v := by
  calc u = (2 * u) / 2 := by
        rw [mul_comm]; exact (ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top).symm
    _ ≤ (2 * v) / 2 := ENNReal.div_le_div_right h 2
    _ = v := by rw [mul_comm]; exact ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top
/-- Gromov–Hausdorff versus Hausdorff distance for arbitrary (possibly infinite) metric trees:
if $X \subseteq T$ is nonempty and either $\partial_X T = \emptyset$, or
$\partial_X T \ne \emptyset$ and $\overrightarrow{d_H}(\partial_X T, X) < d_H(X, T)$, then
$d_{\mathrm{GH}}(X, T) = d_H(X, T)$. -/
theorem correspondenceEGHDist_eq_hausdorffEDist_of_relativeBoundary {X : Set T} (hX : X.Nonempty)
    (hbd : relativeBoundary X = ∅ ∨ ((relativeBoundary X).Nonempty ∧
      orientedHausdorffEDist (relativeBoundary X) X < Metric.hausdorffEDist X (Set.univ : Set T))) :
    Metric.correspondenceEGHDist X T = Metric.hausdorffEDist X (Set.univ : Set T) := by
  refine le_antisymm ?_ ?_
  · rw [← Metric.correspondenceEGHDist_congr_right (isometryEquivUniv T)]
    exact correspondenceEGHDist_subtype_le_hausdorffEDist X (Set.univ : Set T)
  · let _ : Nonempty T := ⟨hX.some⟩; let _ : Nonempty X := hX.to_subtype
    have _ : PathConnectedSpace T := Metric.IsRealTree.pathConnectedSpace
    let ePUnit : Ultrametrization T ≃ᵢ PUnit.{1} :=
      isDottedConnected_of_pathConnectedSpace.ultrametrizationIsometryEquivPUnit
    have hediam_le : Metric.ediam (Set.univ : Set (Ultrametrization X)) ≤
        2 * Metric.correspondenceEGHDist X T := by
      rw [← two_mul_correspondenceEGHDist_punit_right_eq_ediam.{_, 0} (Ultrametrization X),
        ← Metric.correspondenceEGHDist_congr_right ePUnit]
      gcongr; exact correspondenceEGHDist_ultrametrization_le X T
    have hH_eq : Metric.hausdorffEDist X (Set.univ : Set T) =
        orientedHausdorffEDist (relativeInterior X) X := by
      rw [hausdorffEDist_eq_max_relative X]
      rcases hbd with h0 | ⟨_, hlt⟩
      · simp [h0]
      · rw [hausdorffEDist_eq_max_relative X] at hlt
        refine max_eq_left_of_lt ?_
        by_contra hge; push Not at hge; rw [max_eq_right hge] at hlt; exact lt_irrefl _ hlt
    rw [hH_eq]
    exact orientedHausdorffEDist_le_iff.mpr fun _ ha ↦ le_of_two_mul_le_two_mul
      ((two_mul_infEDist_le_ediam_ultrametrization_of_mem_relativeInterior ha).trans hediam_le)
/-- Symmetric form $d_{\mathrm{GH}}(T, X) = d_H(T, X)$ of
`correspondenceEGHDist_eq_hausdorffEDist_of_relativeBoundary`. -/
theorem correspondenceEGHDist_symm_eq_hausdorffEDist_of_relativeBoundary {X : Set T}
    (hX : X.Nonempty) (hbd : relativeBoundary X = ∅ ∨ ((relativeBoundary X).Nonempty ∧
      orientedHausdorffEDist (relativeBoundary X) X < Metric.hausdorffEDist (Set.univ : Set T) X)) :
    Metric.correspondenceEGHDist T X = Metric.hausdorffEDist (Set.univ : Set T) X := by
  rw [Metric.correspondenceEGHDist_comm, Metric.hausdorffEDist_comm]
  refine correspondenceEGHDist_eq_hausdorffEDist_of_relativeBoundary hX ?_
  rwa [Metric.hausdorffEDist_comm] at hbd
/-- Direct strict-inequality form of `correspondenceEGHDist_eq_hausdorffEDist_of_relativeBoundary`:
if $\overrightarrow{d_H}(\partial_X T, X) < d_H(X, T)$ for nonempty $X \subseteq T$, then
$d_{\mathrm{GH}}(X, T) = d_H(X, T)$. -/
theorem correspondenceEGHDist_eq_hausdorffEDist_of_orientedHausdorffEDist_lt {X : Set T}
    (hX : X.Nonempty) (hlt : orientedHausdorffEDist (relativeBoundary X) X <
      Metric.hausdorffEDist X (Set.univ : Set T)) :
    Metric.correspondenceEGHDist X T = Metric.hausdorffEDist X (Set.univ : Set T) :=
  correspondenceEGHDist_eq_hausdorffEDist_of_relativeBoundary hX
    ((relativeBoundary X).eq_empty_or_nonempty.imp id fun hne ↦ ⟨hne, hlt⟩)
/-- Real Hausdorff distance projection of
`correspondenceEGHDist_eq_hausdorffEDist_of_relativeBoundary`. -/
theorem toReal_correspondenceEGHDist_eq_hausdorffDist_of_relativeBoundary {X : Set T}
    (hX : X.Nonempty) (hbd : relativeBoundary X = ∅ ∨ ((relativeBoundary X).Nonempty ∧
      orientedHausdorffEDist (relativeBoundary X) X < Metric.hausdorffEDist X (Set.univ : Set T))) :
    (Metric.correspondenceEGHDist X T).toReal = Metric.hausdorffDist X (Set.univ : Set T) := by
  rw [Metric.hausdorffDist, correspondenceEGHDist_eq_hausdorffEDist_of_relativeBoundary hX hbd]
/-- Real strict-inequality form: if $\overrightarrow{d_H}(\partial_X T, X) < d_H(X, T)$ in
$\mathbb{R}$ for nonempty $X \subseteq T$, then $d_{\mathrm{GH}}(X, T) = d_H(X, T)$. -/
theorem correspondenceEGHDist_eq_hausdorffEDist_of_orientedHausdorffDist_lt {X : Set T}
    (hX : X.Nonempty) (hlt : orientedHausdorffDist (relativeBoundary X) X <
      Metric.hausdorffDist X (Set.univ : Set T)) :
    Metric.correspondenceEGHDist X T = Metric.hausdorffEDist X (Set.univ : Set T) := by
  have hpos : 0 < Metric.hausdorffDist X (Set.univ : Set T) :=
    (orientedHausdorffDist_nonneg _ _).trans_lt hlt
  have hH_fin : Metric.hausdorffEDist X (Set.univ : Set T) ≠ ⊤ := fun htop ↦ by
    rw [Metric.hausdorffDist, htop, ENNReal.toReal_top] at hpos; exact lt_irrefl 0 hpos
  have hbd_fin : orientedHausdorffEDist (relativeBoundary X) X ≠ ⊤ :=
    ne_top_of_le_ne_top hH_fin (hausdorffEDist_eq_max_relative X ▸ le_max_right _ _)
  exact correspondenceEGHDist_eq_hausdorffEDist_of_orientedHausdorffEDist_lt hX
    ((ENNReal.toReal_lt_toReal hbd_fin hH_fin).mp hlt)

end RealTreeDottedCrossing

/-- Specialization of the infinite metric tree Gromov–Hausdorff theorem to segment-glued metric
trees `SegmentMetricSpace S rel` (`[Fact (IsSegmentTree S rel)]`). -/
theorem correspondenceEGHDist_segmentMetricSpace_eq_hausdorffEDist {ι : Type*}
    (S : SegmentFamily ι) (rel : EndpointSetoid S) [Fact (IsSegmentTree S rel)]
    {X : Set (SegmentMetricSpace S rel)} (hX : X.Nonempty)
    (hbd : relativeBoundary X = ∅ ∨ ((relativeBoundary X).Nonempty ∧
      orientedHausdorffEDist (relativeBoundary X) X <
        Metric.hausdorffEDist X (Set.univ : Set (SegmentMetricSpace S rel)))) :
    Metric.correspondenceEGHDist X (SegmentMetricSpace S rel) =
      Metric.hausdorffEDist X (Set.univ : Set (SegmentMetricSpace S rel)) :=
  correspondenceEGHDist_eq_hausdorffEDist_of_relativeBoundary hX hbd

private lemma srcGraphVertex_val_eq {ι : Type*} (S : SegmentFamily ι) (rel : EndpointSetoid S)
    (α : ι) : (srcGraphVertex S rel α).1 =
      segmentProj S rel ⟨α, ⟨S.left α, le_rfl, (S.left_lt_right α).le⟩⟩ := by
  have h := segmentGraphEquivPoint_segmentProj S rel α ⟨S.left α, le_rfl, (S.left_lt_right α).le⟩
  rw [sub_self, (toMetricGraph S rel).edgeMap_zero, toMetricGraph_src] at h
  have hsymm := congrArg (segmentGraphEquivPoint S rel).symm h
  rw [Equiv.symm_apply_apply, segmentGraphEquivPoint_symm_vertex] at hsymm; exact hsymm.symm

private lemma tgtGraphVertex_val_eq {ι : Type*} (S : SegmentFamily ι) (rel : EndpointSetoid S)
    (α : ι) : (tgtGraphVertex S rel α).1 =
      segmentProj S rel ⟨α, ⟨S.right α, (S.left_lt_right α).le, le_rfl⟩⟩ := by
  have h := segmentGraphEquivPoint_segmentProj S rel α ⟨S.right α, (S.left_lt_right α).le, le_rfl⟩
  rw [← S.segLen_def α, ← toMetricGraph_edgeLen S rel α,
    (toMetricGraph S rel).edgeMap_edgeLen, toMetricGraph_tgt] at h
  have hsymm := congrArg (segmentGraphEquivPoint S rel).symm h
  rw [Equiv.symm_apply_apply, segmentGraphEquivPoint_symm_vertex] at hsymm; exact hsymm.symm

private lemma walk_eq_or_incident_bEdge {V BEdge Ray : Type*}
    {G : MetricGraph V BEdge Ray} :
    ∀ {a b : V}, G.Walk a b → a = b ∨ ∃ e : BEdge, G.src e = a ∨ G.tgt e = a
  | _, _, .nil _ => Or.inl rfl
  | _, _, .consFwd e hs _ _ => Or.inr ⟨e, Or.inl hs⟩
  | _, _, .consBwd e ht _ _ => Or.inr ⟨e, Or.inr ht⟩
private def graphSegmentFamily {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray) :
    SegmentFamily BEdge := ⟨fun _ ↦ 0, G.edgeLen, G.edgeLen_pos⟩
@[simp] private lemma graphSegmentFamily_left {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)
    (e : BEdge) : (graphSegmentFamily G).left e = 0 := rfl
@[simp] private lemma graphSegmentFamily_right {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)
    (e : BEdge) : (graphSegmentFamily G).right e = G.edgeLen e := rfl
private def graphEpVertex {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)
    (p : SegmentDisjointUnion (graphSegmentFamily G)) : V :=
  if p.2.1 = 0 then G.src p.1 else G.tgt p.1
private def graphEndpointSetoid {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray) :
    EndpointSetoid (graphSegmentFamily G) where
  toSetoid :=
    { r := fun p q ↦ p = q ∨ ((graphSegmentFamily G).IsSegmentEndpoint p ∧
          (graphSegmentFamily G).IsSegmentEndpoint q ∧ graphEpVertex G p = graphEpVertex G q)
      iseqv :=
        { refl := fun _ ↦ Or.inl rfl
          symm := fun h ↦ h.elim (fun h1 ↦ Or.inl h1.symm)
            fun ⟨h1, h2, h3⟩ ↦ Or.inr ⟨h2, h1, h3.symm⟩
          trans := fun h12 h23 ↦ by
            rcases h12 with rfl | ⟨hp, hq, hpq⟩
            · exact h23
            · rcases h23 with rfl | ⟨_, hr, hqr⟩
              · exact Or.inr ⟨hp, hq, hpq⟩
              · exact Or.inr ⟨hp, hr, hpq.trans hqr⟩ } }
  eq_or_endpoints h := h.imp id fun ⟨hp, hq, _⟩ ↦ ⟨hp, hq⟩
private lemma isGromovHyperbolicWith_zero_of_isTreeGraph {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] (hT : IsTreeGraph G) :
    Metric.IsGromovHyperbolicWith 0 G.Point := by
  obtain ⟨hConn, hEmpty, hAcyc⟩ := isTreeGraph_iff.mp hT
  by_cases hE : Nonempty BEdge
  · obtain ⟨e₀⟩ := hE; let S := graphSegmentFamily G; let rel := graphEndpointSetoid G
    have hV_surj : ∀ v : V, ∃ p : SegmentDisjointUnion S,
        S.IsSegmentEndpoint p ∧ graphEpVertex G p = v := fun v ↦ by
      obtain ⟨p⟩ := hConn.isPreconnected v (G.src e₀)
      obtain ⟨e, hs | ht⟩ : ∃ e : BEdge, G.src e = v ∨ G.tgt e = v :=
        (walk_eq_or_incident_bEdge p).elim (fun h ↦ ⟨e₀, Or.inl h.symm⟩) id
      · exact ⟨⟨e, ⟨0, le_rfl, (G.edgeLen_pos e).le⟩⟩,
          S.isSegmentEndpoint_iff.mpr (Or.inl rfl), by simp [graphEpVertex, hs]⟩
      · exact ⟨⟨e, ⟨G.edgeLen e, (G.edgeLen_pos e).le, le_rfl⟩⟩,
          S.isSegmentEndpoint_iff.mpr (Or.inr rfl),
          by simp [graphEpVertex, (G.edgeLen_pos e).ne', ht]⟩
    let vMap : GraphVertex S rel → V := fun w ↦
      Quotient.liftOn w.1 (graphEpVertex G) fun _ _ hpq ↦
        hpq.elim (fun h ↦ h ▸ rfl) fun ⟨_, _, h⟩ ↦ h
    have hvMap_bij : Function.Bijective vMap := ⟨fun w₁ w₂ heq ↦ by
      obtain ⟨p, hp, hpw₁⟩ := (mem_graphVertices_iff S rel).mp w₁.2
      obtain ⟨q, hq, hqw₂⟩ := (mem_graphVertices_iff S rel).mp w₂.2
      have h1 : vMap w₁ = graphEpVertex G p := by
        dsimp only [vMap]; rw [← hpw₁, segmentProj_def]; rfl
      have h2 : vMap w₂ = graphEpVertex G q := by
        dsimp only [vMap]; rw [← hqw₂, segmentProj_def]; rfl
      ext; rw [← hpw₁, ← hqw₂, segmentProj_eq_iff]
      exact Or.inr ⟨hp, hq, h1.symm.trans (heq.trans h2)⟩, fun v ↦ by
      obtain ⟨p, hp, hpv⟩ := hV_surj v
      refine ⟨⟨segmentProj S rel p, (mem_graphVertices_iff S rel).mpr ⟨p, hp, rfl⟩⟩, ?_⟩
      dsimp only [vMap]; rwa [segmentProj_def]⟩
    let φ : (toMetricGraph S rel).CombIso G :=
      { vEquiv := Equiv.ofBijective vMap hvMap_bij
        bEdgeEquiv := Equiv.refl BEdge
        rayEquiv := Equiv.equivOfIsEmpty Empty Ray
        edgeLen_eq := fun e ↦ by rw [toMetricGraph_edgeLen, SegmentFamily.segLen_def]; simp [S]
        endpoints_eq := fun e ↦ by
          have hs : vMap (srcGraphVertex S rel e) = G.src e := by
            dsimp only [vMap]; rw [srcGraphVertex_val_eq S rel e, segmentProj_def]
            change graphEpVertex G _ = G.src e; simp [S, graphEpVertex]
          have ht : vMap (tgtGraphVertex S rel e) = G.tgt e := by
            dsimp only [vMap]; rw [tgtGraphVertex_val_eq S rel e, segmentProj_def]
            change graphEpVertex G _ = G.tgt e; simp [S, graphEpVertex, (G.edgeLen_pos e).ne']
          simp only [Equiv.refl_apply, Equiv.ofBijective_apply, toMetricGraph_src,
            toMetricGraph_tgt, hs, ht]
        rayOrigin_eq := fun r ↦ r.elim }
    have hAcycS : IsEdgeAcyclic (toMetricGraph S rel) := isEdgeAcyclic_iff.mpr fun u p hp ↦ by
      have pushW : ∀ {a b} (w : (toMetricGraph S rel).Walk a b),
          ∃ wG : G.Walk (φ.vEquiv a) (φ.vEquiv b), wG.edges = w.edges := by
        intro a b w; induction w with
        | nil _ => exact ⟨.nil _, rfl⟩
        | consFwd e hs ht _ ih =>
          obtain ⟨qG, hqG⟩ := ih
          exact (φ.endpoints_or e).elim
            (fun ⟨hs', ht'⟩ ↦ ⟨.consFwd e (hs'.trans (congrArg φ.vEquiv hs))
              (ht'.trans (congrArg φ.vEquiv ht)) qG, congrArg (e :: ·) hqG⟩)
            (fun ⟨hs', ht'⟩ ↦ ⟨.consBwd e (ht'.trans (congrArg φ.vEquiv hs))
              (hs'.trans (congrArg φ.vEquiv ht)) qG, congrArg (e :: ·) hqG⟩)
        | consBwd e ht hs _ ih =>
          obtain ⟨qG, hqG⟩ := ih
          exact (φ.endpoints_or e).elim
            (fun ⟨hs', ht'⟩ ↦ ⟨.consBwd e (ht'.trans (congrArg φ.vEquiv ht))
              (hs'.trans (congrArg φ.vEquiv hs)) qG, congrArg (e :: ·) hqG⟩)
            (fun ⟨hs', ht'⟩ ↦ ⟨.consFwd e (hs'.trans (congrArg φ.vEquiv ht))
              (ht'.trans (congrArg φ.vEquiv hs)) qG, congrArg (e :: ·) hqG⟩)
      obtain ⟨pG, hpG⟩ := pushW p
      have hnil := isEdgeAcyclic_iff.mp hAcyc (φ.vEquiv u) pG (hpG ▸ hp)
      cases p with
      | nil _ => rfl
      | consFwd _ _ _ _ | consBwd _ _ _ _ => rw [hnil] at hpG; simp at hpG
    let _ : Fact (IsSegmentTree S rel) :=
      ⟨(isSegmentTree_iff S rel).mpr ⟨φ.isConnected_iff.mpr hConn, hAcycS⟩⟩
    exact ((SegmentMetricSpace.isometryEquivPoint S rel).trans
      φ.toIsometryEquiv).isGromovHyperbolicWith_iff.mp
      (Metric.IsRealTree.isGromovHyperbolicWith_zero (T := SegmentMetricSpace S rel))
  · have _ : IsEmpty BEdge := not_nonempty_iff.mp hE
    have hsub : Subsingleton G.Point := ⟨fun x y ↦ by
      rcases x with u | ⟨e, _⟩ | ⟨r, _⟩
      · rcases y with v | ⟨e, _⟩ | ⟨r, _⟩
        · obtain ⟨p⟩ := hConn.isPreconnected u v
          cases p with
          | nil _ => rfl
          | consFwd e _ _ _ | consBwd e _ _ _ => exact False.elim (IsEmpty.false e)
        · exact False.elim (IsEmpty.false e)
        · exact False.elim (IsEmpty.false r)
      · exact False.elim (IsEmpty.false e)
      · exact False.elim (IsEmpty.false r)⟩
    exact Metric.isGromovHyperbolicWith_iff_four_point.mpr ⟨le_rfl, fun x₁ x₂ x₃ x₄ ↦ by
      rw [hsub.elim x₁ x₂, hsub.elim x₃ x₄, hsub.elim x₂ x₄]; simp⟩
/-- Specialization of the infinite metric tree Gromov–Hausdorff theorem to arbitrary (possibly
infinite) metric-graph trees `IsTreeGraph G`. -/
theorem correspondenceEGHDist_isTreeGraph_eq_hausdorffEDist {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] (hT : IsTreeGraph G)
    {X : Set G.Point} (hX : X.Nonempty)
    (hbd : relativeBoundary X = ∅ ∨ ((relativeBoundary X).Nonempty ∧
      orientedHausdorffEDist (relativeBoundary X) X <
        Metric.hausdorffEDist X (Set.univ : Set G.Point))) :
    Metric.correspondenceEGHDist X G.Point =
      Metric.hausdorffEDist X (Set.univ : Set G.Point) := by
  obtain ⟨_, hEmpty, hAcyc⟩ := isTreeGraph_iff.mp hT
  let ms : MetricSpace G.Point :=
    { toPseudoMetricSpace := G.instPseudoMetricSpacePoint
      eq_of_dist_eq_zero := eq_of_dist_eq_zero_of_isEdgeAcyclic G hAcyc }
  let _ : MetricSpace G.Point := ms
  have _ : Metric.IsRealTree G.Point :=
    { toIsGeodesicSpace := isGeodesicSpace_of_isTreeGraph G hT
      isGromovHyperbolicWith_zero := isGromovHyperbolicWith_zero_of_isTreeGraph G hT }
  exact correspondenceEGHDist_eq_hausdorffEDist_of_relativeBoundary hX hbd
end InfiniteMetricTrees

/-! ### 3. Finite-Tree Boundary Identity and Gromov–Hausdorff Distance for Finite Metric Trees -/

section FiniteMetricTrees

private lemma combIso_image_treeBoundary {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type*}
    {G₁ : MetricGraph V₁ BEdge₁ Ray₁} {G₂ : MetricGraph V₂ BEdge₂ Ray₂}
    [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected] (φ : G₁.CombIso G₂) :
    φ.toIsometryEquiv '' treeBoundary G₁ = treeBoundary G₂ := by
  ext q; simp only [Set.mem_image, mem_treeBoundary_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨φ.vEquiv u, (φ.isLeaf_iff u).mpr hu, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨.vertex (φ.vEquiv.symm w), ⟨φ.vEquiv.symm w, ?_, rfl⟩, by simp⟩
    simpa using (φ.isLeaf_iff (φ.vEquiv.symm w)).mp (by simpa using hw)

private lemma dist_inl_pendant_tip {V' BEdge' : Type*}
    (G' : MetricGraph V' BEdge' Empty) [Fact G'.IsPreconnected]
    (v₀ : V') (L : ℝ) (hL : 0 < L) (x₁ : G'.Point) :
    dist (G'.pointedWedgeInl (MetricGraph.segmentGraph L hL) v₀ false x₁)
      (G'.pointedWedgeInr (MetricGraph.segmentGraph L hL) v₀ false (.vertex true)) =
      dist x₁ (.vertex v₀) + L := by
  rw [MetricGraph.dist_pointedWedgeInl_pointedWedgeInr, MetricGraph.dist_segmentGraph_false_true]

private lemma dist_lt_sum_pendant_tip {V' BEdge' : Type*}
    (G' : MetricGraph V' BEdge' Empty) [Fact G'.IsPreconnected] (v₀ : V') (L : ℝ) (hL : 0 < L)
    {x y : (G'.pointedWedge (MetricGraph.segmentGraph L hL) v₀ false).Point}
    (hx : x ≠ G'.pointedWedgeInr (MetricGraph.segmentGraph L hL) v₀ false (.vertex true))
    (hy : y ≠ G'.pointedWedgeInr (MetricGraph.segmentGraph L hL) v₀ false (.vertex true)) :
    let u := G'.pointedWedgeInr (MetricGraph.segmentGraph L hL) v₀ false (.vertex true)
    dist x y < dist x u + dist u y := by
  intro u; let S := MetricGraph.segmentGraph L hL
  let inl := G'.pointedWedgeInl S v₀ false; let inr := G'.pointedWedgeInr S v₀ false
  let iso := MetricGraph.segmentGraphIccIsometryEquiv L hL
  have hseg_coord : ∀ q : S.Point, dist (.vertex false) q = (iso q).1 ∧
      dist (inr q) u = L - (iso q).1 ∧ (inr q ≠ u → (iso q).1 < L) := fun q ↦
    ⟨by rw [← iso.dist_eq, Subtype.dist_eq, Real.dist_eq,
          MetricGraph.segmentGraphIccIsometryEquiv_vertex_false, zero_sub, abs_neg,
          abs_of_nonneg (iso q).2.1],
     by change dist (inr q) (inr (.vertex true)) = _
        rw [MetricGraph.dist_pointedWedgeInr_pointedWedgeInr, ← iso.dist_eq, Subtype.dist_eq,
          Real.dist_eq, MetricGraph.segmentGraphIccIsometryEquiv_vertex_true, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr (iso q).2.2)],
     fun hne ↦ lt_of_le_of_ne (iso q).2.2 fun heq ↦
       hne (congrArg inr (iso.injective (Subtype.ext heq)))⟩
  rcases G'.pointedWedge_point_mem_range_inl_or_inr S v₀ false x with ⟨x₁, rfl⟩ | ⟨q₁, rfl⟩ <;>
    rcases G'.pointedWedge_point_mem_range_inl_or_inr S v₀ false y with ⟨y₁, rfl⟩ | ⟨q₂, rfl⟩
  · have hd2 : dist u (inl y₁) = dist y₁ (.vertex v₀) + L := by
      rw [dist_comm]; exact dist_inl_pendant_tip G' v₀ L hL y₁
    rw [MetricGraph.dist_pointedWedgeInl_pointedWedgeInl, dist_inl_pendant_tip G' v₀ L hL x₁, hd2]
    linarith [dist_triangle x₁ (.vertex v₀) y₁, dist_comm (.vertex v₀) y₁]
  · obtain ⟨h0₂, h1₂, hlt₂⟩ := hseg_coord q₂
    have hd_xy : dist (inl x₁) (inr q₂) = dist x₁ (.vertex v₀) + (iso q₂).1 := by
      rw [MetricGraph.dist_pointedWedgeInl_pointedWedgeInr, h0₂]
    linarith [hlt₂ hy, dist_inl_pendant_tip G' v₀ L hL x₁, dist_comm u (inr q₂), h1₂]
  · obtain ⟨h0₁, h1₁, hlt₁⟩ := hseg_coord q₁
    have hd_xy : dist (inr q₁) (inl y₁) = dist y₁ (.vertex v₀) + (iso q₁).1 := by
      rw [dist_comm, MetricGraph.dist_pointedWedgeInl_pointedWedgeInr, h0₁]
    linarith [hlt₁ hx, dist_inl_pendant_tip G' v₀ L hL y₁, dist_comm u (inl y₁), h1₁]
  · obtain ⟨_, h1₁, hlt₁⟩ := hseg_coord q₁; obtain ⟨_, h1₂, hlt₂⟩ := hseg_coord q₂
    have hd_xy : dist (inr q₁) (inr q₂) = |(iso q₁).1 - (iso q₂).1| := by
      rw [MetricGraph.dist_pointedWedgeInr_pointedWedgeInr, ← iso.dist_eq,
        Subtype.dist_eq, Real.dist_eq]
    rw [hd_xy, h1₁, dist_comm u (inr q₂), h1₂]
    exact abs_lt.mpr ⟨by linarith [hlt₁ hx, hlt₂ hy], by linarith [hlt₁ hx, hlt₂ hy]⟩

/-- No leaf vertex of a finite metric tree lies in the open metric segment between two points
distinct from it. -/
theorem notMem_metricSegment_of_isLeaf {V BEdge Ray : Type*}
    {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected] (hT : G.IsMetricTree)
    {v : V} (hv : G.IsLeaf v) {x y : G.Point} (hx : x ≠ .vertex v) (hy : y ≠ .vertex v) :
    .vertex v ∉ Metric.metricSegment G.Point x y := by
  have _ : IsEmpty Ray := hT.isEmpty_ray
  obtain ⟨e₀, he₀, -⟩ := hv.existsUnique_incident_bEdge
  have hinc : ∀ e : BEdge, e ≠ e₀ → G.src e ≠ v ∧ G.tgt e ≠ v := fun _ ↦ hv.incident_ne he₀
  have hloop : G.src e₀ ≠ G.tgt e₀ := hT.src_ne_tgt e₀
  obtain ⟨w, hw⟩ : ∃ w : {u : V // u ≠ v}, s(G.src e₀, G.tgt e₀) = s(w.1, v) := by
    rcases he₀ with hs | ht
    · refine ⟨⟨G.tgt e₀, fun h ↦ hloop (hs.trans h.symm)⟩, ?_⟩; dsimp only; rw [hs, Sym2.eq_swap]
    · refine ⟨⟨G.src e₀, fun h ↦ hloop (h.trans ht.symm)⟩, ?_⟩; dsimp only; rw [ht]
  let G' := G.deleteLeaf v e₀ hinc
  have hT' : G'.IsMetricTree := MetricGraph.deleteLeaf_isMetricTree hT hinc he₀
  let _ : Fact G'.IsPreconnected := ⟨hT'.isPreconnected⟩
  let L := G.edgeLen e₀; have hL : 0 < L := G.edgeLen_pos e₀
  let _ : Fact (G'.attachLeafSegment w L hL).IsPreconnected :=
    ⟨(MetricGraph.isConnected_attachLeafSegment G' w L hL hT'.isPreconnected).isPreconnected⟩
  let φ := MetricGraph.deleteLeafAttachCombIso G v e₀ hinc w hw
  let ψ := G'.pointedWedgeRaylessCombIso (MetricGraph.segmentGraph L hL) w false
  let iso := ψ.symm.toIsometryEquiv.trans φ.toIsometryEquiv
  let u_tip := G'.pointedWedgeInr (MetricGraph.segmentGraph L hL) w false (.vertex true)
  have hu_eq : iso u_tip = .vertex v := by
    change φ.pointEquiv (ψ.symm.pointEquiv (.vertex (MetricGraph.wedgeVertexInr w false true))) = _
    rw [MetricGraph.wedgeVertexInr_of_ne w (by decide)]; rfl
  intro hmem
  rw [← hu_eq, ← iso.apply_symm_apply x, ← iso.apply_symm_apply y,
    iso.mem_metricSegment_iff, Metric.mem_metricSegment_iff] at hmem
  exact (dist_lt_sum_pendant_tip G' w L hL
    (fun h ↦ hx (by rw [← iso.apply_symm_apply x, h, hu_eq]))
    (fun h ↦ hy (by rw [← iso.apply_symm_apply y, h, hu_eq]))).ne hmem.symm

/-- On any finite metric tree, leaf vertices outside $X$ belong to the relative boundary
$\partial_X T$: $(\partial T) \setminus X \subseteq \partial_X T$. -/
theorem treeBoundary_sdiff_subset_relativeBoundary {V BEdge Ray : Type*}
    {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected] (hT : G.IsMetricTree) (X : Set G.Point) :
    treeBoundary G \ X ⊆ relativeBoundary X := by
  let _ : Fact G.IsMetricTree := ⟨hT⟩
  rintro _ ⟨hp_bd, hvX⟩; obtain ⟨v, hv, rfl⟩ := mem_treeBoundary_iff.mp hp_bd
  exact mem_relativeBoundary_iff_forall_notMem_metricSegment.mpr ⟨hvX, fun _ hx _ hy ↦
    notMem_metricSegment_of_isLeaf hT hv (fun h ↦ hvX (h ▸ hx)) (fun h ↦ hvX (h ▸ hy))⟩

private lemma isLeaf_pointedWedge_segment_tip {V' BEdge' : Type*}
    (G' : MetricGraph V' BEdge' Empty) (v₀ : V') (L : ℝ) (hL : 0 < L) :
    (G'.pointedWedge (MetricGraph.segmentGraph L hL) v₀ false).IsLeaf (.inr ⟨true, by decide⟩) := by
  let W := G'.pointedWedge (MetricGraph.segmentGraph L hL) v₀ false
  rw [MetricGraph.isLeaf_iff_nonempty_subsingleton_incidHalfEdge]
  have hht : W.tgt (.inr ()) = .inr ⟨true, by decide⟩ := by
    simp [W, MetricGraph.wedgeVertexInr_of_ne]
  refine ⟨⟨.inEdge (.inr ()) hht⟩, ⟨fun a b ↦ ?_⟩⟩
  have huniq : ∀ c : W.IncidHalfEdge (.inr ⟨true, by decide⟩), c = .inEdge (.inr ()) hht := by
    rintro (⟨_ | ⟨⟩, hs⟩ | ⟨_ | ⟨⟩, ht⟩ | ⟨r₁ | r₂, _⟩)
    · simp [W] at hs
    · simp [W] at hs
    · simp [W] at ht
    · rfl
    · exact Empty.elim r₁
    · exact Empty.elim r₂
  exact (huniq a).trans (huniq b).symm
private lemma isLeaf_pointedWedge_segment_inl_of_ne {V' BEdge' : Type*}
    {G' : MetricGraph V' BEdge' Empty} (v₀ : V') (L : ℝ) (hL : 0 < L)
    {ℓ : V'} (hℓ_ne : ℓ ≠ v₀) (hℓ : G'.IsLeaf ℓ) :
    (G'.pointedWedge (MetricGraph.segmentGraph L hL) v₀ false).IsLeaf (.inl ℓ) := by
  let W := G'.pointedWedge (MetricGraph.segmentGraph L hL) v₀ false
  obtain ⟨⟨h₀⟩, hsub⟩ := MetricGraph.isLeaf_iff_nonempty_subsingleton_incidHalfEdge.mp hℓ
  rw [MetricGraph.isLeaf_iff_nonempty_subsingleton_incidHalfEdge]
  let liftHE : G'.IncidHalfEdge ℓ → W.IncidHalfEdge (.inl ℓ)
    | .outEdge e hs => .outEdge (.inl e) (congrArg Sum.inl hs)
    | .inEdge e ht => .inEdge (.inl e) (congrArg Sum.inl ht)
    | .ray r _ => Empty.elim r
  refine ⟨⟨liftHE h₀⟩, ⟨fun a b ↦ ?_⟩⟩
  have hsurj : ∀ c : W.IncidHalfEdge (.inl ℓ), ∃ d : G'.IncidHalfEdge ℓ, liftHE d = c := by
    rintro (⟨e₁ | ⟨⟩, hs⟩ | ⟨e₁ | ⟨⟩, ht⟩ | ⟨r₁ | r₂, _⟩)
    · exact ⟨.outEdge e₁ (Sum.inl.inj hs), rfl⟩
    · simp only [W, MetricGraph.pointedWedge_src_inr, MetricGraph.segmentGraph_src,
        MetricGraph.wedgeVertexInr_self, Sum.inl.injEq] at hs; exact absurd hs.symm hℓ_ne
    · exact ⟨.inEdge e₁ (Sum.inl.inj ht), rfl⟩
    · simp [W, MetricGraph.wedgeVertexInr_of_ne] at ht
    · exact Empty.elim r₁
    · exact Empty.elim r₂
  obtain ⟨da, rfl⟩ := hsurj a; obtain ⟨db, rfl⟩ := hsurj b; rw [hsub.elim da db]
private lemma isLeaf_pointedWedge_segment_base_of_isEmpty {V' BEdge' : Type*} [IsEmpty BEdge']
    (G' : MetricGraph V' BEdge' Empty) (v₀ : V') (L : ℝ) (hL : 0 < L) :
    (G'.pointedWedge (MetricGraph.segmentGraph L hL) v₀ false).IsLeaf (.inl v₀) := by
  let W := G'.pointedWedge (MetricGraph.segmentGraph L hL) v₀ false
  rw [MetricGraph.isLeaf_iff_nonempty_subsingleton_incidHalfEdge]
  have hhs : W.src (.inr ()) = .inl v₀ := by simp [W]
  refine ⟨⟨.outEdge (.inr ()) hhs⟩, ⟨fun a b ↦ ?_⟩⟩
  have huniq : ∀ c : W.IncidHalfEdge (.inl v₀), c = .outEdge (.inr ()) hhs := by
    rintro (⟨e₁ | ⟨⟩, _⟩ | ⟨e₁ | ⟨⟩, ht⟩ | ⟨r₁ | r₂, _⟩)
    · exact False.elim (IsEmpty.false e₁)
    · rfl
    · exact False.elim (IsEmpty.false e₁)
    · simp [W, MetricGraph.wedgeVertexInr_of_ne] at ht
    · exact Empty.elim r₁
    · exact Empty.elim r₂
  exact (huniq a).trans (huniq b).symm
private lemma exists_leaf_extension_pointedWedge_segment {V' BEdge' : Type*}
    (G' : MetricGraph V' BEdge' Empty) [Fact G'.IsPreconnected] (hT' : G'.IsMetricTree)
    (ih : ∀ x₁ a₁ : G'.Point, x₁ ≠ a₁ →
      ∃ p' ∈ treeBoundary G', a₁ ∈ Metric.metricSegment G'.Point x₁ p')
    (v₀ : V') (L : ℝ) (hL : 0 < L)
    (x a : (G'.pointedWedge (MetricGraph.segmentGraph L hL) v₀ false).Point) (hxa : x ≠ a) :
    let W := G'.pointedWedge (MetricGraph.segmentGraph L hL) v₀ false
    ∃ p ∈ treeBoundary W, a ∈ Metric.metricSegment W.Point x p := by
  intro W; let S := MetricGraph.segmentGraph L hL
  let inl := G'.pointedWedgeInl S v₀ false; let inr := G'.pointedWedgeInr S v₀ false
  let iso := MetricGraph.segmentGraphIccIsometryEquiv L hL
  let u_tip : W.Point := inr (.vertex true)
  have hu_leaf : u_tip ∈ treeBoundary W :=
    mem_treeBoundary_iff.mpr ⟨.inr ⟨true, by decide⟩, isLeaf_pointedWedge_segment_tip G' v₀ L hL,
      by simp [u_tip, inr, MetricGraph.wedgeVertexInr_of_ne]⟩
  obtain ⟨ℓ₀, hℓ₀_bd⟩ : ∃ ℓ₀ : V', inl (.vertex ℓ₀) ∈ treeBoundary W := by
    by_cases hE : Nonempty BEdge'
    · obtain ⟨u₁, u₂, hu12, hℓ₁, hℓ₂⟩ := hT'.exists_two_leaves hE
      by_cases hu₁ : u₁ = v₀
      · exact ⟨u₂, mem_treeBoundary_iff.mpr ⟨.inl u₂,
          isLeaf_pointedWedge_segment_inl_of_ne v₀ L hL (fun h2 ↦ hu12 (hu₁.trans h2.symm)) hℓ₂,
          rfl⟩⟩
      · exact ⟨u₁, mem_treeBoundary_iff.mpr ⟨.inl u₁,
          isLeaf_pointedWedge_segment_inl_of_ne v₀ L hL hu₁ hℓ₁, rfl⟩⟩
    · have _ : IsEmpty BEdge' := not_nonempty_iff.mp hE
      exact ⟨v₀, mem_treeBoundary_iff.mpr ⟨.inl v₀,
        isLeaf_pointedWedge_segment_base_of_isEmpty G' v₀ L hL, rfl⟩⟩
  have hseg_coord : ∀ q : S.Point,
      dist (.vertex false) q = (iso q).1 ∧ dist (inr q) u_tip = L - (iso q).1 := fun q ↦
    ⟨by rw [← iso.dist_eq, Subtype.dist_eq, Real.dist_eq,
          MetricGraph.segmentGraphIccIsometryEquiv_vertex_false, zero_sub, abs_neg,
          abs_of_nonneg (iso q).2.1],
     by change dist (inr q) (inr (.vertex true)) = _
        rw [MetricGraph.dist_pointedWedgeInr_pointedWedgeInr, ← iso.dist_eq, Subtype.dist_eq,
          Real.dist_eq, MetricGraph.segmentGraphIccIsometryEquiv_vertex_true, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr (iso q).2.2)]⟩
  have hsplit : ∀ z : W.Point,
      (∃ z₁ : G'.Point, z = inl z₁) ∨ (∃ q : S.Point, 0 < (iso q).1 ∧ z = inr q) := fun z ↦ by
    rcases G'.pointedWedge_point_mem_range_inl_or_inr S v₀ false z with ⟨z₁, rfl⟩ | ⟨q, rfl⟩
    · exact Or.inl ⟨z₁, rfl⟩
    · rcases eq_or_lt_of_le (iso q).2.1 with ht0 | htpos
      · have hq0 : q = .vertex false := iso.injective (Subtype.ext ht0.symm)
        rw [hq0]; exact Or.inl ⟨.vertex v₀, by simp [inl]⟩
      · exact Or.inr ⟨q, htpos, rfl⟩
  rcases hsplit a with ⟨a₁, rfl⟩ | ⟨q_a, hta_pos, rfl⟩
  · rcases hsplit x with ⟨x₁, rfl⟩ | ⟨q_x, _, rfl⟩
    · obtain ⟨p', hp'_bd, ha₁_seg⟩ := ih x₁ a₁ (fun h ↦ hxa (congrArg inl h))
      obtain ⟨ℓ, hℓ, rfl⟩ := mem_treeBoundary_iff.mp hp'_bd
      have hseg_eq := Metric.mem_metricSegment_iff.mp ha₁_seg
      by_cases hℓv : ℓ = v₀
      · subst hℓv
        refine ⟨u_tip, hu_leaf, Metric.mem_metricSegment_iff.mpr ?_⟩
        linarith [MetricGraph.dist_pointedWedgeInl_pointedWedgeInl G' S ℓ false x₁ a₁,
          dist_inl_pendant_tip G' ℓ L hL a₁, dist_inl_pendant_tip G' ℓ L hL x₁]
      · refine ⟨inl (.vertex ℓ), mem_treeBoundary_iff.mpr
          ⟨.inl ℓ, isLeaf_pointedWedge_segment_inl_of_ne v₀ L hL hℓv hℓ, rfl⟩,
          Metric.mem_metricSegment_iff.mpr ?_⟩
        rwa [MetricGraph.dist_pointedWedgeInl_pointedWedgeInl,
          MetricGraph.dist_pointedWedgeInl_pointedWedgeInl,
          MetricGraph.dist_pointedWedgeInl_pointedWedgeInl]
    · obtain ⟨h0x, _⟩ := hseg_coord q_x
      by_cases ha₁v : a₁ = .vertex v₀
      · subst ha₁v
        refine ⟨inl (.vertex ℓ₀), hℓ₀_bd, Metric.mem_metricSegment_iff.mpr ?_⟩
        have h1 : dist (inr q_x) (inl (.vertex v₀)) = (iso q_x).1 := by
          rw [dist_comm, MetricGraph.dist_pointedWedgeInl_pointedWedgeInr, dist_self, zero_add, h0x]
        have h2 := MetricGraph.dist_pointedWedgeInl_pointedWedgeInl G' S v₀ false
          (.vertex v₀) (.vertex ℓ₀)
        have h3 : dist (inr q_x) (inl (.vertex ℓ₀)) =
            dist (MetricGraph.Point.vertex ℓ₀ : G'.Point) (.vertex v₀) + (iso q_x).1 := by
          rw [dist_comm, MetricGraph.dist_pointedWedgeInl_pointedWedgeInr, h0x]
        linarith [dist_comm (MetricGraph.Point.vertex v₀ : G'.Point) (.vertex ℓ₀)]
      · obtain ⟨p', hp'_bd, ha₁_seg⟩ := ih (.vertex v₀) a₁ (Ne.symm ha₁v)
        obtain ⟨ℓ, hℓ, rfl⟩ := mem_treeBoundary_iff.mp hp'_bd
        have hℓv : ℓ ≠ v₀ := fun h ↦ by
          subst h; let _ : Fact G'.HasPosInfEdgeLen := ⟨hT'.hasPosInfEdgeLen⟩
          rw [Metric.metricSegment_self, Set.mem_singleton_iff] at ha₁_seg; exact ha₁v ha₁_seg
        have hseg_eq := Metric.mem_metricSegment_iff.mp ha₁_seg
        refine ⟨inl (.vertex ℓ), mem_treeBoundary_iff.mpr
          ⟨.inl ℓ, isLeaf_pointedWedge_segment_inl_of_ne v₀ L hL hℓv hℓ, rfl⟩,
          Metric.mem_metricSegment_iff.mpr ?_⟩
        have h1 : dist (inr q_x) (inl a₁) = dist a₁ (.vertex v₀) + (iso q_x).1 := by
          rw [dist_comm, MetricGraph.dist_pointedWedgeInl_pointedWedgeInr, h0x]
        have h2 := MetricGraph.dist_pointedWedgeInl_pointedWedgeInl G' S v₀ false a₁ (.vertex ℓ)
        have h3 : dist (inr q_x) (inl (.vertex ℓ)) =
            dist (MetricGraph.Point.vertex ℓ : G'.Point) (.vertex v₀) + (iso q_x).1 := by
          rw [dist_comm, MetricGraph.dist_pointedWedgeInl_pointedWedgeInr, h0x]
        linarith [dist_comm (MetricGraph.Point.vertex v₀ : G'.Point) a₁,
          dist_comm (MetricGraph.Point.vertex v₀ : G'.Point) (.vertex ℓ)]
  · obtain ⟨h0a, h1a⟩ := hseg_coord q_a
    rcases hsplit x with ⟨x₁, rfl⟩ | ⟨q_x, _, rfl⟩
    · refine ⟨u_tip, hu_leaf, Metric.mem_metricSegment_iff.mpr ?_⟩
      have h1 : dist (inl x₁) (inr q_a) = dist x₁ (.vertex v₀) + (iso q_a).1 := by
        rw [MetricGraph.dist_pointedWedgeInl_pointedWedgeInr, h0a]
      linarith [h1a, dist_inl_pendant_tip G' v₀ L hL x₁]
    · obtain ⟨h0x, h1x⟩ := hseg_coord q_x
      have htx_ne : (iso q_x).1 ≠ (iso q_a).1 := fun heq ↦
        hxa (congrArg inr (iso.injective (Subtype.ext heq)))
      have hd_xa : dist (inr q_x) (inr q_a) = |(iso q_x).1 - (iso q_a).1| := by
        rw [MetricGraph.dist_pointedWedgeInr_pointedWedgeInr, ← iso.dist_eq,
          Subtype.dist_eq, Real.dist_eq]
      rcases lt_or_gt_of_ne htx_ne with hlt | hgt
      · refine ⟨u_tip, hu_leaf, Metric.mem_metricSegment_iff.mpr ?_⟩
        rw [hd_xa, abs_of_neg (sub_neg.mpr hlt), h1a, h1x]; ring
      · refine ⟨inl (.vertex ℓ₀), hℓ₀_bd, Metric.mem_metricSegment_iff.mpr ?_⟩
        have h2 : dist (inr q_a) (inl (.vertex ℓ₀)) =
            dist (MetricGraph.Point.vertex ℓ₀ : G'.Point) (.vertex v₀) + (iso q_a).1 := by
          rw [dist_comm, MetricGraph.dist_pointedWedgeInl_pointedWedgeInr, h0a]
        have h3 : dist (inr q_x) (inl (.vertex ℓ₀)) =
            dist (MetricGraph.Point.vertex ℓ₀ : G'.Point) (.vertex v₀) + (iso q_x).1 := by
          rw [dist_comm, MetricGraph.dist_pointedWedgeInl_pointedWedgeInr, h0x]
        rw [hd_xa, abs_of_pos (sub_pos.mpr hgt), h2, h3]; ring
private lemma combIso_transfer_leaf_extension {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type*}
    {G₁ : MetricGraph V₁ BEdge₁ Ray₁} {G₂ : MetricGraph V₂ BEdge₂ Ray₂}
    [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected] (φ : G₁.CombIso G₂)
    (ih₁ : ∀ x₁ a₁ : G₁.Point, x₁ ≠ a₁ →
      ∃ p₁ ∈ treeBoundary G₁, a₁ ∈ Metric.metricSegment G₁.Point x₁ p₁)
    (x₂ a₂ : G₂.Point) (hx₂a₂ : x₂ ≠ a₂) :
    ∃ p₂ ∈ treeBoundary G₂, a₂ ∈ Metric.metricSegment G₂.Point x₂ p₂ := by
  let iso := φ.toIsometryEquiv
  obtain ⟨p₁, hp₁, ha₁⟩ := ih₁ _ _ (fun h ↦ hx₂a₂ (iso.symm.injective h))
  refine ⟨iso p₁, combIso_image_treeBoundary φ ▸ Set.mem_image_of_mem _ hp₁, ?_⟩
  have hmem := iso.mem_metricSegment_iff.mpr ha₁
  rwa [iso.apply_symm_apply, iso.apply_symm_apply] at hmem
private lemma exists_mem_treeBoundary_mem_metricSegment_small
    {V' BEdge' Ray' : Type} {H : MetricGraph V' BEdge' Ray'}
    (hTH : H.IsMetricTree) [Fact H.IsPreconnected] (x' a' : H.Point) (hne : x' ≠ a') :
    ∃ p' ∈ treeBoundary H, a' ∈ Metric.metricSegment H.Point x' p' := by
  have hmain : ∀ [Fact H.IsPreconnected] (x' a' : H.Point), x' ≠ a' →
      ∃ p' ∈ treeBoundary H, a' ∈ Metric.metricSegment H.Point x' p' :=
    MetricGraph.IsMetricTree.induction
      (P := fun K ↦ ∀ [Fact K.IsPreconnected] (x' a' : K.Point), x' ≠ a' →
        ∃ p' ∈ treeBoundary K, a' ∈ Metric.metricSegment K.Point x' p')
      (fun x' a' hne ↦ absurd
        ((MetricGraph.trivialTree_point_eq_vertex x').trans
          (MetricGraph.trivialTree_point_eq_vertex a').symm) hne)
      (fun K hTK ihK v₀ L hL _ x' a' hne ↦ by
        let _ : Fact K.IsPreconnected := ⟨hTK.isPreconnected⟩
        exact combIso_transfer_leaf_extension
          (K.pointedWedgeRaylessCombIso (MetricGraph.segmentGraph L hL) v₀ false).symm
          (exists_leaf_extension_pointedWedge_segment K hTK ihK v₀ L hL) x' a' hne)
      (fun ψ ihK _ x' a' hne ↦ by
        let _ : Fact _ := ⟨ψ.isPreconnected_iff.mpr Fact.out⟩
        exact combIso_transfer_leaf_extension ψ ihK x' a' hne) hTH
  exact hmain x' a' hne
/-- Pendant-leaf geodesic extension on finite metric trees: for any distinct points $x \ne a$ in a
finite metric tree $G$, the geodesic ray from $x$ through $a$ extends to a leaf $p \in \partial T$
with $a \in [x, p]_T$. -/
theorem exists_mem_treeBoundary_mem_metricSegment {V BEdge Ray : Type*}
    {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected] (hT : G.IsMetricTree)
    {x a : G.Point} (hxa : x ≠ a) :
    ∃ p ∈ treeBoundary G, a ∈ Metric.metricSegment G.Point x p := by
  obtain ⟨G₀, hT₀, ⟨φ₀⟩⟩ := hT.exists_combIso_fin
  let _ : Fact G₀.IsPreconnected := ⟨hT₀.isPreconnected⟩
  exact combIso_transfer_leaf_extension φ₀
    (exists_mem_treeBoundary_mem_metricSegment_small hT₀) x a hxa
/-- Every relative-boundary point $a \in \partial_X T$ of a finite metric tree $G$ with respect to
a nonempty subset $X$ is dominated in distance to $X$ by some leaf $p \in \partial T$:
$\mathrm{infEDist}(a, X) \le \mathrm{infEDist}(p, X)$. -/
theorem exists_leaf_infEDist_ge_of_mem_relativeBoundary {V BEdge Ray : Type*}
    {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected] (hT : G.IsMetricTree)
    {X : Set G.Point} (hX : X.Nonempty) {a : G.Point} (ha : a ∈ relativeBoundary X) :
    ∃ p ∈ treeBoundary G, Metric.infEDist a X ≤ Metric.infEDist p X := by
  let _ : Fact G.IsMetricTree := ⟨hT⟩
  obtain ⟨haX, hall⟩ := mem_relativeBoundary_iff_forall_notMem_metricSegment.mp ha
  obtain ⟨x₀, hx₀⟩ := hX
  have hx₀a : x₀ ≠ a := fun h ↦ haX (h ▸ hx₀)
  obtain ⟨p, hp_bd, ha_seg⟩ := exists_mem_treeBoundary_mem_metricSegment hT hx₀a
  refine ⟨p, hp_bd, Metric.le_infEDist.mpr fun x hx ↦ ?_⟩
  rcases Metric.IsRealTree.metricSegment_subset_union x₀ x p ha_seg with h1 | h2
  · exact absurd h1 (hall x₀ hx₀ x hx)
  · have hxp := Metric.mem_metricSegment_iff.mp h2
    calc Metric.infEDist a X ≤ edist a x := Metric.infEDist_le_edist_of_mem hx
      _ = ENNReal.ofReal (dist a x) := edist_dist a x
      _ ≤ ENNReal.ofReal (dist p x) := ENNReal.ofReal_le_ofReal
          (by linarith [dist_comm x a, dist_comm x p, dist_nonneg (x := a) (y := p)])
      _ = edist p x := (edist_dist p x).symm
/-- Finite-tree oriented Hausdorff boundary identity (extended distance): for every finite metric
tree $G$ and nonempty subset $X \subseteq G$,
$\overrightarrow{d_H}(\partial T, X) = \overrightarrow{d_H}(\partial_X T, X)$. -/
theorem orientedHausdorffEDist_treeBoundary_eq_relativeBoundary {V BEdge Ray : Type*}
    {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected] (hT : G.IsMetricTree)
    {X : Set G.Point} (hX : X.Nonempty) :
    orientedHausdorffEDist (treeBoundary G) X = orientedHausdorffEDist (relativeBoundary X) X := by
  refine le_antisymm (orientedHausdorffEDist_le_iff.mpr fun p hp ↦ ?_)
    (orientedHausdorffEDist_le_iff.mpr fun a ha ↦ ?_)
  · by_cases hpX : p ∈ X
    · rw [Metric.infEDist_zero_of_mem hpX]; exact bot_le
    · exact infEDist_le_orientedHausdorffEDist_of_mem
        (treeBoundary_sdiff_subset_relativeBoundary hT X ⟨hp, hpX⟩)
  · obtain ⟨p, hp_bd, hle⟩ := exists_leaf_infEDist_ge_of_mem_relativeBoundary hT hX ha
    exact hle.trans (infEDist_le_orientedHausdorffEDist_of_mem hp_bd)
/-- Finite-tree oriented Hausdorff boundary identity (real distance): for every finite metric tree
$G$ and nonempty subset $X \subseteq G$,
$\overrightarrow{d_H}(\partial T, X) = \overrightarrow{d_H}(\partial_X T, X)$. -/
theorem orientedHausdorffDist_treeBoundary_eq_relativeBoundary {V BEdge Ray : Type*}
    {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected] (hT : G.IsMetricTree)
    {X : Set G.Point} (hX : X.Nonempty) :
    orientedHausdorffDist (treeBoundary G) X = orientedHausdorffDist (relativeBoundary X) X :=
  congrArg ENNReal.toReal (orientedHausdorffEDist_treeBoundary_eq_relativeBoundary hT hX)
/-- On any finite metric tree $G$ and nonempty subset $X \subseteq G$, the extended Hausdorff
distance $d_H(G, X)$ is finite. -/
theorem hausdorffEDist_univ_ne_top_of_isMetricTree {V BEdge Ray : Type*}
    {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected] (hT : G.IsMetricTree)
    {X : Set G.Point} (hX : X.Nonempty) :
    Metric.hausdorffEDist (Set.univ : Set G.Point) X ≠ ⊤ := by
  let _ : Fact G.IsConnected := ⟨hT.isConnected⟩
  let _ : Fact G.IsCompactGraph := ⟨hT.isCompactGraph⟩
  have _ : CompactSpace G.Point := G.compactSpace_of_isCompactGraph
  have hbdd : Bornology.IsBounded (Set.univ : Set G.Point) := isCompact_univ.isBounded
  exact Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded Set.univ_nonempty hX
    hbdd (hbdd.subset (Set.subset_univ X))
/-- On any finite metric tree $G$ and nonempty subset $X \subseteq G$, the extended oriented
Hausdorff distance $\overrightarrow{d_H}(\partial T, X)$ is finite. -/
theorem orientedHausdorffEDist_treeBoundary_ne_top_of_isMetricTree {V BEdge Ray : Type*}
    {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected] (hT : G.IsMetricTree)
    {X : Set G.Point} (hX : X.Nonempty) :
    orientedHausdorffEDist (treeBoundary G) X ≠ ⊤ :=
  ne_top_of_le_ne_top (hausdorffEDist_univ_ne_top_of_isMetricTree hT hX)
    ((orientedHausdorffEDist_mono_left (Set.subset_univ _) X).trans
      (orientedHausdorffEDist_le_hausdorffEDist _ _))
/-- Gromov–Hausdorff versus Hausdorff distance for finite metric trees (extended distance):
for any nonempty subset $X \subseteq G$ with $\overrightarrow{d_H}(\partial T, X) < d_H(G, X)$,
$d_{\mathrm{GH}}(G, X) = d_H(G, X)$. -/
theorem correspondenceEGHDist_eq_hausdorffEDist_of_isMetricTree {V BEdge Ray : Type*}
    {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected] (hT : G.IsMetricTree)
    {X : Set G.Point} (hX : X.Nonempty)
    (hlt : orientedHausdorffEDist (treeBoundary G) X <
      Metric.hausdorffEDist (Set.univ : Set G.Point) X) :
    Metric.correspondenceEGHDist G.Point X = Metric.hausdorffEDist (Set.univ : Set G.Point) X := by
  let _ : Fact G.IsMetricTree := ⟨hT⟩
  rw [Metric.correspondenceEGHDist_comm, Metric.hausdorffEDist_comm]
  refine correspondenceEGHDist_eq_hausdorffEDist_of_orientedHausdorffEDist_lt hX ?_
  rwa [← orientedHausdorffEDist_treeBoundary_eq_relativeBoundary hT hX, Metric.hausdorffEDist_comm]
/-- Gromov–Hausdorff versus Hausdorff distance for finite metric trees under real Hausdorff
inequality $\overrightarrow{d_H}(\partial T, X) < d_H(G, X)$ (extended conclusion). -/
theorem correspondenceEGHDist_eq_hausdorffEDist_of_isMetricTree_dist {V BEdge Ray : Type*}
    {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected] (hT : G.IsMetricTree)
    {X : Set G.Point} (hX : X.Nonempty)
    (hlt : orientedHausdorffDist (treeBoundary G) X <
      Metric.hausdorffDist (Set.univ : Set G.Point) X) :
    Metric.correspondenceEGHDist G.Point X = Metric.hausdorffEDist (Set.univ : Set G.Point) X := by
  let _ : Fact G.IsMetricTree := ⟨hT⟩
  rw [Metric.correspondenceEGHDist_comm, Metric.hausdorffEDist_comm]
  refine correspondenceEGHDist_eq_hausdorffEDist_of_orientedHausdorffDist_lt hX ?_
  rwa [← orientedHausdorffDist_treeBoundary_eq_relativeBoundary hT hX, Metric.hausdorffDist_comm]
/-- Gromov–Hausdorff versus Hausdorff distance for finite metric trees (real distance):
for any nonempty subset $X \subseteq G$ with $\overrightarrow{d_H}(\partial T, X) < d_H(G, X)$,
$d_{\mathrm{GH}}(G, X) = d_H(G, X)$. -/
theorem toReal_correspondenceEGHDist_eq_hausdorffDist_of_isMetricTree {V BEdge Ray : Type*}
    {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected] (hT : G.IsMetricTree)
    {X : Set G.Point} (hX : X.Nonempty)
    (hlt : orientedHausdorffDist (treeBoundary G) X <
      Metric.hausdorffDist (Set.univ : Set G.Point) X) :
    (Metric.correspondenceEGHDist G.Point X).toReal =
      Metric.hausdorffDist (Set.univ : Set G.Point) X := by
  rw [Metric.hausdorffDist, correspondenceEGHDist_eq_hausdorffEDist_of_isMetricTree_dist hT hX hlt]
end FiniteMetricTrees

/-! ### 4. Infinite Three-Ray Segment-Glued Tree and Benchmarks -/
section ThreeRayAndBenchmarks
/-- Countable segment family $[0, 1]$ indexed by $\mathrm{Fin}\,3 \times \mathbb{N}$ forming three
rays subdivided into unit segments. -/
def threeRaySegmentFamily : SegmentFamily (Fin 3 × ℕ) := ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ zero_lt_one⟩
/-- Left endpoint of every segment in `threeRaySegmentFamily` is `0`. -/
@[simp, grind =] theorem threeRaySegmentFamily_left (km : Fin 3 × ℕ) :
    threeRaySegmentFamily.left km = 0 := by rfl
/-- Right endpoint of every segment in `threeRaySegmentFamily` is `1`. -/
@[simp, grind =] theorem threeRaySegmentFamily_right (km : Fin 3 × ℕ) :
    threeRaySegmentFamily.right km = 1 := by rfl
private def threeRayEndpointCode (p : SegmentDisjointUnion threeRaySegmentFamily) :
    Option (Fin 3 × ℕ) :=
  if p.2.1 = 0 then (if p.1.2 = 0 then none else some (p.1.1, p.1.2 - 1)) else some p.1
/-- Endpoint gluing equivalence relation gluing the three rays $\mathrm{Fin}\,3 \times \mathbb{N}$
end-to-end along each ray and identifying their origins $(k, 0, 0)$ ($k \in \mathrm{Fin}\,3$). -/
def threeRayEndpointSetoid : EndpointSetoid threeRaySegmentFamily where
  toSetoid :=
    { r := fun p q ↦ p = q ∨ (threeRaySegmentFamily.IsSegmentEndpoint p ∧
          threeRaySegmentFamily.IsSegmentEndpoint q ∧
          threeRayEndpointCode p = threeRayEndpointCode q)
      iseqv :=
        { refl := fun _ ↦ Or.inl rfl
          symm := fun h ↦ h.elim (fun h1 ↦ Or.inl h1.symm)
            fun ⟨h1, h2, h3⟩ ↦ Or.inr ⟨h2, h1, h3.symm⟩
          trans := fun h12 h23 ↦ by
            rcases h12 with rfl | ⟨hp, hq, hpq⟩
            · exact h23
            · rcases h23 with rfl | ⟨_, hr, hqr⟩
              · exact Or.inr ⟨hp, hq, hpq⟩
              · exact Or.inr ⟨hp, hr, hpq.trans hqr⟩ } }
  eq_or_endpoints h := h.imp id fun ⟨hp, hq, _⟩ ↦ ⟨hp, hq⟩
private abbrev ThreeRayGraph := toMetricGraph threeRaySegmentFamily threeRayEndpointSetoid
private def threeRayVertexToFun
    (w : GraphVertex threeRaySegmentFamily threeRayEndpointSetoid) : Option (Fin 3 × ℕ) :=
  Quotient.liftOn w.1 threeRayEndpointCode fun _ _ hpq ↦
    hpq.elim (fun h ↦ h ▸ rfl) fun ⟨_, _, h⟩ ↦ h
private def threeRayVertexEquiv :
    GraphVertex threeRaySegmentFamily threeRayEndpointSetoid ≃ Option (Fin 3 × ℕ) where
  toFun := threeRayVertexToFun
  invFun
    | none => srcGraphVertex threeRaySegmentFamily threeRayEndpointSetoid (0, 0)
    | some km => tgtGraphVertex threeRaySegmentFamily threeRayEndpointSetoid km
  left_inv w := by
    obtain ⟨p, hp, hpw⟩ := (mem_graphVertices_iff _ _).mp w.2
    have hval : threeRayVertexToFun w = threeRayEndpointCode p := by
      dsimp only [threeRayVertexToFun]; rw [← hpw, segmentProj_def]; rfl
    dsimp only; rw [hval]
    rcases threeRaySegmentFamily.isSegmentEndpoint_iff.mp hp with h0 | h1
    · have h0' : p.2.1 = 0 := h0.trans (threeRaySegmentFamily_left p.1)
      by_cases hm : p.1.2 = 0
      · have hc : threeRayEndpointCode p = none := by simp [threeRayEndpointCode, h0', hm]
        rw [hc]; ext; rw [srcGraphVertex_val_eq, ← hpw, segmentProj_eq_iff]
        exact Or.inr ⟨threeRaySegmentFamily.isSegmentEndpoint_iff.mpr (Or.inl rfl), hp,
          by simp [threeRayEndpointCode, h0', hm]⟩
      · have hc : threeRayEndpointCode p = some (p.1.1, p.1.2 - 1) := by
          simp [threeRayEndpointCode, h0', hm]
        rw [hc]; ext; rw [tgtGraphVertex_val_eq, ← hpw, segmentProj_eq_iff]
        exact Or.inr ⟨threeRaySegmentFamily.isSegmentEndpoint_iff.mpr (Or.inr rfl), hp,
          by simp [threeRayEndpointCode, h0', hm]⟩
    · have h1' : p.2.1 = 1 := h1.trans (threeRaySegmentFamily_right p.1)
      have hne : p.2.1 ≠ 0 := by linarith
      have hc : threeRayEndpointCode p = some p.1 := by simp [threeRayEndpointCode, hne]
      rw [hc]; ext; rw [tgtGraphVertex_val_eq, ← hpw, segmentProj_eq_iff]
      exact Or.inr ⟨threeRaySegmentFamily.isSegmentEndpoint_iff.mpr (Or.inr rfl), hp,
        by simp [threeRayEndpointCode, hne]⟩
  right_inv
    | none => by
      dsimp only [threeRayVertexToFun]; rw [srcGraphVertex_val_eq, segmentProj_def]
      change threeRayEndpointCode _ = none; simp [threeRayEndpointCode]
    | some km => by
      dsimp only [threeRayVertexToFun]; rw [tgtGraphVertex_val_eq, segmentProj_def]
      change threeRayEndpointCode _ = some km; simp [threeRayEndpointCode]
@[simp] private lemma threeRayVertexEquiv_src (km : Fin 3 × ℕ) :
    threeRayVertexEquiv (srcGraphVertex threeRaySegmentFamily threeRayEndpointSetoid km) =
      if km.2 = 0 then none else some (km.1, km.2 - 1) := by
  change threeRayVertexToFun _ = _; dsimp only [threeRayVertexToFun]
  rw [srcGraphVertex_val_eq, segmentProj_def]
  change threeRayEndpointCode _ = _; simp [threeRayEndpointCode]
@[simp] private lemma threeRayVertexEquiv_tgt (km : Fin 3 × ℕ) :
    threeRayVertexEquiv (tgtGraphVertex threeRaySegmentFamily threeRayEndpointSetoid km) =
      some km := by
  change threeRayVertexToFun _ = _; dsimp only [threeRayVertexToFun]
  rw [tgtGraphVertex_val_eq, segmentProj_def]
  change threeRayEndpointCode _ = _; simp [threeRayEndpointCode]
private def threeRayWalkFromOrigin (k : Fin 3) :
    ∀ n : ℕ, ThreeRayGraph.Walk (threeRayVertexEquiv.symm none)
      (threeRayVertexEquiv.symm (some (k, n)))
  | 0 => .consFwd (k, 0) (threeRayVertexEquiv.injective (by simp))
      (threeRayVertexEquiv.injective (by simp)) (.nil _)
  | n + 1 => (threeRayWalkFromOrigin k n).append (.consFwd (k, n + 1)
      (threeRayVertexEquiv.injective (by simp)) (threeRayVertexEquiv.injective (by simp)) (.nil _))
private def threeRayOnBranch (e₀ : Fin 3 × ℕ) : Option (Fin 3 × ℕ) → Bool
  | none => false | some (k, n) => decide (k = e₀.1 ∧ e₀.2 ≤ n)
private lemma threeRayOnBranch_step (e₀ e : Fin 3 × ℕ) :
    xor (threeRayOnBranch e₀ (threeRayVertexEquiv (ThreeRayGraph.src e))) (decide (e = e₀)) =
      threeRayOnBranch e₀ (threeRayVertexEquiv (ThreeRayGraph.tgt e)) := by
  rcases e with ⟨k, _ | n⟩ <;> rcases e₀ with ⟨k₀, m₀⟩
  · simp only [toMetricGraph_src, threeRayVertexEquiv_src, ↓reduceIte, threeRayOnBranch,
      Bool.false_xor, toMetricGraph_tgt, threeRayVertexEquiv_tgt, Prod.mk.injEq, Nat.le_zero]
    by_cases hk : k = k₀ <;> by_cases hm : m₀ = 0 <;> simp [hk, hm, eq_comm]
  · simp only [toMetricGraph_src, threeRayVertexEquiv_src, Nat.add_one_ne_zero, ↓reduceIte,
      Nat.add_sub_cancel, threeRayOnBranch, toMetricGraph_tgt, threeRayVertexEquiv_tgt,
      Prod.mk.injEq]
    by_cases hk : k = k₀
    · subst hk; simp only [true_and]
      by_cases h1 : m₀ ≤ n
      · simp [h1, show n + 1 ≠ m₀ by omega, show m₀ ≤ n + 1 by omega]
      · by_cases h2 : n + 1 = m₀
        · subst h2; simp [h1]
        · simp [h1, h2, show ¬ m₀ ≤ n + 1 by omega]
    · simp [hk]
private lemma threeRayOnBranch_walk (e₀ : Fin 3 × ℕ) {u v} (p : ThreeRayGraph.Walk u v)
    (hnodup : p.edges.Nodup) :
    threeRayOnBranch e₀ (threeRayVertexEquiv v) =
      xor (threeRayOnBranch e₀ (threeRayVertexEquiv u)) (decide (e₀ ∈ p.edges)) := by
  induction p with
  | nil _ => simp
  | consFwd e hs ht q ih =>
    obtain ⟨hne, hq⟩ := List.nodup_cons.mp hnodup
    have hstep := threeRayOnBranch_step e₀ e; rw [hs, ht] at hstep
    have hedges : (MetricGraph.Walk.consFwd e hs ht q).edges = e :: q.edges := rfl
    simp only [hedges, List.mem_cons, ih hq, ← hstep]
    by_cases he : e = e₀
    · subst he; cases threeRayOnBranch _ _ <;> simp [hne]
    · cases threeRayOnBranch _ _ <;> by_cases hm : e₀ ∈ q.edges <;> simp [he, Ne.symm he, hm]
  | consBwd e ht hs q ih =>
    obtain ⟨hne, hq⟩ := List.nodup_cons.mp hnodup
    have hstep := threeRayOnBranch_step e₀ e; rw [hs, ht] at hstep
    have hedges : (MetricGraph.Walk.consBwd e ht hs q).edges = e :: q.edges := rfl
    simp only [hedges, List.mem_cons, ih hq, ← hstep]
    by_cases he : e = e₀
    · subst he; cases threeRayOnBranch _ _ <;> simp [hne]
    · cases threeRayOnBranch _ _ <;> by_cases hm : e₀ ∈ q.edges <;> simp [he, Ne.symm he, hm]
/-- The infinite three-ray segment-glued space `SegmentMetricSpace threeRaySegmentFamily
threeRayEndpointSetoid` is a valid segment-glued metric tree (`IsSegmentTree`). -/
theorem isSegmentTree_threeRay : IsSegmentTree threeRaySegmentFamily threeRayEndpointSetoid := by
  rw [isSegmentTree_iff]
  refine ⟨⟨⟨threeRayVertexEquiv.symm none⟩, fun u v ↦ ?_⟩, isEdgeAcyclic_iff.mpr fun u p hp ↦ ?_⟩
  · have hwalk : ∀ w, Nonempty (ThreeRayGraph.Walk (threeRayVertexEquiv.symm none) w) := fun w ↦ by
      rcases h : threeRayVertexEquiv w with _ | ⟨k, n⟩
      · rw [← threeRayVertexEquiv.symm_apply_apply w, h]; exact ⟨.nil _⟩
      · rw [← threeRayVertexEquiv.symm_apply_apply w, h]; exact ⟨threeRayWalkFromOrigin k n⟩
    exact ⟨(hwalk u).some.reverse.append (hwalk v).some⟩
  · cases p with
    | nil _ => rfl
    | consFwd e _ _ _ | consBwd e _ _ _ => have hw := threeRayOnBranch_walk e _ hp; simp at hw
instance instFactIsSegmentTreeThreeRay :
    Fact (IsSegmentTree threeRaySegmentFamily threeRayEndpointSetoid) := ⟨isSegmentTree_threeRay⟩
/-- The finite-leaf boundary $\partial T$ of the infinite three-ray segment-glued tree is empty. -/
@[simp] theorem segmentTreeBoundary_threeRay_eq_empty :
    segmentTreeBoundary threeRaySegmentFamily threeRayEndpointSetoid = ∅ := by
  have hG : treeBoundary ThreeRayGraph = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
    obtain ⟨v, hv, rfl⟩ := mem_treeBoundary_iff.mp hp
    obtain ⟨_, hsub⟩ := MetricGraph.isLeaf_iff_nonempty_subsingleton_incidHalfEdge.mp hv
    rcases h : threeRayVertexEquiv v with _ | ⟨k, n⟩
    · have hs0 : ThreeRayGraph.src (0, 0) = v := threeRayVertexEquiv.injective (by simp [h])
      have hs1 : ThreeRayGraph.src (1, 0) = v := threeRayVertexEquiv.injective (by simp [h])
      have heq := hsub.elim (.outEdge (0, 0) hs0) (.outEdge (1, 0) hs1)
      injection heq with he; injection he with hk; exact absurd hk (by decide)
    · have ht0 : ThreeRayGraph.tgt (k, n) = v := threeRayVertexEquiv.injective (by simp [h])
      have hs1 : ThreeRayGraph.src (k, n + 1) = v := threeRayVertexEquiv.injective (by simp [h])
      cases hsub.elim (.inEdge (k, n) ht0) (.outEdge (k, n + 1) hs1)
  rw [segmentTreeBoundary_def, hG, Set.preimage_empty]
private def threeRayFVertex (k₀ : Fin 3)
    (v : GraphVertex threeRaySegmentFamily threeRayEndpointSetoid) : ℝ :=
  match threeRayVertexEquiv v with | none => 0 | some (k, n) => if k = k₀ then (n : ℝ) + 1 else 0
private def threeRayBranchCoord (k₀ : Fin 3) : ThreeRayGraph.Point → ℝ :=
  ThreeRayGraph.mkFun (threeRayFVertex k₀)
    (fun km t ↦ if km.1 = k₀ then (km.2 : ℝ) + t else 0) Empty.elim
private lemma threeRayEdgeLen_eq_one (km : Fin 3 × ℕ) : ThreeRayGraph.edgeLen km = 1 := by
  rw [toMetricGraph_edgeLen, SegmentFamily.segLen_def]; simp
private lemma threeRayBranchCoord_edgeMap (k₀ : Fin 3) (km : Fin 3 × ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (ThreeRayGraph.edgeLen km)) :
    threeRayBranchCoord k₀ (ThreeRayGraph.edgeMap km t) =
      if km.1 = k₀ then (km.2 : ℝ) + t else 0 := by
  apply ThreeRayGraph.mkFun_edgeMap _ _ Empty.elim km _ _ ht
  · dsimp only [threeRayFVertex]; rcases km with ⟨k, _ | n⟩
    · simp
    · simp only [toMetricGraph_src, threeRayVertexEquiv_src, Nat.add_one_ne_zero, ↓reduceIte,
        Nat.add_sub_cancel]; push_cast; split_ifs <;> ring
  · dsimp only [threeRayFVertex]; rw [threeRayEdgeLen_eq_one]; simp
private lemma threeRayBranchCoord_nonneg (k₀ : Fin 3) (p : ThreeRayGraph.Point) :
    0 ≤ threeRayBranchCoord k₀ p := by
  cases p with
  | ray r _ => exact Empty.elim r
  | vertex v =>
    change 0 ≤ threeRayFVertex k₀ v; dsimp only [threeRayFVertex]
    rcases threeRayVertexEquiv v with _ | ⟨k, n⟩
    · exact le_rfl
    · dsimp only; split_ifs <;> positivity
  | edge km t =>
    rw [← ThreeRayGraph.edgeMap_coe_Ioo km t,
      threeRayBranchCoord_edgeMap k₀ km ⟨t.2.1.le, t.2.2.le⟩]
    split_ifs
    · linarith [t.2.1, Nat.cast_nonneg (α := ℝ) km.2]
    · exact le_rfl
private lemma dist_origin_add_le_dist_of_branch2 {x a : ThreeRayGraph.Point}
    (hx : threeRayBranchCoord 2 x = 0) (ha : 0 < threeRayBranchCoord 2 a) :
    let o : ThreeRayGraph.Point := .vertex (threeRayVertexEquiv.symm none)
    dist x o + threeRayBranchCoord 2 a ≤ dist x a := by
  intro o
  let pot : ThreeRayGraph.Point → ℝ :=
    fun p ↦ threeRayBranchCoord 2 p - (threeRayBranchCoord 0 p + threeRayBranchCoord 1 p)
  have hlip : ∀ p q : ThreeRayGraph.Point, |pot q - pot p| ≤ dist p q :=
    ThreeRayGraph.abs_sub_le_dist_of_edge_ray_lipschitz (f := pot)
      (fun ⟨k, m⟩ s hs t ht ↦ by
        simp only [pot, threeRayBranchCoord_edgeMap _ (k, m) hs,
          threeRayBranchCoord_edgeMap _ (k, m) ht]
        fin_cases k
        · simp only [Fin.zero_eta, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_ne_one, add_zero,
            zero_sub, neg_add_rev, add_sub_add_right_eq_sub, sub_neg_eq_add]
          rw [show (-t + s : ℝ) = -(t - s) by ring, abs_neg]
        · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, one_ne_zero, zero_add,
            zero_sub, neg_add_rev, add_sub_add_right_eq_sub, sub_neg_eq_add]
          rw [show (-t + s : ℝ) = -(t - s) by ring, abs_neg]
        · simp) (fun r ↦ r.elim)
  have hstep1 : ∀ km : Fin 3 × ℕ,
      dist (MetricGraph.Point.vertex (ThreeRayGraph.src km) : ThreeRayGraph.Point)
        (.vertex (ThreeRayGraph.tgt km)) ≤ 1 := fun km ↦ by
    have hraw := ThreeRayGraph.dist_edgeMap_le km 0 1
    rw [ThreeRayGraph.edgeMap_zero, ← threeRayEdgeLen_eq_one km, ThreeRayGraph.edgeMap_edgeLen,
      threeRayEdgeLen_eq_one km] at hraw
    simpa only [sub_zero, abs_neg, abs_one] using hraw
  have hrad_ub : ∀ k : Fin 3, ∀ n : ℕ,
      dist o (.vertex (threeRayVertexEquiv.symm (some (k, n)))) ≤ (n : ℝ) + 1 := by
    intro k n; induction n with
    | zero =>
      have h0 := hstep1 (k, 0)
      rw [show ThreeRayGraph.src (k, 0) = threeRayVertexEquiv.symm none from
        threeRayVertexEquiv.injective (by simp),
        show ThreeRayGraph.tgt (k, 0) = threeRayVertexEquiv.symm (some (k, 0)) from
        threeRayVertexEquiv.injective (by simp)] at h0; norm_num; exact h0
    | succ n ih =>
      have h0 := hstep1 (k, n + 1)
      rw [show ThreeRayGraph.src (k, n + 1) = threeRayVertexEquiv.symm (some (k, n)) from
        threeRayVertexEquiv.injective (by simp),
        show ThreeRayGraph.tgt (k, n + 1) = threeRayVertexEquiv.symm (some (k, n + 1)) from
        threeRayVertexEquiv.injective (by simp)] at h0
      push_cast; linarith [dist_triangle o (.vertex (threeRayVertexEquiv.symm (some (k, n))))
        (.vertex (threeRayVertexEquiv.symm (some (k, n + 1))))]
  have hxo_le : dist x o ≤ threeRayBranchCoord 0 x + threeRayBranchCoord 1 x := by
    rw [dist_comm]; cases x with
    | ray r _ => exact Empty.elim r
    | vertex v =>
      have hv_eq : v = threeRayVertexEquiv.symm (threeRayVertexEquiv v) :=
        (threeRayVertexEquiv.symm_apply_apply v).symm
      change threeRayFVertex 2 v = 0 at hx
      change dist o (.vertex v) ≤ threeRayFVertex 0 v + threeRayFVertex 1 v
      dsimp only [threeRayFVertex] at hx ⊢
      rcases h : threeRayVertexEquiv v with _ | ⟨k, n⟩
      · rw [hv_eq, h, dist_self]; norm_num
      · rw [h] at hx; rw [hv_eq, h]; fin_cases k
        · simpa using hrad_ub 0 n
        · simpa using hrad_ub 1 n
        · simp only [Fin.reduceFinMk, Fin.isValue, ↓reduceIte] at hx; linarith
    | edge km t =>
      have ht_Icc : t.1 ∈ Set.Icc 0 (ThreeRayGraph.edgeLen km) := ⟨t.2.1.le, t.2.2.le⟩
      rw [← ThreeRayGraph.edgeMap_coe_Ioo km t, threeRayBranchCoord_edgeMap 2 km ht_Icc] at hx
      have hsum : threeRayBranchCoord 0 (.edge km t) + threeRayBranchCoord 1 (.edge km t) =
          (km.2 : ℝ) + t.1 := by
        rw [← ThreeRayGraph.edgeMap_coe_Ioo km t, threeRayBranchCoord_edgeMap 0 km ht_Icc,
          threeRayBranchCoord_edgeMap 1 km ht_Icc]
        rcases km with ⟨k, m⟩; fin_cases k
        · simp
        · simp
        · simp only [Fin.reduceFinMk, Fin.isValue, ↓reduceIte] at hx
          linarith [t.2.1, Nat.cast_nonneg (α := ℝ) m]
      have hd_src_p : dist (MetricGraph.Point.vertex (ThreeRayGraph.src km) : ThreeRayGraph.Point)
          (.edge km t) ≤ t.1 := by
        have hraw := ThreeRayGraph.dist_edgeMap_le km 0 t.1
        rwa [ThreeRayGraph.edgeMap_zero, ThreeRayGraph.edgeMap_coe_Ioo, sub_zero,
          abs_of_pos t.2.1] at hraw
      have hd_o_src : dist o (.vertex (ThreeRayGraph.src km)) ≤ km.2 := by
        rcases km with ⟨k, _ | n⟩
        · rw [show ThreeRayGraph.src (k, 0) = threeRayVertexEquiv.symm none from
            threeRayVertexEquiv.injective (by simp)]; simp [o]
        · rw [show ThreeRayGraph.src (k, n + 1) = threeRayVertexEquiv.symm (some (k, n)) from
            threeRayVertexEquiv.injective (by simp)]; push_cast; exact hrad_ub k n
      rw [hsum]; linarith [dist_triangle o (.vertex (ThreeRayGraph.src km)) (.edge km t)]
  have ha01 : threeRayBranchCoord 0 a = 0 ∧ threeRayBranchCoord 1 a = 0 := by
    cases a with
    | ray r _ => exact Empty.elim r
    | vertex v =>
      change 0 < threeRayFVertex 2 v at ha
      change threeRayFVertex 0 v = 0 ∧ threeRayFVertex 1 v = 0
      dsimp only [threeRayFVertex] at ha ⊢
      rcases h : threeRayVertexEquiv v with _ | ⟨k, n⟩
      · rw [h] at ha; linarith
      · rw [h] at ha; dsimp only at ha ⊢; fin_cases k
        · simp only [Fin.zero_eta, Fin.isValue, Fin.reduceEq, ↓reduceIte] at ha; linarith
        · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte] at ha; linarith
        · simp
    | edge km t =>
      have ht_Icc : t.1 ∈ Set.Icc 0 (ThreeRayGraph.edgeLen km) := ⟨t.2.1.le, t.2.2.le⟩
      rw [← ThreeRayGraph.edgeMap_coe_Ioo km t, threeRayBranchCoord_edgeMap 2 km ht_Icc] at ha
      rw [← ThreeRayGraph.edgeMap_coe_Ioo km t, threeRayBranchCoord_edgeMap 0 km ht_Icc,
        threeRayBranchCoord_edgeMap 1 km ht_Icc]
      rcases km with ⟨k, m⟩; fin_cases k
      · simp only [Fin.zero_eta, Fin.isValue, Fin.reduceEq, ↓reduceIte] at ha; linarith
      · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte] at ha; linarith
      · simp
  linarith [(le_abs_self (pot a - pot x)).trans (hlip x a),
    show pot x = -(threeRayBranchCoord 0 x + threeRayBranchCoord 1 x) by simp [pot, hx],
    show pot a = threeRayBranchCoord 2 a by simp [pot, ha01.1, ha01.2]]
/-- Union of two rays (branches $0$ and $1$) in the infinite three-ray segment-glued metric tree
`SegmentMetricSpace threeRaySegmentFamily threeRayEndpointSetoid`. -/
def threeRayTwoRays : Set (SegmentMetricSpace threeRaySegmentFamily threeRayEndpointSetoid) :=
  (SegmentMetricSpace.isometryEquivPoint threeRaySegmentFamily threeRayEndpointSetoid) ⁻¹'
    {p | threeRayBranchCoord 2 p = 0}
@[simp] private lemma mem_threeRayTwoRays_iff
    {x : SegmentMetricSpace threeRaySegmentFamily threeRayEndpointSetoid} :
    x ∈ threeRayTwoRays ↔ threeRayBranchCoord 2
      (SegmentMetricSpace.isometryEquivPoint threeRaySegmentFamily threeRayEndpointSetoid x) = 0 :=
  Iff.rfl
/-- `threeRayTwoRays` is nonempty (it contains the common origin of the three rays). -/
theorem threeRayTwoRays_nonempty : threeRayTwoRays.Nonempty := by
  let iso := SegmentMetricSpace.isometryEquivPoint threeRaySegmentFamily threeRayEndpointSetoid
  refine ⟨iso.symm (.vertex (threeRayVertexEquiv.symm none)), ?_⟩
  rw [mem_threeRayTwoRays_iff, iso.apply_symm_apply]
  change threeRayFVertex 2 (threeRayVertexEquiv.symm none) = 0; simp [threeRayFVertex]
/-- For $X = \text{union of two rays}$ in the infinite three-ray segment-glued tree $T$, the
relative boundary $\partial_X T$ equals the entire third open ray $T \setminus X$. -/
theorem relativeBoundary_threeRayTwoRays_eq :
    relativeBoundary threeRayTwoRays = Set.univ \ threeRayTwoRays := by
  let iso := SegmentMetricSpace.isometryEquivPoint threeRaySegmentFamily threeRayEndpointSetoid
  refine Set.Subset.antisymm (fun _ h ↦ ⟨Set.mem_univ _, (mem_relativeBoundary_iff.mp h).1⟩)
    fun z hz ↦ ?_
  have hzX : z ∉ threeRayTwoRays := hz.2
  rw [mem_relativeBoundary_iff_forall_notMem_metricSegment]
  refine ⟨hzX, fun x hx y hy hz_seg ↦ ?_⟩
  have hzne : threeRayBranchCoord 2 (iso z) ≠ 0 := mt mem_threeRayTwoRays_iff.mpr hzX
  have ha_pos : 0 < threeRayBranchCoord 2 (iso z) :=
    lt_of_le_of_ne (threeRayBranchCoord_nonneg 2 _) hzne.symm
  have hmem := Metric.mem_metricSegment_iff.mp (iso.mem_metricSegment_iff.mpr hz_seg)
  let o : ThreeRayGraph.Point := .vertex (threeRayVertexEquiv.symm none)
  have h1 := dist_origin_add_le_dist_of_branch2 (mem_threeRayTwoRays_iff.mp hx) ha_pos
  have h2 := dist_origin_add_le_dist_of_branch2 (mem_threeRayTwoRays_iff.mp hy) ha_pos
  linarith [dist_triangle (iso x) o (iso y), dist_comm o (iso y), dist_comm (iso y) (iso z)]
/-- For $X = \text{union of two rays}$ in the infinite three-ray tree $T$, $\partial_X T \ne
\emptyset$ even though $\partial T = \emptyset$, separating $\partial T$ from $\partial_X T$ on
infinite metric trees. -/
theorem relativeBoundary_threeRayTwoRays_nonempty :
    (relativeBoundary threeRayTwoRays).Nonempty := by
  let iso := SegmentMetricSpace.isometryEquivPoint threeRaySegmentFamily threeRayEndpointSetoid
  rw [relativeBoundary_threeRayTwoRays_eq]
  refine ⟨iso.symm (.vertex (threeRayVertexEquiv.symm (some (2, 0)))), Set.mem_univ _, ?_⟩
  rw [mem_threeRayTwoRays_iff, iso.apply_symm_apply]
  change threeRayFVertex 2 (threeRayVertexEquiv.symm (some (2, 0))) ≠ 0; simp [threeRayFVertex]
/-- On the infinite three-ray tree $T$ with $X = \text{two rays}$,
$\overrightarrow{d_H}(\partial T, X) = 0 \ne \overrightarrow{d_H}(\partial_X T, X)$,
demonstrating that the finite-tree boundary identity fails on infinite metric trees. -/
theorem orientedHausdorffEDist_segmentTreeBoundary_ne_relativeBoundary_threeRay :
    orientedHausdorffEDist
      (segmentTreeBoundary threeRaySegmentFamily threeRayEndpointSetoid) threeRayTwoRays ≠
      orientedHausdorffEDist (relativeBoundary threeRayTwoRays) threeRayTwoRays := by
  rw [segmentTreeBoundary_threeRay_eq_empty, orientedHausdorffEDist_empty_left]
  intro heq
  let iso := SegmentMetricSpace.isometryEquivPoint threeRaySegmentFamily threeRayEndpointSetoid
  let z₀ := iso.symm (.vertex (threeRayVertexEquiv.symm (some (2, 0))))
  have hz₀_pos : threeRayBranchCoord 2 (iso z₀) = 1 := by
    simp only [z₀, iso.apply_symm_apply]
    change threeRayFVertex 2 (threeRayVertexEquiv.symm (some (2, 0))) = 1; simp [threeRayFVertex]
  have hz₀_bd : z₀ ∈ relativeBoundary threeRayTwoRays := by
    rw [relativeBoundary_threeRayTwoRays_eq]
    exact ⟨Set.mem_univ _, fun h ↦ by have := mem_threeRayTwoRays_iff.mp h; linarith⟩
  have h1_le : (1 : ℝ≥0∞) ≤ Metric.infEDist z₀ threeRayTwoRays :=
    Metric.le_infEDist.mpr fun x hx ↦ by
      rw [edist_dist, ← iso.dist_eq, dist_comm]
      have hd := dist_origin_add_le_dist_of_branch2 (mem_threeRayTwoRays_iff.mp hx)
        (hz₀_pos ▸ zero_lt_one)
      have hd1 : (1 : ℝ) ≤ dist (iso x) (iso z₀) := by
        linarith [dist_nonneg (x := iso x)
          (y := (.vertex (threeRayVertexEquiv.symm none) : ThreeRayGraph.Point))]
      simpa using ENNReal.ofReal_le_ofReal hd1
  exact absurd ((h1_le.trans (infEDist_le_orientedHausdorffEDist_of_mem hz₀_bd)).trans
    heq.symm.le) (by simp)
/-- Real-line benchmark: the integer lattice $\mathbb{Z} \subseteq \mathbb{R}$ has empty relative
boundary $\partial_{\mathbb{Z}} \mathbb{R} = \emptyset$, so the infinite metric tree theorem yields
$d_{\mathrm{GH}}(\mathbb{Z}, \mathbb{R}) = d_H(\mathbb{Z}, \mathbb{R})$. -/
theorem correspondenceEGHDist_range_intCast_real :
    relativeBoundary (Set.range (Int.cast : ℤ → ℝ)) = ∅ ∧
      Metric.correspondenceEGHDist (Set.range (Int.cast : ℤ → ℝ)) ℝ =
        Metric.hausdorffEDist (Set.range (Int.cast : ℤ → ℝ)) Set.univ := by
  have hbd : relativeBoundary (Set.range (Int.cast : ℤ → ℝ)) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun a ha ↦ by
      obtain ⟨_, hall⟩ := mem_relativeBoundary_iff_forall_notMem_metricSegment.mp ha
      refine hall (⌊a⌋ : ℝ) ⟨⌊a⌋, rfl⟩ ((⌊a⌋ + 1 : ℤ) : ℝ) ⟨⌊a⌋ + 1, rfl⟩ ?_
      rw [Metric.mem_metricSegment_iff, Real.dist_eq, Real.dist_eq, Real.dist_eq]; push_cast
      rw [abs_of_nonpos (by linarith [Int.floor_le a]),
        abs_of_nonpos (by linarith [Int.lt_floor_add_one a]),
        abs_of_nonpos (by linarith : (⌊a⌋ : ℝ) - ((⌊a⌋ : ℝ) + 1) ≤ 0)]; ring
  exact ⟨hbd, correspondenceEGHDist_eq_hausdorffEDist_of_relativeBoundary ⟨0, 0, Int.cast_zero⟩
    (Or.inl hbd)⟩
/-- Sharpness counterexample on the finite metric tree $T = [0, 4]$ (`segmentGraph 4`): for the
singleton endpoint $X = \{0\}$, equality $\overrightarrow{d_H}(\partial T, X) = 4 = d_H(T, X)$
holds (violating the strict inequality $\overrightarrow{d_H}(\partial T, X) < d_H(T, X)$), and
$d_{\mathrm{GH}}(T, X) = 2 \ne 4 = d_H(T, X)$. -/
theorem correspondenceEGHDist_ne_hausdorffDist_segment_endpoint :
    let G := MetricGraph.segmentGraph 4 (by norm_num)
    let X : Set G.Point := {.vertex false}
    orientedHausdorffDist (treeBoundary G) X = Metric.hausdorffDist (Set.univ : Set G.Point) X ∧
      (Metric.correspondenceEGHDist G.Point X).toReal ≠
        Metric.hausdorffDist (Set.univ : Set G.Point) X := by
  intro G X
  have hT : G.IsMetricTree := MetricGraph.isMetricTree_segmentGraph 4 (by norm_num)
  let _ : Fact G.IsMetricTree := ⟨hT⟩
  let iso := MetricGraph.segmentGraphIccIsometryEquiv 4 (by norm_num)
  let vf : G.Point := MetricGraph.Point.vertex false
  let vt : G.Point := MetricGraph.Point.vertex true
  have hdist0 : ∀ p : G.Point, dist p vf = (iso p).1 := fun p ↦ by
    rw [← iso.dist_eq, Subtype.dist_eq, Real.dist_eq,
      MetricGraph.segmentGraphIccIsometryEquiv_vertex_false, sub_zero, abs_of_nonneg (iso p).2.1]
  have htrue : Metric.infEDist vt X = ENNReal.ofReal 4 := by
    rw [Metric.infEDist_singleton, edist_dist, hdist0 vt,
      MetricGraph.segmentGraphIccIsometryEquiv_vertex_true]
  have hH : Metric.hausdorffEDist (Set.univ : Set G.Point) X = ENNReal.ofReal 4 := by
    rw [← max_orientedHausdorffEDist_eq_hausdorffEDist]
    have hright : orientedHausdorffEDist X (Set.univ : Set G.Point) = 0 :=
      nonpos_iff_eq_zero.mp (orientedHausdorffEDist_le_iff.mpr fun p _ ↦
        (Metric.infEDist_zero_of_mem (Set.mem_univ p)).le)
    rw [hright, max_zero]
    exact le_antisymm (orientedHausdorffEDist_le_iff.mpr fun p _ ↦ by
      rw [Metric.infEDist_singleton, edist_dist, hdist0 p]
      exact ENNReal.ofReal_le_ofReal (iso p).2.2)
      (htrue ▸ infEDist_le_orientedHausdorffEDist_of_mem (Set.mem_univ vt))
  have hLeafTrue : G.IsLeaf true := by
    rw [MetricGraph.isLeaf_iff_nonempty_subsingleton_incidHalfEdge]
    refine ⟨⟨.inEdge () rfl⟩, ⟨fun a b ↦ ?_⟩⟩
    have hu : ∀ c : G.IncidHalfEdge true, c = .inEdge () rfl := by
      rintro (⟨⟨⟩, hs⟩ | ⟨⟨⟩, _⟩ | ⟨r, _⟩)
      · cases hs
      · rfl
      · exact Empty.elim r
    exact (hu a).trans (hu b).symm
  have hbd_edist : orientedHausdorffEDist (treeBoundary G) X = ENNReal.ofReal 4 :=
    le_antisymm (hH ▸ (orientedHausdorffEDist_mono_left (Set.subset_univ _) X).trans
      (orientedHausdorffEDist_le_hausdorffEDist _ _))
      (htrue ▸ infEDist_le_orientedHausdorffEDist_of_mem
        (mem_treeBoundary_iff.mpr ⟨true, hLeafTrue, rfl⟩))
  have hH_real : Metric.hausdorffDist (Set.univ : Set G.Point) X = 4 := by
    rw [Metric.hausdorffDist, hH, ENNReal.toReal_ofReal (by norm_num)]
  refine ⟨by rw [orientedHausdorffDist_def, hbd_edist, hH_real,
    ENNReal.toReal_ofReal (by norm_num)], ?_⟩
  let ePU : X ≃ᵢ PUnit.{1} :=
    ⟨⟨fun _ ↦ PUnit.unit, fun _ ↦ ⟨vf, rfl⟩, fun ⟨_, hp⟩ ↦ Subtype.ext hp.symm, fun ⟨⟩ ↦ rfl⟩,
      Isometry.of_dist_eq fun ⟨_, h1⟩ ⟨_, h2⟩ ↦ by subst h1 h2; simp⟩
  have hediam : Metric.ediam (Set.univ : Set G.Point) = ENNReal.ofReal 4 :=
    le_antisymm (Metric.ediam_le_iff.mpr fun p _ q _ ↦ by
      rw [edist_dist, ← iso.dist_eq, Subtype.dist_eq, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal (abs_le.mpr
        ⟨by linarith [(iso p).2.1, (iso q).2.2], by linarith [(iso p).2.2, (iso q).2.1]⟩))
      (by have hd04 : edist vf vt = ENNReal.ofReal 4 := by
            rw [edist_dist, dist_comm, hdist0 vt,
              MetricGraph.segmentGraphIccIsometryEquiv_vertex_true]
          exact hd04 ▸ Metric.edist_le_ediam_of_mem (Set.mem_univ _) (Set.mem_univ _))
  have h2gh := two_mul_correspondenceEGHDist_punit_right_eq_ediam.{0, 0} G.Point
  rw [← Metric.correspondenceEGHDist_congr_right ePU, hediam] at h2gh
  have hgh : Metric.correspondenceEGHDist G.Point X = ENNReal.ofReal 2 := by
    have h4 : ENNReal.ofReal 4 = 2 * ENNReal.ofReal 2 := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]; norm_num
    rw [h4] at h2gh
    exact le_antisymm (le_of_two_mul_le_two_mul h2gh.le) (le_of_two_mul_le_two_mul h2gh.ge)
  rw [hgh, hH_real, ENNReal.toReal_ofReal zero_le_two]; norm_num
end ThreeRayAndBenchmarks
end Papers.arxiv_2412_18888
