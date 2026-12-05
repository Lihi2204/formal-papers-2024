module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Arnal,
   "The distance function to a finite set is a topological Morse function",
   arXiv:2407.15578 (v1), https://arxiv.org/abs/2407.15578. Original paper
   copyright (c) 2024 Charles Arnal, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2407_15578.ConicSeparation
public import Papers.arxiv_2407_15578.DistanceGradient
public import Papers.arxiv_2407_15578.TopologicalMorse

import Papers.arxiv_2407_15578.LocalMaximum
import Papers.arxiv_2407_15578.OuterRegularity
import Papers.arxiv_2407_15578.RegularPoints
import Papers.arxiv_2407_15578.SubspaceLift

/-!
# The Distance Function to a Finite Set Is a Topological Morse Function

This module assembles the complete topological Morse theorem and critical-point classification for
the Euclidean distance function $d_X(p) = \mathrm{infDist}(p, X)$ to an arbitrary finite nonempty
point cloud $X \subseteq \mathbb{R}^n$, without any general-position assumption
(`arXiv:2407.15578v1`):

1. **Equidistant convex-hull regime via orthogonal subspace reduction and Pythagorean lifting**:
   For $z \in \mathbb{R}^n \setminus X$ with $z \in \mathrm{Conv}(\Pi_X(z))$, the distance functions
   $d_X$ and $d_{\Pi_X(z)}$ agree on a neighborhood of $z$. Reducing orthogonally onto
   $S = \mathrm{Span}(\Pi_X(z) - z)$ of dimension $m = \dim_{\mathbb{R}} S \le n$ expresses
   $d_{\Pi_X(z)}$ in isometric coordinates around $z$ as the Pythagorean lift
   $(u, w) \mapsto \sqrt{d_{Y_m}(u)^2 + \|w\|^2}$ of an affinely spanning equidistant configuration
   $Y_m \subseteq \mathbb{R}^m$. Depending on whether $S \setminus \{0\}$ contains a vector $v$
   satisfying $\langle v, x - z \rangle \le 0$ for all $x \in \Pi_X(z)$, $z$ is either a topological
   regular point of $d_X$ or a non-degenerate topological critical point of $d_X$ of index $m$.
2. **Global topological Morse property and sharp characterizations**:
   Combining the index-$0$ normal form at points of $X$, the subspace-lifted convex-hull dichotomy,
   and topological regularity outside $X \cup \mathrm{Conv}(\Pi_X(z))$ establishes that $d_X$ is a
   topological Morse function on $\mathbb{R}^n$
   (`Papers.arxiv_2407_15578.TopologicalMorse.isTopMorse_infDist`), together with
   necessary-and-sufficient characterizations of its topological regular points, topological
   critical
   points, unique topological Morse indices, and the half-space criterion distinguishing topological
   critical points among differential critical points. We also prove
   `Papers.arxiv_2407_15578.TopologicalMorse.not_isTopMorse_infDist_empty`, showing that
   $X \neq \emptyset$ is strictly required in positive dimension under Mathlib's totalization
   `Metric.infDist p ∅ = 0`.
3. **Concrete geometric witnesses**:
   We instantiate the classification on the two-point configuration $\{(-1, 0), (1, 0)\} \subseteq
   \mathbb{R}^2$ (index-$1$ saddle at $0$), the three-point configuration
   $\{(-1, 0), (1, 0), (0, 1)\} \subseteq \mathbb{R}^2$ (witnessing strict inclusion of topological
   critical points inside differential critical points), and the non-general-position coplanar,
   cocircular four-point square $\{(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0)\} \subseteq
   \mathbb{R}^3$ (index-$2$ saddle at $0$).

## Main declarations

- `TopologicalMorse.isTopRegularPoint_infDist_of_mem_convexHull_of_exists_inner_nonpos`,
  `isNondegTopCriticalPoint_infDist_of_mem_convexHull_of_not_exists_inner_nonpos`,
  `isTopCriticalPoint_infDist_of_mem_convexHull_of_not_exists_inner_nonpos`:
  classification of points $z \in \mathbb{R}^n \setminus X$ with $z \in \mathrm{Conv}(\Pi_X(z))$.
- `Papers.arxiv_2407_15578.TopologicalMorse.isTopMorse_infDist`,
  `Papers.arxiv_2407_15578.TopologicalMorse.isTopMorse_and_classification_infDist`: global
  topological Morse theorem and packaged critical/regular classification for finite nonempty
  $X \subseteq \mathbb{R}^n$.
- `Papers.arxiv_2407_15578.TopologicalMorse.isTopCriticalPoint_infDist_iff`,
  `Papers.arxiv_2407_15578.TopologicalMorse.isTopRegularPoint_infDist_iff`,
  `Papers.arxiv_2407_15578.TopologicalMorse.isTopCriticalPoint_infDist_iff_isDiffCriticalPoint`,
  `Papers.arxiv_2407_15578.TopologicalMorse.isNondegTopCriticalPoint_infDist_iff`: exact `iff`
  characterizations of topological critical points, topological regular points,
  differential-to-topological criticality, and unique Morse indices.
- `Papers.arxiv_2407_15578.TopologicalMorse.not_isTopMorse_infDist_empty`: boundary sharpness of
  `X.Nonempty` for `0 < n`.
- `Papers.arxiv_2407_15578.TopologicalMorse.planarTwoPointCloud`,
  `Papers.arxiv_2407_15578.TopologicalMorse.isTopMorse_infDist_planarTwoPointCloud`,
  `TopologicalMorse.isNondegTopCriticalPoint_infDist_planarTwoPointCloud_zero`:
  two-point planar saddle witness of index $1$.
- `Papers.arxiv_2407_15578.TopologicalMorse.isTopMorse_infDist_planarThreePointCloud`,
  `TopologicalMorse.isDiffCriticalPoint_planarThreePointCloud_zero_and_not_isTopCriticalPoint`,
  `TopologicalMorse.strictSubset_topCriticalPoints_diffCriticalPoints_planarThreePointCloud`:
  strict inclusion of topological critical points inside differential critical points.
- `Papers.arxiv_2407_15578.TopologicalMorse.spatialSquareCloud`,
  `Papers.arxiv_2407_15578.TopologicalMorse.ncard_spatialSquareCloud`,
  `Papers.arxiv_2407_15578.TopologicalMorse.finrank_span_spatialSquareCloud`,
  `Papers.arxiv_2407_15578.TopologicalMorse.isTopMorse_infDist_spatialSquareCloud`,
  `TopologicalMorse.isNondegTopCriticalPoint_infDist_spatialSquareCloud_zero`:
  four-point coplanar, cocircular witness in $\mathbb{R}^3$ with index-$2$ saddle at $0$.

## Source correspondence

- Theorem 1.2 and its proof (`main.tex`, lines 138–152 and 380–448 of `arXiv:2407.15578v1`):
  `TopologicalMorse.isTopRegularPoint_infDist_of_mem_convexHull_of_exists_inner_nonpos`,
  `isNondegTopCriticalPoint_infDist_of_mem_convexHull_of_not_exists_inner_nonpos`,
  `isTopCriticalPoint_infDist_of_mem_convexHull_of_not_exists_inner_nonpos`,
  `Papers.arxiv_2407_15578.TopologicalMorse.isTopMorse_infDist`,
  `Papers.arxiv_2407_15578.TopologicalMorse.isTopMorse_and_classification_infDist`,
  `Papers.arxiv_2407_15578.TopologicalMorse.isTopCriticalPoint_infDist_iff`,
  `Papers.arxiv_2407_15578.TopologicalMorse.isTopRegularPoint_infDist_iff`,
  `Papers.arxiv_2407_15578.TopologicalMorse.isTopCriticalPoint_infDist_iff_isDiffCriticalPoint`,
  `Papers.arxiv_2407_15578.TopologicalMorse.isNondegTopCriticalPoint_infDist_iff`.
- Figure 1 left panel (`main.tex`, lines 171–178 and 184 of `arXiv:2407.15578v1`):
  `Papers.arxiv_2407_15578.TopologicalMorse.planarTwoPointCloud`,
  `TopologicalMorse.isNondegTopCriticalPoint_infDist_planarTwoPointCloud_zero`.
-/

public section

open Filter Topology Set Metric
open scoped InnerProductSpace

namespace Papers.arxiv_2407_15578.TopologicalMorse

/-! ### 1. Subspace-lifted classification at convex-hull differential critical points -/

private lemma exists_local_pythagoreanLift_reduction {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {z : EuclideanSpace ℝ (Fin n)}
    (hX : X.Finite) (hz_notMem : z ∉ X)
    (hz_conv : z ∈ convexHull ℝ (nearestPoints X z)) :
    let Y := nearestPoints X z
    let S := Submodule.span ℝ ((· - z) '' Y)
    let m := Module.finrank ℝ S
    ((fun p ↦ Metric.infDist p X) =ᶠ[𝓝 z] (fun p ↦ Metric.infDist p Y)) ∧
      ∃ (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
        (Y_m : Set (EuclideanSpace ℝ (Fin m))),
        Y_m.Finite ∧
        affineSpan ℝ Y_m = ⊤ ∧
        nearestPoints Y_m 0 = Y_m ∧
        (0 : EuclideanSpace ℝ (Fin m)) ∈ convexHull ℝ Y_m ∧
        0 < Metric.infDist (0 : EuclideanSpace ℝ (Fin m)) Y_m ∧
        ((∃ v ∈ S, v ≠ 0 ∧ ∀ x ∈ Y, ⟪v, x - z⟫_ℝ ≤ 0) ↔
          (∃ u : EuclideanSpace ℝ (Fin m), u ≠ 0 ∧ ∀ x ∈ Y_m, ⟪u, x⟫_ℝ ≤ 0)) ∧
        (fun q ↦ Metric.infDist (z + L q) Y) =
          pythagoreanLift (finrank_span_sub_le Y z) (fun u ↦ Metric.infDist u Y_m) := by
  intro Y S m
  have hY_ne : Y.Nonempty := (convexHull_nonempty_iff (𝕜 := ℝ)).mp ⟨z, hz_conv⟩
  have hne : X.Nonempty := hY_ne.mono (nearestPoints_subset X z)
  have hY_fin : Y.Finite := finite_nearestPoints hX z
  have hz_notMem_Y : z ∉ Y := fun hzY ↦ hz_notMem (nearestPoints_subset X z hzY)
  have hproj_Y : nearestPoints Y z = Y := nearestPoints_nearestPoints X z
  have heq_nhds := eventuallyEq_infDist_nearestPoints hX hne z
  obtain ⟨L, Y_m, hYm_fin, -, hYm_aff, hYm_proj, hYm_conv, hdist0, hdist_pos, hcone, hpyth⟩ :=
    exists_orthogonal_subspace_reduction hY_fin hY_ne hz_notMem_Y hproj_Y hz_conv
  refine ⟨heq_nhds, L, Y_m, hYm_fin, hYm_aff, hYm_proj, hYm_conv, hdist0.symm ▸ hdist_pos,
    hcone, ?_⟩
  exact eq_pythagoreanLift_of_forall_euclideanSplitEquiv (finrank_span_sub_le Y z) hpyth

/-- For a finite subset `X ⊆ ℝ^n` and `z ∉ X` with `z ∈ convexHull ℝ (nearestPoints X z)`, if there
exists a nonzero vector `v ∈ Submodule.span ℝ ((· - z) '' nearestPoints X z)` satisfying
`⟪v, x - z⟫_ℝ ≤ 0` for all `x ∈ nearestPoints X z`, then `z` is a topological regular point of
`p ↦ Metric.infDist p X`. -/
theorem isTopRegularPoint_infDist_of_mem_convexHull_of_exists_inner_nonpos {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {z : EuclideanSpace ℝ (Fin n)}
    (hX : X.Finite) (hz_notMem : z ∉ X)
    (hz_conv : z ∈ convexHull ℝ (nearestPoints X z))
    (hv : ∃ v ∈ Submodule.span ℝ ((· - z) '' nearestPoints X z),
      v ≠ 0 ∧ ∀ x ∈ nearestPoints X z, ⟪v, x - z⟫_ℝ ≤ 0) :
    IsTopRegularPoint (fun p ↦ Metric.infDist p X) z := by
  obtain ⟨heq_nhds, L, Y_m, hYm_fin, hYm_aff, hYm_proj, hYm_conv, hg0, hcone, hlift_eq⟩ :=
    exists_local_pythagoreanLift_reduction hX hz_notMem hz_conv
  have hreg_m : IsTopRegularPoint (fun u ↦ Metric.infDist u Y_m) 0 :=
    isTopRegularPoint_infDist_zero_of_exists_inner_nonpos
      hYm_fin hYm_aff hYm_proj hYm_conv (hcone.mp hv)
  have hreg_lift : IsTopRegularPoint (fun q ↦ Metric.infDist (z + L q) (nearestPoints X z)) 0 :=
    hlift_eq.symm ▸ isTopRegularPoint_pythagoreanLift
      (finrank_span_sub_le (nearestPoints X z) z) hg0 hreg_m
  have hreg_add : IsTopRegularPoint (fun p ↦ Metric.infDist (z + p) (nearestPoints X z)) 0 := by
    simpa using
      (isTopRegularPoint_comp_linearIsometryEquiv_iff
        (f := fun p ↦ Metric.infDist (z + p) (nearestPoints X z)) L 0).mp hreg_lift
  have hreg_Y : IsTopRegularPoint (fun p ↦ Metric.infDist p (nearestPoints X z)) z := by
    simpa using
      (isTopRegularPoint_comp_add_right_iff
        (f := fun p ↦ Metric.infDist p (nearestPoints X z)) z 0).mp hreg_add
  exact (IsTopRegularPoint.congr_nhds heq_nhds).mpr hreg_Y

/-- For a finite subset `X ⊆ ℝ^n` and `z ∉ X` with `z ∈ convexHull ℝ (nearestPoints X z)`, if there
exists no nonzero vector `v ∈ Submodule.span ℝ ((· - z) '' nearestPoints X z)` satisfying
`⟪v, x - z⟫_ℝ ≤ 0` for all `x ∈ nearestPoints X z`, then `z` is a non-degenerate topological
critical point of `p ↦ Metric.infDist p X` of index
`Module.finrank ℝ (Submodule.span ℝ ((· - z) '' nearestPoints X z))`. -/
theorem isNondegTopCriticalPoint_infDist_of_mem_convexHull_of_not_exists_inner_nonpos
    {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} {z : EuclideanSpace ℝ (Fin n)}
    (hX : X.Finite) (hz_notMem : z ∉ X)
    (hz_conv : z ∈ convexHull ℝ (nearestPoints X z))
    (hno : ¬ ∃ v ∈ Submodule.span ℝ ((· - z) '' nearestPoints X z),
      v ≠ 0 ∧ ∀ x ∈ nearestPoints X z, ⟪v, x - z⟫_ℝ ≤ 0) :
    IsNondegTopCriticalPoint (fun p ↦ Metric.infDist p X)
      (Module.finrank ℝ (Submodule.span ℝ ((· - z) '' nearestPoints X z))) z := by
  obtain ⟨heq_nhds, L, Y_m, hYm_fin, -, hYm_proj, -, hg0, hcone, hlift_eq⟩ :=
    exists_local_pythagoreanLift_reduction hX hz_notMem hz_conv
  let m := Module.finrank ℝ (Submodule.span ℝ ((· - z) '' nearestPoints X z))
  have hcrit_m : IsNondegTopCriticalPoint (fun u ↦ Metric.infDist u Y_m) m 0 :=
    isNondegTopCriticalPoint_infDist_zero_of_not_exists_inner_nonpos
      hYm_fin hYm_proj (mt hcone.mpr hno)
  have hcrit_lift :
      IsNondegTopCriticalPoint (fun q ↦ Metric.infDist (z + L q) (nearestPoints X z)) m 0 :=
    hlift_eq.symm ▸ isNondegTopCriticalPoint_pythagoreanLift
      (finrank_span_sub_le (nearestPoints X z) z) hg0 hcrit_m
  have hcrit_add :
      IsNondegTopCriticalPoint (fun p ↦ Metric.infDist (z + p) (nearestPoints X z)) m 0 := by
    simpa using
      (isNondegTopCriticalPoint_comp_linearIsometryEquiv_iff
        (f := fun p ↦ Metric.infDist (z + p) (nearestPoints X z)) L 0).mp hcrit_lift
  have hcrit_Y :
      IsNondegTopCriticalPoint (fun p ↦ Metric.infDist p (nearestPoints X z)) m z := by
    simpa using
      (isNondegTopCriticalPoint_comp_add_right_iff
        (f := fun p ↦ Metric.infDist p (nearestPoints X z)) z 0).mp hcrit_add
  exact (IsNondegTopCriticalPoint.congr_nhds heq_nhds).mpr hcrit_Y

/-- Under the hypotheses of
`isNondegTopCriticalPoint_infDist_of_mem_convexHull_of_not_exists_inner_nonpos`, `z` is a
topological critical point of `p ↦ Metric.infDist p X`. -/
theorem isTopCriticalPoint_infDist_of_mem_convexHull_of_not_exists_inner_nonpos
    {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} {z : EuclideanSpace ℝ (Fin n)}
    (hX : X.Finite) (hz_notMem : z ∉ X)
    (hz_conv : z ∈ convexHull ℝ (nearestPoints X z))
    (hno : ¬ ∃ v ∈ Submodule.span ℝ ((· - z) '' nearestPoints X z),
      v ≠ 0 ∧ ∀ x ∈ nearestPoints X z, ⟪v, x - z⟫_ℝ ≤ 0) :
    IsTopCriticalPoint (fun p ↦ Metric.infDist p X) z :=
  (isNondegTopCriticalPoint_infDist_of_mem_convexHull_of_not_exists_inner_nonpos
    hX hz_notMem hz_conv hno).isTopCriticalPoint

/-! ### 2. Global topological Morse theorem and sharp characterizations -/

/-- The Euclidean distance function `p ↦ Metric.infDist p X` to any finite nonempty subset
`X ⊆ EuclideanSpace ℝ (Fin n)` is a topological Morse function on `ℝ^n`. -/
theorem isTopMorse_infDist {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : X.Finite) (hne : X.Nonempty) :
    IsTopMorse (fun p ↦ Metric.infDist p X) := by
  refine isTopMorse_of_forall_regular_or_nondeg fun z ↦ ?_
  by_cases hz : z ∈ X
  · exact Or.inr ⟨0, isNondegTopCriticalPoint_infDist_of_mem hX hz⟩
  · by_cases hz_conv : z ∈ convexHull ℝ (nearestPoints X z)
    · by_cases hv : ∃ v ∈ Submodule.span ℝ ((· - z) '' nearestPoints X z),
          v ≠ 0 ∧ ∀ x ∈ nearestPoints X z, ⟪v, x - z⟫_ℝ ≤ 0
      · exact Or.inl
          (isTopRegularPoint_infDist_of_mem_convexHull_of_exists_inner_nonpos
            hX hz hz_conv hv)
      · exact Or.inr
          ⟨Module.finrank ℝ (Submodule.span ℝ ((· - z) '' nearestPoints X z)),
            isNondegTopCriticalPoint_infDist_of_mem_convexHull_of_not_exists_inner_nonpos
              hX hz hz_conv hv⟩
    · exact Or.inl (isTopRegularPoint_infDist_of_notMem_of_notMem_convexHull hX hne hz hz_conv)

/-- Complete topological Morse theorem and critical/regular point classification for the distance
function `p ↦ Metric.infDist p X` to a finite nonempty subset `X ⊆ EuclideanSpace ℝ (Fin n)`:
`d_X` is topologically Morse, points of `X` are index-`0` non-degenerate critical points, points
`z ∉ X` in `convexHull ℝ (nearestPoints X z)` are regular if and only if `nearestPoints X z - z`
lies in a closed half-space of its linear span and otherwise have index
`dim Span(nearestPoints X z - z)`, and all remaining points of `ℝ^n` are topologically regular. -/
theorem isTopMorse_and_classification_infDist {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : X.Finite) (hne : X.Nonempty) :
    IsTopMorse (fun p ↦ Metric.infDist p X) ∧
      (∀ x ∈ X, IsNondegTopCriticalPoint (fun p ↦ Metric.infDist p X) 0 x) ∧
      (∀ z ∉ X, z ∈ convexHull ℝ (nearestPoints X z) →
        ((∃ v ∈ Submodule.span ℝ ((· - z) '' nearestPoints X z),
            v ≠ 0 ∧ ∀ x ∈ nearestPoints X z, ⟪v, x - z⟫_ℝ ≤ 0) →
          IsTopRegularPoint (fun p ↦ Metric.infDist p X) z) ∧
        ((¬ ∃ v ∈ Submodule.span ℝ ((· - z) '' nearestPoints X z),
            v ≠ 0 ∧ ∀ x ∈ nearestPoints X z, ⟪v, x - z⟫_ℝ ≤ 0) →
          IsNondegTopCriticalPoint (fun p ↦ Metric.infDist p X)
            (Module.finrank ℝ (Submodule.span ℝ ((· - z) '' nearestPoints X z))) z)) ∧
      (∀ z ∉ X, z ∉ convexHull ℝ (nearestPoints X z) →
        IsTopRegularPoint (fun p ↦ Metric.infDist p X) z) :=
  ⟨isTopMorse_infDist hX hne,
    fun _ hx ↦ isNondegTopCriticalPoint_infDist_of_mem hX hx,
    fun _ hz_notMem hz_conv ↦
      ⟨fun hv ↦
        isTopRegularPoint_infDist_of_mem_convexHull_of_exists_inner_nonpos
          hX hz_notMem hz_conv hv,
        fun hno ↦
          isNondegTopCriticalPoint_infDist_of_mem_convexHull_of_not_exists_inner_nonpos
            hX hz_notMem hz_conv hno⟩,
    fun _ hz_notMem hz_notConv ↦
      isTopRegularPoint_infDist_of_notMem_of_notMem_convexHull hX hne hz_notMem hz_notConv⟩

/-- Exact characterization of the topological critical points of `p ↦ Metric.infDist p X` for a
finite nonempty subset `X ⊆ ℝ^n`. -/
theorem isTopCriticalPoint_infDist_iff {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {z : EuclideanSpace ℝ (Fin n)} (hX : X.Finite) (hne : X.Nonempty) :
    IsTopCriticalPoint (fun p ↦ Metric.infDist p X) z ↔
      z ∈ X ∨
        (z ∈ convexHull ℝ (nearestPoints X z) ∧
          ¬ ∃ v ∈ Submodule.span ℝ ((· - z) '' nearestPoints X z),
            v ≠ 0 ∧ ∀ x ∈ nearestPoints X z, ⟪v, x - z⟫_ℝ ≤ 0) := by
  constructor
  · intro hcrit
    by_cases hz : z ∈ X
    · exact Or.inl hz
    · have hz_conv : z ∈ convexHull ℝ (nearestPoints X z) := by
        by_contra hz_notConv
        exact (isTopCriticalPoint_iff.mp hcrit)
          (isTopRegularPoint_infDist_of_notMem_of_notMem_convexHull hX hne hz hz_notConv)
      refine Or.inr ⟨hz_conv, fun hv ↦ (isTopCriticalPoint_iff.mp hcrit) ?_⟩
      exact isTopRegularPoint_infDist_of_mem_convexHull_of_exists_inner_nonpos
        hX hz hz_conv hv
  · rintro (hz | ⟨hz_conv, hno⟩)
    · exact isTopCriticalPoint_infDist_of_mem hX hz
    · by_cases hz : z ∈ X
      · exact isTopCriticalPoint_infDist_of_mem hX hz
      · exact isTopCriticalPoint_infDist_of_mem_convexHull_of_not_exists_inner_nonpos
          hX hz hz_conv hno

/-- Exact characterization of the topological regular points of `p ↦ Metric.infDist p X` for a
finite nonempty subset `X ⊆ ℝ^n`. -/
theorem isTopRegularPoint_infDist_iff {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {z : EuclideanSpace ℝ (Fin n)} (hX : X.Finite) (hne : X.Nonempty) :
    IsTopRegularPoint (fun p ↦ Metric.infDist p X) z ↔
      z ∉ X ∧
        (z ∈ convexHull ℝ (nearestPoints X z) →
          ∃ v ∈ Submodule.span ℝ ((· - z) '' nearestPoints X z),
            v ≠ 0 ∧ ∀ x ∈ nearestPoints X z, ⟪v, x - z⟫_ℝ ≤ 0) := by
  have hnot :
      IsTopRegularPoint (fun p ↦ Metric.infDist p X) z ↔
        ¬ IsTopCriticalPoint (fun p ↦ Metric.infDist p X) z := by
    rw [isTopCriticalPoint_iff, not_not]
  rw [hnot, isTopCriticalPoint_infDist_iff hX hne]
  constructor
  · intro h
    refine ⟨fun hz ↦ h (Or.inl hz), fun hz_conv ↦ ?_⟩
    by_contra hno
    exact h (Or.inr ⟨hz_conv, hno⟩)
  · rintro ⟨hz, himp⟩ (hzX | ⟨hz_conv, hno⟩)
    · exact hz hzX
    · exact hno (himp hz_conv)

/-- Criterion relating differential and topological critical points for a finite nonempty subset
`X ⊆ ℝ^n`: a point `z` is a topological critical point of `p ↦ Metric.infDist p X` if and only if
`z` is a differential critical point of `X` and `Submodule.span ℝ ((· - z) '' nearestPoints X z)`
contains no nonzero vector having nonpositive inner product with `nearestPoints X z - z`. -/
theorem isTopCriticalPoint_infDist_iff_isDiffCriticalPoint {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {z : EuclideanSpace ℝ (Fin n)}
    (hX : X.Finite) (hne : X.Nonempty) :
    IsTopCriticalPoint (fun p ↦ Metric.infDist p X) z ↔
      IsDiffCriticalPoint X z ∧
        ¬ ∃ v ∈ Submodule.span ℝ ((· - z) '' nearestPoints X z),
          v ≠ 0 ∧ ∀ x ∈ nearestPoints X z, ⟪v, x - z⟫_ℝ ≤ 0 := by
  by_cases hz : z ∈ X
  · refine ⟨fun _ ↦ ⟨(isDiffCriticalPoint_iff hX hne).mpr (Or.inl hz), ?_⟩,
        fun _ ↦ isTopCriticalPoint_infDist_of_mem hX hz⟩
    rintro ⟨v, hv_mem, hv_ne, -⟩
    have hbot : Submodule.span ℝ ((· - z) '' nearestPoints X z) = ⊥ := by
      rw [nearestPoints_eq_singleton_of_mem hz, Set.image_singleton, sub_self,
        Submodule.span_zero_singleton]
    rw [hbot, Submodule.mem_bot] at hv_mem
    exact hv_ne hv_mem
  · rw [isTopCriticalPoint_infDist_iff hX hne, isDiffCriticalPoint_iff_of_notMem hX hne hz]
    exact ⟨fun h ↦ h.resolve_left hz, Or.inr⟩

/-- Exact characterization of non-degenerate topological critical points of index `m` of
`p ↦ Metric.infDist p X` for a finite nonempty subset `X ⊆ ℝ^n`, showing in particular that `0` (on
`X`) and `Module.finrank ℝ (Submodule.span ℝ ((· - z) '' nearestPoints X z))` (off `X`) are the
unique topological Morse indices. -/
theorem isNondegTopCriticalPoint_infDist_iff {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {z : EuclideanSpace ℝ (Fin n)}
    (hX : X.Finite) (hne : X.Nonempty) :
    IsNondegTopCriticalPoint (fun p ↦ Metric.infDist p X) m z ↔
      (z ∈ X ∧ m = 0) ∨
        (z ∉ X ∧ z ∈ convexHull ℝ (nearestPoints X z) ∧
          (¬ ∃ v ∈ Submodule.span ℝ ((· - z) '' nearestPoints X z),
            v ≠ 0 ∧ ∀ x ∈ nearestPoints X z, ⟪v, x - z⟫_ℝ ≤ 0) ∧
          m = Module.finrank ℝ (Submodule.span ℝ ((· - z) '' nearestPoints X z))) := by
  constructor
  · intro hnd
    by_cases hz : z ∈ X
    · exact Or.inl ⟨hz, hnd.index_unique (isNondegTopCriticalPoint_infDist_of_mem hX hz)⟩
    · have hcrit : IsTopCriticalPoint (fun p ↦ Metric.infDist p X) z := hnd.isTopCriticalPoint
      obtain ⟨hz_conv, hno⟩ :=
        ((isTopCriticalPoint_infDist_iff hX hne).mp hcrit).resolve_left hz
      have hnd_m :=
        isNondegTopCriticalPoint_infDist_of_mem_convexHull_of_not_exists_inner_nonpos
          hX hz hz_conv hno
      exact Or.inr ⟨hz, hz_conv, hno, hnd.index_unique hnd_m⟩
  · rintro (⟨hz, rfl⟩ | ⟨hz_notMem, hz_conv, hno, rfl⟩)
    · exact isNondegTopCriticalPoint_infDist_of_mem hX hz
    · exact isNondegTopCriticalPoint_infDist_of_mem_convexHull_of_not_exists_inner_nonpos
        hX hz_notMem hz_conv hno

/-- Sharpness of `X.Nonempty` in positive dimension: because Mathlib totalizes
`Metric.infDist p ∅ = 0`, `p ↦ Metric.infDist p ∅` is the constant zero function on `ℝ^n` and is
not a topological Morse function whenever `0 < n`. -/
theorem not_isTopMorse_infDist_empty {n : ℕ} (hn : 0 < n) :
    ¬ IsTopMorse (fun p : EuclideanSpace ℝ (Fin n) ↦ Metric.infDist p ∅) := by
  intro hmorse
  have hfun : (fun p : EuclideanSpace ℝ (Fin n) ↦ Metric.infDist p ∅) = fun _ ↦ 0 := by
    ext p
    exact Metric.infDist_empty
  rw [hfun] at hmorse
  rcases hmorse.regular_or_nondeg 0 with hreg | ⟨m, hnd⟩
  · obtain ⟨hn', V₁, -, h0V₁, φ, hV₁, -, -, -, hfφ⟩ := isTopRegularPoint_iff.mp hreg
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hV₁ 0 h0V₁
    let δ : ℝ := r / 2
    have hδ : 0 < δ := half_pos hr
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn'⟩ (1 : ℝ)
    have he₀_norm : ‖e₀‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 ⟨0, hn'⟩
    have hp_mem : δ • e₀ ∈ V₁ := by
      refine hsub (mem_ball.mpr ?_)
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hδ.le, he₀_norm, mul_one]
      exact half_lt_self hr
    have hval := hfφ ⟨δ • e₀, hp_mem⟩
    have hcoord : (δ • e₀) ⟨0, hn'⟩ = δ := by simp [e₀]
    change (0 : ℝ) = 0 + (δ • e₀) ⟨0, hn'⟩ at hval
    rw [hcoord, zero_add] at hval
    linarith
  · obtain ⟨hm, V₁, -, h0V₁, φ, hV₁, -, -, -, hfφ⟩ := isNondegTopCriticalPoint_iff.mp hnd
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hV₁ 0 h0V₁
    let δ : ℝ := r / 2
    have hδ : 0 < δ := half_pos hr
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
      have he₀_norm : ‖e₀‖ = 1 :=
        (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 ⟨0, hn⟩
      have hp_mem : δ • e₀ ∈ V₁ := by
        refine hsub (mem_ball.mpr ?_)
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hδ.le, he₀_norm, mul_one]
        exact half_lt_self hr
      have hval := hfφ ⟨δ • e₀, hp_mem⟩
      change (0 : ℝ) = 0 + quadForm n 0 (δ • e₀) at hval
      rw [zero_add, quadForm_zero_index, norm_smul, Real.norm_of_nonneg hδ.le, he₀_norm,
        mul_one] at hval
      linarith [sq_pos_of_pos hδ]
    · let u₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, hm_pos⟩ (1 : ℝ)
      have hu₀_norm : ‖u₀‖ = 1 :=
        (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin m)).1 ⟨0, hm_pos⟩
      let p : EuclideanSpace ℝ (Fin n) := euclideanSplitEquiv hm (WithLp.toLp 2 (δ • u₀, 0))
      have hp_mem : p ∈ V₁ := by
        refine hsub (mem_ball.mpr ?_)
        rw [dist_zero_right, LinearIsometryEquiv.norm_map]
        have hsq : ‖WithLp.toLp 2 (δ • u₀, (0 : EuclideanSpace ℝ (Fin (n - m))))‖ ^ 2 = δ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, norm_smul,
            Real.norm_of_nonneg hδ.le, hu₀_norm, mul_one, norm_zero, zero_pow two_ne_zero,
            add_zero]
        have hnorm : ‖WithLp.toLp 2 (δ • u₀, (0 : EuclideanSpace ℝ (Fin (n - m))))‖ = δ :=
          (sq_eq_sq₀ (norm_nonneg _) hδ.le).mp hsq
        rw [hnorm]
        exact half_lt_self hr
      have hval := hfφ ⟨p, hp_mem⟩
      change (0 : ℝ) = 0 + quadForm n m p at hval
      rw [zero_add, quadForm_euclideanSplitEquiv, norm_smul, Real.norm_of_nonneg hδ.le,
        hu₀_norm, mul_one, norm_zero, zero_pow two_ne_zero, add_zero] at hval
      linarith [sq_pos_of_pos hδ]

/-! ### 3. Concrete point-cloud witnesses in `ℝ²` and `ℝ³` -/

section ConcreteWitnesses

private lemma coord_eq_zero_of_mem_span {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} (i : Fin n)
    (hS : ∀ x ∈ S, x i = 0) {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ Submodule.span ℝ S) :
    v i = 0 :=
  Submodule.span_induction (p := fun x _ ↦ x i = 0) hS (by simp)
    (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ _ hx ↦ by simp [hx]) hv

/-- The symmetric two-point planar configuration `{(-1, 0), (1, 0)} ⊆ ℝ²`, whose origin `0` is a
non-degenerate topological critical point (saddle) of `Metric.infDist` of index `1`. -/
def planarTwoPointCloud : Set (EuclideanSpace ℝ (Fin 2)) :=
  {!₂[-1, 0], !₂[1, 0]}

theorem planarTwoPointCloud_def :
    planarTwoPointCloud = ({!₂[-1, 0], !₂[1, 0]} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rfl

@[simp, grind =]
theorem mem_planarTwoPointCloud_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarTwoPointCloud ↔ x = !₂[-1, 0] ∨ x = !₂[1, 0] := by
  simp [planarTwoPointCloud_def]

/-- `planarTwoPointCloud` is finite. -/
theorem finite_planarTwoPointCloud : planarTwoPointCloud.Finite := by
  rw [planarTwoPointCloud_def]
  exact (Set.finite_singleton _).insert _

/-- `planarTwoPointCloud` is nonempty. -/
theorem nonempty_planarTwoPointCloud : planarTwoPointCloud.Nonempty :=
  ⟨!₂[-1, 0], by simp⟩

/-- The distance function to `planarTwoPointCloud` is a topological Morse function on `ℝ²`. -/
theorem isTopMorse_infDist_planarTwoPointCloud :
    IsTopMorse (fun p ↦ Metric.infDist p planarTwoPointCloud) :=
  isTopMorse_infDist finite_planarTwoPointCloud nonempty_planarTwoPointCloud

private lemma dist_zero_eq_one_of_mem_planarTwoPointCloud {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ planarTwoPointCloud) :
    dist (0 : EuclideanSpace ℝ (Fin 2)) x = 1 := by
  rw [dist_zero_left]
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  rcases mem_planarTwoPointCloud_iff.mp hx with rfl | rfl <;> norm_num

/-- Both points of `planarTwoPointCloud` are nearest points to the origin `0`. -/
theorem nearestPoints_planarTwoPointCloud_zero :
    nearestPoints planarTwoPointCloud 0 = planarTwoPointCloud := by
  have hinf : Metric.infDist (0 : EuclideanSpace ℝ (Fin 2)) planarTwoPointCloud = 1 := by
    apply le_antisymm
    · exact (Metric.infDist_le_dist_of_mem (x := 0) (y := !₂[1, 0]) (by simp)).trans_eq
        (dist_zero_eq_one_of_mem_planarTwoPointCloud (by simp))
    · exact (Metric.le_infDist ⟨!₂[1, 0], by simp⟩).mpr fun x hx ↦
        (dist_zero_eq_one_of_mem_planarTwoPointCloud hx).ge
  ext x
  rw [mem_nearestPoints_iff, hinf]
  exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, dist_zero_eq_one_of_mem_planarTwoPointCloud hx⟩⟩

/-- The linear span of `planarTwoPointCloud` in `ℝ²` has dimension `1`. -/
theorem finrank_span_planarTwoPointCloud :
    Module.finrank ℝ (Submodule.span ℝ planarTwoPointCloud) = 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h0
    norm_num [e₀] at hc
  have hspan_eq : Submodule.span ℝ planarTwoPointCloud = ℝ ∙ e₀ := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x hx
      rcases mem_planarTwoPointCloud_iff.mp hx with rfl | rfl
      · have hneg : (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)) = (-1 : ℝ) • e₀ := by
          ext i
          fin_cases i <;> norm_num [e₀]
        rw [hneg]
        exact Submodule.smul_mem _ (-1 : ℝ) (Submodule.mem_span_singleton_self e₀)
      · exact Submodule.mem_span_singleton_self e₀
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span (by simp [e₀])
  rw [hspan_eq, finrank_span_singleton he₀_ne]

/-- Concrete proper-subspace (`1 < 2`) saddle witness: the origin `0` is a non-degenerate
topological critical point of index `1` of `p ↦ Metric.infDist p planarTwoPointCloud` on `ℝ²`. -/
theorem isNondegTopCriticalPoint_infDist_planarTwoPointCloud_zero :
    IsNondegTopCriticalPoint (fun p ↦ Metric.infDist p planarTwoPointCloud) 1 0 := by
  have h0_notMem : (0 : EuclideanSpace ℝ (Fin 2)) ∉ planarTwoPointCloud := by
    rintro (h | h) <;>
    · have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h
      norm_num at hc
  have h0_conv :
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ (nearestPoints planarTwoPointCloud 0) := by
    rw [nearestPoints_planarTwoPointCloud_zero]
    have h₁ : (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ planarTwoPointCloud :=
      subset_convexHull ℝ _ (by simp)
    have h₂ : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ planarTwoPointCloud :=
      subset_convexHull ℝ _ (by simp)
    have hmid := (convex_convexHull ℝ planarTwoPointCloud) h₁ h₂
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2⁻¹ : ℝ) + 2⁻¹ = 1)
    convert hmid using 1
    ext i
    fin_cases i <;> norm_num
  have himg :
      ((· - (0 : EuclideanSpace ℝ (Fin 2))) '' nearestPoints planarTwoPointCloud 0) =
        planarTwoPointCloud := by
    rw [nearestPoints_planarTwoPointCloud_zero]
    ext x
    simp
  have hno : ¬ ∃ v ∈ Submodule.span ℝ
      ((· - (0 : EuclideanSpace ℝ (Fin 2))) '' nearestPoints planarTwoPointCloud 0),
      v ≠ 0 ∧ ∀ x ∈ nearestPoints planarTwoPointCloud 0, ⟪v, x - 0⟫_ℝ ≤ 0 := by
    rw [himg, nearestPoints_planarTwoPointCloud_zero]
    rintro ⟨v, hv_span, hv_ne, hv_le⟩
    have hv1 : v.ofLp 1 = 0 :=
      coord_eq_zero_of_mem_span 1
        (fun x hx ↦ by rcases mem_planarTwoPointCloud_iff.mp hx with rfl | rfl <;> rfl) hv_span
    have h₁ := hv_le !₂[-1, 0] (by simp)
    have h₂ := hv_le !₂[1, 0] (by simp)
    simp only [sub_zero, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, RCLike.conj_to_real] at h₁ h₂
    have hv0 : v.ofLp 0 = 0 := by linarith
    apply hv_ne
    ext i
    fin_cases i
    · exact hv0
    · exact hv1
  have hnd :=
    isNondegTopCriticalPoint_infDist_of_mem_convexHull_of_not_exists_inner_nonpos
      finite_planarTwoPointCloud h0_notMem h0_conv hno
  rwa [himg, finrank_span_planarTwoPointCloud] at hnd

/-- `planarThreePointCloud` is nonempty. -/
theorem nonempty_planarThreePointCloud : planarThreePointCloud.Nonempty :=
  ⟨!₂[-1, 0], by simp⟩

/-- The distance function to `planarThreePointCloud` is a topological Morse function on `ℝ²`. -/
theorem isTopMorse_infDist_planarThreePointCloud :
    IsTopMorse (fun p ↦ Metric.infDist p planarThreePointCloud) :=
  isTopMorse_infDist finite_planarThreePointCloud nonempty_planarThreePointCloud

/-- On `planarThreePointCloud = {(-1, 0), (1, 0), (0, 1)} ⊆ ℝ²`, the origin `0` is a differential
critical point of `Metric.infDist` that is not a topological critical point. -/
theorem isDiffCriticalPoint_planarThreePointCloud_zero_and_not_isTopCriticalPoint :
    IsDiffCriticalPoint planarThreePointCloud 0 ∧
      ¬ IsTopCriticalPoint (fun p ↦ Metric.infDist p planarThreePointCloud) 0 := by
  refine ⟨?_, ?_⟩
  · rw [isDiffCriticalPoint_iff finite_planarThreePointCloud nonempty_planarThreePointCloud]
    right
    have hnorm : ∀ x ∈ planarThreePointCloud, dist (0 : EuclideanSpace ℝ (Fin 2)) x = 1 := by
      rintro x (rfl | rfl | rfl) <;>
      · rw [dist_zero_left]
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        norm_num
    have hinf : Metric.infDist (0 : EuclideanSpace ℝ (Fin 2)) planarThreePointCloud = 1 := by
      apply le_antisymm
      · exact (Metric.infDist_le_dist_of_mem (x := 0) (y := !₂[1, 0]) (by simp)).trans_eq
          (hnorm !₂[1, 0] (by simp))
      · exact (Metric.le_infDist ⟨!₂[1, 0], by simp⟩).mpr fun x hx ↦ (hnorm x hx).ge
    have h₁ : (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)) ∈
        convexHull ℝ (nearestPoints planarThreePointCloud 0) :=
      subset_convexHull ℝ _ (mem_nearestPoints_iff.mpr ⟨by simp, by
        rw [hinf]; exact hnorm !₂[-1, 0] (by simp)⟩)
    have h₂ : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈
        convexHull ℝ (nearestPoints planarThreePointCloud 0) :=
      subset_convexHull ℝ _ (mem_nearestPoints_iff.mpr ⟨by simp, by
        rw [hinf]; exact hnorm !₂[1, 0] (by simp)⟩)
    have hmid := (convex_convexHull ℝ (nearestPoints planarThreePointCloud 0)) h₁ h₂
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2⁻¹ : ℝ) + 2⁻¹ = 1)
    convert hmid using 1
    ext i
    fin_cases i <;> norm_num
  · rw [isTopCriticalPoint_iff, not_not]
    exact isTopRegularPoint_infDist_planarThreePointCloud

/-- For `planarThreePointCloud`, the set of topological critical points of `Metric.infDist` is a
strict subset of the set of differential critical points. -/
theorem strictSubset_topCriticalPoints_diffCriticalPoints_planarThreePointCloud :
    {z | IsTopCriticalPoint (fun p ↦ Metric.infDist p planarThreePointCloud) z} ⊂
      {z | IsDiffCriticalPoint planarThreePointCloud z} := by
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨fun z hz ↦ isDiffCriticalPoint_of_isTopCriticalPoint_infDist
    finite_planarThreePointCloud nonempty_planarThreePointCloud hz, fun hEq ↦ ?_⟩
  obtain ⟨hdiff, hnot_top⟩ :=
    isDiffCriticalPoint_planarThreePointCloud_zero_and_not_isTopCriticalPoint
  have hmem : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      {z | IsTopCriticalPoint (fun p ↦ Metric.infDist p planarThreePointCloud) z} := by
    rw [hEq]
    exact hdiff
  exact hnot_top hmem

/-- The four-point coplanar, cocircular square configuration
`{(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0)} ⊆ ℝ³`, which violates general position both by
containing four cocircular points and by lying in a `2`-dimensional plane inside `ℝ³`. -/
def spatialSquareCloud : Set (EuclideanSpace ℝ (Fin 3)) :=
  {!₂[1, 0, 0], !₂[-1, 0, 0], !₂[0, 1, 0], !₂[0, -1, 0]}

theorem spatialSquareCloud_def :
    spatialSquareCloud =
      ({!₂[1, 0, 0], !₂[-1, 0, 0], !₂[0, 1, 0], !₂[0, -1, 0]} :
        Set (EuclideanSpace ℝ (Fin 3))) := by
  rfl

@[simp, grind =]
theorem mem_spatialSquareCloud_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ spatialSquareCloud ↔
      x = !₂[1, 0, 0] ∨ x = !₂[-1, 0, 0] ∨ x = !₂[0, 1, 0] ∨ x = !₂[0, -1, 0] := by
  simp [spatialSquareCloud_def]

/-- `spatialSquareCloud` is finite. -/
theorem finite_spatialSquareCloud : spatialSquareCloud.Finite := by
  rw [spatialSquareCloud_def]
  exact (((Set.finite_singleton _).insert _).insert _).insert _

/-- `spatialSquareCloud` is nonempty. -/
theorem nonempty_spatialSquareCloud : spatialSquareCloud.Nonempty :=
  ⟨!₂[1, 0, 0], by simp⟩

/-- `spatialSquareCloud` consists of `4` distinct points in `ℝ³`. -/
theorem ncard_spatialSquareCloud : spatialSquareCloud.ncard = 4 := by
  rw [spatialSquareCloud_def]
  have h1 : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∉
      ({!₂[-1, 0, 0], !₂[0, 1, 0], !₂[0, -1, 0]} : Set (EuclideanSpace ℝ (Fin 3))) := by
    rintro (h | h | h) <;>
    · have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp 0) h
      norm_num at hc
  have h2 : (!₂[-1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∉
      ({!₂[0, 1, 0], !₂[0, -1, 0]} : Set (EuclideanSpace ℝ (Fin 3))) := by
    rintro (h | h) <;>
    · have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp 0) h
      norm_num at hc
  have h3 : (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) ∉
      ({!₂[0, -1, 0]} : Set (EuclideanSpace ℝ (Fin 3))) := by
    intro h
    have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp 1) (Set.mem_singleton_iff.mp h)
    norm_num at hc
  rw [Set.ncard_insert_of_notMem h1 (((Set.finite_singleton _).insert _).insert _),
    Set.ncard_insert_of_notMem h2 ((Set.finite_singleton _).insert _),
    Set.ncard_insert_of_notMem h3 (Set.finite_singleton _), Set.ncard_singleton]

/-- The distance function to `spatialSquareCloud` is a topological Morse function on `ℝ³`. -/
theorem isTopMorse_infDist_spatialSquareCloud :
    IsTopMorse (fun p ↦ Metric.infDist p spatialSquareCloud) :=
  isTopMorse_infDist finite_spatialSquareCloud nonempty_spatialSquareCloud

private lemma dist_zero_eq_one_of_mem_spatialSquareCloud {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ spatialSquareCloud) :
    dist (0 : EuclideanSpace ℝ (Fin 3)) x = 1 := by
  rw [dist_zero_left]
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  rcases mem_spatialSquareCloud_iff.mp hx with rfl | rfl | rfl | rfl <;> norm_num

/-- All four points of `spatialSquareCloud` are equidistant nearest points to `0` at distance `1`.
-/
theorem nearestPoints_spatialSquareCloud_zero :
    nearestPoints spatialSquareCloud 0 = spatialSquareCloud := by
  have hinf : Metric.infDist (0 : EuclideanSpace ℝ (Fin 3)) spatialSquareCloud = 1 := by
    apply le_antisymm
    · exact (Metric.infDist_le_dist_of_mem (x := 0) (y := !₂[1, 0, 0]) (by simp)).trans_eq
        (dist_zero_eq_one_of_mem_spatialSquareCloud (by simp))
    · exact (Metric.le_infDist ⟨!₂[1, 0, 0], by simp⟩).mpr fun x hx ↦
        (dist_zero_eq_one_of_mem_spatialSquareCloud hx).ge
  ext x
  rw [mem_nearestPoints_iff, hinf]
  exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, dist_zero_eq_one_of_mem_spatialSquareCloud hx⟩⟩

/-- The linear span of `spatialSquareCloud` in `ℝ³` has dimension `2`. -/
theorem finrank_span_spatialSquareCloud :
    Module.finrank ℝ (Submodule.span ℝ spatialSquareCloud) = 2 := by
  let v : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![!₂[1, 0, 0], !₂[0, 1, 0]]
  have hlin : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    · have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp 0) hg
      simpa [v, Fin.sum_univ_two] using hc
    · have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp 1) hg
      simpa [v, Fin.sum_univ_two] using hc
  have hspan_eq : Submodule.span ℝ spatialSquareCloud = Submodule.span ℝ (Set.range v) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x hx
      have hv0 : v 0 ∈ Submodule.span ℝ (Set.range v) := Submodule.subset_span ⟨0, rfl⟩
      have hv1 : v 1 ∈ Submodule.span ℝ (Set.range v) := Submodule.subset_span ⟨1, rfl⟩
      rcases mem_spatialSquareCloud_iff.mp hx with rfl | rfl | rfl | rfl
      · exact hv0
      · have hneg : (!₂[-1, 0, 0] : EuclideanSpace ℝ (Fin 3)) = (-1 : ℝ) • v 0 := by
          ext j
          fin_cases j <;> norm_num [v]
        rw [hneg]
        exact Submodule.smul_mem _ (-1 : ℝ) hv0
      · exact hv1
      · have hneg : (!₂[0, -1, 0] : EuclideanSpace ℝ (Fin 3)) = (-1 : ℝ) • v 1 := by
          ext j
          fin_cases j <;> norm_num [v]
        rw [hneg]
        exact Submodule.smul_mem _ (-1 : ℝ) hv1
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.subset_span (by simp [v])
      · exact Submodule.subset_span (by simp [v])
  rw [hspan_eq, finrank_span_eq_card hlin, Fintype.card_fin]

/-- Non-general-position coplanar, cocircular saddle witness in `ℝ³`: the origin `0` is a
non-degenerate topological critical point of index `2` of
`p ↦ Metric.infDist p spatialSquareCloud`. -/
theorem isNondegTopCriticalPoint_infDist_spatialSquareCloud_zero :
    IsNondegTopCriticalPoint (fun p ↦ Metric.infDist p spatialSquareCloud) 2 0 := by
  have h0_notMem : (0 : EuclideanSpace ℝ (Fin 3)) ∉ spatialSquareCloud := by
    rintro (h | h | h | h)
    · have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp 0) h; norm_num at hc
    · have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp 0) h; norm_num at hc
    · have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp 1) h; norm_num at hc
    · have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp 1) h; norm_num at hc
  have h0_conv :
      (0 : EuclideanSpace ℝ (Fin 3)) ∈ convexHull ℝ (nearestPoints spatialSquareCloud 0) := by
    rw [nearestPoints_spatialSquareCloud_zero]
    have h₁ : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ convexHull ℝ spatialSquareCloud :=
      subset_convexHull ℝ _ (by simp)
    have h₂ : (!₂[-1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ convexHull ℝ spatialSquareCloud :=
      subset_convexHull ℝ _ (by simp)
    have hmid := (convex_convexHull ℝ spatialSquareCloud) h₁ h₂
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2⁻¹ : ℝ) + 2⁻¹ = 1)
    convert hmid using 1
    ext i
    fin_cases i <;> norm_num
  have himg :
      ((· - (0 : EuclideanSpace ℝ (Fin 3))) '' nearestPoints spatialSquareCloud 0) =
        spatialSquareCloud := by
    rw [nearestPoints_spatialSquareCloud_zero]
    ext x
    simp
  have hno : ¬ ∃ v ∈ Submodule.span ℝ
      ((· - (0 : EuclideanSpace ℝ (Fin 3))) '' nearestPoints spatialSquareCloud 0),
      v ≠ 0 ∧ ∀ x ∈ nearestPoints spatialSquareCloud 0, ⟪v, x - 0⟫_ℝ ≤ 0 := by
    rw [himg, nearestPoints_spatialSquareCloud_zero]
    rintro ⟨v, hv_span, hv_ne, hv_le⟩
    have hv2 : v.ofLp 2 = 0 :=
      coord_eq_zero_of_mem_span 2
        (fun x hx ↦ by rcases mem_spatialSquareCloud_iff.mp hx with rfl | rfl | rfl | rfl <;> rfl)
        hv_span
    have h₁ := hv_le !₂[1, 0, 0] (by simp)
    have h₂ := hv_le !₂[-1, 0, 0] (by simp)
    have h₃ := hv_le !₂[0, 1, 0] (by simp)
    have h₄ := hv_le !₂[0, -1, 0] (by simp)
    simp only [sub_zero, PiLp.inner_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, RCLike.inner_apply,
      RCLike.conj_to_real] at h₁ h₂ h₃ h₄
    have hv0 : v.ofLp 0 = 0 := by linarith
    have hv1 : v.ofLp 1 = 0 := by linarith
    apply hv_ne
    ext i
    fin_cases i
    · exact hv0
    · exact hv1
    · exact hv2
  have hnd :=
    isNondegTopCriticalPoint_infDist_of_mem_convexHull_of_not_exists_inner_nonpos
      finite_spatialSquareCloud h0_notMem h0_conv hno
  rwa [himg, finrank_span_spatialSquareCloud] at hnd

end ConcreteWitnesses

end Papers.arxiv_2407_15578.TopologicalMorse

end
