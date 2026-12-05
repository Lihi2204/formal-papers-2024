# Form Convex Hull to Concavity: Surface Contraction Around a Point Set (`arXiv:2401.14189v1`)

Lean 4 formalization of the mathematical definitions, lemmas, contraction theorems, 3D tetrahedral
facet-replacement methodology, TikZ geometry, and asymptotic complexity analysis of Netzer Moriya,
*Form Convex Hull to Concavity: Surface Contraction Around a Point Set* (`arXiv:2401.14189v1`,
`CC11.tex`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with no external axiomatized theorems or open-conjecture
hypotheses.

## Formalization Notes

The notes below record mathematical statement discrepancies in Netzer Moriya, *Form Convex Hull to
Concavity: Surface Contraction Around a Point Set*, `arXiv:2401.14189v1`
(`CC11.tex`). For each item, a compiling counterexample on Euclidean
or real normed spaces in `Papers/arxiv_2401_14189/MetricDiscrepancies.lean` or
`Papers/arxiv_2401_14189/FacetDiscrepancies.lean` demonstrates why the literal phrasing in
`CC11.tex` does not hold as stated, and the corresponding amended statement proved in this
formalization is listed.

### 1. Strict Monotone Distance Decrease vs. Zero Limit and Finite Termination

- **Source location**: Section 3, Proof of Theorem 3.1 (`CC11.tex:317`) and Section 4,
  Lemma 4.2 (`\label{lmm:contraction process continues until}`, `CC11.tex:345-405`, specifically
  `CC11.tex:376-380, 401-403`).
- **Note**: In the proof of Lemma 4.2, from $d(S_{k+1}, P) < d(S_k, P)$ and $d(S_k, P) \ge 0$
  for $d(S, P) = \sum_{p \in P} \min_{x \in S} \|p - x\|^2$, the Monotone Convergence Theorem yields
  convergence to an infimum $L \ge 0$, which `CC11.tex:380` identifies with $L = 0$ and finite
  termination at some $S_m$ containing every point of $P$. Strict decrease of a positive real
  sequence does not by itself force the infimum $L$ to be $0$ or to be attained at a finite step
  $m$.
- **Counterexample**: `Papers.arxiv_2401_14189.exists_strictDecrease_positive_limit_counterexample`
  (`MetricDiscrepancies.lean`) constructs a 5-point cloud $P \subset \mathbb{R}^3$ (the standard
  3-simplex together with the interior point $(1/4, 1/4, 1/4)$) and closed nonempty surfaces
  $S_k \subset \mathbb{R}^3$ starting at $S_0 = \mathrm{hullSurface}\;P$ with
  `pointCloudDistSq (S (k + 1)) P < pointCloudDistSq (S k) P` for every $k \in \mathbb{N}$, while
  $\inf_k d(S_k, P) \ge (1/32)^2 > 0$ and $P \not\subseteq S_m$ for all $m \in \mathbb{N}$.
- **Amended statements**: `Papers.arxiv_2401_14189.tendsto_pointCloudDistSq_of_antitone` proves
  convergence to $\inf_k d(S_k, P)$; `Papers.arxiv_2401_14189.contraction_terminates_of_activeInclusion`
  (`MetricConvergence.lean`) proves finite termination at $m \le |P|$ with $P \subseteq S_m$ and
  $d(S_m, P) = 0$ whenever each active step retains already-captured points of $P$ and captures at
  least one uncaptured point of $P$; and `Papers.arxiv_2401_14189.pointCloud_contraction_theorem`
  (`ContractionTheorem.lean`) constructs a genuine polyhedral contraction sequence satisfying this
  active-capture property.

### 2. Two-Sided vs. One-Sided Hausdorff Distance Between $S_k$ and Finite $P$

- **Source location**: Section 4, Proof of Lemma 4.2, Step 3 (`CC11.tex:383-387`).
- **Note**: `CC11.tex:386` states that the Hausdorff distance $d_H(S_k, P)$ approaches $0$ as
  $k \to \infty$ as the continuous surface $S_k$ approaches a state intersecting all points of the
  finite cloud $P$. For any surface $S$ containing a non-degenerate line segment $[a, b]$ ($a \ne b$)
  — in particular any closed polyhedral surface in dimension $d \ge 2$ — and any finite set $P$, the
  symmetric Hausdorff distance $\max(\sup_{x \in S} d(x, P), \sup_{p \in P} d(p, S))$ is bounded
  strictly away from $0$ because $[a, b] \setminus P$ is nonempty.
- **Counterexamples**: `Papers.arxiv_2401_14189.hausdorffEDist_pos_of_segment_subset_of_finite`,
  `Papers.arxiv_2401_14189.hausdorffDist_pos_of_segment_subset_of_finite`, and
  `Papers.arxiv_2401_14189.exists_hullSurface_hausdorffDist_pos_three` (`MetricDiscrepancies.lean`).
- **Amended statements**: Replacing symmetric Hausdorff distance by the canonical one-sided
  (directed) Hausdorff distance $\sup_{p \in P} \inf_{x \in S} \|p - x\|$
  (`Metric.directedHausdorffDist (P : Set E) S`),
  `Papers.arxiv_2401_14189.tendsto_directedHausdorffDist_iff_tendsto_pointCloudDistSq` and
  `Papers.arxiv_2401_14189.directedHausdorffDist_finset_eq_zero_iff_subset`
  (`MetricConvergence.lean`) establish equivalence with $d(S_k, P) \to 0$ and exact vanishing iff
  $P \subseteq S$ for closed nonempty $S$.

### 3. Pairwise Facet Disjointness and Subset-Hyperplane Intersections

- **Source location**: Section 2, Condition 3 (`CC11.tex:242-245`) and Section 4, Proof of
  Lemma 4.2, Step 4 (`CC11.tex:390-396`).
- **Note**:
  1. `CC11.tex:242-245` writes $\forall i \ne j,\; F_i \cap F_j = \emptyset$ for the facets of a
     closed polyhedral surface; closed facets of a closed polyhedral surface (including the initial
     convex hull) necessarily share boundary ridges and vertices (as later reflected in
     `CC11.tex:266-267`).
  2. `CC11.tex:392-395` models facets as full affine hyperplanes $\mathcal{H}(C)$ for $C \subseteq P$
     with $|C| \ge d + 1$ and writes $F_i \cap F_{k+1} \subseteq \mathcal{H}(C \cap C_i)$; in
     $\mathbb{R}^3$, disjoint 4-point coplanar subsets $C_1, C_2 \subseteq P$ ($C_1 \cap C_2 = \emptyset$)
     can span distinct 2-dimensional planes whose affine spans and convex hulls intersect along a
     line segment, while $\mathrm{affineSpan}(\emptyset) = \bot$.
- **Counterexamples**: `Papers.arxiv_2401_14189.exists_hullSurface_facets_inter_nonempty` and
  `Papers.arxiv_2401_14189.exists_disjoint_subset_hyperplanes_inter_nonempty`
  (`FacetDiscrepancies.lean`).
- **Amended statements**: `Papers.arxiv_2401_14189.IsNonCrossingFacetFamily` (`Defs.lean`) models
  facets as nonempty convex polytopes whose pairwise intersections lie in the intersection of their
  intrinsic frontiers (`F₁ ∩ F₂ ⊆ intrinsicFrontier ℝ F₁ ∩ intrinsicFrontier ℝ F₂`), implying
  pairwise disjoint relative interiors (`IsNonCrossingFacetFamily.disjoint_intrinsicInterior`).

### 4. Unrestricted Interior-Volume Infimum and Interior-vs.-Frontier Membership

- **Source location**: Section 3, Theorem 3.1, Condition 3 (`CC11.tex:300-305`).
- **Note**: `CC11.tex:302-304` expresses termination via
  $\min_{S'} \{ \mathrm{Volume}(\mathrm{Int}(S')) \mid P \subseteq \mathrm{Int}(S') \subseteq \mathbb{R}^d \}$
  together with $\forall p_i \in P,\; p_i \in S$. Over arbitrary open interiors containing a finite
  set $P \subset \mathbb{R}^d$ ($d \ge 1$), the Lebesgue volume can be made smaller than any
  $\varepsilon > 0$ (infimum $0$) by taking small open balls around each point of $P$; moreover,
  requiring $P \subseteq \mathrm{interior}(B)$ is disjoint from requiring $P \subseteq \mathrm{frontier}(B)$
  whenever $P$ is nonempty.
- **Counterexamples**: `Papers.arxiv_2401_14189.exists_open_superset_volume_lt` and
  `Papers.arxiv_2401_14189.subset_interior_disjoint_frontier` (`MetricDiscrepancies.lean`).
- **Amended statements**: `Papers.arxiv_2401_14189.pointCloud_contraction_theorem` and
  `Papers.arxiv_2401_14189.continuous_pointCloud_contraction_theorem` (`ContractionTheorem.lean`)
  maintain enclosure $P \subseteq B_k$ inside compact star-shaped bodies $B_k$ with surface
  $S_k = \mathrm{frontier}(B_k)$, strictly decreasing Haar volume $\mu(B_{k+1}) < \mu(B_k)$ across
  active steps until every point of $P$ transitions from $\mathrm{interior}(B_0)$ onto the boundary
  surface $S_m = \mathrm{frontier}(B_m)$.

### 5. Closest-Point Constraint and Degenerate Simplices in the Minimal-Area Formulation

- **Source location**: Section 2, Condition 5 (`CC11.tex:264-268`).
- **Note**: In the variational display `CC11.tex:265`, conformance of $S'$ to $P$ is written
  as $\forall p_i \in P,\; \exists x_i \in S' \text{ closest to } p_i$ without requiring zero
  residual distance or closed $(d - 1)$-simplicial sphere topology over $P$. By compactness, every
  nonempty compact set $S' \subseteq \mathbb{R}^d$ — including the single-point facet family
  `{{x₀}}` with $(d - 1)$-dimensional Hausdorff area `μH[d - 1] = 0` for $d \ge 2$ — admits a
  closest point to each $p_i \in P$ without intersecting $P$; furthermore, even when $P \subseteq S'$
  is enforced, the discrete union of singleton 0-simplices `P.image ({·})` has `μH[d - 1] = 0` for
  $d \ge 2$ unless $(d - 1)$-sphere / $(d - 1)$-simplex surface structure is required.
- **Counterexamples**: `Papers.arxiv_2401_14189.forall_exists_closest_of_isCompact_nonempty`,
  `Papers.arxiv_2401_14189.exists_singleton_closest_witness`, and
  `Papers.arxiv_2401_14189.hausdorffMeasure_discretePointCloud_eq_zero`
  (`MetricDiscrepancies.lean`).
- **Amended statements**: `Papers.arxiv_2401_14189.subset_iff_forall_exists_closest_zero` and
  `Papers.arxiv_2401_14189.IsAdmissiblePointCloudSurface` (`MetricConvergence.lean`), together
  with `Papers.arxiv_2401_14189.exists_min_hausdorffArea_admissible_surface`
  (`ContractionWitness.lean`), strengthen closest-point conformance via $\mathrm{dist}(p_i, x_i) = 0$
  (equivalent to $P \subseteq S'$) and prove unconditional existence of a finite-area
  $\mu_H^{d-1}$-minimizer over all closed sphere-homeomorphic non-crossing $(d - 1)$-simplicial
  surfaces spanned by $d$-element subsets of $P$ (nonemptiness witnessed by `(K m).vertices = P` in
  `pointCloud_contraction_theorem`).

### 6. Union vs. Intersection of Facet Boundaries in Section 5

- **Source location**: Section 5, Items 2 and 3 (`CC11.tex:448, 456`).
- **Note**: When extending a facet $F_{\mathrm{near}}$ to $F_{\mathrm{new}}$,
  `CC11.tex:448, 456` writes the non-crossing constraint as
  $F_i \cap F_{\mathrm{new}} \subseteq \partial F_i \cup \partial F_{\mathrm{new}}$ (with a union
  $\cup$ rather than an intersection $\cap$). Using $\partial F_i \cup \partial F_{\mathrm{new}}$
  allows a vertex or edge of $F_{\mathrm{new}}$ ($\subseteq \partial F_{\mathrm{new}}$) to pierce
  straight into the relative interior of $F_i$, creating a genuine geometric cross-intersection.
- **Counterexample**: `Papers.arxiv_2401_14189.exists_triangles_inter_subset_union_frontier_crossing`
  (`FacetDiscrepancies.lean`) exhibits two non-degenerate 3D triangles $F_1, F_2 \subset \mathbb{R}^3$
  with $F_1 \cap F_2 = \{q_0\} \subseteq \mathrm{intrinsicFrontier}\;\mathbb{R}\;F_1 \cup \mathrm{intrinsicFrontier}\;\mathbb{R}\;F_2$
  while $q_0 \in \mathrm{intrinsicInterior}\;\mathbb{R}\;F_1 \cap F_2$, violating
  `IsNonCrossingFacetFamily {F₁, F₂}`.
- **Amended statements**: `Papers.arxiv_2401_14189.admissibleRidgeExtensions` and
  `Papers.arxiv_2401_14189.exists_min_facetProximityIntegral` (`Methodology.lean`), together with
  `Papers.arxiv_2401_14189.isNonCrossingFacetFamily_replaceTriFacet`,
  `Papers.arxiv_2401_14189.firstStep_hull_replaceTriFacet_nonCrossing`, and
  `Papers.arxiv_2401_14189.exists_min_hull_ridgeExtension_proximityIntegral`
  (`TetrahedralCap.lean`), enforce the intersection-of-intrinsic-frontiers condition
  $F_{\mathrm{new}} \cap F_i \subseteq \mathrm{intrinsicFrontier}\;\mathbb{R}\;F_{\mathrm{new}} \cap \mathrm{intrinsicFrontier}\;\mathbb{R}\;F_i$.

## Source & Attribution

- **Title**: *Form Convex Hull to Concavity: Surface Contraction Around a Point Set*
- **Author(s)**: Netzer Moriya
- **Copyright**: Copyright © 2024 Netzer Moriya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.14189 (`arXiv:2401.14189v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical claims, proofs, algorithmic constructions, complexity bounds, and geometric
diagrams in `CC11.tex` are formalized inside `namespace Papers.arxiv_2401_14189` under standard
Lean axioms:

- **Section 2 & Lemma 4.1 (`MetricConvergence.lean`, `ContractionWitness.lean`, `Defs.lean`)**:
  explicit barycentric convex combination characterization `convexHull_eq_convexCombSet`, point and
  segment encapsulation in `convexHull ℝ (P : Set E)`, minimality among enclosing convex sets,
  extreme-point inclusion in `hullSurface P = frontier (convexHull ℝ (P : Set E))`, repaired
  zero-residual closest-point characterization (`subset_iff_forall_exists_closest_zero`), and
  unconditional minimal-area variational existence (`IsAdmissiblePointCloudSurface`,
  `exists_min_hausdorffArea_admissible_surface`).
- **Section 3 — Point Cloud Contraction Theorem (`ContractionTheorem.lean`,
  `ContractionWitness.lean`)**: for any finite point cloud `P` with nonempty convex-hull interior
  in a finite-dimensional real normed space `E` of dimension `d ≥ 2`, both discrete iterative
  (`pointCloud_contraction_theorem`) and continuous-time (`continuous_pointCloud_contraction_theorem`,
  with jointly continuous surface deformation `H : ℝ → E → E` on `Set.Icc 0 1 ×ˢ S_t 0`) polyhedral
  contractions are constructed using boundary simplicial complexes, stellar point insertion, and
  piecewise-linear radial star-body pushouts from
  `PaperLib.Geometry.Convex.PolytopeTriangulation.{Basic,Boundary,Stellar,Radial}`. Starting from
  `B 0 = convexHull ℝ (P : Set E)` and `S 0 = hullSurface P`, every intermediate surface `S k` is a
  closed `(d - 1)`-sphere-homeomorphic union of non-crossing `(d - 1)`-simplices enclosing `P`,
  strictly decreasing additive Haar volume on active steps, and terminating in at most `P.card`
  steps at a closed non-crossing polyhedral surface with `(K m).vertices = (P : Set E)` and
  `(P : Set E) ⊆ S m`. Concrete 3D witnesses (`exists_threeDim_concave_contraction_witness`,
  `exists_threeDim_continuous_concave_witness`) verify strict volume contraction and genuine
  non-convexity (`¬ Convex ℝ B₁`) on a 5-point cloud, while
  `not_exists_sphere_homeomorph_containing_three_dim_one` establishes sharpness of `d ≥ 2`.
- **Section 4 — Lemma 4.2 (`MetricConvergence.lean`)**: nonnegativity and antitone convergence of
  `pointCloudDistSq`, equivalence with convergence of canonical one-sided
  `Metric.directedHausdorffDist`, closure membership characterization at distance zero, and finite
  termination under active point capture (`contraction_terminates_of_activeInclusion`).
- **Section 5 & Section 6 Figure 2 (`Methodology.lean`, `TetrahedralCap.lean`, `Complexity.lean`)**:
  3D triangular facet centroids (`Finset.centroid` bridge) and coordinate Euclidean distance
  (`nearestFacetCentroidDist`), attainment of point-to-facet `Metric.infDist`, facet extension
  `extendFacet`, concrete non-crossing ridge extensions `admissibleRidgeExtensions` and minimization
  of the Hausdorff proximity integral (`facetProximityIntegral`,
  `exists_min_facetProximityIntegral`, `exists_min_hull_ridgeExtension_proximityIntegral`), 1-to-3
  tetrahedral facet replacement `replaceTriFacet`, 2-manifold edge-link incidence preservation (`2`
  triangles per edge on both `tetraBoundaryTriangles` and `replaceTriFacet ℱ A B C P`),
  unconditional non-crossing preservation for first-step convex-hull boundary indentations
  (`firstStep_hull_replaceTriFacet_nonCrossing`) and general tent-visible replacements
  (`isNonCrossingFacetFamily_replaceTriFacet`), exact geometric verification of the TikZ tetrahedron
  in Figure 2 (`fig2_tetrahedron_valid`), and `Asymptotics.IsBigO` bounds for `algCost` and
  `contractionPhaseCost` (`O(n^2)` worst case with `Ω(n^2)` balanced lower bound, `O(n log n)` for
  logarithmic hull size, and `O((n - m) log (n - m))` for the post-hull contraction phase).

Empirical simulation visualizations in Section 6 (`CC11.tex:515-523, 596-620`, referencing external
plot images `PC1img.png`, `PC2img.png`, `F1img.png`, `F2img.png` not included in the arXiv TeX
archive and reporting an empirical $\approx n/100$ average iteration observation) are experimental
illustrations rather than mathematical statements; the geometric TikZ construction in Figure 2
(`CC11.tex:530-591`) is formalized completely in `TetrahedralCap.lean`. Several informal statement
phrasings in `CC11.tex` require mathematical refinements; see `## Formalization Notes` for details and compiling
counterexamples.

## Module Map

| Module | Lines | Contents |
|:--- | ---: |:--- |
| `Papers/arxiv_2401_14189.lean` | 61 | Top-level umbrella re-exporting all formalization modules |
| `Papers/arxiv_2401_14189/Defs.lean` | 523 | `hullSurface`, `convexCombSet`, `pointCloudDistSq`, `Metric.directedHausdorffDist` bridge, `IsNonCrossingFacetFamily`, `surfaceOfFacets` |
| `Papers/arxiv_2401_14189/MetricConvergence.lean` | 427 | Section 2, Lemma 4.1, Lemma 4.2, Hausdorff area finiteness, and `IsAdmissiblePointCloudSurface` |
| `Papers/arxiv_2401_14189/ContractionTheorem.lean` | 787 | Discrete iterative and continuous-time general-`d` Point Cloud Contraction Theorems (Section 3, Theorem 3.1) |
| `Papers/arxiv_2401_14189/ContractionWitness.lean` | 420 | 5-point 3D non-convex contraction witnesses, 1D sphere-topology sharpness, and unconditional `exists_min_hausdorffArea_admissible_surface` |
| `Papers/arxiv_2401_14189/Methodology.lean` | 379 | 3D facet centroids (`Finset.centroid`), nearest-centroid / closest-point selection, `extendFacet`, `admissibleRidgeExtensions`, and `facetProximityIntegral` |
| `Papers/arxiv_2401_14189/TetrahedralCap.lean` | 798 | `replaceTriFacet`, mesh-level 2-manifold edge links, convex-hull indentation, unconditional ridge-extension optimization, and TikZ Figure 2 |
| `Papers/arxiv_2401_14189/Complexity.lean` | 323 | `algCost` and `contractionPhaseCost` `Asymptotics.IsBigO` complexity bounds and tightness |
| `Papers/arxiv_2401_14189/MetricDiscrepancies.lean` | 603 | Counterexamples for strict-decrease positive limits, two-sided Hausdorff distance, open-set volume infima, and unconstrained / 0-simplex area degeneracies |
| `Papers/arxiv_2401_14189/FacetDiscrepancies.lean` | 674 | Counterexamples for pairwise facet disjointness, disjoint-subset hyperplanes, and union-of-frontiers piercing |
