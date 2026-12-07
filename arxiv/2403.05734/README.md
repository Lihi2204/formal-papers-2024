# Cassini Sets in Taxicab Geometry

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Alexander Habib and Dylan Helliwell**, *Cassini sets in taxicab geometry* (`arXiv:2403.05734v2`).

## Formalization Notes

The following minor boundary-parameter note was recorded while formalizing the compiled LaTeX source (`taxicab-cassini-2.tex`) of Alexander Habib and Dylan Helliwell, *Cassini sets in taxicab geometry* (`arXiv:2403.05734v2`, 2024-03-08).

### 1. Degenerate Parameter `r = 0` in the Topological Paragraph of Theorem A

- **Source location**: `arXiv:2403.05734v2`, Section 3, Theorem A (`taxicab-cassini-2.tex`, lines 302–310).
- **Observation**: Theorem A states its hypotheses for $p, q \in (\mathbb{R}^2, d)$ and $r \ge 0$. While all regional intersection formulas (in quadrants, the central rectangle, and half-strips), boundary-coincidence properties, and standard-position algebraic Equations (1)–(3) hold for every $r \ge 0$ (and the supercritical condition $r > r^* = \frac{1}{2} d(p, q) \ge 0$ automatically implies $r > 0$), the subcritical and critical topological descriptions in line 309 require $r > 0$ (matching the hypothesis $r > 0$ stated in Lemma 4.1, after which line 417 notes that $K(p, q; 0) = \{p, q\}$):
  1. When $r = 0$ and $p \neq q$ (for example $p = (1, 1)$ and $q = (-1, -1)$ in general position, so $0 = r < r^* = 2$), $K(p, q; 0) = \{p, q\}$ consists of two isolated points rather than two simple closed curves.
  2. When $r = 0$ and $p = q$, $p$ and $q$ lie on the same coordinate line with $r = r^* = 0$, while $K(p, p; 0) = \{p\}$ is a singleton rather than a space homeomorphic to two squares sharing a vertex.
- **Lean counterexamples**:
  - `Papers.arxiv_2403_05734.not_exists_two_isJordanCurve_cassiniSet_zero` (`Papers/arxiv_2403_05734/Topology.lean`) verifies at $p = (1, 1)$, $q = (-1, -1)$, $r = 0$ that $0 \le r < r^*$ holds while `cassiniSet p q 0` cannot be written as a union of two simple closed curves (`TauCeti.IsJordanCurve`).
  - `Papers.arxiv_2403_05734.not_homeomorph_twoSquaresSharingVertex_cassiniSet_zero_self` (`Papers/arxiv_2403_05734/Topology.lean`) verifies for every $p$ at $r = 0$ that $r = r^* = 0$ and $p, p$ share a coordinate line while `cassiniSet p p 0` is not homeomorphic to `twoSquaresSharingVertex`.
- **Amended statements**:
  - `Papers.arxiv_2403_05734.cassiniSet_zero_eq_pair` (`SupportingStructure.lean`) characterizes the $r = 0$ case $K(p, q; 0) = \{p, q\}$.
  - `Papers.arxiv_2403_05734.exists_disjoint_isJordanCurve_union_of_lt`, `Papers.arxiv_2403_05734.homeomorph_twoSquaresSharingEdge_of_eq`, `Papers.arxiv_2403_05734.homeomorph_twoSquaresSharingVertex_of_eq`, `Papers.arxiv_2403_05734.isJordanCurve_cassiniSet_of_gt`, and `Papers.arxiv_2403_05734.cassiniSet_geometric_description` (`TopologyModels.lean`, `Topology.lean`) establish the sharp topological classification for all $r > 0$ (and unconditionally for $r > r^*$).

## Source & Attribution

- **Title**: *Cassini sets in taxicab geometry*
- **Author(s)**: Alexander Habib, Dylan Helliwell
- **Copyright**: Copyright © 2024 Alexander Habib, Dylan Helliwell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.05734 (`arXiv:2403.05734v2`, posted 2024-03-08); arXiv math.MG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2403_05734.lean` and `Papers/arxiv_2403_05734/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every formalizable definition, lemma, theorem, and corollary in the paper is formalized and proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems, no unproven conjecture assumptions, and no omitted sections:

- **Taxicab plane, lines, regions, proximity sets, and isometry group (`SupportingStructure.lean`)**:
  - Models the taxicab plane canonically as `TaxicabPlane := WithLp 1 (ℝ × ℝ)` with metric $d(p, q) = |p_1 - q_1| + |p_2 - q_2|$, defining Cassini sets $K(p, q; r) = \{x \mid d(x, p)\,d(x, q) = r^2\}$, filled Cassini sets $L(p, q; r) = \{x \mid d(x, p)\,d(x, q) < r^2\}$, closed sublevel sets $\overline{L}(p, q; r)$, and the critical parameter $r^* = \frac{1}{2} d(p, q)$.
  - Formalizes coordinate lines $cl^1(p), cl^2(p)$, guide lines $gl^+(p), gl^-(p)$ of slope $\pm 1$, coordinate complements $c^1(p, q), c^2(p, q)$, guide complements $g^+(p, q), g^-(p, q)$ (including the involutive duality $(g^+(g^+, g^-), g^-(g^+, g^-)) = (p, q)$), midpoint $m(p, q)$, the nine closed regions (four quadrants, four half-strips, and central rectangle $R = \{x \mid d(x, p) + d(x, q) = d(p, q)\}$), and the sign functions $\sigma_p$.
  - Proves Lemma 2.1: $H(a, b) \cup H(a, c) = \mathbb{R}^2$ whenever $b$ and $c$ lie on distinct guide lines through $a$.
  - Proves that the full isometry group of the taxicab plane is isomorphic to $\mathbb{R}^2 \rtimes D_4$ (`taxicabIsometryGroupEquiv`), that every pair of points can be mapped into standard position by a taxicab isometry, and that Cassini sets are equivariant under taxicab isometries and dilations.
- **Algebraic equations and regional geometric description (`RegionalEquations.lean`, `RegionalDescription.lean`)**:
  - Defines the conjugate Euclidean hyperbola pair $\mathcal{H}(p; r)$ (`guideHyperbolaPair`) centered at $p$ with guide-line asymptotes and coordinate-axis vertices $p \pm (r, 0), p \pm (0, r)$.
  - Establishes the standard-position sign-expanded identity (Equation (4)) and the interior equations of Theorem A in quadrants (Equation (1)), the central rectangle (Equation (2)), and half-strips (Equation (3)).
  - Proves the general-position regional clauses of Theorem A: $K \cap Q$ in each quadrant is empty or a guide-line segment between the defining coordinate lines; $K \cap R$ in the central rectangle is empty ($r > r^*$), a single guide-line segment $E(p, q) \cap R$ ($r = r^*$), or a pair of parallel guide-line segments ($r < r^*$); $K \cap S = \mathcal{H}(g, r) \cap S$ in each half-strip where the guide lines defining $g \in \{g^+, g^-\}$ avoid $\mathrm{int}(S)$; and all regional pieces coincide along shared coordinate lines.
- **Global topological classification (`TopologyModels.lean`, `Topology.lean`)**:
  - Proves the topological transition of Theorem A at $r^* = \frac{1}{2} d(p, q)$: for $0 < r < r^*$, $K(p, q; r)$ is a disjoint union of two simple closed curves (`TauCeti.IsJordanCurve`); for $r > r^*$, $K(p, q; r)$ is a single simple closed curve; and for $r = r^* > 0$, $K(p, q; r)$ is homeomorphic to two squares sharing an edge (`twoSquaresSharingEdge`) when $p$ and $q$ do not share a coordinate line and to two squares sharing only a vertex (`twoSquaresSharingVertex`) when $p$ and $q$ share a coordinate line.
  - Provides concrete general-position verification on the paper's Figure 5 benchmark $p = (8, 3), q = (-8, -3)$ across subcritical ($r = 8$), critical ($r = 11$), and supercritical ($r = 16$) parameters.
- **Boundary identity, guide-complement characterizations, and convexity (`Characterization.lean`)**:
  - Proves Lemma 4.1: $K(p, q; r) = \partial L(p, q; r)$ for all $r > 0$.
  - Proves Theorem B and Theorem C expressing any filled Cassini set $L(p, q; r)$ ($r \ge 0$) both as a union of intersections and as an intersection of unions of the four filled guide Cassini sets $L(p, g^\pm; r), L(q, g^\pm; r)$, together with both distributive-law corollaries in Section 4 and a general-position witness of strict inclusion.
  - Formalizes the Section 1 convexity properties: for $r > 0$, neither $K(p, q; r)$ nor its open/closed filled regions are geodesically convex (`Metric.IsGeodesicallyConvex`), and the filled regions are linearly convex (`Convex ℝ`) if and only if $d(p, q) = 0$ (when $K(p, p; r)$ is a taxicab circle).

## Section-to-Module Mapping

| Paper Section (`arXiv:2403.05734v2`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2403_05734.lean` | Re-exports all modules below under `namespace Papers.arxiv_2403_05734` |
| §1 Introduction (definitions) & §2 Supporting structure (Lemma 2.1) | `Papers/arxiv_2403_05734/SupportingStructure.lean` | `TaxicabPlane`, `cassiniSet`, `filledCassiniSet`, `criticalRadius`, `coordLine1`, `coordLine2`, `guideLinePos`, `guideLineNeg`, `coordCompl1`, `coordCompl2`, `guideComplPos`, `guideComplNeg`, `taxicabMidpoint`, `quadrants`, `halfStrips`, `centralRect`, `centralRect_eq_dist_add`, `signPair`, `equidistantSet`, `closerHalfPlane`, `closerHalfPlane_union_eq_univ`, `taxicabIsometryGroupEquiv`, `InStandardPosition`, `exists_isometryEquiv_inStandardPosition`, `image_isometryEquiv_cassiniSet`, `image_smul_cassiniSet_of_nonneg` |
| §3 Standard-position equations & conjugate hyperbolas (Equations (1)–(4)) | `Papers/arxiv_2403_05734/RegionalEquations.lean` | `guideHyperbolaPair`, `image_isometryEquiv_guideHyperbolaPair`, `mem_cassiniSet_iff_sign_expansion`, `mem_cassiniSet_iff_quadrant_eq`, `mem_cassiniSet_iff_centralRect_eq`, `mem_cassiniSet_iff_halfStrip_eq` |
| §3 Regional geometric description (Theorem A, bullets 1–3 & shared boundaries) | `Papers/arxiv_2403_05734/RegionalDescription.lean` | `cassiniSet_inter_quadrant`, `cassiniSet_inter_quadrant_nonempty_iff_of_coordCompl`, `ParallelGuideLines`, `cassiniSet_inter_centralRect_trichotomy`, `cassiniSet_inter_halfStrip`, `existsUnique_guideCompl_disjoint_interior_halfStrip`, `cassiniSet_inter_region_inter_eq`, `iUnion_nineRegions_cassiniSet` |
| §3 Topological models & supercritical Jordan curve (Theorem A, $r > r^*$) | `Papers/arxiv_2403_05734/TopologyModels.lean` | `twoSquaresSharingEdge`, `twoSquaresSharingVertex`, `isJordanCurve_cassiniSet_of_gt` |
| §3 Subcritical & critical topology, master Theorem A & witnesses (Theorem A, $0 < r \le r^*$) | `Papers/arxiv_2403_05734/Topology.lean` | `exists_disjoint_isJordanCurve_union_of_lt`, `homeomorph_twoSquaresSharingEdge_of_eq`, `homeomorph_twoSquaresSharingVertex_of_eq`, `cassiniSet_geometric_description`, `not_exists_two_isJordanCurve_cassiniSet_zero`, `not_homeomorph_twoSquaresSharingVertex_cassiniSet_zero_self`, `figure5_intended_domain_witness` |
| §1 Convexity remarks & §4 Characterization of Cassini sets (Lemma 4.1, Theorems B & C, and distributive-law corollaries) | `Papers/arxiv_2403_05734/Characterization.lean` | `cassiniSet_eq_frontier_filledCassiniSet`, `filledCassiniSet_eq_union_inter`, `filledCassiniSet_eq_inter_union`, `cross_inter_union_eq_union_guideCompl`, `cross_union_inter_eq_inter_guideCompl`, `filledCassiniSet_cross_inclusions`, `exists_strict_subset_cross_inclusions`, `not_isGeodesicallyConvex_closedFilledCassiniSet`, `convex_closedFilledCassiniSet_iff` |

See `## Formalization Notes` for a note on the degenerate parameter $r = 0$ in the topological paragraph of Theorem A.
