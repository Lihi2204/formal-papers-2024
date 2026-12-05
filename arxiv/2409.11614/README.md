# Minimum Plane Bichromatic Spanning Trees (`arXiv:2409.11614`)

A `sorry`-free Lean 4 (`v4.36.0`) formalization of **Minimum Plane Bichromatic Spanning Trees** by Hugo A. Akitaya, Ahmad Biniaz, Erik D. Demaine, Linda Kleist, Frederick Stock, and Csaba D. Tóth (`arXiv:2409.11614`), verified entirely under standard Lean axioms.

## Source & Attribution

- **Title**: *Minimum Plane Bichromatic Spanning Trees*
- **Author(s)**: Hugo A. Akitaya, Ahmad Biniaz, Erik D. Demaine, Linda Kleist, Frederick Stock, Csaba D. Tóth
- **Copyright**: Copyright © 2024 Hugo A. Akitaya, Ahmad Biniaz, Erik D. Demaine, Linda Kleist, Frederick Stock, Csaba D. Tóth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.11614 (`arXiv:2409.11614`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Modeling Notes

- **Exact planar Euclidean geometry**: All definitions and theorems are formalized over `EuclideanSpace ℝ (Fin 2)` using `SimpleGraph`, Lebesgue integration (`MeasureTheory`), and `PaperLib` general-position/orientation APIs. All mathematical existence, visibility, expectation, discrete-shift average, $O(\log n)$ approximation, ratio $\rho_n = O(\log n)$, quasi-planarity, and exact crossing-count bounds (upper bounds and tightness constructions) are proved unconditionally under standard Lean axioms. The paper's Real-RAM time-complexity assertions ($O(n \log n)$ in Lemmas 1–2, $O(n \log^2 n)$ randomized and $O(n^3 \log^2 n)$ deterministic in Theorem 1) are outside the scope of this exact-real geometric formalization.
- **Arbitrary finite $n \ge 2$ and multi-color generality**: While Section 2 of the paper assumes $n = 2^k$ for exposition (`main.tex:216`), Lemmas 3 and 4 are proved both in exact $n = 2^k$ form (`expected_optPrime_le_logb`, `discreteAverage_optPrime_le_logb`) and for arbitrary $k \in \mathbb{N}$ / finite $n \ge 2$ via $N = 2^{\lceil \log_2 n \rceil}$ ($N^2 < 4 n^2$). Lemma 1, Lemma 2, and Theorem 1 are proved for arbitrary finite colorings with at least two colors (§2.5, `HasTwoColors`) as well as specialized to two-colored (`Bool`, `HasBothColors`) bichromatic point sets.
- **Self-contained 3-crossing matching inequality**: In Theorem 2 (`main.tex:478`), the source cites Biniaz–Maheshwari–Smid (2021) for the maximum-weight property of pairwise crossing matchings. Here we prove the exact 3-edge cyclic rematching inequality (`three_pairwise_crossing_matching_lt` in `CrossingPatterns.lean`) directly from the planar triangle inequality, requiring zero external axioms.

## Main Results & 1:1 Source Mapping

All declarations live in `namespace Papers.arxiv_2409_11614` and are re-exported by `Papers.arxiv_2409_11614`.

| Paper Result (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Core definitions: bichromatic / properly colored spanning trees, plane graphs, MinBST, MinPBST, $k$-quasi-plane, crossing graph $G_{\mathrm{cr}}$, visibility (`SeesEdge`) (`main.tex:125-190, 229-231, 523`) | `IsProperlyColored`, `HasTwoColors`, `HasBothColors`, `IsProperSpanningTree`, `IsBichromaticSpanningTree`, `graphWeight`, `EdgesCross`, `IsPlane`, `IsPlaneProperSpanningTree`, `IsPlaneBichromaticSpanningTree`, `IsMinProperST`, `IsMinBST`, `IsMinPlaneProperST`, `IsMinPBST`, `crossingGraph`, `crossingCount`, `edgeCrossingCount`, `IsKQuasiPlane`, `IsQuasiPlane`, `SeesEdge` | `Defs.lean` |
| **Lemma 1** (`\label{exsitence-lemma}`, `main.tex:223-227`): every general-position bichromatic (and multi-color) point set admits a plane properly colored spanning tree | `exists_planeProperSpanningTree`, `exists_planeBichromaticSpanningTree` | `Existence.lean` |
| **Lemma 2** (`\label{merge-point-cor}`, `main.tex:238-242`): an external point $q \notin \mathrm{conv}(V(G))$ sees an edge of any connected plane geometric graph $G$, yielding a crossing-free properly colored attachment | `exists_seesEdge_and_noncrossing`, `exists_seesEdge`, `exists_noncrossing_proper_attachment` | `Visibility.lean` |
| Normalization to $[1, 2]^2$ with $\mathrm{OPT} \ge 1$, grid surrogate $\mathrm{OPT}'_i$ and $\mathrm{OPT}'$, and axis-separated merge Cases (1)–(3) (`main.tex:246-320, 348-362`) | `IsNormalizedPos`, `exists_normalizePoints`, `one_le_graphWeight_of_isNormalizedPos`, `optPrimeLevel`, `optPrime`, `exists_axisSeparated_merge` | `QuadtreeMerge.lean` |
| Bottom-up shifted quadtree construction, planarity, measurability, and deterministic charging bound $|T| \le \sqrt{2}\,\mathrm{OPT} + 4\sqrt{2}\,\mathrm{OPT}'$ (`main.tex:248-298, 364-371`) | `quadtreeTree`, `isPlaneProperSpanningTree_quadtreeTree`, `measurable_graphWeight_quadtreeTree`, `graphWeight_quadtreeTree_le_tight`, `graphWeight_quadtreeTree_le` | `Quadtree.lean` |
| **Lemma 3** (`\label{opt-lemma-logn}`, `main.tex:326-346`): continuous random shift expectation $\mathbb{E}[\mathrm{OPT}'] \le \sqrt{2}(1 + \log_2 n)\,\mathrm{OPT}$ | `expected_optPrime_le`, `expected_optPrime_le_logb` | `Approximation.lean` |
| **Lemma 4** (`\label{opt-lemma-discrete}`, `main.tex:382-408`): discrete random shift expectation $\mathbb{E}[\mathrm{OPT}'] \le (\sqrt{2} + 2)(1 + \log_2 n)\,\mathrm{OPT}$ | `discreteAverage_optPrime_le`, `discreteAverage_optPrime_le_logb` | `Approximation.lean` |
| **Theorem 1** (`main.tex:209-212, 372, 380, 414-417`): continuous randomized, discrete ($N^2 < 4n^2$ shifts), and derandomized $O(\log n)$-approximation for MPBST (multi-color and bichromatic), plus $\rho_n = O(\log n)$ (`main.tex:195, 546`) | `randomized_quadtree_approx_proper`, `discrete_quadtree_approx_proper`, `exists_log_approx_planeProperSpanningTree`, `exists_log_approx_planeBichromaticSpanningTree`, `minPBST_le_log_mul_minBST` | `Approximation.lean` |
| **Lemma 5** (`\label{endpoint-lemma}`, `main.tex:442-449`): endpoints of $\delta(e_1, e_2)$ between two crossing edges of a MinBST have different colors | `OnSideOfEdge`, `IsShortestEdgePath`, `minBST_crossing_sides_diff_color`, `minBST_crossing_path_endpoints_diff_color` | `CrossingPatterns.lean` |
| **Theorem 2** (`\label{three-planar}`, `main.tex:465-488`): every Euclidean MinBST is quasi-plane (no three edges pairwise cross) | `isQuasiPlane_of_isMinBST` | `CrossingPatterns.lean` |
| **Proposition 1** (`\label{pp:shortest-edge}`, `main.tex:496-504`): every MinBST contains a closest bichromatic pair as an edge, and no such edge is crossed | `exists_closest_bichromatic_edge_of_isMinBST`, `closest_bichromatic_edge_crossing_free`, `exists_crossing_free_edge_of_isMinBST` | `CrossingPatterns.lean` |
| **Proposition 2** (`\label{pp:crossings}`, `main.tex:509-527`): every MinBST on $n \ge 2$ points has at most $\lfloor n^2/4 \rfloor - n + 1 = (\lfloor n/2 \rfloor - 1)(\lceil n/2 \rceil - 1)$ crossings, and this bound is tight for every $n \ge 2$ | `crossingCount_le_of_isMinBST`, `crossingCount_le_prod_of_isMinBST`, `crossingCount_le_int_of_isMinBST`, `exists_isMinBST_crossingCount_eq` | `CrossingPatterns.lean`, `CrossingTightness.lean` |
| **Proposition 3** (`\label{pp:localcrossings}`, `main.tex:530-537`): every edge of a MinBST on $n \ge 3$ points crosses at most $n - 3$ other edges, and this bound is tight for every $n \ge 3$ | `edgeCrossingCount_le_of_isMinBST`, `exists_isMinBST_edgeCrossingCount_eq` | `CrossingPatterns.lean`, `CrossingTightness.lean` |
| Joint non-vacuity witnesses on non-degenerate 4- and 5-point planar configurations | `exists_isMinPBST`, `witness_crossing_minBST_fin5`, `witness_lemma2_seesEdge_fin4`, `witness_lemma5_shortestEdgePath_fin4`, `witness_normalized_quadtree_fin5` | `Witnesses.lean` |

## Upstream Library Reuse

This formalization builds directly on canonical `Mathlib` and `PaperLib` definitions and theorems:

- **`PaperLib.Topology.Dimension.GeneralPosition`**: `EuclideanSpace.InGeneralPosition`, `EuclideanSpace.momentCurve`, `EuclideanSpace.inGeneralPosition_momentCurve`, `EuclideanSpace.InGeneralPosition.injective`, `EuclideanSpace.InGeneralPosition.add_smul`.
- **`PaperLib.Geometry.Euclidean.AnnulusTrilateration`**: `EuclideanGeometry.planarCross`, `EuclideanGeometry.planarCross_ne_zero_iff_not_collinear`, and bilinearity/antisymmetry lemmas.
- **`Mathlib`**: `EuclideanSpace`, `openSegment`, `segment`, `convexHull`, `SimpleGraph.IsTree`, `SimpleGraph.CliqueFree.card_edgeFinset_le`, `SimpleGraph.turanNumber_two`, and `MeasureTheory` Lebesgue integration on $\mathbb{R}^2$.
