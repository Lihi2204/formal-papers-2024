# Greedy Monochromatic Island Partitions (`arXiv:2402.13340`)

Complete Lean 4 formalization of *Greedy Monochromatic Island Partitions* by Steven van den Broek, Wouter Meulemans, and Bettina Speckmann (`arXiv:2402.13340`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Greedy Monochromatic Island Partitions*
- **Author(s)**: Steven van den Broek, Wouter Meulemans, Bettina Speckmann
- **Copyright**: \Copyright{Steven van den Broek, Wouter Meulemans, and Bettina Speckmann}
- **Source**: https://arxiv.org/abs/2402.13340 (`arXiv:2402.13340`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

- **Mathlib**: Euclidean plane `EuclideanSpace ℝ (Fin 2)`, `convexHull`, `geometric_hahn_banach_compact_closed`, `Real.log`, `Complex.arg`, compactness and convexity topology.
- **TauCeti**: `EuclideanGeometry.IsIslandIn` (`TauCeti.Geometry.Islands.Basic`), `EuclideanGeometry.HasCollinearSubset`, `TauCeti.mem_convexHull_insert`.
- **CSLib / cslib-frontier**: `Cslib.Algorithms.Lean.SetCover.greedy` and `Cslib.Algorithms.Lean.SetCover.sum_greedy_le_one_add_log_mul` (`CslibFrontier.Algorithms.Lean.SetCover.Greedy`) for the logarithmic set-cover bounds in Sections 3.1 and 4; `Cslib.Polygonal.PolygonalDrawing.IsEmbedding` and `Cslib.Topology.NumericalGenusZero` (`CslibFrontier.Combinatorics.Graph.Planar.Fary` / `CslibFrontier.Topology.Planar.*`) for the planar contact-graph edge bound `|E| ≤ 3m - 6` in Section 4.

## Main Results Mapping

| Source item (`main.tex`) | Lean declaration | Module |
| :--- | :--- | :--- |
| Section 1–4 core definitions (islands, partitions, covers, general position, greedy runs, compatibility, separating lines) | `IsMonochromaticIsland`, `IsIslandPartition`, `IsIslandCover`, `optPartition`, `optCover`, `InGeneralPosition`, `IsDisjointGreedyRun`, `IsOverlapGreedyRun`, `AreCompatibleIslands`, `Line2D`, `LinesSeparate`, `optLines` | `Defs.lean` |
| Lemma `lemma:disjoint-greedy:greedy-sol-lower` (`main.tex:222-224`) | `disjointGreedy_flatTree_superset` | `DisjointGreedy.lean` |
| Lemma `lemma:disjoint-greedy:lower` (`main.tex:388-390`) | `disjointGreedy_approxRatio_lower` | `DisjointGreedy.lean` |
| Section 3 compatible-partition lower bound (`main.tex:429-431`) | `overlapGreedy_compatible_approxRatio_lower` | `OverlapLower.lean` |
| Lemma `lemma:kgon` (`main.tex:462-464`, Dumitrescu–Pach) | `optPartition_ge_of_alternating_convexPosition` | `ConvexAlternating.lean` |
| Definition `def:island-arrangement` (`main.tex:498-505`, repaired) | `IsIslandArrangement` | `IslandArrangement.lean` |
| Lemma `lemma:greedy-island-intersection-bound` (`main.tex:508-510`) | `greedy_island_boundary_intersections_le` | `GreedyIntersections.lean` |
| Lemma `lemma:bold:augmentation` (`main.tex:584-586`) | `bold_augmentation_base`, `bold_augmentation`, `exists_islandArrangement_all` | `IslandArrangement.lean` |
| Overlap-greedy logarithmic cover bound (`main.tex:400`, `main.tex:627`) | `exists_isOverlapGreedyRun`, `overlapGreedy_length_le` | `BoldOverlapGreedy.lean` |
| Corollary `boldOverlapGreedy` (`main.tex:623-625`) | `extract_compatible_islandPartition`, `boldOverlapGreedy_approxRatio` | `BoldOverlapGreedy.lean` |
| Planar contact-graph edge bound (`main.tex:649`) | `planar_simple_edge_bound`, `disjoint_interior_convex_contact_bound` | `PlanarEdgeBound.lean` |
| Edelsbrunner–Robison–Shen line bound (`main.tex:642-650`, `main.tex:672`) | `optLines_eq_zero_of_optPartition_le_one`, `optLines_le_one_of_optPartition_eq_two`, `exists_linesSeparate_of_islandPartition`, `optLines_le_three_mul_optPartition_sub_six` | `LineSeparation.lean` |
| Arrangement-induced island partition (`main.tex:641`) | `line_arrangement_induces_islandPartition` | `LineGreedy.lean` |
| Line-greedy set cover bound (`main.tex:637-638`, `main.tex:672`) | `exists_isLineGreedyRun`, `lineGreedy_length_le` | `LineGreedy.lean` |
| Dual approximation relations (`main.tex:663-664`) | `optPartition_induces_optLines_approx`, `optLines_induces_optPartition_approx` | `LineGreedy.lean` |
| Lemma `lineGreedy` (`main.tex:668-670`) | `lineGreedy_approxRatio` | `LineGreedy.lean` |

All declarations live in `namespace Papers.arxiv_2402_13340` and are exported through `Papers/arxiv_2402_13340.lean`.

## Formalization Notes

During formalization against `main.tex` (`arXiv:2402.13340`), we recorded the following minor discrepancies and formalized both compiling witnesses and the intended strengthened/repaired statements:

1. **Section 2 flat-tree index and reflection typos (`main.tex:197`, `main.tex:203`)**:
   - At `main.tex:197`, the number of red points in `R^+_{i, j}` is printed as `r_j` rather than `r_i`, although `main.tex:191` defines `r_i = 2^{i+6}` as the number of red points in a square at height `i` (and `j` ranges up to `2^{\ell - 1 - i} - 1`, which exceeds `\ell - 1`). Witness: `Papers.arxiv_2402_13340.section2_rj_typo_witness`.
   - At `main.tex:203`, mirroring the top tree `P^+_{i, j}` to form `P^-_{i, j}` is stated as mirroring over the `$y$-axis` rather than the `$x$-axis`, whereas the coordinates `P^+_{i, j} = (2^i + j \cdot 2^{i+1}, 2.5 - 2^{1-i})` lie in the first quadrant and vertical red islands `V_{i, j} = R^-_{i, j} \cup R^+_{i, j}` share `x`-coordinates and mirror vertically (`y \mapsto -y`, matching Figure 2). Witness: `Papers.arxiv_2402_13340.section2_yaxis_typo_witness`.
   - The formalization in `FlatTreeGeom.lean`–`DisjointGreedy.lean` uses the intended `r_i` count and `$x$-axis` reflection `y \mapsto -y`.

2. **Section 3.1 literal planar-subdivision wording of Definition `def:island-arrangement` (`main.tex:498-505`)**:
   - The third bullet of Definition `def:island-arrangement` (`main.tex:502`) states that *every bounded feature* of the planar subdivision must be a subset of `\CH{I_j}` for some `1 \le j \le i`. When four convex islands form a hollow frame enclosing an uncovered bounded hole around the origin, any planar subdivision covering `\bigcup_j \CH{I_j}` must contain a bounded face intersecting that uncovered hole, so no planar subdivision satisfies all three literal bullets simultaneously.
   - Witness (12-point general-position 4-color hollow frame): `Papers.arxiv_2402_13340.not_exists_literalIslandArrangement_fourFrame` in `BoldOverlapGreedy.lean`.
   - Following the paper's proof (`main.tex:600-616`), `IsIslandArrangement` in `IslandArrangement.lean` tracks the finite family of disjoint open bounded convex *occupied* faces whose closures cover `\bigcup_{j < k, |L[j]| \ge 3} \CH{L[j]}` and whose frontiers lie in `\bigcup \partial \CH{L[j]}`. All downstream results (`bold_augmentation`, `extract_compatible_islandPartition`, and Corollary `boldOverlapGreedy`) hold unconditionally under this formulation.

3. **Section 3.1 `i = 1` boundary case of Lemma `lemma:bold:augmentation` (`main.tex:581`, `main.tex:584-586`)**:
   - `main.tex:581` introduces augmentation for `1 \le i \le m`, and Lemma `lemma:bold:augmentation` (`main.tex:584-586`) bounds the new face count by `f + 2 \OptDJ \cdot (i - 1)`. At `i = 1`, the initial arrangement of `0` islands has `f = 0` faces, so `f + 2 \OptDJ \cdot (1 - 1) = 0`, whereas the augmented arrangement contains `1` face (`\mathrm{int}(\CH{I_1})`).
   - Witness: `Papers.arxiv_2402_13340.bold_augmentation_i_eq_one_witness` in `BoldOverlapGreedy.lean`.
   - We formalize the base case `i = 1` explicitly as `bold_augmentation_base` (producing `1` face) and Lemma `lemma:bold:augmentation` verbatim for all `i \ge 2` (0-indexed `k \ge 1`) as `bold_augmentation`, yielding the exact total bound `1 + \OptDJ \cdot m (m - 1)` in `exists_islandArrangement_all` and Corollary `boldOverlapGreedy` (`boldOverlapGreedy_approxRatio`).
