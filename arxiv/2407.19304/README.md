# Map-Matching Queries under Fréchet Distance on Low-Density Spanners (`arXiv:2407.19304`)

Lean 4 formalization of Kevin Buchin, Maike Buchin, Joachim Gudmundsson, Aleksandr Popov, and
Sampson Wong, *"Map-Matching Queries under Fréchet Distance on Low-Density Spanners"*
(`arXiv:2407.19304`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom or megatheorem axioms.

Every sound definition, lemma, and distance-query theorem of the paper — including `thm:sp`,
`lem:grid`, `lem:grid_all`, `lem:clustered`, `lem:cluster_ds`, `thm:segm` (distance queries),
`lem:ld_points`, `lem:trough_ld`, `lem:ld_ds`, and `thm:main` (distance queries) — is formally
verified in `namespace Papers.arxiv_2407_19304`, together with an unconditional joint
non-degenerate non-vacuity witness on the 4-vertex unit square graph
(`Papers.arxiv_2407_19304.unitSquareGraph_nonvacuity`).

As documented below in **Refuted Key Results** and **Formalization Notes**, the subpath-optimality
lemma (`main.tex:720-725`) and snapped-grid path-reporting analysis (`main.tex:726-743`) are
unconditionally refuted by explicit finite counterexamples under standard Lean axioms, and the
strictly dependent `O(ℓ / ε)` path-reporting subclaims of `thm:segm` and `thm:main` are
accordingly omitted.

## Source & Attribution

- **Title**: *Map-Matching Queries under Fréchet Distance on Low-Density Spanners*
- **Author(s)**: Kevin Buchin, Maike Buchin, Joachim Gudmundsson, Aleksandr Popov, Sampson Wong
- **Copyright**: Copyright © 2024 Kevin Buchin, Maike Buchin, Joachim Gudmundsson, Aleksandr Popov, Sampson Wong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.19304 (`arXiv:2407.19304`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Unnumbered Subpath-Optimality Lemma (`main.tex:720-725`, `arXiv:2407.19304`)** — refuted under
  all standing and local hypotheses by `Papers.arxiv_2407_19304.not_subpath_argmin_frechet`
  (`Papers/arxiv_2407_19304/ReportingAudit.lean`).
- **Snapped-Grid Recursive Path-Reporting Claim (`main.tex:726-743`, `arXiv:2407.19304`)** —
  refuted under all standing hypotheses by `Papers.arxiv_2407_19304.reporting_snapped_grid_drift`
  (`Papers/arxiv_2407_19304/ReportingAudit.lean`).
Downstream results not formalized (depend on the refuted lemma at `main.tex:720-725` and snapped-grid
recursion at `main.tex:726-743`, refuted by `Papers.arxiv_2407_19304.not_subpath_argmin_frechet`
and `Papers.arxiv_2407_19304.reporting_snapped_grid_drift`): the `O(ℓ / ε)` path-reporting
subclaims of the segment-query theorem (`thm:segm`, `main.tex:838-840, 868-870`) and the main
theorem (`thm:main`, `main.tex:237-238, 1086-1091`).

## Formalization Notes

1. **Low-density to lankiness constant (`main.tex:294`, `arXiv:2407.19304`)**:
   In Section 2, the paper remarks that every `λ`-low-density graph is `λ`-lanky. Under
   `def:density` (`main.tex:125-130`, counting edges of length `≥ 2r` intersecting a closed disk of
   radius `r`) and `def:lanky` (`main.tex:286-290`, counting edges of length `≥ r` cut by a disk of
   radius `r`), the literal factor `λ` does not hold in general:
   `Papers.arxiv_2407_19304.not_isLanky_of_isLowDensity` (`GraphProps.lean`) constructs a finite
   `1`-low-density graph that is not `1`-lanky. Covering the radius-`r` disk by disks of radius
   `r / 2` yields the sharp repaired bound `8λ`, proved in
   `Papers.arxiv_2407_19304.isLanky_eight_mul_of_isLowDensity`, which preserves all asymptotic
   bounds throughout Sections 3–5.

2. **Subpath-optimality lemma and snapped-grid path reporting (`main.tex:720-743`, `arXiv:2407.19304`)**:
   - The unnumbered lemma (`main.tex:720-725`) states that if `π = argmin_{π*} d_F(π*, pq)` has
     the shape `π : u → u' ↝ s` and `u'` is aligned to some point `p' ∈ pq` under the Fréchet
     alignment, then `π' = argmin_{π*} d_F(π*, p'q)` of the shape `π' : u' ↝ s` is a subpath of
     `π`. Because Fréchet distance is a maximum along the alignment, a bottleneck first edge
     `u → u'` allows an optimal walk `π` whose suffix `u' ↝ s` is strictly suboptimal for `p'q`
     without increasing the global Fréchet distance.
     `Papers.arxiv_2407_19304.not_subpath_argmin_frechet` (`ReportingAudit.lean`) constructs an
     explicit 5-vertex connected low-density lanky spanner (`subpathCounterGraph`) with an optimal
     walk `π : 0 → 1 → 3 → 4` (attaining the global optimum `10`) whose suffix `1 → 3 → 4` has
     Fréchet distance `5` to `p'q`, whereas the unique optimal `1 ↝ 4` walk `π' : 1 → 2 → 4`
     achieves Fréchet distance `0` and is not a subpath of `π` (here `π` is optimal, though not
     unique). The sound exact splicing converse — replacing a subpath by an optimal subpath does
     not increase the global Fréchet distance — is proved in
     `Papers.arxiv_2407_19304.frechetDist_splice_optimal`.
   - The recursive path-reporting procedure (`main.tex:726-743`) snaps intermediate points onto
     exponential grid points at each recursion level.
     `Papers.arxiv_2407_19304.reporting_snapped_grid_drift` (`ReportingAudit.lean`) proves that
     for every snapping tolerance `η > 0` and every target factor `M`, there exist finite graphs
     where recursive snapped reporting incurs Fréchet distance exceeding `M` times the optimum.
   - Accordingly, `theorem_segment_queries` (`thm:segm`) and `theorem_main` (`thm:main`) formalize
     the complete distance-query guarantees and omit the dependent `O(ℓ / ε)` path-reporting
     subclaims.

3. **Uniform scale factor `max 1 (chi eps)` on `0 < ε < 1` (`thm:main`, `main.tex:228-232`)**:
   Because `χ(ε) = (1 / ε²) log(1 / ε) → 0` as `ε → 1⁻`, the space and preprocessing bounds in
   `Papers.arxiv_2407_19304.theorem_main` use `max 1 (chi eps)`, which equals `χ(ε)` for all
   `0 < ε ≤ 1 / 2` (`one_le_chi`) while remaining valid uniformly for every `0 < ε < 1`.

4. **Continuous metric-graph carrier for general map matching (`sec:mmq`, `main.tex:886-930`)**:
   Section 5 allows map-matching paths to start and end at arbitrary points along edges of the
   planar embedding `F ⊂ ℝ²`. The formalization models `F` canonically via `CslibFrontier`'s
   `SimpleGraph.MetricGraph (P.toWeightedGraph hconn)` equipped with its continuous planar
   embedding `GeometricGraph.embed`, defining `minMetricGraphFrechet` as the infimum of continuous
   Fréchet distance over all continuous curves `γ : [0, 1] → MetricGraph`.

## Upstream Library Dependencies

- **`CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.{Basic,Maps}`**:
  `SimpleGraph.WeightedGraph`, `SimpleGraph.MetricGraph`, `SimpleGraph.walkLength`,
  `SimpleGraph.vertexDist`, `SimpleGraph.MetricGraph.lift`, `dist_vertex`, `dist_edgePoint_self_le`,
  and continuity/Lipschitz properties.
- **`CslibFrontier.Algorithms.Lean.KCenter.Gonzalez`**:
  `Cslib.Algorithms.Lean.KCenter.gonzalez` and its radius/monotonicity specifications.
- **`CslibFrontier.Algorithms.Lean.Query.BinarySearch`**:
  `Cslib.Algorithms.Lean.Query.lowerBound`.
- **`Mathlib`**: Euclidean spaces `EuclideanSpace ℝ (Fin d)`, `unitInterval`, `SimpleGraph`,
  `AffineMap.lineMap`, compactness/continuity, `Finset`, and arithmetic/logarithmic inequalities.

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2407_19304`) | Module | Status |
| :--- | :--- | :--- | :--- |
| `def:density` (`L125-130`) | `GeometricGraph.IsLowDensity` | `Defs.lean` | Formalized |
| `prob:mmq` (`L187-196`) | `minMetricGraphFrechet`, `MapMatchingDS` | `MetricGraphFrechet.lean`, `MainTheoremAux.lean` | Formalized (distance queries) |
| `thm:main` (`L226-239, L1044-1092`) | `theorem_main` | `MainTheorem.lean` | Formalized (distance queries; reporting omitted — see above) |
| `def:lanky` (`L286-290`) | `GeometricGraph.IsLanky` | `Defs.lean` | Formalized |
| Low-density `⇒` lanky remark (`L294`) | `not_isLanky_of_isLowDensity`, `isLanky_eight_mul_of_isLowDensity` | `GraphProps.lean` | Repaired to `8λ` (with counterexample for `λ`) |
| `def:spanner` (`L296-299`) | `GeometricGraph.IsSpanner` | `Defs.lean` | Formalized |
| `prob:sp` (`L310-314`) | `minWalkFrechet`, `StraightPathDS` | `Defs.lean`, `StraightPath.lean` | Formalized |
| Balanced separator (`L217-219`, `sec:sp`) | `exists_balanced_separator_of_isLanky`, `exists_balanced_partition_of_isLanky` | `LankySeparator.lean` | Formalized |
| Unnumbered Lemma (`L468-511`) | `three_approx_of_transit_vertex_segment`, `three_approx_of_transit_vertex` | `StraightPath.lean` | Formalized |
| Unnumbered Lemma (`L527-547`) | `exists_mem_relevantSeps_of_walk` | `StraightPath.lean` | Formalized |
| `thm:sp` (`L551-557`) | `theorem_straight_path_queries` | `StraightPath.lean` | Formalized |
| `prob:segm` (`L564-572`) | `minGraphFrechet`, `SegmentQueryDS` | `Defs.lean`, `SegmentQuery.lean` | Formalized (distance queries) |
| `lem:grid` (`L591-598`) | `lemma_exp_grid` | `ExpGrid.lean` | Formalized |
| `lem:grid_all` (`L627-635`) | `lemma_grid_all` | `ExpGrid.lean` | Formalized |
| Unnumbered Lemma (`L720-725`) | `not_subpath_argmin_frechet`, `frechetDist_splice_optimal` | `ReportingAudit.lean` | Refuted (splicing converse proved) |
| Snapped-grid reporting (`L726-743`) | `reporting_snapped_grid_drift` | `ReportingAudit.lean` | Refuted |
| `lem:clustered` (`L777-813`) | `lemma_clustered` | `GonzalezCluster.lean` | Formalized |
| `lem:cluster_ds` (`L820-826`) | `lemma_cluster_ds` | `ClusterDS.lean` | Formalized |
| `thm:segm` (`L832-870`) | `theorem_segment_queries` | `SegmentQuery.lean` | Formalized (distance queries; reporting omitted — see above) |
| `lem:ld_points` (`L886-930`) | `lemma_ld_points` | `LowDensity3D.lean` | Formalized |
| `def:ld_3d` (`L935-941`) | `IsLowDensity3D`, `objectSize3` | `Defs.lean` | Formalized |
| `def:trough` (`L968-975`) | `trough`, `GeometricGraph.edgeTrough` | `Defs.lean` | Formalized |
| `lem:trough_ld` (`L982-1024`) | `lemma_trough_ld` | `LowDensity3D.lean` | Formalized |
| `lem:ld_ds` (`L1030-1038`) | `lemma_ld_ds` | `LowDensity3D.lean` | Formalized |
| Joint non-vacuity witness | `unitSquareGraph`, `unitSquareGraph_nonvacuity` | `MainTheorem.lean` | Verified |

## Module Structure

- `Papers/arxiv_2407_19304.lean`: root re-export module.
- `Defs.lean`: core definitions for planar geometric graphs, Fréchet distance, metric-graph
  embedding, 2D squares, 3D cubes, and 3D troughs.
- `Frechet.lean`, `FrechetSegment.lean`: continuous Fréchet distance theory, 1D free-space
  intervals, and exact free-space Dijkstra.
- `GraphProps.lean`, `LankySeparator.lean`: degree bounds, `8λ`-lankiness, and balanced separators.
- `ReportingAudit.lean`: explicit finite counterexamples refuting `main.tex:720-743` and sound
  subpath splicing.
- `StraightPath.lean`: separator hierarchy and `3`-approximate straight path queries (`thm:sp`).
- `ExpGrid.lean`: exponential grids (`lem:grid`, `lem:grid_all`).
- `DyadicTree.lean`, `DyadicPointLoc.lean`: compressed `d`-dimensional dyadic trees and centroid
  point/box location.
- `GonzalezCluster.lean`, `ClusterDS.lean`: Gonzalez clustering (`lem:clustered`), approximate
  bracketing (`approxBracket`), and vertex-clustering data structure (`lem:cluster_ds`).
- `SegmentQuery.lean`: `(1 + ε)`-approximate segment distance queries (`thm:segm`).
- `LowDensity3D.lean`: metric-graph edge sampling (`lem:ld_points`), 3D trough low density
  (`lem:trough_ld`), and 3D trough index (`lem:ld_ds`).
- `MetricGraphFrechet.lean`, `MetricGraphDecomp.lean`: continuous metric-graph Fréchet distance,
  geodesic curves, segment decomposition, and curve splitting/gluing.
- `MainTheoremAux.lean`, `MainTheoremZero.lean`, `MainTheoremSearch.lean`, `MainTheorem.lean`:
  layered-DAG decision oracle, exact zero-distance matching, synchronized parallel binary search,
  coarse bottleneck DP, `(1 + ε)`-approximate general map-matching distance queries (`thm:main`),
  and the `unitSquareGraph` joint non-vacuity witness.
