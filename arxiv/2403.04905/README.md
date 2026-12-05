# A Clique-Based Separator for Intersection Graphs of Geodesic Disks in $\mathbb{R}^2$

Formalization in Lean 4 (`v4.36.0`) of Boris Aronov, Mark de Berg, and Leonidas Theocharous,
*A Clique-Based Separator for Intersection Graphs of Geodesic Disks in $\mathbb{R}^2$*
(`arXiv:2403.04905`, SoCG 2024).

All definitions, intermediate lemmas, and main results of the paper are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and
zero megatheorem axioms.

## Source & Attribution

- **Title**: *A Clique-Based Separator for Intersection Graphs of Geodesic Disks in $\mathbb{R}^2$*
- **Author(s)**: Boris Aronov, Mark de Berg, Leonidas Theocharous
- **Copyright**: \Copyright{Boris Aronov, Mark de Berg, and Leonidas Theocharous}
- **Source**: https://arxiv.org/abs/2403.04905 (`arXiv:2403.04905`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Result Map (`main.tex`)

| Paper Item | Source Location | Lean Declaration (`namespace Papers.arxiv_2403_04905`) |
| :--- | :--- | :--- |
| Crossing Lemma (Lemma 2.1) | `main.tex:568-571` | `EdgeBound.crossing_lemma` (`EdgeBound.lean`) |
| Lemma 2.2 | `main.tex:579-583` | `EdgeBound.lemma_2_2_subquadratic` (`EdgeBound.lean`) |
| Observation 1 (in Lemma 2.2) | `main.tex:621-624` | `EdgeBound.observation_1_halfEdge_disk` (`EdgeBound.lean`) |
| Claim 1 (in Lemma 2.2) | `main.tex:629-661` | Proved inline inside `EdgeBound.diskIntersectionGraph_edge_bound_of_ply_and_maxDeg` (`EdgeBound.lean`) |
| Lee's $O(\sqrt{m})$ separator for $\mathcal{G}^\times(\mathcal{D})$ | `main.tex:688-698` | `exists_balanced_separator_planar_regionIntersectionGraph` (`RegionSeparator.lean`), `exists_balanced_separator_diskIntersectionGraph` (`PlanarRegionRep.lean`) |
| Proposition 2.3 ($O(n^{4/5})$ clique separator) | `main.tex:700-704` | `proposition_2_3_separator` (`Separator.lean`) |
| Lemma 2.4 | `main.tex:736-738` | `EdgeBound.lemma_2_4_subquadratic_better` (`EdgeBound.lean`) |
| Basic bootstrapping ($O(n^{10/13})$ cliques) | `main.tex:760-767` | `separator_single_bootstrap` (`Separator.lean`) |
| Theorem 2.5 (`\label{thm:separator}`, $O(n^{3/4+\varepsilon})$) | `main.tex:779-783` | `theorem_2_5_separator`, `theorem_2_5_separator_explicit` (`Separator.lean`) |
| Corollary 2.6 ($2^{O(n^{3/4+\varepsilon})}$ $q$-Coloring) | `main.tex:874-880` | `corollary_2_6_q_coloring`, `solveListColoring_sound`, `solveListColoring_complete`, `listColoringSteps_le` (`Separator.lean`) |
| Lemma 2.7 (`\label{lem:perturb}`, proper path set) | `main.tex:932-939` | `ProperPathSet.lemma_2_7_perturb` (`ProperPathSet.lean`) |
| Theorem 3.1 (almost-exact distance oracle) | `main.tex:1075-1082` | `theorem_3_1_distance_oracle`, `oracleQuery_approx`, `oracleStorage_le`, `oracleQuerySteps_le` (`DistanceOracle.lean`) |
| Euclidean plane witness & joint witnesses | `main.tex:916-925` | `euclideanShortestPathMetric_isWellBehaved`, `witness_lemma_2_7`, `witness_proposition_2_3`, `witness_theorem_2_5`, `witness_corollary_2_6`, `witness_theorem_3_1` (`Witnesses.lean`) |

## Module Structure

- `Papers/arxiv_2403_04905.lean`: Root public export re-exporting all submodules.
- `Papers/arxiv_2403_04905/Defs.lean`: Shortest-path metrics, geodesic disks, intersection graphs,
  ply, `2/3`-balanced (clique-based) separators, two-part balanced splits, well-behaved
  shortest-path systems, good topological drawings, proper path sets, and region intersection
  graphs.
- `Papers/arxiv_2403_04905/HananiTutteK33.lean`, `RegionCoverMetric.lean`, `RegionKPR.lean`,
  `RegionL1Embed.lean`, `RegionFlowDuality.lean`, `RegionSeparator.lean`: Self-contained proof of
  Lee's $O(\sqrt{m})$ balanced vertex separator theorem for planar region intersection graphs via
  $K_{3,3}$-non-planarity, KPR padded decompositions, Fréchet $L_1$ embeddings, and LP flow-cut
  duality.
- `Papers/arxiv_2403_04905/UniqueShortestPaths.lean`, `PlanarRegionRep.lean`: Exponential
  edge-weight tie-breaking for unique shortest paths in $G^+$, planar subdivision into a region
  intersection representation of $\mathcal{G}^\times(\mathcal{D})$, and Lee's $O(\sqrt{m})$
  separator for geodesic disk intersection graphs.
- `Papers/arxiv_2403_04905/PolylineTubes.lean`, `OffsetLanes.lean`, `CircleChords.lean`,
  `GeneralPositionTubes.lean`, `ChordUncrossing.lean`, `ProperPathSet.lean`: Thickening of $G^+$
  into radial skeletons, offset lanes, general-position vertex-circle chords, extremal lane
  uncrossing, and **Lemma 2.7** (`ProperPathSet.lemma_2_7_perturb`).
- `Papers/arxiv_2403_04905/EdgeBound.lean`: Discrete probabilistic proof of the Crossing Lemma
  (`crossing_lemma`, $c = 1/64$), **Observation 1**, **Lemma 2.2**, and **Lemma 2.4**.
- `Papers/arxiv_2403_04905/Separator.lean`: Greedy ply reduction, degree pruning, **Proposition 2.3**,
  single bootstrapping ($O(n^{10/13})$), **Theorem 2.5**, recursive `CliqueSeparatorTree`, and
  **Corollary 2.6** (`solveListColoring`, `solveQColoring`, `corollary_2_6_q_coloring`).
- `Papers/arxiv_2403_04905/DistanceOracle.lean`: Explicit `DistanceOracle` data structure built
  over `CliqueSeparatorTree`, additive-one accuracy (`oracleQuery_approx`), $O(n^{7/4+\varepsilon})$
  storage, $O(n^{3/4+\varepsilon})$ query steps, and **Theorem 3.1**.
- `Papers/arxiv_2403_04905/Witnesses.lean`: Proof that the Euclidean plane metric on $\mathbb{R}^2$
  is well-behaved (`euclideanShortestPathMetric_isWellBehaved`) and unconditional non-degenerate
  joint-hypothesis witnesses on a concrete 4-disk configuration ($K_3 \sqcup K_1$).

## Upstream Dependencies Reused

- `PaperLib.Topology.JordanCurve.PlanarGraph.Basic` (`SimpleGraph.IsPlanarDrawing`,
  `SimpleGraph.isPlanarDrawing_iff`, `SimpleGraph.IsPlanarDrawing.isTopologicallyPlanar`)
- `PaperLib.Combinatorics.StructuralDecomposition.EulerFormula`
  (`SimpleGraph.IsTopologicallyPlanar.euler_edge_bounds`)
- Standard `Mathlib` graph, metric, topology, and analysis libraries (`SimpleGraph.Coloring`,
  `SimpleGraph.edist`, `EuclideanSpace`, `Path`, `Real.rpow`).

## Modeling & Verification Highlights

- **Uniform asymptotic constants**: In `proposition_2_3_separator`, `separator_single_bootstrap`,
  `theorem_2_5_separator`, `corollary_2_6_q_coloring`, and `theorem_3_1_distance_oracle`, the
  existential constants (`C`, `K`, `C₁`, `C₂`) are quantified outside the metric, index type, and
  disk family, establishing explicitly that each hidden big-$O$ constant depends only on
  $\varepsilon$ (and $q$ in Corollary 2.6).
- **Explicit algorithms and step bounds**: Corollary 2.6 (`solveListColoring`, `solveQColoring`,
  `listColoringSteps_le`) and Theorem 3.1 (`DistanceOracle`, `buildDistanceOracle`, `oracleQuery`,
  `oracleStorage_le`, `oracleQuerySteps_le`) formalize concrete recursive divide-and-conquer
  algorithms and data structures over `CliqueSeparatorTree`, proving soundness, completeness,
  additive-one approximation, storage, and step-count bounds directly.
- **Non-degenerate intended-domain verification**: `Witnesses.lean` constructs a planar
  straight-line arrangement subdivision proving `IsWellBehavedMetric euclideanShortestPathMetric`
  on $\mathbb{R}^2$ and instantiates every headline theorem on a concrete 4-disk configuration
  whose intersection graph is $K_3 \sqcup K_1$, demonstrating non-vacuity across both positive and
  negative queries (3-colorable vs. non-2-colorable; adjacent distance $\le 1$ vs. unreachable
  distance $\top$).
