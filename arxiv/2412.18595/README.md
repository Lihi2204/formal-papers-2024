# Formalization of *The basis number of 1-planar graphs* (`arXiv:2412.18595v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source version checked: `arXiv:2412.18595v1` (`ml1p.tex`).

### 1. Corollary 3.4 (`ml1p.tex` L615–618): universal equality $b(G') = \max\{b(G), 2\}$

#### Compiled statement

In Section 3 (`ml1p.tex`, lines 615–618), Corollary 3.4,
immediately following Proposition 3.3 (label `blowup`), states:

> Let $G$ be a graph with an edge $e$, and let $G'$ be obtained by replacing $e$ with a
> $2$-connected planar graph $H$ with two terminals on the outer-face. Then
> $b(G') = \max\{b(G), 2\}$.

#### Issue

While Proposition 3.3 yields the universal upper bound $b(G') \le \max\{b(G), 2\}$, the reverse
inequality $b(G') \ge \max\{b(G), 2\}$ fails in general in two distinct ways:

1. **Bridge case ($b(G') < 2$)**: If $e$ is a bridge of $G$ and $H$ is a cycle, then $G'$ need
   not have basis number $2$. Specifically, taking $G = K_2$ ($b(G) = 0$, $e$ a bridge) and
   $H = K_3$ ($2$-connected and planar with two distinct terminals on the outer face), replacing
   $e$ by $H$ gives $G' \cong K_3$, which satisfies $b(G') = 1 < 2 = \max\{b(G), 2\}$.
   Formalized in `Papers/arxiv-2412.18595/PlanarOperations.lean` as
   `exists_bridge_counterexample_replaceSimpleEdge`.
2. **$2$-connected high-basis-number case ($b(G') < b(G)$)**: Even when $G$ is
   $2$-vertex-connected (so $e$ is not a bridge), replacing an edge $e$ of $G$ by $H = C_4$
   ($2$-connected and planar with opposite terminals on the outer face) can strictly decrease the
   basis number below $b(G)$. Indeed, replacing every edge of a graph $M$ by $C_4$ produces a
   graph whose basis number is at most $1 + \lceil b(M)/2 \rceil$ (since $C_4$ has two
   edge-disjoint paths between its opposite terminals), which is strictly less than $b(M)$
   whenever $b(M) \ge 4$. Starting from the $2$-connected Tutte $8$-cage ($b \ge 4$) and
   performing single-edge $C_4$-replacements one edge at a time produces a $2$-vertex-connected
   graph $G$ with $b(G) \ge 4$ and an edge $e = uv$ such that replacing $e$ by $C_4$ yields
   $b(G') < b(G) = \max\{b(G), 2\}$.
   Formalized in `Papers/arxiv-2412.18595/TutteOptimalExamples.lean` as
   `exists_two_connected_counterexample_replaceSimpleEdge`.

#### Amended statements

Both sharp valid versions of Corollary 3.4 are formalized in
`Papers/arxiv-2412.18595/PlanarOperations.lean`:

- **Universal upper bound**: For every finite graph $G$ with an edge $uv$ and every finite
  $2$-connected planar graph $H$ with distinct outer-face terminals $s \ne t$,
  $b(G') \le \max\{b(G), 2\}$
  (`basisNumber_replaceSimpleEdge_le_max_two_of_isVertexConnected_two`, and the outer-cycle
  variant `basisNumber_replaceSimpleEdge_le_max_two_of_isOuterCycleDrawing`).
- **Sharp equality for non-bridge edges when $b(G) \le 2$**: If additionally $e = uv$ is not a
  bridge of $G$ and $b(G) \le 2$, then $b(G') = \max\{b(G), 2\} = 2$
  (`basisNumber_replaceSimpleEdge_eq_max_two_of_isVertexConnected_two`, and
  `basisNumber_replaceSimpleEdge_eq_max_two_of_isOuterCycleDrawing`).

## Source & Attribution

- **Title**: *The basis number of 1-planar graphs*
- **Author(s)**: Saman Bazargani, Therese Biedl, Prosenjit Bose, Anil Maheshwari, Babak Miraftab
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2412.18595 (`arXiv:2412.18595`, version `arXiv:2412.18595v1`, 2024-12-24); arXiv math.CO (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of the compiled results and proofs in
`ml1p.tex` (`arXiv:2412.18595v1`), placed strictly inside
`namespace Papers.arxiv_2412_18595` and proved entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with no external axioms or `sorry`s.

- **Exact version formalized**: `arXiv:2412.18595v1` (`ml1p.tex`).
- **Formalization notes**: The universal equality $b(G') = \max\{b(G), 2\}$ stated in Corollary 3.4
  (`ml1p.tex` L615–618) does not hold in general (for bridges or for $2$-connected graphs with
  $b(G) \ge 4$). Both the universal upper bound $b(G') \le \max\{b(G), 2\}$, the sharp equality
  for non-bridge edges when $b(G) \le 2$, and explicit counterexamples to universal equality are
  proved and documented in `## Formalization Notes`.

## Module Map

| Module | Paper Section(s) | Main Formalized Results |
|:--- |:--- |:--- |
| `MultigraphCycleBasis.lean` | §2.1 | Multigraph cycle space, fundamental cycle bases (Lemma 2.1), edge charge, and multigraph basis number. |
| `CycleBasis.lean` | §2.1 | Simple-graph `edgeCharge`, `IsCycleBasis`, `IsKBasis`, `basisNumber` (Definition 2.2), fundamental bases (Lemma 2.1). |
| `OnePlanarDrawing.lean` | §2.2 | Good drawings, `IsOnePlaneDrawing`, `IsOnePlanar`, `skeleton`, and crossing-point uniqueness. |
| `OnePlanarDefs.lean` | §2.2, §4.1 | `IsICPlanar`, `IsNICPlanar`, crossing predicates, `skeleton`, `IsOnePlaneDrawing.isPlanarDrawing_skeleton`, and `IsOnePlaneDrawing.exists_planar_decomposition`. |
| `PlanarizationCells.lean` | §2.2, §4.1 | Planarization of $1$-plane drawings, Jordan-curve cell topology, Euler $4n - 8$ bound, and `IsOptimalOnePlanar`. |
| `BlockDecomposition.lean` | §2.1 | Connected-component and $2$-connected block decomposition of `basisNumber` (Fact 1). |
| `MacLanePlanarity.lean` | §1, §2.2 | Mac Lane's planarity criterion `isTopologicallyPlanar_iff_basisNumber_le_two` (Lemma 1.1) and facial cycle $2$-bases (Fact 2). |
| `Operations.lean` | §3 | Edge contraction, edge addition (Lemma 3.1), and connected-intersection union bound (Lemma 3.8). |
| `EdgeReplacement.lean` | §3 | $\ell$-augmented basis number and edge replacement bound (Proposition 3.3). |
| `Subdivision.lean` | §3 | Parallel-edge duplication bound (Corollary 3.5) and invariance of `basisNumber` under `SimpleGraph.subdivideEdge` (Lemma 3.6). |
| `PlanarOperations.lean` | §3 | Skewness bound via `SimpleGraph.planarSkewness` (Corollary 3.2), planar $2$-connected edge replacement upper bound, sharp equality for non-bridge edges with $b(G)\le 2$, and bridge counterexample (Corollary 3.4). |
| `VoltageGirth.lean` | §4 | High-girth cubic voltage-graph lifts for Theorem 4.1. |
| `Unboundedness.lean` | §4 | Unbounded basis number for max-degree-$3$ IC-planar graphs (Theorem 4.1). |
| `PoppyDefs.lean` | §4.1 | Crossing poppies (`CrossingPoppy`, `IsPoppyOnePlaneDrawing`, `IsFullCrossingOnePlaneDrawing`, Definition 4.2). |
| `OptimalFullCrossing.lean` | §4.1 | Optimal $1$-planar graphs are full-crossing and $2$-connected; `IsLocallyMaximalOnePlaneDrawing` / `IsLocallyMaximalOnePlanar`; connected skeleton for poppy drawings (Lemma 4.3). |
| `FaceAvoidancePath.lean` | §4.1 | Auxiliary face-avoiding curve redrawings for locally maximal $1$-plane drawings. |
| `LocallyMaximalRedraw.lean` | §4.1 | Existence of a locally maximal redrawing with connected skeleton (Lemma 4.3). |
| `SkeletonBounds.lean` | §4.2 | Basis number $\le 4$ for connected-skeleton, poppy, and locally maximal $1$-plane drawings (Proposition 4.4, Theorem 4.5); auxiliary graph $Q$ and $3$-spanning-tree bound $\le 8$ (Definition 4.6, Proposition 4.7). |
| `CrossingBases.lean` | §4.3 | Merging crossing cycle bases with skeleton $2$-bases (Lemmas 4.8 and 4.13), $K_4$ and poppy $(1,1,2,2)$ skirt-weight cycle bases (Lemmas 4.9 and 4.14). |
| `CrossingOrientation.lean` | §4.3 | Spherical winding orientation of poppy skirts, coherent/clockwise/counterclockwise skirts, and opposite winding across shared edges. |
| `PoppyThreeBasis.lean` | §4.3 | Balanced orientation (`IsBalancedSkirtOrientation`, Definition 4.15), Eulerian balanced orientation for full-crossing drawings (Lemma 4.10), $2$-connected base case and block induction for Theorem 4.16, Theorem 4.11, Corollary 4.12, and near-independent skirt walks (Definition 4.17, Theorem 4.18). |
| `DesarguesPetersen.lean` | §2.1, §4.4 | $b(K_{3,4}) = 3$ and $1$-planarity of $K_{3,4}$ (Example 2.3), $b(\text{Petersen}) = 3$, and $b(\text{Desargues}) = 3$ with $1$-planar drawing (Proposition 4.20). |
| `OptimalWitnesses.lean` | §4.1, §4.3 | Concrete non-vacuity witnesses: $K_6$ (full-crossing and locally maximal $1$-planar, $b(K_6) = 3$) and $K_8 - M$ (optimal $1$-planar). |
| `TutteOptimalExamples.lean` | §3, §4.4 | $34$-vertex max-degree-$3$ $1$-planar subdivision of the Tutte $8$-cage with $b \ge 4$ (Proposition 4.21), and a $2$-connected counterexample to universal equality in Corollary 3.4. |

## Key Formalized Statements

- **Lemma 1.1 (label `maclane`)**: `isTopologicallyPlanar_iff_basisNumber_le_two`
- **Example 2.3 (label `babyheawood`)**: `basisNumber_completeBipartiteGraph_fin3_fin4`, `isOnePlanar_completeBipartiteGraph_fin3_fin4`
- **Fact 1 & Fact 2 (label `facial_cycles`)**: `basisNumber_eq_sup_connectedComponent`, `basisNumber_eq_sup_isBlock_finset`, `facial_cycles_of_isVertexConnected_two`, `isKBasis_two_facialBasis`
- **Lemma 3.1, Corollary 3.2, Proposition 3.3, Corollaries 3.4–3.5, Lemmas 3.6 & 3.8**:
  `basisNumber_contractSimpleEdge_le`, `basisNumber_sup_edge_le`, `basisNumber_le_two_add_planarSkewness`,
  `basisNumber_replaceSimpleEdge_le`, `basisNumber_replaceSimpleEdge_le_max_two_of_isVertexConnected_two`,
  `basisNumber_replaceSimpleEdge_eq_max_two_of_isVertexConnected_two`,
  `multigraphBasisNumber_multigraphAddEdge_le_max_two`, `basisNumber_subdivideEdge`,
  `basisNumber_le_add_of_sup_eq_of_inf_connected`
- **Theorem 4.1 (label `notbounded`)**: `exists_icPlanar_maxDegree_three_basisNumber_ge`
- **Lemma 4.3, Proposition 4.4, Theorem 4.5, Proposition 4.7**:
  `IsPoppyOnePlaneDrawing.connected_skeleton`, `IsLocallyMaximalOnePlaneDrawing.exists_connected_skeleton`,
  `IsOnePlaneDrawing.basisNumber_le_four_of_connected_skeleton`, `IsPoppyOnePlaneDrawing.basisNumber_le_four`,
  `IsLocallyMaximalOnePlaneDrawing.basisNumber_le_four`,
  `IsOnePlaneDrawing.basisNumber_le_eight_of_three_disjoint_spanning_trees`
- **Lemma 4.10, Theorem 4.11, Corollary 4.12, Theorem 4.16, Theorem 4.18**:
  `exists_balancedSkirtOrientation_fullCrossing`, `IsFullCrossingOnePlanar.basisNumber_le_three`,
  `IsOptimalOnePlanar.basisNumber_le_three`,
  `IsPoppyOnePlaneDrawing.basisNumber_le_three_of_balancedSkirtOrientation`,
  `IsPoppyOnePlaneDrawing.basisNumber_le_three_of_nearIndependentSkirtWalks`
- **Proposition 4.20 & Proposition 4.21**:
  `basisNumber_desargues`, `isOnePlanar_desargues`, `exists_subdividedTutte_onePlanar_basisNumber_ge_four`
