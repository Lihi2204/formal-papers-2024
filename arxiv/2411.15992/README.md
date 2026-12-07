# The Heawood Approach to Tait Colorings and Defining Vertex Sets (`arXiv:2411.15992v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of E. Yu. Lerner, *"The Heawood approach to Tait colorings and defining vertex sets"* (`arXiv:2411.15992v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms or conditional hypotheses.

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *The Heawood approach to Tait colorings and defining vertex sets*
- **Author(s)**: E. Yu. Lerner
- **Copyright**: Copyright © 2024 E. Yu. Lerner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.15992 (`arXiv:2411.15992v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, corollaries, and the worked triangular-prism example ($CL_3$) in `main.tex` (`arXiv:2411.15992v1`) are formalized in `namespace Papers.arxiv_2411_15992` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Graphs and connectivity**: `SimpleGraph V`, `SimpleGraph.IsRegularOfDegree 3`, `SimpleGraph.IsBipartite`, `SimpleGraph.Coloring`, `SimpleGraph.lineGraph`, Cartesian product `SimpleGraph.cycleGraph n □ SimpleGraph.pathGraph 2`, and `SimpleGraph.IsVertexConnected 2`.
- **Edge colorings**: `SimpleGraph.EdgeLabeling (ZMod 3)` and `SimpleGraph.IsProperEdgeColoring`.
- **Planarity and combinatorial planar maps**: topological planarity `SimpleGraph.IsTopologicallyPlanar` and genus-$0$ combinatorial rotation schemes `SimpleGraph.RotationScheme` / `SimpleGraph.IsPlanarMap` (bridged via `isTopologicallyPlanar_iff_exists_isPlanarMap`).
- **Linear algebra over $\mathbb{F}_3$**: `ZMod 3`, `LinearMap.ker`, `LinearMap.range`, `Module.Dual`, and `Module.finrank`.

## Module Structure

- `Papers/arxiv_2411_15992.lean` — Top-level umbrella exporting the entire formalization.
- `Papers/arxiv_2411_15992/Defs.lean` — Planarity equivalence between `IsTopologicallyPlanar` and `IsPlanarMap`, cubic Euler face/edge counts ($3n$ edges, $n + 2$ faces, $n + 1$ internal faces on $2n$ vertices), Tait colorings and cyclic-shift classes $K(G)$, spin vectors, proper faces, Heawood vectors, the main SLE over `ZMod 3`, equation-combination supports, dependent/free variable sets, and defining / minimal defining vertex sets.
- `Papers/arxiv_2411_15992/Holonomy.lean` — Closed-walk `ZMod 3` spin holonomy on `2`-vertex-connected cubic planar maps and explicit reconstruction `heawoodToTait` of a Tait coloring from any Heawood spin vector.
- `Papers/arxiv_2411_15992/Heawood.lean` — Medial graph (`medialGraph = G.lineGraph` on cubic graphs), double (radial) bipartite graph (`doubleGraph` on `V ⊕ Face R`), everywhere nonzero `ZMod 3`-flows (`DoubleGraphFlow`), Heawood's bijection `heawoodTaitEquiv : TaitColoringClass G ≃ HeawoodVector R` (Theorem 1), and the canonical bipartite Heawood spin vector `bipartiteSpin`.
- `Papers/arxiv_2411_15992/ZebraDefs.lean` — Simple cycles and Jordan internal face/vertex domains, geometric zebras and zebra bodies (`ZebraStruct`, `IsZebra`), realization of every zebra as a main-SLE support (`isMainSLESupport_of_isZebra`), and bipartiteness of maps admitting an empty zebra (`isBipartite_of_isZebra_empty`, Lemma 2).
- `Papers/arxiv_2411_15992/ZebraDecomp.lean` — Planar cubic subgraph and dual-connected active-face component machinery constructing a `ZebraStruct` from an acyclic dual-connected active component (`exists_zebraStruct_of_acyclic_dualConnected`).
- `Papers/arxiv_2411_15992/Zebra.lean` — Peeling maximal sign-change cycles and proving the full decomposition of main-SLE supports into zebras with pairwise disjoint bodies (`isMainSLESupport_iff_exists_disjoint_zebras`, Lemma 1).
- `Papers/arxiv_2411_15992/CircularLadderGraph.lean` — Circular ladder graphs $CL_n = C_n \square P_2$ (`circularLadder n`), $3$-regularity, $2$-vertex-connectivity, parity criterion for bipartiteness, genus-$0$ rotation scheme `circularLadderRot`, facial classification into $n$ quadrilaterals and $2$ $n$-gons, and enumeration of everywhere-nonzero $\mathbb{F}_3$-sequences with prescribed sum.
- `Papers/arxiv_2411_15992/CircularLadder.lean` — Exact Tait coloring formula for $CL_n$ (`taitColoringCount_circularLadder`, Theorem 4) and complete analysis of Heawood vectors, main-SLE free sets, minimal defining sets, and $2$- and $3$-element zebras on $CL_3$ (Figure 1).
- `Papers/arxiv_2411_15992/DefiningSets.lean` — Sufficiency of bipartiteness for the empty zebra (`isZebra_empty_iff_isBipartite`), rank dichotomy of the main SLE ($n + 1$ for non-bipartite and $n$ for bipartite maps, Theorem 2), zebra characterization of dependent variables and free/minimal defining sets (Theorem 3), upper bounds $\chi'_3(G) \le 3 \cdot 2^{n-1}$ (Corollary 1) and $\chi'_3(G) \le 3 \cdot 2^{m(G)}$ (Section 3), sharpness $m(CL_3) = 1$, and equal spins on proper triangular faces.

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Section 1, cyclic-shift classes $K(G)$ & $\chi'_3(G) = 3 \lvert K(G) \rvert$ | `TaitColoring`, `taitColoringCount`, `TaitColoringClass`, `three_element_taitColoringClass`, `taitColoringCount_eq_three_mul_card_classes` | `Defs.lean` |
| Section 1, eq. `(1)`, proper faces, Heawood vectors & main SLE | `IsSpinVector`, `faceSpinSum`, `IsProperForFace`, `IsHeawoodVector`, `HeawoodVector`, `forall_isProperForFace_iff_internal`, `mainSLEMap`, `IsDefiningSet`, `IsMinimalDefiningSet` | `Defs.lean` |
| Theorem 1 & Section 2.1 proof | `medialGraph`, `medialGraph_eq_lineGraph_of_cubic`, `doubleGraph`, `DoubleGraphFlow`, `doubleGraphFlowEquivHeawood`, `heawoodTaitEquiv`, `card_taitColoringClass_eq`, `taitColoringCount_eq_three_mul_card_heawood`, `isHeawoodVector_bipartiteSpin` | `Holonomy.lean`, `Heawood.lean` |
| Lemma 1 & Section 2.2 proof | `ZebraStruct`, `IsZebra`, `exists_disjoint_zebras_of_isMainSLESupport`, `isMainSLESupport_of_disjoint_zebras`, `isMainSLESupport_iff_exists_disjoint_zebras` | `ZebraDefs.lean`, `ZebraDecomp.lean`, `Zebra.lean` |
| Lemma 2 & Section 2.3 converse note | `isBipartite_of_isZebra_empty`, `isZebra_empty_of_isBipartite`, `isZebra_empty_iff_isBipartite` | `ZebraDefs.lean`, `DefiningSets.lean` |
| Theorem 2 & bipartite rank-$n$ remark | `linearIndependent_mainSLEEquations_of_not_isBipartite`, `finrank_range_mainSLEMap_of_not_isBipartite`, `finrank_range_mainSLEMap_of_isBipartite`, `finrank_range_mainSLEMap`, `isMainSLEDependentVars_iff_exists_isZebra_subset`, `isMainSLEDependentVars_of_ncard_eq`, `exists_isZebra_subset_of_ncard_eq` | `DefiningSets.lean` |
| Theorem 3 | `exists_isMainSLEFreeSet_of_not_isBipartite`, `isMainSLEFreeSet_iff_ncard_and_no_zebra`, `mainSLEExtend`, `existsUnique_ker_mainSLEMap_eq_on`, `isHeawoodVector_mainSLEExtend_iff`, `not_isMinimalDefiningSet_of_isZebra_subset`, `not_isMinimalDefiningSet_of_ncard_eq` | `DefiningSets.lean` |
| Corollary 1 | `card_heawoodVector_le_of_not_isBipartite`, `taitColoringCount_le_of_isPlanarMap_of_not_isBipartite`, `taitColoringCount_le_three_mul_two_pow` | `DefiningSets.lean` |
| Theorem 4 & Section 2.4 proof | `circularLadder`, `taitColoringCount_circularLadder_of_even`, `taitColoringCount_circularLadder_of_odd`, `taitColoringCount_circularLadder` | `CircularLadderGraph.lean`, `CircularLadder.lean` |
| Section 1 worked example $CL_3$ | `cl3Rot`, `isHeawoodVector_cl3Rot_iff`, `taitColoringCount_circularLadder_three`, `isZebra_cl3_two_iff`, `isZebra_cl3_three_iff`, `exists_isZebra_subset_cl3_of_ncard_eq_three`, `isMainSLEFreeSet_cl3_iff`, `isMinimalDefiningSet_cl3_singleton` | `CircularLadder.lean` |
| Section 3 minimal-defining-set bound & triangular faces | `minDefiningSetCard`, `taitColoringCount_le_three_mul_two_pow_minDefiningSetCard`, `minDefiningSetCard_cl3Rot`, `taitColoringCount_circularLadder_three_eq_three_mul_two_pow_minDefining`, `eq_of_isProperForFace_card_three` | `DefiningSets.lean` |
