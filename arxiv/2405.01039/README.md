# A first efficient algorithm for enumerating all the extreme points of a bisubmodular polyhedron

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Yasuko Matsui, Takeshi Naitoh, and Ping Zhan, *"A first efficient algorithm for enumerating all the extreme points of a bisubmodular polyhedron"* (`arXiv:2405.01039`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live inside `namespace Papers.arxiv_2405_01039` and are re-exported by the top-level module `Papers.arxiv_2405_01039` ([Papers/arxiv_2405_01039.lean](Papers/arxiv_2405_01039/)).

## Source & Attribution

- **Title**: *A first efficient algorithm for enumerating all the extreme points of a bisubmodular polyhedron*
- **Author(s)**: Yasuko Matsui, Takeshi Naitoh, Ping Zhan
- **Copyright**: Copyright © 2024 Yasuko Matsui, Takeshi Naitoh, Ping Zhan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.01039 (`arXiv:2405.01039v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

- **`Mathlib`**: Convexity, extreme points (`extremePoints`), Krein–Milman, compactness, finite combinatorics (`Finset`, `Fintype`, `Equiv.Perm`).
- **`TauCeti`**: `TauCeti.Analysis.Convex.Polyhedron.Extreme` (`TauCeti.polyhedron`, `TauCeti.convex_polyhedron`, `TauCeti.mem_extremePoints_polyhedron_iff_rank`) for the polyhedral extreme-point characterization underlying Theorem `th:ext`.
- **`CslibFrontier`**: `CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas` (`CslibFrontier.Matrix.farkas_iff`) for cone bipolar duality and uniqueness of the signed-poset Hasse diagram.
- **`Cslib`**: `Cslib.Algorithms.Lean.TimeM` (`TimeM ℕ`) for formal oracle-model time-complexity accounting in Procedure 1 and Algorithm 2.

## Main Results Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2405_01039` | Module |
| :--- | :--- | :--- |
| Signed subsets `3^N`, `⊔`, `⊓`, bisubmodular system `(3^N, f)`, `P_*(f)`, `B_{(S,T)}(f)` (§2.1, eqs. `eq:sqcup`–`eqn:p_bi`, `eq:sq_def_c`) | `SignedSubset`, `SignedSubset.reducedUnion`, `SignedSubset.reducedInter`, `IsBisubmodular`, `IsStrictBisubmodular`, `IsBisubmodularSystem`, `bisubmodularPolyhedron`, `basePolyhedron` | `Defs.lean` |
| Property `(†)`: `ℱ(x)` is closed under `⊔` and `⊓` (§2.2, line 388) | `tightFamily_closed_reducedUnion_reducedInter` | `ExtremePoints.lean` |
| **Theorem `th:ext`** (Extreme point theorem, §2.1, lines 290–307, eqs. `eq:chain_1`–`eq:chain_2`) | `mem_extremePoints_bisubmodularPolyhedron_iff` | `ExtremePoints.lean` |
| Convex hull of orthant base polyhedra (§2.1, eq. `eq:orth`, lines 322–325) | `bisubmodularPolyhedron_eq_convexHull_basePolyhedra` | `BasePolyhedra.lean` |
| **Proposition** (§2.1, lines 327–342, eq. `eq:bisub_strict_ex`): tight `2^n n!` extreme-point bound | `ncard_extremePoints_bisubmodularPolyhedron_le`, `strictBisubmodularEx`, `isStrictBisubmodular_strictBisubmodularEx`, `ncard_extremePoints_strictBisubmodularEx_eq` | `BasePolyhedra.lean` |
| Bidirected graphs, signed posets, ideals, transitive closure, Hasse diagram, `sat^{(±)}`, `dep`, `G(x)`, capacities (§2.2, eqs. `eqn:ideal`, `eq:f_x`, `eq:dep_i`, `eq:dep_-i`, `eq:cap1`–`eq:cap2`) | `BidirectedGraph`, `BidirectedGraph.IsSignedPoset`, `BidirectedGraph.ideals`, `BidirectedGraph.transitiveClosure`, `BidirectedGraph.hasseDiagram`, `satPos`, `satNeg`, `depPos`, `depNeg`, `vertexSignedPoset`, `vertexHasse`, `capacityPosPos`, `capacityPosNeg`, `capacityNegNeg` | `Defs.lean` |
| **Claim I** (Appendix A, lines 1173–1184) & signed Birkhoff duality (`ℐ(G(x)) = ℱ(x)`, §2.2, line 435) | `claimI_ideals_transitiveClosure_acyclic`, `mem_ideals_transitiveClosure_iff`, `isSignedPoset_vertexSignedPoset`, `ideals_vertexSignedPoset_eq_tightFamily`, `ideals_vertexGraphRaw_eq_tightFamily` | `SignedPoset.lean` |
| Cone duality & uniqueness of Hasse diagram (§2.2, line 380) | `mem_arcCone_iff_forall_ideals`, `isHasseDiagramOf_hasseDiagram`, `eq_hasseDiagram_of_isHasseDiagramOf` | `ConeDuality.lean` |
| **Theorem `th:adjac`** (Adjacency of extreme points, §2.2, lines 662–666) | `adjacentVertices_iff`, `adjacentVertices_iff_raw`, `step_along_vertexHasse` | `Adjacency.lean` |
| **Claim II** `(C2-1)`–`(C2-4)` (Appendix A, lines 1196–1237) | `claimII_posPos`, `claimII_negNeg`, `claimII_posNeg_pos`, `claimII_posNeg_neg` | `Capacity.lean`, `CapacitySigned.lean` |
| **Lemma `capacity`** (§3, lines 1003–1027, eqs. `eq:c-2i`, `eq:c-2in`, `eq:c_ij`, "Furthermore" symmetry, plus `-i - j` and `i - j` formulas) | `two_mul_capacity_posSelfloop`, `exists_orthant_two_mul_capacity_posSelfloop`, `two_mul_capacity_negSelfloop`, `exists_orthant_two_mul_capacity_negSelfloop`, `capacity_posPos_eq`, `mem_depPos_neg_of_nonempty`, `capacity_posPos_formula_symm`, `capacity_negNeg_eq`, `capacity_posNeg_eq_of_pos`, `capacity_posNeg_eq_of_neg` | `Capacity.lean`, `CapacitySigned.lean` |
| **Algorithm 1** (Abstract reverse search, §2.3, lines 700–716) | `LocalSearchSystem`, `reverseSearchStep`, `reverseSearchIter`, `reverseSearchIter_eq_reverseSearchTrace`, `nodup_reverseSearchOutputs`, `mem_reverseSearchOutputs_iff`, `totalCost_reverseSearchTrace_le`, `maxDelay_reverseSearchTrace_le` | `AbstractReverseSearch.lean` |
| Optimal vertex `x^*` (§3, eqs. `eq:max_g`, `eq:x^*_1`, `eq:x^*_2`), **Claim 1**, **Claim 2**, **Proposition `th:valif2`** (§3, lines 759–803), local search `g` (`eq:local_f`, `eq:j^*`, `eq:i^*`), ordered reverse arc list `A_R^{\hat x}` (`eq:A_R`) | `optVertex`, `optVertex_mem_extremePoints`, `optVertex_isUniqueMax_linear`, `no_arcPos_hasse_iff_signedPoset`, `no_arcPos_hasse_iff_mem_posBasePolyhedron`, `no_upward_hasse_iff_eq_optVertex`, `localSearchArc`, `localSearchFn`, `reverseArcList`, `localSearchFn_eq_iff` | `ReverseSearch.lean` |
| Spanning tree `T_R` and depth bound `≤ n^2` (§3, lines 1079–1085) | `exists_iter_localSearchFn_eq_optVertex`, `localSearchDepth_le_sq`, `bisubmodularLocalSearchSystem` | `SpanningTree.lean` |
| Oracle-model `dep`, Hasse reduction, `O(1)`-oracle capacity, `O(n^2)` local search probe, and **Procedure 1** (§2.2 line 440, §3 lines 858–860, 1052–1060) | `buildTightChainM`, `computeVertexDataM`, `isHasseArcPosM`, `isHasseArcNegM`, `isHasseArcDiffM`, `computeCapacityM`, `computeLocalSearchArcM`, `procedure1M` | `OracleChain.lean`, `OracleData.lean`, `OracleHasse.lean`, `OracleCapacity.lean`, `OracleProcedure.lean` |
| **Algorithm 2**, **Theorem `th:complexity`** (`O(n^4 |V|)` time, `O(n^2)` space, §3, lines 828–861, 1042–1067) | `algorithm2StepM`, `algorithm2LoopM`, `algorithm2RunM`, `algorithm2RunM_simulates`, `algorithm2WorkingSpace`, `algorithm2_complexity` | `Algorithm.lean` |
| **Proposition `th:delay`** (`O(n^6)` polynomial delay, §3, lines 1073–1090) | `algorithm2_delay` | `Algorithm.lean` |
| **Example 1** (Figure 3 and Table 1, §3, lines 867–990) and non-degenerate witnesses | `example1Fn`, `isBisubmodularSystem_example1Fn`, `extremePoints_example1Fn`, `vertexHasse_ex1XStar`, `vertexHasse_ex1X1`, `vertexHasse_ex1X2`, `vertexHasse_ex1X3`, `example1_reverseSearchTrace`, `example1_algorithm2_outputs`, `example1_nonvacuity_witness` | `Examples.lean` |

## Module Structure

- `Defs.lean`: Core definitions and API for signed subsets, bisubmodular systems, polyhedra, bidirected graphs, signed posets, ideals, saturation, dependence, and capacities.
- `ExtremePoints.lean`: Compactness, convexity, property `(†)`, and Theorem `th:ext`.
- `BasePolyhedra.lean`: Orthant base-polyhedron convex hull (`eq:orth`) and the tight `2^n n!` extreme-point bound (`eq:bisub_strict_ex`).
- `SignedPoset.lean`: Claim I, signed Birkhoff duality, and `ℐ(G(x)) = ℱ(x)`.
- `ConeDuality.lean`: Farkas bipolar duality for `G(x)` and Hasse diagram uniqueness.
- `Adjacency.lean`: Directional capacity attainment, edge-face geometry, and Theorem `th:adjac`.
- `Capacity.lean` and `CapacitySigned.lean`: Claim II and constant-oracle capacity formulas for all arc types (Lemma `capacity` and the signed analogues needed by Algorithm 2).
- `AbstractReverseSearch.lean`: Abstract memoryless iterative reverse search (Algorithm 1), completeness, total-cost accounting, and worst-case delay accounting.
- `ReverseSearch.lean`: Claims 1 and 2, optimal root vertex `x^*`, Proposition `th:valif2`, lexical local search `g`, and reverse arc list `A_R^{\hat x}`.
- `SpanningTree.lean`: Top-coordinate contraction, potential-function proof of the `≤ n^2` depth bound, and the `LocalSearchSystem` instantiation `bisubmodularLocalSearchSystem`.
- `OracleChain.lean`, `OracleData.lean`, `OracleHasse.lean`, `OracleCapacity.lean`, `OracleProcedure.lean`: Oracle-model `TimeM ℕ` implementations of tight chains, the Ando–Fujishige orthant-flip algorithm for `dep`, zero-oracle Hasse reduction, `O(1)`-oracle capacity evaluation, `O(n^2)` local-search arc probing, and Procedure 1.
- `Algorithm.lean`: Memoryless iterative Algorithm 2 in `TimeM ℕ`, exact step-by-step simulation of Algorithm 1, Theorem `th:complexity`, and Proposition `th:delay`.
- `Examples.lean`: Concrete Example 1 (Figure 3 and Table 1) and unconditional non-degenerate joint witnesses.
