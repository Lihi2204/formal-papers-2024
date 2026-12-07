# Fine-Grained Computation in 3-Space: Matrix Multiplication and Graph Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Quentin F. Stout, *"Fine-Grained Computation in 3-Space: Matrix Multiplication and Graph Problems"* (`arXiv:2412.14441v1`). All compiled theorems, corollaries, lower bounds, and supporting mesh simulations in the paper are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in namespace `Papers.arxiv_2412_14441`, exported via `Papers/arxiv_2412_14441.lean`.

## Source & Attribution

- **Title**: *Fine-Grained Computation in 3-Space: Matrix Multiplication and Graph Problems*
- **Author(s)**: Quentin F. Stout
- **Copyright**: Copyright © 2024 Quentin F. Stout (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.14441 (`arXiv:2412.14441v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Coverage Map (`main.tex` → Lean 4)

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2412_14441` | Summary |
| :--- | :--- | :--- |
| Section 2.1, 3-D simulation of 2-D (`main.tex:150-158`) | `simulate2DOn3D`, `run_simulate2DOn3D`, `steps_simulate2DOn3D_le` (`Sim2DTo3D.lean`) | Ghost-cell simulation of a `b^3 × b^3` 2-D mesh on a `b^2 × b^2 × b^2` 3-D mesh in `≤ 129 · T + 128 · b^2` steps |
| Section 3.2, 3-D lower bounds (`main.tex:254-257`) | `gentleman_lower_bound_3D`, `gentleman_lower_bound_3D_rpow`, `generalMatMul_linear_speedup_lower_bound_3D`, `generalMatMul_universal_lower_bound_3D`, `generalMatMul_universal_lower_bound_3D_rpow` (`LowerBounds.lean`) | Gentleman's `Ω(n^(2/3))` communication lower bound for ring matrix multiplication and the `Ω(n^(3/4))` spacetime lower bound for general `(⊕, ⊗)` matrix multiplication |
| Theorem 1 (Section 3.2, `main.tex:259-262`) | `theorem_1_general_matmul_3d`, `theorem_1_optimal_three_fourths` (`GeneralMatMul.lean`) | Algorithm A multiplies `n × n` matrices over any carrier with associative `⊕` and arbitrary `⊗` on a `Θ(n^α)` 3-D mesh (`2 ≤ α ≤ 9/4`) in `Θ(n^(3 - α))` steps; optimal `Θ(n^(3/4))` at `α = 9/4` |
| Theorem 2 (Section 3.2, `main.tex:341-343`) | `theorem_2_ring_matmul_3d` (`RingMatMul.lean`) | Algorithm B multiplies `n × n` matrices over any ring on a `Θ(n^2)` 3-D mesh in `Θ(n^(2/3))` steps using recursive fast bilinear schemes, matching Gentleman's `Ω(n^(2/3))` lower bound |
| Corollary 3 (Section 4, `main.tex:431-434`) | `corollary_3_apsp_3d`, `corollary_3_apsp_three_fourths`, `corollary_3_apbp_3d` (`GraphsAndPaths.lean`) | Repeated squaring via Algorithm A computes all-pairs shortest paths (`MinTropical`, no negative cycles) and all-pairs bottleneck paths (`(max, min)` over any bounded linear order) in `Θ(n^(3 - α) log n)` steps on `Θ(n^α)` 3-D meshes (`Θ(n^(3/4) log n)` at `α = 9/4`) |
| Corollary 4 (Section 4, `main.tex:443-445`) | `corollary_4_transitive_closure_3d` (`GraphsAndPaths.lean`) | Repeated squaring via Algorithm B computes both reflexive-transitive closure (`Relation.ReflTransGen`) and strict transitive closure (`Relation.TransGen`) in `Θ(n^(2/3) log n)` steps on a `Θ(n^2)` 3-D mesh |
| Theorem 5 (Section 5.2, `main.tex:544-547`) | `theorem_5_3d_maze`, `theorem_5_3d_maze_nine_halves` (`Mazes3D.lean`) | Bottom-up portal distance computation (`mazePhase1`) and top-down binary midpoint-halving path marking (`mazePhase2`) mark a globally shortest path in any solvable `n × n × n` 3-D maze on a `Θ(n^c)` 3-D mesh (`4 ≤ c ≤ 9/2`) in `Θ(n^(6 - c) log n)` steps (`Θ(n^(3/2) log n)` at `c = 9/2`) |
| Non-degenerate joint witnesses | `witness_theorem_1_general_matmul_3d`, `witness_theorem_2_ring_matmul_3d`, `witness_corollary_3_apsp_3d`, `witness_corollary_3_apbp_3d`, `witness_corollary_4_transitive_closure_3d`, `witness_theorem_5_3d_maze_nine_halves` (`Witnesses.lean`) | Concrete unconditional `n ≥ 2` instantiations verifying non-vacuity and exact outputs for every headline theorem |

## Upstream Libraries Reused

- **`CslibFrontier`** (`CslibFrontier.Algorithms.ShortestPaths.Walk`, `CslibFrontier.Algorithms.ShortestPaths.Power`, `CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Batch`): reused `Cslib.Algorithms.ShortestPaths.NoNegCycle`, `Cslib.Algorithms.ShortestPaths.IsShortestDistances`, `Cslib.Algorithms.ShortestPaths.withOneDiag`, `Cslib.Algorithms.ShortestPaths.walkWeight`, and `Cslib.Algorithms.ShortestPaths.isShortestDistances_withOneDiag_pow` directly for Corollary 3 (APSP) and Phase 1 of Theorem 5 (shortest distances on the octant-union portal graph), and the Schönhage rank-10 tensor for the sub-`8/3` bilinear scheme in Theorem 2.
- **`Mathlib`**: reused `Matrix`, `MinTropical`, `WithTop`, `Asymptotics.IsTheta`, `Asymptotics.IsBigO`, `Real.rpow`, `Real.log`, `Relation.ReflTransGen`, `Relation.TransGen`, and Hall's marriage theorem (`Finset.all_card_le_biUnion_card_iff_exists_injective` for König edge-coloring / permutation routing in `Routing.lean`).
- All paper-specific mesh models, algorithms, and proofs are kept self-contained in `Papers/arxiv_2412_14441/` without modifying `PaperLib/`.

## Module Overview

- `Papers/arxiv_2412_14441.lean`: root re-export module for all 19 submodules.
- `Papers/arxiv_2412_14441/MeshModel.lean`: synchronous 2-D and 3-D mesh computational models (`Mesh2D`, `Mesh3D`, `AlgebraicMesh3D`, `RingMesh3D`) and composition combinators.
- `Papers/arxiv_2412_14441/FastScheme.lean`: disjoint-batch bilinear matrix multiplication schemes (`BatchBilinearScheme`), extraction from `CslibFrontier`'s Schönhage rank-10 tensor (`schonhageBatchScheme`), and recursive batching yielding an unconditional exact integer-weighted scheme with exponent `< 8/3` (`exists_sub83_ring_scheme`).
- `Papers/arxiv_2412_14441/LowerBounds.lean`: 3-D communication and spacetime lower bounds (`Ω(n^(2/3))` and `Ω(n^(3/4))`).
- `Papers/arxiv_2412_14441/Routing.lean`: deterministic 3-D permutation routing in `14 · L + 2` steps via Hall/König decomposition.
- `Papers/arxiv_2412_14441/RingBlockOps.lean`: 3-D block broadcast and reduction primitives on ring meshes (`RingMesh3D.broadcastBlock3D`, `RingMesh3D.reduceSumBlock3D`) supporting Algorithm B.
- `Papers/arxiv_2412_14441/Sim2DTo3D.lean`: Section 2.1 ghost-cell simulation of 2-D meshes on 3-D meshes.
- `Papers/arxiv_2412_14441/LeafMatMul.lean`: base-case systolic general matrix multiplication on 3-D meshes.
- `Papers/arxiv_2412_14441/RingSubgrids.lean`: nested subgrid partitioning and communication scheduling for Algorithm B.
- `Papers/arxiv_2412_14441/GeneralMatMul.lean`: Algorithm A and **Theorem 1** (`theorem_1_general_matmul_3d`, `theorem_1_optimal_three_fourths`).
- `Papers/arxiv_2412_14441/RingMatMul.lean`: Algorithm B and **Theorem 2** (`theorem_2_ring_matmul_3d`).
- `Papers/arxiv_2412_14441/GraphsAndPaths.lean`: repeated squaring, **Corollary 3** (`corollary_3_apsp_3d`, `corollary_3_apsp_three_fourths`, `corollary_3_apbp_3d`), and **Corollary 4** (`corollary_4_transitive_closure_3d`).
- `Papers/arxiv_2412_14441/MazeGeom.lean`: 3-D maze model (`Maze3D`), dyadic padding (`padMaze`), portal geometry, and lexicographic `(dist, hops)` weights (`MazeWeight`).
- `Papers/arxiv_2412_14441/MazeBottomUp.lean`: bottom-up octant portal-distance recurrence and exact shortest-distance invariant.
- `Papers/arxiv_2412_14441/MazeRefinement.lean`: top-down binary midpoint-halving specification (`topDownMark`) and exact shortest-path soundness (`topDownMark_marksShortestPath`).
- `Papers/arxiv_2412_14441/MazeMeshOps.lean`: 3-D mesh layout, lens lifting, partial-permutation routing, and level-0 base Phase 1 solver.
- `Papers/arxiv_2412_14441/MazeMeshPhase1.lean`: recursive 3-D mesh implementation and exactness proof of Phase 1 (`mazePhase1`, `run_mazePhase1`).
- `Papers/arxiv_2412_14441/MazeMeshPhase2.lean`: recursive 3-D mesh implementation and exactness proof of Phase 2 (`mazePhase2`, `run_mazePhase2`).
- `Papers/arxiv_2412_14441/Mazes3D.lean`: full 3-D maze solver, volume/time asymptotics, and **Theorem 5** (`theorem_5_3d_maze`, `theorem_5_3d_maze_nine_halves`).
- `Papers/arxiv_2412_14441/Witnesses.lean`: unconditional non-degenerate joint-hypothesis witnesses for Theorems 1, 2, Corollaries 3, 4, and Theorem 5.
