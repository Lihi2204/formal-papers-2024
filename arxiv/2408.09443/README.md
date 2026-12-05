# Efficient Online Sensitivity Analysis For The Injective Bottleneck Path Problem

Formalization in Lean 4 of Kirill V. Kaymakov and Dmitry S. Malyshev, *Efficient Online
Sensitivity Analysis For The Injective Bottleneck Path Problem* (`arXiv:2408.09443v1`). All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Efficient Online Sensitivity Analysis For The Injective Bottleneck Path Problem*
- **Author(s)**: Kirill V. Kaymakov, Dmitry S. Malyshev
- **Copyright**: Copyright © 2024 Kirill V. Kaymakov, Dmitry S. Malyshev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.09443v1 (`arXiv:2408.09443v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`), matching `project.license` in `formalization.yaml`. The Lean 4 formalization and documentation are an adapted work derived from the CC BY 4.0 source preprint and released under Apache-2.0 with full source attribution.
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live inside `namespace Papers.arxiv_2408_09443` and are exported through
`Papers/arxiv_2408_09443.lean`:

| Module | Paper Section | Key Declarations |
| :--- | :--- | :--- |
| `CombinatorialTolerances.lean` | §1 (`main.tex:88-140`) | `perturbCost`, `sumObj`, `maxObj`, `minObj`, `upperToleranceMin`/`Max`, `lowerToleranceMin`/`Max`, Statement 1 (`upperToleranceMin_sum`, `lowerToleranceMin_sum`, `upperToleranceMax_sum`, `lowerToleranceMax_sum`, `upperToleranceMin_max`, `lowerToleranceMax_min`), exact repaired bottleneck formulas (`lowerToleranceMin_max_notMem`/`_mem`, `upperToleranceMax_min_notMem`/`_mem`), and 4 concrete 3-element counterexamples |
| `BottleneckPathMST.lean` | §1, §2.1, §2.4 (`main.tex:145-171, 203-218`) | `IsMaxST`, `treePath`, `stPathEdges`, `pathBottleneck`, `bottleneckValue`, Statement 2 (`statement2_mst_isMaxOpt`, `statement2_mst_bottleneck`), `IsUpperReplacement`, `IsLowerReplacement`, swap optimality (`swap_upperReplacement_isMaxST_with`, `swap_lowerReplacement_isMaxST_without`), Tarjan's MSTP sensitivity formulas (`mstUpperTolerance_*`, `mstLowerTolerance_*`), and `mstLowerTolerance_notMem_counterexample` |
| `RootedTreeLCA.lean` | §2.2 (`main.tex:174-184`) | `treeDepth`, `IsAncestor`, `lca`, `mem_edgeSide_iff_lca`, `mem_treePath_edges_iff_lca`, `O(1)` LCA edge-on-path test (`edgeOnPathViaLCA`, `sym2EdgeOnPathViaLCA`), and `O(n log n)` / `O(log n)` binary-lifting path-minimum queries (`jumpPathMinEdge`, `jumpPathMinEdge_spec`, `jumpPreprocessCost`, `jumpQueryCost`) |
| `MSTSensitivityAlgs.lean` | §2.3 (`main.tex:219-307`) | Algorithm 1 (`alg1UpperEdge`, `alg1UpperEdge_spec`, `alg1UpperEdge_eq_some_iff`, `alg1TotalCost`, `alg1TotalCost_le`), top-down merge sort (`mergeSortDesc`, `mergeSortCost_le`), multigraph half-edge splitting (`splitToHalfEdges`, `halfEdges_cover_iff`), and Algorithm 2 (`alg2Client`, `alg2LowerTable`, `alg2_correct_and_tarjan_bound`, `alg2LowerTable_eq_some_iff`, `alg2TotalCost_le`) |
| `OnlineBPPTolerances.lean` | §2.4 (`main.tex:309-405`) | `bppUpperTolerance`, `bppLowerTolerance`, `IsBottleneckEdge`, all 8 case-by-case BPP tolerance theorems for `P* = T(s, t)` (`bppUpperTolerance_of_*`, `bppLowerTolerance_of_*`, `bppUpperTolerance_eq_of_lt_top`), Algorithm 3 (`alg3Query`, `alg3MultiQuery`, `alg3Query_correct`, `alg3Query_end_to_end`, `alg3MultiQuery_correct`), preprocessing/query/all-edges cost models and bounds (`alg3QueryCost`, `alg3TotalPreprocCost`, `alg3AllEdgesCost`, `alg3BottleneckPreprocCost_le_*`, `alg3AllEdgesCost_le`), and asymptotic separation over Ramaswamy–Orlin–Chakravarty (`inverseAckermann_o_log`, `alg3_improves_ROC_sparse`) |
| `BPPWitnesses.lean` | §2.4 witnesses | `arbitrary_maxMin_path_counterexample` (`main.tex:313-314`) and `alg3_nondegenerate_witness` (6-vertex injective-capacity graph inhabiting every branch of Algorithm 3 simultaneously) |

## Modeling Conventions & Complexity Abstraction

- **Statement 2 non-degeneracy (`s ≠ t`)**: In `BottleneckPathMST.lean`, `statement2_mst_isMaxOpt`
  and `statement2_mst_bottleneck` explicitly assume `hst : s ≠ t`. This ensures that every `s`-`t`
  path has a nonempty edge set (matching the paper's convention `F ⊆ 2^E \ {∅}` at `main.tex:89`)
  and avoids the degenerate empty-path value `minObj c ∅ = ⊤`.
- **Algebraic `ℕ`-valued cost models**: The complexity definitions `alg1TotalCost`,
  `jumpPreprocessCost`, `jumpQueryCost`, `alg3QueryCost`, `alg3TotalPreprocCost`, and
  `alg3AllEdgesCost` are algebraic `ℕ`-valued cost models rather than machine-level step counts. In
  particular, the cited external subroutines—Chazelle's `O(m α(m, n))` MST algorithm [Ch00],
  Pettie's `O(m log α(m, n))` MST sensitivity algorithm [P15], and Fischer–Heun's `O(n)` / `O(1)`
  LCA data structure [FH06]—are represented algebraically via `m * Nat.inverseAckermannTwo m n`
  (while `alg2_correct_and_tarjan_bound` proves a concrete Tarjan Union-Find execution bound via
  `UnionFind.tarjan_run_two_param`). For end-to-end functional correctness, `alg3Query_end_to_end`
  instantiates `alg3Query` concretely with `alg1UpperEdge`, `alg2LowerTable`, `jumpPathMinEdge`,
  and `lca`.

## Upstream Reuse

The formalization builds directly on canonical upstream carriers and results from `Mathlib` and
`CslibFrontier`:

- `SimpleGraph`, `SimpleGraph.Walk`, `SimpleGraph.Path`, `SimpleGraph.IsTree`, `EReal`, and
  `Nat.log` / `Nat.clog` from `Mathlib`.
- `SimpleGraph.IsSpanningTree`, `SimpleGraph.edgeWeightSum`, `SimpleGraph.IsMST`,
  `SimpleGraph.exists_isMST`, `SimpleGraph.IsMST.eq_of_injOn`,
  `SimpleGraph.isMST_of_forall_isMOE_of_connected_of_injOn` from
  `CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree`.
- `SimpleGraph.edgeSide`, `SimpleGraph.mem_edgeSide`, `SimpleGraph.mem_edgeSide_swap`,
  `SimpleGraph.mem_edgeSide_of_mem_darts` from
  `CslibFrontier.Foundations.Combinatorics.SimpleGraph.EdgeSide`.
- `SimpleGraph.IsTree.pathTo`, `SimpleGraph.IsTree.isPath_pathTo`, `SimpleGraph.IsTree.eq_pathTo`,
  `SimpleGraph.IsTree.parent`, `SimpleGraph.IsTree.adj_parent`, `SimpleGraph.IsTree.adj_iff_parent`
  from `CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic`.
- `Cslib.DataStructure.DisjointSet.Partition`, `Cslib.DataStructure.DisjointSet.spec`,
  `Cslib.DataStructure.DisjointSet.same`, `Cslib.DataStructure.DisjointSet.union`, and
  `Cslib.DataStructure.DisjointSet.UnionFind.tarjan_run_two_param` from
  `CslibFrontier.DataStructure.DisjointSet.{Spec,Tarjan}`.
- `Nat.ackermann`, `Nat.inverseAckermann`, `Nat.inverseAckermannTwo`,
  `Nat.inverseAckermann_le_iff`, and `Nat.inverseAckermannTwo_le_inverseAckermann` from
  `CslibFrontier.Foundations.Data.Nat.InverseAckermann`.

## Formalization Notes

During formalization of `arXiv:2408.09443v1`, three discrepancies between the compiled LaTeX source
and the underlying mathematical statements were identified, verified with compiling counterexamples
under standard Lean axioms, and repaired in the formalization:

1. **Bottleneck tolerance formulas and solution-independence in Statement 1 (`main.tex:125-126`,
   `main.tex:135-136`, and `main.tex:140`, `arXiv:2408.09443v1`)**:
   - For the `min-max` lower tolerance (`main.tex:125-126`):
     - When `e ∉ S*`, the paper gives the finite-tolerance condition
       `min_{S ∈ F_{+e}} max_{e' ∈ S \ {e}} c(e') < c(e)` and sets `l_{S*}(e) = c(e) - f_c(F)`.
       The exact condition for finiteness is `< f_c(F)` rather than `< c(e)`. Witnessed by
       `Papers.arxiv_2408_09443.lowerToleranceMin_max_counterexample_notMem` on
       `F = {{0}, {1, 2}}`, `c = (1, 5, 10)`, `S* = {0}`, `e = 2`: `5 < 10` holds, yet
       `l_{S*}(2) = +∞ ≠ 9`.
     - When `e ∈ S*`, the paper states `l_{S*}(e) = +∞`. In fact, if reducing `c(e)` allows
       another solution `S ∈ F_{+e}` to drop below `max_{e' ∈ S* \ {e}} c(e')`, then
       `l_{S*}(e) = c(e) - max_{e' ∈ S* \ {e}} c(e') < +∞`. Witnessed by
       `Papers.arxiv_2408_09443.lowerToleranceMin_max_counterexample_mem` on
       `F = {{0, 1}, {0, 2}}`, `c = (10, 5, 1)` with two optimal solutions `S₁ = {0, 1}` and
       `S₂ = {0, 2}`: `l_{S₁}(0) = 5 ≠ +∞ = l_{S₂}(0)`, which also shows that `l_{S*}(e)` can
       depend on the choice of optimal solution `S*` for bottleneck objectives (contrary to the
       remark at `main.tex:140`).
   - Dually, for the `max-min` upper tolerance (`main.tex:135-136`), the exact condition for
     `e ∉ S*` is `max_{S ∈ F_{+e}} min_{e' ∈ S \ {e}} c(e') > f_c(F)` (not `> c(e)`), and for
     `e ∈ S*`, `u_{S*}(e) = min_{e' ∈ S* \ {e}} c(e') - c(e)` whenever
     `max_{S ∈ F_{+e}} min_{e' ∈ S \ {e}} c(e') > min_{e' ∈ S* \ {e}} c(e')`. Witnessed by
     `Papers.arxiv_2408_09443.upperToleranceMax_min_counterexample_notMem` and
     `Papers.arxiv_2408_09443.upperToleranceMax_min_counterexample_mem`.
   - The repaired exact formulas are proved in `lowerToleranceMin_max_notMem`,
     `lowerToleranceMin_max_mem`, `upperToleranceMax_min_notMem`, and `upperToleranceMax_min_mem`.
     The main Algorithm 3 proof in Section 2.4 uses only the additive formulas and the exact
     `max-min` lower tolerance (`lowerToleranceMax_min`, which holds unconditionally as written),
     together with direct MST perturbation arguments for upper tolerances, so Algorithm 3 itself
     is unaffected.

2. **Sign typo in MSTP lower tolerance for non-tree edges (`main.tex:208`, `arXiv:2408.09443v1`)**:
   - Line 208 writes `l_T(xy) = -∞` for `xy ∈ E_G \ E_T`, whereas decreasing the weight of a
     non-tree edge preserves maximality of `T` for every `α ≥ 0`, giving `l_T(xy) = +∞` (consistent
     with Statement 1 at `main.tex:131`).
   - Verified on `K_3` with injective weights `(3, 2, 1)` in
     `Papers.arxiv_2408_09443.mstLowerTolerance_notMem_counterexample`, and proved in general as
     `Papers.arxiv_2408_09443.mstLowerTolerance_of_notMem`.

3. **Arbitrary max-min path vs. MST path `T(s, t)` (`main.tex:313-314`, `arXiv:2408.09443v1`)**:
   - Lines 313–314 state that for an *arbitrary* max-min `s`-`t` path `P*`, `u_{P*}(e) = +∞` for
     all `e ∈ E_T` and `l_{P*}(e) = +∞` for all `e ∈ E_G \ E_T`. This holds when `P* = T(s, t)`
     (the path used in Algorithm 3 and in the Abstract/Introduction), but fails for non-MST
     max-min paths.
   - Witnessed on a 4-vertex injective-capacity graph (`s = 0, t = 3`, edges
     `{01(1), 13(2), 23(4), 12(5)}`, unique MST `T = {01, 12, 23}`, optimal non-MST path
     `P* = {01, 13}`) in `Papers.arxiv_2408_09443.arbitrary_maxMin_path_counterexample`, where
     `s(0, 1) ∈ E_T` has `u_{P*}(s(0, 1)) = 1 ≠ +∞` and `s(1, 3) ∈ E_G \ E_T` has
     `l_{P*}(s(1, 3)) = 1 ≠ +∞`.
   - All results of Section 2.4 and Algorithm 3 are proved faithfully for the MST path
     `P* = T(s, t)`.
