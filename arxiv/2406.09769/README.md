# Approximate Contraction of Arbitrary Tensor Networks with a Flexible and Efficient Density Matrix Algorithm

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Approximate Contraction of Arbitrary Tensor Networks with a Flexible and Efficient Density Matrix Algorithm* by Linjian Ma, Matthew T. Fishman, E. M. Stoudenmire, and Edgar Solomonik (`arXiv:2406.09769v3`, published in *Quantum* 8, 1580 (2024)).

All declarations live in `namespace Papers.arxiv_2406_09769`, re-exported via `Papers/arxiv_2406_09769.lean`, and are proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title:** Approximate Contraction of Arbitrary Tensor Networks with a Flexible and Efficient Density Matrix Algorithm
- **Authors:** Linjian Ma, Matthew T. Fishman, E. M. Stoudenmire, Edgar Solomonik
- **Source:** https://arxiv.org/abs/2406.09769 (`arXiv:2406.09769v3`, published in *Quantum* 8, 1580 (2024), DOI: `10.22331/q-2024-12-27-1580`)
- **Copyright:** Original paper copyright © 2024 the authors.
- **License:** [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)). The original work and this adaptation are provided as-is without warranties (CC BY 4.0 §5).
- **Adaptation notice:** This directory is an AI-generated Lean 4 formalization adapting the mathematical definitions, algorithms, statements, and proofs of the source paper. No endorsement by the original authors is implied.

## Modules

- `Papers/arxiv_2406_09769.lean`: thin re-export umbrella for the full package.
- `Papers/arxiv_2406_09769/Defs.lean`: hypergraph tensor networks (`TensorGraph`, `TensorNetwork`), exact contraction (`TensorNetwork.eval`), bridge to canonical `TreeTensorNetwork.TreeTensor` (`ofTreeTensor`, `ofTreeTensor_eval_eq`), computational cost primitives (`denseContractCost`, `qrCost`, `lowRankCost`), graph-embedding congestion (`congestion`), and concrete witness `defs_tensorGraph_witness`.
- `Papers/arxiv_2406_09769/EmbeddingTrees.lean`: graph partitions (`IsGraphPartition`), contraction trees (`ContractionTree`, `subContractionPath`), rooted binary trees (`RootedBinaryTree`), MPS trees (`mpsTree`), MPS and comb embedding trees (`mpsEmbeddingTree`, `combEmbeddingTree`), their `SimpleGraph.IsTree` and vertex-degree properties, depth advantage (`combEmbeddingTree_depth_lt_mpsEmbeddingTree_depth`), and concrete witness `embeddingTrees_witness`.
- `Papers/arxiv_2406_09769/KendallTauDistance.lean`: Kendall tau distance (`ktDist`), bridge to `Equiv.Perm.kendallDist` (`ktDist_eq_permKendallDist`), ordered indicator sum (`two_mul_ktDist_eq_orderedIndicatorSum`), minimum adjacent-swap geodesic paths (`ktDist_le_adjacentSwapPath_length`, `exists_adjacentSwapPath_length_eq`), and block-decomposition identities (Lemma E.1: `ktDist_concat`, `ktDist_concatList`).
- `Papers/arxiv_2406_09769/KendallTauOrdering.lean`: adjacency constraint trees (`ConstraintTree`, `buildConstraintTreeStep`, `adjacency_tree_example_witness`), suboptimality witness for the literal minimum Kendall tau ordering algorithm (`literal_alg_min_kdt_suboptimal`), repaired block-reversal algorithm (`algMinKdt`), and optimality theorem (Theorem E.2: `ordering_under_constraint_optimal`).
- `Papers/arxiv_2406_09769/FrobeniusEquiv.lean`: equivalence of Frobenius-norm low-rank minimization across QR canonicalization and density-matrix Gram eigendecomposition (Section 3.2: `isLeast_frobenius_sub_mul_transpose`, `qr_canonical_equiv`, `densityMatrix_isGreatest_iff_isLeast`).
- `Papers/arxiv_2406_09769/CanonicalForm.lean`: vertex orthogonalization (`IsOrthogonalToward`) and tree tensor network canonical form (Section 3.2.1: `IsCanonicalForm`, `IsCanonicalForm.subtreeMat_isUnitaryCols`, `IsCanonicalForm.subtreeMat_transpose_mul_self`).
- `Papers/arxiv_2406_09769/TreeCanonize.lean`: thin-QR tree canonicalization (Section 3.2.1: `canonizeStep`, `canonize`), evaluation preservation (`canonize_preserves_eval`), canonical-form certification (`canonize_isCanonicalForm`, `canonize_isCanonicalForm_neighbor`), and explicit witnesses (`path3TreeTensor_canonize_witness`, `path3TreeTensor_canonizeTrunc_witness`).
- `Papers/arxiv_2406_09769/IsingTensorNetwork.lean`: Ising model tensor network construction (`exp.tex:31-47`, `isingTensorNetwork`), exact contraction equality to the Boltzmann sum (`isingTensorNetwork_eval_eq_sum_prod`) and `ProbabilityTheory.isingPartition` (`isingTensorNetwork_eval_eq_isingPartition`), plus a concrete `K₂` witness (`isingTensorNetwork_completeGraph_fin_two_eval`).
- `Papers/arxiv_2406_09769/DensityMatrix.lean`: density matrices (`gramDensityMatrix`, `densityMatrix`, `densityMatrixVertex`, `densityMatrixEdge`, symmetry and positive semidefiniteness) and recursive Kronecker cache identities (density-matrix cache equations: `densityMatrixVertex_eq_kronecker`, `densityMatrixEdge_eq_kronecker`).
- `Papers/arxiv_2406_09769/DensityMatrixAlg.lean`: density matrix algorithm, QR-SVD equivalence (`qr_svd_gram_equiv`, `qr_svd_proj_core`, `densityMatrixStep_qr_svd_equiv`), Frobenius/Rayleigh optimality (`densityMatrixStep_frobenius_optimal`), and exact environment-propagating recovery (`densityMatrixStep`, `densityMatrixAlgWithEnv`, `densityMatrixAlg`, `densityMatrixAlg_exact_of_fullRank`, `densityMatrixAlgWithEnv_witness`).
- `Papers/arxiv_2406_09769/TensorNetworkApprox.lean`: cut and min-cut weights (`cutWeight`, `mincutVertices`, `mincutEdgeSets`, `bestEdgeSetBisection_attains_mincutEdgeSets`), recursive tree embedding (`treeEmbedding`, `treeEmbedding_complete`), swap-based tensor network approximation (`approxTensorNetwork`, `approxIterCount_eq_natCeil`, `approxTensorNetwork_final_ordering`, `approxTensorNetwork_exact_of_fullRank`), partitioned contraction (`partitionedContract`), and explicit witnesses (`dmPath3Tensor_densityMatrix_witness`, `approxTensorNetwork_cycle4_witness`).
- `Papers/arxiv_2406_09769/ComplexityBounds.lean`: tensor size scaling (`mpsTensorSize_isLittleO_treeTensorSize`), asymptotic MPO-MPS complexity comparison (Section 3.2.2 comparison table: `zipUpCost_regime1`, `canonFullEnvCost_regime1`, `dmMpoMpsCost_regime1`, `tab_compare_row1_col4_counterexample`, `zipUpCost_regime2_repair`, `tab_compare_row3_col4_counterexample`, `dmMpoMpsCost_regime2_repair`), swap contraction cost (`swapApproxCost_isBigO`), Lemma F.1 (`same_cost_step`, `same_cost_tree`), Lemma F.2 (`stepDm_branches_isTheta`, `alg_dm_line102_counterexample`, `alg_dm_step_cost_repair`), Lemma F.3 (`same_cost_tree_approximation`), and Theorem 6.1 (`dm_upper_bound`, `dm_upper_bound_witness`).

## Main Results

| Source reference (`arXiv:2406.09769v3`) | Lean declaration (`Papers.arxiv_2406_09769.*`) |
|---|---|
| Section 2: Definitions and computational cost model (`definition.tex:2-24`) | `TensorGraph`, `TensorNetwork`, `ofTreeTensor_eval_eq`, `denseContractCost`, `qrCost`, `lowRankCost`, `defs_tensorGraph_witness` |
| Section 3.1: Survey of common tensor network structures (`2d.tex:15-17`) | `mpsTensorSize_isLittleO_treeTensorSize`, `RootedBinaryTree.degree_eq` |
| Section 3.2: Canonicalization-based and density matrix algorithms (`2d.tex:51-73`) | `isLeast_frobenius_sub_mul_transpose`, `qr_canonical_equiv`, `densityMatrix_isGreatest_iff_isLeast` |
| Section 3.2.1: Canonical form definition (`2d.tex:91-96`) | `IsCanonicalForm`, `IsCanonicalForm.subtreeMat_isUnitaryCols`, `canonize_isCanonicalForm_neighbor` |
| Section 3.2.1: Canonicalization-based tree truncation algorithm (`2d.tex:101-119`) | `canonize`, `canonize_preserves_eval`, `canonize_isCanonicalForm`, `path3TreeTensor_canonize_witness` |
| Section 3.2.2: MPO-MPS complexity comparison table (`2d.tex:150-175, 252-253`) | `zipUpCost_regime1`, `canonFullEnvCost_regime1`, `dmMpoMpsCost_regime1`, `tab_compare_row1_col4_counterexample`, `zipUpCost_regime2_repair`, `tab_compare_row3_col4_counterexample`, `dmMpoMpsCost_regime2_repair` |
| Section 4: Partitioned contraction algorithm (`method.tex:34-61`) | `partitionedContract`, `partitionedContract_leaf`, `partitionedContract_node`, `approxTensorNetwork_cycle4_witness` |
| Appendix C: Unbalanced tree, MPS embedding, and comb embedding definitions (`appendix_tree_def.tex:5-22`) | `mpsTree`, `mpsEmbeddingTree`, `combEmbeddingTree`, `RootedBinaryTree.toSimpleGraph_isTree`, `RootedBinaryTree.degree_eq`, `embeddingTrees_witness` |
| Appendix B.1: Kendall tau distance definition (`background_swap.tex:4-17`) | `ktDist`, `ktDist_eq_permKendallDist`, `two_mul_ktDist_eq_orderedIndicatorSum`, `ktDist_le_adjacentSwapPath_length`, `exists_adjacentSwapPath_length_eq` |
| Appendix D: Adjacency constraint tree construction (`binary_tree_appendix.tex:1-42`) | `ConstraintTree`, `buildConstraintTreeStep`, `adjacency_tree_example_witness` |
| Lemma E.1 (`appendix_ordering.tex:16-28`) | `ktDist_concat`, `ktDist_concatList` |
| Minimum Kendall tau ordering algorithm & Theorem E.2 (`binary_tree.tex:37-64`, `appendix_ordering.tex:31-70`) | `literal_alg_min_kdt_suboptimal`, `algMinKdt`, `algMinKdt_admissible`, `ordering_under_constraint_optimal` |
| Density matrix definition (`densitymatrix.tex:41-49`) | `densityMatrix`, `densityMatrixVertex`, `densityMatrixEdge`, `*_transpose_eq`, `*_posSemidef` |
| Density-matrix recursive cache equations (`densitymatrix.tex:168-186`) | `densityMatrixVertex_eq_kronecker`, `densityMatrixEdge_eq_kronecker` |
| Density matrix algorithm (`densitymatrix.tex:88-119`) | `qr_svd_gram_equiv`, `densityMatrixStep`, `densityMatrixStep_frobenius_optimal`, `densityMatrixAlg`, `densityMatrixAlg_exact_of_fullRank`, `dmPath3Tensor_densityMatrix_witness` |
| Recursive tree embedding algorithm (`densitymatrix.tex:134-155`) | `mincutEdgeSets`, `bestEdgeSetBisection_attains_mincutEdgeSets`, `treeEmbedding`, `treeEmbedding_complete` |
| Swap-based tensor network approximation algorithm (`approximation.tex:4-26`) | `approxTensorNetwork`, `approxIterCount_eq_natCeil`, `approxTensorNetwork_final_ordering`, `approxTensorNetwork_exact_of_fullRank`, `swapApproxCost_isBigO` |
| Lemma F.1 (`dm_appendix.tex:10-40`) | `same_cost_step_eq`, `same_cost_step`, `same_cost_tree` |
| Lemma F.2 (`dm_appendix.tex:43-55`) | `stepDm_branches_isTheta`, `alg_dm_line102_counterexample`, `alg_dm_step_cost_repair` |
| Lemma F.3 (`dm_appendix.tex:73-102`) | `same_cost_tree_approximation` |
| Theorem 6.1 (`densitymatrix.tex:202-218`) | `dm_upper_bound`, `dm_upper_bound_witness` |
| Ising model tensor network (`exp.tex:31-47`) | `isingTensorNetwork_eval_eq_sum_prod`, `isingTensorNetwork_eval_eq_isingPartition`, `isingTensorNetwork_completeGraph_fin_two_eval` |

The remaining subsections of the experimental results section (`exp.tex:16-30, 48-378`) report empirical benchmarks and numerical plots of the implemented contraction algorithms.

## Formalization Notes

Three minor local discrepancies in compiled statements of `arXiv:2406.09769v3` were identified during formalization. In each case, we formalized a counterexample to the literal formulation together with the sharp repair and all downstream results:

1. **Block-level vs. element-level reversal at ordered constraint-tree nodes (minimum Kendall tau ordering algorithm, `binary_tree.tex:53`, `arXiv:2406.09769v3`).**
   Line 53 of the minimum Kendall tau ordering algorithm forms $\mathcal{S} = \{\sigma_1, \mathrm{reverse}(\sigma_1)\}$ where $\sigma_1 = f(u_1) \oplus \cdots \oplus f(u_{n_v})$, reversing the entire concatenated sequence rather than reversing the order of the child blocks $f(u_{n_v}) \oplus \cdots \oplus f(u_1)$. On `T = node ordered [node unordered [leaf 0, leaf 1], leaf 2]` with reference ordering `τ = [2, 0, 1]`, element-level reversal produces `[2, 1, 0]` (Kendall tau distance `1`) whereas `[2, 0, 1]` is admissible with distance `0` (`Papers.arxiv_2406_09769.literal_alg_min_kdt_suboptimal`). Using block-level reversal (`Papers.arxiv_2406_09769.algMinKdt`) matches the proof of Theorem E.2 (`appendix_ordering.tex:35-70`) and achieves the exact minimum Kendall tau distance over all admissible orderings (`Papers.arxiv_2406_09769.ordering_under_constraint_optimal`).

2. **Asymptotic regime for Row 1, Column 4 and Row 3, Column 4 of the MPO-MPS complexity comparison table (`2d.tex:158-159, 167-169, 253`, `arXiv:2406.09769v3`).**
   Under only $s = \Theta(a) \ll r$, the $s^2 a^2 r^2$ term in the zip-up cost and the middle term $N s^2 a^3 r^2$ in the density matrix MPO-MPS cost $\Theta(N(s a^2 r^3 + s^2 a^3 r^2 + s^2 a r^3))$ can dominate $N s^2 r^3$ and $N s^3 r^3$, respectively: taking $N(k) = 1$, $s(k) = a(k) = k^2$, and $r(k) = k^3$ satisfies $s = \Theta(a)$ and $s = o(r)$, yet the zip-up cost grows as $\Theta(k^{14})$ rather than $\Theta(N s^2 r^3) = \Theta(k^{13})$ (`Papers.arxiv_2406_09769.tab_compare_row1_col4_counterexample`) and the density matrix cost grows as $\Theta(k^{16})$ rather than $\Theta(N s^3 r^3) = \Theta(k^{15})$ (`Papers.arxiv_2406_09769.tab_compare_row3_col4_counterexample`). Strengthening the regime to $s = \Theta(a)$ and $s^2 = O(r)$ recovers the stated $\Theta(N s^2 r^3)$ zip-up cost (`Papers.arxiv_2406_09769.zipUpCost_regime2_repair`), $\Theta(N s^3 r^3)$ density matrix cost, and $\Theta(s)$ speedup over canonicalization with full environment (`Papers.arxiv_2406_09769.dmMpoMpsCost_regime2_repair`).

3. **Branching condition in the density matrix algorithm, line 102 (`densitymatrix.tex:102`, `arXiv:2406.09769v3`).**
   Because edge-set weight is defined logarithmically as $w(E) = \log s(E)$ (`definition.tex:7-8`), the literal branch condition $w(A_v) = O(w(B_v))$ permits polynomial growth $a_v = b_v^2$ (for example $a_v(k) = k^2$, $b_v(k) = k$, where $w(A_v) = 2 w(B_v)$), for which the direct density-matrix branch costs $\Theta(k^5)$ rather than $\Theta(a_v b_v^2) = \Theta(k^4)$ (`Papers.arxiv_2406_09769.alg_dm_line102_counterexample`). Branching on mode size $a_v \le b_v$ (equivalently $w(A_v) \le w(B_v)$) yields the unconditional $\Theta(a_v b_v^2)$ step bound (`Papers.arxiv_2406_09769.alg_dm_step_cost_repair`), which feeds into `Papers.arxiv_2406_09769.same_cost_tree_approximation` (Lemma F.3) and `Papers.arxiv_2406_09769.dm_upper_bound` (Theorem 6.1).
