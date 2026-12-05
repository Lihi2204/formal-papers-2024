# Fault-Equivalent Lowest Common Ancestors

Lean 4 formalization of Asaf Petruschka, *"Fault-Equivalent Lowest Common Ancestors"* (`arXiv:2411.11049`).

## Source & Attribution

- **Title**: *Fault-Equivalent Lowest Common Ancestors*
- **Author(s)**: Asaf Petruschka
- **Copyright**: Copyright © 2024 Asaf Petruschka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.11049 (`arXiv:2411.11049`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

Every mathematical definition, observation, lemma, claim, theorem, and remark in `main.tex` is formalized in `namespace Papers.arxiv_2411_11049` and proved unconditionally under standard Lean axioms (`0` `sorry`, `0` megatheorem axioms), built on canonical `Mathlib.Combinatorics.SimpleGraph.Acyclic` trees, `PaperLib.Combinatorics.SimpleGraph.RootedTree` (`IsAncestor`, `IsChild`, `sector`, `treeParent`, `vertexLength`), `PaperLib.Combinatorics.SimpleGraph.CompleteBinaryTree`, and the deterministic width-blind standard-basis Word-RAM model (`Cslib.WordRAM.Program .standard`) from `CslibFrontier`.

For Claim 7 (`cl:runtime`, `main.tex:374–419`) and the second sentence of Theorem 1(3) (`main.tex:196`), the proof sketched in `main.tex:403–419` recurses directly on Algorithm $\mathcal{A}$, whose per-call $O(|M|)$ scan sums to $\Theta(\min(f, |M|) \cdot |M|)$ on unbalanced trees rather than $O(|M|)$ (see [Formalization Notes](#formalization-notes) below). We formalize both the exact $\Omega(f |M|)$ caterpillar counterexample for the recursive implementation (`not_exists_linear_recursiveScanCost`), the sharp upper bound $\min(f, |M|) \cdot |M|$ (`recursiveScanCost_le`), the unconditional $O(n)$ Word-RAM algorithm for arbitrary unsorted $M$ (`exists_linear_flca_wordRAM_program`), and a complete $O(n)$-preprocessing / uniform $O(|M|)$-query Word-RAM algorithm (independent of $f$ and $n$) via a from-scratch Bender–Farach-Colton $O(n)/O(1)$ LCA data structure (`exists_bfc_lca_wordRAM`) and a monotone-stack virtual-tree query program (`exists_virtual_tree_flca_wordRAM_query`, `exists_virtual_tree_flca_wordRAM_multi_query`) when $M$ is given in DFS-preorder (`firstIdx`) order.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2411_11049/Defs.lean) | Covering (`Covers`, `ReachableAvoiding`), `f`-fault equivalence (`FaultEquiv`), Problem 1 (`IsOptimalFLCA`), `lca`, `lca₂`, `sectorPart`, `childToward`, `activeChildren`, Observation 2 (`observation_cover`). |
| [Algorithm.lean](Papers/arxiv_2411_11049/Algorithm.lean) | Recursive Algorithm $\mathcal{A}$ (`algFLCA`), Lemma 3 (`lemma_between_lca_and_M`), Claim 4 (`claim_fault_equivalent`), Claim 5 (`claim_unique_minimal`), Theorem 1(1) (`isOptimalFLCA_algFLCA`, `theorem_flca_exists_unique`), single-fault LCA specialization (`algFLCA_one`, `lca_unique_single_fault`). |
| [SizeAndExtensions.lean](Papers/arxiv_2411_11049/SizeAndExtensions.lean) | Claim 6 & Theorem 1(2) (`claim_size_bound`, `algFLCA_completeBinaryTreeLeaves`, `claim_size_bound_tight`), mixed vertex/edge fault equivalence (`MixedFaultEquiv`, `mixedFaultEquiv_iff_faultEquiv`, `theorem_edge_faults_unique_minimal`), batch aggregation (`algFLCA_aggregation_right`, `algFLCA_aggregation_left`, `algFLCA_batch_step`), Claim 7 recursive scan cost (`recursiveScanCost_le`, `caterpillar_recursiveScanCost_ge`, `not_exists_linear_recursiveScanCost`), and non-degenerate witness (`flca_nondegenerate_witness`). |
| [LinearDP.lean](Papers/arxiv_2411_11049/LinearDP.lean) | Bottom-up/top-down two-pass DP (`dpHasM`, `dpActiveCnt`, `dpBudget`, `dpPass`, `dpEmits`) and exact equivalence `dpEmits_iff_mem_algFLCA`. |
| [LinearWordRAMProg.lean](Papers/arxiv_2411_11049/LinearWordRAMProg.lean) | `FLCAInstance` CSR encoding, `Memory.Prog` definitions for the 4 linear-time passes, and `Realizes .exact` compilation certificates. |
| [LinearWordRAMBfs.lean](Papers/arxiv_2411_11049/LinearWordRAMBfs.lean) | Correctness and linear-time specifications for the BFS topological ordering and marking passes (`bfs_spec`, `mark_spec`). |
| [LinearWordRAM.lean](Papers/arxiv_2411_11049/LinearWordRAM.lean) | Bottom-up/top-down Word-RAM pass verification and Theorem 1(3) Part 1 (`exists_linear_flca_wordRAM_program`). |
| [EulerTour.lean](Papers/arxiv_2411_11049/EulerTour.lean) | `TreeInstance` CSR rooted-tree encoding, DFS Euler tour (`dfsTour`, `euler`, `edepth`, `firstIdx`, `lastIdx`), and Euler-tour RMQ reduction (`euler_eq_lca₂_of_isMinDepth`). |
| [FourRussiansRMQ.lean](Papers/arxiv_2411_11049/FourRussiansRMQ.lean) | Pure Four-Russians $\pm 1$-RMQ theory (`IsPmOneArray`, `rmqBlockSize`, `rmqNumBlocks`, `rmqMicroArgmin`, `rmqSparse`, `rmqQuery`, `euler_rmqQuery_eq_lca₂`). |
| [BenderFarachLCADfsProg.lean](Papers/arxiv_2411_11049/BenderFarachLCADfsProg.lean) | Word-RAM `Memory.Prog` definitions, semantic specs, and `Realizes .exact` certificates for Phase 1–2 iterative DFS Euler tour and floor-log table (`dfsAndLgProg`). |
| [BenderFarachLCAQueryProg.lean](Papers/arxiv_2411_11049/BenderFarachLCAQueryProg.lean) | Word-RAM `Memory.Prog` definitions, semantic specs, and `Realizes .exact` certificates for `O(1)` RMQ range and pairwise LCA queries (`rmqRangeProg`, `lcaQueryProg`). |
| [BenderFarachLCAProg.lean](Papers/arxiv_2411_11049/BenderFarachLCAProg.lean) | Word-RAM `Memory.Prog` definitions, header writer (`headerWriteProg_spec`), and `Realizes .exact` certificates for Phases 3–5 RMQ table construction and `lcaPreprocessProg`. |
| [BenderFarachLCADfs.lean](Papers/arxiv_2411_11049/BenderFarachLCADfs.lean) | Word-RAM verification of iterative Euler-tour DFS and floor-log table construction (`dfsAndLgProg_spec`). |
| [BenderFarachLCARmq.lean](Papers/arxiv_2411_11049/BenderFarachLCARmq.lean) | Word-RAM verification of micro-block lookup tables, block masks, and sparse table rows. |
| [BenderFarachLCA.lean](Papers/arxiv_2411_11049/BenderFarachLCA.lean) | `LcaTables`, `PreprocessedTree`, preservation lemmas, `lcaPreprocessProg_spec`, `lcaQueryProg_spec`, and `exists_bfc_lca_wordRAM`. |
| [VirtualTreeMath.lean](Papers/arxiv_2411_11049/VirtualTreeMath.lean) | Virtual-tree vertex set (`virtualVerts`), compressed parent relation (`IsVtParent`), active-child bijection (`card_vtChildren_eq_dpActiveCnt`), unary-chain budget invariance (`dpBudget_lca_eq`, `dpBudget_eq_dpPass_of_isVtParent`), and monotone-stack builder correctness (`vtBuild`, `vtBuild_spec`). |
| [VirtualTreeQueryProg.lean](Papers/arxiv_2411_11049/VirtualTreeQueryProg.lean) | Modular `Memory.Prog` definitions and `Realizes .exact` certificates for all six `O(|M|)` virtual-tree query phases (`vtQueryProg`). |
| [VirtualTreeQueryBuild.lean](Papers/arxiv_2411_11049/VirtualTreeQueryBuild.lean) | `QueryInstance` (`firstIdx`-sorted marked list) and Word-RAM verification of Phases 1–3 (`vtBuildAndFlushProg_spec`). |
| [VirtualTreeQuery.lean](Papers/arxiv_2411_11049/VirtualTreeQuery.lean) | Word-RAM verification of Phases 4–6 (`vtQueryProg_spec`), scratch cleanup, and headline theorems `exists_virtual_tree_flca_wordRAM_query` and `exists_virtual_tree_flca_wordRAM_multi_query`. |
| [../arxiv-2411.11049.lean](Papers/arxiv_2411_11049/) | Root package module exporting the complete formalization. |

## Source-to-Lean Mapping

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2411_11049` |
| :--- | :--- |
| Definition 1 (`def:cover`, lines 150–155) | `Covers`, `ReachableAvoiding`, `covers_iff_forall_not_reachableAvoiding` |
| Definition 2 (lines 158–160) | `FaultEquiv`, `FaultEquiv.refl`, `FaultEquiv.symm`, `FaultEquiv.trans` |
| Problem 1 (`problem`, lines 164–166) | `IsOptimalFLCA` |
| Relation to LCA (`f = 1`, lines 169–178) | `lca`, `algFLCA_one`, `lca_unique_single_fault` |
| Theorem 1(1) (`thm:FLCA`, line 192) | `isOptimalFLCA_algFLCA`, `theorem_flca_exists_unique` |
| Theorem 1(2) (`thm:FLCA`, lines 193–194) | `claim_size_bound`, `claim_size_bound_tight` |
| Theorem 1(3), first statement (`thm:FLCA`, line 195) | `dpEmits_iff_mem_algFLCA`, `exists_linear_flca_wordRAM_program` |
| Theorem 1(3), second statement (`thm:FLCA`, line 196) | `exists_bfc_lca_wordRAM`, `exists_virtual_tree_flca_wordRAM_query`, `exists_virtual_tree_flca_wordRAM_multi_query` (see [Formalization Notes](#formalization-notes)) |
| Edge / Mixed Faults remark (lines 201–205) | `ReachableAvoidingMixed`, `CoversMixed`, `MixedFaultEquiv`, `mixedFaultEquiv_iff_faultEquiv`, `theorem_edge_faults_unique_minimal` |
| Aggregation remark (lines 208–214) | `algFLCA_aggregation_right`, `algFLCA_aggregation_left`, `algFLCA_batch_step` |
| Algorithm $\mathcal{A}$ (`alg:FLCA`, lines 227–245) | `algFLCA`, `algFLCA_of_lca_mem`, `algFLCA_of_lt_card`, `algFLCA_recurse` |
| Observation 2 (`obs:cover`, lines 251–261) | `observation_cover` |
| Lemma 3 (`cl:between-ell-and-M`, lines 263–277) | `lemma_between_lca_and_M` |
| Claim 4 (`cl:fault-equivalent`, lines 279–308) | `claim_fault_equivalent` |
| Claim 5 (`cl:unique-minimal`, lines 310–357) | `claim_unique_minimal` |
| Claim 6 (`cl:tight-size-bound`, lines 359–370) | `claim_size_bound`, `algFLCA_completeBinaryTreeLeaves`, `claim_size_bound_tight` |
| Claim 7 (`cl:runtime`, lines 374–419) | `recursiveScanCost_le`, `caterpillar_recursiveScanCost_ge`, `not_exists_linear_recursiveScanCost`, `exists_bfc_lca_wordRAM`, `exists_virtual_tree_flca_wordRAM_query`, `exists_virtual_tree_flca_wordRAM_multi_query` |

## Formalization Notes

### Claim 7 (`cl:runtime`, `main.tex:374–419`, `arXiv:2411.11049`): Recursion Cost of Algorithm $\mathcal{A}$ and Sorted Virtual-Tree Repair

In the proof of Claim 7 (`main.tex:403–419`), each recursive invocation $\mathcal{A}(T, M, f)$ scans every vertex of $M$ once to compute $\ell = \mathrm{LCA}(M)$ and partition $M$ into active child subsets $M_1, \dots, M_d$ in $O(|M|)$ time, and then calls $\mathcal{A}(T, M_i, f - d + 1)$ recursively on each $M_i$. While a single level of recursion takes $O(|M|)$ time, summing $|M|$ across all recursive calls can reach $\Theta(\min(f, |M|) \cdot |M|)$ when the tree is unbalanced (for example, a caterpillar spine where each recursive call peels off one leaf and leaves $|M| - 1$ marked vertices in the other child, repeating for $f - 1$ levels).

Under all standing assumptions of the paper (rooted finite tree $T$, nonempty marked set $M$, and $f \ge 1$; non-vacuity witnessed by `Papers.arxiv_2411_11049.flca_nondegenerate_witness`), we formalize both the exact analysis of the recursive scan cost and its sharp repairs under standard Lean axioms:

1. **Counterexample to a linear bound on the recursive scan cost**: `Papers.arxiv_2411_11049.caterpillar_recursiveScanCost_ge` exhibits an explicit family of caterpillar trees (`caterpillarGraph m`, `2m` vertices) with marked leaf sets (`caterpillarLeaves m`) of size $m$ whose total recursive scan cost satisfies $2 \cdot \mathrm{recursiveScanCost} \ge f(2m - f + 1)$ for $1 \le f \le m$. Consequently, `Papers.arxiv_2411_11049.not_exists_linear_recursiveScanCost` proves that no constant $C$ bounds `recursiveScanCost` by $C \cdot |M|$ uniformly over all trees, marked sets, and $f \ge 1$.
2. **Sharp upper bound for the recursive implementation**: `Papers.arxiv_2411_11049.recursiveScanCost_le` proves that the total scan cost of the direct recursive implementation of Algorithm $\mathcal{A}$ is always bounded above by $\min(f, |M|) \cdot |M|$ (in particular, $O(f |M|)$, which is $O(|M|)$ when $f$ is treated as constant).
3. **Unconditional $O(n)$ Word-RAM algorithm for arbitrary unsorted $M$**: `Papers.arxiv_2411_11049.exists_linear_flca_wordRAM_program` implements the two-pass bottom-up/top-down dynamic program (`dpEmits_iff_mem_algFLCA`) on the deterministic width-blind standard-basis Word RAM in $O(n)$ instructions, uniform in $f \ge 1$ and $M$ (Theorem 1(3), first statement, `main.tex:195, 390`).
4. **Uniform $O(n)$-preprocessing and $O(|M|)$-query Word-RAM algorithm for DFS-preorder-sorted $M$**: To achieve query time $O(|M|)$ uniformly in both $n$ and $f \ge 1$ after $O(n)$ preprocessing, we formalize a complete Bender–Farach-Colton $O(n)/O(1)$ Word-RAM pairwise LCA structure (`Papers.arxiv_2411_11049.exists_bfc_lca_wordRAM`) and run a monotone-stack virtual-tree construction followed by a two-pass virtual-tree DP and $O(|M|)$ scratch cleanup (`Papers.arxiv_2411_11049.exists_virtual_tree_flca_wordRAM_query` and `Papers.arxiv_2411_11049.exists_virtual_tree_flca_wordRAM_multi_query`). Because the virtual tree has at most $2|M| - 1$ vertices and all six phases run in linear time in its size while restoring all scratch slots to `0`, every query $(M, f)$ with $M$ given in strictly increasing DFS discovery (`firstIdx`) order is answered in $O(|M|)$ Word-RAM instructions (independent of $f$ and $n$), reusable across arbitrarily many sequential queries without re-preprocessing.

Note also two minor prose details handled cleanly in the formalization of `main.tex:403–418`: computing $\ell = \mathrm{LCA}(M)$ handles the singleton case $|M| = 1$ directly (`lca_singleton`), and `algFLCA` stops before partitioning into child subtrees whenever $\ell \in M$ (`algFLCA_of_lca_mem`), avoiding any out-of-range level-ancestor query at depth $\mathrm{depth}(\ell) + 1$ for $v_i = \ell$.
