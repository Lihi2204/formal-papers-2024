# Parameterized Algorithms for Editing to Uniform Cluster Graph (`arXiv:2404.10023`)

## Source & Attribution

- **Title**: *Parameterized Algorithms for Editing to Uniform Cluster Graph*
- **Author(s)**: Ajinkya Gaikwad, Hitendra Kumar, Soumen Maity
- **Copyright**: Copyright © 2026 Ajinkya Gaikwad, Hitendra Kumar, Soumen Maity (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.10023 (`arXiv:2404.10023v1`); DOI: https://doi.org/10.1016/j.tcs.2026.116197
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes *Parameterized Algorithms for Editing to Uniform Cluster Graph* (`arXiv:2404.10023`, compiled `arXiv_version.tex` lines 1–2092) in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) over multi-tape Turing machines (`Turing.MultiTapeTM` from `CslibFrontier`).

Every headline algorithmic, kernelization, and hardness theorem in the paper is proved unconditionally under standard Lean axioms:

1. **UCVD** (§2): cubic vertex kernel (`≤ 154k³` vertices for `k ≥ 1`; `ucvd_cubic_vertex_kernel`, `ucvd_hasPolyKernel`) and `O*(2^k)` FPT algorithm (`ucvd_decidableInExpTime_one`, `ucvd_mem_FPT`).
2. **UCVS** (§3): NP-completeness of both `UCIVS` and `UCEVS` via a self-contained polynomial-time reduction from `3-SAT-3` to `K₃`-Edge Partition (`ucivs_npComplete`, `ucevs_npComplete`, `UCIVS_mem_NP`, `UCEVS_mem_NP`), a linear vertex kernel for `UCEVS` (`≤ 3k` vertices; `ucevs_linear_vertex_kernel`, `ucevs_hasPolyKernel`), and a repaired quadratic vertex kernel for `UCIVS` (`≤ 2k² + k` vertices; `ucivs_quadratic_vertex_kernel`, `ucivs_hasPolyKernel`).
3. **UCEE** (§4): quadratic vertex kernel (`≤ 45k² + 10k` vertices for `k ≥ 1`; `ucee_quadratic_vertex_kernel`, `ucee_hasPolyKernel`).
4. **UCED & UCEA** (§5.1–§5.2): linear vertex kernels for `UCED` (`≤ 6k` vertices for `k ≥ 1`; `uced_linear_vertex_kernel`, `uced_hasPolyKernel`) and `UCEA` (`≤ 5k` vertices for `k ≥ 1`; `ucea_linear_vertex_kernel`, `ucea_hasPolyKernel`).
5. **UCED FPT** (§5.3): `O*(1.47^k)` branching algorithm on multi-tape Turing machines (`uced_decidableInExpTime_147`, `uced_mem_FPT`).
6. **Dense UCED** (§5.4): unconditional deterministic subexponential-time algorithm running in `O((|x|+1)^e · 2^{C√(k+1) log₂(k+2)})` on everywhere-`α`-dense graphs (`uced_dense_subexp_algorithm`, `denseUCED_rat_decidableInTimeO`, `denseUCED_rat_decidableInSubexpTime`).

During formalization, three intermediate claims in the preprint (Algorithms 1–2 and Case-2 peeling for `UCVS` in §3, and the `d`-way cut lemma for dense `UCED` in §5.4) were found to admit concrete counterexamples. Each is formally disproved under standard Lean axioms in `SourceNotes.lean`, while the corresponding headline theorems (Theorem 27, repaired `UCIVS` polynomial kernel in Theorems 30/40, and Theorem 69) are proved in full using repaired arguments as documented below.

## Refuted Key Results

Three intermediate claims in `arXiv_version.tex` (lines 1–2092) admit concrete counterexamples verified under standard Lean axioms in `Papers/arxiv_2404_10023/SourceNotes.lean`:

- **Lemma 29 (`arXiv_version.tex:1211`) and Lemma 43 (`arXiv_version.tex:1483`) — Algorithms 1–2 (`Edge Partition` / `Sigma Cover`)**: Disproved in `Papers.arxiv_2404_10023.paperAlgorithms1and2_refuted` and `Papers.arxiv_2404_10023.paperAlgorithms1and2_residualEdges_refuted` (with non-vacuity witness `Papers.arxiv_2404_10023.threeK8Graph_valid_witness`). On `threeK8Graph` — a 21-vertex graph consisting of three overlapping $K_8$s with $d = 7$ and $k = 3$ ($d = 7 > 2k = 6$) — every vertex is non-isolated and every clique block has size $\ge d$, yet the greedy `while` loop in Algorithms 1–2 fails to cover the residual edges after peeling. For `UCEVS` (Theorem 27), the linear vertex kernel still holds unconditionally and with a tighter bound (`≤ 3k` vertices, improving on the preprint's claimed `4k`) via our direct closed-neighborhood forced-clique kernel in `UCVSKernelMain.lean` (`ucevs_linear_vertex_kernel`).
- **Theorem 30 (`arXiv_version.tex:1264`, duplicated as Theorem 40; Case-2 peeling rule at `arXiv_version.tex:1524–1532`)**: Disproved in `Papers.arxiv_2404_10023.paperCase2PeelingRule_not_sigma_cover`, `Papers.arxiv_2404_10023.paperCase2PeelingRule_refuted`, and `Papers.arxiv_2404_10023.paperCase2PeelingRule_reduced_no_sigma_cover`. Peeling a complete clique in Case 2 can turn a `yes`-instance of `UCIVS` into a `no`-instance of `σ`-cover because inclusive vertex splitting allows overlapping cliques whose shared vertices are still needed to cover residual edges. Accordingly, the linear `4k`-vertex bound claimed via Case-2 peeling is replaced by a sound **quadratic vertex kernel (`≤ 2k² + k` vertices)** for `UCIVS` in `UCVSKernelMain.lean` (`ucivs_quadratic_vertex_kernel`, `ucivs_hasPolyKernel`).
- **Lemma 70 (`arXiv_version.tex:2039`, dense `UCED` minimum `d`-way cut lemma)**: Disproved in `Papers.arxiv_2404_10023.denseUCED_dWayCut_not_min` and `Papers.arxiv_2404_10023.denseUCED_dWayCut_lemma_refuted` (with regularity witness `Papers.arxiv_2404_10023.denseUCEDCounterGraph_degree`). On the 1000-vertex 501-regular graph formed by $K_{500} \sqcup K_{500}$ plus a 2-regular bipartite matching of 1000 cross-edges, the graph is everywhere-`(1/2)`-dense and has a `UCED` solution of cost $k = 1000$ with $d = 2$ cliques, yet every minimum 2-way cut separates a single vertex (cut size $501 < 1000$) rather than the two $K_{500}$ cliques. Theorem 69 itself remains true and is proved unconditionally and deterministically in `DenseUCEDComb.lean`, `DenseUCEDPolyTime.lean`, and `DenseUCEDMain.lean` via a direct common-neighbor recovery lemma (`dense_large_regime_complete`).

## Formalization Notes

- **Scope:** Formalization covers compiled `arXiv_version.tex` up to `\end{document}` (lines 1–2092). Material after `\end{document}` and unincluded files are excluded.
- **Refuted Intermediate Claims & Repairs:** The counterexamples in `Papers/arxiv_2404_10023/SourceNotes.lean` address Lemma 29 (`arXiv_version.tex:1211`) and Lemma 43 (`arXiv_version.tex:1483`) via `Papers.arxiv_2404_10023.paperAlgorithms1and2_refuted` and `Papers.arxiv_2404_10023.paperAlgorithms1and2_residualEdges_refuted`, the Case-2 complete-clique peeling step of Theorem 30 / Theorem 40 (`arXiv_version.tex:1264`, lines 1524–1532) via `Papers.arxiv_2404_10023.paperCase2PeelingRule_not_sigma_cover`, and Lemma 70 (`arXiv_version.tex:2039`) via `Papers.arxiv_2404_10023.denseUCED_dWayCut_not_min`, paired with the repaired unconditional proofs in `UCVSKernelMain.lean` and `DenseUCEDMain.lean`.
- **Concrete Computational Model:** All polynomial-time reductions, kernelizations, FPT algorithms, and subexponential algorithms are certified directly over deterministic multi-tape Turing machines (`Turing.MultiTapeTM.ComputableInPolyTime`, `ComputableInO`, `DecidableInTimeO`, `DecidableInExpTime`, `DecidableInSubexpTime`, `FPT`, `HasPolyKernel`, `NP`, `NPHard`, `NPComplete`) from `CslibFrontier`, with canonical binary/graph encodings `encGraphParam := encPair encGraph encNat`.
- **§1.4 Inclusive vs. Exclusive Vertex Splitting Separation:** The diamond graph $K_4 - e$ witnesses the quantitative gap between inclusive and exclusive splitting: `(graphDiamond, 2) ∈ UCIVS` (`graphDiamond_mem_UCIVS_two`), `(graphDiamond, k) ∉ UCEVS` for all `k ≤ 5` (`graphDiamond_notMem_UCEVS_of_le_five`), and `(graphDiamond, 6) ∈ UCEVS` (`graphDiamond_mem_UCEVS_six`).
- **§3 NP-Completeness (`UCIVS` & `UCEVS`):** Rather than assuming Holyer's 1981 theorem as an axiom, we prove NP-hardness of `K₃`-Edge Partition from scratch via a full polynomial-time reduction from `3-SAT-3` (`HolyerGadgets.lean` through `UCVSNPHardMain.lean`, `polyTimeReducible_ThreeSATThree_TriangleEdgePartition`, `triangleEdgePartition_npHard`), followed by reductions to `UCIVS` and `UCEVS` (`ucivs_npComplete`, `ucevs_npComplete`).
- **§5.3 `O*(1.47^k)` UCED Leaf Solver:** For `C₄`-free graphs where every edge has `P₃`-score `≤ 2`, we prove the structural dichotomy (`UCEDFPTDichotomy.lean`) and an exact polynomial-time leaf solver (`UCEDFPTLeaf.lean`, `UCEDFPTLeafSmall.lean`, `UCEDFPTLeafSolve.lean`, `UCEDFPTPolyTime.lean`) covering all component classes (cliques, small components of size `≤ 6`, max-degree-`≤ 2` components, and non-universal-vertex components), yielding the unconditional `O*(1.47^k)` bound (`uced_decidableInExpTime_147`).
- **§5.4 Deterministic Common-Neighbor Recovery for Dense `UCED`:** When $n \ge 7 q (\lfloor\sqrt{k}\rfloor + 1)$ for density $\alpha \ge 1/q$, every `UCED` solution of budget $k$ satisfies clique size $c > 6s$, cluster count $d = n/c < 2q$, high-degree set $L = \{v : \deg(v) \ge c - 1 + s\}$ of size $|L| < 2s$, and on $W = V \setminus L$ two vertices lie in the same solution clique iff $u = v$ or $|N_W(u) \cap N_W(v)| \ge 2s$ (`dense_large_regime_complete`). Enumerating $c \in [1, n]$ and $d^{|L|} < (2q)^{2s}$ assignments for $L$ (and exhaustive coloring when $n < 7qs$) yields an unconditional deterministic algorithm running in time $O((|x|+1)^e \cdot 2^{C\sqrt{k+1}\log_2(k+2)})$ (`uced_dense_subexp_algorithm`, `denseUCED_rat_decidableInTimeO`, `denseUCED_rat_decidableInSubexpTime`).

## Theorem Correspondence

| Source Reference (`arXiv_version.tex`) | Lean Declaration(s) in `Papers.arxiv_2404_10023` | Module |
| :--- | :--- | :--- |
| §1 Problem definitions (`UCVD`, `UCEE`, `UCED`, `UCEA`, `UCIVS`, `UCEVS`) | `UCVD`, `UCEE`, `UCED`, `UCEA`, `UCIVS`, `UCEVS`, `IsUniformClusterGraph`, `IsEverywhereAlphaDense` | `Basic.lean` |
| §1.4 Diamond graph separation (`UCIVS` vs `UCEVS`) | `graphDiamond_mem_UCIVS_two`, `graphDiamond_notMem_UCEVS_of_le_five`, `graphDiamond_mem_UCEVS_six` | `UCVSInNP.lean` |
| Theorem 1 (line 378): cubic vertex kernel for `UCVD` (`≤ 154k³` vertices) | `ucvd_cubic_vertex_kernel`, `ucvd_hasPolyKernel` | `UCVDKernelMain.lean` |
| Theorem 18 (line 885): `O*(2^k)` FPT algorithm for `UCVD` | `ucvd_decidableInExpTime_one`, `ucvd_mem_FPT` | `UCVDFPTMain.lean` |
| Lemmas 22 & 23 (lines 1032, 1060): exclusive splitting & `K_d`-edge partition equivalence | `ucevs_esplitting`, `ucevs_merging`, `ucevs_iff_weightedKdEdgePartition`, `UCIVS_mem_NP`, `UCEVS_mem_NP`, `kdEdgePartition_two_mul_edges` | `UCVSKernel.lean`, `UCVSInNP.lean`, `UCVSNPHard.lean` |
| Theorem 24 (line 1074): NP-completeness of `UCIVS` | `triangleEdgePartition_npHard`, `ucivs_npComplete` | `UCVSNPHardMain.lean` |
| Corollary 26 (line 1112): NP-completeness of `UCEVS` | `ucevs_npComplete` | `UCVSNPHardMain.lean` |
| Theorem 27 (line 1121): linear vertex kernel for `UCEVS` (`≤ 3k` vertices) | `ucevs_linear_vertex_kernel`, `ucevs_hasPolyKernel` | `UCVSKernelMain.lean` |
| Theorem 30 / Theorem 40 (line 1264): polynomial kernel for `UCIVS` (repaired to `≤ 2k² + k` vertices) | `ucivs_quadratic_vertex_kernel`, `ucivs_hasPolyKernel` | `UCVSKernelMain.lean` |
| Lemmas 29 & 43 (Algorithms 1–2) and Case-2 complete-clique peeling (lines 1176, 1452, 1524) | `paperAlgorithms1and2_refuted`, `paperCase2PeelingRule_refuted` | `SourceNotes.lean` |
| Theorem 44 (line 1545): quadratic vertex kernel for `UCEE` (`≤ 45k² + 10k` vertices) | `ucee_quadratic_vertex_kernel`, `ucee_hasPolyKernel` | `UCEEKernelMain.lean` |
| Theorem 56 (line 1746): linear vertex kernel for `UCED` (`≤ 6k` vertices) | `uced_linear_vertex_kernel`, `uced_hasPolyKernel` | `UCEDKernelMain.lean` |
| Theorem 61 (line 1840): linear vertex kernel for `UCEA` (`≤ 5k` vertices) | `ucea_linear_vertex_kernel`, `ucea_hasPolyKernel` | `UCEAKernelMain.lean` |
| Theorem 66 (line 1942): `O*(1.47^k)` FPT algorithm for `UCED` | `uced_decidableInExpTime_147`, `uced_mem_FPT` | `UCEDFPTMain.lean` |
| Lemma 70 (line 2039): dense `UCED` minimum `d`-way cut lemma (refuted) | `denseUCED_dWayCut_lemma_refuted` | `SourceNotes.lean` |
| Theorem 69 (line 2005): subexponential algorithm for dense `UCED` | `uced_dense_subexp_algorithm`, `denseUCED_rat_decidableInTimeO`, `denseUCED_rat_decidableInSubexpTime` | `DenseUCEDMain.lean` |
