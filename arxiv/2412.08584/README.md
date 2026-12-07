# Efficient search of a minimum tree on points in a space with the $l_1$-norm (`arXiv:2412.08584`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of K. V. Kaymakov and D. S. Malyshev, *"Efficient search of a minimum tree on points in a space with the $l_1$-norm"* (original source language: Russian, *"Эффективный поиск минимального дерева на точках пространства в $l_1$-норме"*). All definitions, algorithms, correctness proofs, and complexity bounds are proved unconditionally under standard Lean axioms inside `namespace Papers.arxiv_2412_08584`.

## Source & Attribution

- **Title**: *Efficient search of a minimum tree on points in a space with the $l_1$-norm*
- **Author(s)**: K. V. Kaymakov, D. S. Malyshev
- **Copyright**: Copyright © 2024 K. V. Kaymakov, D. S. Malyshev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.08584 (`arXiv:2412.08584v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Source-to-Lean Correspondence

The source paper is written in Russian (`main.tex`, 499 lines) and contains two numbered formal statements (`Теорема 1` and `Лемма 3.1`) plus the supporting geometric constructions and algorithm analysis in Sections 2–3:

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2412_08584.*`) | Summary |
| :--- | :--- | :--- |
| **Лемма 3.1** (`\label{l1}`, `main.tex:170–181`) | `l1_dist_le_of_mem_orthant_of_alphaLE` (`Defs.lean`) | Monotonicity of $l_1$-distance along $\preceq_\alpha$ within the orthant $Ort_{d,\alpha}(s)$ |
| **Теорема 1** (`\label{t1}`, `main.tex:110–113`) | `theorem_1_l1_mst`, `theorem_1_l1_mst_isBigO` (`MainTheorem.lean`) | For every fixed $d \ge 2$, computes an $l_1$-MST of any set of $n \ge 1$ distinct points in $\mathbb{R}^d$ in time $O(n \cdot \log^{d-1} n)$ |
| Yao's cone cover $\Upsilon_d(s)$ (§2, `main.tex:132–151`) | `yaoCone`, `exists_mem_yaoCone`, `yaoCone_hasStrictProximity`, `mem_yaoCone_neg_iff` (`ConeCover.lean`) | Centrally symmetric $d$-simplicial cone cover of $\mathbb{R}^d$ with strict $l_1$-proximity via iterated barycentric subdivision |
| Yao's MST supergraph theorem (§2, `main.tex:130`) | `yao_supergraph_contains_isMST`, `isMST_top_of_bottleneck_walk` (`MainTheorem.lean`) | Any nearest-neighbor graph over a strict-proximity cone cover contains an $l_1$-MST of the complete graph |
| Dynamic orthogonal search (§3.2, `main.tex:187–215`) | `DomTree1` (`DomTreeBase.lean`), `DomTree` (`DomTree.lean`) | Static-skeleton $(d-1)$-level deletions-only dominance tree with $O(n \log^{d-1} n)$ build, $O(\log^{d-1} n + K \log n)$ reporting, and $O(\log^{d-1} n)$ deletion |
| Steps 0–1 sweeping algorithm (§3.3–3.4, `main.tex:216–271`) | `sweepAllConesTime`, `sweepAllCones_time_le`, `sweepAllCones_length_le`, `sweepAllCones_bottleneck_walk` (`Sweep.lean`) | Sweeping-hyperplane sparse supergraph construction in time $O_d(n \log^{d-1} n)$ with $O_d(n)$ edges |
| Step 2 sparse MST extraction (§3.3, `main.tex:250`) | `sparseMSTTime`, `sparseMSTTime_isMST`, `sparseMSTTime_time_le` (`MainTheorem.lean`) | Merge-sort + Kruskal cycle-filtering over concrete `UnionFind.run` in time $O_d(n \log n)$ |

## Architecture & Upstream Reuse

All time bounds are proved explicitly in the `TimeM ℕ` cost monad (`Cslib.Algorithms.Lean.TimeM`) without axiomatizing external data-structure theorems:

- **Canonical carriers & upstream libraries**:
  - `Point d := PiLp 1 (fun _ : Fin d => ℝ)` from `Mathlib.Analysis.Normed.Lp.PiLp` for $(\mathbb{R}^d, \|\cdot\|_1)$.
  - `SimpleGraph.IsSpanningTree`, `SimpleGraph.edgeWeightSum`, `SimpleGraph.IsMST`, and `SimpleGraph.IsSpanningTree.swap_edge` from `CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree`.
  - `Cslib.Algorithms.Lean.TimeM` for explicit operation counting.
  - `WeightedEdge`, `kruskalScan`, `kruskalClient`, `toSimpleGraph`, `totalWeight_kruskalScan_le`, and `IsAcyclic.sum_edgeFinset_toSimpleGraph` from `CslibFrontier.Algorithms.Lean.Kruskal.{Basic,SimpleGraph}`.
  - `UnionFind.init`, `UnionFind.run`, and `UnionFind.run_correct` from `CslibFrontier.DataStructure.DisjointSet.UnionFind`.
- **Algorithmic structure**:
  - **Cone cover (`ConeCover.lean`)**: Subdivides the standard $(d-1)$-simplex via $d$ rounds of full barycentric subdivision into $(d!)^d$ simplicial cones per orthant ($2^d (d!)^d$ total), giving $l_1$-diameter shrinkage $2((d-1)/d)^d \le 2e^{-1} < 1$ and strict $l_1$-proximity for every $d \ge 2$.
  - **Deletions-only dominance tree (`DomTreeBase.lean`, `DomTree.lean`)**: Step 1.3 only queries one-sided orthogonal dominance regions $x'_j \ge s'_j$ (`∀ j`) and deletes each reported point at most once per cone. A static-skeleton $(d-1)$-level range tree whose 2D base level maintains subtree maxima on the last coordinate achieves $O(n \log^{d-1} n)$ preprocessing, $O(\log^{d-1} n + K \log n)$ duplicate-free reporting, and $O(\log^{d-1} n)$ single-point deletion.
  - **Correctness (`Sweep.lean`, `MainTheorem.lean`)**: Strong induction on pairwise $l_1$-distances combining **Lemma 3.1** and strict $l_1$-proximity establishes that every pair of points in an injective set $P : \mathrm{Fin}\, n \to \mathrm{Point}\, d$ ($n \ge 1$) is joined by a bottleneck walk in the sparse graph (`sweepAllCones_bottleneck_walk`), which implies that every MST of the sparse graph is an MST of `(⊤, l1Weight P)`.
  - **Witnesses (`MainTheorem.lean`)**: Includes non-degenerate concrete witnesses for Theorem 1 (`witness_theorem_1_samplePoints2D`), Lemma 3.1 (`witness_lemma_3_1_positive_quadrant`), and the necessity of orthant subdivision (`witness_orthant_not_hasProximity`).

## Modules

- `Papers/arxiv_2412_08584.lean`: Top-level export module.
- `Papers/arxiv_2412_08584/Defs.lean`: Core $l_1$-geometry definitions and Lemma 3.1.
- `Papers/arxiv_2412_08584/ConeCover.lean`: Iterated barycentric subdivision and strict $l_1$-proximity cone cover.
- `Papers/arxiv_2412_08584/MergeSortTime.lean`: Full-cost `TimeM ℕ` merge sort.
- `Papers/arxiv_2412_08584/DomTreeBase.lean`: 2D deletions-only dominance tree (`DomTree1`).
- `Papers/arxiv_2412_08584/DomTree.lean`: General $(d-1)$-dimensional deletions-only dominance tree (`DomTree`).
- `Papers/arxiv_2412_08584/Sweep.lean`: Steps 0–1 sweeping algorithm, time/size bounds, and bottleneck-walk theorem.
- `Papers/arxiv_2412_08584/MainTheorem.lean`: MST supergraph theorems, Step 2 Kruskal + UnionFind, Theorem 1, and concrete witnesses.
