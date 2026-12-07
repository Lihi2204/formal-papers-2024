# Fractional Chromatic Number vs. Hall Ratio (`arXiv:2411.16465v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Raphael Steiner's paper *Fractional chromatic number vs. Hall ratio*
(`arXiv:2411.16465v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) and zero `sorry`s.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Raphael Steiner,
*Fractional chromatic number vs. Hall ratio* (`arXiv:2411.16465v1`).

### 1. Edge-Probability Index Direction in Construction 2.1

- **Source location**: `arXiv:2411.16465v1`, Section 2, Construction 2.1, `main.tex`, lines 164–166:
  > "All the sets $B_1,\ldots,B_k$ are independent in $G_{\mathcal{B}}$, and for every pair of
  > vertices $u\in B_i, v\in B_j$ with $i>j$, the edge $uv$ is included in $G_{\mathcal{B}}$
  > independently with probability $1/|B_j|$."
- **Note**: Because the blocks are ordered with $|B_1| \ge \dots \ge |B_k|$, the condition
  $i > j$ makes $|B_j|$ the *larger* of the two block sizes ($1 / |B_j| = 1 / |B_{\min(i, j)}|$),
  whereas every proof in the paper uses edge probability $1 / |B_{\max(i, j)}|$ (for instance,
  $i < j \mapsto 1 / |B_j|$ in the proof of Lemma 2.2 on line 185, and $\ell < \ell' \mapsto
  1 / |B_{\ell'}|$ in the proof of Claim 4.2(2) on line 315). Under the literal $i > j \mapsto
  1 / |B_j|$ probability law, choosing rapidly decreasing block sizes (such as $|B_i| =
  100^{3^{101 - i}}$ for $k = 100$) yields a random graph with no vertex having two neighbors in
  later blocks—and hence a $2$-colorable graph with $\chi_f(G_{\mathcal{B}}) \le 2$—with
  probability at least $1/2$, violating the upper bound $(1 + k^{-\log k})^k - 1 < 2 \cdot
  10^{-6}$ of Lemma 2.2.
- **Lean counterexample & repaired formalization**:
  - `Papers.arxiv_2411_16465.blockRandomMeasureLiteral` in
    `Papers/arxiv_2411_16465/RandomBlockGraph.lean` formalizes the literal
    $i > j \mapsto 1 / |B_j|$ probability measure, and
    `Papers.arxiv_2411_16465.exists_counterexample_blockRandomMeasureLiteral` proves that at
    $k = 100$ there exist pairwise disjoint blocks $B_0, \dots, B_{99}$ in $\mathbb{N}$ with
    $|B_0| \ge \dots \ge |B_{99}| \ge 100$ for which
    $\mathbb{P}[\chi_f(G_{\mathcal{B}}) \le 100 / (10 \log 100)] >
    (1 + 100^{-\log 100})^{100} - 1$.
  - `Papers.arxiv_2411_16465.blockRandomMeasure` formalizes the intended $1 / |B_{\max(i, j)}|$
    edge probability law used in the paper's proofs, under which Lemma 2.2
    (`Papers.arxiv_2411_16465.blockRandomMeasure_fractionalChromaticNumber_le`) and all subsequent
    results hold unconditionally.

## Source & Attribution

- **Title**: Fractional chromatic number vs. Hall ratio
- **Author**: Raphael Steiner
- **Copyright**: Copyright © 2024 Raphael Steiner (retained under the Creative Commons Attribution
  4.0 International License)
- **Source preprint**: [https://arxiv.org/abs/2411.16465](https://arxiv.org/abs/2411.16465)
  (`arXiv:2411.16465v1`)
- **Published version**: *Combinatorica* (2025), DOI
  [https://doi.org/10.1007/s00493-025-00164-0](https://doi.org/10.1007/s00493-025-00164-0)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of warranties**: Provided without warranties of any kind, as set out in Section 5
  of the Creative Commons Attribution 4.0 International Public License.
- **Modification / adaptation notice**: The Lean 4 modules in `Papers/arxiv_2411_16465.lean` and
  `Papers/arxiv_2411_16465/` as well as `README.md` are an AI-generated Lean 4
  formalization adapted from the source preprint `arXiv:2411.16465v1`.
- **Non-endorsement notice**: No endorsement of this formalization by Raphael Steiner or the
  licensor is implied.

## Scope & Overview

This formalization covers the entire compiled content of `arXiv:2411.16465v1` (`main.tex`):

1. **Unbalanced block random graph model & fractional chromatic number lower bound (Section 2)**:
   Given pairwise disjoint finite vertex blocks $B_0, \dots, B_{k-1}$ with
   $|B_0| \ge \dots \ge |B_{k-1}|$, `Papers.arxiv_2411_16465.blockRandomMeasure` constructs the
   random simple graph $G_{\mathcal{B}}$ on $\bigcup_{i=0}^{k-1} B_i$ in which each block $B_i$ is
   independent and cross-block pairs $\{u, v\}$ ($u \in B_i, v \in B_j, i \ne j$) appear
   independently with probability $1 / |B_{\max(i, j)}|$. Lemma 2.2 proves
   $\mathbb{P}[\chi_f(G_{\mathcal{B}}) \le k / (10 \log k)] \le (1 + k^{-\log k})^k - 1 =
   O(k^{1 - \log k})$ for $k \ge 3$ and $|B_{k-1}| \ge k$.
2. **Maximum fractional-to-Hall ratio & Problem 1.2 (Section 3 & Theorem 1.3)**:
   Taking $k(n) = \lfloor \log_3(n)/2 \rfloor$ and $|B_i| = \lfloor n / 3^{i+1} \rfloor$, Claim 3.2
   and Lemma 3.1 combine a union bound over short consecutive block unions with the Caro–Wei
   independence bound to show $\mathbb{P}[\rho(G_{\mathcal{B}}) \le 300(\log \log n)^2] > 1/3$ for
   large $n$. Padding with isolated vertices yields Theorem 1.3: $n$-vertex graphs with
   $\chi_f(G) \ge \log n / (300 \log \log n)$ and $\rho(G) \le 300 (\log \log n)^2$, proving
   $g(n) = \Omega(\log n / (\log \log n)^3)$ and $\lim_{n \to \infty} \log g(n) / \log \log n = 1$.
3. **Constant Hall ratio, subgraph degree weights & Problem 1.4 (Section 4 & Theorems 1.5, 1.1)**:
   Taking $k(n) = \lfloor \frac{1}{3}\log_4(\log n) \rfloor$, $\varepsilon(n) = 1 / \sqrt{\log n}$,
   and $|B_i| = \lfloor n^{1 - 4^{i+1}\varepsilon(n)} \rfloor$, Claim 4.2 and Lemma 4.1 use
   $2$-degeneracy and $4$-coloring to show that for every $\delta > 0$, with probability tending to
   $1$, $\rho(G_{\mathcal{B}}) \le 4 + \delta$ and $\alpha(G_{\mathcal{B}}, \mathrm{deg}_H) \ge
   |E(H)| / (4 + \delta)$ for every subgraph $H \subseteq G_{\mathcal{B}}$. Padding with isolated
   vertices establishes Theorem 1.5, resolves Problem 1.4 (Problem 5 in Dvořák, Ossona de Mendez,
   and Wu) with $c = 5$, and deduces Theorem 1.1 ($\chi_f(G) \ge C$ with $\rho(G) \le 18$).

## Section-to-Module Map

| Paper Reference (`arXiv:2411.16465v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1, Theorem 1.1 | `Papers.arxiv_2411_16465.DegreeWeightBound` | `Papers.arxiv_2411_16465.exists_graph_fractionalChromaticNumber_ge_and_hallRatio_le_eighteen` |
| Section 1, Problem 1.2 | `Papers.arxiv_2411_16465.HallRatioGrowth` | `Papers.arxiv_2411_16465.maxFractionalHallRatio`, `Papers.arxiv_2411_16465.div_hallRatio_le_maxFractionalHallRatio`, `Papers.arxiv_2411_16465.maxFractionalHallRatio_le_one_add_log` |
| Section 1, Theorem 1.3 | `Papers.arxiv_2411_16465.HallRatioGrowth` | `Papers.arxiv_2411_16465.exists_graph_fractionalChromaticNumber_ge_and_hallRatio_le`, `Papers.arxiv_2411_16465.exists_const_mul_log_div_cube_log_log_le_maxFractionalHallRatio`, `Papers.arxiv_2411_16465.tendsto_log_maxFractionalHallRatio_div_log_log` |
| Section 1, Problem 1.4 | `Papers.arxiv_2411_16465.DegreeWeightBound` | `Papers.arxiv_2411_16465.DvorakDegreeWeightProblem`, `Papers.arxiv_2411_16465.dvorakDegreeWeightProblem` |
| Section 1, Theorem 1.5 | `Papers.arxiv_2411_16465.DegreeWeightBound` | `Papers.arxiv_2411_16465.exists_graph_fractionalChromaticNumber_hallRatio_degWeight` |
| Section 2, Construction 2.1 | `Papers.arxiv_2411_16465.RandomBlockGraph` | `Papers.arxiv_2411_16465.blockUnion`, `Papers.arxiv_2411_16465.blockIndex`, `Papers.arxiv_2411_16465.blockEdgeProb`, `Papers.arxiv_2411_16465.blockRandomMeasure` |
| Section 2, Lemma 2.2 | `Papers.arxiv_2411_16465.RandomBlockGraph` | `Papers.arxiv_2411_16465.blockRandomMeasure_fractionalChromaticNumber_le`, `Papers.arxiv_2411_16465.isBigO_blockRandom_error`, `Papers.arxiv_2411_16465.tendsto_blockRandomMeasure_fractionalChromaticNumber_gt` |
| Section 3, Claim 3.2 | `Papers.arxiv_2411_16465.HallRatioGrowth` | `Papers.arxiv_2411_16465.HasSecThreeSparsity`, `Papers.arxiv_2411_16465.eventually_lt_blockRandomMeasure_hasSecThreeSparsity` |
| Section 3, Lemma 3.1 | `Papers.arxiv_2411_16465.HallRatioGrowth` | `Papers.arxiv_2411_16465.hallRatio_le_of_hasSecThreeSparsity`, `Papers.arxiv_2411_16465.eventually_lt_blockRandomMeasure_hallRatio_le` |
| Section 4, Claim 4.2 | `Papers.arxiv_2411_16465.BlockSparsity` | `Papers.arxiv_2411_16465.HasSecFourSparsity`, `Papers.arxiv_2411_16465.tendsto_blockRandomMeasure_hasSecFourSparsity` |
| Section 4, Lemma 4.1 | `Papers.arxiv_2411_16465.DegreeWeightBound` | `Papers.arxiv_2411_16465.hallRatio_and_degWeight_of_hasSecFourSparsity`, `Papers.arxiv_2411_16465.tendsto_blockRandomMeasure_hallRatio_and_degWeight` |
