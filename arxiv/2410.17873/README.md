# Solving the $n$-Queens Problem in Higher Dimensions (`arXiv:2410.17873v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tim Kunt, *Solving the n-Queens Problem in Higher Dimensions* (`arXiv:2410.17873v1`). All declarations live in `namespace Papers.arxiv_2410_17873` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or `megatheorem`s.

## Scope

This formalization covers every compiled mathematical definition, integer programming model, valid-inequality family, and analytical remark in `main.tex` (`arXiv:2410.17873v1`):

- **Section 1 (Problem Definition)**: The $(n, d)$-board, queen attack relation and simple graph (bridged to `Combinatorics.Chessboard.queenGraph` at $d = 2$), Problem 1 ($(n, d)$-queens), Problem 2 (partial $(n, d)$-queens), and the maximum partial solution size $|Q_{\max}(n, d)|$ via `SimpleGraph.indepNum`.
- **Section 2.1 (Base Model)**: Canonical attack directions with exact count $(3^d - 1)/2$, attack lines $L_h$, the Base LP relaxation polyhedron `baseLPPolyhedron`, integer feasible set `baseIPFeasible`, and integer hull `baseIPHull` (via `integerHull`), together with the exact correspondence between binary IP solutions and mutually non-attacking queen sets.
- **Section 2.2 (Strengthening the IP)**:
  - **Subsolution inequalities** (Eq. (2)): validity over `baseIPHull n d` for every $m^d$-subcube $S \in S^{n,d}_m$.
  - **Layer inequalities** (Eq. (3)): validity over `baseIPHull n (d + 1)` for every $(n, d)$-layer $L \in L^{n,d+1}$, recursive multi-layer inequalities, and the upper bound $|Q_{\max}(n, d)| \le |Q_{\max}(n, d - k)| \cdot n^k$ (plus $|Q_{\max}(n, d)| \le n^{d-1}$).
  - **Cube and star cliques** (Eqs. (4)–(7)): $2^d$-vertex hypercube cliques for $h \ge 1$, $(2^d + 1)$-vertex centered hypercube cliques for even $h \ge 2$, $(2d + 1)$-vertex cross-polytope ("star") cliques for $h \ge 1$ (under the corrected lower bound $1 \le s_i - h$; see `## Formalization Notes`), strict LP relaxation cuts against the fractional Base LP feasible point $x_s = 1/n$, and Figure 1 $(9, 3)$-board checks.
- **Section 3 (Analytical Remarks and Small/Full-Solution Instances)**: Base LP upper bound $n^{d-1}$ and infeasibility of $n^{d-1} + 1$, exact small-board values $|Q_{\max}(1, d)| = 1$ and $|Q_{\max}(2, d)| = 1$, the Van Rees (1981) / Klarner (1979) full-solution construction for $\gcd(n, (2^d - 1)!) = 1$ cited on `main.tex:316`, and the resulting exact values $|Q_{\max}(11, 3)| = 121$, $|Q_{\max}(13, 3)| = 169$ and Base LP infeasibility of $|Q_{\max}| + 1$.
- **Computational Benchmarks**: Section 3's Gurobi 9.5.2 runtime comparisons (Tables 1–3) and solver-computed optimal values for larger non-coprime instances $(n, d)$ are empirical computational benchmarks rather than analytical proofs and are not formalized.

## Module Map

- [`Papers/arxiv-2410.17873.lean`](Papers/arxiv_2410_17873/): top-level umbrella re-exporting all submodules.
- [`Papers/arxiv-2410.17873/Board.lean`](Papers/arxiv_2410_17873/Board.lean): `Queen`, `attacks`, `queenGraph`, `queenGraphTwoIso`, `IsNonAttacking`, `IsQueenSolution`, `IsPartialSolution`, `maxPartialSize`, `AttackDirection`, `card_attackDirection`, `attackLine`, `attackLines`, `attacks_iff_exists_attackLine`.
- [`Papers/arxiv-2410.17873/IPFormulation.lean`](Papers/arxiv_2410_17873/IPFormulation.lean): `baseLPPolyhedron`, `baseIPFeasible`, `baseIPHull`, `mem_baseIPFeasible_iff`, `baseIP_sum_le_maxPartialSize`, `exists_baseIP_sum_eq_maxPartialSize`, `clique_ineq_valid`, `subsolution_ineq_valid`, `layer_ineq_valid`, `multiLayer_ineq_valid`, `maxPartialSize_le_sub_mul_pow`, `maxPartialSize_le_pow_pred`, `baseLP_sum_le_pow_pred`, `baseLP_infeasible_succ_pow_pred`, `uniform_mem_baseLPPolyhedron`.
- [`Papers/arxiv-2410.17873/Cliques.lean`](Papers/arxiv_2410_17873/Cliques.lean): `isClique_cubeVertices`, `cube_clique_ineq_valid`, `isClique_centeredCubeVertices`, `centered_cube_clique_ineq_valid`, `isClique_starVertices`, `star_clique_ineq_valid`, `star_literal_bound_empty`, `star_literal_bound_h_zero_counterexample`, `cube_clique_cuts_uniform_baseLP`, `centered_cube_clique_cuts_uniform_baseLP`, `star_clique_cuts_uniform_baseLP`, `fig1_centered_cube_9_3`, `fig1_star_9_3`.
- [`Papers/arxiv-2410.17873/FullSolutions.lean`](Papers/arxiv_2410_17873/FullSolutions.lean): `maxPartialSize_one`, `maxPartialSize_two`, `vanRees_exists_queenSolution`, `maxPartialSize_eq_pow_pred_of_coprime`, `maxPartialSize_11_3`, `maxPartialSize_13_3`, `baseLP_infeasible_122_11_3`, `baseLP_infeasible_170_13_3`.
- [Formalization Notes](#formalization-notes): typographical discrepancy noted in `main.tex:238`.

## Formalization Notes

This section records minor mathematical discrepancies identified in the compiled LaTeX source `main.tex` of Tim Kunt, *Solving the n-Queens Problem in Higher Dimensions* (`arXiv:2410.17873v1`).

### 1. Star-clique lower bound (`main.tex:238`, Section 2.2.3)

- **Compiled statement**: In the paragraph introducing the star (cross-polytope) clique inequality (Eq. (7)), the coordinate admissibility condition is written as "$s_i + h \leq n$ and $s_i - h \geq n$ for all $i \leq d$".
- **Note**: For any square $s = (s_1, \dots, s_d)$ on the $(n, d)$-board ($1 \le s_i \le n$) and any positive step size $h \ge 1$ in dimension $d \ge 1$, the bound $s_i - h \ge n$ is impossible since $s_i - h \le n - 1 < n$ (`Papers.arxiv_2410_17873.star_literal_bound_empty`, proved under standard Lean axioms). Moreover, if $h = 0$ is permitted alongside the literal condition $s_i + h \le n$ and $s_i - h \ge n$, then the corner $s = (n, \dots, n)$ satisfies both inequalities while the singleton feasible integer solution $x = \mathbf{1}_{\{s\}}$ evaluates the left-hand side of Eq. (7) to $2d + 1 > 1$ for every $n, d \ge 1$ (`Papers.arxiv_2410_17873.star_literal_bound_h_zero_counterexample`, proved under standard Lean axioms).
- **Formalization**: The intended lower bound ensuring that $s - h e_i$ remains on the $(n, d)$-board is $s_i - h \ge 1$ (matching Figure 1, which illustrates a star clique for $h = 3$ on the $(9, 3)$-board), together with $h \ge 1$ (as in the cube clique inequalities). Under $1 \le h$, $s_i + h \le n$, and $1 \le s_i - h$, `Papers.arxiv_2410_17873.star_clique_ineq_valid` establishes Eq. (7) for every point in `baseIPHull n d`, and `Papers.arxiv_2410_17873.fig1_star_9_3` verifies non-vacuity on the $(9, 3)$-board.

## Source & Attribution

- **Title**: *Solving the n-Queens Problem in Higher Dimensions*
- **Author(s)**: Tim Kunt
- **Copyright**: Copyright © 2024 Tim Kunt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.17873 (`arXiv:2410.17873v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
