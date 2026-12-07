# Bipartite and Euclidean Gallai–Ramsey Theory (`arXiv:2410.07634v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following boundary hypotheses and statement discrepancies were noted while formalizing
`arXiv:2410.07634v1` (*Bipartite and Euclidean Gallai-Ramsey Theory* by Isabel McGuigan and
Katherine Pan). None affects the validity of the main theorems once standard non-degeneracy
conditions are made explicit.

1. **Strictness and $(n - t + 1)$ factor in the cited Zarankiewicz bound (`\label{lem:zarankiewicz}`, `graphnumbers.tex:7-10`)**:
   - *Preprint statement*: For positive integers $m, n, s, t$,
     $z(m, n; s, t) < (s - 1)^{1/t} (n - t + 1) m^{1 - 1/t} + (t - 1) m$.
   - *Discrepancy*: Equality holds whenever $n = t - 1 \ge 1$ and $s \ge 1$ (since $K_{m, t - 1}$ is
     $K_{s, t}$-free with $m(t - 1)$ edges while $(n - t + 1) = 0$), and even for $n \ge t$ at
     $(m, n, s, t) \in \{(1, 2, 2, 2)\} \cup \{(m, 1, 2, 2) \mid m \in \{1, 2, 3\}\}$; moreover,
     when $n < t - 1$ and $s \ge 3$ (e.g. $(m, n, s, t) = (1, 1, 5, 3)$), $(n - t + 1) < 0$ makes
     even the non-strict inequality with $(n - t + 1)$ fail ($z(1, 1; 5, 3) = 1 > 2 - 4^{1/3}$).
   - *Formalization & counterexamples*: `zarankiewicz_kst_le` in `ZarankiewiczBipartite.lean` proves
     the unconditional Kővári–Sós–Turán inequality
     $z(m, n; s, t) \le (s - 1)^{1/t} n m^{1 - 1/t} + (t - 1) m$ for all $1 \le s, t$. Compiling
     counterexamples to the printed bound are proved in `erratum_zarankiewicz_strict_lt`,
     `erratum_zarankiewicz_strict_lt_examples`, and `erratum_zarankiewicz_n_sub_t_add_one`
     (`WitnessesAndErrata.lean`).

2. **Boundary case $t = 1$ (and $s = 1$) in Lemma 2.2 (`\label{lem:size_bound}`, `graphnumbers.tex:14-17`)**:
   - *Preprint statement*: If a $K_{s, t}$-free bipartite graph $H$ on $U \sqcup V$ has at least $m$
     vertices in $U$ of degree at least $k$, then $|V| > (m / (s - 1))^{1/t} (k - t + 1)$.
   - *Discrepancy*: Division by $s - 1$ requires $s \ge 2$ (and $m \ge 1$). At $t = 1$, equality can
     hold: for $H = K_{1, 1}$ with $(m, s, t, k) = (1, 2, 1, 1)$, $H$ is $K_{2, 1}$-free and its
     left vertex has degree $1$, while $|V| = 1 = (1 / 1)^1 (1 - 1 + 1)$. For $t \ge 2$ (with
     $s \ge 2$ and $m \ge 1$), strict inequality holds because $t! \binom{|V|}{t} < |V|^t$ whenever
     $|V| \ge 1$.
   - *Formalization & counterexample*: `ZarankiewiczBipartite.lean` proves both the non-strict bound
     `size_bound_le` for $2 \le s, 1 \le t$ and the strict bound `size_bound_lt` for
     $2 \le s, 2 \le t, 1 \le m$ (handling $s = 1$ or $t = 1$ in Theorem 1.1 directly via the star
     Gallai–Ramsey theorem). The $t = 1$ counterexample is proved in
     `erratum_size_bound_strict_gt_at_t_one` (`WitnessesAndErrata.lean`).

3. **Distinctness $i \neq j$ in Lemma 2.5 (`\label{lem:adj_colors_2}`, `graphnumbers.tex:87-89`)**:
   - *Preprint statement*: In an $r$-coloring of $K_{n_1, n_2}$ with no monochromatic or rainbow
     copy of $K_{2, t}$, for any $1 \le i, j \le n_1$, at least one of $u_i$ and $u_j$ is adjacent
     to at least $\frac{n_2 - (t - 1)(r + 1)}{4(t - 1)}$ edges of the same color.
   - *Discrepancy*: The proof constructs 2-edge paths $\pi_k = u_i v_k u_j$, which requires
     $u_i \neq u_j$ (along with $t \ge 2$ and $r \ge 1$). When $i = j$, the claim fails: for
     example, at $(n_1, n_2, r, t) = (1, 1000, 100, 2)$ (or $(2, 990, 100, 2)$ with two left
     vertices where one vertex is balanced across $99$ colors and the second is monochromatic in the
     $100$-th color), the coloring has no monochromatic or rainbow $K_{2, 2}$, yet at $i = j = 0$
     every color class has size $\le 10 < \frac{n_2 - 101}{4}$. Corollary 2.6 only invokes Lemma 2.5 on pairs of distinct vertices $i \neq j$, so
     Corollary 2.6 and Theorem 1.3 are unaffected.
   - *Formalization & counterexamples*: `pair_vertex_monochromatic_degree_bound` (`SmallBipartite.lean`)
     includes `hij : i ≠ j` (with `2 ≤ t` and `1 ≤ r`), from which `at_most_one_bad_left_vertex` and
     `k2t_gallaiRamsey` follow unconditionally for `1 ≤ r, 2 ≤ t`. Compiling diagonal
     counterexamples for both $n_1 = 1$ and $n_1 = 2$ are proved in
     `erratum_adj_colors_two_diagonal` and `erratum_adj_colors_two_diagonal_two_left`
     (`WitnessesAndErrata.lean`).

4. **Lower bound $t \ge 2$ in Theorem 1.6 (`\label{thm:prism_polytope}`, `introduction.tex:74-77`)**:
   - *Preprint statement*: For $t, r \in \mathbb{N}$ and $a, b \in \mathbb{R}$, let $Q_t$ be the
     Cartesian product of a line segment of length $a$ and a $(t - 1)$-dimensional regular simplex
     of side length $b$. Then $\mathbb{E}^d \xrightarrow{r} (Q_t, Q_t)_{\mathrm{GR}}$ where
     $d = (6(t - 1) - 1)r + 3(t - 1)(r + 1) + 2(t - 1)\binom{6(t - 1)}{2} + 3$.
   - *Discrepancy*: Section 3 (`euclidean.tex:32`) derives Theorem 1.6 via Lemma 3.1 from Theorem
     1.3, which assumes $t \ge 2$. At $t = 1$, the integer expression for $d$
     simplifies to $3 - r$, which evaluates to $0$ at $r = 3$ (and becomes negative for $r \ge 4$),
     whereas $Q_1 = Q_{2, 1} \ast Q_{1, 1}$ has $2$ vertices and cannot embed congruently into the
     singleton space $\mathbb{E}^0$.
   - *Formalization & counterexample*: `euclidean_prism_polytope_gallaiRamsey`
     (`EuclideanGallaiRamsey.lean`) states Theorem 1.6 under `ht : 2 ≤ t` (for arbitrary
     `a, b : ℝ`), and `erratum_prism_polytope_at_t_one` (`WitnessesAndErrata.lean`) proves the
     compiling counterexample at $t = 1, r = 3, a = b = 1$.

## Source & Attribution

- **Title**: *Bipartite and Euclidean Gallai-Ramsey Theory*
- **Author(s)**: Isabel McGuigan, Katherine Pan
- **Copyright**: Copyright © 2024 Isabel McGuigan, Katherine Pan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.07634 (`arXiv:2410.07634v1`, submitted 2024-10-10); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, lemmas, corollaries, and theorems of
`arXiv:2410.07634v1` (Sections 1–4) in Lean 4 inside `namespace Papers.arxiv_2410_07634`. All
results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with
zero custom axioms or `megatheorem` assumptions. Minor boundary hypotheses and statement
discrepancies in the preprint are documented with compiling counterexamples in `## Formalization Notes`.

### Shared Foundations

- `PaperLib.Combinatorics.Ramsey.GallaiRamsey`: rainbow and monochromatic graph copies under
  `SimpleGraph.EdgeLabeling`, `SimpleGraph.IsGallaiRamsey`, `SimpleGraph.gallaiRamseyNumber`,
  two-branch complete-bipartite copy characterizations, and the Eroh–Oellermann star Gallai–Ramsey
  theorem.
- `PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound`: asymmetric Kővári–Sós–Turán
  upper bounds on `SimpleGraph.zarankiewicz` and $K_{s, t}$-free bipartite graphs.
- `PaperLib.Geometry.Euclidean.EuclideanRamsey`: orthogonal coordinate concatenation
  `EuclideanSpace.concat`, Cartesian products `Set.euclideanProd` of point configurations,
  intrinsic regular simplex configurations `Set.IsRegularSimplexConfig` and coordinate models
  `EuclideanSpace.regularSimplexCoord`, Euclidean Ramsey and Gallai–Ramsey arrow predicates
  (`EuclideanSpace.ArrowsRamsey`, `EuclideanSpace.IsEuclideanRamsey`,
  `EuclideanSpace.ArrowsGallaiRamsey`, `EuclideanSpace.IsEuclideanGallaiRamsey`), De Bruijn–Erdős
  compactness, the Cartesian product theorem for Euclidean Ramsey configurations, Euclidean
  Ramseyness of all regular simplices, and non-sphericity and non-Ramseyness of $l_3$.

## Module Structure & Source Correspondence

| Module | Contents & Source Correspondence |
|:--- |:--- |
| `Papers/arxiv_2410_07634/Defs.lean` | Oriented bipartite Gallai–Ramsey predicates (`HasOrientedRainbowBipartite`, `HasOrientedMonoBipartite`, `IsOrientedBipartiteGallaiRamsey`), explicit parameter formulas (`bipartiteLinearBoundConst`, `orientedBipartiteLinearConst`, `k2tLeftSize`, `k2tRightSize`, `prismDim`), and the edge-to-Euclidean coordinate map `edgeConfigMap` ($\phi_{n_1, n_2, a, b}$ in Section 3). |
| `Papers/arxiv_2410_07634/ZarankiewiczBipartite.lean` | Section 2.1: Kővári–Sós–Turán bound (`zarankiewicz_kst_le`), right-part size bounds (`size_bound_le`, `size_bound_lt`), monochromatic degree vertex counts (`adj_colors_one_card_lt`, `adj_colors_one_unoriented`), collision pair bound and union bound (`pair_same_color_card_le`, `hasOrientedRainbowBipartite_of_adj_bounds`), and linear-in-$r$ bipartite Gallai–Ramsey bounds for $K_{s, t}$ (`bipartite_gallaiRamsey_linear_const`, `exists_const_bipartite_gallaiRamsey`, `oriented_bipartite_gallaiRamsey_linear`, `exists_const_oriented_bipartite_gallaiRamsey`). |
| `Papers/arxiv_2410_07634/SmallBipartite.lean` | Section 2.2: star Gallai–Ramsey theorem (`oriented_star_gallaiRamsey`, `star_gallaiRamsey`), distinct-vertex monochromatic degree bound (`pair_vertex_monochromatic_degree_bound`), at-most-one-bad-vertex corollary (`at_most_one_bad_left_vertex`), and linear $K_{2, t}$ Gallai–Ramsey bound (`oriented_k2t_gallaiRamsey`, `k2t_gallaiRamsey`). |
| `Papers/arxiv_2410_07634/EuclideanGallaiRamsey.lean` | Section 3 & Section 4: edge-to-Euclidean translation lemma (`oriented_bipartite_to_euclidean`, `bipartite_to_euclidean_of_eq_side`), simplex-product linear bound (`euclidean_simplex_product_linear`, `euclidean_simplex_pair_linear`), simplex pair bound $\mathbb{E}^{pq + 2} \xrightarrow{r} (\Delta_p, \Delta_q)_{\mathrm{GR}}$ (`euclidean_simplex_gallaiRamsey`, `euclidean_simplex_gallaiRamsey_regularSimplexCoord`), right prismatic polytope and rectangle bounds (`euclidean_prism_polytope_gallaiRamsey`, `euclidean_rectangle_gallaiRamsey`), Cartesian product closure equivalence (`GallaiRamseyProductClosure`, `gallaiRamseyProductClosure_iff_forall_isEuclideanRamsey`, `\label{pt}` and Section 4 Theorem), and $l_3$ properties (`collinearThreeConfig_not_spherical_and_not_ramsey`). |
| `Papers/arxiv_2410_07634/WitnessesAndErrata.lean` | Concrete intended-domain non-vacuity checks, linear-in-$r$ tightness constructions on $K_{(t - 1)r, (t - 1)r}$ (`introduction.tex:51`), and compiling counterexamples for `## Formalization Notes` (`erratum_zarankiewicz_strict_lt`, `erratum_zarankiewicz_n_sub_t_add_one`, `erratum_size_bound_strict_gt_at_t_one`, `erratum_adj_colors_two_diagonal`, `erratum_adj_colors_two_diagonal_two_left`, `erratum_prism_polytope_at_t_one`). |

## Formalization Design Notes

- **Oriented vs. unoriented bipartite copies in Section 3**: Under the
  coordinate map $\phi_{n_1, n_2, a, b} : E(K_{n_1, n_2}) \to Q_{n_1, a} \ast Q_{n_2, b}$, left
  vertices map to side-length-$a$ coordinates and right vertices map to side-length-$b$ coordinates.
  Accordingly, `oriented_bipartite_to_euclidean` transfers bipartition-preserving Gallai–Ramsey
  bounds (`IsOrientedBipartiteGallaiRamsey`, proved for all Section 2 results) for arbitrary
  $a, b \in \mathbb{R}$, while `bipartite_to_euclidean_of_eq_side` transfers unoriented
  `SimpleGraph.IsGallaiRamsey` directly whenever $a = b$.
- **Both readings of Theorem 1.4**: Section 1.4 writes $Q_s$ as a
  Cartesian product and $Q_t$ as a $(t - 1)$-simplex while Section 3 (`euclidean.tex:32`) derives
  the symmetric Cartesian-product bound from Theorem 1.1 and Lemma 3.1; `EuclideanGallaiRamsey.lean`
  proves both the symmetric Cartesian-product bound (`euclidean_simplex_product_linear`) and the
  individual simplex-pair bound (`euclidean_simplex_pair_linear`).
