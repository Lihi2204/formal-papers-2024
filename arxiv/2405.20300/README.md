# Kemeny's Constant and the Lemoine Point of a Simplex

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All theorems and propositions of Karel Devriendt, *Kemeny's constant and the Lemoine point of a simplex* (`arXiv:2405.20300v2`), hold as stated. Two minor intermediate formula and convention notes surfaced during formalization:

1. **Factor of $\frac{1}{2}$ in Eq. (3) in the proof of Lemma 3.2 (`arXiv:2405.20300v2`)**
   - **Source text**: In Eq. (3) in the proof of Lemma 3.2, summing over all ordered pairs $x, y \in \mathcal{X}$ writes
     $$f^T L f = \sum_x f(x) \sum_{y \neq x} L_{xy}(f(y) - f(x)) = -\sum_{x, y \in \mathcal{X}} L_{xy}(f(x) - f(y))^2.$$
   - **Formalization note**: Symmetrizing $\sum_{x, y \in \mathcal{X}} f(x) L_{xy}(f(y) - f(x))$ by swapping $x$ and $y$ (using $L_{xy} = L_{yx}$) introduces a factor of $\frac{1}{2}$:
     $$f^T L f = -\frac{1}{2} \sum_{x, y \in \mathcal{X}} L_{xy}(f(x) - f(y))^2 = \frac{1}{2} \sum_{x, y \in \mathcal{X}} \pi(x) P_{xy} (f(x) - f(y))^2.$$
   - **Lean verification**:
     - Counterexample to the unscaled equality on the paper's three-state reversible loop-free Markov chain `exampleMatrix` at $f = (1, 0, 0)$: `Papers.arxiv_2405_20300.dotProduct_laplacianMatrix_exampleMatrix_ne_neg_sum`.
     - Exact $\frac{1}{2}$-scaled identity: `Papers.arxiv_2405_20300.dotProduct_laplacianMatrix_mulVec` and `Papers.arxiv_2405_20300.dotProduct_laplacianMatrix_mulVec_eq_sum_stationaryDist`.
     - Because $\frac{1}{2} > 0$, positive semidefiniteness of $L$, the constant-vector kernel characterization, and the statement of Lemma 3.2 hold unchanged.

2. **Affine facet hyperplane vs. compact convex facet hull for exterior points in Lemma 4.1 (`arXiv:2405.20300v2`)**
   - **Source text**: Section 3 defines a facet of a simplex $S$ as the convex hull of $d$ vertices (`facetHull`), while Lemma 4.1 (citing Fiedler, *Matrices and Graphs in Geometry*, Cor. 1.4.14) states that the distance from a point with barycentric coordinates $\hat{p}$ to the facet $S_{\mathcal{X} \setminus x}$ opposite $x$ equals $|\hat{p}(x)/\sqrt{\pi(x)}|$, and the proof of Proposition 4.3 applies this formula to an arbitrary point $p \in \mathbb{R}^{|\mathcal{X}| - 1}$.
   - **Formalization note**: Fiedler's Corollary 1.4.14 measures perpendicular distance to the $(d-1)$-dimensional affine hyperplane spanned by the opposite vertices (`facetHyperplane`). Because the transition probabilities satisfy $P_{xx} = 0$, $P_{xw} \ge 0$, and $\sum_w P_{xw} = 1$, the orthogonal projection of each vertex $v_x$ onto its opposite facet hyperplane is $\sum_w P_{xw} v_w \in S_{\mathcal{X} \setminus x}$, so the distance to the compact convex facet `facetHull` agrees with $|\hat{p}(x)/\sqrt{\pi(x)}|$ for every point $p$ inside the closed simplex $S$. For points $p \in \mathbb{R}^{|\mathcal{X}| - 1} \setminus S$ outside the simplex (such as a point on the affine hyperplane with $\hat{p}(x) = 0$ lying outside the convex hull of the remaining vertices), the distance to the compact convex facet is strictly positive while $|\hat{p}(x)/\sqrt{\pi(x)}| = 0$.
   - **Lean verification**:
     - Exterior witness on the commute-time simplex `exampleSimplex` of `exampleMatrix` at $\hat{p} = (0, 2, -1)$: `Papers.arxiv_2405_20300.exists_point_infDist_facetHull_ne_abs_div_sqrt_stationaryDist`.
     - Exact formula on all of $\mathbb{R}^{|\mathcal{X}| - 1}$ for the affine facet hyperplane: `Papers.arxiv_2405_20300.infDist_facetHyperplane_eq_abs_div_sqrt_stationaryDist`.
     - Exact formula on the closed simplex `simplexHull` for the convex facet hull: `Papers.arxiv_2405_20300.infDist_facetHull_eq_abs_div_sqrt_stationaryDist_of_mem_simplexHull`.
     - Because `facetHull b x ⊆ facetHyperplane b x` and the Lemoine point $\ell$ lies in the interior of `simplexHull b`, Proposition 4.3 (unique global minimization of total squared distance to the facets over all of $\mathbb{R}^{|\mathcal{X}| - 1}$ at $\hat{\ell} = \pi$ with minimum value $1$) holds unconditionally for both `facetHyperplane` and `facetHull` (`Papers.arxiv_2405_20300.sum_infDist_facetHyperplane_sq_eq_one_iff` and `Papers.arxiv_2405_20300.existsUnique_min_sum_infDist_facetHull_sq`).

## Source & Attribution

- **Title**: *Kemeny's constant and the Lemoine point of a simplex*
- **Author(s)**: Karel Devriendt
- **Copyright**: Copyright © 2024 Karel Devriendt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.20300 (`arXiv:2405.20300v2`, updated 2024-10-16); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, lemmas, propositions, theorems, and examples of Karel Devriendt, *Kemeny's constant and the Lemoine point of a simplex* (`arXiv:2405.20300v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No external megatheorems or unproven conditional hypotheses are assumed, and all paper-specific declarations reside inside `namespace Papers.arxiv_2405_20300`.

For finite, irreducible, aperiodic, reversible, loop-free discrete-time Markov chains on a finite state space $\mathcal{X}$, the formalization establishes:

1. **Markov chains, Kemeny's constant, and commute times**: path-space expected hitting times $h_{xy}$, symmetry and positivity of commute times $c_{xy} = h_{xy} + h_{yx}$, uniqueness and ergodic convergence $\pi_0 P^n \to \pi$ of the stationary distribution $\pi$, constancy of $K_x = \sum_{y \in \mathcal{X}} \pi(y) h_{xy}$ across starting states $x$, and the commute-time formula $K = \frac{1}{2} \sum_{x, y \in \mathcal{X}} \pi(x)\pi(y) c_{xy}$.
2. **Laplacian Moore–Penrose factorization and commute-time simplex**: positive semidefiniteness and constant-vector kernel of the random-walk Laplacian $L_{xx} = \pi(x)$, $L_{xy} = -\pi(x) P_{xy}$ ($x \neq y$), spectral Gram factorization $L^\dagger = V^T V$ of its Moore–Penrose pseudoinverse with $V 1 = 0$ and affinely independent columns in $\mathbb{R}^{|\mathcal{X}| - 1}$, the Laplacian hitting-time system $L h_x = \pi - \delta_x$, and the $(|\mathcal{X}| - 1)$-dimensional Euclidean simplex $S$ whose squared edge lengths equal the commute times $c_{xy}$.
3. **Circumcenter, Lemoine point, and geometric Kemeny formula**: barycentric coordinates $\hat{p}$, opposite-facet altitude $1/\sqrt{\pi(x)}$ and point-to-facet distance $|\hat{p}(x)/\sqrt{\pi(x)}|$, squared Euclidean distance as the quadratic form $-\frac{1}{2}\sum_{x, y} c_{xy}(\hat{a}_x - \hat{b}_x)(\hat{a}_y - \hat{b}_y)$, circumcenter coordinate equations $\sum_y c_{xy} \hat{\gamma}(y) = 2 R^2$, identification of the geometric Lemoine point $\ell$ (minimizing total squared distance to the facets of $S$) with barycentric coordinates $\hat{\ell} = \pi$, and the main identity
   $$K = R^2 - \|\gamma - \ell\|_2^2.$$
4. **Concrete three-state triangle and graph random walks**: exact rational and decimal verification of the three-state chain from Section 1 ($\pi = (4/10, 3/10, 3/10)$, $c_{01} = c_{02} = 15/4$, $c_{12} = 5$, $\hat{\gamma} = (1/4, 3/8, 3/8)$, $R^2 = 45/32 \approx 1.1859^2$, $\|\gamma - \ell\|_2^2 = 9/160 \approx 0.2372^2$, $K = 27/20 = 1.35$), plus specialization to simple random walks on finite connected non-bipartite undirected graphs.

## Section-to-Module Mapping

| Source section (`arXiv:2405.20300v2`) | Module | Principal Lean declarations (`Papers.arxiv_2405_20300`) |
|:--- |:--- |:--- |
| Section 1: Introduction, Theorem A, three-state example, and random walks on graphs | `MarkovLaplacian.lean`, `LemoineKemeny.lean` | `kemenyConstant_eq_circumradius_sq_sub_norm_circumcenter_sub_lemoine_sq`, `kemenyConstant_eq_markovSimplexBasis`, `kemenyConstant_eq_simplex_circumradius_sq_sub_norm_sq`, `exampleMatrix`, `exampleSimplex`, `kemenyConstant_exampleMatrix_geometric`, `simpleGraphWalkMatrix`, `kemenyConstant_simpleGraphWalkMatrix` |
| Section 2: Markov chains, Kemeny's constant, and commute times | `MarkovLaplacian.lean` | `hittingTime`, `commuteTime`, `stationaryDist`, `tendsto_vecMul_pow_stationaryDist`, `kemenyConstantAt`, `kemenyConstant`, `kemenyConstantAt_eq_kemenyConstant`, `kemenyConstant_eq_half_sum_commuteTime`, `IsLoopFree`, `IsReversibleChain`, `three_le_card_of_assumptions` |
| Section 3: The simplex associated with a Markov chain | `MarkovLaplacian.lean` | `laplacianMatrix`, `dotProduct_laplacianMatrix_mulVec`, `posSemidef_laplacianMatrix`, `laplacianMatrix_mulVec_eq_zero_iff_const`, `laplacianPinv`, `laplacianFactorMatrix`, `exists_laplacianPinv_factorization`, `laplacianMatrix_mulVec_hittingTime`, `commuteTime_eq_laplacianPinv_diag_sub`, `markovSimplexBasis`, `exists_commuteTime_affineBasis`, `exists_commuteTime_simplex` |
| Section 4: Special points in the simplex and Kemeny's constant | `SimplexCenters.lean`, `LemoineKemeny.lean` | `baryCoords`, `basisCircumcenter`, `basisCircumradius`, `basisLemoinePoint`, `simplexToAffineBasis`, `simplexLemoinePoint`, `infDist_facetHyperplane_eq_abs_div_sqrt_stationaryDist`, `infDist_facetHull_eq_abs_div_sqrt_stationaryDist_of_mem_simplexHull`, `dist_sq_eq_neg_half_sum_commuteTime`, `eq_baryCoords_basisCircumcenter_iff_sum_commuteTime`, `baryCoords_basisLemoinePoint_eq_stationaryDist`, `existsUnique_min_sum_infDist_facetHull_sq` |
