# Conditional Quantization for Uniform Distributions on Line Segments and Regular Polygons (`arXiv:2402.08036`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Biteng, Caguiat, Dominguez, and Roychowdhury, *Conditional quantization
for uniform distributions on line segments and regular polygons* (`arXiv:2402.08036`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies between the compiled preprint
`main.tex` (`arXiv:2402.08036`) and the verified Lean 4
formalization in `Papers/arxiv_2402_08036/`.

### 1. Boundary-Support Requirement in Section 5, Eq. `(13)` (`main.tex`, lines 675–679)

- **Compiled statement (`arXiv:2402.08036`, Section 5, lines 675–679)**:
  For the uniform probability distribution $P$ on the boundary $A_1 A_2 \cdots A_m$ of a regular
  $m$-sided polygon inscribed in the unit circle ($m \ge 3$) and a conditional optimal set
  $\alpha_n$ of $n$-points ($n \ge m$) with respect to the vertex set $\beta = \{A_1, \dots, A_m\}$,
  the preprint defines $n_i = \mathrm{card}(\alpha_n \cap A_i A_{i+1})$ ($1 \le i \le m$, with
  $A_{m+1} = A_1$) in Eq. `(13)` and states:
  $$n_i \ge 2 \text{ for all } 1 \le i \le m \quad \text{and} \quad n_1 + n_2 + \cdots + n_m = n + m,$$
  explaining that each of the $m$ vertices is counted twice.
- **Note**:
  The sum identity $n_1 + \cdots + n_m = n + m$ holds whenever $\alpha_n$ is contained in the
  polygon boundary $\bigcup_{i=1}^m A_i A_{i+1}$, so that every point of $\alpha_n$ lies on at
  least one side and only the $m$ vertices lie on two sides. Without a boundary-support assumption
  on $\alpha_n$, points in $\mathbb{R}^2 \setminus \bigcup_{i=1}^m A_i A_{i+1}$ contribute $0$ to
  $\sum_{i=1}^m n_i$, and off-boundary points can strictly decrease distortion.
- **Compiling Lean 4 counterexample (`m = 3, n = 4`)**:
  In `Papers/arxiv_2402_08036/PolygonOptimal.lean`, the theorem
  `Papers.arxiv_2402_08036.poly_offBoundary_counterexample_m3_n4` constructs the $4$-point
  codebook $\gamma_0 = \beta \cup \{(0, 0)\} \subset \mathbb{R}^2$ for the equilateral triangle
  ($m = 3$) and proves:
  1. $\beta \subseteq \gamma_0$ and $\mathrm{card}(\gamma_0) = 4$;
  2. $\sum_{i=1}^3 \mathrm{card}(\gamma_0 \cap A_i A_{i+1}) = 6 < 4 + 3 = 7$;
  3. $P(M(b \mid \gamma_0)) > 0$ for every vertex $b \in \beta$;
  4. $\int \min_{a \in \gamma_0} d(x, a)^2\,dP(x) = \frac{1}{6}$, so
     $V_4(P, \beta) \le \frac{1}{6} < \frac{3}{16} < \frac{1}{4} = \frac{1}{3}\sin^2(\frac{\pi}{3})$,
     where $\frac{3}{16}$ is the minimum distortion among all $4$-point boundary-supported
     configurations.
- **Resolution in the formalization**:
  1. `sum_card_filter_polySide_eq` (`Papers/arxiv_2402_08036/Polygon.lean`) proves
     $\sum_{i=1}^m n_i = \mathrm{card}(\gamma) + m$ for all $m \ge 3$ and every finite set
     $\gamma$ satisfying $\beta \subseteq \gamma \subseteq \bigcup_{i=1}^m A_i A_{i+1}$.
  2. Proposition 5.1 (`prop01_side_zero_eq_and_distortion`), Lemma 5.2
     (`lemma315_side_counts_diff_le_one`), Theorem 5.3 (`theo21_side_counts_necessity`,
     `theo21_side_counts_sufficiency`), and Proposition 5.6 (`propMe23_boundary_distortion_mul`)
     are formalized for boundary-supported conditional optimal sets (`IsBoundaryCondOptimalSet`,
     with $m \ge 4$ where distinct sides have separated Voronoi regions, plus the boundary-grid
     existence/distortion statement in `theo21_side_counts_sufficiency` for all $m \ge 3$).
  3. Theorem 5.7 (`theo45_condQuantLim`, `theo45_hasCondQuantCoeff`, `theo45_condQuantCoeff` in
     `Papers/arxiv_2402_08036/PolygonOptimal.lean`) is proved **unconditionally** over all finite
     codebooks in $\mathbb{R}^2$ (without restricting to the polygon boundary) for all $m \ge 3$,
     confirming $\lim_{n \to \infty} n^2 V_n(P, \beta) = \frac{1}{3} m^2 \sin^2(\frac{\pi}{m})$.

### 2. Minor Typographical Notes in `main.tex`

- **Example 3.11 (`main.tex`, line 493)**: The prose writes "for $n=56$" immediately before
  evaluating $\alpha_{59}$ and $V_{59} = \frac{12115621}{505875628800}$ for $n = 59 = 4 \cdot 14 + 3$;
  `example3_11_twoPts_n59` formalizes the $n = 59$ statement.
- **Proofs of Lemma 4.2 (`main.tex`, line 570) and Lemma 4.3 (`main.tex`, line 581)**: The prose
  writes "$n_1 = n_2 = m$" instead of "$n_i = n_j = m$" (in Lemma 4.2) and "$n_1 = n_j = m$"
  (in Lemma 4.3).
- **Proof of Proposition 5.1 (`main.tex`, line 692)**: The display for $c_j$ writes denominator $m$
  instead of $n_1 - 1$, whereas the proposition statement (Eq. `(14)`, line 683) gives the
  correct denominator $n_1 - 1$.

## Source & Attribution

- **Title**: *Conditional quantization for uniform distributions on line segments and regular polygons*
- **Author(s)**: Pigar Biteng, Mathieu Caguiat, Tsianna Dominguez, Mrinal Kanti Roychowdhury
- **Copyright**: Copyright © 2024–2025 Pigar Biteng, Mathieu Caguiat, Tsianna Dominguez, Mrinal Kanti Roychowdhury (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.08036 (`arXiv:2402.08036v2`); arXiv math.PR (2024, updated 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- [`Papers/arxiv_2402_08036.lean`](Papers/arxiv_2402_08036/): Top-level umbrella importing all
  nine formalization modules.
- [`Papers/arxiv_2402_08036/Defs.lean`](Papers/arxiv_2402_08036/Defs.lean): Minimum squared
  distance `minSqDist`, Voronoi regions `voronoiRegion`, localized and global distortion errors
  `setDistortion` and `distortion`, $n$th conditional quantization error `condQuantError`
  (Definition 1.1), conditional optimal $n$-point sets `IsCondOptimalSet`, conditional
  quantization dimension `HasCondQuantDim` / `condQuantDim`, $\kappa$-dimensional conditional
  quantization coefficient `HasCondQuantCoeff` / `condQuantCoeff`, isometric embedding
  `embedReal : ℝ → EuclideanSpace ℝ (Fin 2)`, and uniform interval measure `uniformIcc`.
- [`Papers/arxiv_2402_08036/IntervalQuant.lean`](Papers/arxiv_2402_08036/IntervalQuant.lean):
  Sharp lower bounds and equality characterizations for $\int_u^v \min_{a \in \gamma} (x - a)^2\,dx$
  with both, right, left, or neither endpoint constrained (`gridBothSet`, `gridRightSet`,
  `gridLeftSet`).
- [`Papers/arxiv_2402_08036/Segment.lean`](Papers/arxiv_2402_08036/Segment.lean): Three-segment
  decomposition `threeSegCodebook` / `threeSegDistortion`, existence of conditional optimal sets
  `condQuantError_twoPts_eq_sInf`, and Proposition 2.2 (`prop0_optimalSet_eq`) for
  $\beta = \{c, d\} \subset (a, b)$.
- [`Papers/arxiv_2402_08036/TwoPoints.lean`](Papers/arxiv_2402_08036/TwoPoints.lean): Section 3
  for $P = \mathrm{uniformIcc}\ 0\ 1$ with $\beta = \{1/4, 1/2\}$:
  - Propositions 3.1–3.5 (`prop3_1_twoPts_n2` through `prop3_5_twoPts_n6`) for $n = 2, 3, 4, 5, 6$;
  - Lemma 3.6 (`lemma1_twoPts_mod0`), Corollary 3.7 (`cor3_7_twoPts_counts_ge`),
    and Theorem 3.8 (`theo1_twoPts_optimal_counts`) for all $n \ge 6$;
  - Example 3.11 (`example3_11_twoPts_n59`) for $n = 59$;
  - Theorem 3.12 (`theo3_twoPts_hasCondQuantDim`, `theo3_twoPts_condQuantDim_eq`)
    proving $D(P) = 1$;
  - Theorem 3.13 (`theo4_twoPts_hasCondQuantCoeff`, `theo4_twoPts_condQuantCoeff_eq`) proving the
    $1$-dimensional conditional quantization coefficient equals $1/12$.
- [`Papers/arxiv_2402_08036/Equidistant.lean`](Papers/arxiv_2402_08036/Equidistant.lean):
  Section 4 equidistant conditional set $\beta_k = \{j / k : 1 \le j \le k\}$, subinterval
  decomposition (`equidistCodebook`, `equidistDistortion`), and Proposition 4.1
  (`isCondOptimalSet_equidistBeta`, `eq_equidistBeta_of_isCondOptimalSet`,
  `condQuantError_equidistBeta`).
- [`Papers/arxiv_2402_08036/EquidistantOptimal.lean`](Papers/arxiv_2402_08036/EquidistantOptimal.lean):
  Lemma 4.2 (`equidist_optimal_interior_counts_diff_le_one`), Lemma 4.3
  (`equidist_optimal_first_vs_interior_counts`), Theorem 4.4 (`theo2_equidist_optimal_necessity`,
  `theo2_equidist_optimal_sufficiency`), and Example 4.7 (`exam1_beta5`, `exam1_alpha19`).
- [`Papers/arxiv_2402_08036/Polygon.lean`](Papers/arxiv_2402_08036/Polygon.lean): Section 5
  (Figure 1) regular $m$-sided polygon ($m \ge 3$) inscribed in the unit circle, vertex set
  `polyBeta m`, uniform boundary probability measure `polyMeasure m`, rotation `polyRot m` and
  affine transformation `polyAffineT m`, and double-counting identity Eq. `(13)`
  (`sum_card_filter_polySide_eq`).
- [`Papers/arxiv_2402_08036/PolygonQuant.lean`](Papers/arxiv_2402_08036/PolygonQuant.lean):
  Boundary-supported optimal configurations `IsBoundaryCondOptimalSet`, side-grid codebooks
  `polyCodebook`, side-separation distortion identities
  (`distortion_polyMeasure_eq_polySideDistortionSum`, `distortion_polyCodebook_balanced`), and
  Proposition 5.1 (`prop01_side_zero_eq_and_distortion`).
- [`Papers/arxiv_2402_08036/PolygonOptimal.lean`](Papers/arxiv_2402_08036/PolygonOptimal.lean):
  Lemma 5.2 (`lemma315_side_counts_diff_le_one`), Theorem 5.3 (`theo21_side_counts_necessity`,
  `theo21_side_counts_sufficiency`), Proposition 5.6 (`propMe23_boundary_distortion_mul`),
  off-boundary counterexample `poly_offBoundary_counterexample_m3_n4`, and Theorem 5.7
  (`theo45_condQuantLim`, `theo45_hasCondQuantCoeff`, `theo45_condQuantCoeff`) proving
  unconditionally over all finite codebooks in $\mathbb{R}^2$ that the $1$-dimensional conditional
  quantization coefficient equals $\frac{1}{3} m^2 \sin^2(\pi / m)$ for every $m \ge 3$.

## Scope & Verification

- Every formalizable mathematical definition, proposition, lemma, theorem, corollary, and worked
  example in `main.tex` (`arXiv:2402.08036`) is proved
  unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- See `## Formalization Notes` for the boundary-support hypothesis required in Eq. `(13)` of
  Section 5 together with the verified counterexample for $(m, n) = (3, 4)$.
- Build and verify via:
  ```bash
  lake build
  ```
