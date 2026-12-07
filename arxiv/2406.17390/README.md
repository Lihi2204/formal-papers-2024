# Tame Sparse Exponential Random Graphs (`arXiv:2406.17390`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Suman Chakraborty, Remco van der Hofstad, and Frank den Hollander,
*Tame sparse exponential random graphs* (`arXiv:2406.17390` v2, DOI `10.3150/25-bej1926`, *Bernoulli*, 2026).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with
zero `sorry`s and zero external megatheorem axioms, placed inside `namespace Papers.arxiv_2406_17390`
and exported via [`Papers/arxiv_2406_17390.lean`](Papers/arxiv_2406_17390/). Five minor source
discrepancies in intermediate displays and auxiliary statements are documented with formal
counterexamples and amended theorems in [Formalization Notes](#formalization-notes).

## Formalization Notes

Source: Suman Chakraborty, Remco van der Hofstad, and Frank den Hollander, *Tame sparse exponential
random graphs*, `arXiv:2406.17390` v2, DOI `10.3150/25-bej1926` (*Bernoulli*, 2026), compiled file
`paper_ERG2_Bernoulli_revision_final.tex`.

Each entry below documents a minor discrepancy in a compiled statement or intermediate display that
does not hold as stated, together with a formal counterexample (proved under standard Lean
axioms) and the corresponding amended theorem used in the formalization. All main conclusions of
the paper hold with these repairs.

---

### 1. Configuration counting upper bound (Eq. (2.4))

- **Compiled statement**: For a $q$-basic subgraph of $K_n$ with configuration
  $(\ell_1, \ell_2, \ell_{31}, \ell_{32})$ and $\ell_3 = \ell_{31} + \ell_{32}$, Eq. (2.4) bounds
  the number of such subgraphs by
  $$\frac{n(n-1)\cdots(n-q+1)}{(3!)^{\ell_1/3}(\ell_1/3)!(2!)^{\ell_2/2}(\ell_2/2)!\ell_3!} \cdot \ell_1^{\ell_2/2} \cdot \binom{\ell_1^2/2 + \ell_1\ell_2}{\ell_{31}} \cdot \binom{\ell_1 + \ell_2 + \ell_{31}}{\ell_{32}}.$$
- **Note**: Multiple vertices in $V_{32}$ may share the same base edge, so the choices for
  $V_{32}$ are ordered with replacement rather than a subset of size $\ell_{32}$ chosen without
  replacement; in addition, dividing by $\ell_3!$ alongside the two binomial factors over-divides
  by $\binom{\ell_3}{\ell_{31}}$. In particular, whenever $\ell_{32} > \ell_1 + \ell_2 + \ell_{31}$
  the last binomial coefficient vanishes, making the right-hand side $0$ even though $q$-basic
  graphs with that configuration exist.
- **Formal counterexample**: `Papers.arxiv_2406_17390.counterexample_eq_2_3_qBasicConfig_bound`
  (`Papers/arxiv_2406_17390/ErrataCounterexamples.lean`), constructing an explicit $7$-basic graph
  on `Fin 7` with configuration $(3, 0, 0, 4)$ (triangle $\{0, 1, 2\}$ plus four vertices each
  adjacent to $\{0, 1\}$), for which `(qBasicConfigGraphs 7 7 3 0 0 4).card ≥ 1` while the literal
  display evaluates to $0$.
- **Amended bound**: `Papers.arxiv_2406_17390.card_qBasicConfigGraphs_le` and
  `Papers.arxiv_2406_17390.card_qBasicConfigGraphs_le_simplified`
  (`Papers/arxiv_2406_17390/QBasicCounting.lean`) replace the binomial factors by ordered-choice
  powers $(\binom{\ell_1}{2} + \ell_1\ell_2)^{\ell_{31}} (\ell_1 + \ell_2 + \ell_{31})^{\ell_{32}}$
  over $\ell_{31}!\ell_{32}!$, yielding the simplified upper bound with an extra harmless factor
  $2^{\ell_{31} + \ell_{32}}$ that is absorbed into the linear coefficients $c_2, c_3$ of the
  variational bound (Lemma 2.7).

---

### 2. Constant term in the edge LDP rate function (Corollary 2.11)

- **Compiled statement**: Corollary 2.11 states that conditionally on $V_T(G_n) = an$,
  the number of edges satisfies an LDP with good rate function
  $$I_\lambda(x) = (x - a)\log\!\left(\frac{x - a}{\lambda/2}\right) - (x - a) + 1.$$
- **Note**: The Legendre transform of the limiting cumulant generating function
  $\Lambda(t) = \frac{1}{2}\lambda(e^t - 1) + at$ (Lemma 2.10) has constant term
  $+\frac{\lambda}{2}$, not $+1$. At the mean $x = a + \frac{\lambda}{2}$, the literal formula
  evaluates to $1 - \frac{\lambda}{2}$, which is nonzero for every $\lambda \ne 2$ and strictly
  negative for $\lambda > 2$.
- **Formal counterexample**: `Papers.arxiv_2406_17390.counterexample_cor_LDP_edges_rate_formula`
  and `Papers.arxiv_2406_17390.counterexample_cor_LDP_edges_rate_formula_negative`
  (`Papers/arxiv_2406_17390/ErrataCounterexamples.lean`), showing that for $\lambda = 4$,
  $a = 1/2$, $x = 5/2$ the literal formula equals $-1 < 0$, whereas the true Legendre transform
  vanishes.
- **Amended result**: `Papers.arxiv_2406_17390.edgeLDPRate`,
  `Papers.arxiv_2406_17390.gartnerEllisRate_edgeLimCGF`,
  `Papers.arxiv_2406_17390.isGoodRateFunction_edgeLDPRate`
  (`Papers/arxiv_2406_17390/MGFConcentration.lean`), and
  `Papers.arxiv_2406_17390.corollary_ldp_edges_eq`,
  `Papers.arxiv_2406_17390.corollary_ldp_edges_eq_floor`,
  `Papers.arxiv_2406_17390.corollary_ldp_edges_ge`
  (`Papers/arxiv_2406_17390/EdgeConcentrationLDP.lean`), using the exact good rate function
  $(x - a)\log\big(\frac{x - a}{\lambda/2}\big) - (x - a) + \frac{\lambda}{2}$ for $x > a$,
  $\frac{\lambda}{2}$ for $x = a$, and $+\infty$ for $x < a$.

---

### 3. Normalization in the power functional-tilting example (Corollary 3.3, Eq. (3.11))

- **Compiled statement**: For $g(x) = \beta x^\alpha$ with $\alpha \in (0, 1)$, $\beta > 0$, and
  $3\alpha\beta < 1$, Eq. (3.11) states
  $$\lim_{n \to \infty} \frac{1}{n}\log Z_n(g) = \beta (3\alpha\beta)^{-\frac{\alpha}{\alpha - 1}} - \tfrac{1}{3}(3\alpha\beta)^{-\frac{1}{\alpha - 1}}.$$
- **Note**: The normalizing factor $\log n$ is missing from the left-hand side (compare
  Eq. (3.8) in Theorem 3.2, which divides by $n \log n$). Because
  the limiting constant is strictly positive, $\frac{1}{n}\log Z_n(g)$ diverges to $+\infty$.
- **Formal counterexample**: `Papers.arxiv_2406_17390.tendsto_atTop_cor_power_missing_log_n` and
  `Papers.arxiv_2406_17390.counterexample_cor_power_missing_log_n`
  (`Papers/arxiv_2406_17390/FunctionalTiltingERG.lean`), proving that for $\alpha = 1/2$,
  $\beta = 1/3$, and any $\lambda > 0$, $\frac{1}{n}\log Z_n(g) \to +\infty$ and hence does not
  converge to the stated finite constant $1/12$.
- **Amended result**: `Papers.arxiv_2406_17390.corollary_power_functional_tilting`
  (`Papers/arxiv_2406_17390/FunctionalTiltingERG.lean`), proving the limit with the correct
  normalization $\frac{1}{n\log n}\log Z_n(g)$.

---

### 4. Missing continuity and uniqueness hypotheses in functional tilting (Theorem 3.2, Lemma 3.7, and Lemma 3.8)

- **Compiled statements**: Theorem 3.2, Lemma 3.7, and Lemma 3.8 all state their conclusions for an
  arbitrary function $g \colon [0, 1] \to \mathbb{R}$ without assuming continuity on $[0, 1]$.
  In addition, Lemma 3.7 assumes only that all maxima of $a \mapsto g(a) - \frac{1}{3}a$ are
  attained in $(0, 1)$, lets $a^\star \in (0, 1)$ be *any* maximizer, and concludes both
  $\lim_{n \to \infty} \frac{1}{n\log n}\log Z_n(g) = g(a^\star) - \frac{1}{3}a^\star$ and
  $V_T(G_n)/n \to a^\star$ in probability under $\mathbb{P}_g$.
- **Discrepancies**:
  1. Without uniqueness of the maximizer $a^\star$, convergence in probability to *every* interior
     maximizer in Lemma 3.7 is impossible whenever two distinct maximizers exist (Theorem 3.2 and
     Lemma 3.8 already include the uniqueness assumption for convergence in probability and for the
     edge MGF limit).
  2. Without continuity of $g$ on $[0, 1]$ (or regularity at $a^\star$), the discrete grid
     $\{q/n : 0 \le q \le n\}$ can miss an irrational maximizer entirely, refuting the
     partition-function limit in Theorem 3.2 and Lemma 3.7 as well as the edge MGF and edge
     concentration conclusions of Lemma 3.8 and Theorem 3.2 (note that the paper's own proof of
     Lemma 3.8 invokes Lemma 3.9, which explicitly assumes continuity on $[0, 1]$).
- **Formal counterexamples**: `Papers.arxiv_2406_17390.counterexample_lemma_functional_nonunique_max`
  (a continuous twin-peak function on $[0, 1]$ with maximizers at $1/3$ and $2/3$) and
  `Papers.arxiv_2406_17390.counterexample_lemma_functional_discontinuous` (a spike function
  supported at $\sqrt{2}/2 \in (0, 1)$ for which $Z_n(g) = 1$ for all $n$), both in
  `Papers/arxiv_2406_17390/ErrataCounterexamples.lean`.
- **Amended results**: All four functional-tilting theorems in
  `Papers/arxiv_2406_17390/FunctionalTiltingERG.lean` add `ContinuousOn g (Set.Icc 0 1)`:
  `Papers.arxiv_2406_17390.theorem_func_tilting_partition` (Theorem 3.2 / Lemma 3.7, assuming
  `ContinuousOn g (Set.Icc 0 1)` and an interior maximizer $a^\star \in (0, 1)$),
  `Papers.arxiv_2406_17390.theorem_func_tilting_vt_conc` (Theorem 3.2 / Lemma 3.7, also requiring
  uniqueness of $a^\star$), `Papers.arxiv_2406_17390.lemma_func_tilting_edge_mgf` (Lemma 3.8), and
  `Papers.arxiv_2406_17390.theorem_func_tilting_edge_conc` (Theorem 3.2 edge concentration).

---

### 5. Parameter regime, maximizer formula, and factor of $2$ in Remark 4.2

- **Compiled statement**: Remark 4.2 revisits Corollary 3.3 ($g(x) = \beta x^\alpha$
  with known $\alpha \in (0, 1)$), stating the restriction $3\alpha\beta > 1$, the maximizer
  formula $a^\star = (1/(3\alpha\beta))^{1/(1-\alpha)}$, and the estimating equations
  $$(1/(3\alpha\hat{\beta}_n))^{1/(1-\alpha)} = \frac{V_T(G_n)}{n}, \qquad (1/(3\alpha\hat{\beta}_n))^{1/(1-\alpha)} + \frac{\hat{\lambda}_n}{2} = \frac{2E(G_n)}{n}.$$
- **Discrepancies**:
  1. As in Corollary 3.3, the interior-maximizer regime is $3\alpha\beta < 1$
     (when $3\alpha\beta > 1$, $x \mapsto \beta x^\alpha - \frac{1}{3}x$ is strictly increasing on
     $[0, 1]$ and attains its unique maximum at the boundary $x = 1$).
  2. Solving $\alpha\beta x^{\alpha - 1} = \frac{1}{3}$ gives
     $a^\star = (3\alpha\beta)^{1/(1-\alpha)}$, not $(1/(3\alpha\beta))^{1/(1-\alpha)}$.
  3. By Eq. (3.10), $E(G_n)/n \to a^\star + \lambda/2$, so the right-hand side of the
     second estimating equation should be $E(G_n)/n$ rather than $2E(G_n)/n$.
- **Formal counterexample**: `Papers.arxiv_2406_17390.counterexample_remark_4_2_condition_and_formula`
  (`Papers/arxiv_2406_17390/ErrataCounterexamples.lean`), verifying both the boundary maximum at
  $\alpha = 1/2, \beta = 1$ ($3\alpha\beta = 3/2 > 1$) and the exact maximizer $1/4$ vs. $4$ at
  $\alpha = 1/2, \beta = 1/3$ ($3\alpha\beta = 1/2 < 1$).
- **Amended results**: `Papers.arxiv_2406_17390.powerBetaHat`,
  `Papers.arxiv_2406_17390.powerLambdaHat`,
  `Papers.arxiv_2406_17390.powerBetaHat_solves_repaired_equations`,
  `Papers.arxiv_2406_17390.remark_consistent_estimation_power_beta`, and
  `Papers.arxiv_2406_17390.remark_consistent_estimation_power_lambda`
  (`Papers/arxiv_2406_17390/Estimation.lean`).

## Source & Attribution

- **Title**: *Tame sparse exponential random graphs*
- **Author(s)**: Suman Chakraborty, Remco van der Hofstad, Frank den Hollander
- **Copyright**: Copyright © 2026 Suman Chakraborty, Remco van der Hofstad, Frank den Hollander (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.17390 (`arXiv:2406.17390v3` v2); DOI: https://doi.org/10.3150/25-bej1926 (*Bernoulli*, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
|---|---|
| `Papers.arxiv_2406_17390.Defs` | `triangleVertexCount` ($V_T$), `disjointTriangleCount` ($\mathrm{DT}_n$), `edgeCount`, `IsQBasic`, `sparseERMeasure`, exponential edge tilting (`integral_exp_edgeCount_mul`), `linearTiltingMeasure`, `functionalTiltingMeasure`, `TendstoInProb`, and `linearLambda` ($\Lambda$). |
| `Papers.arxiv_2406_17390.QBasicDecomposition` | Greedy $q$-basic vertex/edge decomposition (`QBasicDecomp`, `exists_qBasicDecomp`, Lemma 2.5) and $(\ell_1, \ell_2, \ell_{31}, \ell_{32})$ configurations (`HasQBasicConfig`, Definition 2.6). |
| `Papers.arxiv_2406_17390.QBasicCounting` | Exact edge count (`HasQBasicConfig.two_mul_edgeCount`, `HasQBasicConfig.edgeCount_real`) and repaired double-counting bounds (`card_qBasicConfigGraphs_le`, `card_qBasicConfigGraphs_le_simplified`, Eq. (2.4)). |
| `Papers.arxiv_2406_17390.VariationalStirling` | Uniform Stirling bounds, simplex variational lemmas (`qBasicVarObj_lower_bound`, `qBasicVarObj_minimizer_loc`, `qBasicVarObj_constrained_lower_bound`, Lemma 2.7), two-scale maximization (`sup_add_mul_le_of_unique_max`, Lemma 3.9), and implicit differentiation (`hasDerivAt_lambdaStarMax`, Lemma 3.6). |
| `Papers.arxiv_2406_17390.TriangleLowerBound` | Harris-inequality lower-bound framework (`erdosRenyiMeasure_exactTrianglesEvent_ge`), $q = 0$, and $q = 3k$ bounds. |
| `Papers.arxiv_2406_17390.TriangleLowerBoundResidues` | Harris-inequality lower bounds for $q = 3k + 1$, $q = 3k + 2$, and unified bounds (`erdosRenyiMeasure_triangleVertexCount_eq_ge_unified`, `erdosRenyiMeasure_triangleVertexCount_ge_unified`). |
| `Papers.arxiv_2406_17390.TriangleVerticesLDP` | Uniform two-sided tail estimates, Theorem 2.1 (`theorem_ldp_vertices_in_triangle_general`, `theorem_ldp_vertices_in_triangle_linear`), Remark 2.8 (`theorem_ldp_vertices_in_triangle_general_eq`), and Theorem 2.2 (`theorem_most_triangles_disjoint`). |
| `Papers.arxiv_2406_17390.MGFConcentration` | Lemma 2.9 (`tendstoInProb_of_tendsto_log_mgf`, `tendstoInProb_of_tendsto_log_mgf_twiceDeriv`), repaired edge LDP good rate function (`edgeLDPRate`, `gartnerEllisRate_edgeLimCGF`), Gärtner–Ellis bridge (`hasLDP_of_tendsto_log_mgf_scaled`), and edge-tilting parameter asymptotics. |
| `Papers.arxiv_2406_17390.EdgeConcentrationLDP` | Lemma 2.10 (`lemma_cond_edge_mgf_eq`, `lemma_cond_edge_mgf_ge`), Theorem 2.3 (`theorem_conc_edges_ge`, `theorem_conc_edges_eq`), and amended Corollary 2.11 (`corollary_ldp_edges_eq`, `corollary_ldp_edges_eq_floor`, `corollary_ldp_edges_ge`). |
| `Papers.arxiv_2406_17390.LinearTiltingERG` | Lemma 3.5 (`lemma_linear_tilting_partition_asymp`), Theorem 3.1 (`theorem_linear_tilting_partition`, `theorem_linear_tilting_vt_conc`, `theorem_linear_tilting_edge_conc`), and Remark 3.4 (`remark_linear_tilting_edge_ldp`). |
| `Papers.arxiv_2406_17390.FunctionalTiltingERG` | Amended Theorem 3.2 & Lemma 3.7 (`theorem_func_tilting_partition`, `theorem_func_tilting_vt_conc`, `theorem_func_tilting_edge_conc`), amended Lemma 3.8 (`lemma_func_tilting_edge_mgf`), amended Corollary 3.3 (`corollary_power_functional_tilting`), and Remark 3.4 (`remark_func_tilting_edge_ldp`). |
| `Papers.arxiv_2406_17390.Estimation` | Theorem 4.1 (`theorem_consistent_estimation_lambda`, `theorem_consistent_estimation_theta`) and repaired Remark 4.2 (`remark_consistent_estimation_power_beta`, `remark_consistent_estimation_power_lambda`). |
| `Papers.arxiv_2406_17390.ErrataCounterexamples` | Formal counterexamples under standard Lean axioms for the discrepancies recorded in `## Formalization Notes`. |

## Paper-to-Lean Correspondence

| Paper Reference | Formalized Declaration (`Papers.arxiv_2406_17390.*`) |
|---|---|
| Theorem 2.1 (Eqs. (2.1)–(2.2)) | `theorem_ldp_vertices_in_triangle_general`, `theorem_ldp_vertices_in_triangle_linear` |
| Remark 2.8 (exact equality regime) | `theorem_ldp_vertices_in_triangle_general_eq`, `theorem_ldp_vertices_in_triangle_eq_floor` |
| Theorem 2.2 (Eq. (2.3)) | `theorem_most_triangles_disjoint` |
| Theorem 2.3 | `theorem_conc_edges_ge`, `theorem_conc_edges_eq` |
| Definition 2.4 | `IsQBasic`, `exists_isQBasic_le` |
| Lemma 2.5 | `QBasicDecomp`, `exists_qBasicDecomp` |
| Definition 2.6 & edge count | `HasQBasicConfig`, `HasQBasicConfig.two_mul_edgeCount`, `HasQBasicConfig.edgeCount_real` |
| Counting bound (repaired Eq. (2.4)) | `card_qBasicConfigGraphs_le`, `card_qBasicConfigGraphs_le_simplified` |
| Lemma 2.7 | `qBasicVarObj_minimizer_loc`, `qBasicVarObj_lower_bound` |
| Lemma 2.9 | `tendstoInProb_of_tendsto_log_mgf`, `tendstoInProb_of_tendsto_log_mgf_twiceDeriv` |
| Lemma 2.10 | `lemma_cond_edge_mgf_eq`, `lemma_cond_edge_mgf_eq_floor`, `lemma_cond_edge_mgf_ge` |
| Corollary 2.11 (repaired) | `corollary_ldp_edges_eq`, `corollary_ldp_edges_eq_floor`, `corollary_ldp_edges_ge` |
| Theorem 3.1 | `theorem_linear_tilting_partition`, `theorem_linear_tilting_vt_conc`, `theorem_linear_tilting_edge_conc` |
| Lemma 3.5 (Eq. (3.12)) | `lemma_linear_tilting_partition_asymp` |
| Lemma 3.6 | `hasDerivAt_lambdaStarMax`, `hasDerivAt_lambdaStarMax_at` |
| Theorem 3.2 (repaired: adds `ContinuousOn g (Set.Icc 0 1)`) & Lemma 3.7 (repaired: adds `ContinuousOn g (Set.Icc 0 1)` and uniqueness) | `theorem_func_tilting_partition`, `theorem_func_tilting_vt_conc`, `theorem_func_tilting_edge_conc` |
| Lemma 3.8 (repaired: adds `ContinuousOn g (Set.Icc 0 1)`) | `lemma_func_tilting_edge_mgf` |
| Lemma 3.9 | `sup_add_mul_le_of_unique_max` |
| Corollary 3.3 (repaired Eq. (3.11)) | `corollary_power_functional_tilting` |
| Remark 3.4 | `remark_linear_tilting_edge_ldp`, `remark_func_tilting_edge_ldp` |
| Theorem 4.1 | `theorem_consistent_estimation_lambda`, `theorem_consistent_estimation_theta`, `thetaHat_unique_argmax` |
| Remark 4.2 (repaired) | `powerBetaHat_solves_repaired_equations`, `remark_consistent_estimation_power_beta`, `remark_consistent_estimation_power_lambda` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2406_17390
lake exe axioms --module Papers.arxiv_2406_17390
```
